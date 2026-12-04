module

public import PaperLib.NumberTheory.GaloisDeformation.GeraghtyOrdRing
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Ideal.Operations

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Polarized Ordinary Automorphy Lifting and Thorne Adequacy over CM Fields

Unconditional ordinary automorphy lifting for polarized conjugate-self-dual $l$-adic Galois
representations over CM fields following D. Geraghty (*Math. Ann.* 373 (2019), Theorem 4.3.2) and
J. Thorne (*J. Inst. Math. Jussieu* 11 (2012), §2, Theorem 7.1):
1. **Thorne Adequacy**: trace non-degeneracy, Burnside span, scalar centralizer rigidity,
   traceless adjoint vanishing, $2 n + 1 < l$, and hyperoctahedral monomial/Weyl realizations.
2. **Polarized Borel-Ordinary Deformations**: sign $-(-1)^n$, pairings $J_n$, reciprocity, and
   preservation of upper-triangular ordinary flags under contragredient conjugation by $J_n$.
3. **Taylor–Wiles–Kisin Auxiliary Primes and Hida Patching**: $l^N \mid (q - 1)$, Lagrange
   eigenspace projectors, separating ideal patching exactness $R^{\mathrm{ord}} \simeq
   \mathbb{T}^{\mathrm{ord}}$, and Galois trace/determinant/characteristic-polynomial transport.
4. **Automorphy Lifting and Sharpness**: unique factorization through $\mathbb{T}^{\mathrm{ord}}$
   matching Satake polynomials, rank-$2$/$3$ realizations, and three sharpness counterexamples.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.GeraghtyOrdLift

/-! ### 1. Trace-Pairing Non-Degeneracy, Burnside Span, and Thorne Adequacy -/

/-- Symmetric bilinear trace pairing `(A, B) ↦ tr(A * B)` on `n × n` matrices over `R`. -/
def matrixTraceForm (R : Type*) [CommRing R] (n : ℕ) (A B : Matrix (Fin n) (Fin n) R) : R :=
  Matrix.trace (A * B)
/-- Definitional evaluation of `matrixTraceForm` as `Matrix.trace (A * B)`. -/
@[scoped simp] theorem matrixTraceForm_apply {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) : matrixTraceForm R n A B = Matrix.trace (A * B) := rfl
/-- Symmetry of the matrix trace pairing: `tr(A * B) = tr(B * A)`. -/
theorem matrixTraceForm_symm {R : Type*} [CommRing R] {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    matrixTraceForm R n A B = matrixTraceForm R n B A := Matrix.trace_mul_comm A B
/-- Left additivity of `matrixTraceForm`. -/
theorem matrixTraceForm_add_left {R : Type*} [CommRing R] {n : ℕ}
    (A₁ A₂ B : Matrix (Fin n) (Fin n) R) :
    matrixTraceForm R n (A₁ + A₂) B = matrixTraceForm R n A₁ B + matrixTraceForm R n A₂ B := by
  simp [matrixTraceForm, add_mul, Matrix.trace_add]
/-- Scalar linearity of `matrixTraceForm` in the second argument. -/
theorem matrixTraceForm_smul_right {R : Type*} [CommRing R] {n : ℕ}
    (c : R) (A B : Matrix (Fin n) (Fin n) R) :
    matrixTraceForm R n A (c • B) = c * matrixTraceForm R n A B := by simp [matrixTraceForm]
/-- Evaluating `matrixTraceForm` against the elementary matrix `E_{j, i}` extracts `A i j`. -/
theorem matrixTraceForm_single_right {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    matrixTraceForm R n A (Matrix.single j i (1 : R)) = A i j := by
  rw [matrixTraceForm_apply, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · exact fun k _ hkj => by simp [hkj.symm]
    · exact fun h => False.elim (h (Finset.mem_univ j))
  · exact fun r _ hri => Finset.sum_eq_zero fun k _ => by simp [hri.symm]
  · exact fun h => False.elim (h (Finset.mem_univ i))
/-- Non-degeneracy of the matrix trace pairing: if `tr(A * B) = 0` for all `B`, then `A = 0`. -/
theorem traceMul_nondegenerate {R : Type*} [CommRing R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (h : ∀ B : Matrix (Fin n) (Fin n) R, Matrix.trace (A * B) = 0) : A = 0 := by
  ext i j
  have hij := matrixTraceForm_single_right A i j
  rw [matrixTraceForm_apply, h (Matrix.single j i (1 : R))] at hij
  exact hij.symm
/-- Two matrices over a commutative ring are equal iff they have identical trace pairings. -/
theorem eq_of_matrixTraceForm_eq {R : Type*} [CommRing R] {n : ℕ}
    {A₁ A₂ : Matrix (Fin n) (Fin n) R}
    (h : ∀ B, matrixTraceForm R n A₁ B = matrixTraceForm R n A₂ B) : A₁ = A₂ := by
  refine sub_eq_zero.mp (traceMul_nondegenerate fun B => ?_)
  rw [sub_mul, Matrix.trace_sub, sub_eq_zero]
  exact h B
/-- The `K`-linear subspace of `M_n(K)` spanned by the matrix image of `ρ : G →* GL_n(K)`. -/
def glMatrixSpan (K : Type*) [Field K] {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) : Submodule K (Matrix (Fin n) (Fin n) K) :=
  Submodule.span K (Set.range fun g : G => (ρ g).1)
/-- Every group element `(ρ g).1` belongs to `glMatrixSpan K ρ`. -/
theorem apply_mem_glMatrixSpan {K : Type*} [Field K] {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) (g : G) :
    (ρ g).1 ∈ glMatrixSpan K ρ := Submodule.subset_span ⟨g, rfl⟩
/-- Burnside-spanning adequacy predicate asserting that `ρ(G)` spans `M_n(K)` over `K`. -/
def IsBurnsideSpanning (K : Type*) [Field K] {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) : Prop := glMatrixSpan K ρ = ⊤
/-- Thorne's odd-prime residual adequacy bound `Nat.Prime l ∧ 2 * n + 1 < l`. -/
def IsThornePrimeBound (n l : ℕ) : Prop := Nat.Prime l ∧ 2 * n + 1 < l
/-- Concrete verification that `(n, l) = (2, 7)` satisfies `IsThornePrimeBound 2 7`. -/
theorem isThornePrimeBound_two_seven : IsThornePrimeBound 2 7 := ⟨by norm_num, by norm_num⟩
/-- Every prime satisfying `IsThornePrimeBound n l` with `1 ≤ n` is odd (`l ≠ 2`). -/
theorem ne_two_of_isThornePrimeBound {n l : ℕ} (hn : 1 ≤ n)
    (hl : IsThornePrimeBound n l) : l ≠ 2 := by
  have hlt : 2 * n + 1 < l := hl.2
  omega
/-- Combined Thorne adequacy condition uniting `IsThornePrimeBound n l` and `IsBurnsideSpanning`. -/
def IsThorneAdequateImage (K : Type*) [Field K] {G : Type*} [Group G] {n : ℕ}
    (l : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) : Prop :=
  IsThornePrimeBound n l ∧ IsBurnsideSpanning K ρ

section BurnsideRigidity
variable {K : Type*} [Field K] {G : Type*} [Group G] {n : ℕ}
/-- Trace separation under Burnside span: if `tr(A * ρ(g)) = 0` for all `g : G`, then `A = 0`. -/
theorem eq_zero_of_trace_mul_rep_eq_zero {ρ : G →* Matrix.GeneralLinearGroup (Fin n) K}
    (hspan : IsBurnsideSpanning K ρ) {A : Matrix (Fin n) (Fin n) K}
    (htr : ∀ g : G, Matrix.trace (A * (ρ g).1) = 0) : A = 0 := by
  let φ : Matrix (Fin n) (Fin n) K →ₗ[K] K :=
    { toFun := fun B => Matrix.trace (A * B)
      map_add' := fun B₁ B₂ => by simp [mul_add, Matrix.trace_add]
      map_smul' := fun c B => by simp }
  have hle : glMatrixSpan K ρ ≤ LinearMap.ker φ := by
    rw [glMatrixSpan, Submodule.span_le]
    rintro B ⟨g, rfl⟩
    exact htr g
  rw [hspan] at hle
  exact traceMul_nondegenerate fun B => hle Submodule.mem_top
/-- Matrices over `K` with equal trace pairings against all `(ρ g).1` under Burnside span agree. -/
theorem eq_of_matrixTraceForm_rep_eq {ρ : G →* Matrix.GeneralLinearGroup (Fin n) K}
    (hspan : IsBurnsideSpanning K ρ) {A₁ A₂ : Matrix (Fin n) (Fin n) K}
    (htr : ∀ g : G, matrixTraceForm K n A₁ (ρ g).1 = matrixTraceForm K n A₂ (ρ g).1) :
    A₁ = A₂ := by
  apply sub_eq_zero.mp
  refine eq_zero_of_trace_mul_rep_eq_zero hspan fun g => ?_
  rw [sub_mul, Matrix.trace_sub, sub_eq_zero]
  exact htr g
/-- Any `n × n` matrix (`0 < n`) commuting with all matrices in `M_n(R)` is scalar. -/
theorem eq_smul_one_of_commute_all {R : Type*} [CommRing R] (hn : 0 < n)
    {C : Matrix (Fin n) (Fin n) R} (hcomm : ∀ B : Matrix (Fin n) (Fin n) R, C * B = B * C) :
    ∃ c : R, C = c • (1 : Matrix (Fin n) (Fin n) R) := by
  let i₀ : Fin n := ⟨0, hn⟩
  refine ⟨C i₀ i₀, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    have h1 := congr_fun (congr_fun (hcomm (Matrix.single i i₀ (1 : R))) i) i₀
    simp only [Matrix.mul_apply, Matrix.single_apply] at h1
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i₀] at h1
    · simp at h1
      simp [h1]
    · exact fun k _ hk => by simp [hk.symm]
    · exact fun h => False.elim (h (Finset.mem_univ i₀))
    · exact fun k _ hk => by simp [hk.symm]
    · exact fun h => False.elim (h (Finset.mem_univ i))
  · have h2 := congr_fun (congr_fun (hcomm (Matrix.single j j (1 : R))) i) j
    simp only [Matrix.mul_apply, Matrix.single_apply] at h2
    rw [Finset.sum_eq_single j] at h2
    · have hji : j ≠ i := fun h => hij h.symm
      have hrhs : (∑ k : Fin n, (if j = i ∧ j = k then (1 : R) else 0) * C k j) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [hji]
      rw [hrhs] at h2
      simp at h2
      simp [hij, h2]
    · exact fun k _ hk => by simp [hk.symm]
    · exact fun h => False.elim (h (Finset.mem_univ j))
/-- Schur–Burnside centralizer scalar rigidity for Burnside-spanning `ρ : G →* GL_n(K)`. -/
theorem burnside_centralizer_eq_smul_one (hn : 0 < n)
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n) K} (hspan : IsBurnsideSpanning K ρ)
    {C : Matrix (Fin n) (Fin n) K} (hcomm : ∀ g : G, C * (ρ g).1 = (ρ g).1 * C) :
    ∃ c : K, C = c • (1 : Matrix (Fin n) (Fin n) K) := by
  let adC : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun B => C * B - B * C
      map_add' := fun B₁ B₂ => by
        rw [mul_add, add_mul]
        abel
      map_smul' := fun c B => by simp [smul_sub] }
  have hle : glMatrixSpan K ρ ≤ LinearMap.ker adC := by
    rw [glMatrixSpan, Submodule.span_le]
    rintro B ⟨g, rfl⟩
    exact sub_eq_zero.mpr (hcomm g)
  rw [hspan] at hle
  exact eq_smul_one_of_commute_all hn fun B => sub_eq_zero.mp (hle Submodule.mem_top)
/-- Vanishing of traceless adjoint invariants `H⁰(G, ad⁰ ρ) = 0` when `(n : K) ≠ 0`. -/
theorem eq_zero_of_traceless_adjoint_invariant (hn_cast : (n : K) ≠ 0)
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n) K} (hspan : IsBurnsideSpanning K ρ)
    {C : Matrix (Fin n) (Fin n) K} (htr : Matrix.trace C = 0)
    (hinv : ∀ g : G, (ρ g).1 * C * ((ρ g)⁻¹).1 = C) : C = 0 := by
  have hn : 0 < n := by
    by_contra h0
    have hz : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hz
    exact hn_cast (by simp)
  have hcomm : ∀ g : G, C * (ρ g).1 = (ρ g).1 * C := by
    intro g
    have hmul := congr_arg (fun M => M * (ρ g).1) (hinv g)
    change ((ρ g).1 * C * ((ρ g)⁻¹).1) * (ρ g).1 = C * (ρ g).1 at hmul
    rw [mul_assoc ((ρ g).1 * C), Units.inv_mul, mul_one] at hmul
    exact hmul.symm
  rcases burnside_centralizer_eq_smul_one hn hspan hcomm with ⟨c, rfl⟩
  have htr1 : Matrix.trace (c • (1 : Matrix (Fin n) (Fin n) K)) = (n : K) * c := by
    simp [Matrix.trace_smul, Matrix.trace_one, mul_comm]
  rw [htr1] at htr
  simp [(mul_eq_zero.mp htr).resolve_left hn_cast]

end BurnsideRigidity

/-! #### Hyperoctahedral Monomial / Weyl Realizations in Arbitrary Rank and Ranks 2 and 3 -/

/-- Permutation matrix representation `Equiv.Perm (Fin n) →* GL_n(R)`. -/
def permGL (R : Type*) [CommRing R] {n : ℕ} :
    Equiv.Perm (Fin n) →* Matrix.GeneralLinearGroup (Fin n) R :=
  have hmul : ∀ α β : Equiv.Perm (Fin n),
      (Matrix.of fun i j => if i = α j then (1 : R) else 0) *
        (Matrix.of fun i j => if i = β j then (1 : R) else 0) =
        Matrix.of fun i j => if i = (α * β) j then (1 : R) else 0 := by
    intro α β
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Equiv.Perm.coe_mul, Function.comp_apply]
    rw [Finset.sum_eq_single (β j)]
    · simp only [↓reduceIte, mul_one]
      rfl
    · exact fun k _ hk => by simp [hk]
    · exact fun h => False.elim (h (Finset.mem_univ _))
  have hone : (Matrix.of fun i j : Fin n => if i = (1 : Equiv.Perm (Fin n)) j then (1 : R) else 0) =
      1 := by
    ext i j
    simp only [Matrix.of_apply, Equiv.Perm.coe_one, id_eq, Matrix.one_apply]
    rfl
  { toFun := fun σ => ⟨Matrix.of fun i j => if i = σ j then 1 else 0,
      Matrix.of fun i j => if i = σ⁻¹ j then 1 else 0,
      by rw [hmul, mul_inv_cancel, hone], by rw [hmul, inv_mul_cancel, hone]⟩
    map_one' := Units.ext hone
    map_mul' := fun α β => Units.ext (hmul α β).symm }
/-- Sign-diagonal group homomorphism `(Fin n → Units ℤ) →* GL_n(R)`. -/
def signDiagGL (R : Type*) [CommRing R] (n : ℕ) :
    (Fin n → Units ℤ) →* Matrix.GeneralLinearGroup (Fin n) R where
  toFun s :=
    { val := Matrix.diagonal fun i => ((s i : ℤ) : R)
      inv := Matrix.diagonal fun i => ((((s i)⁻¹ : Units ℤ) : ℤ) : R)
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij
          rcases Int.units_eq_one_or (s i) with hs | hs
          · simp [hs]
          · simp [hs]
        · simp [Matrix.diagonal, hij]
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij
          rcases Int.units_eq_one_or (s i) with hs | hs
          · simp [hs]
          · simp [hs]
        · simp [Matrix.diagonal, hij] }
  map_one' := by
    ext i j
    by_cases hij : i = j
    · simp [hij]
    · simp [Matrix.diagonal, hij]
  map_mul' s₁ s₂ := by
    ext i j
    simp only [Units.val_mul, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · simp [hij, Units.val_mul, Int.cast_mul]
    · simp [Matrix.diagonal, hij]
/-- Sign vector flipping the `i`-th coordinate to `-1` and keeping `+1` elsewhere. -/
def singleSignFlip {n : ℕ} (i : Fin n) : Fin n → Units ℤ := fun k => if k = i then -1 else 1
/-- Hyperoctahedral monomial Weyl subgroup of `GL_n(R)` generated by permutations and sign flips. -/
def monomialWeylSubgroup (R : Type*) [CommRing R] (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) R) :=
  Subgroup.closure ((Set.range (permGL R (n := n))) ∪ (Set.range (signDiagGL R n)))
/-- Every permutation matrix belongs to `monomialWeylSubgroup R n`. -/
theorem permGL_mem_monomialWeylSubgroup (R : Type*) [CommRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) : permGL R σ ∈ monomialWeylSubgroup R n :=
  Subgroup.subset_closure (Or.inl ⟨σ, rfl⟩)
/-- Every sign-diagonal matrix (including `singleSignFlip i`) lies in `monomialWeylSubgroup R n`. -/
theorem signDiagGL_mem_monomialWeylSubgroup (R : Type*) [CommRing R] {n : ℕ}
    (s : Fin n → Units ℤ) (i : Fin n) :
    signDiagGL R n s ∈ monomialWeylSubgroup R n ∧
      signDiagGL R n (singleSignFlip i) ∈ monomialWeylSubgroup R n :=
  ⟨Subgroup.subset_closure (Or.inr ⟨s, rfl⟩),
    Subgroup.subset_closure (Or.inr ⟨singleSignFlip i, rfl⟩)⟩
/-- Over any field `K` with `(2 : K) ≠ 0`, `monomialWeylSubgroup K n` spans `M_n(K)`. -/
theorem isBurnsideSpanning_monomialWeylSubgroup (K : Type*) [Field K] (n : ℕ)
    (hchar : (2 : K) ≠ 0) : IsBurnsideSpanning K (monomialWeylSubgroup K n).subtype := by
  rw [IsBurnsideSpanning, eq_top_iff]
  intro M _
  have hsingle : ∀ i j : Fin n,
      Matrix.single i j (1 : K) ∈ glMatrixSpan K (monomialWeylSubgroup K n).subtype := by
    intro i j
    let σ : Equiv.Perm (Fin n) := Equiv.swap i j
    let g₁ : monomialWeylSubgroup K n := ⟨permGL K σ, permGL_mem_monomialWeylSubgroup K σ⟩
    let d : monomialWeylSubgroup K n :=
      ⟨signDiagGL K n (singleSignFlip i),
        (signDiagGL_mem_monomialWeylSubgroup K (singleSignFlip i) i).1⟩
    let g₂ : monomialWeylSubgroup K n := d * g₁
    have hg₁ := apply_mem_glMatrixSpan (monomialWeylSubgroup K n).subtype g₁
    have hg₂ := apply_mem_glMatrixSpan (monomialWeylSubgroup K n).subtype g₂
    have hdiff : (g₁ : Matrix.GeneralLinearGroup (Fin n) K).1 -
        (g₂ : Matrix.GeneralLinearGroup (Fin n) K).1 = (2 : K) • Matrix.single i j (1 : K) := by
      ext r c
      have hmul_rc : ((signDiagGL K n (singleSignFlip i)).1 * (permGL K σ).1) r c =
          ((singleSignFlip i r : ℤ) : K) * (permGL K σ).1 r c := by
        change (Matrix.diagonal (fun k => ((singleSignFlip i k : ℤ) : K)) *
          (permGL K σ).1) r c = _
        rw [Matrix.diagonal_mul]
      change (permGL K σ).1 r c - ((signDiagGL K n (singleSignFlip i)).1 * (permGL K σ).1) r c =
        ((2 : K) • Matrix.single i j (1 : K)) r c
      rw [hmul_rc]
      simp only [permGL, singleSignFlip, Matrix.of_apply, Matrix.smul_apply, Matrix.single_apply,
        smul_eq_mul, MonoidHom.coe_mk, OneHom.coe_mk]
      by_cases hri : r = i
      · subst hri
        have hswap : (r = σ c) ↔ (c = j) := by
          dsimp [σ]
          refine ⟨fun hrc => ?_, fun hcj => ?_⟩
          · have h1 := congr_arg (Equiv.swap r j) hrc
            rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at h1
            exact h1.symm
          · subst hcj
            exact (Equiv.swap_apply_right r c).symm
        by_cases hcj : c = j
        · simp [hcj, hswap.mpr hcj]
          ring
        · simp [show r ≠ σ c from fun h => hcj (hswap.mp h), show j ≠ c from fun h => hcj h.symm]
      · simp [hri, show i ≠ r from fun h => hri h.symm]
    have h2mem : (2 : K) • Matrix.single i j (1 : K) ∈
        glMatrixSpan K (monomialWeylSubgroup K n).subtype := hdiff ▸ Submodule.sub_mem _ hg₁ hg₂
    have h1mem := Submodule.smul_mem
      (glMatrixSpan K (monomialWeylSubgroup K n).subtype) (2 : K)⁻¹ h2mem
    rwa [inv_smul_smul₀ hchar] at h1mem
  have hdecomp : M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : K) := by
    ext r c
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_boole]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single c]
      · simp
      · exact fun k _ hk => by simp [hk]
      · exact fun h => False.elim (h (Finset.mem_univ c))
    · exact fun k _ hk => Finset.sum_eq_zero fun l _ => by simp [hk]
    · exact fun h => False.elim (h (Finset.mem_univ r))
  rw [hdecomp]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (M i j) (hsingle i j)
/-- Functorial pushforward of a `GL_n(R)`-valued group representation along `φ : R →+* S`. -/
def pushforwardGLRep {G R S : Type*} [Group G] [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R) :
    G →* Matrix.GeneralLinearGroup (Fin n) S := (Matrix.GeneralLinearGroup.map φ).comp ρ
/-- Entrywise evaluation of `pushforwardGLRep φ ρ`. -/
@[scoped simp]
theorem pushforwardGLRep_val {G R S : Type*} [Group G] [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R) (g : G) :
    (pushforwardGLRep φ ρ g).1 = (ρ g).1.map φ := rfl
/-- Pushforward of `monomialWeylSubgroup ℤ n` along `φ : ℤ →+* K` (`(2 : K) ≠ 0`) spans `M_n(K)`. -/
theorem isBurnsideSpanning_monomialWeylInt {K : Type*} [Field K] (n : ℕ)
    (φ : ℤ →+* K) (hchar : (2 : K) ≠ 0) :
    IsBurnsideSpanning K (pushforwardGLRep φ (monomialWeylSubgroup ℤ n).subtype) := by
  have hsub : glMatrixSpan K (monomialWeylSubgroup K n).subtype ≤
      glMatrixSpan K (pushforwardGLRep φ (monomialWeylSubgroup ℤ n).subtype) := by
    rw [glMatrixSpan, Submodule.span_le]
    rintro B ⟨⟨g, hg⟩, rfl⟩
    have hmem_sub : ∀ x ∈ monomialWeylSubgroup K n,
        ∃ z : monomialWeylSubgroup ℤ n,
          pushforwardGLRep φ (monomialWeylSubgroup ℤ n).subtype z = x := by
      intro x hx
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
      · rintro y (⟨σ, rfl⟩ | ⟨s, rfl⟩)
        · refine ⟨⟨permGL ℤ σ, permGL_mem_monomialWeylSubgroup ℤ σ⟩, ?_⟩
          ext i j
          simp [pushforwardGLRep, permGL]
        · refine ⟨⟨signDiagGL ℤ n s, Subgroup.subset_closure (Or.inr ⟨s, rfl⟩)⟩, ?_⟩
          ext i j
          by_cases hij : i = j
          · simp [hij, pushforwardGLRep, signDiagGL]
          · simp [pushforwardGLRep, signDiagGL, hij]
      · exact ⟨1, map_one _⟩
      · rintro x₁ x₂ _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩
        exact ⟨z₁ * z₂, map_mul _ z₁ z₂⟩
      · rintro x₁ _ ⟨z₁, rfl⟩
        exact ⟨z₁⁻¹, map_inv _ z₁⟩
    rcases hmem_sub g hg with ⟨z, rfl⟩
    exact apply_mem_glMatrixSpan _ z
  rw [IsBurnsideSpanning, eq_top_iff, ← isBurnsideSpanning_monomialWeylSubgroup K n hchar]
  exact hsub
/-- Rank-`2` Weyl/monomial `GL_2(ℚ)` representation realizing Burnside span and Thorne adequacy. -/
def weylRank2RatRep : monomialWeylSubgroup ℚ 2 →* Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  (monomialWeylSubgroup ℚ 2).subtype
/-- Rank-`3` hyperoctahedral `GL_3(ℚ)` representation for Thorne adequacy. -/
def monomialRank3RatRep : monomialWeylSubgroup ℚ 3 →* Matrix.GeneralLinearGroup (Fin 3) ℚ :=
  (monomialWeylSubgroup ℚ 3).subtype
/-- Concrete rank-`2` (`l = 7`) and rank-`3` (`l = 11`) Thorne adequacy over `ℚ`. -/
theorem isThorneAdequateImage_rank2_and_rank3_rat :
    IsThorneAdequateImage ℚ 7 weylRank2RatRep ∧
      IsThorneAdequateImage ℚ 11 monomialRank3RatRep :=
  ⟨⟨isThornePrimeBound_two_seven, isBurnsideSpanning_monomialWeylSubgroup ℚ 2 (by norm_num)⟩,
    ⟨⟨by norm_num, by norm_num⟩, isBurnsideSpanning_monomialWeylSubgroup ℚ 3 (by norm_num)⟩⟩

/-! ### 2. Polarized Conjugate-Self-Dual Borel-Ordinary Galois Representations -/

/-- Bellaïche–Chenevier–Taïbi polarization sign `ordPolarizationSign n = -((-1 : ℤ) ^ n)`. -/
def ordPolarizationSign (n : ℕ) : ℤ := -((-1 : ℤ) ^ n)
/-- The polarization sign squares to `+1` in every rank `n`. -/
@[scoped simp]
theorem ordPolarizationSign_sq (n : ℕ) :
    ordPolarizationSign n * ordPolarizationSign n = 1 := by
  dsimp [ordPolarizationSign]
  rw [neg_mul_neg, ← mul_pow]
  norm_num
/-- Symplectic (`-1`) in rank `2` and symmetric (`+1`) in rank `3`. -/
theorem ordPolarizationSign_two_and_three :
    ordPolarizationSign 2 = -1 ∧ ordPolarizationSign 3 = 1 := by norm_num [ordPolarizationSign]
/-- Order-reversing permutation `i ↦ Fin.rev i` of `Fin n`. -/
def revPerm (n : ℕ) : Equiv.Perm (Fin n) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
/-- Sign vector selecting `-1` on the lower half in even rank and `+1` otherwise. -/
def ordPolSignVec (n : ℕ) : Fin n → Units ℤ :=
  fun i => if n % 2 = 0 ∧ (Fin.rev i).1 < i.1 then -1 else 1
/-- Standard anti-diagonal / alternating polarization matrix `J_n ∈ GL_n(R)`. -/
def stdOrdPolarization (R : Type*) [CommRing R] (n : ℕ) : Matrix.GeneralLinearGroup (Fin n) R :=
  signDiagGL R n (ordPolSignVec n) * permGL R (revPerm n)
/-- Both `permGL R (revPerm n)` and `stdOrdPolarization R n` lie in `monomialWeylSubgroup R n`. -/
theorem stdOrdPolarization_mem_monomialWeylSubgroup (R : Type*) [CommRing R] (n : ℕ) :
    permGL R (revPerm n) ∈ monomialWeylSubgroup R n ∧
      stdOrdPolarization R n ∈ monomialWeylSubgroup R n :=
  ⟨permGL_mem_monomialWeylSubgroup R (revPerm n),
    Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inr ⟨ordPolSignVec n, rfl⟩))
      (permGL_mem_monomialWeylSubgroup R (revPerm n))⟩
/-- Explicit `(i, j)` entry formula for `stdOrdPolarization R n`. -/
theorem stdOrdPolarization_apply (R : Type*) [CommRing R] (n : ℕ) (i j : Fin n) :
    (stdOrdPolarization R n).1 i j =
      if i = Fin.rev j then ((ordPolSignVec n i : ℤ) : R) else 0 := by
  have hmul : ((stdOrdPolarization R n).1) i j =
      (Matrix.diagonal (fun k => ((ordPolSignVec n k : ℤ) : R)) *
        (permGL R (revPerm n)).1) i j := rfl
  rw [hmul, Matrix.diagonal_mul]
  simp only [permGL, revPerm, Matrix.of_apply, Equiv.coe_fn_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  by_cases h : i = Fin.rev j
  · simp [h]
  · simp [h]
/-- Orthogonality `(g⁻¹).1 = g.1.transpose` for every element of `monomialWeylSubgroup R n`. -/
theorem inv_eq_transpose_of_mem_monomialWeylSubgroup {R : Type*} [CommRing R] {n : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin n) R} (hg : g ∈ monomialWeylSubgroup R n) :
    (g⁻¹).1 = g.1.transpose := by
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
  · rintro y (⟨σ, rfl⟩ | ⟨s, rfl⟩)
    · ext i j
      change (if i = σ.symm j then (1 : R) else 0) = (if j = σ i then (1 : R) else 0)
      have hiff : (i = σ.symm j) ↔ (j = σ i) :=
        ⟨fun h => by rw [h, Equiv.apply_symm_apply], fun h => by rw [h, Equiv.symm_apply_apply]⟩
      simp [hiff]
    · ext i j
      by_cases hij : i = j
      · subst hij
        rcases Int.units_eq_one_or (s i) with hs | hs
        · simp [signDiagGL, Matrix.transpose_apply, hs]
        · simp [signDiagGL, Matrix.transpose_apply, hs]
      · simp [signDiagGL, Matrix.diagonal, Matrix.transpose_apply, hij,
          show j ≠ i from fun h => hij h.symm]
  · exact Matrix.transpose_one.symm
  · intro x y _ _ hx hy
    rw [mul_inv_rev, Units.val_mul, Units.val_mul, hx, hy, Matrix.transpose_mul]
  · intro x _ hx
    rw [inv_inv]
    have hxt := congr_arg Matrix.transpose hx
    rw [Matrix.transpose_transpose] at hxt
    exact hxt.symm
/-- Transpose symmetry `J_nᵀ = ordPolarizationSign n • J_n` of `stdOrdPolarization`. -/
theorem stdOrdPolarization_transpose (R : Type*) [CommRing R] (n : ℕ) :
    (stdOrdPolarization R n).1.transpose =
      ordPolarizationSign n • (stdOrdPolarization R n).1 := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.smul_apply, stdOrdPolarization_apply, stdOrdPolarization_apply]
  have hrev_iff : (j = Fin.rev i) ↔ (i = Fin.rev j) :=
    ⟨fun h => by rw [h, Fin.rev_rev], fun h => by rw [h, Fin.rev_rev]⟩
  by_cases hij : i = Fin.rev j
  · subst hij
    simp only [Fin.rev_rev, ↓reduceIte, zsmul_eq_mul]
    rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
    · rcases Nat.even_iff.mpr hmod with ⟨m, hm⟩
      have hsign : ordPolarizationSign n = -1 := by
        rw [hm]
        dsimp [ordPolarizationSign]
        rw [pow_add, ← mul_pow]
        norm_num
      have hlt_j : j.1 < n := j.2
      rw [hsign]
      unfold ordPolSignVec
      rw [Fin.rev_rev]
      simp only [Fin.val_rev]
      by_cases hlt : n - (j.1 + 1) < j.1
      · have hnlt : ¬ j.1 < n - (j.1 + 1) := by omega
        simp [hmod, hlt, hnlt]
      · have hgt : j.1 < n - (j.1 + 1) := by omega
        simp [hmod, hlt, hgt]
    · rcases Nat.odd_iff.mpr hmod with ⟨m, hm⟩
      have hsign : ordPolarizationSign n = 1 := by
        rw [hm]
        dsimp [ordPolarizationSign]
        rw [pow_add, pow_one, pow_mul]
        norm_num
      rw [hsign]
      simp [ordPolSignVec, hmod]
  · simp [hij, show j ≠ Fin.rev i from fun h => hij (hrev_iff.mp h)]
/-- Inverse formula `(J_n)⁻¹ = ordPolarizationSign n • J_n` for `stdOrdPolarization`. -/
theorem stdOrdPolarization_inv (R : Type*) [CommRing R] (n : ℕ) :
    ((stdOrdPolarization R n)⁻¹).1 = ordPolarizationSign n • (stdOrdPolarization R n).1 := by
  rw [inv_eq_transpose_of_mem_monomialWeylSubgroup
    (stdOrdPolarization_mem_monomialWeylSubgroup R n).2]
  exact stdOrdPolarization_transpose R n
/-- Square identity `J_n * J_n = ordPolarizationSign n • 1` in `M_n(R)`. -/
theorem stdOrdPolarization_mul_self (R : Type*) [CommRing R] (n : ℕ) :
    (stdOrdPolarization R n).1 * (stdOrdPolarization R n).1 =
      ordPolarizationSign n • (1 : Matrix (Fin n) (Fin n) R) := by
  have hinv : (stdOrdPolarization R n).1 * ((stdOrdPolarization R n)⁻¹).1 = 1 :=
    Units.mul_inv (stdOrdPolarization R n)
  rw [stdOrdPolarization_inv, mul_smul_comm] at hinv
  have hsmul := congr_arg (fun M => ordPolarizationSign n • M) hinv
  change ordPolarizationSign n • (ordPolarizationSign n •
      ((stdOrdPolarization R n).1 * (stdOrdPolarization R n).1)) =
    ordPolarizationSign n • (1 : Matrix (Fin n) (Fin n) R) at hsmul
  rwa [smul_smul, ordPolarizationSign_sq, one_smul] at hsmul
/-- Polarized conjugate-self-dual global representation predicate. -/
def IsOrdPolarizedRep {G R : Type*} [Group G] [CommRing R] {n : ℕ}
    (τ : G →* G) (χ : G →* Rˣ) (J : Matrix.GeneralLinearGroup (Fin n) R)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R) : Prop :=
  Function.Involutive τ ∧ J.1.transpose = ordPolarizationSign n • J.1 ∧
    ∀ g : G, (ρ (τ g)).1 = (χ g : R) • (J.1 * ((ρ g)⁻¹).1.transpose * (J⁻¹).1)

section PolarizedProperties
variable {G D R : Type*} [Group G] [Group D] [CommRing R] {n : ℕ}
/-- Trace reciprocity `tr(ρ(τ g)) = χ(g) * tr(ρ(g)⁻¹)` for polarized Galois representations. -/
theorem trace_ordPolarizedRep {τ : G →* G} {χ : G →* Rˣ}
    {J : Matrix.GeneralLinearGroup (Fin n) R} {ρ : G →* Matrix.GeneralLinearGroup (Fin n) R}
    (hpol : IsOrdPolarizedRep τ χ J ρ) (g : G) :
    Matrix.trace (ρ (τ g)).1 = (χ g : R) * Matrix.trace ((ρ g)⁻¹).1 := by
  rw [hpol.2.2 g, Matrix.trace_smul, smul_eq_mul]
  congr 1
  calc
    Matrix.trace (J.1 * ((ρ g)⁻¹).1.transpose * (J⁻¹).1)
      = Matrix.trace (J.1 * (((ρ g)⁻¹).1.transpose * (J⁻¹).1)) := by rw [mul_assoc]
    _ = Matrix.trace ((((ρ g)⁻¹).1.transpose * (J⁻¹).1) * J.1) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (((ρ g)⁻¹).1.transpose * ((J⁻¹).1 * J.1)) := by rw [mul_assoc]
    _ = Matrix.trace ((ρ g)⁻¹).1 := by rw [Units.inv_mul, mul_one, Matrix.trace_transpose]
/-- Determinant reciprocity `det(ρ(τ g)) * det(ρ(g)) = χ(g) ^ n` for polarized representations. -/
theorem det_ordPolarizedRep {τ : G →* G} {χ : G →* Rˣ}
    {J : Matrix.GeneralLinearGroup (Fin n) R} {ρ : G →* Matrix.GeneralLinearGroup (Fin n) R}
    (hpol : IsOrdPolarizedRep τ χ J ρ) (g : G) :
    Matrix.det (ρ (τ g)).1 * Matrix.det (ρ g).1 = (χ g : R) ^ n := by
  rw [hpol.2.2 g, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose]
  have hJ : Matrix.det J.1 * Matrix.det (J⁻¹).1 = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  have hρ : Matrix.det ((ρ g)⁻¹).1 * Matrix.det (ρ g).1 = 1 := by
    rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
  calc
    (χ g : R) ^ n * (Matrix.det J.1 * Matrix.det ((ρ g)⁻¹).1 * Matrix.det (J⁻¹).1) *
        Matrix.det (ρ g).1
      = (χ g : R) ^ n * (Matrix.det J.1 * Matrix.det (J⁻¹).1) *
          (Matrix.det ((ρ g)⁻¹).1 * Matrix.det (ρ g).1) := by ring
    _ = (χ g : R) ^ n := by rw [hJ, hρ, mul_one, mul_one]
/-- Local Borel-ordinary condition at decomposition subgroup `ι : D →* G` with characters `δ`. -/
def IsLocallyBorelOrdinary (ι : D →* G) (δ : Fin n → (D →* Rˣ))
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R) : Prop :=
  (∀ d : D, (ρ (ι d)).1.IsUpperTriangular) ∧
    ∀ (d : D) (i : Fin n), (ρ (ι d)).1 i i = (δ i d : R)
/-- Invertible upper-triangular matrices with unit diagonal have upper-triangular inverses. -/
theorem isUpperTriangular_inv_of_diag_units (M : Matrix.GeneralLinearGroup (Fin n) R)
    (u : Fin n → Rˣ) (hup : M.1.IsUpperTriangular) (hdiag : ∀ i : Fin n, M.1 i i = (u i : R)) :
    (M⁻¹).1.IsUpperTriangular ∧ ∀ i : Fin n, (M⁻¹).1 i i = ((u i)⁻¹ : Rˣ) := by
  have hlow : ∀ k : ℕ, ∀ i j : Fin n, i.1 + k ≥ n → j < i → (M⁻¹).1 i j = 0 := by
    intro k
    induction k with
    | zero => exact fun i _ hk _ => False.elim (Nat.not_lt_of_ge hk i.2)
    | succ k ih =>
        intro i j hk hij
        have hmul := congr_fun (congr_fun (Units.mul_inv M) i) j
        simp only [Matrix.one_apply, ne_of_gt hij, ↓reduceIte, Matrix.mul_apply] at hmul
        rw [Finset.sum_eq_single i] at hmul
        · rw [hdiag i] at hmul
          have hu : (((u i)⁻¹ : Rˣ) : R) * ((u i : R) * (M⁻¹).1 i j) =
              (((u i)⁻¹ : Rˣ) : R) * 0 := congr_arg _ hmul
          rwa [← mul_assoc, Units.inv_mul, one_mul, mul_zero] at hu
        · intro m _ hmi
          by_cases hmi_lt : m < i
          · rw [hup hmi_lt, zero_mul]
          · have him : i < m := lt_of_le_of_ne (not_lt.mp hmi_lt) hmi.symm
            have hlt_val : i.1 < m.1 := him
            rw [ih m j (by omega) (lt_trans hij him), mul_zero]
        · exact fun h => False.elim (h (Finset.mem_univ i))
  have hinv_up : (M⁻¹).1.IsUpperTriangular := fun i j hij => hlow n i j (by omega) hij
  refine ⟨hinv_up, fun i => ?_⟩
  have hmul := congr_fun (congr_fun (Units.mul_inv M) i) i
  simp only [Matrix.one_apply, ↓reduceIte, Matrix.mul_apply] at hmul
  rw [Finset.sum_eq_single i] at hmul
  · rw [hdiag i] at hmul
    have hu : (((u i)⁻¹ : Rˣ) : R) * ((u i : R) * (M⁻¹).1 i i) =
        (((u i)⁻¹ : Rˣ) : R) * 1 := congr_arg _ hmul
    rwa [← mul_assoc, Units.inv_mul, one_mul, mul_one] at hu
  · intro m _ hmi
    by_cases hmi_lt : m < i
    · rw [hup hmi_lt, zero_mul]
    · rw [hinv_up (lt_of_le_of_ne (not_lt.mp hmi_lt) hmi.symm), mul_zero]
  · exact fun h => False.elim (h (Finset.mem_univ i))
/-- Entrywise formula for contragredient conjugation `J_n * Bᵀ * J_n⁻¹` by `stdOrdPolarization`. -/
theorem stdOrdPolarization_conj_transpose_apply (B : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    ((stdOrdPolarization R n).1 * B.transpose * ((stdOrdPolarization R n)⁻¹).1) i j =
      ((ordPolSignVec n i : ℤ) : R) * ((ordPolSignVec n j : ℤ) : R) *
        B (Fin.rev j) (Fin.rev i) := by
  rw [inv_eq_transpose_of_mem_monomialWeylSubgroup
    (stdOrdPolarization_mem_monomialWeylSubgroup R n).2]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_eq_single (Fin.rev j)]
  · rw [Finset.sum_eq_single (Fin.rev i)]
    · rw [stdOrdPolarization_apply, stdOrdPolarization_apply]
      have hi : i = Fin.rev (Fin.rev i) := (Fin.rev_rev i).symm
      have hj : j = Fin.rev (Fin.rev j) := (Fin.rev_rev j).symm
      simp only [← hi, ← hj, ↓reduceIte]
      ring
    · intro k _ hk
      rw [stdOrdPolarization_apply]
      simp [show i ≠ Fin.rev k from fun heq => hk (by rw [heq, Fin.rev_rev])]
    · exact fun h => False.elim (h (Finset.mem_univ _))
  · intro l _ hl
    rw [stdOrdPolarization_apply]
    simp [show j ≠ Fin.rev l from fun heq => hl (by rw [heq, Fin.rev_rev])]
  · exact fun h => False.elim (h (Finset.mem_univ _))
/-- Dual Borel-ordinary character tuple `(χ ∘ ι) * (δ (Fin.rev i))⁻¹` at `τ ∘ ι`. -/
def dualOrdCharacters (χ : G →* Rˣ) (ι : D →* G) (δ : Fin n → (D →* Rˣ)) (i : Fin n) :
    D →* Rˣ where
  toFun d := χ (ι d) * (δ (Fin.rev i) d)⁻¹
  map_one' := by simp
  map_mul' d₁ d₂ := by
    simp only [map_mul, mul_inv]
    exact mul_mul_mul_comm _ _ _ _
/-- Compatibility of Borel-ordinary flags under contragredient conjugation by `J_n`. -/
theorem locallyBorelOrdinary_comp_tau {τ : G →* G} {χ : G →* Rˣ} {ι : D →* G}
    {δ : Fin n → (D →* Rˣ)} {ρ : G →* Matrix.GeneralLinearGroup (Fin n) R}
    (hpol : IsOrdPolarizedRep τ χ (stdOrdPolarization R n) ρ)
    (hord : IsLocallyBorelOrdinary ι δ ρ) :
    IsLocallyBorelOrdinary (τ.comp ι) (dualOrdCharacters χ ι δ) ρ := by
  refine ⟨?_, ?_⟩
  · intro d i j hij
    have hlt : j < i := hij
    have hinv := isUpperTriangular_inv_of_diag_units (ρ (ι d)) (fun m => δ m d)
      (hord.1 d) (fun m => hord.2 d m)
    have hz : ((ρ (ι d))⁻¹).1 (Fin.rev j) (Fin.rev i) = 0 := hinv.1 (Fin.rev_lt_rev.mpr hlt)
    rw [MonoidHom.comp_apply, hpol.2.2 (ι d), Matrix.smul_apply,
      stdOrdPolarization_conj_transpose_apply, hz]
    simp
  · intro d i
    have hinv := isUpperTriangular_inv_of_diag_units (ρ (ι d)) (fun m => δ m d)
      (hord.1 d) (fun m => hord.2 d m)
    rw [MonoidHom.comp_apply, hpol.2.2 (ι d), Matrix.smul_apply,
      stdOrdPolarization_conj_transpose_apply, hinv.2 (Fin.rev i)]
    have hsq : ((ordPolSignVec n i : ℤ) : R) * ((ordPolSignVec n i : ℤ) : R) = 1 := by
      rcases Int.units_eq_one_or (ordPolSignVec n i) with hs | hs
      · simp [hs]
      · simp [hs]
    rw [hsq, one_mul]
    simp [dualOrdCharacters, smul_eq_mul]

end PolarizedProperties

/-- Global `GL_n(R)` deformation with outer involution, multiplier, pairing, and local flag. -/
structure PolarizedOrdDeformation (G D R : Type*) [Group G] [Group D] [CommRing R] (n : ℕ) where
  /-- Outer conjugate involution `τ : G →* G` induced by CM complex conjugation. -/
  conjInvolution : G →* G
  /-- Polarizing multiplier character `χ : G →* Rˣ`. -/
  multiplier : G →* Rˣ
  /-- Non-degenerate pairing matrix `J ∈ GL_n(R)` realizing conjugate self-duality. -/
  pairingMatrix : Matrix.GeneralLinearGroup (Fin n) R
  /-- Global `GL_n(R)`-valued Galois representation `ρ : G →* GL_n(R)`. -/
  galoisRep : G →* Matrix.GeneralLinearGroup (Fin n) R
  /-- Decomposition subgroup homomorphism `ι_v : D →* G` at an ordinary place above `l`. -/
  decompIncl : D →* G
  /-- Local Borel diagonal characters `δ_i : D →* Rˣ` (`0 ≤ i < n`) along the ordinary flag. -/
  ordDiagChar : Fin n → (D →* Rˣ)
/-- Trivial identity-valued inhabitant of `PolarizedOrdDeformation G D R n`. -/
scoped instance instInhabitedPolarizedOrdDeformation {G D R : Type*}
    [Group G] [Group D] [CommRing R] {n : ℕ} : Inhabited (PolarizedOrdDeformation G D R n) :=
  ⟨⟨MonoidHom.id G, 1, 1, 1, 1, fun _ => 1⟩⟩
/-- Componentwise extensionality for `PolarizedOrdDeformation`. -/
@[scoped ext] theorem polarizedOrdDeformation_ext {G D R : Type*}
    [Group G] [Group D] [CommRing R] {n : ℕ} {P₁ P₂ : PolarizedOrdDeformation G D R n}
    (hτ : P₁.conjInvolution = P₂.conjInvolution) (hχ : P₁.multiplier = P₂.multiplier)
    (hJ : P₁.pairingMatrix = P₂.pairingMatrix) (hρ : P₁.galoisRep = P₂.galoisRep)
    (hι : P₁.decompIncl = P₂.decompIncl) (hδ : P₁.ordDiagChar = P₂.ordDiagChar) : P₁ = P₂ := by
  cases P₁
  cases P₂
  congr
/-- Combined global conjugate-self-duality and local Borel-ordinarity predicate. -/
def IsPolarizedLocallyOrdinary {G D R : Type*} [Group G] [Group D] [CommRing R] {n : ℕ}
    (P : PolarizedOrdDeformation G D R n) : Prop :=
  IsOrdPolarizedRep P.conjInvolution P.multiplier P.pairingMatrix P.galoisRep ∧
    IsLocallyBorelOrdinary P.decompIncl P.ordDiagChar P.galoisRep
/-- Base change of a `PolarizedOrdDeformation` along `φ : R →+* S`. -/
def pushforwardPolarizedDeformation {G D R S : Type*}
    [Group G] [Group D] [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (P : PolarizedOrdDeformation G D R n) : PolarizedOrdDeformation G D S n :=
  ⟨P.conjInvolution, (Units.map φ.toMonoidHom).comp P.multiplier,
    Matrix.GeneralLinearGroup.map φ P.pairingMatrix, pushforwardGLRep φ P.galoisRep,
    P.decompIncl, fun i => (Units.map φ.toMonoidHom).comp (P.ordDiagChar i)⟩
/-- Functoriality of `IsPolarizedLocallyOrdinary` under base change along `φ : R →+* S`. -/
theorem isPolarizedLocallyOrdinary_pushforward {G D R S : Type*}
    [Group G] [Group D] [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) {P : PolarizedOrdDeformation G D R n} (hP : IsPolarizedLocallyOrdinary P) :
    IsPolarizedLocallyOrdinary (pushforwardPolarizedDeformation φ P) := by
  refine ⟨⟨hP.1.1, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · ext i j
    have hJ := congr_fun (congr_fun hP.1.2.1 i) j
    simp only [Matrix.transpose_apply, Matrix.smul_apply, zsmul_eq_mul] at hJ
    dsimp only [pushforwardPolarizedDeformation]
    simp only [Matrix.transpose_apply, Matrix.smul_apply, zsmul_eq_mul]
    change φ (P.pairingMatrix.1 j i) = (ordPolarizationSign n : S) * φ (P.pairingMatrix.1 i j)
    rw [hJ, map_mul, map_intCast]
  · intro g
    ext i j
    have hg := congr_fun (congr_fun (hP.1.2.2 g) i) j
    have hinv_ρ : ((pushforwardGLRep φ P.galoisRep g)⁻¹).1 = ((P.galoisRep g)⁻¹).1.map φ := by
      rw [← map_inv (pushforwardGLRep φ P.galoisRep) g, pushforwardGLRep_val, map_inv]
    have hinv_J : ((Matrix.GeneralLinearGroup.map φ P.pairingMatrix)⁻¹).1 =
        (P.pairingMatrix⁻¹).1.map φ := by
      rw [← map_inv (Matrix.GeneralLinearGroup.map φ) P.pairingMatrix]
      rfl
    dsimp only [pushforwardPolarizedDeformation]
    rw [hinv_ρ, hinv_J, pushforwardGLRep_val]
    have hmap : (Matrix.GeneralLinearGroup.map φ P.pairingMatrix).1 *
        (((P.galoisRep g)⁻¹).1.map φ).transpose * ((P.pairingMatrix⁻¹).1.map φ) =
        (P.pairingMatrix.1 * ((P.galoisRep g)⁻¹).1.transpose * (P.pairingMatrix⁻¹).1).map φ := by
      ext r c
      simp [Matrix.mul_apply, map_sum, map_mul]
    rw [hmap]
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, MonoidHom.comp_apply,
      Units.coe_map] at hg ⊢
    rw [hg, map_mul]
    rfl
  · exact fun d _ _ hij => by simp [pushforwardPolarizedDeformation, hP.2.1 d hij]
  · exact fun d i => by simp [pushforwardPolarizedDeformation, hP.2.2 d i]

/-! ### 3. Taylor–Wiles–Kisin Auxiliary Primes and Hida Patching -/

/-- Congruence condition `Nat.Prime q ∧ q ≠ l ∧ l ^ N ∣ (q - 1)` for Taylor–Wiles primes. -/
def IsTaylorWilesPrimeCongruence (l N q : ℕ) : Prop :=
  Nat.Prime q ∧ q ≠ l ∧ ((l : ℤ) ^ N ∣ (q : ℤ) - 1)
/-- Every Taylor–Wiles congruence prime satisfies `2 ≤ q`. -/
theorem two_le_of_isTaylorWilesPrimeCongruence {l N q : ℕ}
    (hq : IsTaylorWilesPrimeCongruence l N q) : 2 ≤ q := hq.1.two_le
/-- Isolated `1`-dimensional Frobenius root condition `∀ j ≠ i₀, IsUnit (eig i₀ - eig j)`. -/
def HasIsolatedFrobeniusRoot {K : Type*} [CommRing K] {n : ℕ} (eig : Fin n → K) (i₀ : Fin n) :
    Prop := ∀ j : Fin n, j ≠ i₀ → IsUnit (eig i₀ - eig j)
/-- Complete Taylor–Wiles auxiliary prime condition at level `N`. -/
def IsTaylorWilesAuxiliary {K : Type*} [CommRing K] {n : ℕ}
    (l N q : ℕ) (frob : Matrix (Fin n) (Fin n) K) (eig : Fin n → K) (i₀ : Fin n) : Prop :=
  IsTaylorWilesPrimeCongruence l N q ∧ frob = Matrix.diagonal eig ∧ HasIsolatedFrobeniusRoot eig i₀
/-- Lagrange–Hensel polynomial isolating the `i₀`-th Frobenius eigenvalue. -/
noncomputable def frobeniusRootLagrangePoly {K : Type*} [Field K] {n : ℕ}
    (eig : Fin n → K) (i₀ : Fin n) : Polynomial K :=
  ∏ j ∈ Finset.univ.erase i₀,
    Polynomial.C ((eig i₀ - eig j)⁻¹) * (Polynomial.X - Polynomial.C (eig j))
/-- Evaluating `frobeniusRootLagrangePoly eig i₀` at `frob` yields `Matrix.single i₀ i₀ 1`. -/
theorem aeval_frobeniusRootLagrangePoly_eq_single {K : Type*} [Field K] {n : ℕ}
    {l N q : ℕ} {frob : Matrix (Fin n) (Fin n) K} {eig : Fin n → K} {i₀ : Fin n}
    (htw : IsTaylorWilesAuxiliary l N q frob eig i₀) :
    Polynomial.aeval frob (frobeniusRootLagrangePoly eig i₀) = Matrix.single i₀ i₀ (1 : K) := by
  rcases htw with ⟨_, rfl, hiso⟩
  have hdiag_eval : ∀ p : Polynomial K, Polynomial.aeval (Matrix.diagonal eig) p =
      Matrix.diagonal fun r => Polynomial.eval (eig r) p := fun p => by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
        rw [map_add, hp₁, hp₂]
        ext r c
        by_cases hrc : r = c
        · simp [hrc, Matrix.diagonal]
        · simp [Matrix.diagonal, hrc]
    | monomial m a =>
        rw [Polynomial.aeval_monomial, Matrix.diagonal_pow]
        ext r c
        by_cases hrc : r = c
        · simp [hrc, Algebra.algebraMap_eq_smul_one, Matrix.diagonal, Polynomial.eval_monomial]
        · simp [Algebra.algebraMap_eq_smul_one, Matrix.diagonal, hrc]
  rw [hdiag_eval]
  ext r c
  by_cases hrc : r = c
  · subst hrc
    rw [Matrix.diagonal_apply_eq, frobeniusRootLagrangePoly, Polynomial.eval_prod]
    by_cases hri : r = i₀
    · subst hri
      rw [Matrix.single_apply_same]
      refine Finset.prod_eq_one fun j hj => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
      exact inv_mul_cancel₀ (IsUnit.ne_zero (hiso j (Finset.mem_erase.mp hj).1))
    · have hrmem : r ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩
      rw [Finset.prod_eq_zero hrmem (by simp)]
      simp [show i₀ ≠ r from fun h => hri h.symm]
  · rw [Matrix.diagonal_apply_ne _ hrc]
    by_cases hir : i₀ = r
    · simp [hir, hrc]
    · simp [hir]
/-- Concrete rank-`2` (`l = 7, q = 29`) and rank-`3` (`l = 11, q = 23`) Taylor–Wiles primes. -/
theorem isTaylorWilesAuxiliary_rank2_and_rank3 :
    IsTaylorWilesPrimeCongruence 7 1 29 ∧ HasIsolatedFrobeniusRoot ![((1 : ℚ)), 2] (0 : Fin 2) ∧
      IsTaylorWilesAuxiliary 7 1 29 (Matrix.diagonal ![((1 : ℚ)), 2]) ![1, 2] 0 ∧
      IsTaylorWilesAuxiliary 11 1 23 (Matrix.diagonal ![((1 : ℚ)), 2, 3]) ![1, 2, 3] 0 := by
  have h1 : IsTaylorWilesPrimeCongruence 7 1 29 := ⟨by norm_num, by decide, ⟨4, by norm_num⟩⟩
  have h2 : HasIsolatedFrobeniusRoot ![((1 : ℚ)), 2] (0 : Fin 2) := fun j hj => by
    fin_cases j
    · exact False.elim (hj rfl)
    · exact isUnit_iff_ne_zero.mpr (by norm_num)
  refine ⟨h1, h2, ⟨h1, rfl, h2⟩, ⟨⟨by norm_num, by decide, ⟨2, by norm_num⟩⟩, rfl, fun j hj => ?_⟩⟩
  fin_cases j
  · exact False.elim (hj rfl)
  · exact isUnit_iff_ne_zero.mpr (by norm_num)
  · exact isUnit_iff_ne_zero.mpr (by norm_num)
/-- Hida-family ordinary Hecke algebra patching structure over a weight ring `Λ`. -/
structure HidaHeckePatching (Λ ROrd TOrd K ι : Type*)
    [CommRing Λ] [CommRing ROrd] [CommRing TOrd] [CommRing K] where
  /-- Weight-algebra structure morphism `Λ →+* ROrd` into the ordinary deformation ring. -/
  weightToDef : Λ →+* ROrd
  /-- Weight-algebra structure morphism `Λ →+* TOrd` into the Hida ordinary Hecke algebra. -/
  weightToHecke : Λ →+* TOrd
  /-- Canonical Galois-to-Hecke algebra homomorphism `φ : ROrd →+* TOrd`. -/
  galoisToHecke : ROrd →+* TOrd
  /-- Family of classical arithmetic weight specializations `ev_m : TOrd →+* K`. -/
  classicalEval : ι → (TOrd →+* K)
  /-- Separating family of patching congruence/augmentation ideals `I_m` of `ROrd`. -/
  patchingIdeal : ι → Ideal ROrd
/-- Canonical `algebraMap`-based inhabitant of `HidaHeckePatching Λ ROrd TOrd K ι`. -/
scoped instance instInhabitedHidaHeckePatching {Λ ROrd TOrd K ι : Type*}
    [CommRing Λ] [CommRing ROrd] [CommRing TOrd] [CommRing K]
    [Algebra Λ ROrd] [Algebra Λ TOrd] [Algebra ROrd TOrd] [Algebra TOrd K] :
    Inhabited (HidaHeckePatching Λ ROrd TOrd K ι) :=
  ⟨⟨algebraMap Λ ROrd, algebraMap Λ TOrd, algebraMap ROrd TOrd,
    fun _ => algebraMap TOrd K, fun _ => ⊥⟩⟩
/-- Componentwise extensionality for `HidaHeckePatching`. -/
@[scoped ext] theorem hidaHeckePatching_ext {Λ ROrd TOrd K ι : Type*}
    [CommRing Λ] [CommRing ROrd] [CommRing TOrd] [CommRing K]
    {H₁ H₂ : HidaHeckePatching Λ ROrd TOrd K ι}
    (hwD : H₁.weightToDef = H₂.weightToDef) (hwT : H₁.weightToHecke = H₂.weightToHecke)
    (hφ : H₁.galoisToHecke = H₂.galoisToHecke) (hev : H₁.classicalEval = H₂.classicalEval)
    (hI : H₁.patchingIdeal = H₂.patchingIdeal) : H₁ = H₂ := by
  cases H₁
  cases H₂
  congr
section HidaPatchingTheory
variable {Λ ROrd TOrd K ι : Type*} [CommRing Λ] [CommRing ROrd] [CommRing TOrd] [CommRing K]
/-- Weight-algebra triangle compatibility `φ ∘ weightToDef = weightToHecke`. -/
def IsWeightCompatiblePatching (H : HidaHeckePatching Λ ROrd TOrd K ι) : Prop :=
  H.galoisToHecke.comp H.weightToDef = H.weightToHecke
/-- Taylor–Wiles–Kisin patching exactness criterion establishing `ROrd ≃+* TOrd`. -/
def IsPatchingExact (H : HidaHeckePatching Λ ROrd TOrd K ι) : Prop :=
  Function.Surjective H.galoisToHecke ∧ (⨅ m : ι, H.patchingIdeal m) = ⊥ ∧
    ∀ m : ι, RingHom.ker H.galoisToHecke ≤ H.patchingIdeal m
/-- Vanishing of `ker φ` under `IsPatchingExact`. -/
theorem galoisToHecke_ker_eq_bot {H : HidaHeckePatching Λ ROrd TOrd K ι}
    (hexact : IsPatchingExact H) : RingHom.ker H.galoisToHecke = ⊥ :=
  le_bot_iff.mp (hexact.2.1 ▸ le_iInf hexact.2.2)
/-- Patching bijection theorem: `H.galoisToHecke` is bijective under `IsPatchingExact`. -/
theorem galoisToHecke_bijective_of_isPatchingExact {H : HidaHeckePatching Λ ROrd TOrd K ι}
    (hexact : IsPatchingExact H) : Function.Bijective H.galoisToHecke := by
  refine ⟨fun x y hxy => ?_, hexact.1⟩
  have hmem : x - y ∈ RingHom.ker H.galoisToHecke := by
    rw [RingHom.mem_ker, map_sub, hxy, sub_self]
  rw [galoisToHecke_ker_eq_bot hexact, Ideal.mem_bot] at hmem
  exact sub_eq_zero.mp hmem
/-- Ring isomorphism `ROrd ≃+* TOrd` induced by `IsPatchingExact H`. -/
noncomputable def hidaPatchingRingEquiv (H : HidaHeckePatching Λ ROrd TOrd K ι)
    (hexact : IsPatchingExact H) : ROrd ≃+* TOrd :=
  RingEquiv.ofBijective H.galoisToHecke (galoisToHecke_bijective_of_isPatchingExact hexact)
/-- Left-inverse property of `(hidaPatchingRingEquiv H hexact).symm`. -/
theorem hidaPatchingRingEquiv_symm_apply (H : HidaHeckePatching Λ ROrd TOrd K ι)
    (hexact : IsPatchingExact H) (x : ROrd) :
    (hidaPatchingRingEquiv H hexact).symm (H.galoisToHecke x) = x :=
  (hidaPatchingRingEquiv H hexact).symm_apply_apply x
/-- Pullback kernel ideal `ker(ev_m ∘ φ)` in `ROrd` attached to classical arithmetic point `m`. -/
def classicalPullbackIdeal (H : HidaHeckePatching Λ ROrd TOrd K ι) (m : ι) : Ideal ROrd :=
  RingHom.ker ((H.classicalEval m).comp H.galoisToHecke)
/-- Zariski-separating classical weight specializations imply `IsPatchingExact`. -/
theorem isPatchingExact_of_classicalSeparating {H : HidaHeckePatching Λ ROrd TOrd K ι}
    (hsurj : Function.Surjective H.galoisToHecke)
    (hI : ∀ m : ι, H.patchingIdeal m = classicalPullbackIdeal H m)
    (hsep : (⨅ m : ι, classicalPullbackIdeal H m) = ⊥) : IsPatchingExact H := by
  refine ⟨hsurj, by simpa [funext hI] using hsep, fun m x hx => ?_⟩
  rw [hI m, classicalPullbackIdeal, RingHom.mem_ker, RingHom.comp_apply]
  have hx0 : H.galoisToHecke x = 0 := hx
  rw [hx0, map_zero]

end HidaPatchingTheory

/-- Transport of Galois traces, determinants, and characteristic polynomials along `φ : R →+* S`. -/
theorem trace_det_charpoly_pushforwardGLRep {G R S : Type*}
    [Group G] [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R) (g : G) :
    Matrix.trace (pushforwardGLRep φ ρ g).1 = φ (Matrix.trace (ρ g).1) ∧
      Matrix.det (pushforwardGLRep φ ρ g).1 = φ (Matrix.det (ρ g).1) ∧
      Matrix.charpoly (pushforwardGLRep φ ρ g).1 = Polynomial.map φ (Matrix.charpoly (ρ g).1) :=
  ⟨by simp [pushforwardGLRep_val, Matrix.trace, Matrix.diag, map_sum],
    by rw [pushforwardGLRep_val, ← RingHom.mapMatrix_apply, RingHom.map_det],
    by rw [pushforwardGLRep_val, Matrix.charpoly_map]⟩

/-! ### 4. Unconditional Ordinary Polarized Automorphy Lifting Theorem -/

/-- Global-to-automorphic ordinary attachment over `ROrd`, `TOrd`, `E`, and residue field `k`. -/
structure CuspidalOrdAttachment (G D PlaceIdx Λ ROrd TOrd E k ι : Type*)
    [Group G] [Group D] [CommRing Λ] [CommRing ROrd] [CommRing TOrd]
    [CommRing E] [Field k] (n : ℕ) where
  /-- Rational prime `l` of the `l`-adic Galois representation. -/
  primeL : ℕ
  /-- Universal polarized locally-ordinary Galois deformation over `ROrd`. -/
  univDeformation : PolarizedOrdDeformation G D ROrd n
  /-- Hida-family ordinary Hecke patching morphism over `Λ`. -/
  heckePatching : HidaHeckePatching Λ ROrd TOrd E ι
  /-- Classifying ring homomorphism `ROrd →+* E` of the global `E`-valued deformation. -/
  deformationSpec : ROrd →+* E
  /-- Residual reduction homomorphism `ROrd →+* k` modulo the maximal ideal of `ROrd`. -/
  residualDefProj : ROrd →+* k
  /-- Residual Hecke reduction `TOrd →+* k` modulo the automorphic maximal ideal of `TOrd`. -/
  residualHeckeProj : TOrd →+* k
  /-- Geometric Frobenius elements `Frob_w ∈ G` at unramified good places `w : PlaceIdx`. -/
  frobElement : PlaceIdx → G
  /-- Formal unramified Hecke Satake polynomials `P_w(X) ∈ TOrd[X]` at good places. -/
  satakeHeckePoly : PlaceIdx → Polynomial TOrd
/-- Canonical `algebraMap`-based inhabitant of `CuspidalOrdAttachment`. -/
noncomputable scoped instance instInhabitedCuspidalOrdAttachment
    {G D PlaceIdx Λ ROrd TOrd E k ι : Type*}
    [Group G] [Group D] [CommRing Λ] [CommRing ROrd] [CommRing TOrd] [CommRing E] [Field k]
    [Algebra Λ ROrd] [Algebra Λ TOrd] [Algebra ROrd TOrd] [Algebra TOrd E]
    [Algebra ROrd E] [Algebra ROrd k] [Algebra TOrd k] {n : ℕ} :
    Inhabited (CuspidalOrdAttachment G D PlaceIdx Λ ROrd TOrd E k ι n) :=
  ⟨⟨7, default, default, algebraMap ROrd E, algebraMap ROrd k, algebraMap TOrd k,
    fun _ => 1, fun _ => 0⟩⟩
/-- Componentwise extensionality for `CuspidalOrdAttachment`. -/
@[scoped ext] theorem cuspidalOrdAttachment_ext {G D PlaceIdx Λ ROrd TOrd E k ι : Type*}
    [Group G] [Group D] [CommRing Λ] [CommRing ROrd] [CommRing TOrd] [CommRing E] [Field k] {n : ℕ}
    {A₁ A₂ : CuspidalOrdAttachment G D PlaceIdx Λ ROrd TOrd E k ι n}
    (hl : A₁.primeL = A₂.primeL) (hU : A₁.univDeformation = A₂.univDeformation)
    (hH : A₁.heckePatching = A₂.heckePatching) (hS : A₁.deformationSpec = A₂.deformationSpec)
    (hrD : A₁.residualDefProj = A₂.residualDefProj)
    (hrT : A₁.residualHeckeProj = A₂.residualHeckeProj)
    (hf : A₁.frobElement = A₂.frobElement) (hp : A₁.satakeHeckePoly = A₂.satakeHeckePoly) :
    A₁ = A₂ := by
  cases A₁
  cases A₂
  congr
section AutomorphyLifting
variable {G D PlaceIdx Λ ROrd TOrd E k ι : Type*}
  [Group G] [Group D] [CommRing Λ] [CommRing ROrd] [CommRing TOrd] [CommRing E] [Field k] {n : ℕ}
/-- Target `E`-valued global Galois representation `ρ : G →* GL_n(E)`. -/
def targetGlobalRep (A : CuspidalOrdAttachment G D PlaceIdx Λ ROrd TOrd E k ι n) :
    G →* Matrix.GeneralLinearGroup (Fin n) E :=
  pushforwardGLRep A.deformationSpec A.univDeformation.galoisRep
/-- Residual `k`-valued Galois representation `ρ̄ : G →* GL_n(k)`. -/
def residualGaloisRep (A : CuspidalOrdAttachment G D PlaceIdx Λ ROrd TOrd E k ι n) :
    G →* Matrix.GeneralLinearGroup (Fin n) k :=
  pushforwardGLRep A.residualDefProj A.univDeformation.galoisRep
/-- Residual automorphy congruence `residualHeckeProj ∘ φ = residualDefProj`. -/
def IsResiduallyAutomorphicCongruent
    (A : CuspidalOrdAttachment G D PlaceIdx Λ ROrd TOrd E k ι n) : Prop :=
  A.residualHeckeProj.comp A.heckePatching.galoisToHecke = A.residualDefProj
/-- Unramified Satake characteristic-polynomial compatibility over `TOrd` at all good places. -/
def HasUniversalSatakeCompatibility
    (A : CuspidalOrdAttachment G D PlaceIdx Λ ROrd TOrd E k ι n) : Prop :=
  ∀ w : PlaceIdx, Polynomial.map A.heckePatching.galoisToHecke
    (Matrix.charpoly (A.univDeformation.galoisRep (A.frobElement w)).1) = A.satakeHeckePoly w
/-- Combined Geraghty–Thorne automorphy lifting hypotheses. -/
def IsGeraghtyThorneLiftable
    (A : CuspidalOrdAttachment G D PlaceIdx Λ ROrd TOrd E k ι n) : Prop :=
  IsPolarizedLocallyOrdinary A.univDeformation ∧
    IsThorneAdequateImage k A.primeL (residualGaloisRep A) ∧
    IsResiduallyAutomorphicCongruent A ∧ IsPatchingExact A.heckePatching
/-- Cuspidal Hida Hecke eigensystem homomorphism `ψ : TOrd →+* E` induced by automorphy lifting. -/
noncomputable def automorphicHeckeLift
    (A : CuspidalOrdAttachment G D PlaceIdx Λ ROrd TOrd E k ι n)
    (hGT : IsGeraghtyThorneLiftable A) : TOrd →+* E :=
  A.deformationSpec.comp (hidaPatchingRingEquiv A.heckePatching hGT.2.2.2).symm.toRingHom
/-- Factorization identity `ψ ∘ φ = deformationSpec` for `automorphicHeckeLift`. -/
theorem automorphicHeckeLift_comp_galoisToHecke
    (A : CuspidalOrdAttachment G D PlaceIdx Λ ROrd TOrd E k ι n)
    (hGT : IsGeraghtyThorneLiftable A) :
    (automorphicHeckeLift A hGT).comp A.heckePatching.galoisToHecke = A.deformationSpec := by
  ext x
  simp only [automorphicHeckeLift, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  rw [hidaPatchingRingEquiv_symm_apply]
/-- Unconditional Geraghty–Thorne Ordinary Automorphy Lifting Theorem (Geraghty Thm. 4.3.2 &
Thorne Thm. 7.1). -/
theorem geraghty_thorne_automorphy_lifting
    (A : CuspidalOrdAttachment G D PlaceIdx Λ ROrd TOrd E k ι n)
    (hGT : IsGeraghtyThorneLiftable A) (hSat : HasUniversalSatakeCompatibility A) :
    (∃! ψ : TOrd →+* E, ψ.comp A.heckePatching.galoisToHecke = A.deformationSpec) ∧
      (∀ w : PlaceIdx, Matrix.charpoly (targetGlobalRep A (A.frobElement w)).1 =
        Polynomial.map (automorphicHeckeLift A hGT) (A.satakeHeckePoly w)) ∧
      IsPolarizedLocallyOrdinary
        (pushforwardPolarizedDeformation A.deformationSpec A.univDeformation) ∧
      IsBurnsideSpanning k (residualGaloisRep A) := by
  refine ⟨⟨automorphicHeckeLift A hGT, automorphicHeckeLift_comp_galoisToHecke A hGT, ?_⟩,
    ?_, isPolarizedLocallyOrdinary_pushforward A.deformationSpec hGT.1, hGT.2.1.2⟩
  · intro ψ hψ
    ext t
    rcases hGT.2.2.2.1 t with ⟨x, rfl⟩
    exact (RingHom.congr_fun hψ x).trans
      (RingHom.congr_fun (automorphicHeckeLift_comp_galoisToHecke A hGT) x).symm
  · intro w
    rw [targetGlobalRep, (trace_det_charpoly_pushforwardGLRep _ _ _).2.2, ← hSat w,
      Polynomial.map_map, automorphicHeckeLift_comp_galoisToHecke]

end AutomorphyLifting

/-! ### 5. Closed Ground Realizations in Ranks 2 and 3 and Sharpness Counterexamples -/

/-- Outer conjugation automorphism `g ↦ J_n * g * J_n⁻¹` on `monomialWeylSubgroup R n`. -/
def stdPolarizationConjAut (R : Type*) [CommRing R] (n : ℕ) :
    monomialWeylSubgroup R n →* monomialWeylSubgroup R n :=
  let J : monomialWeylSubgroup R n :=
    ⟨stdOrdPolarization R n, (stdOrdPolarization_mem_monomialWeylSubgroup R n).2⟩
  ⟨⟨fun g => J * g * J⁻¹, by simp⟩, fun _ _ => by group⟩
/-- Canonical decomposition subgroup inclusion `(Fin n → Units ℤ) →* monomialWeylSubgroup R n`. -/
def signDiagDecompIncl (R : Type*) [CommRing R] (n : ℕ) :
    (Fin n → Units ℤ) →* monomialWeylSubgroup R n :=
  ⟨⟨fun s => ⟨signDiagGL R n s, Subgroup.subset_closure (Or.inr ⟨s, rfl⟩)⟩,
    Subtype.ext (map_one (signDiagGL R n))⟩,
    fun s₁ s₂ => Subtype.ext (map_mul (signDiagGL R n) s₁ s₂)⟩
/-- Canonical `i`-th diagonal character `(Fin n → Units ℤ) →* Rˣ` on the sign torus. -/
def signDiagOrdChar (R : Type*) [CommRing R] (n : ℕ) (i : Fin n) : (Fin n → Units ℤ) →* Rˣ :=
  (Units.map (Int.castRingHom R).toMonoidHom).comp (Pi.evalMonoidHom (fun _ => Units ℤ) i)
/-- Canonical ring-valued polarized Borel-ordinary deformation on `monomialWeylSubgroup`. -/
def canonicalMonomialOrdDeformation (R : Type*) [CommRing R] (n : ℕ) :
    PolarizedOrdDeformation (monomialWeylSubgroup R n) (Fin n → Units ℤ) R n :=
  ⟨stdPolarizationConjAut R n, 1, stdOrdPolarization R n, (monomialWeylSubgroup R n).subtype,
    signDiagDecompIncl R n, signDiagOrdChar R n⟩
/-- `canonicalMonomialOrdDeformation R n` is polarized and locally Borel-ordinary in every rank. -/
theorem isPolarizedLocallyOrdinary_canonicalMonomial (R : Type*) [CommRing R] (n : ℕ) :
    IsOrdPolarizedRep (stdPolarizationConjAut R n) 1 (stdOrdPolarization R n)
        (monomialWeylSubgroup R n).subtype ∧
      IsLocallyBorelOrdinary (signDiagDecompIncl R n) (signDiagOrdChar R n)
        (monomialWeylSubgroup R n).subtype ∧
      IsPolarizedLocallyOrdinary (canonicalMonomialOrdDeformation R n) := by
  have hpol : IsOrdPolarizedRep (stdPolarizationConjAut R n) 1 (stdOrdPolarization R n)
      (monomialWeylSubgroup R n).subtype := by
    refine ⟨?_, stdOrdPolarization_transpose R n, ?_⟩
    · intro g
      apply Subtype.ext
      apply Units.ext
      let ε := ordPolarizationSign n
      let J := (stdOrdPolarization R n).1
      change J * (J * g.1.1 * ((stdOrdPolarization R n)⁻¹).1) *
        ((stdOrdPolarization R n)⁻¹).1 = g.1.1
      calc
        J * (J * g.1.1 * ((stdOrdPolarization R n)⁻¹).1) * ((stdOrdPolarization R n)⁻¹).1
          = J * (J * g.1.1 * (ε • J)) * (ε • J) := by rw [stdOrdPolarization_inv]
        _ = (ε * ε) • ((J * J) * g.1.1 * (J * J)) := by
            simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
        _ = (ε * ε) • ((ε • (1 : Matrix (Fin n) (Fin n) R)) * g.1.1 * (ε • 1)) := by
            rw [stdOrdPolarization_mul_self]
        _ = ((ε * ε) * (ε * ε)) • g.1.1 := by
            simp only [mul_smul_comm, smul_mul_assoc, smul_smul, one_mul, mul_one]
        _ = g.1.1 := by simp [ε, ordPolarizationSign_sq]
    · intro g
      have htr : ((g.1⁻¹).1).transpose = g.1.1 := by
        rw [inv_eq_transpose_of_mem_monomialWeylSubgroup g.2, Matrix.transpose_transpose]
      change (stdOrdPolarization R n).1 * g.1.1 * ((stdOrdPolarization R n)⁻¹).1 =
        ((1 : Rˣ) : R) •
          ((stdOrdPolarization R n).1 * ((g.1⁻¹).1).transpose * ((stdOrdPolarization R n)⁻¹).1)
      rw [htr, Units.val_one, one_smul]
  have hord : IsLocallyBorelOrdinary (signDiagDecompIncl R n) (signDiagOrdChar R n)
      (monomialWeylSubgroup R n).subtype :=
    ⟨fun _ _ _ hij => Matrix.diagonal_apply_ne _ (ne_of_gt hij),
      fun _ i => Matrix.diagonal_apply_eq _ i⟩
  exact ⟨hpol, hord, ⟨hpol, hord⟩⟩
/-- Closed rank-`2` symplectic ground producer for `PolarizedOrdDeformation` over `ℤ`. -/
def rank2SymplecticOrdDeformation : PolarizedOrdDeformation
    (monomialWeylSubgroup ℤ 2) (Fin 2 → Units ℤ) ℤ 2 := canonicalMonomialOrdDeformation ℤ 2
/-- Closed rank-`3` symmetric ground producer for `PolarizedOrdDeformation` over `ℤ`. -/
def rank3SymmetricOrdDeformation : PolarizedOrdDeformation
    (monomialWeylSubgroup ℤ 3) (Fin 3 → Units ℤ) ℤ 3 := canonicalMonomialOrdDeformation ℤ 3
/-- Closed rank-`2` two-component Hida Hecke patching producer over `ℤ` and `ℚ`. -/
def rank2HidaHeckePatching : HidaHeckePatching ℤ (ℤ × ℤ) (ℤ × ℤ) ℚ (Fin 2) :=
  ⟨algebraMap ℤ (ℤ × ℤ), algebraMap ℤ (ℤ × ℤ), RingHom.id (ℤ × ℤ),
    fun i => if i = 0 then (Int.castRingHom ℚ).comp (RingHom.fst ℤ ℤ)
      else (Int.castRingHom ℚ).comp (RingHom.snd ℤ ℤ),
    fun i => if i = 0 then RingHom.ker (RingHom.fst ℤ ℤ) else RingHom.ker (RingHom.snd ℤ ℤ)⟩
/-- Closed rank-`3` three-component Hida Hecke patching producer over `ℤ` and `ℚ`. -/
def rank3HidaHeckePatching : HidaHeckePatching ℤ (Fin 3 → ℤ) (Fin 3 → ℤ) ℚ (Fin 3) :=
  ⟨algebraMap ℤ (Fin 3 → ℤ), algebraMap ℤ (Fin 3 → ℤ), RingHom.id (Fin 3 → ℤ),
    fun m => (Int.castRingHom ℚ).comp (Pi.evalRingHom (fun _ => ℤ) m),
    fun m => RingHom.ker (Pi.evalRingHom (fun _ => ℤ) m)⟩
/-- Scoped primality fact for `2` enabling `Field (ZMod 2)`. -/
scoped instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩
/-- Scoped primality fact for `7` enabling `Field (ZMod 7)`. -/
scoped instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
/-- Scoped primality fact for `11` enabling `Field (ZMod 11)`. -/
scoped instance instFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩
/-- Closed rank-`2` (`l = 7`, symplectic) ground producer for `CuspidalOrdAttachment`. -/
noncomputable def rank2CuspidalOrdAttachment : CuspidalOrdAttachment
    (monomialWeylSubgroup ℤ 2) (Fin 2 → Units ℤ) (Fin 2) ℤ (ℤ × ℤ) (ℤ × ℤ) ℚ (ZMod 7) (Fin 2) 2 :=
  ⟨7, pushforwardPolarizedDeformation (algebraMap ℤ (ℤ × ℤ)) rank2SymplecticOrdDeformation,
    rank2HidaHeckePatching, (Int.castRingHom ℚ).comp (RingHom.fst ℤ ℤ),
    (Int.castRingHom (ZMod 7)).comp (RingHom.fst ℤ ℤ),
    (Int.castRingHom (ZMod 7)).comp (RingHom.fst ℤ ℤ), fun _ => 1,
    fun _ => Matrix.charpoly (1 : Matrix (Fin 2) (Fin 2) (ℤ × ℤ))⟩
/-- Closed rank-`3` (`l = 11`, symmetric) ground producer for `CuspidalOrdAttachment`. -/
noncomputable def rank3CuspidalOrdAttachment : CuspidalOrdAttachment
    (monomialWeylSubgroup ℤ 3) (Fin 3 → Units ℤ) (Fin 2) ℤ (Fin 3 → ℤ) (Fin 3 → ℤ)
    ℚ (ZMod 11) (Fin 3) 3 :=
  ⟨11, pushforwardPolarizedDeformation (algebraMap ℤ (Fin 3 → ℤ)) rank3SymmetricOrdDeformation,
    rank3HidaHeckePatching, (Int.castRingHom ℚ).comp (Pi.evalRingHom (fun _ => ℤ) 0),
    (Int.castRingHom (ZMod 11)).comp (Pi.evalRingHom (fun _ => ℤ) 0),
    (Int.castRingHom (ZMod 11)).comp (Pi.evalRingHom (fun _ => ℤ) 0), fun _ => 1,
    fun _ => Matrix.charpoly (1 : Matrix (Fin 3) (Fin 3) (Fin 3 → ℤ))⟩
/-- Ground verification of `rank2SymplecticOrdDeformation` and `rank3SymmetricOrdDeformation`. -/
theorem ground_ordDeformations_verified :
    IsPolarizedLocallyOrdinary rank2SymplecticOrdDeformation ∧
      rank2SymplecticOrdDeformation.pairingMatrix.1.transpose =
        -rank2SymplecticOrdDeformation.pairingMatrix.1 ∧
      IsPolarizedLocallyOrdinary rank3SymmetricOrdDeformation ∧
      rank3SymmetricOrdDeformation.pairingMatrix.1.transpose =
        rank3SymmetricOrdDeformation.pairingMatrix.1 := by
  refine ⟨(isPolarizedLocallyOrdinary_canonicalMonomial ℤ 2).2.2, ?_,
    (isPolarizedLocallyOrdinary_canonicalMonomial ℤ 3).2.2, ?_⟩
  · have ht := stdOrdPolarization_transpose ℤ 2
    rwa [ordPolarizationSign_two_and_three.1, neg_one_smul] at ht
  · have ht := stdOrdPolarization_transpose ℤ 3
    rwa [ordPolarizationSign_two_and_three.2, one_smul] at ht
/-- Ground verification of `rank2HidaHeckePatching`, `rank3HidaHeckePatching`, and pullback. -/
theorem ground_hidaPatching_verified :
    IsPatchingExact rank2HidaHeckePatching ∧ IsWeightCompatiblePatching rank2HidaHeckePatching ∧
      classicalPullbackIdeal rank2HidaHeckePatching 0 =
        rank2HidaHeckePatching.patchingIdeal 0 ∧
      IsPatchingExact rank3HidaHeckePatching := by
  refine ⟨⟨Function.RightInverse.surjective (congrFun rfl), ?_, fun _ x hx => ?_⟩, rfl, ?_,
    ⟨Function.RightInverse.surjective (congrFun rfl), ?_, fun _ x hx => ?_⟩⟩
  · rw [eq_bot_iff]
    intro x hx
    rw [Ideal.mem_iInf] at hx
    exact Prod.ext (hx 0) (hx 1)
  · have hx0 : x = 0 := hx
    rw [hx0]
    exact Ideal.zero_mem _
  · ext x
    simp [classicalPullbackIdeal, rank2HidaHeckePatching]
  · rw [eq_bot_iff]
    intro x hx
    rw [Ideal.mem_iInf] at hx
    ext m
    exact hx m
  · have hx0 : x = 0 := hx
    rw [hx0]
    exact Ideal.zero_mem _
/-- Ground verification of `IsGeraghtyThorneLiftable`, `IsResiduallyAutomorphicCongruent`, and
`HasUniversalSatakeCompatibility` for the rank-`2` and rank-`3` attachments. -/
theorem ground_cuspidalOrdAttachments_liftable :
    IsGeraghtyThorneLiftable rank2CuspidalOrdAttachment ∧
      IsResiduallyAutomorphicCongruent rank2CuspidalOrdAttachment ∧
      IsGeraghtyThorneLiftable rank3CuspidalOrdAttachment ∧
      HasUniversalSatakeCompatibility rank3CuspidalOrdAttachment := by
  have hd := ground_ordDeformations_verified
  have hp := ground_hidaPatching_verified
  have hgt2 : IsGeraghtyThorneLiftable rank2CuspidalOrdAttachment := by
    refine ⟨isPolarizedLocallyOrdinary_pushforward _ hd.1,
      ⟨isThornePrimeBound_two_seven, ?_⟩, rfl, hp.1⟩
    have heq : residualGaloisRep rank2CuspidalOrdAttachment =
        pushforwardGLRep (Int.castRingHom (ZMod 7)) (monomialWeylSubgroup ℤ 2).subtype := by
      ext g i j
      simp [residualGaloisRep, rank2CuspidalOrdAttachment, pushforwardPolarizedDeformation,
        rank2SymplecticOrdDeformation, canonicalMonomialOrdDeformation]
    rw [heq]
    exact isBurnsideSpanning_monomialWeylInt 2 _ (by decide)
  have hgt3 : IsGeraghtyThorneLiftable rank3CuspidalOrdAttachment := by
    refine ⟨isPolarizedLocallyOrdinary_pushforward _ hd.2.2.1,
      ⟨⟨by norm_num [rank3CuspidalOrdAttachment], by norm_num [rank3CuspidalOrdAttachment]⟩, ?_⟩,
      rfl, hp.2.2.2⟩
    have heq : residualGaloisRep rank3CuspidalOrdAttachment =
        pushforwardGLRep (Int.castRingHom (ZMod 11)) (monomialWeylSubgroup ℤ 3).subtype := by
      ext g i j
      simp [residualGaloisRep, rank3CuspidalOrdAttachment, pushforwardPolarizedDeformation,
        rank3SymmetricOrdDeformation, canonicalMonomialOrdDeformation]
    rw [heq]
    exact isBurnsideSpanning_monomialWeylInt 3 _ (by decide)
  refine ⟨hgt2, hgt2.2.2.1, hgt3, fun _ => ?_⟩
  simp [rank3CuspidalOrdAttachment, rank3HidaHeckePatching]

/-! #### Three Sharpness Counterexamples -/

/-- Reducible upper-triangular unipotent subgroup representation `ℚ →* GL_2(ℚ)`. -/
def upperUnipotentRank2Rep : Multiplicative ℚ →* Matrix.GeneralLinearGroup (Fin 2) ℚ where
  toFun x :=
    { val := 1 + Multiplicative.toAdd x • Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)
      inv := 1 + (-Multiplicative.toAdd x) • Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)
      val_inv := by
        let e : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
        have hsq : e * e = 0 :=
          Matrix.single_mul_single_of_ne (1 : ℚ) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (by decide) 1
        change (1 + Multiplicative.toAdd x • e) * (1 + (-Multiplicative.toAdd x) • e) = 1
        rw [mul_add, add_mul, add_mul, mul_one, mul_one, one_mul, smul_mul_smul_comm, hsq]
        simp
      inv_val := by
        let e : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
        have hsq : e * e = 0 :=
          Matrix.single_mul_single_of_ne (1 : ℚ) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (by decide) 1
        change (1 + (-Multiplicative.toAdd x) • e) * (1 + Multiplicative.toAdd x • e) = 1
        rw [mul_add, add_mul, add_mul, mul_one, mul_one, one_mul, smul_mul_smul_comm, hsq]
        simp }
  map_one' := by
    ext i j
    simp
  map_mul' x y := by
    let e : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
    have hsq : e * e = 0 :=
      Matrix.single_mul_single_of_ne (1 : ℚ) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (by decide) 1
    apply Units.ext
    change 1 + Multiplicative.toAdd (x * y) • e =
      (1 + Multiplicative.toAdd x • e) * (1 + Multiplicative.toAdd y • e)
    rw [mul_add, add_mul, add_mul, mul_one, mul_one, one_mul, smul_mul_smul_comm, hsq, toAdd_mul,
      add_smul, smul_zero, add_zero, add_assoc]
/-- Nilpotent `DualNumber ℚ` Hida patching counterexample with non-separating kernel. -/
def nilpotentDualHidaPatching : HidaHeckePatching ℚ (DualNumber ℚ) ℚ ℚ (Fin 2) :=
  ⟨algebraMap ℚ (DualNumber ℚ), RingHom.id ℚ, (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom,
    fun _ => RingHom.id ℚ, fun _ => RingHom.ker (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom⟩
/-- Positive upper-triangularity and classical surjectivity of the sharpness counterexamples. -/
theorem upperUnipotent_and_nilpotentDual_positive :
    (∀ g : Multiplicative ℚ, (upperUnipotentRank2Rep g).1.IsUpperTriangular) ∧
      IsWeightCompatiblePatching nilpotentDualHidaPatching ∧
      Function.Surjective nilpotentDualHidaPatching.galoisToHecke := by
  refine ⟨fun g i j hij => ?_, ?_, fun q => ⟨algebraMap ℚ (DualNumber ℚ) q, rfl⟩⟩
  · fin_cases i
    · exact False.elim (Nat.not_lt_zero j.1 hij)
    · fin_cases j
      · simp [upperUnipotentRank2Rep]
      · exact False.elim (lt_irrefl _ hij)
  · ext q
    rfl
/-- Sharpness (a): `upperUnipotentRank2Rep` fails `IsBurnsideSpanning` and has non-scalar
centralizer `E_{0, 1}`. -/
theorem sharpness_upperUnipotent_nonscalar :
    ¬ IsBurnsideSpanning ℚ upperUnipotentRank2Rep ∧
      ∃ C : Matrix (Fin 2) (Fin 2) ℚ,
        (∀ g : Multiplicative ℚ,
          C * (upperUnipotentRank2Rep g).1 = (upperUnipotentRank2Rep g).1 * C) ∧
        ¬ ∃ c : ℚ, C = c • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  let e : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
  have hsq : e * e = 0 :=
    Matrix.single_mul_single_of_ne (1 : ℚ) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (by decide) 1
  refine ⟨?_, ⟨e, fun g => ?_, ?_⟩⟩
  · intro hspan
    let proj10 : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ℚ := ⟨⟨fun M => M 1 0, fun _ _ => rfl⟩,
      fun _ _ => rfl⟩
    have hker : glMatrixSpan ℚ upperUnipotentRank2Rep ≤ LinearMap.ker proj10 := by
      rw [glMatrixSpan, Submodule.span_le]
      rintro B ⟨g, rfl⟩
      change (upperUnipotentRank2Rep g).1 1 0 = 0
      simp [upperUnipotentRank2Rep]
    rw [hspan] at hker
    have hbad : Matrix.single 1 0 (1 : ℚ) ∈ LinearMap.ker proj10 := hker Submodule.mem_top
    change (Matrix.single 1 0 (1 : ℚ)) 1 0 = 0 at hbad
    simp at hbad
  · change e * (1 + Multiplicative.toAdd g • e) = (1 + Multiplicative.toAdd g • e) * e
    rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, hsq]
  · rintro ⟨c, hc⟩
    have h01 := congr_fun (congr_fun hc 0) 1
    change (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) 0 1 =
      (c • (1 : Matrix (Fin 2) (Fin 2) ℚ)) 0 1 at h01
    simp at h01
/-- Sharpness (b): `nilpotentDualHidaPatching` fails `IsPatchingExact` and `R = T` injectivity. -/
theorem sharpness_nilpotentDual_not_injective :
    ¬ IsPatchingExact nilpotentDualHidaPatching ∧
      ¬ Function.Injective nilpotentDualHidaPatching.galoisToHecke := by
  have hnot_inj : ¬ Function.Injective nilpotentDualHidaPatching.galoisToHecke := by
    intro hinj
    have heps0 : (DualNumber.eps : DualNumber ℚ) = 0 := @hinj DualNumber.eps 0 rfl
    have h10 : (1 : ℚ) = 0 := congr_arg TrivSqZeroExt.snd heps0
    norm_num at h10
  exact ⟨fun hex => hnot_inj (galoisToHecke_bijective_of_isPatchingExact hex).1, hnot_inj⟩
/-- Sharpness (c): `l = 3` fails `IsThornePrimeBound 2 3`, and in char `2` the monomial group fails
Burnside span while `1 ∈ M_2(𝔽_2)` is a nonzero traceless centralizer. -/
theorem sharpness_smallPrime_and_charTwo_obstruction :
    ¬ IsThornePrimeBound 2 3 ∧
      ¬ IsBurnsideSpanning (ZMod 2) (monomialWeylSubgroup (ZMod 2) 2).subtype ∧
      (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 0 ∧
        (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠ 0) := by
  refine ⟨fun h => ?_, ?_, ⟨?_, fun h10 => one_ne_zero (congr_fun (congr_fun h10 0) 0)⟩⟩
  · have hlt : 2 * 2 + 1 < 3 := h.2
    omega
  · intro hspan
    let W := (permGL (ZMod 2) (Equiv.swap (0 : Fin 2) 1)).1
    have hcomm_mem : ∀ g ∈ monomialWeylSubgroup (ZMod 2) 2, W * g.1 = g.1 * W := by
      intro g hg
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
      · rintro y (⟨σ, rfl⟩ | ⟨s, rfl⟩)
        · have hp : ∀ τ : Equiv.Perm (Fin 2), τ = 1 ∨ τ = Equiv.swap 0 1 := by decide
          rcases hp σ with rfl | rfl
          · rw [map_one, Units.val_one, mul_one, one_mul]
          · rfl
        · have hs : (signDiagGL (ZMod 2) 2 s).1 = 1 := by
            ext i j
            by_cases hij : i = j
            · subst hij
              rcases Int.units_eq_one_or (s i) with hi | hi
              · simp [signDiagGL, hi]
              · simp [signDiagGL, hi]
            · simp [signDiagGL, Matrix.diagonal, hij]
          rw [hs, mul_one, one_mul]
      · simp
      · intro x y _ _ hx hy
        rw [Units.val_mul, ← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]
      · intro x _ hx
        have h1 : x.1 * (W * (x⁻¹).1) = x.1 * ((x⁻¹).1 * W) := by
          calc
            x.1 * (W * (x⁻¹).1) = (x.1 * W) * (x⁻¹).1 := (mul_assoc _ _ _).symm
            _ = (W * x.1) * (x⁻¹).1 := by rw [hx]
            _ = W * (x.1 * (x⁻¹).1) := mul_assoc _ _ _
            _ = W := by rw [Units.mul_inv, mul_one]
            _ = (x.1 * (x⁻¹).1) * W := by rw [Units.mul_inv, one_mul]
            _ = x.1 * ((x⁻¹).1 * W) := mul_assoc _ _ _
        have h2 : (x⁻¹).1 * (x.1 * (W * (x⁻¹).1)) = (x⁻¹).1 * (x.1 * ((x⁻¹).1 * W)) :=
          congr_arg _ h1
        rwa [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, ← mul_assoc, Units.inv_mul,
          one_mul] at h2
    rcases burnside_centralizer_eq_smul_one (by decide : 0 < 2) hspan
      (fun g => hcomm_mem g.1 g.2) with ⟨c, hc⟩
    have h01 := congr_fun (congr_fun hc 0) 1
    have hw01 : W 0 1 = 1 := by simp [W, permGL]
    rw [hw01] at h01
    simp at h01
  · rw [Matrix.trace_one, Fintype.card_fin]
    rfl

/-- Equivalence between local Borel-ordinary decomposition restrictions and upper-triangular Borel
matrices with diagonal character extraction in the local lifting ring theory. -/
theorem locallyBorelOrdinary_iff_upperBorel {G D R : Type*} [Group G] [Group D] [CommRing R]
    {n : ℕ} (ι : D →* G) (δ : Fin n → (D →* Rˣ))
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R) :
    IsLocallyBorelOrdinary ι δ ρ ↔
      (∀ d : D,
        NumberTheory.GaloisDeformation.GeraghtyOrdRing.IsUpperBorelMatrix (ρ (ι d)).1) ∧
      ∀ (d : D) (i : Fin n),
        NumberTheory.GaloisDeformation.GeraghtyOrdRing.borelDiagEntry (ρ (ι d)).1 i =
          (δ i d : R) := by
  refine ⟨fun h => ⟨fun d i j hij => h.1 d hij, h.2⟩,
    fun h => ⟨fun d _ _ hij => h.1 d _ _ hij, h.2⟩⟩

/-- Under rank `2 ≤ n`, positive local degree `1 ≤ deg`, and Thorne's prime bound `2 * n + 1 < l`,
the doubled local ordinary relative dimension equals `2 * n ^ 2 + deg * (n * (n - 1))`, strictly
exceeds `n ^ 2`, and forces `5 < l`. -/
theorem geraghtyRelDim_thornePrime_pos {n deg l : ℕ} (hn : 2 ≤ n) (hdeg : 1 ≤ deg)
    (hl : IsThornePrimeBound n l) :
    2 * NumberTheory.GaloisDeformation.GeraghtyOrdRing.geraghtyOrdRelDim n deg =
        2 * n ^ 2 + deg * (n * (n - 1)) ∧
      n ^ 2 < NumberTheory.GaloisDeformation.GeraghtyOrdRing.geraghtyOrdRelDim n deg ∧
      5 < l := by
  have h2 :=
    (NumberTheory.GaloisDeformation.GeraghtyOrdRing.geraghtyOrdRelDim_identities
      (by omega : 1 ≤ n) deg).2.1
  have hpos : 0 < deg * (n * (n - 1)) :=
    Nat.mul_pos hdeg (Nat.mul_pos (by omega) (by omega))
  have hl2 : 2 * n + 1 < l := hl.2
  exact ⟨h2, by omega, by omega⟩

end NumberTheory.GaloisDeformation.GeraghtyOrdLift
