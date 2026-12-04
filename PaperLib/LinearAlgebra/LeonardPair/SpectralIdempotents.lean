module

public import Mathlib.LinearAlgebra.Trace
public import PaperLib.LinearAlgebra.LeonardPair.SimpleSpectrum

/-!
# Simple Spectrum and Primitive-Idempotent Word Identities for Leonard Pairs

Spectral properties and primitive-idempotent operator calculus for Leonard pairs $(A, A^*)$ on a
finite-positive-dimensional $K$-vector space $V$:

- Multiplicity-freeness of both components of any Leonard pair.
- Basis primitive idempotents $E_i, E^*_i$ and trace characterizations $a_i = \mathrm{tr}(E^*_i A)$
  and $a^*_i = \mathrm{tr}(E_i A^*)$.
- Off-diagonal vanishing ($|i - j| > 1$) and nonvanishing ($|i - j| = 1$), diagonal sandwich
  identities $E_i A^* E_i = a^*_i E_i$, and power sandwich identities for $E_i (A^*)^r E_j$.

## Main declarations

- `Module.End.FormsLeonardPair.hasSimpleSpectrum_left`,
  `Module.End.FormsLeonardPair.hasSimpleSpectrum_right`.
- `Module.End.basisDiag`, `Module.End.basisIdempotent`,
  `Module.End.basisDiag_eq_trace_basisIdempotent_mul`.
- `Module.End.basisIdempotent_mul_eq_zero_of_dist_gt_one`,
  `Module.End.basisIdempotent_mul_ne_zero_of_dist_eq_one`,
  `Module.End.basisIdempotent_mul_self_eq_smul`,
  `Module.End.basisIdempotent_pow_eq_zero_of_lt`,
  `Module.End.basisIdempotent_pow_ne_zero_of_eq`.
-/

@[expose] public section

open Finset Polynomial

namespace Matrix

section IrreduciblePowers

variable {K : Type*} [Field K]

/-- If `X : Matrix (Fin n) (Fin n) K` is tridiagonal, then `(X ^ r) i j = 0` whenever
`(r : ℤ) < |(i : ℤ) - (j : ℤ)|`. -/
theorem IsTridiagonal.pow_apply_eq_zero_of_lt {n : ℕ} {X : Matrix (Fin n) (Fin n) K}
    (hX : X.IsTridiagonal) {r : ℕ} {i j : Fin n}
    (hr : (r : ℤ) < |(i : ℤ) - (j : ℤ)|) : (X ^ r) i j = 0 := by
  induction r generalizing i j with
  | zero =>
    have hij : i ≠ j := by
      intro h
      subst h
      simp at hr
    simp [Matrix.one_apply_ne hij]
  | succ r ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases h1 : (r : ℤ) < |(i : ℤ) - (k : ℤ)|
    · rw [ih h1, zero_mul]
    · have h2 : 1 < |(k : ℤ) - (j : ℤ)| := by
        have htri := abs_sub_le (i : ℤ) (k : ℤ) (j : ℤ)
        omega
      have hXkj : X k j = 0 := by
        apply hX k j
        rcases le_or_gt (j : ℤ) (k : ℤ) with hle | hgt
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h2
          omega
        · rw [abs_of_neg (sub_neg.mpr hgt)] at h2
          omega
      rw [hXkj, mul_zero]

/-- If `X : Matrix (Fin n) (Fin n) K` is irreducible tridiagonal over a field `K`, then
`(X ^ r) i j ≠ 0` whenever `(r : ℤ) = |(i : ℤ) - (j : ℤ)|`. -/
theorem IsIrredTridiagonal.pow_apply_ne_zero_of_eq {n : ℕ}
    {X : Matrix (Fin n) (Fin n) K} (hX : X.IsIrredTridiagonal) {r : ℕ} {i j : Fin n}
    (hr : (r : ℤ) = |(i : ℤ) - (j : ℤ)|) : (X ^ r) i j ≠ 0 := by
  induction r generalizing i j with
  | zero =>
    have hij : i = j := by
      apply Fin.ext
      rcases le_or_gt (j : ℤ) (i : ℤ) with hle | hgt
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hr; omega
      · rw [abs_of_neg (sub_neg.mpr hgt)] at hr; omega
    subst hij
    simp
  | succ r ih =>
    rw [pow_succ, Matrix.mul_apply]
    rcases le_or_gt (j : ℤ) (i : ℤ) with hle | hgt
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hr
      let k : Fin n := ⟨(j : ℕ) + 1, by have := i.isLt; omega⟩
      rw [Finset.sum_eq_single k]
      · refine mul_ne_zero (ih ?_) (hX.subdiag_ne_zero (i := k) (j := j) rfl)
        have hk : (k : ℤ) = (j : ℤ) + 1 := by simp [k]
        rw [abs_of_nonneg (by omega)]
        omega
      · intro m _ hmk
        by_cases hm1 : (r : ℤ) < |(i : ℤ) - (m : ℤ)|
        · rw [hX.isTridiagonal.pow_apply_eq_zero_of_lt hm1, zero_mul]
        · have hm2 : 1 < |(m : ℤ) - (j : ℤ)| := by
            have hm_ne : (m : ℤ) ≠ (j : ℤ) + 1 := by
              intro heq
              apply hmk
              apply Fin.ext
              simp [k]
              omega
            rcases le_or_gt (m : ℤ) (i : ℤ) with hmi | hmi
            · rw [abs_of_nonneg (sub_nonneg.mpr hmi)] at hm1
              rcases le_or_gt (j : ℤ) (m : ℤ) with hjm | hjm
              · rw [abs_of_nonneg (sub_nonneg.mpr hjm)]; omega
              · rw [abs_of_neg (sub_neg.mpr hjm)]; omega
            · rw [abs_of_neg (sub_neg.mpr hmi)] at hm1
              rw [abs_of_nonneg (by omega)]; omega
          rw [hX.eq_zero_of_dist_gt_one hm2, mul_zero]
      · simp
    · rw [abs_of_neg (sub_neg.mpr hgt)] at hr
      let k : Fin n := ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩
      have hk_nat : (k : ℕ) + 1 = j := by simp [k]; omega
      rw [Finset.sum_eq_single k]
      · refine mul_ne_zero (ih ?_) (hX.superdiag_ne_zero hk_nat)
        have hk : (k : ℤ) + 1 = (j : ℤ) := by exact_mod_cast hk_nat
        rw [abs_of_nonpos (by omega)]
        omega
      · intro m _ hmk
        by_cases hm1 : (r : ℤ) < |(i : ℤ) - (m : ℤ)|
        · rw [hX.isTridiagonal.pow_apply_eq_zero_of_lt hm1, zero_mul]
        · have hm2 : 1 < |(m : ℤ) - (j : ℤ)| := by
            have hm_ne : (m : ℤ) + 1 ≠ (j : ℤ) := by
              intro heq
              apply hmk
              apply Fin.ext
              simp [k]
              omega
            rcases le_or_gt (i : ℤ) (m : ℤ) with him | him
            · rw [abs_of_nonpos (sub_nonpos.mpr him)] at hm1
              rcases le_or_gt (j : ℤ) (m : ℤ) with hjm | hjm
              · rw [abs_of_nonneg (sub_nonneg.mpr hjm)]; omega
              · rw [abs_of_neg (sub_neg.mpr hjm)]; omega
            · rw [abs_of_nonneg (by omega)] at hm1
              rw [abs_of_neg (by omega)]; omega
          rw [hX.eq_zero_of_dist_gt_one hm2, mul_zero]
      · simp

/-- The powers `1, X, ..., X ^ d` of any `(d + 1) × (d + 1)` irreducible tridiagonal matrix over
a field `K` are `K`-linearly independent. -/
theorem IsIrredTridiagonal.linearIndependent_pow {d : ℕ}
    {X : Matrix (Fin (d + 1)) (Fin (d + 1)) K} (hX : X.IsIrredTridiagonal) :
    LinearIndependent K (fun r : Fin (d + 1) ↦ X ^ (r : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hstep : ∀ t : ℕ, (ht : t ≤ d) → c ⟨d - t, by omega⟩ = 0 := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht
      let m : Fin (d + 1) := ⟨d - t, by omega⟩
      have hentry : (∑ r : Fin (d + 1), c r • X ^ (r : ℕ)) m 0 = 0 := by
        rw [hc]; rfl
      rw [Matrix.sum_apply, Finset.sum_eq_single m] at hentry
      · rw [Matrix.smul_apply, smul_eq_mul] at hentry
        have hpow_ne : (X ^ (m : ℕ)) m 0 ≠ 0 := by
          apply hX.pow_apply_ne_zero_of_eq
          simp [m]
        exact (mul_eq_zero.mp hentry).resolve_right hpow_ne
      · intro r _ hrm
        rw [Matrix.smul_apply, smul_eq_mul]
        rcases lt_trichotomy (r : ℕ) (m : ℕ) with hlt | heq | hgt
        · have hzero : (X ^ (r : ℕ)) m 0 = 0 := by
            apply hX.isTridiagonal.pow_apply_eq_zero_of_lt
            simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero, sub_zero,
              Nat.abs_cast, Nat.cast_lt, Fin.val_fin_lt]
            exact hlt
          rw [hzero, mul_zero]
        · exact absurd (Fin.ext heq) hrm
        · have hm_val : (m : ℕ) = d - t := rfl
          have ht' : d - (r : ℕ) < t := by have := r.isLt; omega
          have hle' : d - (r : ℕ) ≤ d := Nat.sub_le d r
          have hr_eq : r = ⟨d - (d - (r : ℕ)), by omega⟩ := by
            apply Fin.ext; simp; have := r.isLt; omega
          rw [hr_eq, ih (d - (r : ℕ)) ht' hle', zero_mul]
      · simp
  intro r
  have hr_eq : r = ⟨d - (d - (r : ℕ)), by omega⟩ := by
    apply Fin.ext; simp; have := r.isLt; omega
  rw [hr_eq]
  exact hstep (d - (r : ℕ)) (Nat.sub_le d r)

end IrreduciblePowers

end Matrix

namespace Module.End

section GeneralSetting

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma aeval_apply_of_eigenvector {A : Module.End K V} {μ : K} {v : V}
    (hv : A v = μ • v) (p : K[X]) :
    (Polynomial.aeval A p) v = p.eval μ • v := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp [map_add, eval_add, add_smul, ihp, ihq]
  | monomial m c =>
    have hpow : (A ^ m) v = (μ ^ m) • v := by
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ', mul_apply_eq_comp, ihm, map_smul, hv, smul_smul, pow_succ]
    simp [aeval_monomial, eval_monomial, algebraMap_end_apply, hpow, smul_smul, mul_comm]

/-- If `A` is diagonal in `b` and irreducible tridiagonal in `bstar`, then the diagonal entries of
`A` in `b` are pairwise distinct. -/
theorem injective_diag_of_isDiag_of_isIrredTridiagonal {d : ℕ}
    {A : Module.End K V} {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hdiag : (LinearMap.toMatrix b b A).IsDiag)
    (hirr : (LinearMap.toMatrix bstar bstar A).IsIrredTridiagonal) :
    Function.Injective (fun i : Fin (d + 1) ↦ LinearMap.toMatrix b b A i i) := by
  classical
  let θ : Fin (d + 1) → K := fun i ↦ LinearMap.toMatrix b b A i i
  intro i j hij
  by_contra hne
  let S : Finset (Fin (d + 1)) := Finset.univ.erase j
  let p : K[X] := ∏ k ∈ S, (X - C (θ k))
  have hmonic : p.Monic := monic_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (θ k)
  have hdeg : p.natDegree = d := by
    rw [natDegree_prod _ _ fun k _ ↦ (monic_X_sub_C (θ k)).ne_zero]
    simp [S, Finset.card_erase_of_mem (Finset.mem_univ j)]
  have haeval : Polynomial.aeval A p = 0 := by
    apply b.ext
    intro m
    rw [aeval_apply_of_eigenvector (apply_basis_of_isDiag hdiag m), LinearMap.zero_apply]
    have hev : p.eval (θ m) = 0 := by
      rw [eval_prod]
      by_cases hmj : m = j
      · subst hmj
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩) ?_
        simp [θ, hij]
      · refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmj, Finset.mem_univ m⟩) ?_
        simp
    rw [hev, zero_smul]
  have hmat_pow : ∑ r : Fin (d + 1),
      p.coeff (r : ℕ) • (LinearMap.toMatrix bstar bstar A) ^ (r : ℕ) = 0 := by
    have hp_sum : p = ∑ r : Fin (d + 1), monomial (r : ℕ) (p.coeff (r : ℕ)) := by
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ monomial r (p.coeff r)) (d + 1)]
      exact as_sum_range' p (d + 1) (by omega)
    have haeval' : ∑ r : Fin (d + 1), p.coeff (r : ℕ) • A ^ (r : ℕ) = 0 := by
      rw [hp_sum, map_sum] at haeval
      simpa [aeval_monomial, Algebra.smul_def] using haeval
    have hmat := congr_arg (LinearMap.toMatrix bstar bstar) haeval'
    simpa [map_sum, map_smul, ← LinearMap.toMatrix_pow] using hmat
  have hcd : p.coeff d = 0 :=
    Fintype.linearIndependent_iff.mp hirr.linearIndependent_pow
      (fun r ↦ p.coeff (r : ℕ)) hmat_pow ⟨d, Nat.lt_succ_self d⟩
  have hcd1 : p.coeff d = 1 := by
    rw [← hdeg]
    exact hmonic.leadingCoeff
  exact one_ne_zero (hcd1.symm.trans hcd)

/-- For any Leonard pair `(A, Astar)` on a finite-dimensional vector space `V`, `A` is
multiplicity-free. -/
theorem FormsLeonardPair.hasSimpleSpectrum_left [FiniteDimensional K V]
    {A Astar : Module.End K V} (h : FormsLeonardPair A Astar) :
    A.HasSimpleSpectrum := by
  rcases h with ⟨d, ⟨bstar, hA_irr, _⟩, ⟨b, _, hA_diag⟩⟩
  exact hasSimpleSpectrum_of_isDiag_injective b hA_diag
    (injective_diag_of_isDiag_of_isIrredTridiagonal hA_diag hA_irr)

/-- For any Leonard pair `(A, Astar)` on a finite-dimensional vector space `V`, `Astar` is
multiplicity-free. -/
theorem FormsLeonardPair.hasSimpleSpectrum_right [FiniteDimensional K V]
    {A Astar : Module.End K V} (h : FormsLeonardPair A Astar) :
    Astar.HasSimpleSpectrum :=
  h.symm.hasSimpleSpectrum_left

/-- The `i`-th diagonal entry `(LinearMap.toMatrix b b T) i i` of an endomorphism `T` in an
ordered basis `b`. -/
noncomputable def basisDiag {d : ℕ} (T : Module.End K V)
    (b : Module.Basis (Fin (d + 1)) K V) (i : Fin (d + 1)) : K :=
  LinearMap.toMatrix b b T i i

/-- Definitional expansion of `Module.End.basisDiag`. -/
theorem basisDiag_def {d : ℕ} (T : Module.End K V)
    (b : Module.Basis (Fin (d + 1)) K V) (i : Fin (d + 1)) :
    basisDiag T b i = LinearMap.toMatrix b b T i i :=
  rfl

/-- Evaluation of `Module.End.basisDiag`. -/
@[simp, grind =]
theorem basisDiag_apply {d : ℕ} (T : Module.End K V)
    (b : Module.Basis (Fin (d + 1)) K V) (i : Fin (d + 1)) :
    basisDiag T b i = LinearMap.toMatrix b b T i i :=
  rfl

/-- The `i`-th primitive idempotent of `A` associated with the ordered diagonalizing basis `b`. -/
noncomputable def basisIdempotent {d : ℕ} (A : Module.End K V)
    (b : Module.Basis (Fin (d + 1)) K V) (i : Fin (d + 1)) : Module.End K V :=
  primitiveIdempotent A (basisDiag A b) i

/-- Definitional expansion of `Module.End.basisIdempotent`. -/
theorem basisIdempotent_def {d : ℕ} (A : Module.End K V)
    (b : Module.Basis (Fin (d + 1)) K V) (i : Fin (d + 1)) :
    basisIdempotent A b i = primitiveIdempotent A (basisDiag A b) i :=
  rfl

/-- Injectivity of `basisDiag A b` for Leonard bases `hb` and `hbstar`. -/
theorem injective_basisDiag_of_isLeonardBasis {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar) :
    Function.Injective (basisDiag A b) :=
  injective_diag_of_isDiag_of_isIrredTridiagonal hb.1 hbstar.2

/-- Eigenbasis action `A (b k) = basisDiag A b k • b k` for `IsLeonardBasis A Astar b`. -/
theorem apply_basis_of_isLeonardBasis {d : ℕ} {A Astar : Module.End K V}
    {b : Module.Basis (Fin (d + 1)) K V} (hb : IsLeonardBasis A Astar b) (k : Fin (d + 1)) :
    A (b k) = basisDiag A b k • b k :=
  apply_basis_of_isDiag hb.1 k

/-- Action of `basisIdempotent A b i` on `b k`. -/
theorem basisIdempotent_apply_basis {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    (i k : Fin (d + 1)) :
    basisIdempotent A b i (b k) = if i = k then b i else 0 :=
  primitiveIdempotent_apply_eigenbasis
    (injective_basisDiag_of_isLeonardBasis hb hbstar)
    (apply_basis_of_isLeonardBasis hb) i k

/-- Action of a sandwiched operator `(basisIdempotent A b i * T * basisIdempotent A b j)` on
`b k`. -/
theorem sandwich_basisIdempotent_apply {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    (T : Module.End K V) (i j k : Fin (d + 1)) :
    (basisIdempotent A b i * T * basisIdempotent A b j) (b k) =
      if j = k then LinearMap.toMatrix b b T i j • b i else 0 := by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, basisIdempotent_apply_basis hb hbstar]
  split_ifs with hjk
  · subst hjk
    have hTj : T (b j) = ∑ m : Fin (d + 1), LinearMap.toMatrix b b T m j • b m := by
      conv_lhs => rw [← b.sum_repr (T (b j))]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← LinearMap.toMatrix_apply]
    rw [hTj, map_sum, Finset.sum_eq_single i]
    · simp [basisIdempotent_apply_basis hb hbstar]
    · intro m _ hmi
      simp [basisIdempotent_apply_basis hb hbstar, hmi.symm]
    · simp
  · simp

/-- `basisIdempotent A b i * T * basisIdempotent A b j = 0` if and only if
`(LinearMap.toMatrix b b T) i j = 0`. -/
theorem sandwich_basisIdempotent_eq_zero_iff {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    (T : Module.End K V) (i j : Fin (d + 1)) :
    basisIdempotent A b i * T * basisIdempotent A b j = 0 ↔
      LinearMap.toMatrix b b T i j = 0 := by
  constructor
  · intro h0
    have hj := LinearMap.congr_fun h0 (b j)
    simp only [sandwich_basisIdempotent_apply hb hbstar, ↓reduceIte,
      LinearMap.zero_apply, smul_eq_zero] at hj
    exact hj.resolve_right (b.ne_zero i)
  · intro hij
    apply b.ext
    intro k
    rw [sandwich_basisIdempotent_apply hb hbstar, hij, zero_smul, ite_self,
      LinearMap.zero_apply]

/-- Trace identity $a^*_i = \mathrm{tr}(E_i A^*)$ for the `i`-th diagonal entry of `Astar` in a
Leonard basis `b` of `(A, Astar)`. -/
theorem basisDiag_eq_trace_basisIdempotent_mul {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    (i : Fin (d + 1)) :
    basisDiag Astar b i = LinearMap.trace K V (basisIdempotent A b i * Astar) := by
  rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diag_apply, LinearMap.toMatrix_apply, mul_apply_eq_comp]
    have hAb : Astar (b i) = ∑ m : Fin (d + 1), LinearMap.toMatrix b b Astar m i • b m := by
      conv_lhs => rw [← b.sum_repr (Astar (b i))]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← LinearMap.toMatrix_apply]
    rw [hAb, map_sum, Finset.sum_eq_single i]
    · simp [basisIdempotent_apply_basis hb hbstar]
    · intro m _ hmi
      simp [basisIdempotent_apply_basis hb hbstar, hmi.symm]
    · simp
  · intro k _ hki
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, mul_apply_eq_comp]
    have hAk : Astar (b k) = ∑ m : Fin (d + 1), LinearMap.toMatrix b b Astar m k • b m := by
      conv_lhs => rw [← b.sum_repr (Astar (b k))]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← LinearMap.toMatrix_apply]
    rw [hAk, map_sum]
    have honly_i : (∑ m : Fin (d + 1),
        LinearMap.toMatrix b b Astar m k • basisIdempotent A b i (b m)) =
        LinearMap.toMatrix b b Astar i k • b i := by
      rw [Finset.sum_eq_single i]
      · simp [basisIdempotent_apply_basis hb hbstar]
      · intro m _ hmi
        simp [basisIdempotent_apply_basis hb hbstar, hmi.symm]
      · simp
    simp only [map_smul]
    rw [honly_i, map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_eq_of_ne hki]
  · simp

/-- Dual idempotent off-tridiagonal vanishing: $E^*_i A E^*_j = 0$ when $|i - j| > 1$. -/
theorem basisIdempotent_mul_eq_zero_of_dist_gt_one {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    {i j : Fin (d + 1)} (hij : 1 < |(i : ℤ) - (j : ℤ)|) :
    basisIdempotent Astar bstar i * A * basisIdempotent Astar bstar j = 0 :=
  (sandwich_basisIdempotent_eq_zero_iff hbstar hb A i j).mpr
    (hbstar.2.eq_zero_of_dist_gt_one hij)

/-- Dual idempotent adjacent nonvanishing: $E^*_i A E^*_j \neq 0$ when $|i - j| = 1$. -/
theorem basisIdempotent_mul_ne_zero_of_dist_eq_one {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    {i j : Fin (d + 1)} (hij : |(i : ℤ) - (j : ℤ)| = 1) :
    basisIdempotent Astar bstar i * A * basisIdempotent Astar bstar j ≠ 0 := by
  rw [Ne, sandwich_basisIdempotent_eq_zero_iff hbstar hb A i j]
  exact hbstar.2.ne_zero_of_dist_eq_one hij

/-- Primary idempotent off-tridiagonal vanishing: $E_i A^* E_j = 0$ when $|i - j| > 1$. -/
theorem dual_basisIdempotent_mul_eq_zero_of_dist_gt_one {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    {i j : Fin (d + 1)} (hij : 1 < |(i : ℤ) - (j : ℤ)|) :
    basisIdempotent A b i * Astar * basisIdempotent A b j = 0 :=
  basisIdempotent_mul_eq_zero_of_dist_gt_one hbstar hb hij

/-- Primary idempotent adjacent nonvanishing: $E_i A^* E_j \neq 0$ when $|i - j| = 1$. -/
theorem dual_basisIdempotent_mul_ne_zero_of_dist_eq_one {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    {i j : Fin (d + 1)} (hij : |(i : ℤ) - (j : ℤ)| = 1) :
    basisIdempotent A b i * Astar * basisIdempotent A b j ≠ 0 :=
  basisIdempotent_mul_ne_zero_of_dist_eq_one hbstar hb hij

/-- Diagonal sandwich identity $E^*_i A E^*_i = a_i E^*_i$ in the dual primitive idempotents. -/
theorem basisIdempotent_mul_self_eq_smul {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    (i : Fin (d + 1)) :
    basisIdempotent Astar bstar i * A * basisIdempotent Astar bstar i =
      basisDiag A bstar i • basisIdempotent Astar bstar i := by
  apply bstar.ext
  intro k
  rw [sandwich_basisIdempotent_apply hbstar hb A i i k, LinearMap.smul_apply,
    basisIdempotent_apply_basis hbstar hb i k, basisDiag_def]
  split_ifs <;> simp

/-- Diagonal sandwich identity $E_i A^* E_i = a^*_i E_i$ in the primary primitive idempotents. -/
theorem dual_basisIdempotent_mul_self_eq_smul {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    (i : Fin (d + 1)) :
    basisIdempotent A b i * Astar * basisIdempotent A b i =
      basisDiag Astar b i • basisIdempotent A b i :=
  basisIdempotent_mul_self_eq_smul hbstar hb i

/-- Power vanishing identity $E^*_i A^r E^*_j = 0$ for $0 \le r < |i - j|$. -/
theorem basisIdempotent_pow_eq_zero_of_lt {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    {r : ℕ} {i j : Fin (d + 1)} (hr : (r : ℤ) < |(i : ℤ) - (j : ℤ)|) :
    basisIdempotent Astar bstar i * A ^ r * basisIdempotent Astar bstar j = 0 := by
  rw [sandwich_basisIdempotent_eq_zero_iff hbstar hb (A ^ r) i j, ← LinearMap.toMatrix_pow]
  exact hbstar.2.isTridiagonal.pow_apply_eq_zero_of_lt hr

/-- Boundary power nonvanishing $E^*_i A^r E^*_j \neq 0$ when $r = |i - j|$. -/
theorem basisIdempotent_pow_ne_zero_of_eq {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    {r : ℕ} {i j : Fin (d + 1)} (hr : (r : ℤ) = |(i : ℤ) - (j : ℤ)|) :
    basisIdempotent Astar bstar i * A ^ r * basisIdempotent Astar bstar j ≠ 0 := by
  rw [Ne, sandwich_basisIdempotent_eq_zero_iff hbstar hb (A ^ r) i j, ← LinearMap.toMatrix_pow]
  exact hbstar.2.pow_apply_ne_zero_of_eq hr

private lemma expand_pow_mul_pow {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    (r s : ℕ) (i j : Fin (d + 1)) :
    basisIdempotent Astar bstar i * A ^ r * Astar * A ^ s *
        basisIdempotent Astar bstar j =
      ∑ k : Fin (d + 1), basisDiag Astar bstar k •
        ((basisIdempotent Astar bstar i * A ^ r * basisIdempotent Astar bstar k) *
          (basisIdempotent Astar bstar k * A ^ s * basisIdempotent Astar bstar j)) := by
  have hθ := injective_basisDiag_of_isLeonardBasis hbstar hb
  have hact := apply_basis_of_isLeonardBasis hbstar
  have hAstar : Astar = ∑ k : Fin (d + 1),
      basisDiag Astar bstar k • basisIdempotent Astar bstar k :=
    (sum_smul_primitiveIdempotent hθ hact).symm
  have hsplit : basisIdempotent Astar bstar i * A ^ r * Astar * A ^ s *
      basisIdempotent Astar bstar j =
      basisIdempotent Astar bstar i * A ^ r *
        (∑ k : Fin (d + 1), basisDiag Astar bstar k • basisIdempotent Astar bstar k) *
        A ^ s * basisIdempotent Astar bstar j := by
    rw [← hAstar]
  rw [hsplit]
  simp only [Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have hidem : basisIdempotent Astar bstar k * basisIdempotent Astar bstar k =
      basisIdempotent Astar bstar k := by
    simp [basisIdempotent_def, primitiveIdempotent_mul_primitiveIdempotent hθ hact]
  calc
    basisIdempotent Astar bstar i * A ^ r * basisIdempotent Astar bstar k * A ^ s *
        basisIdempotent Astar bstar j
        = basisIdempotent Astar bstar i * A ^ r *
            (basisIdempotent Astar bstar k * basisIdempotent Astar bstar k) * A ^ s *
            basisIdempotent Astar bstar j := by rw [hidem]
    _ = (basisIdempotent Astar bstar i * A ^ r * basisIdempotent Astar bstar k) *
          (basisIdempotent Astar bstar k * A ^ s * basisIdempotent Astar bstar j) := by
          simp only [mul_assoc]

private lemma expand_pow_add {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    (r s : ℕ) (i j : Fin (d + 1)) :
    basisIdempotent Astar bstar i * A ^ (r + s) * basisIdempotent Astar bstar j =
      ∑ k : Fin (d + 1),
        (basisIdempotent Astar bstar i * A ^ r * basisIdempotent Astar bstar k) *
          (basisIdempotent Astar bstar k * A ^ s * basisIdempotent Astar bstar j) := by
  have hθ := injective_basisDiag_of_isLeonardBasis hbstar hb
  have hact := apply_basis_of_isLeonardBasis hbstar
  have hone : (1 : Module.End K V) = ∑ k : Fin (d + 1), basisIdempotent Astar bstar k :=
    (sum_primitiveIdempotent hθ hact).symm
  calc
    basisIdempotent Astar bstar i * A ^ (r + s) * basisIdempotent Astar bstar j
        = basisIdempotent Astar bstar i * A ^ r * 1 * A ^ s *
            basisIdempotent Astar bstar j := by
          simp only [mul_one, pow_add, mul_assoc]
    _ = ∑ k : Fin (d + 1),
          (basisIdempotent Astar bstar i * A ^ r * basisIdempotent Astar bstar k) *
            (basisIdempotent Astar bstar k * A ^ s * basisIdempotent Astar bstar j) := by
        rw [hone]
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hidem : basisIdempotent Astar bstar k * basisIdempotent Astar bstar k =
            basisIdempotent Astar bstar k := by
          simp [basisIdempotent_def, primitiveIdempotent_mul_primitiveIdempotent hθ hact]
        calc
          basisIdempotent Astar bstar i * A ^ r * basisIdempotent Astar bstar k * A ^ s *
              basisIdempotent Astar bstar j
              = basisIdempotent Astar bstar i * A ^ r *
                  (basisIdempotent Astar bstar k * basisIdempotent Astar bstar k) * A ^ s *
                  basisIdempotent Astar bstar j := by rw [hidem]
          _ = (basisIdempotent Astar bstar i * A ^ r * basisIdempotent Astar bstar k) *
                (basisIdempotent Astar bstar k * A ^ s * basisIdempotent Astar bstar j) := by
                simp only [mul_assoc]

/-- Upward shift sandwich identity: when $(i : \mathbb{Z}) - (j : \mathbb{Z}) = r + s$,
$E^*_i A^r A^* A^s E^*_j = \theta^*_{j+s} E^*_i A^{r+s} E^*_j$. -/
theorem basisIdempotent_pow_mul_pow_of_sub_eq {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    {r s : ℕ} {i j : Fin (d + 1)} (hij : (i : ℤ) - (j : ℤ) = (r : ℤ) + (s : ℤ)) :
    basisIdempotent Astar bstar i * A ^ r * Astar * A ^ s *
        basisIdempotent Astar bstar j =
      basisDiag Astar bstar ⟨(j : ℕ) + s, by have := i.isLt; omega⟩ •
        (basisIdempotent Astar bstar i * A ^ (r + s) * basisIdempotent Astar bstar j) := by
  let k₀ : Fin (d + 1) := ⟨(j : ℕ) + s, by have := i.isLt; omega⟩
  have vanish : ∀ k : Fin (d + 1), k ≠ k₀ →
      (basisIdempotent Astar bstar i * A ^ r * basisIdempotent Astar bstar k) *
        (basisIdempotent Astar bstar k * A ^ s * basisIdempotent Astar bstar j) = 0 := by
    intro k hk
    have hk_ne : (k : ℤ) ≠ (j : ℤ) + (s : ℤ) := by
      intro heq
      apply hk
      apply Fin.ext
      simp [k₀]
      omega
    by_cases h1 : (r : ℤ) < |(i : ℤ) - (k : ℤ)|
    · rw [basisIdempotent_pow_eq_zero_of_lt hb hbstar h1, zero_mul]
    · have h2 : (s : ℤ) < |(k : ℤ) - (j : ℤ)| := by
        rcases le_or_gt (k : ℤ) (i : ℤ) with hki | hki
        · rw [abs_of_nonneg (sub_nonneg.mpr hki)] at h1
          rcases le_or_gt (j : ℤ) (k : ℤ) with hjk | hjk
          · rw [abs_of_nonneg (sub_nonneg.mpr hjk)]; omega
          · rw [abs_of_neg (sub_neg.mpr hjk)]; omega
        · rw [abs_of_neg (sub_neg.mpr hki)] at h1
          rw [abs_of_nonneg (by omega)]; omega
      rw [basisIdempotent_pow_eq_zero_of_lt hb hbstar h2, mul_zero]
  rw [expand_pow_mul_pow hb hbstar, expand_pow_add hb hbstar,
    Finset.sum_eq_single k₀ (fun k _ hk ↦ by rw [vanish k hk, smul_zero]) (by simp),
    Finset.sum_eq_single k₀ (fun k _ hk ↦ vanish k hk) (by simp)]

/-- Downward shift sandwich identity: when $(j : \mathbb{Z}) - (i : \mathbb{Z}) = r + s$,
$E^*_i A^r A^* A^s E^*_j = \theta^*_{j-s} E^*_i A^{r+s} E^*_j$. -/
theorem basisIdempotent_pow_mul_pow_of_rev_sub_eq {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    {r s : ℕ} {i j : Fin (d + 1)} (hij : (j : ℤ) - (i : ℤ) = (r : ℤ) + (s : ℤ)) :
    basisIdempotent Astar bstar i * A ^ r * Astar * A ^ s *
        basisIdempotent Astar bstar j =
      basisDiag Astar bstar ⟨(j : ℕ) - s, by have := j.isLt; omega⟩ •
        (basisIdempotent Astar bstar i * A ^ (r + s) * basisIdempotent Astar bstar j) := by
  let k₀ : Fin (d + 1) := ⟨(j : ℕ) - s, by have := j.isLt; omega⟩
  have vanish : ∀ k : Fin (d + 1), k ≠ k₀ →
      (basisIdempotent Astar bstar i * A ^ r * basisIdempotent Astar bstar k) *
        (basisIdempotent Astar bstar k * A ^ s * basisIdempotent Astar bstar j) = 0 := by
    intro k hk
    have hk_ne : (k : ℤ) ≠ (j : ℤ) - (s : ℤ) := by
      intro heq
      apply hk
      apply Fin.ext
      simp [k₀]
      omega
    by_cases h1 : (r : ℤ) < |(i : ℤ) - (k : ℤ)|
    · rw [basisIdempotent_pow_eq_zero_of_lt hb hbstar h1, zero_mul]
    · have h2 : (s : ℤ) < |(k : ℤ) - (j : ℤ)| := by
        rcases le_or_gt (i : ℤ) (k : ℤ) with hik | hik
        · rw [abs_of_nonpos (sub_nonpos.mpr hik)] at h1
          rcases le_or_gt (j : ℤ) (k : ℤ) with hjk | hjk
          · rw [abs_of_nonneg (sub_nonneg.mpr hjk)]; omega
          · rw [abs_of_neg (sub_neg.mpr hjk)]; omega
        · rw [abs_of_nonneg (by omega)] at h1
          rw [abs_of_neg (by omega)]; omega
      rw [basisIdempotent_pow_eq_zero_of_lt hb hbstar h2, mul_zero]
  rw [expand_pow_mul_pow hb hbstar, expand_pow_add hb hbstar,
    Finset.sum_eq_single k₀ (fun k _ hk ↦ by rw [vanish k hk, smul_zero]) (by simp),
    Finset.sum_eq_single k₀ (fun k _ hk ↦ vanish k hk) (by simp)]

/-- Mixed power vanishing identity: when $|i - j| > r + s$, $E^*_i A^r A^* A^s E^*_j = 0$. -/
theorem basisIdempotent_pow_mul_pow_eq_zero_of_gt {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    {r s : ℕ} {i j : Fin (d + 1)} (hij : (r : ℤ) + (s : ℤ) < |(i : ℤ) - (j : ℤ)|) :
    basisIdempotent Astar bstar i * A ^ r * Astar * A ^ s *
        basisIdempotent Astar bstar j = 0 := by
  rw [expand_pow_mul_pow hb hbstar]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases h1 : (r : ℤ) < |(i : ℤ) - (k : ℤ)|
  · rw [basisIdempotent_pow_eq_zero_of_lt hb hbstar h1, zero_mul, smul_zero]
  · have h2 : (s : ℤ) < |(k : ℤ) - (j : ℤ)| := by
      have htri := abs_sub_le (i : ℤ) (k : ℤ) (j : ℤ)
      omega
    rw [basisIdempotent_pow_eq_zero_of_lt hb hbstar h2, mul_zero, smul_zero]

end GeneralSetting

end Module.End
