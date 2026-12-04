module

public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Int.Basic

/-!
# Minkowski's Congruence Torsion-Freeness Theorem and Ramified Valuation Bounds

For an arithmetic subgroup of an algebraic group over a number field, passing to a finite-index
torsion-free normal congruence subgroup is the foundational step in the Borel--Serre construction
of finite Eilenberg--MacLane classifying spaces and virtual cohomological dimension (H. Minkowski,
1887; J.-P. Serre, 1971; A. Borel and J.-P. Serre, 1973). This module develops the ideal-adic and
Dedekind-domain theory of torsion in principal congruence subgroups of general and special linear
groups:

* **Principal congruence kernels**: `congruenceKernelGL` and `congruenceKernelSL` on
  `Matrix.GeneralLinearGroup (Fin n) R` and `Matrix.SpecialLinearGroup (Fin n) R`, with entrywise
  characterizations (`mem_congruenceKernelGL_iff`, `mem_congruenceKernelSL_iff`), normality,
  monotonicity in the level ideal, and finite index whenever `R ⧸ I` is finite
  (`congruenceKernelGL_finiteIndex`, `congruenceKernelSL_finiteIndex`).
* **Binomial matrix congruence identity**: `one_add_matrix_pow_eq` and
  `one_add_matrix_pow_two_le_eq` expanding `(1 + A) ^ q` into `1 + q • A` and higher-order powers,
  together with `nsmul_sub_one_eq_neg_sum_of_pow_eq_one` for torsion elements in `GL_n(R)`.
* **Prime-order coprime and ramified valuation obstructions**: Krull intersection extraction of the
  maximal `P`-adic matrix valuation (`exists_maximal_matrix_ideal_pow`), coprime prime-order
  triviality (`eq_one_of_pow_prime_eq_one_of_notMem`, `eq_one_of_pow_prime_eq_one_of_ne`), the
  Dedekind-domain ramified obstruction under `e < (p - 1) * k`
  (`eq_one_of_pow_prime_eq_one_of_ramification_lt`), prime-power congruence torsion-freeness
  (`isMulTorsionFree_congruenceKernelGL_pow_of_ramification_lt`), and eventual prime-power
  torsion-freeness over `𝓞 K` (`exists_pow_isMulTorsionFree_congruenceKernelGL_ringOfIntegers`).
* **Minkowski's classical theorem over `ℤ` (`m ≥ 3`) and exact level-`2` exponent bound**:
  torsion-freeness of `Γ_n(ℤ, mℤ)` for all `n` and `m ≥ 3`
  (`isMulTorsionFree_congruenceKernelGL_int`, `isMulTorsionFree_congruenceKernelSL_int`), the
  squaring inclusion `Γ_n(ℤ, 2ℤ)^2 ⊆ Γ_n(ℤ, 4ℤ)` (`sq_mem_congruenceKernelGL_int_four_of_mem_two`),
  and `pow_two_eq_one_of_isOfFinOrder_level_two` proving `g ^ 2 = 1` for every torsion element of
  `Γ_n(ℤ, 2ℤ)`.
* **Serre--Minkowski two-prime torsion-freeness over arbitrary number fields `𝓞 K`**:
  torsion-freeness of `congruenceKernelGL n (P ⊓ Q)` above distinct rational primes
  (`isMulTorsionFree_congruenceKernelGL_inf_of_ne_primes`), unconditional torsion-freeness of
  `Γ_n(𝓞 K, N)` whenever `p * ℓ ∣ N`
  (`isMulTorsionFree_congruenceKernelGL_ringOfIntegers_mul_primes`,
  `isMulTorsionFree_congruenceKernelGL_ringOfIntegers_of_mul_primes_dvd`), and existence of
  finite-index normal torsion-free congruence subgroups in `GL_n(𝓞 K)` and `SL_n(𝓞 K)`
  (`exists_finiteIndex_normal_torsionFree_congruenceGL`,
  `exists_finiteIndex_normal_torsionFree_congruenceSL`).
* **Concrete torsion witnesses and ramification sharpness counterexamples**: explicit order-`2`
  central and diagonal reflection witnesses at `m = 2` (`negOneLevelTwo`, `diagReflectionLevelTwo`)
  giving the exact dichotomy `isMulTorsionFree_congruenceKernelGL_int_iff`, explicit order-`4` and
  order-`6` matrices in `SL_2(ℤ)` at `m = 1` (`sl2OrderFour`, `sl2OrderSix`), and sharpness of
  `e < (p - 1) * k` at `(1 - i) ⊂ ℤ[i]` (`gaussianScalarILevelOne`, `gaussianNegOneLevelTwo`,
  `isMulTorsionFree_congruenceKernelGL_gaussianPrimeAboveTwo_pow_iff`).

## References

* H. Minkowski, *Zur Theorie der positiven quadratischen Formen*, J. Reine Angew. Math. 101 (1887),
  196--202.
* J.-P. Serre, *Cohomologie des groupes discrets*, Ann. of Math. Stud. 70 (1971), 77--169.
* A. Borel and J.-P. Serre, *Corners and arithmetic groups*, Comment. Math. Helv. 48 (1973),
  436--491, Section 1.2.
-/

public section

namespace PaperLib.Algebra.KTheory.MinkowskiTorsion

open scoped NumberField

/-! ## Section 1: Principal Congruence Subgroups of `GL_n(R)` and `SL_n(R)` -/

section CongruenceKernels

/-- The principal congruence subgroup `Γ_n(R, I) = ker(GL_n(R) → GL_n(R ⧸ I))` of level `I`. -/
def congruenceKernelGL (n : ℕ) {R : Type*} [CommRing R] (I : Ideal R) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) R) :=
  (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I)).ker

/-- The principal congruence subgroup `ker(SL_n(R) → SL_n(R ⧸ I))` of level `I`. -/
def congruenceKernelSL (n : ℕ) {R : Type*} [CommRing R] (I : Ideal R) :
    Subgroup (Matrix.SpecialLinearGroup (Fin n) R) :=
  (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker

/-- `congruenceKernelGL n I` is definitionally the kernel of reduction modulo `I` on `GL_n(R)`. -/
theorem congruenceKernelGL_def (n : ℕ) {R : Type*} [CommRing R] (I : Ideal R) :
    congruenceKernelGL n I = (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I)).ker := by
  rfl

/-- `congruenceKernelSL n I` is definitionally the kernel of reduction modulo `I` on `SL_n(R)`. -/
theorem congruenceKernelSL_def (n : ℕ) {R : Type*} [CommRing R] (I : Ideal R) :
    congruenceKernelSL n I = (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker := by
  rfl

/-- Every principal congruence subgroup `congruenceKernelGL n I` is normal in `GL_n(R)`. -/
theorem congruenceKernelGL_normal (n : ℕ) {R : Type*} [CommRing R] (I : Ideal R) :
    (congruenceKernelGL n I).Normal :=
  MonoidHom.normal_ker (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I))

/-- Every principal congruence subgroup `congruenceKernelSL n I` is normal in `SL_n(R)`. -/
theorem congruenceKernelSL_normal (n : ℕ) {R : Type*} [CommRing R] (I : Ideal R) :
    (congruenceKernelSL n I).Normal :=
  MonoidHom.normal_ker (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I))

/-- Entrywise characterization of `congruenceKernelGL n I`: `g ∈ GL_n(R)` lies in the congruence
kernel modulo `I` if and only if every entry of `g - 1` belongs to `I`. -/
theorem mem_congruenceKernelGL_iff {n : ℕ} {R : Type*} [CommRing R] {I : Ideal R}
    {g : Matrix.GeneralLinearGroup (Fin n) R} :
    g ∈ congruenceKernelGL n I ↔
      ∀ i j : Fin n, ((g : Matrix (Fin n) (Fin n) R) - 1) i j ∈ I := by
  rw [congruenceKernelGL, MonoidHom.mem_ker, Units.ext_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.coe_one, Matrix.sub_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, Matrix.one_apply_eq, ← RingHom.map_one (Ideal.Quotient.mk I),
      ← sub_eq_zero, ← RingHom.map_sub, Ideal.Quotient.eq_zero_iff_mem]
  · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij, sub_zero,
      Ideal.Quotient.eq_zero_iff_mem]

/-- Entrywise characterization of `congruenceKernelSL n I`: `g ∈ SL_n(R)` lies in the congruence
kernel modulo `I` if and only if every entry of `g.1 - 1` belongs to `I`. -/
theorem mem_congruenceKernelSL_iff {n : ℕ} {R : Type*} [CommRing R] {I : Ideal R}
    {g : Matrix.SpecialLinearGroup (Fin n) R} :
    g ∈ congruenceKernelSL n I ↔ ∀ i j : Fin n, (g.1 - 1) i j ∈ I := by
  rw [congruenceKernelSL, MonoidHom.mem_ker]
  refine ⟨fun hg i j ↦ ?_, fun hg ↦ Subtype.ext (Matrix.ext fun i j ↦ ?_)⟩
  · have hmat : (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I) g).1 = 1 :=
      congrArg Subtype.val hg
    have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) (R ⧸ I) ↦ M i j) hmat
    simp only [Matrix.SpecialLinearGroup.map_apply_coe,
      Matrix.map_apply] at hentry
    rw [Matrix.sub_apply]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq] at hentry ⊢
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hentry, map_one, sub_self]
    · rw [Matrix.one_apply_ne hij] at hentry ⊢
      rwa [sub_zero, ← Ideal.Quotient.eq_zero_iff_mem]
  · have hmem : (g.1 - 1) i j ∈ I := hg i j
    rw [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
      Matrix.SpecialLinearGroup.coe_one]
    rw [Matrix.sub_apply, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero] at hmem
    by_cases hij : i = j
    · subst hij
      simpa only [Matrix.one_apply_eq, map_one] using hmem
    · simpa only [Matrix.one_apply_ne hij, map_zero] using hmem

/-- `congruenceKernelSL n I` is the pullback of `congruenceKernelGL n I` along `toGL`. -/
theorem congruenceKernelSL_eq_comap (n : ℕ) {R : Type*} [CommRing R] (I : Ideal R) :
    congruenceKernelSL n I =
      (congruenceKernelGL n I).comap Matrix.SpecialLinearGroup.toGL := by
  ext g
  rw [Subgroup.mem_comap, mem_congruenceKernelSL_iff, mem_congruenceKernelGL_iff]
  rfl

/-- Membership in `congruenceKernelSL n I` is equivalent to `toGL g ∈ congruenceKernelGL n I`. -/
theorem mem_congruenceKernelSL_iff_toGL {n : ℕ} {R : Type*} [CommRing R] {I : Ideal R}
    {g : Matrix.SpecialLinearGroup (Fin n) R} :
    g ∈ congruenceKernelSL n I ↔ Matrix.SpecialLinearGroup.toGL g ∈ congruenceKernelGL n I := by
  rw [congruenceKernelSL_eq_comap, Subgroup.mem_comap]

/-- At the unit ideal `⊤`, `congruenceKernelGL n ⊤` is the full group `GL_n(R)`. -/
@[scoped simp]
theorem congruenceKernelGL_top (n : ℕ) (R : Type*) [CommRing R] :
    congruenceKernelGL n (⊤ : Ideal R) = ⊤ := by
  ext g
  simp only [mem_congruenceKernelGL_iff, Submodule.mem_top, Subgroup.mem_top, implies_true]

/-- At the unit ideal `⊤`, `congruenceKernelSL n ⊤` is the full group `SL_n(R)`. -/
@[scoped simp]
theorem congruenceKernelSL_top (n : ℕ) (R : Type*) [CommRing R] :
    congruenceKernelSL n (⊤ : Ideal R) = ⊤ := by
  ext g
  simp only [mem_congruenceKernelSL_iff, Submodule.mem_top, Subgroup.mem_top, implies_true]

/-- At the zero ideal `⊥`, `congruenceKernelGL n ⊥` is the trivial subgroup `⊥`. -/
@[scoped simp]
theorem congruenceKernelGL_bot (n : ℕ) (R : Type*) [CommRing R] :
    congruenceKernelGL n (⊥ : Ideal R) = ⊥ := by
  ext g
  rw [mem_congruenceKernelGL_iff, Subgroup.mem_bot, Units.ext_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [Ideal.mem_bot, Matrix.sub_apply, Matrix.GeneralLinearGroup.coe_one, sub_eq_zero]

/-- At the zero ideal `⊥`, `congruenceKernelSL n ⊥` is the trivial subgroup `⊥`. -/
@[scoped simp]
theorem congruenceKernelSL_bot (n : ℕ) (R : Type*) [CommRing R] :
    congruenceKernelSL n (⊥ : Ideal R) = ⊥ := by
  ext g
  rw [congruenceKernelSL_eq_comap, congruenceKernelGL_bot, Subgroup.mem_comap, Subgroup.mem_bot,
    Subgroup.mem_bot, ← map_one Matrix.SpecialLinearGroup.toGL,
    Matrix.SpecialLinearGroup.toGL_injective.eq_iff]

/-- Monotonicity of `congruenceKernelGL` with respect to ideal inclusion `I ≤ J`. -/
theorem congruenceKernelGL_mono (n : ℕ) {R : Type*} [CommRing R] {I J : Ideal R} (hIJ : I ≤ J) :
    congruenceKernelGL n I ≤ congruenceKernelGL n J := fun _ hg ↦
  mem_congruenceKernelGL_iff.mpr fun i j ↦ hIJ (mem_congruenceKernelGL_iff.mp hg i j)

/-- Monotonicity of `congruenceKernelSL` with respect to ideal inclusion `I ≤ J`. -/
theorem congruenceKernelSL_mono (n : ℕ) {R : Type*} [CommRing R] {I J : Ideal R} (hIJ : I ≤ J) :
    congruenceKernelSL n I ≤ congruenceKernelSL n J := fun _ hg ↦
  mem_congruenceKernelSL_iff.mpr fun i j ↦ hIJ (mem_congruenceKernelSL_iff.mp hg i j)

/-- Torsion-freeness descends from a larger level ideal `J` to any sub-ideal `I ≤ J`. -/
theorem isMulTorsionFree_congruenceKernelGL_of_le {n : ℕ} {R : Type*} [CommRing R]
    {I J : Ideal R} (hIJ : I ≤ J) (hTF : IsMulTorsionFree (congruenceKernelGL n J)) :
    IsMulTorsionFree (congruenceKernelGL n I) :=
  (Subgroup.inclusion_injective (congruenceKernelGL_mono n hIJ)).isMulTorsionFree
    (Subgroup.inclusion (congruenceKernelGL_mono n hIJ))

/-- Canonical injective group homomorphism `congruenceKernelSL n I →* congruenceKernelGL n I`. -/
def congruenceKernelSLToGL (n : ℕ) {R : Type*} [CommRing R] (I : Ideal R) :
    congruenceKernelSL n I →* congruenceKernelGL n I where
  toFun g := ⟨Matrix.SpecialLinearGroup.toGL g.1, mem_congruenceKernelSL_iff_toGL.mp g.2⟩
  map_one' := Subtype.ext (map_one Matrix.SpecialLinearGroup.toGL)
  map_mul' x y := Subtype.ext (map_mul Matrix.SpecialLinearGroup.toGL x.1 y.1)

/-- `congruenceKernelSLToGL n I` is injective. -/
theorem congruenceKernelSLToGL_injective (n : ℕ) {R : Type*} [CommRing R] (I : Ideal R) :
    Function.Injective (congruenceKernelSLToGL n I) := fun _ _ hxy ↦
  Subtype.ext (Matrix.SpecialLinearGroup.toGL_injective (congrArg Subtype.val hxy))

/-- If `congruenceKernelGL n I` is torsion-free, then `congruenceKernelSL n I` is torsion-free. -/
theorem isMulTorsionFree_congruenceKernelSL_of_gl {n : ℕ} {R : Type*} [CommRing R]
    {I : Ideal R} (hTF : IsMulTorsionFree (congruenceKernelGL n I)) :
    IsMulTorsionFree (congruenceKernelSL n I) :=
  (congruenceKernelSLToGL_injective n I).isMulTorsionFree (congruenceKernelSLToGL n I)

/-- Whenever `R ⧸ I` is finite, `congruenceKernelGL n I` has finite index in `GL_n(R)`. -/
theorem congruenceKernelGL_finiteIndex (n : ℕ) {R : Type*} [CommRing R] (I : Ideal R)
    [Finite (R ⧸ I)] : (congruenceKernelGL n I).FiniteIndex := by
  let φ := Matrix.GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)
  have hgl_fin : Finite (Matrix.GeneralLinearGroup (Fin n) (R ⧸ I)) :=
    Finite.of_injective (fun u : Matrix.GeneralLinearGroup (Fin n) (R ⧸ I) ↦ u.val)
      Units.val_injective
  have hrange_fin : Finite φ.range := Subtype.finite
  have hquot_fin : Finite (Matrix.GeneralLinearGroup (Fin n) R ⧸ congruenceKernelGL n I) :=
    Finite.of_equiv φ.range (QuotientGroup.quotientKerEquivRange φ).symm.toEquiv
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Whenever `R ⧸ I` is finite, `congruenceKernelSL n I` has finite index in `SL_n(R)`. -/
theorem congruenceKernelSL_finiteIndex (n : ℕ) {R : Type*} [CommRing R] (I : Ideal R)
    [Finite (R ⧸ I)] : (congruenceKernelSL n I).FiniteIndex := by
  let ψ := Matrix.SpecialLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)
  have hsl_fin : Finite (Matrix.SpecialLinearGroup (Fin n) (R ⧸ I)) :=
    Finite.of_injective (fun u : Matrix.SpecialLinearGroup (Fin n) (R ⧸ I) ↦ u.1)
      Subtype.val_injective
  have hrange_fin : Finite ψ.range := Subtype.finite
  have hquot_fin : Finite (Matrix.SpecialLinearGroup (Fin n) R ⧸ congruenceKernelSL n I) :=
    Finite.of_equiv ψ.range (QuotientGroup.quotientKerEquivRange ψ).symm.toEquiv
  exact Subgroup.finiteIndex_of_finite_quotient

end CongruenceKernels

/-! ## Section 2: Binomial Matrix Congruence Identity and Valuation Arithmetic -/

section BinomialMatrixCongruence

/-- Entrywise ideal multiplication rule for matrix products `A * B`. -/
theorem matrix_mul_entry_mem_mul {n : ℕ} {R : Type*} [CommRing R] {I J : Ideal R}
    {A B : Matrix (Fin n) (Fin n) R} (hA : ∀ i j, A i j ∈ I) (hB : ∀ i j, B i j ∈ J) :
    ∀ i j : Fin n, (A * B) i j ∈ I * J := fun i j ↦ by
  rw [Matrix.mul_apply]
  exact Submodule.sum_mem (I * J) fun k _ ↦ Ideal.mul_mem_mul (hA i k) (hB k j)

/-- If all entries of `A` lie in `I`, then all entries of `A ^ m` lie in `I ^ m`. -/
theorem matrix_pow_entry_mem_pow {n : ℕ} {R : Type*} [CommRing R] {I : Ideal R}
    {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j, A i j ∈ I) :
    ∀ (m : ℕ) (i j : Fin n), (A ^ m) i j ∈ I ^ m
  | 0, _, _ => by
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | m + 1, i, j => by
    rw [pow_succ, pow_succ]
    exact matrix_mul_entry_mem_mul (matrix_pow_entry_mem_pow hA m) hA i j

private lemma matrix_pow_entry_mem_pow_mul {n : ℕ} {R : Type*} [CommRing R] {I : Ideal R}
    {A : Matrix (Fin n) (Fin n) R} {t : ℕ} (hA : ∀ i j, A i j ∈ I ^ t) (j : ℕ) :
    ∀ r s : Fin n, (A ^ j) r s ∈ I ^ (j * t) := fun r s ↦ by
  have hmem := matrix_pow_entry_mem_pow hA j r s
  rwa [← pow_mul, mul_comm t j] at hmem

/-- If `d ∣ c` and all entries of `B` lie in `J`, then all entries of `c • B` lie in `(d) * J`. -/
theorem matrix_nsmul_entry_mem_span_mul {n : ℕ} {R : Type*} [CommRing R] {J : Ideal R}
    {B : Matrix (Fin n) (Fin n) R} {d c : ℕ} (hdc : d ∣ c) (hB : ∀ i j, B i j ∈ J) :
    ∀ i j : Fin n, (c • B) i j ∈ Ideal.span {(d : R)} * J := by
  rcases hdc with ⟨u, rfl⟩
  intro i j
  rw [Matrix.smul_apply, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
  exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (d : R))
    (Ideal.mul_mem_left J (u : R) (hB i j))

private lemma range_succ_eq_insert_zero_one_Icc {q : ℕ} (hq : 1 ≤ q) :
    Finset.range (q + 1) = insert 0 (insert 1 (Finset.Icc 2 q)) := by
  ext m
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
  omega

private lemma Icc_two_eq_insert_last {q : ℕ} (hq : 2 ≤ q) :
    Finset.Icc 2 q = insert q (Finset.Icc 2 (q - 1)) := by
  ext j
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

/-- **Binomial Matrix Congruence Identity**: for any matrix `A : Matrix (Fin n) (Fin n) R` and
`q ≥ 1`, `(1 + A) ^ q = 1 + q • A + ∑ j ∈ Finset.Icc 2 q, q.choose j • A ^ j`. -/
theorem one_add_matrix_pow_eq {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) {q : ℕ} (hq : 1 ≤ q) :
    (1 + A) ^ q = 1 + q • A + ∑ j ∈ Finset.Icc 2 q, q.choose j • A ^ j := by
  have hcomm : Commute A (1 : Matrix (Fin n) (Fin n) R) := Commute.one_right A
  have hpow : (1 + A) ^ q = ∑ m ∈ Finset.range (q + 1), q.choose m • A ^ m := by
    rw [add_comm 1 A, hcomm.add_pow q]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [one_pow, mul_one, ← Nat.cast_comm, ← nsmul_eq_mul]
  have h0_not_mem : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 q) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have h1_not_mem : (1 : ℕ) ∉ Finset.Icc 2 q := by
    simp only [Finset.mem_Icc]
    omega
  rw [hpow, range_succ_eq_insert_zero_one_Icc hq, Finset.sum_insert h0_not_mem,
    Finset.sum_insert h1_not_mem, Nat.choose_zero_right, pow_zero, one_smul,
    Nat.choose_one_right, pow_one, add_assoc]

/-- Split form of the **Binomial Matrix Congruence Identity** for `q ≥ 2`, isolating both the
linear term `q • A` and the top pure power `A ^ q`. -/
theorem one_add_matrix_pow_two_le_eq {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) {q : ℕ} (hq : 2 ≤ q) :
    (1 + A) ^ q =
      1 + q • A + (∑ j ∈ Finset.Icc 2 (q - 1), q.choose j • A ^ j) + A ^ q := by
  have hq_not_mem : q ∉ Finset.Icc 2 (q - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [one_add_matrix_pow_eq A (by omega), Icc_two_eq_insert_last hq,
    Finset.sum_insert hq_not_mem, Nat.choose_self, one_smul, add_comm (A ^ q), ← add_assoc]

/-- Linear-vs-nonlinear identity for `g ∈ GL_n(R)` with `g ^ q = 1` (`q ≥ 1`): setting `A = g - 1`,
one has `q • A = -∑ j ∈ Finset.Icc 2 q, q.choose j • A ^ j`. -/
theorem nsmul_sub_one_eq_neg_sum_of_pow_eq_one {n : ℕ} {R : Type*} [CommRing R]
    {g : Matrix.GeneralLinearGroup (Fin n) R} {q : ℕ} (hq : 1 ≤ q) (hgq : g ^ q = 1) :
    q • ((g : Matrix (Fin n) (Fin n) R) - 1) =
      -∑ j ∈ Finset.Icc 2 q, q.choose j • ((g : Matrix (Fin n) (Fin n) R) - 1) ^ j := by
  set A : Matrix (Fin n) (Fin n) R := (g : Matrix (Fin n) (Fin n) R) - 1
  have hmat_pow : (1 + A) ^ q = 1 := by
    rw [add_sub_cancel 1 _, ← Units.val_pow_eq_pow_val, hgq, Matrix.GeneralLinearGroup.coe_one]
  have hbin : 1 + q • A + ∑ j ∈ Finset.Icc 2 q, q.choose j • A ^ j = 1 := by
    rw [← one_add_matrix_pow_eq A hq, hmat_pow]
  have h1 : 1 + (q • A + ∑ j ∈ Finset.Icc 2 q, q.choose j • A ^ j) = 1 + 0 := by
    rw [← add_assoc, hbin, add_zero]
  exact eq_neg_of_add_eq_zero_left (add_left_cancel h1)

/-- Split linear-vs-nonlinear identity for `g ^ q = 1` when `q ≥ 2`. -/
theorem nsmul_sub_one_eq_neg_mid_add_pow_of_pow_eq_one {n : ℕ} {R : Type*} [CommRing R]
    {g : Matrix.GeneralLinearGroup (Fin n) R} {q : ℕ} (hq : 2 ≤ q) (hgq : g ^ q = 1) :
    q • ((g : Matrix (Fin n) (Fin n) R) - 1) =
      -((∑ j ∈ Finset.Icc 2 (q - 1),
          q.choose j • ((g : Matrix (Fin n) (Fin n) R) - 1) ^ j) +
        ((g : Matrix (Fin n) (Fin n) R) - 1) ^ q) := by
  have hq_not_mem : q ∉ Finset.Icc 2 (q - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [nsmul_sub_one_eq_neg_sum_of_pow_eq_one (by omega) hgq, Icc_two_eq_insert_last hq,
    Finset.sum_insert hq_not_mem, Nat.choose_self, one_smul, add_comm]

/-- Group-theoretic reduction of torsion-freeness to elements of prime exponent. -/
theorem isMulTorsionFree_of_forall_prime_pow_eq_one {G : Type*} [Group G]
    (hprime : ∀ (q : ℕ), q.Prime → ∀ g : G, g ^ q = 1 → g = 1) :
    IsMulTorsionFree G := by
  refine IsMulTorsionFree.of_not_isOfFinOrder fun g hg_ne hg_fin ↦ ?_
  have hord_ne_zero : orderOf g ≠ 0 := hg_fin.orderOf_pos.ne'
  have hord_ne_one : orderOf g ≠ 1 := mt orderOf_eq_one_iff.mp hg_ne
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hord_ne_one
  let x : G := g ^ (orderOf g / q)
  have hx_ord : orderOf x = q := orderOf_pow_orderOf_div hord_ne_zero hq_dvd
  have hx_pow : x ^ q = 1 := hx_ord ▸ pow_orderOf_eq_one x
  have hx_eq_one : x = 1 := hprime q hq_prime x hx_pow
  rw [hx_eq_one, orderOf_one] at hx_ord
  exact hq_prime.ne_one hx_ord.symm

end BinomialMatrixCongruence

/-! ## Section 3: Prime-Order Coprime and Ramified Valuation Obstructions -/

section ValuationObstructions

/-- **Krull Intersection Matrix Valuation Extraction**: in a Noetherian integral domain `D`, for
any proper ideal `P ≠ ⊤` and nonzero matrix `A` with entries in `P ^ k`, there exists `t ≥ k` such
that all entries of `A` lie in `P ^ t` while some entry lies outside `P ^ (t + 1)`. -/
theorem exists_maximal_matrix_ideal_pow {n : ℕ} {D : Type*} [CommRing D] [IsDomain D]
    [IsNoetherianRing D] {P : Ideal D} (hP_top : P ≠ ⊤)
    {A : Matrix (Fin n) (Fin n) D} (hA0 : A ≠ 0) {k : ℕ} (hAk : ∀ i j, A i j ∈ P ^ k) :
    ∃ t : ℕ, k ≤ t ∧ (∀ i j, A i j ∈ P ^ t) ∧ ∃ i₀ j₀ : Fin n, A i₀ j₀ ∉ P ^ (t + 1) := by
  classical
  have hentry_ne : ∃ i₁ j₁ : Fin n, A i₁ j₁ ≠ 0 := by
    by_contra h_all
    push Not at h_all
    exact hA0 (Matrix.ext h_all)
  rcases hentry_ne with ⟨i₁, j₁, hij_ne⟩
  have hkrull : ⨅ m : ℕ, P ^ m = ⊥ := Ideal.iInf_pow_eq_bot_of_isDomain P hP_top
  have hex_not_mem : ∃ m : ℕ, ¬ ∀ i j : Fin n, A i j ∈ P ^ m := by
    by_contra h_ev
    push Not at h_ev
    have hmem : A i₁ j₁ ∈ ⨅ m : ℕ, P ^ m := Ideal.mem_iInf.mpr fun m ↦ h_ev m i₁ j₁
    rw [hkrull, Ideal.mem_bot] at hmem
    exact hij_ne hmem
  let m₀ : ℕ := Nat.find hex_not_mem
  have hm₀_spec : ¬ ∀ i j : Fin n, A i j ∈ P ^ m₀ := Nat.find_spec hex_not_mem
  have hk_lt_m₀ : k < m₀ := by
    by_contra hle
    exact hm₀_spec fun i j ↦ Ideal.pow_le_pow_right (Nat.le_of_not_lt hle) (hAk i j)
  refine ⟨m₀ - 1, by omega, ?_, ?_⟩
  · have hmin := Nat.find_min hex_not_mem (by omega : m₀ - 1 < m₀)
    push Not at hmin
    exact hmin
  · have hsucc : m₀ - 1 + 1 = m₀ := by omega
    rw [hsucc]
    push Not at hm₀_spec
    exact hm₀_spec

/-- Coprime ideal-power cancellation for maximal ideals: if `P` is maximal and `c ∉ P`, then
`c * a ∈ P ^ m → a ∈ P ^ m` for every `m : ℕ`. -/
theorem mem_pow_of_mul_mem_pow_of_notMem {R : Type*} [CommRing R] {P : Ideal R}
    [hP : P.IsMaximal] {c a : R} (hc : c ∉ P) :
    ∀ {m : ℕ}, c * a ∈ P ^ m → a ∈ P ^ m := by
  have hlt : P < P ⊔ Ideal.span {c} := by
    refine lt_of_le_of_ne le_sup_left fun heq ↦ hc ?_
    have hc_sup : c ∈ P ⊔ Ideal.span {c} :=
      Submodule.mem_sup_right (Ideal.mem_span_singleton_self c)
    rwa [← heq] at hc_sup
  have hone_mem : (1 : R) ∈ P ⊔ Ideal.span {c} := by
    rw [hP.out.2 (P ⊔ Ideal.span {c}) hlt]
    exact Submodule.mem_top
  rw [Submodule.mem_sup] at hone_mem
  rcases hone_mem with ⟨u, huP, w, hw_span, huw⟩
  rcases Ideal.mem_span_singleton.mp hw_span with ⟨v, rfl⟩
  intro m
  induction m with
  | zero =>
    intro _
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ m ih =>
    intro hca
    have ha_m : a ∈ P ^ m := ih (Ideal.pow_le_pow_right (Nat.le_succ m) hca)
    have hua : u * a ∈ P ^ (m + 1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul huP ha_m
    have hvca : v * (c * a) ∈ P ^ (m + 1) := Ideal.mul_mem_left (P ^ (m + 1)) v hca
    have ha_eq : a = u * a + v * (c * a) := by
      calc
        a = 1 * a := (one_mul a).symm
        _ = (u + c * v) * a := by rw [huw]
        _ = u * a + v * (c * a) := by ring
    rw [ha_eq]
    exact Submodule.add_mem (P ^ (m + 1)) hua hvca

/-- **Prime-Order Coprime Obstruction (Maximal Ideal Form)**: over any Noetherian integral domain
`D`, if `P` is maximal and `(q : D) ∉ P` for a prime `q`, then any `g ∈ congruenceKernelGL n P`
with `g ^ q = 1` satisfies `g = 1`. -/
theorem eq_one_of_pow_prime_eq_one_of_notMem {n : ℕ} {D : Type*} [CommRing D] [IsDomain D]
    [IsNoetherianRing D] {P : Ideal D} [hP : P.IsMaximal] {q : ℕ} (hq : q.Prime)
    (hqP : (q : D) ∉ P) {g : Matrix.GeneralLinearGroup (Fin n) D}
    (hg : g ∈ congruenceKernelGL n P) (hgq : g ^ q = 1) :
    g = 1 := by
  by_contra hg_ne
  set A : Matrix (Fin n) (Fin n) D := (g : Matrix (Fin n) (Fin n) D) - 1
  have hA0 : A ≠ 0 := fun hzero ↦ hg_ne (Units.ext (sub_eq_zero.mp hzero))
  have hA1 : ∀ i j, A i j ∈ P ^ 1 := fun i j ↦ by
    rw [pow_one]
    exact mem_congruenceKernelGL_iff.mp hg i j
  obtain ⟨t, ht_ge, hAt, i₀, j₀, hAnext⟩ := exists_maximal_matrix_ideal_pow hP.ne_top hA0 hA1
  have hrel := nsmul_sub_one_eq_neg_sum_of_pow_eq_one hq.one_le hgq
  have hsum_mem : (∑ j ∈ Finset.Icc 2 q, q.choose j • A ^ j) i₀ j₀ ∈ P ^ (t + 1) := by
    rw [Matrix.sum_apply]
    refine Submodule.sum_mem (P ^ (t + 1)) fun j hj ↦ ?_
    have hj_two : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjt : t + 1 ≤ j * t := by
      calc
        t + 1 ≤ 2 * t := by omega
        _ ≤ j * t := Nat.mul_le_mul_right t hj_two
    rw [Matrix.smul_apply, nsmul_eq_mul]
    exact Ideal.mul_mem_left (P ^ (t + 1)) (q.choose j : D)
      (Ideal.pow_le_pow_right hjt (matrix_pow_entry_mem_pow_mul hAt j i₀ j₀))
  have hqA_mem : (q : D) * A i₀ j₀ ∈ P ^ (t + 1) := by
    have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) D ↦ M i₀ j₀) hrel
    dsimp only [A] at hentry ⊢
    rw [Matrix.smul_apply, nsmul_eq_mul, Matrix.neg_apply] at hentry
    rw [hentry]
    exact Submodule.neg_mem (P ^ (t + 1)) hsum_mem
  exact hAnext (mem_pow_of_mul_mem_pow_of_notMem hqP hqA_mem)

/-- A proper ideal `P` containing `(p : R)` for a prime `p` cannot contain `(q : R)` for any
distinct prime `q ≠ p`. -/
theorem natCast_notMem_of_prime_ne {R : Type*} [CommRing R] {P : Ideal R} (hP_top : P ≠ ⊤)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p) (hpP : (p : R) ∈ P) :
    (q : R) ∉ P := by
  intro hqP
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hqp.symm
  have hbez : ((Nat.gcd p q : ℕ) : ℤ) = (p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q :=
    Nat.gcd_eq_gcd_ab p q
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  have hone_R : (1 : R) = (p : R) * (Nat.gcdA p q : R) + (q : R) * (Nat.gcdB p q : R) := by
    simpa only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast] using
      congrArg (Int.cast (R := R)) hbez
  have hone_mem : (1 : R) ∈ P := by
    rw [hone_R]
    exact Submodule.add_mem P
      (Ideal.mul_mem_right (Nat.gcdA p q : R) P hpP)
      (Ideal.mul_mem_right (Nat.gcdB p q : R) P hqP)
  exact hP_top (Ideal.eq_top_of_isUnit_mem P hone_mem isUnit_one)

/-- **Prime-Order Coprime Obstruction (Residue Characteristic Form)**: if `P` is a maximal ideal
containing `(p : D)` for a prime `p`, then for every prime `q ≠ p`, any `g ∈ congruenceKernelGL n P`
satisfying `g ^ q = 1` equals `1`. -/
theorem eq_one_of_pow_prime_eq_one_of_ne {n : ℕ} {D : Type*} [CommRing D] [IsDomain D]
    [IsNoetherianRing D] {P : Ideal D} [hP : P.IsMaximal] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p) (hpP : (p : D) ∈ P)
    {g : Matrix.GeneralLinearGroup (Fin n) D}
    (hg : g ∈ congruenceKernelGL n P) (hgq : g ^ q = 1) :
    g = 1 :=
  eq_one_of_pow_prime_eq_one_of_notMem hq (natCast_notMem_of_prime_ne hP.ne_top hp hq hqp hpP)
    hg hgq

private lemma exists_eq_pow_mul_of_not_dvd_pow {D : Type*} [CommRing D] [IsDedekindDomain D]
    {P : Ideal D} :
    ∀ (e : ℕ) (J : Ideal D), ¬ (P ^ (e + 1) ∣ J) →
      ∃ (v : ℕ) (C : Ideal D), v ≤ e ∧ J = P ^ v * C ∧ ¬ (P ∣ C)
  | 0, J, hndvd => ⟨0, J, le_refl 0, by rw [pow_zero, one_mul],
      by simpa only [zero_add, pow_one] using hndvd⟩
  | e + 1, J, hndvd => by
    by_cases hPJ : P ∣ J
    · rcases hPJ with ⟨J', rfl⟩
      have hndvd' : ¬ (P ^ (e + 1) ∣ J') := fun hdvd' ↦ hndvd (by
        rw [pow_succ']
        exact mul_dvd_mul_left P hdvd')
      obtain ⟨v, C, hv_le, hJ', hPC⟩ := exists_eq_pow_mul_of_not_dvd_pow e J' hndvd'
      exact ⟨v + 1, C, Nat.add_le_add_right hv_le 1, by rw [hJ', pow_succ', mul_assoc], hPC⟩
    · exact ⟨0, J, Nat.zero_le (e + 1), by rw [pow_zero, one_mul], hPJ⟩

private lemma dvd_of_pow_dvd_mul_of_not_dvd {D : Type*} [CommRing D] [IsDedekindDomain D]
    {P C : Ideal D} (hP0 : P ≠ ⊥) (hPp : Prime P) (hPC : ¬ (P ∣ C)) :
    ∀ (m : ℕ) (B : Ideal D), P ^ m ∣ C * B → P ^ m ∣ B
  | 0, B, _ => by
    rw [pow_zero]
    exact one_dvd B
  | m + 1, B, hdvd => by
    have hP_le : P ∣ P ^ (m + 1) := by
      rw [pow_succ']
      exact dvd_mul_right P (P ^ m)
    have hP_dvd_CB : P ∣ C * B := dvd_trans hP_le hdvd
    rcases (hPp.dvd_or_dvd hP_dvd_CB).resolve_left hPC with ⟨B', rfl⟩
    have hcancel : P * P ^ m ∣ P * (C * B') := by
      have hcomm : C * (P * B') = P * (C * B') := by ring
      rwa [← hcomm, ← pow_succ']
    have hm_dvd : P ^ m ∣ C * B' := (mul_dvd_mul_iff_left hP0).mp hcancel
    rw [pow_succ']
    exact mul_dvd_mul_left P (dvd_of_pow_dvd_mul_of_not_dvd hP0 hPp hPC m B' hm_dvd)

/-- **Ramified Prime-Order Valuation Obstruction**: in a Dedekind domain `D`, let `P` be a nonzero
prime ideal and `p` a rational prime with `Ideal.span {(p : D)} ≰ P ^ (e + 1)` (so `v_P(p) ≤ e`).
Whenever `k ≥ 1` satisfies `e < (p - 1) * k`, every `g ∈ congruenceKernelGL n (P ^ k)` with
`g ^ p = 1` equals `1`. -/
theorem eq_one_of_pow_prime_eq_one_of_ramification_lt {n : ℕ} {D : Type*} [CommRing D]
    [IsDedekindDomain D] {P : Ideal D} (hP0 : P ≠ ⊥) [hP : P.IsPrime]
    {p e k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (he : ¬ Ideal.span {(p : D)} ≤ P ^ (e + 1)) (hram : e < (p - 1) * k)
    {g : Matrix.GeneralLinearGroup (Fin n) D}
    (hg : g ∈ congruenceKernelGL n (P ^ k)) (hgp : g ^ p = 1) :
    g = 1 := by
  by_contra hg_ne
  have hndvd : ¬ (P ^ (e + 1) ∣ Ideal.span {(p : D)}) := mt Ideal.dvd_iff_le.mp he
  obtain ⟨v, C, hv_le, hspan_eq, hPC⟩ :=
    exists_eq_pow_mul_of_not_dvd_pow e (Ideal.span {(p : D)}) hndvd
  have hspan_le_Pv : Ideal.span {(p : D)} ≤ P ^ v :=
    Ideal.dvd_iff_le.mp (hspan_eq ▸ dvd_mul_right (P ^ v) C)
  set A : Matrix (Fin n) (Fin n) D := (g : Matrix (Fin n) (Fin n) D) - 1
  have hA0 : A ≠ 0 := fun hzero ↦ hg_ne (Units.ext (sub_eq_zero.mp hzero))
  obtain ⟨t, ht_ge, hAt, i₀, j₀, hAnext⟩ :=
    exists_maximal_matrix_ideal_pow hP.ne_top hA0 (mem_congruenceKernelGL_iff.mp hg)
  have ht_pos : 1 ≤ t := le_trans hk ht_ge
  have hrel := nsmul_sub_one_eq_neg_mid_add_pow_of_pow_eq_one hp.two_le hgp
  have hmid_mem :
      (∑ j ∈ Finset.Icc 2 (p - 1), p.choose j • A ^ j) i₀ j₀ ∈ P ^ (v + (t + 1)) := by
    rw [Matrix.sum_apply]
    refine Submodule.sum_mem (P ^ (v + (t + 1))) fun j hj ↦ ?_
    have hj_bounds := Finset.mem_Icc.mp hj
    have hp_dvd : p ∣ p.choose j := hp.dvd_choose_self (by omega) (by omega)
    have hterm_mem :=
      matrix_nsmul_entry_mem_span_mul hp_dvd (matrix_pow_entry_mem_pow_mul hAt j) i₀ j₀
    have hexp : v + (t + 1) ≤ v + j * t := by
      have h2t : 2 * t ≤ j * t := Nat.mul_le_mul_right t hj_bounds.1
      omega
    have hmul_le : Ideal.span {(p : D)} * P ^ (j * t) ≤ P ^ (v + (t + 1)) :=
      calc
        Ideal.span {(p : D)} * P ^ (j * t) ≤ P ^ v * P ^ (j * t) :=
          Ideal.mul_mono_left hspan_le_Pv
        _ = P ^ (v + j * t) := (pow_add P v (j * t)).symm
        _ ≤ P ^ (v + (t + 1)) := Ideal.pow_le_pow_right hexp
    exact hmul_le hterm_mem
  have htop_mem : (A ^ p) i₀ j₀ ∈ P ^ (v + (t + 1)) := by
    have hv_lt : v < (p - 1) * t :=
      lt_of_le_of_lt hv_le (lt_of_lt_of_le hram (Nat.mul_le_mul_left (p - 1) ht_ge))
    have hpt : (p - 1) * t + t = p * t := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hp.one_le]
    exact Ideal.pow_le_pow_right (by omega) (matrix_pow_entry_mem_pow_mul hAt p i₀ j₀)
  have hpA_mem : (p : D) * A i₀ j₀ ∈ P ^ (v + (t + 1)) := by
    have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) D ↦ M i₀ j₀) hrel
    dsimp only [A] at hentry ⊢
    rw [Matrix.smul_apply, nsmul_eq_mul, Matrix.neg_apply, Matrix.add_apply] at hentry
    rw [hentry]
    exact Submodule.neg_mem (P ^ (v + (t + 1)))
      (Submodule.add_mem (P ^ (v + (t + 1))) hmid_mem htop_mem)
  have hprod_le : Ideal.span {(p : D)} * Ideal.span {A i₀ j₀} ≤ P ^ (v + (t + 1)) := by
    rwa [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
  have hprod_dvd : P ^ v * P ^ (t + 1) ∣ P ^ v * (C * Ideal.span {A i₀ j₀}) := by
    rw [← pow_add, ← mul_assoc, ← hspan_eq, Ideal.dvd_iff_le]
    exact hprod_le
  have hCB_dvd : P ^ (t + 1) ∣ C * Ideal.span {A i₀ j₀} :=
    (mul_dvd_mul_iff_left (pow_ne_zero v hP0)).mp hprod_dvd
  have hB_dvd : P ^ (t + 1) ∣ Ideal.span {A i₀ j₀} :=
    dvd_of_pow_dvd_mul_of_not_dvd hP0 (Ideal.prime_of_isPrime hP0 hP) hPC
      (t + 1) (Ideal.span {A i₀ j₀}) hCB_dvd
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hB_dvd
  exact hAnext hB_dvd

/-- **Prime-Power Congruence Torsion-Freeness over Dedekind Domains**: if `P` is a nonzero prime
ideal of `D` lying over a rational prime `p` (`(p : D) ∈ P`), with
`Ideal.span {(p : D)} ≰ P ^ (e + 1)` and `e < (p - 1) * k` (`k ≥ 1`), then
`congruenceKernelGL n (P ^ k)` is torsion-free. -/
theorem isMulTorsionFree_congruenceKernelGL_pow_of_ramification_lt {n : ℕ} {D : Type*}
    [CommRing D] [IsDedekindDomain D] {P : Ideal D} (hP0 : P ≠ ⊥) [hP : P.IsPrime]
    {p e k : ℕ} (hp : p.Prime) (hpP : (p : D) ∈ P) (hk : 1 ≤ k)
    (he : ¬ Ideal.span {(p : D)} ≤ P ^ (e + 1)) (hram : e < (p - 1) * k) :
    IsMulTorsionFree (congruenceKernelGL n (P ^ k)) := by
  have hPmax : P.IsMaximal := hP.isMaximal hP0
  refine isMulTorsionFree_of_forall_prime_pow_eq_one fun q hq g hgq ↦ Subtype.ext ?_
  have hgq_val : (g.1 : Matrix.GeneralLinearGroup (Fin n) D) ^ q = 1 := congrArg Subtype.val hgq
  by_cases hqp : q = p
  · subst hqp
    exact eq_one_of_pow_prime_eq_one_of_ramification_lt hP0 hp hk he hram g.2 hgq_val
  · exact eq_one_of_pow_prime_eq_one_of_ne hp hq hqp hpP
      (congruenceKernelGL_mono n (Ideal.pow_le_self (by omega)) g.2) hgq_val

/-- Special-linear companion to `isMulTorsionFree_congruenceKernelGL_pow_of_ramification_lt`. -/
theorem isMulTorsionFree_congruenceKernelSL_pow_of_ramification_lt {n : ℕ} {D : Type*}
    [CommRing D] [IsDedekindDomain D] {P : Ideal D} (hP0 : P ≠ ⊥) [hP : P.IsPrime]
    {p e k : ℕ} (hp : p.Prime) (hpP : (p : D) ∈ P) (hk : 1 ≤ k)
    (he : ¬ Ideal.span {(p : D)} ≤ P ^ (e + 1)) (hram : e < (p - 1) * k) :
    IsMulTorsionFree (congruenceKernelSL n (P ^ k)) :=
  isMulTorsionFree_congruenceKernelSL_of_gl
    (isMulTorsionFree_congruenceKernelGL_pow_of_ramification_lt hP0 hp hpP hk he hram)

/-- Every maximal ideal `P` of `𝓞 K` (for any field `K`) contains a rational prime `p`. -/
theorem exists_natPrime_mem_of_isMaximal_ringOfIntegers {K : Type*} [Field K]
    (P : Ideal (𝓞 K)) [hP : P.IsMaximal] :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ P := by
  have hcomap_max : (P.comap (algebraMap ℤ (𝓞 K))).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap ℤ (𝓞 K))
      Algebra.IsIntegral.isIntegral P
  have hcomap_ne_bot : P.comap (algebraMap ℤ (𝓞 K)) ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField hcomap_max Int.not_isField
  obtain ⟨z, hz_prime, hz_span⟩ :=
    (Ideal.isPrime_iff_of_isPrincipalIdealRing hcomap_ne_bot).mp hcomap_max.isPrime
  refine ⟨z.natAbs, Int.prime_iff_natAbs_prime.mp hz_prime, ?_⟩
  have hz_mem : z ∈ P.comap (algebraMap ℤ (𝓞 K)) := hz_span ▸ Ideal.mem_span_singleton_self z
  rw [Ideal.mem_comap, eq_intCast] at hz_mem
  rcases Int.natAbs_eq z with hpos | hneg
  · have hcast : (z : 𝓞 K) = (z.natAbs : 𝓞 K) := by
      simpa only [Int.cast_natCast] using congrArg (Int.cast (R := 𝓞 K)) hpos
    rwa [← hcast]
  · have hcast : (z : 𝓞 K) = -(z.natAbs : 𝓞 K) := by
      simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (Int.cast (R := 𝓞 K)) hneg
    rw [hcast] at hz_mem
    simpa only [neg_neg] using Submodule.neg_mem P hz_mem

/-- **Eventual Prime-Power Congruence Torsion-Freeness over `𝓞 K`**: for any number field `K`, any
`n : ℕ`, and any maximal ideal `P` of `𝓞 K`, there exists `k₀ ≥ 1` such that
`congruenceKernelGL n (P ^ k)` is torsion-free for every `k ≥ k₀`. -/
theorem exists_pow_isMulTorsionFree_congruenceKernelGL_ringOfIntegers {K : Type*} [Field K]
    [NumberField K] (n : ℕ) (P : Ideal (𝓞 K)) [hP : P.IsMaximal] :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → IsMulTorsionFree (congruenceKernelGL n (P ^ k)) := by
  have hP0 : P ≠ ⊥ := NeZero.ne P
  have hPprime : P.IsPrime := hP.isPrime
  obtain ⟨p, hp, hpP⟩ := exists_natPrime_mem_of_isMaximal_ringOfIntegers P
  have hp_ne_zero : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hkrull : ⨅ m : ℕ, P ^ m = ⊥ := Ideal.iInf_pow_eq_bot_of_isDomain P hP.ne_top
  have hex_e : ∃ e : ℕ, ¬ Ideal.span {(p : 𝓞 K)} ≤ P ^ (e + 1) := by
    by_contra h_all
    push Not at h_all
    have hp_mem_iInf : (p : 𝓞 K) ∈ ⨅ m : ℕ, P ^ m := Ideal.mem_iInf.mpr fun m ↦ by
      cases m with
      | zero =>
        rw [pow_zero, Ideal.one_eq_top]
        exact Submodule.mem_top
      | succ e =>
        exact h_all e (Ideal.mem_span_singleton_self (p : 𝓞 K))
    rw [hkrull, Ideal.mem_bot] at hp_mem_iInf
    exact hp_ne_zero hp_mem_iInf
  rcases hex_e with ⟨e, he⟩
  refine ⟨e + 1, by omega, fun k hk ↦ ?_⟩
  have hp_two : 2 ≤ p := hp.two_le
  have hram : e < (p - 1) * k :=
    calc
      e < 1 * (e + 1) := by omega
      _ ≤ 1 * k := Nat.mul_le_mul_left 1 hk
      _ ≤ (p - 1) * k := Nat.mul_le_mul_right k (by omega)
  exact isMulTorsionFree_congruenceKernelGL_pow_of_ramification_lt hP0 hp hpP (by omega) he hram

end ValuationObstructions

/-! ## Section 4: Minkowski's Classical Theorem (1887) for `GL_n(ℤ)` (`m ≥ 3`) & Level `2` -/

section ClassicalMinkowski

private lemma int_span_natPrime_isPrime {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp.ne_zero)).mpr
    (Int.prime_iff_natAbs_prime.mpr (by simpa using hp))

private lemma int_span_natPrime_ne_bot {p : ℕ} (hp : p.Prime) :
    Ideal.span {(p : ℤ)} ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact Nat.cast_ne_zero.mpr hp.ne_zero

private lemma int_span_natPrime_not_le_sq {p : ℕ} (hp : p.Prime) :
    ¬ Ideal.span {(p : ℤ)} ≤ Ideal.span {(p : ℤ)} ^ 2 := by
  intro hle
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton] at hle
  have hdvd_nat : p ^ 2 ∣ p := by exact_mod_cast hle
  have hle_p : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd_nat
  have hp2 : 2 ≤ p := hp.two_le
  nlinarith

/-- For every odd prime `p` (`p.Prime` and `p ≠ 2`) and every `n : ℕ`, `Γ_n(ℤ, pℤ)` is
torsion-free. -/
theorem isMulTorsionFree_congruenceKernelGL_int_odd_prime {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (n : ℕ) : IsMulTorsionFree (congruenceKernelGL n (Ideal.span {(p : ℤ)})) := by
  have hPprime : (Ideal.span {(p : ℤ)}).IsPrime := int_span_natPrime_isPrime hp
  have h2 : 2 ≤ p := hp.two_le
  have htf := isMulTorsionFree_congruenceKernelGL_pow_of_ramification_lt (n := n)
    (int_span_natPrime_ne_bot hp) hp (Ideal.mem_span_singleton_self (p : ℤ)) (le_refl 1)
    (int_span_natPrime_not_le_sq hp) (by omega : 1 < (p - 1) * 1)
  rwa [pow_one] at htf

/-- For every `n : ℕ`, the level-`4` congruence subgroup `Γ_n(ℤ, 4ℤ)` is torsion-free. -/
theorem isMulTorsionFree_congruenceKernelGL_int_four (n : ℕ) :
    IsMulTorsionFree (congruenceKernelGL n (Ideal.span {(4 : ℤ)})) := by
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hPprime : (Ideal.span {(2 : ℤ)}).IsPrime := int_span_natPrime_isPrime hp2
  have htf := isMulTorsionFree_congruenceKernelGL_pow_of_ramification_lt (n := n)
    (int_span_natPrime_ne_bot hp2) hp2 (Ideal.mem_span_singleton_self (2 : ℤ)) (by omega : 1 ≤ 2)
    (int_span_natPrime_not_le_sq hp2) (by omega : 1 < (2 - 1) * 2)
  have hsq : Ideal.span {((2 : ℕ) : ℤ)} ^ 2 = Ideal.span {(4 : ℤ)} := by
    rw [Ideal.span_singleton_pow]
    norm_num
  rwa [hsq] at htf

/-- **Minkowski's Theorem (1887)**: for every dimension `n : ℕ` and modulus `m ≥ 3`, the principal
congruence subgroup `Γ_n(ℤ, mℤ) = ker(GL_n(ℤ) → GL_n(ℤ/mℤ))` is torsion-free. -/
theorem isMulTorsionFree_congruenceKernelGL_int (n : ℕ) {m : ℕ} (hm : 3 ≤ m) :
    IsMulTorsionFree (congruenceKernelGL n (Ideal.span {(m : ℤ)})) := by
  by_cases h4 : 4 ∣ m
  · have hle : Ideal.span {(m : ℤ)} ≤ Ideal.span {(4 : ℤ)} := by
      rw [Ideal.span_singleton_le_span_singleton]
      exact_mod_cast h4
    exact isMulTorsionFree_congruenceKernelGL_of_le hle
      (isMulTorsionFree_congruenceKernelGL_int_four n)
  · have hex_odd : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ m := by
      by_cases h2 : 2 ∣ m
      · rcases h2 with ⟨r, rfl⟩
        obtain ⟨p, hp, hp_dvd_r⟩ := Nat.exists_prime_and_dvd (by omega : r ≠ 1)
        have hp_ne_two : p ≠ 2 := fun hp2 ↦ by
          rcases hp2 ▸ hp_dvd_r with ⟨u, rfl⟩
          exact h4 ⟨u, by ring⟩
        exact ⟨p, hp, hp_ne_two, dvd_mul_of_dvd_right hp_dvd_r 2⟩
      · obtain ⟨p, hp, hp_dvd_m⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
        exact ⟨p, hp, fun hp2 ↦ h2 (hp2 ▸ hp_dvd_m), hp_dvd_m⟩
    rcases hex_odd with ⟨p, hp, hodd, hp_dvd⟩
    have hle : Ideal.span {(m : ℤ)} ≤ Ideal.span {(p : ℤ)} := by
      rw [Ideal.span_singleton_le_span_singleton]
      exact_mod_cast hp_dvd
    exact isMulTorsionFree_congruenceKernelGL_of_le hle
      (isMulTorsionFree_congruenceKernelGL_int_odd_prime hp hodd n)

/-- **Minkowski's Theorem for `SL_n(ℤ)`**: for every `n : ℕ` and `m ≥ 3`,
`congruenceKernelSL n (Ideal.span {(m : ℤ)})` is torsion-free. -/
theorem isMulTorsionFree_congruenceKernelSL_int (n : ℕ) {m : ℕ} (hm : 3 ≤ m) :
    IsMulTorsionFree (congruenceKernelSL n (Ideal.span {(m : ℤ)})) :=
  isMulTorsionFree_congruenceKernelSL_of_gl (isMulTorsionFree_congruenceKernelGL_int n hm)

/-- Every square of an element in `Γ_n(ℤ, 2ℤ)` lies in `Γ_n(ℤ, 4ℤ)`, since
`(1 + 2B)^2 - 1 = 4(B + B^2)`. -/
theorem sq_mem_congruenceKernelGL_int_four_of_mem_two {n : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin n) ℤ}
    (hg : g ∈ congruenceKernelGL n (Ideal.span {(2 : ℤ)})) :
    g ^ 2 ∈ congruenceKernelGL n (Ideal.span {(4 : ℤ)}) := by
  rw [mem_congruenceKernelGL_iff] at hg ⊢
  set A : Matrix (Fin n) (Fin n) ℤ := (g : Matrix (Fin n) (Fin n) ℤ) - 1
  have hsq : ((g ^ 2 : Matrix.GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) - 1 =
      2 • A + A ^ 2 := by
    rw [Units.val_pow_eq_pow_val, ← add_sub_cancel 1 (g : Matrix (Fin n) (Fin n) ℤ),
      one_add_matrix_pow_two_le_eq A (le_refl 2)]
    have hempty : Finset.Icc 2 (2 - 1) = ∅ := by
      ext j
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [hempty, Finset.sum_empty, add_zero, add_assoc]
    simp only [add_sub_cancel_left]
  intro i j
  rw [hsq, Matrix.add_apply, Matrix.smul_apply, nsmul_eq_mul]
  have h2A : (2 : ℤ) * A i j ∈ Ideal.span {(4 : ℤ)} := by
    rcases Ideal.mem_span_singleton.mp (hg i j) with ⟨b, hb⟩
    rw [hb]
    exact Ideal.mem_span_singleton.mpr ⟨b, by ring⟩
  have hA2 : (A ^ 2) i j ∈ Ideal.span {(4 : ℤ)} := by
    have hmem_sq := matrix_pow_entry_mem_pow hg 2 i j
    have hspan_sq : Ideal.span {(2 : ℤ)} ^ 2 = Ideal.span {(4 : ℤ)} := by
      rw [Ideal.span_singleton_pow]
      norm_num
    rwa [hspan_sq] at hmem_sq
  exact Submodule.add_mem (Ideal.span {(4 : ℤ)}) h2A hA2

/-- **Minkowski's Level-`2` Torsion Exponent Theorem**: every finite-order element
`g ∈ Γ_n(ℤ, 2ℤ)` satisfies `g ^ 2 = 1`. -/
theorem pow_two_eq_one_of_isOfFinOrder_level_two {n : ℕ}
    {g : congruenceKernelGL n (Ideal.span {(2 : ℤ)})} (hg : IsOfFinOrder g) :
    g ^ 2 = 1 := by
  have htf4 : IsMulTorsionFree (congruenceKernelGL n (Ideal.span {(4 : ℤ)})) :=
    isMulTorsionFree_congruenceKernelGL_int_four n
  let x : congruenceKernelGL n (Ideal.span {(4 : ℤ)}) :=
    ⟨g.1 ^ 2, sq_mem_congruenceKernelGL_int_four_of_mem_two g.2⟩
  have hg_val_fin : IsOfFinOrder (g.1 : Matrix.GeneralLinearGroup (Fin n) ℤ) :=
    Submonoid.isOfFinOrder_coe.mpr hg
  have hx_fin : IsOfFinOrder x := Submonoid.isOfFinOrder_coe.mp hg_val_fin.pow
  have hx_one : x = 1 := hx_fin.eq_one'
  apply Subtype.ext
  rw [Subgroup.coe_pow, Subgroup.coe_one]
  exact congrArg Subtype.val hx_one

/-- Every finite-order element of `Γ_n(ℤ, 2ℤ)` has order dividing `2`. -/
theorem orderOf_dvd_two_of_isOfFinOrder_level_two {n : ℕ}
    {g : congruenceKernelGL n (Ideal.span {(2 : ℤ)})} (hg : IsOfFinOrder g) :
    orderOf g ∣ 2 :=
  orderOf_dvd_of_pow_eq_one (pow_two_eq_one_of_isOfFinOrder_level_two hg)

end ClassicalMinkowski

/-! ## Section 5: Serre--Minkowski Two-Prime Torsion-Freeness over Number Fields `𝓞 K` -/

section SerreMinkowskiNumberFields

/-- **Two-Prime Intersection Torsion-Freeness**: over any Noetherian integral domain `D`, if `P` and
`Q` are maximal ideals lying over distinct rational primes `p ≠ ℓ`, then
`congruenceKernelGL n (P ⊓ Q)` is torsion-free. -/
theorem isMulTorsionFree_congruenceKernelGL_inf_of_ne_primes {n : ℕ} {D : Type*} [CommRing D]
    [IsDomain D] [IsNoetherianRing D] {P Q : Ideal D} [hP : P.IsMaximal] [hQ : Q.IsMaximal]
    {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hpℓ : p ≠ ℓ)
    (hpP : (p : D) ∈ P) (hℓQ : (ℓ : D) ∈ Q) :
    IsMulTorsionFree (congruenceKernelGL n (P ⊓ Q)) := by
  refine isMulTorsionFree_of_forall_prime_pow_eq_one fun q hq g hgq ↦ Subtype.ext ?_
  have hgq_val : (g.1 : Matrix.GeneralLinearGroup (Fin n) D) ^ q = 1 := congrArg Subtype.val hgq
  have hgP : g.1 ∈ congruenceKernelGL n P := congruenceKernelGL_mono n inf_le_left g.2
  have hgQ : g.1 ∈ congruenceKernelGL n Q := congruenceKernelGL_mono n inf_le_right g.2
  by_cases hqp : q = p
  · exact eq_one_of_pow_prime_eq_one_of_ne hℓ hq (hqp ▸ hpℓ) hℓQ hgQ hgq_val
  · exact eq_one_of_pow_prime_eq_one_of_ne hp hq hqp hpP hgP hgq_val

/-- Over `𝓞 K` for any number field `K`, every rational prime `p` lies in a maximal ideal `P`. -/
theorem exists_isMaximal_ringOfIntegers_mem_natCast (K : Type*) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) :
    ∃ P : Ideal (𝓞 K), P.IsMaximal ∧ (p : 𝓞 K) ∈ P := by
  have hpZ_max : (Ideal.span {(p : ℤ)}).IsMaximal :=
    (int_span_natPrime_isPrime hp).isMaximal (int_span_natPrime_ne_bot hp)
  have hker : RingHom.ker (algebraMap ℤ (𝓞 K)) ≤ Ideal.span {(p : ℤ)} := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (RingHom.injective_int (algebraMap ℤ (𝓞 K)))]
    exact bot_le
  obtain ⟨P, hPmax, hPunder⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (R := ℤ) (S := 𝓞 K) (Ideal.span {(p : ℤ)}) hker
  have hp_mem : (p : ℤ) ∈ P.under ℤ := hPunder ▸ Ideal.mem_span_singleton_self (p : ℤ)
  rw [Ideal.mem_comap, eq_intCast, Int.cast_natCast] at hp_mem
  exact ⟨P, hPmax, hp_mem⟩

/-- **Serre--Minkowski Two-Prime Congruence Torsion-Freeness**: for any number field `K`, any
`n : ℕ`, and any two distinct rational primes `p ≠ ℓ`, `Γ_n(𝓞 K, p * ℓ)` is torsion-free. -/
theorem isMulTorsionFree_congruenceKernelGL_ringOfIntegers_mul_primes (K : Type*) [Field K]
    [NumberField K] (n : ℕ) {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hpℓ : p ≠ ℓ) :
    IsMulTorsionFree (congruenceKernelGL n (Ideal.span {((p * ℓ : ℕ) : 𝓞 K)})) := by
  obtain ⟨P, hPmax, hpP⟩ := exists_isMaximal_ringOfIntegers_mem_natCast K hp
  obtain ⟨Q, hQmax, hℓQ⟩ := exists_isMaximal_ringOfIntegers_mem_natCast K hℓ
  have hle : Ideal.span {((p * ℓ : ℕ) : 𝓞 K)} ≤ P ⊓ Q := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_inf, Nat.cast_mul]
    exact ⟨Ideal.mul_mem_right (ℓ : 𝓞 K) P hpP, Ideal.mul_mem_left Q (p : 𝓞 K) hℓQ⟩
  exact isMulTorsionFree_congruenceKernelGL_of_le hle
    (isMulTorsionFree_congruenceKernelGL_inf_of_ne_primes hp hℓ hpℓ hpP hℓQ)

/-- Whenever `p * ℓ ∣ N` for distinct primes `p ≠ ℓ`, `Γ_n(𝓞 K, N)` is torsion-free. -/
theorem isMulTorsionFree_congruenceKernelGL_ringOfIntegers_of_mul_primes_dvd (K : Type*)
    [Field K] [NumberField K] (n : ℕ) {p ℓ N : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hpℓ : p ≠ ℓ)
    (hdvd : p * ℓ ∣ N) :
    IsMulTorsionFree (congruenceKernelGL n (Ideal.span {(N : 𝓞 K)})) := by
  rcases hdvd with ⟨u, rfl⟩
  have hle : Ideal.span {((p * ℓ * u : ℕ) : 𝓞 K)} ≤ Ideal.span {((p * ℓ : ℕ) : 𝓞 K)} := by
    rw [Ideal.span_singleton_le_span_singleton]
    refine ⟨(u : 𝓞 K), ?_⟩
    push_cast
    ring
  exact isMulTorsionFree_congruenceKernelGL_of_le hle
    (isMulTorsionFree_congruenceKernelGL_ringOfIntegers_mul_primes K n hp hℓ hpℓ)

/-- Special-linear companion to
`isMulTorsionFree_congruenceKernelGL_ringOfIntegers_of_mul_primes_dvd`. -/
theorem isMulTorsionFree_congruenceKernelSL_ringOfIntegers_of_mul_primes_dvd (K : Type*)
    [Field K] [NumberField K] (n : ℕ) {p ℓ N : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hpℓ : p ≠ ℓ)
    (hdvd : p * ℓ ∣ N) :
    IsMulTorsionFree (congruenceKernelSL n (Ideal.span {(N : 𝓞 K)})) :=
  isMulTorsionFree_congruenceKernelSL_of_gl
    (isMulTorsionFree_congruenceKernelGL_ringOfIntegers_of_mul_primes_dvd K n hp hℓ hpℓ hdvd)

/-- Over any number field `K`, any level `N` divisible by `6` gives a torsion-free congruence
subgroup `Γ_n(𝓞 K, N)`. -/
theorem isMulTorsionFree_congruenceKernelGL_ringOfIntegers_of_six_dvd (K : Type*) [Field K]
    [NumberField K] (n : ℕ) {N : ℕ} (h6 : 6 ∣ N) :
    IsMulTorsionFree (congruenceKernelGL n (Ideal.span {(N : 𝓞 K)})) :=
  isMulTorsionFree_congruenceKernelGL_ringOfIntegers_of_mul_primes_dvd K n
    Nat.prime_two Nat.prime_three (by decide : 2 ≠ 3) h6

/-- **Existence of Finite-Index Normal Torsion-Free Congruence Subgroups in `GL_n(𝓞 K)`**. -/
theorem exists_finiteIndex_normal_torsionFree_congruenceGL (K : Type*) [Field K] [NumberField K]
    (n : ℕ) :
    ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ (congruenceKernelGL n I).Normal ∧
      (congruenceKernelGL n I).FiniteIndex ∧ IsMulTorsionFree (congruenceKernelGL n I) := by
  let I : Ideal (𝓞 K) := Ideal.span {((6 : ℕ) : 𝓞 K)}
  have hI_ne_bot : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp
    (Nat.cast_ne_zero.mpr (by decide : 6 ≠ 0))
  have hquot_fin : Finite (𝓞 K ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot I hI_ne_bot
  exact ⟨I, hI_ne_bot, congruenceKernelGL_normal n I, congruenceKernelGL_finiteIndex n I,
    isMulTorsionFree_congruenceKernelGL_ringOfIntegers_of_six_dvd K n (dvd_refl 6)⟩

/-- **Existence of Finite-Index Normal Torsion-Free Congruence Subgroups in `SL_n(𝓞 K)`**. -/
theorem exists_finiteIndex_normal_torsionFree_congruenceSL (K : Type*) [Field K] [NumberField K]
    (n : ℕ) :
    ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ (congruenceKernelSL n I).Normal ∧
      (congruenceKernelSL n I).FiniteIndex ∧ IsMulTorsionFree (congruenceKernelSL n I) := by
  let I : Ideal (𝓞 K) := Ideal.span {((6 : ℕ) : 𝓞 K)}
  have hI_ne_bot : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp
    (Nat.cast_ne_zero.mpr (by decide : 6 ≠ 0))
  have hquot_fin : Finite (𝓞 K ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot I hI_ne_bot
  exact ⟨I, hI_ne_bot, congruenceKernelSL_normal n I, congruenceKernelSL_finiteIndex n I,
    isMulTorsionFree_congruenceKernelSL_ringOfIntegers_of_mul_primes_dvd K n
      Nat.prime_two Nat.prime_three (by decide : 2 ≠ 3) (dvd_refl 6)⟩

end SerreMinkowskiNumberFields

/-! ## Section 6: Concrete Torsion Witnesses & Ramification Sharpness Counterexamples -/

section ConcreteWitnessesAndSharpness

/-- For every commutative ring `R` and `n : ℕ`, `-1 ∈ GL_n(R)` lies in the level-`2` congruence
subgroup `Γ_n(R, 2R)`. -/
theorem neg_one_mem_congruenceKernelGL_span_two (n : ℕ) {R : Type*} [CommRing R] :
    (-1 : Matrix.GeneralLinearGroup (Fin n) R) ∈ congruenceKernelGL n (Ideal.span {(2 : R)}) := by
  rw [mem_congruenceKernelGL_iff]
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [Units.val_neg, Matrix.GeneralLinearGroup.coe_one, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.one_apply_eq, Ideal.mem_span_singleton]
    exact ⟨-1, by ring⟩
  · rw [Units.val_neg, Matrix.GeneralLinearGroup.coe_one, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.one_apply_ne hij, neg_zero, sub_zero]
    exact Submodule.zero_mem _

/-- First level-`2` torsion witness: the central scalar involution `-1 ∈ Γ_n(ℤ, 2ℤ)`. -/
def negOneLevelTwo (n : ℕ) : congruenceKernelGL n (Ideal.span {(2 : ℤ)}) :=
  ⟨-1, neg_one_mem_congruenceKernelGL_span_two n⟩

/-- For every positive dimension `n + 1`, `negOneLevelTwo (n + 1)` is distinct from `1`. -/
theorem negOneLevelTwo_ne_one (n : ℕ) : negOneLevelTwo (n + 1) ≠ 1 := fun heq ↦ by
  have hentry := congrArg (fun x : congruenceKernelGL (n + 1) (Ideal.span {(2 : ℤ)}) ↦
    (x.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) 0 0) heq
  simp only [negOneLevelTwo, Subgroup.coe_one, Units.val_neg, Matrix.GeneralLinearGroup.coe_one,
    Matrix.neg_apply, Matrix.one_apply_eq] at hentry
  omega

/-- `negOneLevelTwo n` has square equal to `1`. -/
@[scoped simp]
theorem negOneLevelTwo_sq (n : ℕ) : negOneLevelTwo n ^ 2 = 1 :=
  Subtype.ext (by simp only [Subgroup.coe_pow, negOneLevelTwo, neg_one_sq, Subgroup.coe_one])

/-- For every positive dimension `n + 1`, `-1 ∈ Γ_{n+1}(ℤ, 2ℤ)` has exact order `2`. -/
theorem orderOf_negOneLevelTwo (n : ℕ) : orderOf (negOneLevelTwo (n + 1)) = 2 :=
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  orderOf_eq_prime (negOneLevelTwo_sq (n + 1)) (negOneLevelTwo_ne_one n)

/-- Second level-`2` torsion witness: the non-scalar diagonal reflection
`diag(-1, 1) ∈ Γ_2(ℤ, 2ℤ)`. -/
def diagReflectionLevelTwo : congruenceKernelGL 2 (Ideal.span {(2 : ℤ)}) :=
  ⟨⟨Matrix.diagonal ![-1, 1], Matrix.diagonal ![-1, 1], by decide, by decide⟩, by
    rw [mem_congruenceKernelGL_iff]
    intro i j
    fin_cases i
    · fin_cases j
      · exact Ideal.mem_span_singleton.mpr ⟨-1, by decide⟩
      · exact Ideal.mem_span_singleton.mpr ⟨0, by decide⟩
    · fin_cases j
      · exact Ideal.mem_span_singleton.mpr ⟨0, by decide⟩
      · exact Ideal.mem_span_singleton.mpr ⟨0, by decide⟩⟩

/-- `diagReflectionLevelTwo` is distinct from `1`. -/
theorem diagReflectionLevelTwo_ne_one : diagReflectionLevelTwo ≠ 1 := fun heq ↦ by
  have hentry := congrArg (fun x : congruenceKernelGL 2 (Ideal.span {(2 : ℤ)}) ↦
    (x.1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0) heq
  revert hentry
  decide

/-- `diagReflectionLevelTwo` is a genuine non-scalar involution, distinct from `-I_2`. -/
theorem diagReflectionLevelTwo_ne_negOne : diagReflectionLevelTwo ≠ negOneLevelTwo 2 := fun heq ↦ by
  have hentry := congrArg (fun x : congruenceKernelGL 2 (Ideal.span {(2 : ℤ)}) ↦
    (x.1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1) heq
  revert hentry
  decide

/-- `diagReflectionLevelTwo` has exact order `2` in `Γ_2(ℤ, 2ℤ)`. -/
theorem orderOf_diagReflectionLevelTwo : orderOf diagReflectionLevelTwo = 2 := by
  have hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (Subtype.ext (Units.ext (by decide))) diagReflectionLevelTwo_ne_one

/-- For every `n : ℕ`, `Γ_{n+1}(ℤ, 2ℤ)` is not torsion-free. -/
theorem not_isMulTorsionFree_congruenceKernelGL_int_two (n : ℕ) :
    ¬ IsMulTorsionFree (congruenceKernelGL (n + 1) (Ideal.span {(2 : ℤ)})) :=
  not_isMulTorsionFree_iff_isOfFinOrder.mpr
    ⟨negOneLevelTwo (n + 1), negOneLevelTwo_ne_one n,
      isOfFinOrder_iff_pow_eq_one.mpr ⟨2, Nat.zero_lt_two, negOneLevelTwo_sq (n + 1)⟩⟩

/-- **Exact Integer Level Dichotomy for Minkowski's Theorem**: for every positive dimension
`n + 1` and `m : ℕ`, `Γ_{n+1}(ℤ, mℤ)` is torsion-free if and only if `m = 0` or `3 ≤ m`. -/
theorem isMulTorsionFree_congruenceKernelGL_int_iff (n : ℕ) (m : ℕ) :
    IsMulTorsionFree (congruenceKernelGL (n + 1) (Ideal.span {(m : ℤ)})) ↔
      m = 0 ∨ 3 ≤ m := by
  constructor
  · intro htf
    by_contra hbad
    push Not at hbad
    have hm_cases : m = 1 ∨ m = 2 := by omega
    rcases hm_cases with rfl | rfl
    · have hle : Ideal.span {(2 : ℤ)} ≤ Ideal.span {((1 : ℕ) : ℤ)} := by
        rw [Nat.cast_one, Ideal.span_singleton_one]
        exact le_top
      exact not_isMulTorsionFree_congruenceKernelGL_int_two n
        (isMulTorsionFree_congruenceKernelGL_of_le hle htf)
    · exact not_isMulTorsionFree_congruenceKernelGL_int_two n htf
  · rintro (rfl | hm3)
    · rw [Nat.cast_zero, Ideal.span_singleton_zero, congruenceKernelGL_bot]
      exact IsMulTorsionFree.of_not_isOfFinOrder fun g hg_ne _ ↦ hg_ne (Subsingleton.elim g 1)
    · exact isMulTorsionFree_congruenceKernelGL_int (n + 1) hm3

/-- First level-`1` torsion witness in `SL_2(ℤ)`: the rotation `[[0, -1], [1, 0]]` of order `4`. -/
def sl2OrderFour : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨Matrix.of ![![0, -1], ![1, 0]], by decide⟩

/-- `sl2OrderFour` belongs to `congruenceKernelSL 2 (1)`. -/
theorem sl2OrderFour_mem_level_one :
    sl2OrderFour ∈ congruenceKernelSL 2 (Ideal.span {(1 : ℤ)}) := by
  rw [Ideal.span_singleton_one, congruenceKernelSL_top]
  exact Subgroup.mem_top sl2OrderFour

/-- `sl2OrderFour` has exact order `4` in `SL_2(ℤ)`. -/
theorem orderOf_sl2OrderFour : orderOf sl2OrderFour = 4 := by
  have hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsq_ne_one : ¬ sl2OrderFour ^ (2 ^ 1) = 1 := by
    intro heq
    have hentry := congrArg (fun x : Matrix.SpecialLinearGroup (Fin 2) ℤ ↦ x.1 0 0) heq
    revert hentry
    decide
  have hpow4 : sl2OrderFour ^ (2 ^ (1 + 1)) = 1 := by
    apply Subtype.ext
    decide
  exact orderOf_eq_prime_pow hsq_ne_one hpow4

/-- Second level-`1` torsion witness in `SL_2(ℤ)`: `[[1, -1], [1, 0]]` of order `6`. -/
def sl2OrderSix : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨Matrix.of ![![1, -1], ![1, 0]], by decide⟩

/-- `sl2OrderSix` belongs to `congruenceKernelSL 2 (1)`. -/
theorem sl2OrderSix_mem_level_one :
    sl2OrderSix ∈ congruenceKernelSL 2 (Ideal.span {(1 : ℤ)}) := by
  rw [Ideal.span_singleton_one, congruenceKernelSL_top]
  exact Subgroup.mem_top sl2OrderSix

/-- `sl2OrderSix` has exact order `6` in `SL_2(ℤ)`. -/
theorem orderOf_sl2OrderSix : orderOf sl2OrderSix = 6 := by
  rw [orderOf_eq_iff (by decide : 0 < 6)]
  refine ⟨Subtype.ext (by decide), fun m hm_lt hm_pos heq ↦ ?_⟩
  have hmat : (sl2OrderSix ^ m).1 = 1 := congrArg Subtype.val heq
  interval_cases m
  · revert hmat
    decide
  · revert hmat
    decide
  · revert hmat
    decide
  · revert hmat
    decide
  · revert hmat
    decide

/-- `SL_2(ℤ)` is not torsion-free. -/
theorem not_isMulTorsionFree_sl2_int :
    ¬ IsMulTorsionFree (Matrix.SpecialLinearGroup (Fin 2) ℤ) := by
  rw [not_isMulTorsionFree_iff_isOfFinOrder]
  refine ⟨sl2OrderFour, ?_, ?_⟩
  · intro heq
    have hord := orderOf_sl2OrderFour
    rw [heq, orderOf_one] at hord
    omega
  · refine isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, ?_⟩
    apply Subtype.ext
    decide

/-- The dyadic ramified uniformizer `ϖ = 1 - i = ⟨1, -1⟩` in `ℤ[i]`. -/
def gaussianUniformizerTwo : GaussianInt := ⟨1, -1⟩

/-- The dyadic prime ideal `P = (1 - i)` in `ℤ[i]`, ramified with `e = 2` above `(2)`. -/
def gaussianPrimeAboveTwo : Ideal GaussianInt :=
  Ideal.span {gaussianUniformizerTwo}

/-- The norm of `1 - i ∈ ℤ[i]` equals `2`. -/
@[scoped simp]
theorem norm_gaussianUniformizerTwo : gaussianUniformizerTwo.norm = 2 := by
  decide

/-- `gaussianUniformizerTwo` is nonzero in `ℤ[i]`. -/
theorem gaussianUniformizerTwo_ne_zero : gaussianUniformizerTwo ≠ 0 := by
  decide

/-- `1 - i` is prime in the Euclidean domain `ℤ[i]`, since its norm `2` is prime. -/
theorem prime_gaussianUniformizerTwo : Prime gaussianUniformizerTwo := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu_eq⟩
    have hnorm : (u : GaussianInt).norm = 2 := by rw [hu_eq, norm_gaussianUniformizerTwo]
    have hprod : (u : GaussianInt).norm * (↑u⁻¹ : GaussianInt).norm = 1 := by
      rw [← Zsqrtd.norm_mul, Units.mul_inv]
      decide
    rw [hnorm] at hprod
    omega
  · intro a b hab
    have hnorm_prod : a.norm * b.norm = 2 := by
      rw [← Zsqrtd.norm_mul, ← hab, norm_gaussianUniformizerTwo]
    have ha_nn : 0 ≤ a.norm := GaussianInt.norm_nonneg a
    have hb_nn : 0 ≤ b.norm := GaussianInt.norm_nonneg b
    have hcases : a.norm = 1 ∨ b.norm = 1 := by
      by_contra hneither
      push Not at hneither
      have ha0 : a.norm ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul] at hnorm_prod
        omega
      have hb0 : b.norm ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hnorm_prod
        omega
      have ha2 : 2 ≤ a.norm := by omega
      have hb2 : 2 ≤ b.norm := by omega
      nlinarith
    rcases hcases with ha1 | hb1
    · left
      apply Zsqrtd.norm_eq_one_iff.mp
      rw [ha1]
      rfl
    · right
      apply Zsqrtd.norm_eq_one_iff.mp
      rw [hb1]
      rfl

/-- `gaussianPrimeAboveTwo = (1 - i)` is a prime ideal of `ℤ[i]`. -/
theorem gaussianPrimeAboveTwo_isPrime : gaussianPrimeAboveTwo.IsPrime :=
  (Ideal.span_singleton_prime gaussianUniformizerTwo_ne_zero).mpr prime_gaussianUniformizerTwo

/-- `gaussianPrimeAboveTwo` is nonzero. -/
theorem gaussianPrimeAboveTwo_ne_bot : gaussianPrimeAboveTwo ≠ ⊥ := by
  rw [gaussianPrimeAboveTwo, Ne, Ideal.span_singleton_eq_bot]
  exact gaussianUniformizerTwo_ne_zero

/-- Exact ramification identity `(2) = (1 - i)^2` in `ℤ[i]`. -/
theorem span_two_eq_gaussianPrimeAboveTwo_sq :
    Ideal.span {(2 : GaussianInt)} = gaussianPrimeAboveTwo ^ 2 := by
  rw [gaussianPrimeAboveTwo, Ideal.span_singleton_pow]
  exact le_antisymm (Ideal.span_singleton_le_span_singleton.mpr ⟨⟨0, 1⟩, by decide⟩)
    (Ideal.span_singleton_le_span_singleton.mpr ⟨⟨0, -1⟩, by decide⟩)

/-- `(2 : ℤ[i])` belongs to `gaussianPrimeAboveTwo`. -/
theorem two_mem_gaussianPrimeAboveTwo : (2 : GaussianInt) ∈ gaussianPrimeAboveTwo := by
  have hmem : (2 : GaussianInt) ∈ gaussianPrimeAboveTwo ^ 2 := by
    rw [← span_two_eq_gaussianPrimeAboveTwo_sq]
    exact Ideal.mem_span_singleton_self 2
  exact Ideal.pow_le_self (by decide : 2 ≠ 0) hmem

/-- Exact dyadic valuation bound `e = 2`: `Ideal.span {(2 : ℤ[i])} ≰ gaussianPrimeAboveTwo ^ 3`. -/
theorem span_two_not_le_gaussianPrimeAboveTwo_cube :
    ¬ Ideal.span {(2 : GaussianInt)} ≤ gaussianPrimeAboveTwo ^ 3 := by
  intro hle
  rw [gaussianPrimeAboveTwo, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem,
    Ideal.mem_span_singleton] at hle
  rcases hle with ⟨c, hc⟩
  have hnorm := congrArg Zsqrtd.norm hc
  rw [Zsqrtd.norm_mul] at hnorm
  have h2norm : (2 : GaussianInt).norm = 4 := by decide
  have hcube_norm : (gaussianUniformizerTwo ^ 3).norm = 8 := by decide
  rw [h2norm, hcube_norm] at hnorm
  omega

/-- The Gaussian unit `i = ⟨0, 1⟩ ∈ (ℤ[i])ˣ` of order `4`. -/
def gaussianUnitI : GaussianIntˣ := ⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by decide⟩

private lemma gaussianUnitI_sub_one :
    (gaussianUnitI : GaussianInt) - 1 = -gaussianUniformizerTwo := by decide

private lemma gaussianUnitI_sq_ne_one : ((gaussianUnitI ^ 2 : GaussianIntˣ) : GaussianInt) ≠ 1 := by
  decide

/-- Ramification sharpness witness at `k = 1` (`(p - 1) * k = 1 < 2 = e`): `i • I_n` lies in
`congruenceKernelGL n gaussianPrimeAboveTwo` since `i - 1 = -(1 - i) ∈ (1 - i)`. -/
def gaussianScalarILevelOne (n : ℕ) : congruenceKernelGL n gaussianPrimeAboveTwo :=
  ⟨Matrix.GeneralLinearGroup.scalar (Fin n) gaussianUnitI, by
    rw [mem_congruenceKernelGL_iff]
    intro r s
    rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.sub_apply]
    by_cases hrs : r = s
    · subst hrs
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, gaussianUnitI_sub_one]
      exact Submodule.neg_mem gaussianPrimeAboveTwo
        (Ideal.mem_span_singleton_self gaussianUniformizerTwo)
    · rw [Matrix.diagonal_apply_ne _ hrs, Matrix.one_apply_ne hrs, sub_zero]
      exact Submodule.zero_mem gaussianPrimeAboveTwo⟩

/-- For every positive dimension `n + 1`, `gaussianScalarILevelOne (n + 1)` has exact order `4`. -/
theorem orderOf_gaussianScalarILevelOne (n : ℕ) :
    orderOf (gaussianScalarILevelOne (n + 1)) = 4 := by
  have hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsq_ne : ¬ gaussianScalarILevelOne (n + 1) ^ (2 ^ 1) = 1 := fun heq ↦ by
    have hentry := congrArg (fun x : congruenceKernelGL (n + 1) gaussianPrimeAboveTwo ↦
      (x.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) GaussianInt) 0 0) heq
    simp only [gaussianScalarILevelOne, Subgroup.coe_pow, pow_one, ← map_pow,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
      Subgroup.coe_one, Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply_eq] at hentry
    exact gaussianUnitI_sq_ne_one hentry
  have hpow4 : gaussianScalarILevelOne (n + 1) ^ (2 ^ (1 + 1)) = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one]
    change Matrix.GeneralLinearGroup.scalar (Fin (n + 1)) gaussianUnitI ^ 4 = 1
    rw [← map_pow, show gaussianUnitI ^ 4 = 1 from Units.ext (by decide), map_one]
  exact orderOf_eq_prime_pow hsq_ne hpow4

/-- Boundary ramification witness at `k = 2` (`(p - 1) * k = 2 = e`): `-I_n` lies in
`congruenceKernelGL n (gaussianPrimeAboveTwo ^ 2)`. -/
def gaussianNegOneLevelTwo (n : ℕ) : congruenceKernelGL n (gaussianPrimeAboveTwo ^ 2) :=
  ⟨-1, span_two_eq_gaussianPrimeAboveTwo_sq ▸ neg_one_mem_congruenceKernelGL_span_two n⟩

/-- `gaussianNegOneLevelTwo n` has square equal to `1`. -/
@[scoped simp]
theorem gaussianNegOneLevelTwo_sq (n : ℕ) : gaussianNegOneLevelTwo n ^ 2 = 1 :=
  Subtype.ext (by
    simp only [Subgroup.coe_pow, gaussianNegOneLevelTwo, neg_one_sq, Subgroup.coe_one])

/-- For every positive dimension `n + 1`, `gaussianNegOneLevelTwo (n + 1)` has exact order `2`,
showing that equality `(p - 1) * k = e` (`k = 2`, `e = 2`) still permits `2`-torsion. -/
theorem orderOf_gaussianNegOneLevelTwo (n : ℕ) :
    orderOf (gaussianNegOneLevelTwo (n + 1)) = 2 := by
  have hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine orderOf_eq_prime (gaussianNegOneLevelTwo_sq (n + 1)) fun heq ↦ ?_
  have hentry := congrArg (fun x : congruenceKernelGL (n + 1) (gaussianPrimeAboveTwo ^ 2) ↦
    (x.1 : Matrix (Fin (n + 1)) (Fin (n + 1)) GaussianInt) 0 0) heq
  have hval : (-1 : GaussianInt) = 1 := by
    simpa only [gaussianNegOneLevelTwo, Subgroup.coe_one, Units.val_neg,
      Matrix.GeneralLinearGroup.coe_one, Matrix.neg_apply, Matrix.one_apply_eq] using hentry
  revert hval
  decide

/-- `congruenceKernelGL (n + 1) (gaussianPrimeAboveTwo ^ 2)` is not torsion-free. -/
theorem not_isMulTorsionFree_congruenceKernelGL_gaussianPrimeAboveTwo_sq (n : ℕ) :
    ¬ IsMulTorsionFree (congruenceKernelGL (n + 1) (gaussianPrimeAboveTwo ^ 2)) := by
  refine not_isMulTorsionFree_iff_isOfFinOrder.mpr ⟨gaussianNegOneLevelTwo (n + 1), fun heq ↦ ?_,
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, Nat.zero_lt_two, gaussianNegOneLevelTwo_sq (n + 1)⟩⟩
  have hord := orderOf_gaussianNegOneLevelTwo n
  rw [heq, orderOf_one] at hord
  omega

/-- **Exact Dyadic Ramification Threshold over `ℤ[i]`**: for every positive dimension `n + 1` and
`k : ℕ`, `congruenceKernelGL (n + 1) ((1 - i) ^ k)` is torsion-free if and only if `3 ≤ k`
(matching `e < (p - 1) * k` with `p = 2` and `e = 2`). -/
theorem isMulTorsionFree_congruenceKernelGL_gaussianPrimeAboveTwo_pow_iff (n : ℕ) (k : ℕ) :
    IsMulTorsionFree (congruenceKernelGL (n + 1) (gaussianPrimeAboveTwo ^ k)) ↔ 3 ≤ k := by
  constructor
  · intro htf
    by_contra hk3
    exact not_isMulTorsionFree_congruenceKernelGL_gaussianPrimeAboveTwo_sq n
      (isMulTorsionFree_congruenceKernelGL_of_le (Ideal.pow_le_pow_right (by omega : k ≤ 2)) htf)
  · intro hk3
    have hprime : gaussianPrimeAboveTwo.IsPrime := gaussianPrimeAboveTwo_isPrime
    exact isMulTorsionFree_congruenceKernelGL_pow_of_ramification_lt
      gaussianPrimeAboveTwo_ne_bot Nat.prime_two two_mem_gaussianPrimeAboveTwo
      (by omega : 1 ≤ k) span_two_not_le_gaussianPrimeAboveTwo_cube (by omega : 2 < (2 - 1) * k)

end ConcreteWitnessesAndSharpness

end PaperLib.Algebra.KTheory.MinkowskiTorsion
