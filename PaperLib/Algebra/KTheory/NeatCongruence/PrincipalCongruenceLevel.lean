module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.CongruenceSubgroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Principal Congruence Subgroups, Commutator Filtrations, and Arithmetic Finite Index

For a commutative ring `R`, rank `n : ℕ`, and ideal `I : Ideal R`, `principalCongruenceGL n I` and
`principalCongruenceSL n I` are the kernels of reduction modulo `I` on `GL_n(R)` and `SL_n(R)`,
forming the level structure for Bass--Milnor--Serre, Minkowski, and Borel--Serre.

## Main definitions and results

* `principalCongruenceGL`, `principalCongruenceSL`, `mem_principalCongruenceGL_iff`,
  `mem_principalCongruenceGL_iff_exists_matrix`, `map_congruenceSubgroup_eq_principalCongruenceGL`,
  `comap_map_principalCongruenceGL`, `principalCongruenceGL_mono`, `principalCongruenceGL_top`,
  `principalCongruenceGL_bot`, `principalCongruenceGL_inf`, and
  `det_sub_one_mem_of_mem_principalCongruenceGL`.
* `mul_sub_one_add_add_mem_mul`, `inv_sub_one_sub_mem_sq`, `commutator_principalCongruenceGL_le`,
  `congruenceLieQuotientHom`, `ker_congruenceLieQuotientHom`,
  `isMulCommutative_congruenceSuccessiveQuotient`, `isNilpotent_principalCongruenceGL_quotient_pow`,
  and `isSolvable_principalCongruenceGL_quotient_pow`.
* `comap_stabilizeGL_principalCongruenceGL`, `stablePrincipalCongruenceGL`,
  `finite_generalLinearGroup_quotient`, `finiteIndex_principalCongruenceGL`,
  `index_principalCongruenceGL_le_card_pow`,
  `finiteIndex_principalCongruenceGL_int_span`, `finiteIndex_principalCongruenceGL_ringOfIntegers`,
  `index_principalCongruenceGL_two_int_span_two`,
  `not_finiteIndex_principalCongruenceGL_two_int_bot`, and
  `commutator_principalCongruenceGL_two_int_span_two_ne_bot`.

## References

* H. Minkowski, *Zur Theorie der positiven quadratischen Formen*, J. Reine Angew. Math. **101**
  (1887), 196--202.
* H. Bass, J. Milnor, and J.-P. Serre, *Solution of the congruence subgroup problem for `SL_n`
  (`n ≥ 3`) and `Sp_{2n}` (`n ≥ 2`)*, Publ. Math. IHÉS **33** (1967), 59--137.
* A. Borel and J.-P. Serre, *Corners and arithmetic groups*, Comment. Math. Helv. **48** (1973),
  436--491.
-/

public section

open Matrix
open scoped commutatorElement NumberField

namespace PaperLib.Algebra.KTheory.PrincipalCongruence

/-! ### 1. Principal congruence subgroups of `GL_n(R)` and `SL_n(R)` -/

/-- The **principal congruence subgroup** `Γ_n(I)` of `GL_n(R)` at `I : Ideal R`. -/
def principalCongruenceGL (n : ℕ) {R : Type*} [CommRing R] (I : Ideal R) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) R) :=
  (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I)).ker

/-- The **principal congruence subgroup** of `SL_n(R)` at `I : Ideal R`. -/
def principalCongruenceSL (n : ℕ) {R : Type*} [CommRing R] (I : Ideal R) :
    Subgroup (Matrix.SpecialLinearGroup (Fin n) R) :=
  (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker

/-- Every principal congruence subgroup `principalCongruenceGL n I` is normal in `GL_n(R)`. -/
theorem principalCongruenceGL_normal (n : ℕ) {R : Type*} [CommRing R] (I : Ideal R) :
    (principalCongruenceGL n I).Normal :=
  MonoidHom.normal_ker (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I))

/-- Every principal congruence subgroup `principalCongruenceSL n I` is normal in `SL_n(R)`. -/
theorem principalCongruenceSL_normal (n : ℕ) {R : Type*} [CommRing R] (I : Ideal R) :
    (principalCongruenceSL n I).Normal :=
  MonoidHom.normal_ker (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I))

local instance instNormalPrincipalCongruenceGL (n : ℕ) {R : Type*} [CommRing R] (I : Ideal R) :
    (principalCongruenceGL n I).Normal :=
  principalCongruenceGL_normal n I

local instance instNormalPrincipalCongruenceSL (n : ℕ) {R : Type*} [CommRing R] (I : Ideal R) :
    (principalCongruenceSL n I).Normal :=
  principalCongruenceSL_normal n I

section BasicDefinitions

variable {R : Type*} [CommRing R]

/-- Unfolding identity for `principalCongruenceGL`. -/
theorem principalCongruenceGL_def (n : ℕ) (I : Ideal R) :
    principalCongruenceGL n I = (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I)).ker := by rfl

/-- Unfolding identity for `principalCongruenceSL`. -/
theorem principalCongruenceSL_def (n : ℕ) (I : Ideal R) :
    principalCongruenceSL n I = (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker := by rfl

/-- Membership in `principalCongruenceGL n I` means triviality in `GL_n(R ⧸ I)`. -/
theorem mem_principalCongruenceGL_iff_map_eq_one {n : ℕ} {I : Ideal R} {g : GL (Fin n) R} :
    g ∈ principalCongruenceGL n I ↔ Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) g = 1 := by
  exact Iff.rfl

/-- Membership in `principalCongruenceSL n I` means triviality in `SL_n(R ⧸ I)`. -/
theorem mem_principalCongruenceSL_iff_map_eq_one {n : ℕ} {I : Ideal R}
    {g : Matrix.SpecialLinearGroup (Fin n) R} :
    g ∈ principalCongruenceSL n I ↔ Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I) g = 1 := by
  exact Iff.rfl

/-- **Entrywise characterization of `principalCongruenceGL`**: `g ∈ principalCongruenceGL n I` iff
every entry of `g - 1` lies in `I`. -/
theorem mem_principalCongruenceGL_iff {n : ℕ} {I : Ideal R} {g : GL (Fin n) R} :
    g ∈ principalCongruenceGL n I ↔
      ∀ i j, (g : Matrix (Fin n) (Fin n) R) i j - (1 : Matrix (Fin n) (Fin n) R) i j ∈ I := by
  rw [mem_principalCongruenceGL_iff_map_eq_one, Matrix.GeneralLinearGroup.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.coe_one, ← Ideal.Quotient.eq,
    Matrix.one_apply, Matrix.one_apply, apply_ite (Ideal.Quotient.mk I), map_one, map_zero]

/-- **Entrywise characterization of `principalCongruenceSL`**. -/
theorem mem_principalCongruenceSL_iff {n : ℕ} {I : Ideal R}
    {g : Matrix.SpecialLinearGroup (Fin n) R} :
    g ∈ principalCongruenceSL n I ↔
      ∀ i j, (g : Matrix (Fin n) (Fin n) R) i j - (1 : Matrix (Fin n) (Fin n) R) i j ∈ I := by
  rw [mem_principalCongruenceSL_iff_map_eq_one, Matrix.SpecialLinearGroup.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
    Matrix.SpecialLinearGroup.coe_one, ← Ideal.Quotient.eq, Matrix.one_apply, Matrix.one_apply,
    apply_ite (Ideal.Quotient.mk I), map_one, map_zero]

/-- **Additive perturbation characterization of `principalCongruenceGL`**: `g ∈ Γ_n(I)` iff
`g = 1 + A` for some matrix `A` with entries in `I`. -/
theorem mem_principalCongruenceGL_iff_exists_matrix {n : ℕ} {I : Ideal R} {g : GL (Fin n) R} :
    g ∈ principalCongruenceGL n I ↔
      ∃ A : Matrix (Fin n) (Fin n) R,
        (∀ i j, A i j ∈ I) ∧ (g : Matrix (Fin n) (Fin n) R) = 1 + A := by
  rw [mem_principalCongruenceGL_iff]
  refine ⟨fun hg ↦ ⟨(g : Matrix (Fin n) (Fin n) R) - 1, fun i j ↦ ?_, by simp⟩, ?_⟩
  · simpa [Matrix.sub_apply] using hg i j
  · rintro ⟨A, hA, hg⟩ i j
    rw [hg, Matrix.add_apply, add_sub_cancel_left]
    exact hA i j

/-- **Additive perturbation characterization of `principalCongruenceSL`**. -/
theorem mem_principalCongruenceSL_iff_exists_matrix {n : ℕ} {I : Ideal R}
    {g : Matrix.SpecialLinearGroup (Fin n) R} :
    g ∈ principalCongruenceSL n I ↔
      ∃ A : Matrix (Fin n) (Fin n) R,
        (∀ i j, A i j ∈ I) ∧ (g : Matrix (Fin n) (Fin n) R) = 1 + A := by
  rw [mem_principalCongruenceSL_iff]
  refine ⟨fun hg ↦ ⟨(g : Matrix (Fin n) (Fin n) R) - 1, fun i j ↦ ?_, by simp⟩, ?_⟩
  · simpa [Matrix.sub_apply] using hg i j
  · rintro ⟨A, hA, hg⟩ i j
    rw [hg, Matrix.add_apply, add_sub_cancel_left]
    exact hA i j

/-- `principalCongruenceSL n I` is the pullback of `principalCongruenceGL n I` along `toGL`. -/
theorem principalCongruenceSL_eq_comap_toGL (n : ℕ) (I : Ideal R) :
    principalCongruenceSL n I =
      (principalCongruenceGL n I).comap Matrix.SpecialLinearGroup.toGL := by
  ext g
  rw [Subgroup.mem_comap, mem_principalCongruenceSL_iff, mem_principalCongruenceGL_iff]
  rfl

/-- Embedding `g ∈ SL_n(R)` into `GL_n(R)` preserves and reflects congruence modulo `I`. -/
@[scoped simp]
theorem toGL_mem_principalCongruenceGL_iff {n : ℕ} {I : Ideal R}
    {g : Matrix.SpecialLinearGroup (Fin n) R} :
    Matrix.SpecialLinearGroup.toGL g ∈ principalCongruenceGL n I ↔
      g ∈ principalCongruenceSL n I := by
  rw [principalCongruenceSL_eq_comap_toGL, Subgroup.mem_comap]

/-- An elementary transvection `1 + c E_{ij}` (`i ≠ j`) lies in `principalCongruenceGL n I` iff
`c ∈ I`. -/
@[scoped simp]
theorem transvectionUnit_mem_principalCongruenceGL_iff {n : ℕ} {I : Ideal R} {i j : Fin n}
    (hij : i ≠ j) {c : R} :
    TauCeti.transvectionUnit hij c ∈ principalCongruenceGL n I ↔ c ∈ I := by
  rw [mem_principalCongruenceGL_iff]
  refine ⟨fun h ↦ ?_, fun hc p q ↦ ?_⟩
  · have hij_mem := h i j
    rwa [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_apply, add_sub_cancel_left,
      Matrix.single_apply_same] at hij_mem
  · rw [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_apply, add_sub_cancel_left,
      Matrix.single_apply]
    split_ifs
    · exact hc
    · exact I.zero_mem

/-- A special-linear transvection `1 + c E_{ij}` lies in `principalCongruenceSL n I` iff `c ∈ I`. -/
@[scoped simp]
theorem transvection_mem_principalCongruenceSL_iff {n : ℕ} {I : Ideal R} {i j : Fin n}
    (hij : i ≠ j) {c : R} :
    Matrix.SpecialLinearGroup.transvection hij c ∈ principalCongruenceSL n I ↔ c ∈ I := by
  rw [← toGL_mem_principalCongruenceGL_iff, TauCeti.toGL_transvection_eq_transvectionUnit,
    transvectionUnit_mem_principalCongruenceGL_iff]

/-- **Scheme-theoretic compatibility**: under `TauCeti.GeneralLinear.pointsMulEquiv`, the Hopf
congruence subgroup of `GL_n` over `R₀` at `I : Ideal A` maps onto `principalCongruenceGL n I`. -/
theorem map_congruenceSubgroup_eq_principalCongruenceGL {R₀ : Type*} [CommRing R₀] (n : ℕ)
    {A : Type*} [CommRing A] [Algebra R₀ A] (I : Ideal A) :
    (TauCeti.HopfAlgebra.congruenceSubgroup R₀
        (TauCeti.GeneralLinear.coordinateHopfAlgebra R₀ n) I).map
      (TauCeti.GeneralLinear.pointsMulEquiv (R := R₀) (A := A) n).toMonoidHom =
      principalCongruenceGL n I :=
  TauCeti.GeneralLinear.map_congruenceSubgroup n I

end BasicDefinitions

/-! ### 2. Functoriality, lattice filtration laws, and determinant congruences -/

section FunctorialityAndLattice

variable {R S : Type*} [CommRing R] [CommRing S]

/-- **Contravariant ideal functoriality on `GL_n`**. -/
@[scoped simp]
theorem comap_map_principalCongruenceGL (n : ℕ) (f : R →+* S) (J : Ideal S) :
    (principalCongruenceGL n J).comap (Matrix.GeneralLinearGroup.map f) =
      principalCongruenceGL n (J.comap f) := by
  ext g
  simp only [Subgroup.mem_comap, mem_principalCongruenceGL_iff, Ideal.mem_comap]
  refine forall₂_congr fun i j ↦ ?_
  rw [Matrix.GeneralLinearGroup.map_apply, map_sub, Matrix.one_apply, Matrix.one_apply,
    apply_ite f, map_one, map_zero]

/-- **Contravariant ideal functoriality on `SL_n`**. -/
@[scoped simp]
theorem comap_map_principalCongruenceSL (n : ℕ) (f : R →+* S) (J : Ideal S) :
    (principalCongruenceSL n J).comap (Matrix.SpecialLinearGroup.map f) =
      principalCongruenceSL n (J.comap f) := by
  ext g
  simp only [Subgroup.mem_comap, mem_principalCongruenceSL_iff, Ideal.mem_comap]
  refine forall₂_congr fun i j ↦ ?_
  rw [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
    map_sub, Matrix.one_apply, Matrix.one_apply, apply_ite f, map_one, map_zero]

/-- If `I ≤ J.comap f`, then `GL_n(f)` maps `Γ_n(I)` into `Γ_n(J)`. -/
theorem map_principalCongruenceGL_le_of_le_comap (n : ℕ) {f : R →+* S} {I : Ideal R} {J : Ideal S}
    (hIJ : I ≤ J.comap f) :
    (principalCongruenceGL n I).map (Matrix.GeneralLinearGroup.map f) ≤
      principalCongruenceGL n J := by
  rw [Subgroup.map_le_iff_le_comap, comap_map_principalCongruenceGL]
  exact fun _ hg ↦ mem_principalCongruenceGL_iff.mpr fun i j ↦
    hIJ (mem_principalCongruenceGL_iff.mp hg i j)

/-- **Covariant pushforward law on `GL_n`**. -/
theorem map_principalCongruenceGL_le (n : ℕ) (f : R →+* S) (I : Ideal R) :
    (principalCongruenceGL n I).map (Matrix.GeneralLinearGroup.map f) ≤
      principalCongruenceGL n (I.map f) :=
  map_principalCongruenceGL_le_of_le_comap n Ideal.le_comap_map

/-- **Covariant pushforward law on `SL_n`**. -/
theorem map_principalCongruenceSL_le (n : ℕ) (f : R →+* S) (I : Ideal R) :
    (principalCongruenceSL n I).map (Matrix.SpecialLinearGroup.map f) ≤
      principalCongruenceSL n (I.map f) := by
  rw [Subgroup.map_le_iff_le_comap, comap_map_principalCongruenceSL]
  exact fun _ hg ↦ mem_principalCongruenceSL_iff.mpr fun i j ↦
    Ideal.le_comap_map (mem_principalCongruenceSL_iff.mp hg i j)

/-- **Monotonicity of `principalCongruenceGL`**: `I ≤ J → Γ_n(I) ≤ Γ_n(J)`. -/
theorem principalCongruenceGL_mono {n : ℕ} {I J : Ideal R} (hIJ : I ≤ J) :
    principalCongruenceGL n I ≤ principalCongruenceGL n J :=
  fun _ hg ↦ mem_principalCongruenceGL_iff.mpr fun i j ↦
    hIJ (mem_principalCongruenceGL_iff.mp hg i j)

/-- **Monotonicity of `principalCongruenceSL`**. -/
theorem principalCongruenceSL_mono {n : ℕ} {I J : Ideal R} (hIJ : I ≤ J) :
    principalCongruenceSL n I ≤ principalCongruenceSL n J :=
  fun _ hg ↦ mem_principalCongruenceSL_iff.mpr fun i j ↦
    hIJ (mem_principalCongruenceSL_iff.mp hg i j)

end FunctorialityAndLattice

/-- **Top-ideal law on `GL_n`**: `principalCongruenceGL n ⊤ = ⊤`. -/
@[scoped simp]
theorem principalCongruenceGL_top (n : ℕ) (R : Type*) [CommRing R] :
    principalCongruenceGL n (⊤ : Ideal R) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  exact fun _ ↦ mem_principalCongruenceGL_iff.mpr fun _ _ ↦ Submodule.mem_top

/-- **Top-ideal law on `SL_n`**: `principalCongruenceSL n ⊤ = ⊤`. -/
@[scoped simp]
theorem principalCongruenceSL_top (n : ℕ) (R : Type*) [CommRing R] :
    principalCongruenceSL n (⊤ : Ideal R) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  exact fun _ ↦ mem_principalCongruenceSL_iff.mpr fun _ _ ↦ Submodule.mem_top

/-- **Zero-ideal law on `GL_n`**: `principalCongruenceGL n ⊥ = ⊥`. -/
@[scoped simp]
theorem principalCongruenceGL_bot (n : ℕ) (R : Type*) [CommRing R] :
    principalCongruenceGL n (⊥ : Ideal R) = ⊥ := by
  ext g
  rw [mem_principalCongruenceGL_iff, Subgroup.mem_bot, Units.ext_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [Ideal.mem_bot, sub_eq_zero, Matrix.GeneralLinearGroup.coe_one]

/-- **Zero-ideal law on `SL_n`**: `principalCongruenceSL n ⊥ = ⊥`. -/
@[scoped simp]
theorem principalCongruenceSL_bot (n : ℕ) (R : Type*) [CommRing R] :
    principalCongruenceSL n (⊥ : Ideal R) = ⊥ := by
  ext g
  rw [mem_principalCongruenceSL_iff, Subgroup.mem_bot, Matrix.SpecialLinearGroup.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [Ideal.mem_bot, sub_eq_zero, Matrix.SpecialLinearGroup.coe_one]

section LatticeInfAndFiltration

variable {R : Type*} [CommRing R]

/-- **Binary intersection law on `GL_n`**: `Γ_n(I ⊓ J) = Γ_n(I) ⊓ Γ_n(J)`. -/
theorem principalCongruenceGL_inf (n : ℕ) (I J : Ideal R) :
    principalCongruenceGL n (I ⊓ J) = principalCongruenceGL n I ⊓ principalCongruenceGL n J := by
  ext g
  simp only [Subgroup.mem_inf, mem_principalCongruenceGL_iff, Ideal.mem_inf]
  exact ⟨fun h ↦ ⟨fun i j ↦ (h i j).1, fun i j ↦ (h i j).2⟩,
    fun ⟨hI, hJ⟩ i j ↦ ⟨hI i j, hJ i j⟩⟩

/-- **Binary intersection law on `SL_n`**. -/
theorem principalCongruenceSL_inf (n : ℕ) (I J : Ideal R) :
    principalCongruenceSL n (I ⊓ J) = principalCongruenceSL n I ⊓ principalCongruenceSL n J := by
  ext g
  simp only [Subgroup.mem_inf, mem_principalCongruenceSL_iff, Ideal.mem_inf]
  exact ⟨fun h ↦ ⟨fun i j ↦ (h i j).1, fun i j ↦ (h i j).2⟩,
    fun ⟨hI, hJ⟩ i j ↦ ⟨hI i j, hJ i j⟩⟩

/-- Ideal powers define a descending filtration: `k ≤ l → Γ_n(I ^ l) ≤ Γ_n(I ^ k)`. -/
theorem principalCongruenceGL_pow_antitone (n : ℕ) (I : Ideal R) {k l : ℕ} (hkl : k ≤ l) :
    principalCongruenceGL n (I ^ l) ≤ principalCongruenceGL n (I ^ k) :=
  principalCongruenceGL_mono (Ideal.pow_le_pow_right hkl)

/-- **Determinant congruence**: if `g ∈ principalCongruenceGL n I`, then `(g.det : R) - 1 ∈ I`. -/
theorem det_sub_one_mem_of_mem_principalCongruenceGL {n : ℕ} {I : Ideal R} {g : GL (Fin n) R}
    (hg : g ∈ principalCongruenceGL n I) :
    (g.det : R) - 1 ∈ I := by
  rw [← Ideal.Quotient.eq, Matrix.GeneralLinearGroup.val_det_apply, RingHom.map_det, map_one]
  have hmap : (Ideal.Quotient.mk I).mapMatrix (g : Matrix (Fin n) (Fin n) R) = 1 :=
    congrArg Units.val (mem_principalCongruenceGL_iff_map_eq_one.mp hg)
  rw [hmap, Matrix.det_one]

/-- **Trace congruence**: if `g ∈ principalCongruenceGL n I`, then `trace(g) - n ∈ I`. -/
theorem trace_sub_natCast_mem_of_mem_principalCongruenceGL {n : ℕ} {I : Ideal R} {g : GL (Fin n) R}
    (hg : g ∈ principalCongruenceGL n I) :
    (g : Matrix (Fin n) (Fin n) R).trace - (n : R) ∈ I := by
  have hsum : (∑ i : Fin n, ((g : Matrix (Fin n) (Fin n) R) i i - 1)) ∈ I :=
    I.sum_mem fun i _ ↦ by simpa [Matrix.one_apply_eq] using mem_principalCongruenceGL_iff.mp hg i i
  simpa [Matrix.trace, Matrix.diag, Finset.sum_sub_distrib] using hsum

end LatticeInfAndFiltration

/-! ### 3. Multiplicative perturbations and the congruence commutator filtration -/

section PerturbationsAndCommutators

variable {R : Type*} [CommRing R]

private lemma matrix_mul_apply_mem_mul {n : ℕ} {I J : Ideal R} {A B : Matrix (Fin n) (Fin n) R}
    (hA : ∀ i j, A i j ∈ I) (hB : ∀ i j, B i j ∈ J) (i j : Fin n) :
    (A * B) i j ∈ I * J := by
  rw [Matrix.mul_apply]
  exact (I * J).sum_mem fun k _ ↦ Ideal.mul_mem_mul (hA i k) (hB k j)

private lemma matrix_mul_apply_mem_of_left {n : ℕ} {I : Ideal R} {A M : Matrix (Fin n) (Fin n) R}
    (hA : ∀ i j, A i j ∈ I) (i j : Fin n) :
    (A * M) i j ∈ I := by
  rw [Matrix.mul_apply]
  exact I.sum_mem fun k _ ↦ I.mul_mem_right (M k j) (hA i k)

/-- **Multiplicative perturbation congruence**: for `g = 1 + A` (`A` in `I`) and `h = 1 + B` (`B`
in `J`), `(g * h) - (1 + A + B) = A * B` has entries in `I * J`. -/
theorem mul_sub_one_add_add_mem_mul {n : ℕ} {I J : Ideal R} {g h : GL (Fin n) R}
    {A B : Matrix (Fin n) (Fin n) R} (hA : ∀ i j, A i j ∈ I)
    (hg : (g : Matrix (Fin n) (Fin n) R) = 1 + A) (hB : ∀ i j, B i j ∈ J)
    (hh : (h : Matrix (Fin n) (Fin n) R) = 1 + B) (i j : Fin n) :
    ((g * h : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j - (1 + A + B) i j ∈ I * J := by
  have hid : ((g * h : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) - (1 + A + B) = A * B := by
    rw [Units.val_mul, hg, hh]
    noncomm_ring
  have hentry := congr_fun (congr_fun hid i) j
  rw [Matrix.sub_apply] at hentry
  rw [hentry]
  exact matrix_mul_apply_mem_mul hA hB i j

/-- Intrinsic form of `mul_sub_one_add_add_mem_mul` on `g ∈ Γ_n(I)` and `h ∈ Γ_n(J)`. -/
theorem mul_perturbation_mem_mul {n : ℕ} {I J : Ideal R} {g h : GL (Fin n) R}
    (hg : g ∈ principalCongruenceGL n I) (hh : h ∈ principalCongruenceGL n J) (i j : Fin n) :
    (((g * h : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) - 1 -
      (((g : Matrix (Fin n) (Fin n) R) - 1) + ((h : Matrix (Fin n) (Fin n) R) - 1))) i j ∈
      I * J := by
  obtain ⟨A, hA, hgA⟩ := mem_principalCongruenceGL_iff_exists_matrix.mp hg
  obtain ⟨B, hB, hhB⟩ := mem_principalCongruenceGL_iff_exists_matrix.mp hh
  have hgoal := mul_sub_one_add_add_mem_mul hA hgA hB hhB i j
  simpa [hgA, hhB, add_sub_cancel_left, sub_sub, add_comm, add_left_comm, add_assoc] using hgoal

/-- **Inverse perturbation congruence**: if `g = 1 + A` (`A` in `I`), then `g⁻¹ - (1 - A)` has
entries in `I ^ 2`. -/
theorem inv_sub_one_sub_mem_sq {n : ℕ} {I : Ideal R} {g : GL (Fin n) R}
    {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j, A i j ∈ I)
    (hg : (g : Matrix (Fin n) (Fin n) R) = 1 + A) (i j : Fin n) :
    ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j - (1 - A) i j ∈ I ^ 2 := by
  let gInv : Matrix (Fin n) (Fin n) R := ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)
  have hginv : (g : Matrix (Fin n) (Fin n) R) * gInv = 1 := by
    change (g : Matrix (Fin n) (Fin n) R) * ((g⁻¹ : GL (Fin n) R) : _) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hmul : (1 - A) * (g : Matrix (Fin n) (Fin n) R) = 1 - A * A := by
    rw [hg]
    noncomm_ring
  have hid : gInv - (1 - A) = (A * A) * gInv := by
    calc
      gInv - (1 - A) = 1 * gInv - ((1 - A) * (g : Matrix (Fin n) (Fin n) R)) * gInv := by
        rw [Matrix.one_mul, Matrix.mul_assoc, hginv, Matrix.mul_one]
      _ = (1 - (1 - A) * (g : Matrix (Fin n) (Fin n) R)) * gInv :=
        (Matrix.sub_mul 1 ((1 - A) * (g : Matrix (Fin n) (Fin n) R)) gInv).symm
      _ = (A * A) * gInv := by
        rw [hmul, sub_sub_cancel]
  have hentry := congr_fun (congr_fun hid i) j
  rw [Matrix.sub_apply] at hentry
  change gInv i j - (1 - A) i j ∈ I ^ 2
  rw [hentry, sq]
  exact matrix_mul_apply_mem_of_left (fun p q ↦ matrix_mul_apply_mem_mul hA hA p q) i j

/-- **Commutator matrix congruence**: for `g ∈ Γ_n(I)` and `h ∈ Γ_n(J)`, `⁅g, h⁆ ∈ Γ_n(I * J)`. -/
theorem commutatorElement_mem_principalCongruenceGL_mul {n : ℕ} {I J : Ideal R}
    {g h : GL (Fin n) R} (hg : g ∈ principalCongruenceGL n I)
    (hh : h ∈ principalCongruenceGL n J) :
    ⁅g, h⁆ ∈ principalCongruenceGL n (I * J) := by
  obtain ⟨A, hA, hgA⟩ := mem_principalCongruenceGL_iff_exists_matrix.mp hg
  obtain ⟨B, hB, hhB⟩ := mem_principalCongruenceGL_iff_exists_matrix.mp hh
  rw [mem_principalCongruenceGL_iff]
  intro i j
  let hgInv : Matrix (Fin n) (Fin n) R := (((h * g)⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)
  have hcancel : (h : Matrix (Fin n) (Fin n) R) * (g : Matrix (Fin n) (Fin n) R) * hgInv = 1 := by
    change ((h * g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * hgInv = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hcomm_eq : ((⁅g, h⁆ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      (g : Matrix (Fin n) (Fin n) R) * (h : Matrix (Fin n) (Fin n) R) * hgInv := by
    rw [commutatorElement_def]
    have hrev : g * h * g⁻¹ * h⁻¹ = g * h * (h * g)⁻¹ := by
      rw [_root_.mul_inv_rev, mul_assoc]
    rw [hrev, Units.val_mul, Units.val_mul]
  have hbrack : (g : Matrix (Fin n) (Fin n) R) * (h : Matrix (Fin n) (Fin n) R) -
      (h : Matrix (Fin n) (Fin n) R) * (g : Matrix (Fin n) (Fin n) R) = A * B - B * A := by
    rw [hgA, hhB]
    noncomm_ring
  have hid : ((⁅g, h⁆ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) - 1 =
      (A * B - B * A) * hgInv := by
    rw [hcomm_eq, ← hcancel, ← Matrix.sub_mul, hbrack]
  have hentry := congr_fun (congr_fun hid i) j
  rw [Matrix.sub_apply] at hentry
  rw [hentry]
  refine matrix_mul_apply_mem_of_left (fun p q ↦ ?_) i j
  rw [Matrix.sub_apply]
  refine (I * J).sub_mem (matrix_mul_apply_mem_mul hA hB p q) ?_
  rw [mul_comm I J]
  exact matrix_mul_apply_mem_mul hB hA p q

/-- **Subgroup commutator law on `GL_n`**: `⁅Γ_n(I), Γ_n(J)⁆ ≤ Γ_n(I * J)`. -/
theorem commutator_principalCongruenceGL_le (n : ℕ) (I J : Ideal R) :
    ⁅principalCongruenceGL n I, principalCongruenceGL n J⁆ ≤ principalCongruenceGL n (I * J) :=
  Subgroup.commutator_le.mpr fun _ hg _ hh ↦ commutatorElement_mem_principalCongruenceGL_mul hg hh

/-- **Subgroup commutator law on `SL_n`**. -/
theorem commutator_principalCongruenceSL_le (n : ℕ) (I J : Ideal R) :
    ⁅principalCongruenceSL n I, principalCongruenceSL n J⁆ ≤ principalCongruenceSL n (I * J) := by
  refine Subgroup.commutator_le.mpr fun g hg h hh ↦ ?_
  rw [← toGL_mem_principalCongruenceGL_iff, map_commutatorElement]
  exact commutatorElement_mem_principalCongruenceGL_mul
    (toGL_mem_principalCongruenceGL_iff.mpr hg) (toGL_mem_principalCongruenceGL_iff.mpr hh)

/-- **Power-filtration commutator law**: `⁅Γ_n(I ^ k), Γ_n(I ^ l)⁆ ≤ Γ_n(I ^ (k + l))`. -/
theorem commutator_principalCongruenceGL_pow_le (n : ℕ) (I : Ideal R) (k l : ℕ) :
    ⁅principalCongruenceGL n (I ^ k), principalCongruenceGL n (I ^ l)⁆ ≤
      principalCongruenceGL n (I ^ (k + l)) := by
  rw [pow_add]
  exact commutator_principalCongruenceGL_le n (I ^ k) (I ^ l)

end PerturbationsAndCommutators

/-! ### 4. First-order additive matrix quotient, commutativity, nilpotence, and solvability -/

section FirstOrderLieQuotient

variable {R : Type*} [CommRing R]

/-- **First-order Lie-type congruence homomorphism** (`1 ≤ k`): `g ↦ (g - 1) mod I ^ (k + 1)`. -/
def congruenceLieQuotientHom (n : ℕ) (I : Ideal R) {k : ℕ} (hk : 1 ≤ k) :
    principalCongruenceGL n (I ^ k) →*
      Multiplicative (Matrix (Fin n) (Fin n) (R ⧸ I ^ (k + 1))) where
  toFun g :=
    Multiplicative.ofAdd
      ((Ideal.Quotient.mk (I ^ (k + 1))).mapMatrix
        (((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) - 1))
  map_one' := by
    rw [Subgroup.coe_one, Matrix.GeneralLinearGroup.coe_one, sub_self, map_zero, ofAdd_zero]
  map_mul' g h := by
    rw [← ofAdd_add]
    congr 1
    ext i j
    simp only [Subgroup.coe_mul, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply]
    rw [← map_add, Ideal.Quotient.eq]
    have hpert := mul_perturbation_mem_mul g.2 h.2 i j
    rw [← pow_add] at hpert
    have hpow : I ^ (k + k) ≤ I ^ (k + 1) := Ideal.pow_le_pow_right (by omega)
    simpa [Matrix.add_apply] using hpow hpert

/-- Entrywise evaluation of `congruenceLieQuotientHom` in additive coordinates. -/
@[scoped simp]
theorem toAdd_congruenceLieQuotientHom_apply (n : ℕ) (I : Ideal R) {k : ℕ} (hk : 1 ≤ k)
    (g : principalCongruenceGL n (I ^ k)) (i j : Fin n) :
    (congruenceLieQuotientHom n I hk g).toAdd i j =
      Ideal.Quotient.mk (I ^ (k + 1))
        (((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j -
          (1 : Matrix (Fin n) (Fin n) R) i j) := by rfl

/-- **Exact kernel of `congruenceLieQuotientHom`**: `ker = Γ_n(I ^ (k + 1))` inside `Γ_n(I ^ k)`. -/
theorem ker_congruenceLieQuotientHom (n : ℕ) (I : Ideal R) {k : ℕ} (hk : 1 ≤ k) :
    (congruenceLieQuotientHom n I hk).ker =
      (principalCongruenceGL n (I ^ (k + 1))).subgroupOf (principalCongruenceGL n (I ^ k)) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_principalCongruenceGL_iff]
  rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_one, ← Matrix.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [toAdd_congruenceLieQuotientHom_apply, Matrix.zero_apply, Ideal.Quotient.eq_zero_iff_mem]

/-- Induced homomorphism from `Γ_n(I ^ k) ⧸ Γ_n(I ^ (k + 1))` (`1 ≤ k`) into additive matrices. -/
def congruenceSuccessiveQuotientLift (n : ℕ) (I : Ideal R) {k : ℕ}
    (hk : 1 ≤ k) :
    (principalCongruenceGL n (I ^ k) ⧸
        (principalCongruenceGL n (I ^ (k + 1))).subgroupOf (principalCongruenceGL n (I ^ k))) →*
      Multiplicative (Matrix (Fin n) (Fin n) (R ⧸ I ^ (k + 1))) :=
  QuotientGroup.lift
    ((principalCongruenceGL n (I ^ (k + 1))).subgroupOf (principalCongruenceGL n (I ^ k)))
    (congruenceLieQuotientHom n I hk)
    (fun _ hg ↦ (ker_congruenceLieQuotientHom n I hk).symm ▸ hg)

/-- Evaluating `congruenceSuccessiveQuotientLift` on a coset recovers `congruenceLieQuotientHom`. -/
@[scoped simp]
theorem congruenceSuccessiveQuotientLift_mk (n : ℕ) (I : Ideal R) {k : ℕ} (hk : 1 ≤ k)
    (g : principalCongruenceGL n (I ^ k)) :
    congruenceSuccessiveQuotientLift n I hk (QuotientGroup.mk g) =
      congruenceLieQuotientHom n I hk g := by rfl

/-- `congruenceSuccessiveQuotientLift` is injective. -/
theorem congruenceSuccessiveQuotientLift_injective (n : ℕ) (I : Ideal R) {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (congruenceSuccessiveQuotientLift n I hk) := by
  intro x y hxy
  induction x using QuotientGroup.induction_on with
  | H a =>
    induction y using QuotientGroup.induction_on with
    | H b =>
      rw [QuotientGroup.eq, ← ker_congruenceLieQuotientHom n I hk, MonoidHom.mem_ker, map_mul,
        map_inv, inv_mul_eq_one]
      exact hxy

/-- **Commutativity of successive congruence quotients** (`1 ≤ k`). -/
theorem mul_comm_congruenceSuccessiveQuotient (n : ℕ) (I : Ideal R) {k : ℕ} (hk : 1 ≤ k)
    (x y : principalCongruenceGL n (I ^ k) ⧸
      (principalCongruenceGL n (I ^ (k + 1))).subgroupOf (principalCongruenceGL n (I ^ k))) :
    x * y = y * x := by
  apply congruenceSuccessiveQuotientLift_injective n I hk
  rw [map_mul, map_mul, mul_comm]

/-- Typeclass witness that `Γ_n(I ^ k) ⧸ Γ_n(I ^ (k + 1))` (`1 ≤ k`) is commutative. -/
theorem isMulCommutative_congruenceSuccessiveQuotient (n : ℕ) (I : Ideal R) {k : ℕ} (hk : 1 ≤ k) :
    IsMulCommutative
      (principalCongruenceGL n (I ^ k) ⧸
        (principalCongruenceGL n (I ^ (k + 1))).subgroupOf (principalCongruenceGL n (I ^ k))) :=
  ⟨⟨mul_comm_congruenceSuccessiveQuotient n I hk⟩⟩

/-- **Lower central series bound**: `(Γ_n(I)).lowerCentralSeries k ≤ Γ_n(I ^ (k + 1))`. -/
theorem lowerCentralSeries_principalCongruenceGL_le (n : ℕ) (I : Ideal R) :
    ∀ k : ℕ,
      (principalCongruenceGL n I).lowerCentralSeries k ≤ principalCongruenceGL n (I ^ (k + 1))
  | 0 => by rw [Subgroup.lowerCentralSeries_zero, pow_one]
  | k + 1 => by
    rw [Subgroup.lowerCentralSeries_succ]
    refine (Subgroup.commutator_mono (lowerCentralSeries_principalCongruenceGL_le n I k)
      le_rfl).trans ?_
    simpa [pow_one] using commutator_principalCongruenceGL_pow_le n I (k + 1) 1

private lemma isSolvable_of_isNilpotent (G : Type*) [Group G] [Group.IsNilpotent G] :
    Group.IsSolvable G :=
  Group.nilpotent_center_quotient_ind (P := fun H _ _ ↦ Group.IsSolvable H) G
    (fun H _ _ ↦ Group.isSolvable_of_top_eq_bot H (Subsingleton.elim ⊤ ⊥))
    (fun H _ _ ih ↦
      have hcenter : Group.IsSolvable (Subgroup.center H) := inferInstance
      (Group.isSolvable_iff_subgroup_quotient (Subgroup.center H)).mpr ⟨hcenter, ih⟩)

/-- **Nilpotence of `principalCongruenceGL n I` when `I ^ m = ⊥`**. -/
theorem isNilpotent_principalCongruenceGL_of_pow_eq_bot (n : ℕ) {I : Ideal R} {m : ℕ}
    (hm : I ^ m = ⊥) :
    Group.IsNilpotent (principalCongruenceGL n I) := by
  rcases m with _ | d
  · rw [pow_zero, Ideal.one_eq_top] at hm
    have hI : I = ⊥ := eq_bot_iff.mpr (hm ▸ le_top)
    rw [hI, principalCongruenceGL_bot]
    exact Subgroup.isNilpotent_of_lowerCentralSeries_eq_bot (n := 0) rfl
  · refine Subgroup.isNilpotent_of_lowerCentralSeries_eq_bot (n := d) ?_
    rw [eq_bot_iff, ← principalCongruenceGL_bot n R, ← hm]
    exact lowerCentralSeries_principalCongruenceGL_le n I d

/-- **Solvability of `principalCongruenceGL n I` when `I ^ m = ⊥`**. -/
theorem isSolvable_principalCongruenceGL_of_pow_eq_bot (n : ℕ) {I : Ideal R} {m : ℕ}
    (hm : I ^ m = ⊥) :
    Group.IsSolvable (principalCongruenceGL n I) := by
  have hnil := isNilpotent_principalCongruenceGL_of_pow_eq_bot n hm
  exact @isSolvable_of_isNilpotent _ _ hnil

/-- **Nilpotence of `principalCongruenceSL n I` when `I ^ m = ⊥`**. -/
theorem isNilpotent_principalCongruenceSL_of_pow_eq_bot (n : ℕ) {I : Ideal R} {m : ℕ}
    (hm : I ^ m = ⊥) :
    Group.IsNilpotent (principalCongruenceSL n I) := by
  have hnil := isNilpotent_principalCongruenceGL_of_pow_eq_bot n hm
  let f : principalCongruenceSL n I →* principalCongruenceGL n I :=
    { toFun := fun g ↦ ⟨Matrix.SpecialLinearGroup.toGL g.1,
        toGL_mem_principalCongruenceGL_iff.mpr g.2⟩
      map_one' := Subtype.ext (map_one Matrix.SpecialLinearGroup.toGL)
      map_mul' := fun x y ↦ Subtype.ext (map_mul Matrix.SpecialLinearGroup.toGL x.1 y.1) }
  have hker : f.ker ≤ Subgroup.center (principalCongruenceSL n I) := by
    intro x hx
    have hval : Matrix.SpecialLinearGroup.toGL x.1 = 1 := congrArg Subtype.val hx
    have hx1 : x = 1 := Subtype.ext (Matrix.SpecialLinearGroup.toGL_injective
      (hval.trans (map_one Matrix.SpecialLinearGroup.toGL).symm))
    rw [hx1]
    exact Subgroup.one_mem _
  exact @Subgroup.isNilpotent_of_ker_le_center _ _ _ _ f hker hnil

/-- **Nilpotence modulo `I ^ m`**: for every ideal `I : Ideal R` and `m : ℕ`, the congruence
quotient `Γ_n(I) ⧸ Γ_n(I ^ m)` is nilpotent. -/
theorem isNilpotent_principalCongruenceGL_quotient_pow (n : ℕ) (I : Ideal R) (m : ℕ) :
    Group.IsNilpotent
      (principalCongruenceGL n I ⧸
        (principalCongruenceGL n (I ^ m)).subgroupOf (principalCongruenceGL n I)) := by
  rcases m with _ | d
  · have htop : (principalCongruenceGL n (I ^ 0)).subgroupOf (principalCongruenceGL n I) = ⊤ := by
      rw [pow_zero, Ideal.one_eq_top, principalCongruenceGL_top, Subgroup.eq_top_iff']
      exact fun _ ↦ Subgroup.mem_top _
    have hsub : Subsingleton
        (principalCongruenceGL n I ⧸
          (principalCongruenceGL n (I ^ 0)).subgroupOf (principalCongruenceGL n I)) :=
      ⟨fun x y ↦ by
        induction x using QuotientGroup.induction_on with
        | H a =>
          induction y using QuotientGroup.induction_on with
          | H b =>
            rw [QuotientGroup.eq, htop]
            exact Subgroup.mem_top _⟩
    exact @Group.isNilpotent_of_subsingleton _ _ hsub
  · rw [Subgroup.nilpotent_iff_finite_descending_central_series]
    let N := (principalCongruenceGL n (I ^ (d + 1))).subgroupOf (principalCongruenceGL n I)
    let π := QuotientGroup.mk' N
    let F : ℕ → Subgroup (principalCongruenceGL n I ⧸ N) := fun k ↦
      ((principalCongruenceGL n (I ^ (k + 1))).subgroupOf (principalCongruenceGL n I)).map π
    refine ⟨d, F, ⟨?_, ?_⟩, ?_⟩
    · change ((principalCongruenceGL n (I ^ 1)).subgroupOf (principalCongruenceGL n I)).map π = ⊤
      rw [pow_one, Subgroup.subgroupOf_self]
      exact Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective N)
    · intro x k hx g
      rcases hx with ⟨a, ha, rfl⟩
      obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N g
      rw [← map_commutatorElement]
      refine ⟨⁅a, b⁆, ?_, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_subgroupOf]
      change ⁅(a : GL (Fin n) R), (b : GL (Fin n) R)⁆ ∈ principalCongruenceGL n (I ^ (k + 1 + 1))
      have ha' : (a : GL (Fin n) R) ∈ principalCongruenceGL n (I ^ (k + 1)) :=
        Subgroup.mem_subgroupOf.mp ha
      have hb' : (b : GL (Fin n) R) ∈ principalCongruenceGL n (I ^ 1) := by
        rw [pow_one]
        exact b.2
      exact commutator_principalCongruenceGL_pow_le n I (k + 1) 1
        (Subgroup.commutator_mem_commutator ha' hb')
    · change N.map π = ⊥
      rw [eq_bot_iff]
      rintro _ ⟨x, hx, rfl⟩
      rw [Subgroup.mem_bot]
      exact (QuotientGroup.eq_one_iff x).mpr hx

/-- **Solvability modulo `I ^ m`**: `Γ_n(I) ⧸ Γ_n(I ^ m)` is solvable for all `m : ℕ`. -/
theorem isSolvable_principalCongruenceGL_quotient_pow (n : ℕ) (I : Ideal R) (m : ℕ) :
    Group.IsSolvable
      (principalCongruenceGL n I ⧸
        (principalCongruenceGL n (I ^ m)).subgroupOf (principalCongruenceGL n I)) := by
  have hnil := isNilpotent_principalCongruenceGL_quotient_pow n I m
  exact @isSolvable_of_isNilpotent _ _ hnil

end FirstOrderLieQuotient

/-! ### 5. Stabilization compatibility and the stable principal congruence subgroup -/

section Stabilization

variable {R : Type*} [CommRing R]

/-- **Stabilization membership equivalence**: for `m ≤ n`, `TauCeti.stabilizeGL R h g` lies in
`principalCongruenceGL n I` iff `g ∈ principalCongruenceGL m I`. -/
@[scoped simp]
theorem stabilizeGL_mem_principalCongruenceGL_iff {m n : ℕ} (h : m ≤ n) {I : Ideal R}
    {g : GL (Fin m) R} :
    TauCeti.stabilizeGL R h g ∈ principalCongruenceGL n I ↔ g ∈ principalCongruenceGL m I := by
  rw [mem_principalCongruenceGL_iff, mem_principalCongruenceGL_iff]
  constructor
  · intro hg i j
    simpa [TauCeti.coe_stabilizeGL_apply, Matrix.one_apply, (Fin.castLE_injective h).eq_iff]
      using hg (Fin.castLE h i) (Fin.castLE h j)
  · intro hg i j
    rw [TauCeti.coe_stabilizeGL_apply]
    split_ifs with hij
    · have hone : (1 : Matrix (Fin n) (Fin n) R) i j =
          (1 : Matrix (Fin m) (Fin m) R) ⟨i, hij.1⟩ ⟨j, hij.2⟩ := by
        simp [Matrix.one_apply, Fin.ext_iff]
      rw [hone]
      exact hg ⟨i, hij.1⟩ ⟨j, hij.2⟩
    · rw [sub_self]
      exact I.zero_mem

/-- **Pullback compatibility under `TauCeti.stabilizeGL`**. -/
@[scoped simp]
theorem comap_stabilizeGL_principalCongruenceGL {m n : ℕ} (h : m ≤ n) (I : Ideal R) :
    (principalCongruenceGL n I).comap (TauCeti.stabilizeGL R h) = principalCongruenceGL m I := by
  ext g
  exact stabilizeGL_mem_principalCongruenceGL_iff h

/-- **Pushforward compatibility under `TauCeti.stabilizeGL`**. -/
theorem map_stabilizeGL_principalCongruenceGL_le {m n : ℕ} (h : m ≤ n) (I : Ideal R) :
    (principalCongruenceGL m I).map (TauCeti.stabilizeGL R h) ≤ principalCongruenceGL n I := by
  rw [Subgroup.map_le_iff_le_comap, comap_stabilizeGL_principalCongruenceGL]

/-- **Stable principal congruence subgroup** `Γ_∞(I)` in `TauCeti.StableGeneralLinearGroup R`. -/
noncomputable def stablePrincipalCongruenceGL (I : Ideal R) :
    Subgroup (TauCeti.StableGeneralLinearGroup R) :=
  ⨆ n, (principalCongruenceGL n I).map (TauCeti.StableGeneralLinearGroup.of R n)

private lemma monotone_map_principalCongruenceGL (I : Ideal R) :
    Monotone fun n ↦ (principalCongruenceGL n I).map (TauCeti.StableGeneralLinearGroup.of R n) := by
  intro m n h
  dsimp only
  rw [← TauCeti.StableGeneralLinearGroup.of_comp_stabilizeGL h, ← Subgroup.map_map]
  exact Subgroup.map_mono (map_stabilizeGL_principalCongruenceGL_le h I)

/-- `g ∈ GL_n(R)` maps into `stablePrincipalCongruenceGL I` iff `g ∈ principalCongruenceGL n I`. -/
@[scoped simp]
theorem of_mem_stablePrincipalCongruenceGL_iff {n : ℕ} {I : Ideal R} {g : GL (Fin n) R} :
    TauCeti.StableGeneralLinearGroup.of R n g ∈ stablePrincipalCongruenceGL I ↔
      g ∈ principalCongruenceGL n I := by
  rw [stablePrincipalCongruenceGL,
    Subgroup.mem_iSup_of_directed (monotone_map_principalCongruenceGL I).directed_le]
  refine ⟨?_, fun hg ↦ ⟨n, g, hg, rfl⟩⟩
  rintro ⟨m, h, hh, h_eq⟩
  obtain ⟨k, hmk, hnk⟩ := exists_ge_ge m n
  rw [← TauCeti.StableGeneralLinearGroup.of_stabilizeGL hmk,
    ← TauCeti.StableGeneralLinearGroup.of_stabilizeGL hnk] at h_eq
  have hstab := TauCeti.StableGeneralLinearGroup.of_injective k h_eq
  have hk_mem : TauCeti.stabilizeGL R hnk g ∈ principalCongruenceGL k I :=
    hstab ▸ (stabilizeGL_mem_principalCongruenceGL_iff hmk).mpr hh
  exact (stabilizeGL_mem_principalCongruenceGL_iff hnk).mp hk_mem

end Stabilization

/-! ### 6. Finite index over finite-quotient rings, `ℤ`, and number fields `𝓞 K` -/

section ArithmeticFiniteIndex

/-- Explicit bound `Nat.card (GL_n(S)) ≤ Nat.card S ^ (n ^ 2)` for a finite commutative ring `S`. -/
theorem card_generalLinearGroup_le (n : ℕ) (S : Type*) [CommRing S] [Finite S] :
    Nat.card (GL (Fin n) S) ≤ Nat.card S ^ (n ^ 2) := by
  have hle := Nat.card_le_card_of_injective
    (Units.val : GL (Fin n) S → Matrix (Fin n) (Fin n) S) Units.val_injective
  have hmat : Nat.card (Matrix (Fin n) (Fin n) S) = Nat.card S ^ (n ^ 2) := by
    change Nat.card (Fin n → Fin n → S) = Nat.card S ^ (n ^ 2)
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, ← pow_mul, sq]
  exact hmat ▸ hle

/-- Explicit bound `Nat.card (SL_n(S)) ≤ Nat.card S ^ (n ^ 2)` for a finite commutative ring `S`. -/
theorem card_specialLinearGroup_le (n : ℕ) (S : Type*) [CommRing S] [Finite S] :
    Nat.card (Matrix.SpecialLinearGroup (Fin n) S) ≤ Nat.card S ^ (n ^ 2) := by
  have hle := Nat.card_le_card_of_injective
    (Subtype.val : Matrix.SpecialLinearGroup (Fin n) S → Matrix (Fin n) (Fin n) S)
    Subtype.val_injective
  have hmat : Nat.card (Matrix (Fin n) (Fin n) S) = Nat.card S ^ (n ^ 2) := by
    change Nat.card (Fin n → Fin n → S) = Nat.card S ^ (n ^ 2)
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, ← pow_mul, sq]
  exact hmat ▸ hle

section GeneralFiniteQuotient

variable {R : Type*} [CommRing R]

/-- Canonical reduction homomorphism `GL_n(R) ⧸ principalCongruenceGL n I →* GL_n(R ⧸ I)`. -/
def quotientPrincipalCongruenceGLToGL (n : ℕ) (I : Ideal R) :
    (GL (Fin n) R ⧸ principalCongruenceGL n I) →* GL (Fin n) (R ⧸ I) :=
  QuotientGroup.kerLift (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I))

/-- Canonical reduction homomorphism `SL_n(R) ⧸ principalCongruenceSL n I →* SL_n(R ⧸ I)`. -/
def quotientPrincipalCongruenceSLToSL (n : ℕ) (I : Ideal R) :
    (Matrix.SpecialLinearGroup (Fin n) R ⧸ principalCongruenceSL n I) →*
      Matrix.SpecialLinearGroup (Fin n) (R ⧸ I) :=
  QuotientGroup.kerLift (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I))

/-- Evaluating `quotientPrincipalCongruenceGLToGL` on a coset applies reduction modulo `I`. -/
@[scoped simp]
theorem quotientPrincipalCongruenceGLToGL_mk (n : ℕ) (I : Ideal R) (g : GL (Fin n) R) :
    quotientPrincipalCongruenceGLToGL n I (QuotientGroup.mk g) =
      Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) g := by rfl

/-- Evaluating `quotientPrincipalCongruenceSLToSL` on a coset applies reduction modulo `I`. -/
@[scoped simp]
theorem quotientPrincipalCongruenceSLToSL_mk (n : ℕ) (I : Ideal R)
    (g : Matrix.SpecialLinearGroup (Fin n) R) :
    quotientPrincipalCongruenceSLToSL n I (QuotientGroup.mk g) =
      Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I) g := by rfl

/-- **Injectivity of `GL_n(R) ⧸ principalCongruenceGL n I →* GL_n(R ⧸ I)`**. -/
theorem quotientPrincipalCongruenceGLToGL_injective (n : ℕ) (I : Ideal R) :
    Function.Injective (quotientPrincipalCongruenceGLToGL n I) :=
  QuotientGroup.kerLift_injective (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I))

/-- **Injectivity of `SL_n(R) ⧸ principalCongruenceSL n I →* SL_n(R ⧸ I)`**. -/
theorem quotientPrincipalCongruenceSLToSL_injective (n : ℕ) (I : Ideal R) :
    Function.Injective (quotientPrincipalCongruenceSLToSL n I) :=
  QuotientGroup.kerLift_injective (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I))

/-- Whenever `R ⧸ I` is finite, `GL_n(R ⧸ I)` is finite. -/
theorem finite_generalLinearGroup_quotient (n : ℕ) (I : Ideal R) [Finite (R ⧸ I)] :
    Finite (GL (Fin n) (R ⧸ I)) :=
  Finite.of_injective _ (Units.val_injective (α := Matrix (Fin n) (Fin n) (R ⧸ I)))

/-- Whenever `R ⧸ I` is finite, `SL_n(R ⧸ I)` is finite. -/
private theorem finite_specialLinearGroup_quotient (n : ℕ) (I : Ideal R) [Finite (R ⧸ I)] :
    Finite (Matrix.SpecialLinearGroup (Fin n) (R ⧸ I)) :=
  Finite.of_injective _ (Subtype.val_injective (α := Matrix (Fin n) (Fin n) (R ⧸ I)))

/-- **Finite-index theorem on `GL_n`**: whenever `R ⧸ I` is finite, `principalCongruenceGL n I` has
finite index in `GL_n(R)`. -/
theorem finiteIndex_principalCongruenceGL (n : ℕ) (I : Ideal R) [Finite (R ⧸ I)] :
    (principalCongruenceGL n I).FiniteIndex := by
  have hfinGL : Finite (GL (Fin n) (R ⧸ I)) := finite_generalLinearGroup_quotient n I
  have hfinQ : Finite (GL (Fin n) R ⧸ principalCongruenceGL n I) :=
    @Finite.of_injective _ _ hfinGL _ (quotientPrincipalCongruenceGLToGL_injective n I)
  exact @Subgroup.finiteIndex_of_finite_quotient _ _ (principalCongruenceGL n I) hfinQ

/-- **Finite-index theorem on `SL_n`**: whenever `R ⧸ I` is finite, `principalCongruenceSL n I` has
finite index in `SL_n(R)`. -/
theorem finiteIndex_principalCongruenceSL (n : ℕ) (I : Ideal R) [Finite (R ⧸ I)] :
    (principalCongruenceSL n I).FiniteIndex := by
  have hfinSL : Finite (Matrix.SpecialLinearGroup (Fin n) (R ⧸ I)) :=
    finite_specialLinearGroup_quotient n I
  have hfinQ : Finite (Matrix.SpecialLinearGroup (Fin n) R ⧸ principalCongruenceSL n I) :=
    @Finite.of_injective _ _ hfinSL _ (quotientPrincipalCongruenceSLToSL_injective n I)
  exact @Subgroup.finiteIndex_of_finite_quotient _ _ (principalCongruenceSL n I) hfinQ

/-- Exact index identity `(principalCongruenceGL n I).index = Nat.card (map mk).range`. -/
theorem index_principalCongruenceGL_eq_card_range (n : ℕ) (I : Ideal R) :
    (principalCongruenceGL n I).index =
      Nat.card (Matrix.GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk I)).range :=
  Subgroup.index_ker (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I))

/-- **Index divisibility on `GL_n`**: `(principalCongruenceGL n I).index` divides
`Nat.card (GL_n(R ⧸ I))`. -/
theorem index_principalCongruenceGL_dvd_card (n : ℕ) (I : Ideal R) :
    (principalCongruenceGL n I).index ∣ Nat.card (GL (Fin n) (R ⧸ I)) := by
  rw [index_principalCongruenceGL_eq_card_range]
  exact Subgroup.card_subgroup_dvd_card _

/-- **Index divisibility on `SL_n`**: `(principalCongruenceSL n I).index` divides
`Nat.card (SL_n(R ⧸ I))`. -/
theorem index_principalCongruenceSL_dvd_card (n : ℕ) (I : Ideal R) :
    (principalCongruenceSL n I).index ∣
      Nat.card (Matrix.SpecialLinearGroup (Fin n) (R ⧸ I)) := by
  rw [principalCongruenceSL_def, Subgroup.index_ker]
  exact Subgroup.card_subgroup_dvd_card _

/-- `(principalCongruenceSL n I).index` divides `(principalCongruenceGL n I).index`. -/
theorem index_principalCongruenceSL_dvd_index_principalCongruenceGL (n : ℕ) (I : Ideal R) :
    (principalCongruenceSL n I).index ∣ (principalCongruenceGL n I).index := by
  let φ : (Matrix.SpecialLinearGroup (Fin n) R ⧸ principalCongruenceSL n I) →*
      (GL (Fin n) R ⧸ principalCongruenceGL n I) :=
    QuotientGroup.lift (principalCongruenceSL n I)
      ((QuotientGroup.mk' (principalCongruenceGL n I)).comp Matrix.SpecialLinearGroup.toGL)
      (fun g hg ↦ by
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff, toGL_mem_principalCongruenceGL_iff]
        exact hg)
  have hφinj : Function.Injective φ := by
    intro x y hxy
    induction x using QuotientGroup.induction_on with
    | H a =>
      induction y using QuotientGroup.induction_on with
      | H b =>
        rw [QuotientGroup.eq, ← toGL_mem_principalCongruenceGL_iff, map_mul, map_inv,
          ← QuotientGroup.eq]
        exact hxy
  change Nat.card (Matrix.SpecialLinearGroup (Fin n) R ⧸ principalCongruenceSL n I) ∣
    Nat.card (GL (Fin n) R ⧸ principalCongruenceGL n I)
  rw [Nat.card_congr (Equiv.ofInjective φ hφinj)]
  exact Subgroup.card_subgroup_dvd_card φ.range

/-- **Explicit upper bound on `GL_n` index**: `(principalCongruenceGL n I).index ≤
Nat.card (R ⧸ I) ^ (n ^ 2)`. -/
theorem index_principalCongruenceGL_le_card_pow (n : ℕ) (I : Ideal R) [Finite (R ⧸ I)] :
    (principalCongruenceGL n I).index ≤ Nat.card (R ⧸ I) ^ (n ^ 2) := by
  have hfinGL : Finite (GL (Fin n) (R ⧸ I)) := finite_generalLinearGroup_quotient n I
  have hpos : 0 < Nat.card (GL (Fin n) (R ⧸ I)) := @Nat.card_pos _ _ hfinGL
  exact (Nat.le_of_dvd hpos (index_principalCongruenceGL_dvd_card n I)).trans
    (card_generalLinearGroup_le n (R ⧸ I))

/-- **Explicit upper bound on `SL_n` index**: `(principalCongruenceSL n I).index ≤
Nat.card (R ⧸ I) ^ (n ^ 2)`. -/
theorem index_principalCongruenceSL_le_card_pow (n : ℕ) (I : Ideal R) [Finite (R ⧸ I)] :
    (principalCongruenceSL n I).index ≤ Nat.card (R ⧸ I) ^ (n ^ 2) := by
  have hfinSL : Finite (Matrix.SpecialLinearGroup (Fin n) (R ⧸ I)) :=
    finite_specialLinearGroup_quotient n I
  have hpos : 0 < Nat.card (Matrix.SpecialLinearGroup (Fin n) (R ⧸ I)) := @Nat.card_pos _ _ hfinSL
  exact (Nat.le_of_dvd hpos (index_principalCongruenceSL_dvd_card n I)).trans
    (card_specialLinearGroup_le n (R ⧸ I))

/-- Over `[Ring.HasFiniteQuotients R]`, every `I ≠ ⊥` gives finite index in `GL_n(R)`. -/
theorem finiteIndex_principalCongruenceGL_of_ne_bot [Ring.HasFiniteQuotients R] (n : ℕ)
    {I : Ideal R} (hI : I ≠ ⊥) :
    (principalCongruenceGL n I).FiniteIndex := by
  have hfin : Finite (R ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI
  exact @finiteIndex_principalCongruenceGL R _ n I hfin

end GeneralFiniteQuotient

section IntegersAndNumberFields

/-- For any nonzero integer `N ≠ 0`, `GL_n(ℤ ⧸ Ideal.span {(N : ℤ)})` is finite. -/
theorem finite_generalLinearGroup_int_quotient_span (n : ℕ) {N : ℤ} (hN : N ≠ 0) :
    Finite (GL (Fin n) (ℤ ⧸ Ideal.span {(N : ℤ)})) := by
  have hfin : Finite (ℤ ⧸ Ideal.span {(N : ℤ)}) :=
    Ring.HasFiniteQuotients.finiteQuotient (by simp [hN])
  exact @finite_generalLinearGroup_quotient ℤ _ n (Ideal.span {(N : ℤ)}) hfin

/-- **Finite index over `ℤ` (`GL_n`)**: for `N ≠ 0`, `principalCongruenceGL n (Ideal.span {N})`
has finite index in `GL_n(ℤ)`. -/
theorem finiteIndex_principalCongruenceGL_int_span (n : ℕ) {N : ℤ} (hN : N ≠ 0) :
    (principalCongruenceGL n (Ideal.span {(N : ℤ)})).FiniteIndex :=
  finiteIndex_principalCongruenceGL_of_ne_bot n (by simp [hN])

/-- **Finite index over `ℤ` (`SL_n`)**: for `N ≠ 0`, `principalCongruenceSL n (Ideal.span {N})`
has finite index in `SL_n(ℤ)`. -/
theorem finiteIndex_principalCongruenceSL_int_span (n : ℕ) {N : ℤ} (hN : N ≠ 0) :
    (principalCongruenceSL n (Ideal.span {(N : ℤ)})).FiniteIndex := by
  have hfin : Finite (ℤ ⧸ Ideal.span {(N : ℤ)}) :=
    Ring.HasFiniteQuotients.finiteQuotient (by simp [hN])
  exact @finiteIndex_principalCongruenceSL ℤ _ n (Ideal.span {(N : ℤ)}) hfin

/-- **Explicit integer index bound**: for `N ≠ 0`,
`(principalCongruenceGL n (Ideal.span {(N : ℤ)})).index ≤ N.natAbs ^ (n ^ 2)`. -/
theorem index_principalCongruenceGL_int_span_le (n : ℕ) {N : ℤ} (hN : N ≠ 0) :
    (principalCongruenceGL n (Ideal.span {(N : ℤ)})).index ≤ N.natAbs ^ (n ^ 2) := by
  have hfin : Finite (ℤ ⧸ Ideal.span {(N : ℤ)}) :=
    Ring.HasFiniteQuotients.finiteQuotient (by simp [hN])
  have hbound := @index_principalCongruenceGL_le_card_pow ℤ _ n (Ideal.span {(N : ℤ)}) hfin
  have hNabs : NeZero N.natAbs := ⟨Int.natAbs_ne_zero.mpr hN⟩
  have hcard : Nat.card (ℤ ⧸ Ideal.span {(N : ℤ)}) = N.natAbs := by
    rw [Nat.card_congr (Int.quotientSpanEquivZMod N).toEquiv, Nat.card_zmod]
  rwa [hcard] at hbound

/-- For a number field `K` and nonzero ideal `I ≠ ⊥` of `𝓞 K`, `𝓞 K ⧸ I` is finite. -/
private theorem finite_quotient_ringOfIntegers {K : Type*} [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    Finite (𝓞 K ⧸ I) :=
  Ideal.finiteQuotientOfFreeOfNeBot I hI

/-- For a number field `K` and nonzero ideal `I ≠ ⊥` of `𝓞 K`, `GL_n(𝓞 K ⧸ I)` is finite. -/
theorem finite_generalLinearGroup_ringOfIntegers_quotient (n : ℕ) {K : Type*} [Field K]
    [NumberField K] {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    Finite (GL (Fin n) (𝓞 K ⧸ I)) := by
  have hfin : Finite (𝓞 K ⧸ I) := finite_quotient_ringOfIntegers hI
  exact @finite_generalLinearGroup_quotient (𝓞 K) _ n I hfin

/-- **Finite index over number rings (`GL_n(𝓞 K)`)** for `I ≠ ⊥`. -/
theorem finiteIndex_principalCongruenceGL_ringOfIntegers (n : ℕ) {K : Type*} [Field K]
    [NumberField K] {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    (principalCongruenceGL n I).FiniteIndex :=
  finiteIndex_principalCongruenceGL_of_ne_bot n hI

/-- **Finite index over number rings (`SL_n(𝓞 K)`)** for `I ≠ ⊥`. -/
theorem finiteIndex_principalCongruenceSL_ringOfIntegers (n : ℕ) {K : Type*} [Field K]
    [NumberField K] {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    (principalCongruenceSL n I).FiniteIndex := by
  have hfin : Finite (𝓞 K ⧸ I) := finite_quotient_ringOfIntegers hI
  exact @finiteIndex_principalCongruenceSL (𝓞 K) _ n I hfin

/-- **Index divisibility over `𝓞 K`**. -/
theorem index_principalCongruenceGL_ringOfIntegers_dvd (n : ℕ) {K : Type*} [Field K]
    (I : Ideal (𝓞 K)) :
    (principalCongruenceGL n I).index ∣ Nat.card (GL (Fin n) (𝓞 K ⧸ I)) :=
  index_principalCongruenceGL_dvd_card n I

/-- **Explicit index bound over `𝓞 K`**: for `I ≠ ⊥`,
`(principalCongruenceGL n I).index ≤ Nat.card (𝓞 K ⧸ I) ^ (n ^ 2)`. -/
theorem index_principalCongruenceGL_ringOfIntegers_le (n : ℕ) {K : Type*} [Field K]
    [NumberField K] {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    (principalCongruenceGL n I).index ≤ Nat.card (𝓞 K ⧸ I) ^ (n ^ 2) := by
  have hfin : Finite (𝓞 K ⧸ I) := finite_quotient_ringOfIntegers hI
  exact @index_principalCongruenceGL_le_card_pow (𝓞 K) _ n I hfin

/-- **Absolute-norm index bound over `𝓞 K`**: for `I ≠ ⊥`,
`(principalCongruenceGL n I).index ≤ Ideal.absNorm I ^ (n ^ 2)`. -/
theorem index_principalCongruenceGL_ringOfIntegers_le_absNorm_pow (n : ℕ) {K : Type*} [Field K]
    [NumberField K] {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    (principalCongruenceGL n I).index ≤ Ideal.absNorm I ^ (n ^ 2) := by
  rw [Ideal.absNorm_of_ne_bot hI]
  exact index_principalCongruenceGL_ringOfIntegers_le n hI

end IntegersAndNumberFields

end ArithmeticFiniteIndex

/-! ### 7. Classical arithmetic witnesses and hypothesis-sharpness counterexamples -/

section ClassicalWitnessesAndSharpness

private lemma gl_fin_one_int_eq_one_or_neg_one (g : GL (Fin 1) ℤ) : g = 1 ∨ g = -1 := by
  have hdet : g.det = 1 ∨ g.det = -1 := Int.units_eq_one_or g.det
  have hval : (g.det : ℤ) = (g : Matrix (Fin 1) (Fin 1) ℤ) 0 0 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one]
  rcases hdet with h1 | hneg1
  · left
    rw [Matrix.GeneralLinearGroup.ext_iff]
    intro i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, ← hval, h1, Units.val_one]
    rfl
  · right
    rw [Matrix.GeneralLinearGroup.ext_iff]
    intro i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, ← hval, hneg1, Units.val_neg, Units.val_one]
    rfl

/-- On `GL_1(ℤ) ≅ {±1}`, `principalCongruenceGL 1 (Ideal.span {(2 : ℤ)}) = ⊤`. -/
theorem principalCongruenceGL_one_int_span_two_eq_top :
    principalCongruenceGL 1 (Ideal.span {(2 : ℤ)}) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  rcases gl_fin_one_int_eq_one_or_neg_one g with rfl | rfl
  · exact Subgroup.one_mem _
  · rw [mem_principalCongruenceGL_iff]
    intro i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Ideal.mem_span_singleton]
    exact ⟨-1, by decide⟩

/-- `principalCongruenceGL 1 (Ideal.span {(2 : ℤ)})` has index `1` in `GL_1(ℤ)`. -/
theorem index_principalCongruenceGL_one_int_span_two :
    (principalCongruenceGL 1 (Ideal.span {(2 : ℤ)})).index = 1 := by
  rw [principalCongruenceGL_one_int_span_two_eq_top, Subgroup.index_top]

/-- For `N ≥ 3`, `principalCongruenceGL 1 (Ideal.span {(N : ℤ)}) = ⊥` (torsion-free in rank `1`). -/
theorem principalCongruenceGL_one_int_span_eq_bot_of_three_le {N : ℤ} (hN : 3 ≤ N) :
    principalCongruenceGL 1 (Ideal.span {(N : ℤ)}) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rcases gl_fin_one_int_eq_one_or_neg_one g with rfl | rfl
  · exact Subgroup.mem_bot.mpr rfl
  · exfalso
    have hmem := (mem_principalCongruenceGL_iff.mp hg) 0 0
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨k, hk⟩
    have hval : ((-1 : GL (Fin 1) ℤ) : Matrix (Fin 1) (Fin 1) ℤ) 0 0 -
        (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 0 = -2 := by decide
    rw [hval] at hk
    rcases lt_trichotomy k 0 with hkneg | rfl | hkpos
    · have hle : N * k ≤ N * (-1) := by nlinarith
      omega
    · omega
    · have hge : N * 1 ≤ N * k := by nlinarith
      omega

/-- For `N ≥ 3`, `principalCongruenceGL 1 (Ideal.span {(N : ℤ)})` has index `2` in `GL_1(ℤ)`. -/
theorem index_principalCongruenceGL_one_int_span_of_three_le {N : ℤ} (hN : 3 ≤ N) :
    (principalCongruenceGL 1 (Ideal.span {(N : ℤ)})).index = 2 := by
  rw [principalCongruenceGL_one_int_span_eq_bot_of_three_le hN, Subgroup.index_bot]
  let e : Fin 2 ≃ GL (Fin 1) ℤ :=
    { toFun := fun b ↦ if b = 0 then 1 else -1
      invFun := fun g ↦ if g = 1 then 0 else 1
      left_inv := fun b ↦ by
        fin_cases b
        · decide
        · decide
      right_inv := fun g ↦ by
        rcases gl_fin_one_int_eq_one_or_neg_one g with rfl | rfl
        · decide
        · decide }
  rw [← Nat.card_congr e]
  exact Nat.card_fin 2

private def sl2ZMod2Transvection01 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) :=
  Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) (1 : ZMod 2)

private def sl2ZMod2Transvection10 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) :=
  Matrix.SpecialLinearGroup.transvection (by decide : (1 : Fin 2) ≠ 0) (1 : ZMod 2)

private lemma mem_six_words_sl2_zmod2 (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) :
    g = 1 ∨ g = sl2ZMod2Transvection01 ∨ g = sl2ZMod2Transvection10 ∨
      g = sl2ZMod2Transvection01 * sl2ZMod2Transvection10 ∨
      g = sl2ZMod2Transvection10 * sl2ZMod2Transvection01 ∨
      g = sl2ZMod2Transvection01 * sl2ZMod2Transvection10 * sl2ZMod2Transvection01 := by
  revert g
  decide

/-- **`SL_2(ℤ/2ℤ)` is generated by the elementary transvections `1 + E_{01}` and `1 + E_{10}`**. -/
theorem sl2ZMod2_closure_transvections_eq_top :
    Subgroup.closure
      ({Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) (1 : ZMod 2),
        Matrix.SpecialLinearGroup.transvection (by decide : (1 : Fin 2) ≠ 0) (1 : ZMod 2)} :
        Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2))) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  have hs01 : sl2ZMod2Transvection01 ∈ Subgroup.closure
      ({Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) (1 : ZMod 2),
        Matrix.SpecialLinearGroup.transvection (by decide : (1 : Fin 2) ≠ 0) (1 : ZMod 2)} :
        Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2))) :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hs10 : sl2ZMod2Transvection10 ∈ Subgroup.closure
      ({Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) (1 : ZMod 2),
        Matrix.SpecialLinearGroup.transvection (by decide : (1 : Fin 2) ≠ 0) (1 : ZMod 2)} :
        Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2))) :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rcases mem_six_words_sl2_zmod2 g with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Subgroup.one_mem _
  · exact hs01
  · exact hs10
  · exact Subgroup.mul_mem _ hs01 hs10
  · exact Subgroup.mul_mem _ hs10 hs01
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hs01 hs10) hs01

/-- **`SL_2(ℤ/2ℤ)` has order `6`**. -/
theorem card_specialLinearGroup_fin_two_zmod_two :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) = 6 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- Because `(ZMod 2)ˣ` is trivial, `SL_2(ℤ/2ℤ) ≃* GL_2(ℤ/2ℤ)`. -/
noncomputable def sl2ZMod2EquivGL2ZMod2 :
    Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) ≃* GL (Fin 2) (ZMod 2) :=
  MulEquiv.ofBijective Matrix.SpecialLinearGroup.toGL ⟨Matrix.SpecialLinearGroup.toGL_injective, by
    intro g
    have hu : g.det = 1 := Subsingleton.elim g.det 1
    have hdet : (g : Matrix (Fin 2) (Fin 2) (ZMod 2)).det = 1 := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply, hu, Units.val_one]
    refine ⟨⟨(g : Matrix (Fin 2) (Fin 2) (ZMod 2)), hdet⟩, ?_⟩
    ext i j
    rfl⟩

/-- **`GL_2(ℤ/2ℤ)` has order `6`**. -/
theorem card_generalLinearGroup_fin_two_zmod_two :
    Nat.card (GL (Fin 2) (ZMod 2)) = 6 := by
  rw [← Nat.card_congr sl2ZMod2EquivGL2ZMod2.toEquiv]
  exact card_specialLinearGroup_fin_two_zmod_two

/-- **Classical level-`2` index on `SL_2(ℤ)`**:
`(principalCongruenceSL 2 (Ideal.span {(2 : ℤ)})).index = 6`. -/
theorem index_principalCongruenceSL_two_int_span_two :
    (principalCongruenceSL 2 (Ideal.span {(2 : ℤ)})).index = 6 := by
  rw [principalCongruenceSL_def, Subgroup.index_ker]
  let eRing : ℤ ⧸ Ideal.span {(2 : ℤ)} ≃+* ZMod 2 := Int.quotientSpanEquivZMod 2
  let eSL : Matrix.SpecialLinearGroup (Fin 2) (ℤ ⧸ Ideal.span {(2 : ℤ)}) ≃*
      Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) :=
    { toFun := Matrix.SpecialLinearGroup.map (eRing : ℤ ⧸ Ideal.span {(2 : ℤ)} →+* ZMod 2)
      invFun := Matrix.SpecialLinearGroup.map (eRing.symm : ZMod 2 →+* ℤ ⧸ Ideal.span {(2 : ℤ)})
      left_inv := fun g ↦ by
        ext i j
        simp
      right_inv := fun g ↦ by
        ext i j
        simp
      map_mul' := map_mul _ }
  have hsurj : Function.Surjective
      (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)})) :
        Matrix.SpecialLinearGroup (Fin 2) ℤ →*
          Matrix.SpecialLinearGroup (Fin 2) (ℤ ⧸ Ideal.span {(2 : ℤ)})) := by
    intro y
    obtain ⟨g, hg⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := 2) (eSL y)
    refine ⟨g, eSL.injective ?_⟩
    apply Subtype.ext
    ext i j
    have hgj := congrFun (congrFun (congrArg Subtype.val hg) i) j
    have hcomp := RingHom.congr_fun (Int.quotientSpanEquivZMod_comp_Quotient_mk 2) (g.1 i j)
    simpa [eSL, Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply] using hcomp.trans hgj
  rw [MonoidHom.range_eq_top_of_surjective _ hsurj, Subgroup.card_top,
    Nat.card_congr eSL.toEquiv, card_specialLinearGroup_fin_two_zmod_two]

/-- **Classical level-`2` index on `GL_2(ℤ)`**:
`(principalCongruenceGL 2 (Ideal.span {(2 : ℤ)})).index = 6`. -/
theorem index_principalCongruenceGL_two_int_span_two :
    (principalCongruenceGL 2 (Ideal.span {(2 : ℤ)})).index = 6 := by
  let eGL := Matrix.GeneralLinearGroup.mapEquiv (Fin 2) (Int.quotientSpanEquivZMod 2)
  have hcardGL : Nat.card (GL (Fin 2) (ℤ ⧸ Ideal.span {(2 : ℤ)})) = 6 := by
    rw [Nat.card_congr eGL.toEquiv]
    exact card_generalLinearGroup_fin_two_zmod_two
  have hdvd_up := index_principalCongruenceGL_dvd_card 2 (Ideal.span {(2 : ℤ)})
  rw [hcardGL] at hdvd_up
  have hdvd_low := index_principalCongruenceSL_dvd_index_principalCongruenceGL 2
    (Ideal.span {(2 : ℤ)})
  rw [index_principalCongruenceSL_two_int_span_two] at hdvd_low
  exact Nat.dvd_antisymm hdvd_up hdvd_low

/-- Infinite family of upper-triangular integer shear matrices `1 + k E_{01} ∈ GL_2(ℤ)`. -/
def upperShearGL2 (k : ℤ) : GL (Fin 2) ℤ :=
  TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) k

/-- Underlying `2 × 2` matrix of `upperShearGL2 k` is `1 + k • E_{01}`. -/
@[scoped simp]
theorem coe_upperShearGL2 (k : ℤ) :
    (upperShearGL2 k : Matrix (Fin 2) (Fin 2) ℤ) =
      1 + k • Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ) := by
  ext i j
  rw [upperShearGL2, TauCeti.coe_transvectionUnit_eq_one_add_single]
  simp [Matrix.single_apply]

/-- The shear family `k ↦ upperShearGL2 k` is injective on `ℤ`. -/
theorem upperShearGL2_injective : Function.Injective upperShearGL2 :=
  TauCeti.transvectionUnit_injective (by decide : (0 : Fin 2) ≠ 1)

/-- **Sharpness of `I ≠ ⊥` on `GL_2(ℤ)`**: `principalCongruenceGL 2 ⊥` has infinite index. -/
theorem not_finiteIndex_principalCongruenceGL_two_int_bot :
    ¬ (principalCongruenceGL 2 (⊥ : Ideal ℤ)).FiniteIndex := by
  rw [principalCongruenceGL_bot, Subgroup.finiteIndex_bot_iff]
  intro hfin
  have hinf : Infinite (GL (Fin 2) ℤ) := Infinite.of_injective upperShearGL2 upperShearGL2_injective
  exact @not_finite (GL (Fin 2) ℤ) hinf hfin

/-- **Sharpness of `I ≠ ⊥` on `SL_2(ℤ)`**: `principalCongruenceSL 2 ⊥` has infinite index. -/
theorem not_finiteIndex_principalCongruenceSL_two_int_bot :
    ¬ (principalCongruenceSL 2 (⊥ : Ideal ℤ)).FiniteIndex := by
  rw [principalCongruenceSL_bot, Subgroup.finiteIndex_bot_iff]
  intro hfin
  let shearSL : ℤ → Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    fun k ↦ Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) k
  have hinj : Function.Injective shearSL := by
    intro k m hkm
    apply upperShearGL2_injective
    calc
      upperShearGL2 k = Matrix.SpecialLinearGroup.toGL (shearSL k) :=
        (TauCeti.toGL_transvection_eq_transvectionUnit _ k).symm
      _ = Matrix.SpecialLinearGroup.toGL (shearSL m) := congrArg _ hkm
      _ = upperShearGL2 m := TauCeti.toGL_transvection_eq_transvectionUnit _ m
  have hinf : Infinite (Matrix.SpecialLinearGroup (Fin 2) ℤ) := Infinite.of_injective shearSL hinj
  exact @not_finite (Matrix.SpecialLinearGroup (Fin 2) ℤ) hinf hfin

/-- Concrete level-`2` upper transvection `1 + 2 E_{01}` in `GL_2(ℤ)`. -/
def levelTwoUpperTransvection : GL (Fin 2) ℤ :=
  TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) (2 : ℤ)

/-- Concrete level-`2` lower transvection `1 + 2 E_{10}` in `GL_2(ℤ)`. -/
def levelTwoLowerTransvection : GL (Fin 2) ℤ :=
  TauCeti.transvectionUnit (by decide : (1 : Fin 2) ≠ 0) (2 : ℤ)

/-- `levelTwoUpperTransvection` belongs to `principalCongruenceGL 2 (Ideal.span {(2 : ℤ)})`. -/
theorem levelTwoUpperTransvection_mem :
    levelTwoUpperTransvection ∈ principalCongruenceGL 2 (Ideal.span {(2 : ℤ)}) := by
  rw [levelTwoUpperTransvection, transvectionUnit_mem_principalCongruenceGL_iff,
    Ideal.mem_span_singleton]

/-- `levelTwoLowerTransvection` belongs to `principalCongruenceGL 2 (Ideal.span {(2 : ℤ)})`. -/
theorem levelTwoLowerTransvection_mem :
    levelTwoLowerTransvection ∈ principalCongruenceGL 2 (Ideal.span {(2 : ℤ)}) := by
  rw [levelTwoLowerTransvection, transvectionUnit_mem_principalCongruenceGL_iff,
    Ideal.mem_span_singleton]

private lemma coe_commutatorElement_levelTwoTransvections :
    ((⁅levelTwoUpperTransvection, levelTwoLowerTransvection⁆ : GL (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) =
      (1 + Matrix.single 0 1 (2 : ℤ)) * (1 + Matrix.single 1 0 (2 : ℤ)) *
        (1 + Matrix.single 0 1 (-2 : ℤ)) * (1 + Matrix.single 1 0 (-2 : ℤ)) := by
  rw [commutatorElement_def, levelTwoUpperTransvection, levelTwoLowerTransvection,
    TauCeti.transvectionUnit_inv, TauCeti.transvectionUnit_inv]
  simp only [Units.val_mul, TauCeti.coe_transvectionUnit_eq_one_add_single]

private lemma commutatorElement_levelTwoTransvections_ne_one :
    ⁅levelTwoUpperTransvection, levelTwoLowerTransvection⁆ ≠ 1 := by
  intro h1
  have h00 : ((⁅levelTwoUpperTransvection, levelTwoLowerTransvection⁆ : GL (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) 0 0 =
      ((1 : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 :=
    congrArg (fun g : GL (Fin 2) ℤ ↦ (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h1
  have hval : ((⁅levelTwoUpperTransvection, levelTwoLowerTransvection⁆ : GL (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 21 := by
    rw [coe_commutatorElement_levelTwoTransvections]
    decide
  rw [hval, Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply_eq] at h00
  omega

/-- The elementary level-`2` transvections `1 + 2 E_{01}` and `1 + 2 E_{10}` do not commute. -/
theorem not_commute_levelTwoTransvections :
    ¬ Commute levelTwoUpperTransvection levelTwoLowerTransvection := by
  intro hcomm
  apply commutatorElement_levelTwoTransvections_ne_one
  rw [commutatorElement_def, hcomm.eq, mul_inv_cancel_right, mul_inv_cancel]

/-- **Non-commutativity of `principalCongruenceGL 2 (Ideal.span {(2 : ℤ)})`**:
`⁅Γ_2(2), Γ_2(2)⁆ ≠ ⊥`. -/
theorem commutator_principalCongruenceGL_two_int_span_two_ne_bot :
    ⁅principalCongruenceGL 2 (Ideal.span {(2 : ℤ)}),
      principalCongruenceGL 2 (Ideal.span {(2 : ℤ)})⁆ ≠ ⊥ := by
  intro hbot
  have hmem : ⁅levelTwoUpperTransvection, levelTwoLowerTransvection⁆ ∈
      ⁅principalCongruenceGL 2 (Ideal.span {(2 : ℤ)}),
        principalCongruenceGL 2 (Ideal.span {(2 : ℤ)})⁆ :=
    Subgroup.commutator_mem_commutator levelTwoUpperTransvection_mem levelTwoLowerTransvection_mem
  rw [hbot, Subgroup.mem_bot] at hmem
  exact commutatorElement_levelTwoTransvections_ne_one hmem

/-- `⁅1 + 2 E_{01}, 1 + 2 E_{10}⁆` lands in `principalCongruenceGL 2 (Ideal.span {(4 : ℤ)})`. -/
theorem commutatorElement_levelTwoTransvections_mem_span_four :
    ⁅levelTwoUpperTransvection, levelTwoLowerTransvection⁆ ∈
      principalCongruenceGL 2 (Ideal.span {(4 : ℤ)}) := by
  have hspan : Ideal.span {(2 : ℤ)} * Ideal.span {(2 : ℤ)} = Ideal.span {(4 : ℤ)} := by
    rw [Ideal.span_singleton_mul_span_singleton]
    norm_num
  rw [← hspan]
  exact commutatorElement_mem_principalCongruenceGL_mul
    levelTwoUpperTransvection_mem levelTwoLowerTransvection_mem

/-- **Sharpness of the `I * J` commutator level**: `⁅1 + 2 E_{01}, 1 + 2 E_{10}⁆` does NOT lie in
`principalCongruenceGL 2 (Ideal.span {(8 : ℤ)})`. -/
theorem commutatorElement_levelTwoTransvections_notMem_span_eight :
    ⁅levelTwoUpperTransvection, levelTwoLowerTransvection⁆ ∉
      principalCongruenceGL 2 (Ideal.span {(8 : ℤ)}) := by
  intro hmem
  have h11 := (mem_principalCongruenceGL_iff.mp hmem) 1 1
  have hval : ((⁅levelTwoUpperTransvection, levelTwoLowerTransvection⁆ : GL (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) 1 1 = -3 := by
    rw [coe_commutatorElement_levelTwoTransvections]
    decide
  rw [hval, Matrix.one_apply_eq, Ideal.mem_span_singleton] at h11
  rcases h11 with ⟨k, hk⟩
  omega

/-- Subgroup-level sharpness: `¬ (⁅Γ_2(2), Γ_2(2)⁆ ≤ Γ_2(8))`. -/
theorem not_commutator_principalCongruenceGL_two_int_span_two_le_span_eight :
    ¬ (⁅principalCongruenceGL 2 (Ideal.span {(2 : ℤ)}),
        principalCongruenceGL 2 (Ideal.span {(2 : ℤ)})⁆ ≤
      principalCongruenceGL 2 (Ideal.span {(8 : ℤ)})) := by
  intro hle
  exact commutatorElement_levelTwoTransvections_notMem_span_eight
    (hle (Subgroup.commutator_mem_commutator
      levelTwoUpperTransvection_mem levelTwoLowerTransvection_mem))

end ClassicalWitnessesAndSharpness

end PaperLib.Algebra.KTheory.PrincipalCongruence
