module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The Mirabolic Subgroup, Semidirect Decomposition, and Orbit Theory

Algebraic, group-theoretic, and finite-field foundations of the mirabolic subgroup
$P_{n+1}(R) \le \mathrm{GL}_{n+1}(R)$ following Jacquet and Shalika (1981) and Bump (1997),
Chapter 3, Section 3.1:
* **Mirabolic and upper-unipotent matrices and subgroups**: `IsMirabolicMatrix`,
  `IsUpperUnipotent`, `mirabolicSubgroup`, `upperUnipotentSubgroup`, closure under identity,
  multiplication, powers, ring homomorphisms, and unit inversion, and the subgroup inclusion
  `upperUnipotent_le_mirabolic`;
* **Levi--unipotent block structure and determinant factorization**: `leviBlock`, `mirabolicCol`,
  `mirabolicBlockMatrix`, the block multiplication laws `leviBlock_mul_of_isMirabolicMatrix` and
  `mirabolicCol_mul_of_isMirabolicMatrix`, cofactor determinant factorization
  `det_of_isMirabolicMatrix`, and the semidirect decomposition `leviEmbed`, `leviProj`,
  `unipotentRadEmbed`, `unipotentRadical`, conjugation covariance
  `leviEmbed_mul_unipotentRadEmbed_mul_inv`, and `mirabolicEquivProd`;
* **Vector action, transitive nonzero orbit over fields, and finite-field counting**:
  stabilizer characterization `mem_mirabolicSubgroup_iff_vecMul_single_last` and
  `stabilizer_single_last_eq_mirabolicSubgroup`, constructive transitive orbit over fields
  `exists_vecMul_single_last_eq` and `quotientMirabolicEquivNonzeroVec`, finite-ring cardinality
  `card_mirabolicSubgroup`, finite-field index `index_mirabolicSubgroup`, concrete arithmetic
  producers over $\mathbb{Z}$, $\mathbb{Q}$, and $\mathbb{Z}/5\mathbb{Z}$, and the
  lower-transvection sharpness counterexample in $\mathrm{SL}_2(\mathbb{Z})$.

## Main declarations

- `Automorphic.MirabolicSubgroup.IsMirabolicMatrix`, `IsUpperUnipotent`, `mirabolicSubgroup`,
  `upperUnipotentSubgroup`, `upperUnipotent_le_mirabolic`
- `Automorphic.MirabolicSubgroup.leviBlock`, `mirabolicCol`, `mirabolicBlockMatrix`,
  `leviBlock_mul_of_isMirabolicMatrix`, `mirabolicCol_mul_of_isMirabolicMatrix`,
  `det_of_isMirabolicMatrix`
- `Automorphic.MirabolicSubgroup.leviEmbed`, `leviProj`, `unipotentRadEmbed`, `unipotentRadical`,
  `range_unipotentRadEmbed_eq_ker_leviProj`, `leviEmbed_mul_unipotentRadEmbed_mul_inv`,
  `mirabolicEquivProd`
- `Automorphic.MirabolicSubgroup.mem_mirabolicSubgroup_iff_vecMul_single_last`,
  `stabilizer_single_last_eq_mirabolicSubgroup`, `lastRowShearGL`, `rowTargetGL`,
  `exists_vecMul_single_last_eq`, `quotientMirabolicEquivNonzeroVec`
- `Automorphic.MirabolicSubgroup.card_mirabolicSubgroup`, `natCard_mirabolicSubgroup`,
  `index_mirabolicSubgroup`, `card_generalLinearGroup_eq_mul_mirabolicSubgroup`
- `Automorphic.MirabolicSubgroup.intMirabolicShear`, `intMirabolicSignLevi`,
  `ratRankThreeMirabolic`, `zmodFiveMirabolic`, `intLowerTransvectionSL`,
  `intLowerTransvectionGL_not_mem_mirabolicSubgroup`
-/

@[expose] public section

open scoped Matrix

namespace Automorphic.MirabolicSubgroup

/-! ### Mirabolic and upper-unipotent matrices and subgroups -/
/-- An `(n + 1) × (n + 1)` matrix `M` over `R` is *mirabolic* if its bottom row `Fin.last n`
equals the bottom standard basis vector `e_{n+1} = (0, ..., 0, 1)`. -/
def IsMirabolicMatrix (n : ℕ) {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Prop :=
  ∀ j : Fin (n + 1), M (Fin.last n) j = if j = Fin.last n then 1 else 0

/-- Definitional unfolding of `IsMirabolicMatrix`. -/
theorem isMirabolicMatrix_def (n : ℕ) {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    IsMirabolicMatrix n M =
      (∀ j : Fin (n + 1), M (Fin.last n) j = if j = Fin.last n then 1 else 0) := rfl

/-- Entrywise characterization of `IsMirabolicMatrix`. -/
theorem isMirabolicMatrix_iff {n : ℕ} {R : Type*} [Zero R] [One R]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} :
    IsMirabolicMatrix n M ↔
      ∀ j : Fin (n + 1), M (Fin.last n) j = if j = Fin.last n then 1 else 0 := Iff.rfl

/-- The bottom-right corner entry `(Fin.last n, Fin.last n)` of a mirabolic matrix is `1`. -/
theorem IsMirabolicMatrix.apply_last {n : ℕ} {R : Type*} [Zero R] [One R]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : IsMirabolicMatrix n M) :
    M (Fin.last n) (Fin.last n) = 1 := by
  simpa using hM (Fin.last n)

/-- Every off-corner bottom-row entry `(Fin.last n, j)` (`j ≠ Fin.last n`) of a mirabolic matrix
is `0`. -/
theorem IsMirabolicMatrix.apply_last_of_ne {n : ℕ} {R : Type*} [Zero R] [One R]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : IsMirabolicMatrix n M)
    {j : Fin (n + 1)} (hj : j ≠ Fin.last n) :
    M (Fin.last n) j = 0 := by
  simpa [hj] using hM j

/-- Every bottom-row entry in column `j.castSucc` (`j : Fin n`) of a mirabolic matrix is `0`. -/
theorem IsMirabolicMatrix.apply_castSucc {n : ℕ} {R : Type*} [Zero R] [One R]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : IsMirabolicMatrix n M) (j : Fin n) :
    M (Fin.last n) j.castSucc = 0 :=
  hM.apply_last_of_ne (Fin.castSucc_ne_last j)

/-- Two-part characterization of `IsMirabolicMatrix` via vanishing on `Fin.castSucc` columns and
unit bottom-right corner. -/
theorem isMirabolicMatrix_iff_castSucc_and_last {n : ℕ} {R : Type*} [Zero R] [One R]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} :
    IsMirabolicMatrix n M ↔
      (∀ j : Fin n, M (Fin.last n) j.castSucc = 0) ∧ M (Fin.last n) (Fin.last n) = 1 := by
  refine ⟨fun hM ↦ ⟨hM.apply_castSucc, hM.apply_last⟩, fun ⟨hcast, hlast⟩ j ↦ ?_⟩
  refine Fin.lastCases (by simpa using hlast) (fun k ↦ ?_) j
  simpa [Fin.castSucc_ne_last k] using hcast k

/-- The identity matrix `1` is mirabolic. -/
@[scoped simp] theorem isMirabolicMatrix_one (n : ℕ) (R : Type*) [Zero R] [One R] :
    IsMirabolicMatrix n (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
  intro j
  rw [Matrix.one_apply]
  by_cases hj : j = Fin.last n
  · subst hj
    simp
  · have hne : Fin.last n ≠ j := Ne.symm hj
    simp [hj, hne]

/-- The product of two mirabolic matrices is mirabolic. -/
theorem IsMirabolicMatrix.mul {n : ℕ} {R : Type*} [NonAssocSemiring R]
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hA : IsMirabolicMatrix n A) (hB : IsMirabolicMatrix n B) :
    IsMirabolicMatrix n (A * B) := by
  intro j
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)]
  · rw [hA.apply_last, one_mul, hB j]
  · intro k _ hk
    rw [hA.apply_last_of_ne hk, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ (Fin.last n)))

/-- Nonnegative natural powers of a mirabolic matrix are mirabolic. -/
theorem IsMirabolicMatrix.pow {n : ℕ} {R : Type*} [Semiring R]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : IsMirabolicMatrix n M) (m : ℕ) :
    IsMirabolicMatrix n (M ^ m) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hM

/-- Ring homomorphisms preserve `IsMirabolicMatrix` via `RingHom.mapMatrix`. -/
theorem IsMirabolicMatrix.mapMatrix {n : ℕ} {R S : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] (f : R →+* S)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : IsMirabolicMatrix n M) :
    IsMirabolicMatrix n (f.mapMatrix M) := by
  intro j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, hM j]
  by_cases hj : j = Fin.last n
  · simp [hj]
  · simp [hj]

/-- Right inverse transfer: if `A * B = 1` and `A` is mirabolic, then `B` is mirabolic. -/
theorem IsMirabolicMatrix.of_mul_eq_one {n : ℕ} {R : Type*} [NonAssocSemiring R]
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hA : IsMirabolicMatrix n A) (hAB : A * B = 1) :
    IsMirabolicMatrix n B := by
  intro j
  have hrow : (A * B) (Fin.last n) j = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) j :=
    congrArg (fun X ↦ X (Fin.last n) j) hAB
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)] at hrow
  · rw [hA.apply_last, one_mul] at hrow
    exact hrow.trans (isMirabolicMatrix_one n R j)
  · intro k _ hk
    rw [hA.apply_last_of_ne hk, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ (Fin.last n)))

/-- Closure of `IsMirabolicMatrix` under inversion in `(Matrix (Fin (n + 1)) (Fin (n + 1)) R)ˣ`. -/
theorem IsMirabolicMatrix.units_inv {n : ℕ} {R : Type*} [Semiring R]
    {u : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ˣ} (hu : IsMirabolicMatrix n u.val) :
    IsMirabolicMatrix n (u⁻¹).val :=
  hu.of_mul_eq_one u.val_inv

/-- An `(n + 1) × (n + 1)` matrix `M` over `R` is *upper-unipotent* if it is upper-triangular with
ones along the main diagonal (`M i j = if i = j then 1 else 0` whenever `j ≤ i`). -/
def IsUpperUnipotent (n : ℕ) {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Prop :=
  ∀ i j : Fin (n + 1), j ≤ i → M i j = if i = j then 1 else 0

/-- Entrywise characterization of `IsUpperUnipotent`. -/
theorem isUpperUnipotent_iff {n : ℕ} {R : Type*} [Zero R] [One R]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} :
    IsUpperUnipotent n M ↔
      ∀ i j : Fin (n + 1), j ≤ i → M i j = if i = j then 1 else 0 := Iff.rfl

/-- Diagonal entries of an upper-unipotent matrix equal `1`. -/
theorem IsUpperUnipotent.diag_eq_one {n : ℕ} {R : Type*} [Zero R] [One R]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : IsUpperUnipotent n M)
    (i : Fin (n + 1)) : M i i = 1 := by
  simpa using hM i i (le_refl i)

/-- Strictly lower-triangular entries (`j < i`) of an upper-unipotent matrix equal `0`. -/
theorem IsUpperUnipotent.eq_zero_of_lt {n : ℕ} {R : Type*} [Zero R] [One R]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : IsUpperUnipotent n M)
    {i j : Fin (n + 1)} (hij : j < i) : M i j = 0 := by
  have hne : i ≠ j := ne_of_gt hij
  simpa [hne] using hM i j (le_of_lt hij)

/-- Every upper-unipotent matrix is mirabolic. -/
theorem IsUpperUnipotent.isMirabolicMatrix {n : ℕ} {R : Type*} [Zero R] [One R]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : IsUpperUnipotent n M) :
    IsMirabolicMatrix n M := by
  intro j
  rw [hM (Fin.last n) j (Fin.le_last j)]
  by_cases hj : j = Fin.last n
  · subst hj
    simp
  · have hne : Fin.last n ≠ j := Ne.symm hj
    simp [hj, hne]

/-- The identity matrix `1` is upper-unipotent. -/
@[scoped simp] theorem isUpperUnipotent_one (n : ℕ) (R : Type*) [Zero R] [One R] :
    IsUpperUnipotent n (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
  intro i j _
  rw [Matrix.one_apply]

/-- The product of two upper-unipotent matrices is upper-unipotent. -/
theorem IsUpperUnipotent.mul {n : ℕ} {R : Type*} [NonAssocSemiring R]
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hA : IsUpperUnipotent n A) (hB : IsUpperUnipotent n B) :
    IsUpperUnipotent n (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  by_cases heq : i = j
  · subst heq
    rw [Finset.sum_eq_single i]
    · rw [hA.diag_eq_one i, hB.diag_eq_one i, mul_one]
      simp
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hA.eq_zero_of_lt hlt, zero_mul]
      · rw [hB.eq_zero_of_lt hgt, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ i))
  · have hlt : j < i := lt_of_le_of_ne hij (Ne.symm heq)
    simp only [heq, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k < i
    · rw [hA.eq_zero_of_lt hki, zero_mul]
    · rw [hB.eq_zero_of_lt (lt_of_lt_of_le hlt (le_of_not_gt hki)), mul_zero]

/-- Nonnegative natural powers of an upper-unipotent matrix are upper-unipotent. -/
theorem IsUpperUnipotent.pow {n : ℕ} {R : Type*} [Semiring R]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : IsUpperUnipotent n M) (m : ℕ) :
    IsUpperUnipotent n (M ^ m) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hM

/-- Ring homomorphisms preserve `IsUpperUnipotent` via `RingHom.mapMatrix`. -/
theorem IsUpperUnipotent.mapMatrix {n : ℕ} {R S : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] (f : R →+* S)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : IsUpperUnipotent n M) :
    IsUpperUnipotent n (f.mapMatrix M) := by
  intro i j hij
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, hM i j hij]
  by_cases heq : i = j
  · simp [heq]
  · simp [heq]

/-- Downward row induction showing that any right inverse of an upper-unipotent matrix is
upper-unipotent. -/
theorem IsUpperUnipotent.of_mul_eq_one {n : ℕ} {R : Type*} [NonAssocSemiring R]
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hA : IsUpperUnipotent n A) (hAB : A * B = 1) :
    IsUpperUnipotent n B := by
  have haux : ∀ d : ℕ, ∀ i j : Fin (n + 1), n - i.1 ≤ d → j ≤ i →
      B i j = if i = j then 1 else 0 := by
    intro d
    induction d with
    | zero =>
      intro i j hd _
      have hi : i = Fin.last n := by
        ext
        change i.1 = n
        omega
      subst hi
      refine (hA.isMirabolicMatrix.of_mul_eq_one hAB j).trans ?_
      by_cases hj : j = Fin.last n
      · subst hj
        simp
      · have hne : Fin.last n ≠ j := Ne.symm hj
        simp [hj, hne]
    | succ d ih =>
      intro i j hd hij
      by_cases htop : n - i.1 ≤ d
      · exact ih i j htop hij
      · have hrow : (A * B) i j = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j :=
          congrArg (fun X ↦ X i j) hAB
        rw [Matrix.mul_apply, Finset.sum_eq_single i] at hrow
        · rw [hA.diag_eq_one i, one_mul, Matrix.one_apply] at hrow
          exact hrow
        · intro k _ hki
          rcases lt_or_gt_of_ne hki with hlt | hgt
          · rw [hA.eq_zero_of_lt hlt, zero_mul]
          · have hkd : n - k.1 ≤ d := by
              have hik : i.1 < k.1 := hgt
              omega
            have hjk : j < k := lt_of_le_of_lt hij hgt
            have hBkj : B k j = 0 := by
              have hkj_ne : k ≠ j := ne_of_gt hjk
              simpa [hkj_ne] using ih k j hkd (le_of_lt hjk)
            rw [hBkj, mul_zero]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ i))
  exact fun i j hij ↦ haux (n - i.1) i j (le_refl _) hij

/-- Closure of `IsUpperUnipotent` under inversion in `(Matrix (Fin (n + 1)) (Fin (n + 1)) R)ˣ`. -/
theorem IsUpperUnipotent.units_inv {n : ℕ} {R : Type*} [Semiring R]
    {u : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ˣ} (hu : IsUpperUnipotent n u.val) :
    IsUpperUnipotent n (u⁻¹).val :=
  hu.of_mul_eq_one u.val_inv

/-- The *mirabolic subgroup* `P_{n+1}(R) ≤ GL_{n+1}(R)` of invertible `(n + 1) × (n + 1)` matrices
with bottom row `e_{n+1} = (0, ..., 0, 1)`. -/
def mirabolicSubgroup (n : ℕ) (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin (n + 1)) R) where
  carrier := {g | IsMirabolicMatrix n g.val}
  mul_mem' ha hb := ha.mul hb
  one_mem' := isMirabolicMatrix_one n R
  inv_mem' ha := ha.units_inv

/-- Membership in `mirabolicSubgroup n R` reduces to `IsMirabolicMatrix n g.val`. -/
@[scoped simp] theorem mem_mirabolicSubgroup_iff {n : ℕ} {R : Type*} [CommRing R]
    {g : Matrix.GeneralLinearGroup (Fin (n + 1)) R} :
    g ∈ mirabolicSubgroup n R ↔ IsMirabolicMatrix n g.val := Iff.rfl

/-- Functoriality of `mirabolicSubgroup` under ring homomorphisms `f : R →+* S`. -/
theorem map_mirabolicSubgroup_le {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (mirabolicSubgroup n R).map (Matrix.GeneralLinearGroup.map f) ≤ mirabolicSubgroup n S := by
  rintro _ ⟨g, hg, rfl⟩
  exact hg.mapMatrix f

/-- The *upper-unipotent subgroup* `N_{n+1}(R) ≤ GL_{n+1}(R)` of invertible upper-triangular
matrices with unit diagonal. -/
def upperUnipotentSubgroup (n : ℕ) (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin (n + 1)) R) where
  carrier := {g | IsUpperUnipotent n g.val}
  mul_mem' ha hb := ha.mul hb
  one_mem' := isUpperUnipotent_one n R
  inv_mem' ha := ha.units_inv

/-- Membership in `upperUnipotentSubgroup n R` reduces to `IsUpperUnipotent n g.val`. -/
@[scoped simp] theorem mem_upperUnipotentSubgroup_iff {n : ℕ} {R : Type*} [CommRing R]
    {g : Matrix.GeneralLinearGroup (Fin (n + 1)) R} :
    g ∈ upperUnipotentSubgroup n R ↔ IsUpperUnipotent n g.val := Iff.rfl

/-- The upper-unipotent subgroup `N_{n+1}(R)` is contained in the mirabolic subgroup
`P_{n+1}(R)`. -/
theorem upperUnipotent_le_mirabolic (n : ℕ) (R : Type*) [CommRing R] :
    upperUnipotentSubgroup n R ≤ mirabolicSubgroup n R :=
  fun _ hg ↦ hg.isMirabolicMatrix

/-! ### Levi block, mirabolic column, block multiplication, and determinant factorization -/
/-- Top-left `n × n` Levi block `L(M)_{i,j} = M_{i.castSucc, j.castSucc}` of an
`(n + 1) × (n + 1)` matrix `M`. -/
def leviBlock {n : ℕ} {R : Type*}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Matrix (Fin n) (Fin n) R :=
  fun i j ↦ M i.castSucc j.castSucc

/-- Entrywise evaluation of `leviBlock`. -/
@[scoped simp] theorem leviBlock_apply {n : ℕ} {R : Type*}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j : Fin n) :
    leviBlock M i j = M i.castSucc j.castSucc := rfl

/-- The Levi block of the `(n + 1) × (n + 1)` identity matrix is the `n × n` identity matrix. -/
@[scoped simp] theorem leviBlock_one (n : ℕ) (R : Type*) [Zero R] [One R] :
    leviBlock (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = 1 := by
  ext i j
  simp [leviBlock, Matrix.one_apply]

/-- Upper-right mirabolic column `c(M)_i = M_{i.castSucc, Fin.last n}` of an
`(n + 1) × (n + 1)` matrix `M`. -/
def mirabolicCol {n : ℕ} {R : Type*}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Fin n → R :=
  fun i ↦ M i.castSucc (Fin.last n)

/-- Coordinate evaluation of `mirabolicCol`. -/
@[scoped simp] theorem mirabolicCol_apply {n : ℕ} {R : Type*}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i : Fin n) :
    mirabolicCol M i = M i.castSucc (Fin.last n) := rfl

/-- The mirabolic column of the identity matrix is the zero vector. -/
@[scoped simp] theorem mirabolicCol_one (n : ℕ) (R : Type*) [Zero R] [One R] :
    mirabolicCol (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = 0 := by
  ext i
  simp [mirabolicCol, Fin.castSucc_ne_last i]

/-- Partitioned `(n + 1) × (n + 1)` mirabolic block matrix `[[A, v], [0, 1]]` assembled from a
top-left block `A : Matrix (Fin n) (Fin n) R` and an upper-right column `v : Fin n → R`. -/
def mirabolicBlockMatrix {n : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of (Fin.lastCases (Fin.lastCases 1 fun _ ↦ 0)
    fun i ↦ Fin.lastCases (v i) fun j ↦ A i j)

/-- Top-left `(i.castSucc, j.castSucc)` entry of `mirabolicBlockMatrix A v`. -/
@[scoped simp] theorem mirabolicBlockMatrix_castSucc_castSucc {n : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (i j : Fin n) :
    mirabolicBlockMatrix A v i.castSucc j.castSucc = A i j := by
  simp [mirabolicBlockMatrix]

/-- Upper-right `(i.castSucc, Fin.last n)` entry of `mirabolicBlockMatrix A v`. -/
@[scoped simp] theorem mirabolicBlockMatrix_castSucc_last {n : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (i : Fin n) :
    mirabolicBlockMatrix A v i.castSucc (Fin.last n) = v i := by
  simp [mirabolicBlockMatrix]

/-- Bottom-left `(Fin.last n, j.castSucc)` entry of `mirabolicBlockMatrix A v`. -/
@[scoped simp] theorem mirabolicBlockMatrix_last_castSucc {n : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (j : Fin n) :
    mirabolicBlockMatrix A v (Fin.last n) j.castSucc = 0 := by
  simp [mirabolicBlockMatrix]

/-- Bottom-right `(Fin.last n, Fin.last n)` entry of `mirabolicBlockMatrix A v`. -/
@[scoped simp] theorem mirabolicBlockMatrix_last_last {n : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    mirabolicBlockMatrix A v (Fin.last n) (Fin.last n) = 1 := by
  simp [mirabolicBlockMatrix]

/-- Every block matrix `mirabolicBlockMatrix A v` is mirabolic. -/
@[scoped simp] theorem isMirabolicMatrix_mirabolicBlockMatrix {n : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    IsMirabolicMatrix n (mirabolicBlockMatrix A v) := by
  rw [isMirabolicMatrix_iff_castSucc_and_last]
  exact ⟨mirabolicBlockMatrix_last_castSucc A v, mirabolicBlockMatrix_last_last A v⟩

/-- Extracting `leviBlock` from `mirabolicBlockMatrix A v` recovers `A`. -/
@[scoped simp] theorem leviBlock_mirabolicBlockMatrix {n : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    leviBlock (mirabolicBlockMatrix A v) = A := by
  ext i j
  simp [leviBlock]

/-- Extracting `mirabolicCol` from `mirabolicBlockMatrix A v` recovers `v`. -/
@[scoped simp] theorem mirabolicCol_mirabolicBlockMatrix {n : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    mirabolicCol (mirabolicBlockMatrix A v) = v := by
  ext i
  simp [mirabolicCol]

/-- Every mirabolic matrix `M` equals `mirabolicBlockMatrix (leviBlock M) (mirabolicCol M)`. -/
theorem IsMirabolicMatrix.eq_mirabolicBlockMatrix {n : ℕ} {R : Type*} [Zero R] [One R]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : IsMirabolicMatrix n M) :
    mirabolicBlockMatrix (leviBlock M) (mirabolicCol M) = M := by
  ext i j
  refine Fin.lastCases ?_ ?_ i
  · refine Fin.lastCases (by simpa using hM.apply_last.symm)
      (fun k ↦ by simpa using (hM.apply_castSucc k).symm) j
  · intro r
    refine Fin.lastCases (by simp [mirabolicCol]) (fun k ↦ by simp [leviBlock]) j

/-- Assembling the `n × n` identity matrix and the zero column yields `1`. -/
@[scoped simp] theorem mirabolicBlockMatrix_one_zero (n : ℕ) (R : Type*) [Zero R] [One R] :
    mirabolicBlockMatrix (1 : Matrix (Fin n) (Fin n) R) (0 : Fin n → R) = 1 := by
  simpa using (isMirabolicMatrix_one n R).eq_mirabolicBlockMatrix

/-- Block multiplication law on top-left Levi blocks: if `B` is mirabolic, then
`leviBlock (A * B) = leviBlock A * leviBlock B`. -/
theorem leviBlock_mul_of_isMirabolicMatrix {n : ℕ} {R : Type*} [NonAssocSemiring R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    {B : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hB : IsMirabolicMatrix n B) :
    leviBlock (A * B) = leviBlock A * leviBlock B := by
  ext i j
  rw [leviBlock_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, hB.apply_castSucc j, mul_zero,
    add_zero, Matrix.mul_apply]
  rfl

/-- Block multiplication law on upper-right mirabolic columns: if `B` is mirabolic, then
`mirabolicCol (A * B) = leviBlock A *ᵥ mirabolicCol B + mirabolicCol A`. -/
theorem mirabolicCol_mul_of_isMirabolicMatrix {n : ℕ} {R : Type*} [NonAssocSemiring R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    {B : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hB : IsMirabolicMatrix n B) :
    mirabolicCol (A * B) = leviBlock A *ᵥ mirabolicCol B + mirabolicCol A := by
  ext i
  rw [mirabolicCol_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, hB.apply_last, mul_one,
    Pi.add_apply, Matrix.mulVec, dotProduct]
  rfl

/-- Semidirect block multiplication identity for `mirabolicBlockMatrix`. -/
@[scoped simp] theorem mirabolicBlockMatrix_mul {n : ℕ} {R : Type*} [NonAssocSemiring R]
    (A B : Matrix (Fin n) (Fin n) R) (u v : Fin n → R) :
    mirabolicBlockMatrix A u * mirabolicBlockMatrix B v =
      mirabolicBlockMatrix (A * B) (A *ᵥ v + u) := by
  have hAB : IsMirabolicMatrix n (mirabolicBlockMatrix A u * mirabolicBlockMatrix B v) :=
    (isMirabolicMatrix_mirabolicBlockMatrix A u).mul (isMirabolicMatrix_mirabolicBlockMatrix B v)
  have hB : IsMirabolicMatrix n (mirabolicBlockMatrix B v) :=
    isMirabolicMatrix_mirabolicBlockMatrix B v
  rw [← hAB.eq_mirabolicBlockMatrix, leviBlock_mul_of_isMirabolicMatrix _ hB,
    mirabolicCol_mul_of_isMirabolicMatrix _ hB, leviBlock_mirabolicBlockMatrix,
    leviBlock_mirabolicBlockMatrix, mirabolicCol_mirabolicBlockMatrix,
    mirabolicCol_mirabolicBlockMatrix]

/-- Cofactor expansion along row `Fin.last n` shows that the determinant of a mirabolic matrix
equals the determinant of its top-left `n × n` Levi block. -/
theorem det_of_isMirabolicMatrix {n : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : IsMirabolicMatrix n M) :
    M.det = (leviBlock M).det := by
  rw [Matrix.det_succ_row M (Fin.last n), Finset.sum_eq_single (Fin.last n)]
  · have hsign : (-1 : R) ^ ((Fin.last n : ℕ) + (Fin.last n : ℕ)) = 1 := by
      rw [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hsign, hM.apply_last, one_mul, one_mul, Fin.succAbove_last]
    rfl
  · intro j _ hj
    rw [hM.apply_last_of_ne hj, mul_zero, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ (Fin.last n)))

/-- Determinant of `mirabolicBlockMatrix A v` equals `A.det`. -/
@[scoped simp] theorem det_mirabolicBlockMatrix {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    (mirabolicBlockMatrix A v).det = A.det := by
  rw [det_of_isMirabolicMatrix (isMirabolicMatrix_mirabolicBlockMatrix A v),
    leviBlock_mirabolicBlockMatrix]

/-- A mirabolic matrix over a commutative ring is invertible if and only if its top-left Levi block
is invertible. -/
theorem isUnit_iff_isUnit_leviBlock_of_isMirabolicMatrix {n : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : IsMirabolicMatrix n M) :
    IsUnit M ↔ IsUnit (leviBlock M) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, det_of_isMirabolicMatrix hM]

/-- Every upper-unipotent matrix has determinant `1`. -/
theorem IsUpperUnipotent.det_eq_one {n : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : IsUpperUnipotent n M) :
    M.det = 1 := by
  induction n with
  | zero =>
    rw [Matrix.det_fin_one]
    exact hM.diag_eq_one 0
  | succ k ih =>
    rw [det_of_isMirabolicMatrix hM.isMirabolicMatrix]
    refine ih fun i j hij ↦ ?_
    simpa [leviBlock] using hM i.castSucc j.castSucc (Fin.castSucc_le_castSucc_iff.mpr hij)

/-! ### Mirabolic Levi--unipotent semidirect decomposition -/
/-- Block-diagonal Levi embedding `GL_n(R) →* P_{n+1}(R)` sending `g` to `[[g, 0], [0, 1]]`. -/
def leviEmbed (n : ℕ) (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin n) R →* mirabolicSubgroup n R where
  toFun g :=
    ⟨⟨mirabolicBlockMatrix g.val 0, mirabolicBlockMatrix g.inv 0,
      by
        rw [mirabolicBlockMatrix_mul, Matrix.mulVec_zero, add_zero, g.val_inv,
          mirabolicBlockMatrix_one_zero],
      by
        rw [mirabolicBlockMatrix_mul, Matrix.mulVec_zero, add_zero, g.inv_val,
          mirabolicBlockMatrix_one_zero]⟩,
      isMirabolicMatrix_mirabolicBlockMatrix g.val 0⟩
  map_one' := by
    ext i j
    exact congrFun (congrFun (mirabolicBlockMatrix_one_zero n R) i) j
  map_mul' g h := by
    ext i j
    have hmul : mirabolicBlockMatrix (g * h).val (0 : Fin n → R) =
        mirabolicBlockMatrix g.val 0 * mirabolicBlockMatrix h.val 0 := by
      rw [mirabolicBlockMatrix_mul, Matrix.mulVec_zero, add_zero]
      rfl
    exact congrFun (congrFun hmul i) j

/-- Underlying `(n + 1) × (n + 1)` matrix of `leviEmbed n R g`. -/
@[scoped simp] theorem coe_leviEmbed_val {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    ((leviEmbed n R g : Matrix.GeneralLinearGroup (Fin (n + 1)) R) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) R) = mirabolicBlockMatrix g.val 0 := rfl

/-- Top-left Levi projection `P_{n+1}(R) →* GL_n(R)` sending `p` to `leviBlock p`. -/
def leviProj (n : ℕ) (R : Type*) [CommRing R] :
    mirabolicSubgroup n R →* Matrix.GeneralLinearGroup (Fin n) R where
  toFun p :=
    ⟨leviBlock p.1.val, leviBlock p.1.inv,
      by
        have hinv : IsMirabolicMatrix n p.1.inv := p.2.units_inv
        rw [← leviBlock_mul_of_isMirabolicMatrix p.1.val hinv, p.1.val_inv, leviBlock_one],
      by
        rw [← leviBlock_mul_of_isMirabolicMatrix p.1.inv p.2, p.1.inv_val, leviBlock_one]⟩
  map_one' := by
    ext i j
    exact congrFun (congrFun (leviBlock_one n R) i) j
  map_mul' p q := by
    ext i j
    exact congrFun (congrFun (leviBlock_mul_of_isMirabolicMatrix p.1.val q.2) i) j

/-- Underlying `n × n` matrix of `leviProj n R p`. -/
@[scoped simp]
theorem coe_leviProj_val {n : ℕ} {R : Type*} [CommRing R] (p : mirabolicSubgroup n R) :
    (leviProj n R p).val = leviBlock p.1.val := rfl

/-- `leviProj` splits `leviEmbed` (`leviProj ∘ leviEmbed = id`). -/
@[scoped simp] theorem leviProj_comp_leviEmbed (n : ℕ) (R : Type*) [CommRing R] :
    (leviProj n R).comp (leviEmbed n R) = MonoidHom.id (Matrix.GeneralLinearGroup (Fin n) R) := by
  ext g i j
  simp [leviEmbed, leviProj]

/-- Pointwise splitting identity `leviProj (leviEmbed g) = g`. -/
@[scoped simp] theorem leviProj_leviEmbed {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    leviProj n R (leviEmbed n R g) = g :=
  DFunLike.congr_fun (leviProj_comp_leviEmbed n R) g

/-- `leviEmbed` is injective. -/
theorem leviEmbed_injective (n : ℕ) (R : Type*) [CommRing R] :
    Function.Injective (leviEmbed n R) :=
  Function.LeftInverse.injective (leviProj_leviEmbed (n := n) (R := R))

/-- `leviProj` is surjective. -/
theorem leviProj_surjective (n : ℕ) (R : Type*) [CommRing R] :
    Function.Surjective (leviProj n R) :=
  Function.RightInverse.surjective (leviProj_leviEmbed (n := n) (R := R))

/-- Unipotent radical column embedding `Multiplicative (Fin n → R) →* P_{n+1}(R)` sending `v` to
`[[1, v], [0, 1]]`. -/
def unipotentRadEmbed (n : ℕ) (R : Type*) [CommRing R] :
    Multiplicative (Fin n → R) →* mirabolicSubgroup n R where
  toFun v :=
    ⟨⟨mirabolicBlockMatrix 1 (Multiplicative.toAdd v),
      mirabolicBlockMatrix 1 (-Multiplicative.toAdd v),
      by
        rw [mirabolicBlockMatrix_mul, one_mul, Matrix.one_mulVec, neg_add_cancel,
          mirabolicBlockMatrix_one_zero],
      by
        rw [mirabolicBlockMatrix_mul, one_mul, Matrix.one_mulVec, add_neg_cancel,
          mirabolicBlockMatrix_one_zero]⟩,
      isMirabolicMatrix_mirabolicBlockMatrix 1 (Multiplicative.toAdd v)⟩
  map_one' := by
    ext i j
    exact congrFun (congrFun (mirabolicBlockMatrix_one_zero n R) i) j
  map_mul' u v := by
    ext i j
    have hmul :
        mirabolicBlockMatrix (1 : Matrix (Fin n) (Fin n) R) (Multiplicative.toAdd (u * v)) =
          mirabolicBlockMatrix 1 (Multiplicative.toAdd u) *
            mirabolicBlockMatrix 1 (Multiplicative.toAdd v) := by
      rw [mirabolicBlockMatrix_mul, one_mul, Matrix.one_mulVec, toAdd_mul,
        add_comm (Multiplicative.toAdd v) (Multiplicative.toAdd u)]
    exact congrFun (congrFun hmul i) j

/-- Underlying `(n + 1) × (n + 1)` matrix of `unipotentRadEmbed n R v`. -/
@[scoped simp] theorem coe_unipotentRadEmbed_val {n : ℕ} {R : Type*} [CommRing R]
    (v : Multiplicative (Fin n → R)) :
    ((unipotentRadEmbed n R v : Matrix.GeneralLinearGroup (Fin (n + 1)) R) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) R) =
      mirabolicBlockMatrix 1 (Multiplicative.toAdd v) := rfl

/-- Extracting `mirabolicCol` from `unipotentRadEmbed n R v` recovers `Multiplicative.toAdd v`. -/
@[scoped simp] theorem mirabolicCol_unipotentRadEmbed {n : ℕ} {R : Type*} [CommRing R]
    (v : Multiplicative (Fin n → R)) :
    mirabolicCol ((unipotentRadEmbed n R v : Matrix.GeneralLinearGroup (Fin (n + 1)) R).val) =
      Multiplicative.toAdd v := by
  simp

/-- `leviProj` annihilates `unipotentRadEmbed`. -/
@[scoped simp] theorem leviProj_unipotentRadEmbed {n : ℕ} {R : Type*} [CommRing R]
    (v : Multiplicative (Fin n → R)) :
    leviProj n R (unipotentRadEmbed n R v) = 1 := by
  ext i j
  simp

/-- `unipotentRadEmbed` is injective. -/
theorem unipotentRadEmbed_injective (n : ℕ) (R : Type*) [CommRing R] :
    Function.Injective (unipotentRadEmbed n R) := by
  intro u v huv
  apply Multiplicative.toAdd.injective
  simpa using congrArg (fun p : mirabolicSubgroup n R ↦ mirabolicCol p.1.val) huv

/-- Every unipotent radical element `unipotentRadEmbed n R v` belongs to
`upperUnipotentSubgroup n R`. -/
theorem unipotentRadEmbed_mem_upperUnipotentSubgroup {n : ℕ} {R : Type*} [CommRing R]
    (v : Multiplicative (Fin n → R)) :
    (unipotentRadEmbed n R v : Matrix.GeneralLinearGroup (Fin (n + 1)) R) ∈
      upperUnipotentSubgroup n R := by
  intro i j
  refine Fin.lastCases ?_ ?_ i
  · refine Fin.lastCases ?_ ?_ j
    · intro _
      simp
    · intro k _
      have hne : Fin.last n ≠ k.castSucc := (Fin.castSucc_ne_last k).symm
      simp [hne]
  · intro r
    refine Fin.lastCases ?_ ?_ j
    · intro hij
      exact False.elim (not_lt_of_ge hij (Fin.castSucc_lt_last r))
    · intro k _
      simp [Matrix.one_apply]

/-- The unipotent radical `U_n(R) := ker (leviProj n R)` inside `mirabolicSubgroup n R`. -/
def unipotentRadical (n : ℕ) (R : Type*) [CommRing R] : Subgroup (mirabolicSubgroup n R) :=
  (leviProj n R).ker

/-- Membership in `unipotentRadical n R` means trivial top-left Levi projection. -/
@[scoped simp] theorem mem_unipotentRadical_iff {n : ℕ} {R : Type*} [CommRing R]
    {p : mirabolicSubgroup n R} :
    p ∈ unipotentRadical n R ↔ leviProj n R p = 1 := Iff.rfl

/-- Normality of `unipotentRadical n R` in `mirabolicSubgroup n R`. -/
theorem unipotentRadical_normal (n : ℕ) (R : Type*) [CommRing R] :
    (unipotentRadical n R).Normal :=
  (leviProj n R).normal_ker

local instance instNormalUnipotentRadical (n : ℕ) (R : Type*) [CommRing R] :
    (unipotentRadical n R).Normal :=
  unipotentRadical_normal n R

/-- The image of `unipotentRadEmbed` equals `ker leviProj` (`= unipotentRadical`). -/
theorem range_unipotentRadEmbed_eq_ker_leviProj (n : ℕ) (R : Type*) [CommRing R] :
    (unipotentRadEmbed n R).range = (leviProj n R).ker := by
  ext p
  refine ⟨?_, fun hp ↦ ⟨Multiplicative.ofAdd (mirabolicCol p.1.val), ?_⟩⟩
  · rintro ⟨v, rfl⟩
    exact leviProj_unipotentRadEmbed v
  · ext i j
    have hL : leviBlock p.1.val = 1 := by simpa using congrArg Units.val hp
    have heq := p.2.eq_mirabolicBlockMatrix
    rw [hL] at heq
    exact congrFun (congrFun heq i) j

/-- Exact semidirect conjugation formula: conjugating `unipotentRadEmbed n R v` by
`leviEmbed n R g` acts linearly on the column `v` via `g.val *ᵥ Multiplicative.toAdd v`. -/
theorem leviEmbed_mul_unipotentRadEmbed_mul_inv {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) (v : Multiplicative (Fin n → R)) :
    leviEmbed n R g * unipotentRadEmbed n R v * (leviEmbed n R g)⁻¹ =
      unipotentRadEmbed n R (Multiplicative.ofAdd (g.val *ᵥ Multiplicative.toAdd v)) := by
  ext i j
  have hmat :
      mirabolicBlockMatrix g.val 0 * mirabolicBlockMatrix 1 (Multiplicative.toAdd v) *
          mirabolicBlockMatrix g.inv 0 =
        mirabolicBlockMatrix 1 (g.val *ᵥ Multiplicative.toAdd v) := by
    rw [mirabolicBlockMatrix_mul, mul_one, add_zero, mirabolicBlockMatrix_mul, g.val_inv,
      Matrix.mulVec_zero, zero_add]
  exact congrFun (congrFun hmat i) j

/-- Multiplying `unipotentRadEmbed n R (ofAdd v)` on the right by `leviEmbed n R g` yields the
mirabolic element with block matrix `mirabolicBlockMatrix g.val v`. -/
@[scoped simp] theorem coe_unipotentRadEmbed_mul_leviEmbed_val {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) (v : Fin n → R) :
    (((unipotentRadEmbed n R (Multiplicative.ofAdd v) * leviEmbed n R g :
      mirabolicSubgroup n R) : Matrix.GeneralLinearGroup (Fin (n + 1)) R) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) R) = mirabolicBlockMatrix g.val v := by
  rw [Subgroup.coe_mul, Units.val_mul, coe_unipotentRadEmbed_val, coe_leviEmbed_val,
    mirabolicBlockMatrix_mul, one_mul, Matrix.mulVec_zero, zero_add]
  rfl

/-- Every mirabolic group element `p` factors as
`unipotentRadEmbed (ofAdd (mirabolicCol p)) * leviEmbed (leviProj p)`. -/
theorem unipotentRadEmbed_mul_leviEmbed_self {n : ℕ} {R : Type*} [CommRing R]
    (p : mirabolicSubgroup n R) :
    unipotentRadEmbed n R (Multiplicative.ofAdd (mirabolicCol p.1.val)) *
      leviEmbed n R (leviProj n R p) = p := by
  ext i j
  have hmat := coe_unipotentRadEmbed_mul_leviEmbed_val (leviProj n R p) (mirabolicCol p.1.val)
  rw [coe_leviProj_val, p.2.eq_mirabolicBlockMatrix] at hmat
  exact congrFun (congrFun hmat i) j

/-- Explicit semidirect equivalence `P_{n+1}(R) ≃ GL_n(R) × (Fin n → R)` sending `p` to
`(leviProj p, mirabolicCol p)` with inverse `(g, v) ↦ unipotentRadEmbed (ofAdd v) * leviEmbed g`. -/
def mirabolicEquivProd (n : ℕ) (R : Type*) [CommRing R] :
    mirabolicSubgroup n R ≃ Matrix.GeneralLinearGroup (Fin n) R × (Fin n → R) where
  toFun p := (leviProj n R p, mirabolicCol p.1.val)
  invFun gv := unipotentRadEmbed n R (Multiplicative.ofAdd gv.2) * leviEmbed n R gv.1
  left_inv p := unipotentRadEmbed_mul_leviEmbed_self p
  right_inv gv := by
    rcases gv with ⟨g, v⟩
    apply Prod.ext
    · simp
    · change mirabolicCol (((unipotentRadEmbed n R (Multiplicative.ofAdd v) *
        leviEmbed n R g : mirabolicSubgroup n R) :
        Matrix.GeneralLinearGroup (Fin (n + 1)) R).val) = v
      rw [coe_unipotentRadEmbed_mul_leviEmbed_val, mirabolicCol_mirabolicBlockMatrix]

/-- Forward evaluation of `mirabolicEquivProd`. -/
@[scoped simp]
theorem mirabolicEquivProd_apply {n : ℕ} {R : Type*} [CommRing R] (p : mirabolicSubgroup n R) :
    mirabolicEquivProd n R p = (leviProj n R p, mirabolicCol p.1.val) := rfl

/-- Inverse evaluation of `mirabolicEquivProd`. -/
@[scoped simp] theorem mirabolicEquivProd_symm_apply {n : ℕ} {R : Type*} [CommRing R]
    (gv : Matrix.GeneralLinearGroup (Fin n) R × (Fin n → R)) :
    (mirabolicEquivProd n R).symm gv =
      unipotentRadEmbed n R (Multiplicative.ofAdd gv.2) * leviEmbed n R gv.1 := rfl

/-- Semidirect multiplication transport under `mirabolicEquivProd`:
`(p * q)` maps to `(leviProj p * leviProj q, leviProj p *ᵥ mirabolicCol q + mirabolicCol p)`. -/
theorem mirabolicEquivProd_mul {n : ℕ} {R : Type*} [CommRing R]
    (p q : mirabolicSubgroup n R) :
    mirabolicEquivProd n R (p * q) =
      (leviProj n R p * leviProj n R q,
        (leviProj n R p).val *ᵥ mirabolicCol q.1.val + mirabolicCol p.1.val) :=
  Prod.ext (map_mul (leviProj n R) p q) (mirabolicCol_mul_of_isMirabolicMatrix p.1.val q.2)

/-! ### Row-vector action of `GL_{n+1}` and transitive nonzero orbit over fields -/
/-- Multiplying any matrix `M` on the left by the bottom standard basis row vector
`Pi.single (Fin.last n) 1` extracts the bottom row `M (Fin.last n)`. -/
@[scoped simp] theorem vecMul_single_last_apply {n : ℕ} {R : Type*} [NonAssocSemiring R]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (j : Fin (n + 1)) :
    Matrix.vecMul (Pi.single (Fin.last n) (1 : R)) M j = M (Fin.last n) j := by
  rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single (Fin.last n)]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ (Fin.last n)))

/-- Matrix-level stabilizer characterization: `M` is mirabolic if and only if right row
multiplication by `M` fixes `Pi.single (Fin.last n) 1`. -/
theorem isMirabolicMatrix_iff_vecMul_single_last {n : ℕ} {R : Type*} [NonAssocSemiring R]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} :
    IsMirabolicMatrix n M ↔
      Matrix.vecMul (Pi.single (Fin.last n) (1 : R)) M = Pi.single (Fin.last n) 1 := by
  rw [funext_iff, isMirabolicMatrix_iff]
  refine forall_congr' fun j ↦ ?_
  rw [vecMul_single_last_apply, Pi.single_apply]

/-- Right row-action stabilizer characterization of `mirabolicSubgroup`:
`g ∈ P_{n+1}(R)` iff `e_{n+1} ᵥ* g = e_{n+1}`. -/
theorem mem_mirabolicSubgroup_iff_vecMul_single_last {n : ℕ} {R : Type*} [CommRing R]
    {g : Matrix.GeneralLinearGroup (Fin (n + 1)) R} :
    g ∈ mirabolicSubgroup n R ↔
      Matrix.vecMul (Pi.single (Fin.last n) 1) g.val = Pi.single (Fin.last n) 1 :=
  isMirabolicMatrix_iff_vecMul_single_last

/-- Transpose column-action characterization of `mirabolicSubgroup`:
`g ∈ P_{n+1}(R)` iff `gᵀ *ᵥ e_{n+1} = e_{n+1}`. -/
theorem mem_mirabolicSubgroup_iff_transpose_mulVec_single_last {n : ℕ} {R : Type*} [CommRing R]
    {g : Matrix.GeneralLinearGroup (Fin (n + 1)) R} :
    g ∈ mirabolicSubgroup n R ↔
      g.valᵀ *ᵥ Pi.single (Fin.last n) 1 = Pi.single (Fin.last n) 1 := by
  rw [Matrix.mulVec_transpose, mem_mirabolicSubgroup_iff_vecMul_single_last]

/-- Contragredient left row action `g • v = v ᵥ* g⁻¹` of `GL_{n+1}(R)` on `Fin (n + 1) → R`. -/
local instance instRowMulAction (n : ℕ) (R : Type*) [CommRing R] :
    MulAction (Matrix.GeneralLinearGroup (Fin (n + 1)) R) (Fin (n + 1) → R) where
  smul g v := Matrix.vecMul v (g⁻¹).val
  one_smul v := by
    change Matrix.vecMul v ((1 : Matrix.GeneralLinearGroup (Fin (n + 1)) R)⁻¹).val = v
    rw [inv_one, Units.val_one, Matrix.vecMul_one]
  mul_smul g h v := by
    change Matrix.vecMul v ((g * h)⁻¹).val = Matrix.vecMul (Matrix.vecMul v (h⁻¹).val) (g⁻¹).val
    rw [mul_inv_rev, Units.val_mul, Matrix.vecMul_vecMul]

/-- Under the contragredient row action `g • v = v ᵥ* g⁻¹` of `GL_{n+1}(R)` on `R^{n+1}`, the
stabilizer of `Pi.single (Fin.last n) 1` equals `mirabolicSubgroup n R`. -/
theorem stabilizer_single_last_eq_mirabolicSubgroup (n : ℕ) (R : Type*) [CommRing R] :
    MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin (n + 1)) R)
      (Pi.single (Fin.last n) 1 : Fin (n + 1) → R) = mirabolicSubgroup n R := by
  ext g
  change Matrix.vecMul (Pi.single (Fin.last n) 1) (g⁻¹).val = Pi.single (Fin.last n) 1 ↔
    g ∈ mirabolicSubgroup n R
  rw [← mem_mirabolicSubgroup_iff_vecMul_single_last, inv_mem_iff]

/-- Elementary bottom-row replacement matrix agreeing with `1` on rows `i.castSucc` and having
bottom row `v`. -/
def lastRowShearMat {n : ℕ} {R : Type*} [Zero R] [One R] (v : Fin (n + 1) → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of (Fin.lastCases v fun i ↦ Pi.single i.castSucc 1)

/-- Right row multiplication of `Pi.single (Fin.last n) 1` by `lastRowShearMat v` equals `v`. -/
@[scoped simp] theorem vecMul_single_last_lastRowShearMat {n : ℕ} {R : Type*} [NonAssocSemiring R]
    (v : Fin (n + 1) → R) :
    Matrix.vecMul (Pi.single (Fin.last n) (1 : R)) (lastRowShearMat v) = v := by
  ext j
  rw [vecMul_single_last_apply]
  simp [lastRowShearMat]

/-- `lastRowShearMat (Pi.single (Fin.last n) 1)` is the identity matrix. -/
@[scoped simp] theorem lastRowShearMat_single_last (n : ℕ) (R : Type*) [Zero R] [One R] :
    lastRowShearMat (Pi.single (Fin.last n) (1 : R)) = 1 := by
  ext i j
  refine Fin.lastCases ?_ ?_ i
  · simp [lastRowShearMat, Pi.single_apply, Matrix.one_apply, eq_comm]
  · intro r
    simp [lastRowShearMat, Pi.single_apply, Matrix.one_apply, eq_comm]

/-- Product law for two bottom-row replacement matrices `lastRowShearMat u * lastRowShearMat w`. -/
theorem lastRowShearMat_mul {n : ℕ} {R : Type*} [NonAssocSemiring R]
    (u w : Fin (n + 1) → R) :
    lastRowShearMat u * lastRowShearMat w =
      lastRowShearMat
        (Fin.lastCases (u (Fin.last n) * w (Fin.last n))
          fun m ↦ u m.castSucc + u (Fin.last n) * w m.castSucc) := by
  ext i j
  refine Fin.lastCases ?_ ?_ i
  · rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [lastRowShearMat, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
    refine Fin.lastCases ?_ ?_ j
    · simp [Fin.castSucc_ne_last]
    · intro m
      rw [Fin.lastCases_castSucc]
      have hsum :
          (∑ k : Fin n, u k.castSucc *
            (Pi.single k.castSucc (1 : R) : Fin (n + 1) → R) m.castSucc) = u m.castSucc := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro k _ hkm
          have hne : m.castSucc ≠ k.castSucc := fun h ↦ hkm (Fin.castSucc_injective _ h).symm
          simp [hne]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ m))
      rw [hsum]
  · intro r
    rw [Matrix.mul_apply, Finset.sum_eq_single r.castSucc]
    · simp [lastRowShearMat]
    · intro k _ hkr
      simp [lastRowShearMat, hkr]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ r.castSucc))

/-- Explicit element of `GL_{n+1}(K)` with bottom row `v` whenever `v (Fin.last n) ≠ 0`. -/
noncomputable def lastRowShearGL {n : ℕ} {K : Type*} [Field K]
    (v : Fin (n + 1) → K) (hv : v (Fin.last n) ≠ 0) :
    Matrix.GeneralLinearGroup (Fin (n + 1)) K :=
  ⟨lastRowShearMat v,
    lastRowShearMat (Fin.lastCases (v (Fin.last n))⁻¹
      fun m ↦ -(v (Fin.last n))⁻¹ * v m.castSucc),
    by
      rw [lastRowShearMat_mul, ← lastRowShearMat_single_last n K]
      congr 1
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp [mul_inv_cancel₀ hv]
      · intro m
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last,
          Pi.single_eq_of_ne (Fin.castSucc_ne_last m)]
        calc
          v m.castSucc + v (Fin.last n) * (-(v (Fin.last n))⁻¹ * v m.castSucc) =
              v m.castSucc - (v (Fin.last n) * (v (Fin.last n))⁻¹) * v m.castSucc := by ring
          _ = 0 := by rw [mul_inv_cancel₀ hv, one_mul, sub_self],
    by
      rw [lastRowShearMat_mul, ← lastRowShearMat_single_last n K]
      congr 1
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp [inv_mul_cancel₀ hv]
      · intro m
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last,
          Pi.single_eq_of_ne (Fin.castSucc_ne_last m)]
        ring⟩

/-- Right row multiplication of `e_{n+1}` by `lastRowShearGL v hv` equals `v`. -/
@[scoped simp] theorem vecMul_single_last_lastRowShearGL {n : ℕ} {K : Type*} [Field K]
    (v : Fin (n + 1) → K) (hv : v (Fin.last n) ≠ 0) :
    Matrix.vecMul (Pi.single (Fin.last n) (1 : K)) (lastRowShearGL v hv).val = v :=
  vecMul_single_last_lastRowShearMat v

/-- Permutation matrix `(permMat n R σ)_{i,j} = δ_{j, σ(i)}` for `σ : Perm (Fin (n + 1))`. -/
def permMat (n : ℕ) (R : Type*) [Zero R] [One R] (σ : Equiv.Perm (Fin (n + 1))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ if j = σ i then 1 else 0

/-- Right row multiplication by `permMat n R σ` permutes coordinates via `σ.symm`. -/
@[scoped simp] theorem vecMul_permMat {n : ℕ} {R : Type*} [NonAssocSemiring R]
    (v : Fin (n + 1) → R) (σ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    Matrix.vecMul v (permMat n R σ) j = v (σ.symm j) := by
  rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single (σ.symm j)]
  · simp [permMat]
  · intro i _ hi
    have hne : j ≠ σ i := fun h ↦ hi (by rw [h, Equiv.symm_apply_apply])
    simp [permMat, hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ (σ.symm j)))

/-- Product law `permMat σ * permMat τ = permMat (σ.trans τ)`. -/
theorem permMat_mul (n : ℕ) (R : Type*) [NonAssocSemiring R]
    (σ τ : Equiv.Perm (Fin (n + 1))) :
    permMat n R σ * permMat n R τ = permMat n R (σ.trans τ) := by
  ext i k
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · by_cases hk : k = τ (σ i)
    · simp [permMat, hk]
    · simp [permMat, hk]
  · intro j _ hj
    simp [permMat, hj]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ (σ i)))

/-- Permutation matrix unit in `GL_{n+1}(R)` associated to `σ : Perm (Fin (n + 1))`. -/
def permGL (n : ℕ) (R : Type*) [CommRing R] (σ : Equiv.Perm (Fin (n + 1))) :
    Matrix.GeneralLinearGroup (Fin (n + 1)) R :=
  ⟨permMat n R σ, permMat n R σ.symm,
    by
      rw [permMat_mul, Equiv.self_trans_symm]
      ext i j
      simp [permMat, Matrix.one_apply, eq_comm],
    by
      rw [permMat_mul, Equiv.symm_trans_self]
      ext i j
      simp [permMat, Matrix.one_apply, eq_comm]⟩

/-- Invertible matrix in `GL_{n+1}(K)` mapping `Pi.single (Fin.last n) 1` to any nonzero vector
`v ≠ 0` over a field `K`. -/
noncomputable def rowTargetGL {n : ℕ} {K : Type*} [Field K]
    (v : Fin (n + 1) → K) (hv : v ≠ 0) :
    Matrix.GeneralLinearGroup (Fin (n + 1)) K :=
  let i₀ : Fin (n + 1) := Classical.choose (Function.ne_iff.mp hv)
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i₀ (Fin.last n)
  have hu : Matrix.vecMul v (permMat n K σ) (Fin.last n) ≠ 0 := by
    rw [vecMul_permMat, Equiv.symm_swap, Equiv.swap_apply_right]
    exact Classical.choose_spec (Function.ne_iff.mp hv)
  lastRowShearGL (Matrix.vecMul v (permMat n K σ)) hu * permGL n K σ

/-- Right row multiplication of `Pi.single (Fin.last n) 1` by `rowTargetGL v hv` equals `v`. -/
@[scoped simp] theorem vecMul_single_last_rowTargetGL {n : ℕ} {K : Type*} [Field K]
    (v : Fin (n + 1) → K) (hv : v ≠ 0) :
    Matrix.vecMul (Pi.single (Fin.last n) (1 : K)) (rowTargetGL v hv).val = v := by
  unfold rowTargetGL
  dsimp only
  rw [Units.val_mul, ← Matrix.vecMul_vecMul, vecMul_single_last_lastRowShearGL]
  ext j
  change Matrix.vecMul (Matrix.vecMul v (permMat n K _)) (permMat n K _) j = v j
  rw [vecMul_permMat, vecMul_permMat, Equiv.symm_swap, Equiv.swap_apply_self]

/-- Over a field `K`, every nonzero vector `v ∈ K^{n+1} \ {0}` lies in the right `GL_{n+1}(K)`-orbit
of `Pi.single (Fin.last n) 1`. -/
theorem exists_vecMul_single_last_eq {n : ℕ} {K : Type*} [Field K]
    {v : Fin (n + 1) → K} (hv : v ≠ 0) :
    ∃ g : Matrix.GeneralLinearGroup (Fin (n + 1)) K,
      Matrix.vecMul (Pi.single (Fin.last n) 1) g.val = v :=
  ⟨rowTargetGL v hv, vecMul_single_last_rowTargetGL v hv⟩

/-- Over a field `K`, `GL_{n+1}(K)` acts transitively on nonzero row vectors under `vecMul`. -/
theorem exists_vecMul_eq_of_ne_zero {n : ℕ} {K : Type*} [Field K]
    {u v : Fin (n + 1) → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ g : Matrix.GeneralLinearGroup (Fin (n + 1)) K, Matrix.vecMul u g.val = v := by
  let gu := rowTargetGL u hu
  refine ⟨gu⁻¹ * rowTargetGL v hv, ?_⟩
  have hu_eq : Matrix.vecMul (Pi.single (Fin.last n) 1) gu.val = u :=
    vecMul_single_last_rowTargetGL u hu
  rw [← hu_eq, Units.val_mul, Matrix.vecMul_vecMul, ← mul_assoc, Units.mul_inv, one_mul,
    vecMul_single_last_rowTargetGL]

/-- Contragredient left row action of `GL_{n+1}(K)` restricted to nonzero vectors. -/
local instance instNonzeroRowMulAction (n : ℕ) (K : Type*) [Field K] :
    MulAction (Matrix.GeneralLinearGroup (Fin (n + 1)) K) {v : Fin (n + 1) → K // v ≠ 0} where
  smul g v :=
    ⟨Matrix.vecMul v.1 (g⁻¹).val, fun hzero ↦ v.2 (by
      calc
        v.1 = Matrix.vecMul v.1 ((g⁻¹ * g).val) := by
          rw [inv_mul_cancel, Units.val_one, Matrix.vecMul_one]
        _ = Matrix.vecMul (Matrix.vecMul v.1 (g⁻¹).val) g.val := by
          rw [Units.val_mul, Matrix.vecMul_vecMul]
        _ = 0 := by rw [hzero, Matrix.zero_vecMul])⟩
  one_smul v := by
    ext j
    change Matrix.vecMul v.1 ((1 : Matrix.GeneralLinearGroup (Fin (n + 1)) K)⁻¹).val j = v.1 j
    rw [inv_one, Units.val_one, Matrix.vecMul_one]
  mul_smul g h v := by
    ext j
    change Matrix.vecMul v.1 ((g * h)⁻¹).val j =
      Matrix.vecMul (Matrix.vecMul v.1 (h⁻¹).val) (g⁻¹).val j
    rw [mul_inv_rev, Units.val_mul, Matrix.vecMul_vecMul]

/-- Pretransitivity of the left contragredient row action of `GL_{n+1}(K)` on nonzero vectors
`{v : Fin (n + 1) → K // v ≠ 0}` over a field `K`. -/
theorem isPretransitive_nonzeroVec (n : ℕ) (K : Type*) [Field K] :
    MulAction.IsPretransitive (Matrix.GeneralLinearGroup (Fin (n + 1)) K)
      {v : Fin (n + 1) → K // v ≠ 0} := by
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_vecMul_eq_of_ne_zero u.2 v.2
  refine ⟨g⁻¹, ?_⟩
  ext j
  change Matrix.vecMul u.1 ((g⁻¹)⁻¹).val j = v.1 j
  rw [inv_inv, hg]

/-- For every `g : GL_{n+1}(K)` over a field, `e_{n+1} ᵥ* g` is nonzero. -/
theorem single_last_vecMul_ne_zero {n : ℕ} {K : Type*} [Field K]
    (g : Matrix.GeneralLinearGroup (Fin (n + 1)) K) :
    Matrix.vecMul (Pi.single (Fin.last n) (1 : K)) g.val ≠ 0 := by
  intro hzero
  let e : Fin (n + 1) → K := Pi.single (Fin.last n) 1
  have h1 : e (Fin.last n) = 0 := by
    calc
      e (Fin.last n) = Matrix.vecMul (Matrix.vecMul e g.val) (g⁻¹).val (Fin.last n) := by
        rw [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one]
      _ = 0 := by
        change Matrix.vecMul (Matrix.vecMul (Pi.single (Fin.last n) (1 : K)) g.val)
          (g⁻¹).val (Fin.last n) = 0
        rw [hzero, Matrix.zero_vecMul, Pi.zero_apply]
  simp [e] at h1

/-- Explicit orbit--stabilizer equivalence `(GL_{n+1}(K) ⧸ P_{n+1}(K)) ≃ {v : K^{n+1} // v ≠ 0}`
induced by `g P_{n+1}(K) ↦ e_{n+1} ᵥ* g⁻¹`. -/
noncomputable def quotientMirabolicEquivNonzeroVec (n : ℕ) (K : Type*) [Field K] :
    (Matrix.GeneralLinearGroup (Fin (n + 1)) K ⧸ mirabolicSubgroup n K) ≃
      {v : Fin (n + 1) → K // v ≠ 0} where
  toFun :=
    Quotient.lift
      (fun g : Matrix.GeneralLinearGroup (Fin (n + 1)) K ↦
        ⟨Matrix.vecMul (Pi.single (Fin.last n) 1) (g⁻¹).val, single_last_vecMul_ne_zero g⁻¹⟩)
      (by
        intro a b hab
        have hmem : a⁻¹ * b ∈ mirabolicSubgroup n K := QuotientGroup.leftRel_apply.mp hab
        have hinv : b⁻¹ * a ∈ mirabolicSubgroup n K := by
          simpa [mul_inv_rev] using (mirabolicSubgroup n K).inv_mem hmem
        have hfix : Matrix.vecMul (Pi.single (Fin.last n) (1 : K)) (b⁻¹ * a).val =
            Pi.single (Fin.last n) 1 :=
          mem_mirabolicSubgroup_iff_vecMul_single_last.mp hinv
        ext j
        have hvec : Matrix.vecMul (Pi.single (Fin.last n) (1 : K)) (a⁻¹).val =
            Matrix.vecMul (Pi.single (Fin.last n) (1 : K)) (b⁻¹).val := by
          calc
            Matrix.vecMul (Pi.single (Fin.last n) (1 : K)) (a⁻¹).val =
                Matrix.vecMul
                  (Matrix.vecMul (Pi.single (Fin.last n) (1 : K)) (b⁻¹ * a).val) (a⁻¹).val := by
              rw [hfix]
            _ = Matrix.vecMul (Pi.single (Fin.last n) (1 : K)) (b⁻¹).val := by
              rw [Matrix.vecMul_vecMul, ← Units.val_mul, mul_assoc, mul_inv_cancel, mul_one]
        exact congrFun hvec j)
  invFun v := QuotientGroup.mk (rowTargetGL v.1 v.2)⁻¹
  left_inv q := by
    refine QuotientGroup.induction_on q fun g ↦ ?_
    apply QuotientGroup.eq.mpr
    rw [inv_inv, mem_mirabolicSubgroup_iff_vecMul_single_last, Units.val_mul,
      ← Matrix.vecMul_vecMul, vecMul_single_last_rowTargetGL]
    change Matrix.vecMul (Matrix.vecMul (Pi.single (Fin.last n) 1) (g⁻¹).val) g.val =
      Pi.single (Fin.last n) 1
    rw [Matrix.vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.vecMul_one]
  right_inv v := by
    ext j
    change Matrix.vecMul (Pi.single (Fin.last n) 1) (((rowTargetGL v.1 v.2)⁻¹)⁻¹).val j = v.1 j
    rw [inv_inv, vecMul_single_last_rowTargetGL]

/-! ### Finite-ring mirabolic cardinality and finite-field index formula -/
/-- Finite-type instance on `mirabolicSubgroup n R` transported along `mirabolicEquivProd`. -/
local instance instFintypeMirabolicSubgroup (n : ℕ) (R : Type*)
    [CommRing R] [Fintype R] [DecidableEq R] : Fintype (mirabolicSubgroup n R) :=
  Fintype.ofEquiv _ (mirabolicEquivProd n R).symm

/-- `Nat.card` of `mirabolicSubgroup n R` over a finite commutative ring equals
`|R|^n * |GL_n(R)|`. -/
theorem natCard_mirabolicSubgroup (n : ℕ) (R : Type*) [CommRing R] [Fintype R] [DecidableEq R] :
    Nat.card (mirabolicSubgroup n R) =
      Fintype.card R ^ n * Fintype.card (Matrix.GeneralLinearGroup (Fin n) R) := by
  rw [Nat.card_congr (mirabolicEquivProd n R), Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, mul_comm]

/-- Finite-ring cardinality formula `|P_{n+1}(R)| = |R|^n * |GL_n(R)|` deduced directly from
`mirabolicEquivProd`. -/
theorem card_mirabolicSubgroup (n : ℕ) (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    [Fintype (mirabolicSubgroup n R)] :
    Fintype.card (mirabolicSubgroup n R) =
      Fintype.card R ^ n * Fintype.card (Matrix.GeneralLinearGroup (Fin n) R) := by
  rw [← Nat.card_eq_fintype_card, natCard_mirabolicSubgroup]

/-- Over a finite field `Fq`, the type `{v : Fin (n + 1) → Fq // v ≠ 0}` has cardinality
`|Fq|^(n + 1) - 1`. -/
theorem card_nonzeroVec (n : ℕ) (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq] :
    Fintype.card {v : Fin (n + 1) → Fq // v ≠ 0} = Fintype.card Fq ^ (n + 1) - 1 := by
  let u0 : Unique {v : Fin (n + 1) → Fq // v = 0} :=
    { default := ⟨0, rfl⟩
      uniq := fun x ↦ Subtype.ext x.2 }
  have hcard : Fintype.card {v : Fin (n + 1) → Fq // v = 0} = 1 := @Fintype.card_unique _ u0 _
  rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_fin, hcard]

/-- Subgroup index formula `[GL_{n+1}(Fq) : P_{n+1}(Fq)] = |Fq|^(n + 1) - 1` over a finite field. -/
theorem index_mirabolicSubgroup (n : ℕ) (Fq : Type*) [Field Fq] [Fintype Fq] :
    (mirabolicSubgroup n Fq).index = Fintype.card Fq ^ (n + 1) - 1 := by
  classical
  rw [Subgroup.index_eq_card, Nat.card_congr (quotientMirabolicEquivNonzeroVec n Fq),
    Nat.card_eq_fintype_card, card_nonzeroVec]

/-- Orbit--stabilizer order factorization
`|GL_{n+1}(Fq)| = (|Fq|^(n + 1) - 1) * |P_{n+1}(Fq)|` over a finite field. -/
theorem card_generalLinearGroup_eq_mul_mirabolicSubgroup (n : ℕ) (Fq : Type*)
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [Fintype (mirabolicSubgroup n Fq)] :
    Fintype.card (Matrix.GeneralLinearGroup (Fin (n + 1)) Fq) =
      (Fintype.card Fq ^ (n + 1) - 1) * Fintype.card (mirabolicSubgroup n Fq) := by
  rw [← Nat.card_eq_fintype_card (α := Matrix.GeneralLinearGroup (Fin (n + 1)) Fq),
    ← Subgroup.index_mul_card (mirabolicSubgroup n Fq), index_mirabolicSubgroup,
    Nat.card_eq_fintype_card]

/-- Recursive order formula
`|GL_{n+1}(Fq)| = (|Fq|^(n + 1) - 1) * |Fq|^n * |GL_n(Fq)|` over a finite field. -/
theorem card_generalLinearGroup_succ_eq (n : ℕ) (Fq : Type*)
    [Field Fq] [Fintype Fq] [DecidableEq Fq] :
    Fintype.card (Matrix.GeneralLinearGroup (Fin (n + 1)) Fq) =
      (Fintype.card Fq ^ (n + 1) - 1) * Fintype.card Fq ^ n *
        Fintype.card (Matrix.GeneralLinearGroup (Fin n) Fq) := by
  rw [card_generalLinearGroup_eq_mul_mirabolicSubgroup n Fq, card_mirabolicSubgroup n Fq,
    mul_assoc]

/-! ### Concrete arithmetic producers and lower-transvection counterexample -/
/-- Integral `2 × 2` upper-triangular mirabolic shear `[[1, 1], [0, 1]]`. -/
def intUpperShearMat : Matrix (Fin 2) (Fin 2) ℤ :=
  1 + Matrix.single 0 (Fin.last 1) 1

/-- `intUpperShearMat` is upper-unipotent (and hence mirabolic). -/
theorem isUpperUnipotent_intUpperShearMat : IsUpperUnipotent 1 intUpperShearMat := by
  intro i j hij
  fin_cases i
  · fin_cases j
    · rfl
    · exact False.elim (not_lt_of_ge hij (by decide))
  · fin_cases j
    · rfl
    · rfl

/-- `intUpperShearMat` is mirabolic. -/
theorem isMirabolicMatrix_intUpperShearMat : IsMirabolicMatrix 1 intUpperShearMat :=
  isUpperUnipotent_intUpperShearMat.isMirabolicMatrix

/-- Integral `2 × 2` mirabolic sign-reflection matrix `[[-1, 0], [0, 1]]`. -/
def intSignDiagMat : Matrix (Fin 2) (Fin 2) ℤ :=
  mirabolicBlockMatrix (-1 : Matrix (Fin 1) (Fin 1) ℤ) 0

/-- `intSignDiagMat` is mirabolic, yet not upper-unipotent since its `(0, 0)` entry is `-1 ≠ 1`. -/
theorem isMirabolicMatrix_and_not_upperUnipotent_intSignDiagMat :
    IsMirabolicMatrix 1 intSignDiagMat ∧ ¬ IsUpperUnipotent 1 intSignDiagMat := by
  refine ⟨isMirabolicMatrix_mirabolicBlockMatrix (-1) 0, fun hu ↦ ?_⟩
  have h00 : intSignDiagMat 0 0 = 1 := hu.diag_eq_one 0
  have hval : intSignDiagMat 0 0 = -1 := rfl
  omega

/-- Rational `3 × 3` mirabolic matrix `[[2, 1, 3], [0, 1/2, -1], [0, 0, 1]]`. -/
def ratRankThreeMirabolicMat : Matrix (Fin 3) (Fin 3) ℚ :=
  mirabolicBlockMatrix
    (Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (2 : ℚ) else 1) else (if j = 0 then 0 else (1 / 2 : ℚ)))
    ![3, -1]

/-- `ratRankThreeMirabolicMat` is mirabolic with determinant `1`. -/
theorem isMirabolicMatrix_and_det_ratRankThreeMirabolicMat :
    IsMirabolicMatrix 2 ratRankThreeMirabolicMat ∧ ratRankThreeMirabolicMat.det = 1 := by
  refine ⟨isMirabolicMatrix_mirabolicBlockMatrix _ _, ?_⟩
  rw [ratRankThreeMirabolicMat, det_mirabolicBlockMatrix, Matrix.det_fin_two]
  norm_num

/-- If `A` is upper-unipotent, then `mirabolicBlockMatrix A v` is upper-unipotent for any `v`. -/
theorem IsUpperUnipotent.mirabolicBlockMatrix {n : ℕ} {R : Type*} [Zero R] [One R]
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hA : IsUpperUnipotent n A)
    (v : Fin (n + 1) → R) :
    IsUpperUnipotent (n + 1) (mirabolicBlockMatrix A v) := by
  intro i j
  refine Fin.lastCases ?_ ?_ i
  · refine Fin.lastCases (fun _ ↦ by simp) (fun k _ ↦ ?_) j
    have hne : Fin.last (n + 1) ≠ k.castSucc := (Fin.castSucc_ne_last k).symm
    simp [hne]
  · intro r
    refine Fin.lastCases (fun hij ↦ False.elim (not_lt_of_ge hij (Fin.castSucc_lt_last r)))
      (fun k hij ↦ ?_) j
    have hrk : k ≤ r := Fin.castSucc_le_castSucc_iff.mp hij
    have hEq := hA r k hrk
    by_cases hkr : r = k
    · subst hkr
      simpa using hEq
    · have hne : r.castSucc ≠ k.castSucc := fun h ↦ hkr (Fin.castSucc_injective _ h)
      simpa [hkr, hne] using hEq

/-- Rational `3 × 3` upper-unipotent Heisenberg matrix `[[1, 2, 5], [0, 1, -3], [0, 0, 1]]`. -/
def ratHeisenbergUnipotentMat : Matrix (Fin 3) (Fin 3) ℚ :=
  mirabolicBlockMatrix (1 + Matrix.single (0 : Fin 2) (Fin.last 1) (2 : ℚ)) ![5, -3]

/-- `ratHeisenbergUnipotentMat` is upper-unipotent. -/
theorem isUpperUnipotent_ratHeisenbergUnipotentMat :
    IsUpperUnipotent 2 ratHeisenbergUnipotentMat := by
  refine IsUpperUnipotent.mirabolicBlockMatrix (fun i j hij ↦ ?_) ![5, -3]
  fin_cases i
  · fin_cases j
    · norm_num [Matrix.single]
    · exact False.elim (not_lt_of_ge hij (by decide))
  · fin_cases j
    · norm_num [Matrix.single]
    · norm_num [Matrix.single]

/-- `ZMod 5` `2 × 2` upper-unipotent shear `[[1, 4], [0, 1]]`. -/
def zmodFiveShearMat : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  1 + Matrix.single 0 (Fin.last 1) 4

/-- `zmodFiveShearMat` is upper-unipotent and mirabolic. -/
theorem isUpperUnipotent_zmodFiveShearMat : IsUpperUnipotent 1 zmodFiveShearMat := by
  intro i j hij
  fin_cases i
  · fin_cases j
    · rfl
    · exact False.elim (not_lt_of_ge hij (by decide))
  · fin_cases j
    · rfl
    · rfl

/-- Explicit shear producer in `mirabolicSubgroup 1 ℤ` via `unipotentRadEmbed`. -/
def intMirabolicShear : mirabolicSubgroup 1 ℤ :=
  unipotentRadEmbed 1 ℤ (Multiplicative.ofAdd ![1])

/-- Explicit diagonal-Levi sign reflection in `mirabolicSubgroup 1 ℤ` via `leviEmbed`. -/
def intMirabolicSignLevi : mirabolicSubgroup 1 ℤ :=
  leviEmbed 1 ℤ ⟨-1, -1, by simp, by simp⟩

/-- Strict containment `upperUnipotentSubgroup 1 ℤ < mirabolicSubgroup 1 ℤ` witnessed by
`intMirabolicSignLevi`. -/
theorem upperUnipotent_lt_mirabolic_int :
    upperUnipotentSubgroup 1 ℤ < mirabolicSubgroup 1 ℤ := by
  rw [lt_iff_le_and_ne]
  refine ⟨upperUnipotent_le_mirabolic 1 ℤ, fun heq ↦ ?_⟩
  let g₀ : Matrix.GeneralLinearGroup (Fin 2) ℤ := intMirabolicSignLevi.1
  have hmem : g₀ ∈ mirabolicSubgroup 1 ℤ := intMirabolicSignLevi.2
  rw [← heq] at hmem
  exact isMirabolicMatrix_and_not_upperUnipotent_intSignDiagMat.2 hmem

/-- Explicit `3 × 3` rational producer in `mirabolicSubgroup 2 ℚ`. -/
def ratRankThreeMirabolic : mirabolicSubgroup 2 ℚ :=
  unipotentRadEmbed 2 ℚ (Multiplicative.ofAdd ![3, -1]) *
    leviEmbed 2 ℚ
      ⟨Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then (2 : ℚ) else 1) else (if j = 0 then 0 else (1 / 2 : ℚ)),
        Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then (1 / 2 : ℚ) else -1) else (if j = 0 then 0 else (2 : ℚ)),
        by
          ext i j
          fin_cases i
          · fin_cases j
            · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
            · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
          · fin_cases j
            · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
            · norm_num [Matrix.mul_apply, Fin.sum_univ_two],
        by
          ext i j
          fin_cases i
          · fin_cases j
            · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
            · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
          · fin_cases j
            · norm_num [Matrix.mul_apply, Fin.sum_univ_two]
            · norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- Explicit producer in `mirabolicSubgroup 1 (ZMod 5)` with Levi unit `2` and shear `3`. -/
def zmodFiveMirabolic : mirabolicSubgroup 1 (ZMod 5) :=
  unipotentRadEmbed 1 (ZMod 5) (Multiplicative.ofAdd ![3]) *
    leviEmbed 1 (ZMod 5)
      ⟨Matrix.of fun _ _ ↦ (2 : ZMod 5), Matrix.of fun _ _ ↦ (3 : ZMod 5),
        by
          ext i j
          fin_cases i
          fin_cases j
          decide,
        by
          ext i j
          fin_cases i
          fin_cases j
          decide⟩

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Exact cardinality `|P_2(ZMod 5)| = 20`. -/
theorem card_mirabolicSubgroup_one_zmod_five :
    Fintype.card (mirabolicSubgroup 1 (ZMod 5)) = 20 := by
  have hgl1 : Fintype.card (Matrix.GeneralLinearGroup (Fin 1) (ZMod 5)) = 4 := by
    have heq : Matrix.GeneralLinearGroup (Fin 1) (ZMod 5) ≃ (ZMod 5)ˣ :=
      { toFun := fun g ↦
          ⟨g.val 0 0, g.inv 0 0,
            by
              have h := congrFun (congrFun g.val_inv 0) 0
              rw [Matrix.mul_apply, Fin.sum_univ_one] at h
              exact h,
            by
              have h := congrFun (congrFun g.inv_val 0) 0
              rw [Matrix.mul_apply, Fin.sum_univ_one] at h
              exact h⟩
        invFun := fun u ↦
          ⟨Matrix.of fun _ _ ↦ u.val, Matrix.of fun _ _ ↦ u.inv,
            by
              ext i j
              fin_cases i
              fin_cases j
              rw [Matrix.mul_apply, Fin.sum_univ_one]
              exact u.val_inv,
            by
              ext i j
              fin_cases i
              fin_cases j
              rw [Matrix.mul_apply, Fin.sum_univ_one]
              exact u.inv_val⟩
        left_inv := fun g ↦ by
          ext i j
          fin_cases i
          fin_cases j
          rfl
        right_inv := fun u ↦ by
          ext
          rfl }
    rw [Fintype.card_congr heq]
    decide
  rw [card_mirabolicSubgroup 1 (ZMod 5), ZMod.card 5, hgl1]
  norm_num

/-- Exact subgroup index `[GL_2(ZMod 5) : P_2(ZMod 5)] = 24`. -/
theorem index_mirabolicSubgroup_one_zmod_five :
    (mirabolicSubgroup 1 (ZMod 5)).index = 24 := by
  rw [index_mirabolicSubgroup 1 (ZMod 5), ZMod.card 5]
  norm_num

/-- Sharpness counterexample: the lower-triangular transvection `1 + E_{1,0} = [[1, 0], [1, 1]]`
over `ℤ`. -/
def intLowerTransvectionMat : Matrix (Fin 2) (Fin 2) ℤ :=
  1 + Matrix.single (Fin.last 1) 0 1

/-- `intLowerTransvectionMat` has determinant `1`. -/
theorem det_intLowerTransvectionMat : intLowerTransvectionMat.det = 1 := by
  rw [Matrix.det_fin_two]
  rfl

/-- `intLowerTransvectionMat` bundled as an element of `SL_2(ℤ)`. -/
def intLowerTransvectionSL : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨intLowerTransvectionMat, det_intLowerTransvectionMat⟩

/-- `intLowerTransvectionMat` bundled as an element of `GL_2(ℤ)`. -/
def intLowerTransvectionGL : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  ⟨intLowerTransvectionMat, 1 - Matrix.single (Fin.last 1) 0 1,
    by
      ext i j
      fin_cases i
      · fin_cases j
        · decide
        · decide
      · fin_cases j
        · decide
        · decide,
    by
      ext i j
      fin_cases i
      · fin_cases j
        · decide
        · decide
      · fin_cases j
        · decide
        · decide⟩

/-- Despite having determinant `1`, `intLowerTransvectionMat` fails `IsMirabolicMatrix` at `0`. -/
theorem not_isMirabolicMatrix_intLowerTransvectionMat :
    ¬ IsMirabolicMatrix 1 intLowerTransvectionMat := by
  intro hmir
  have h0 : intLowerTransvectionMat (Fin.last 1) 0 = 0 := hmir.apply_castSucc 0
  have h1 : intLowerTransvectionMat (Fin.last 1) 0 = 1 := rfl
  omega

/-- `intLowerTransvectionGL ∈ GL_2(ℤ)` does not belong to `mirabolicSubgroup 1 ℤ`. -/
theorem intLowerTransvectionGL_not_mem_mirabolicSubgroup :
    intLowerTransvectionGL ∉ mirabolicSubgroup 1 ℤ :=
  not_isMirabolicMatrix_intLowerTransvectionMat

/-- `intLowerTransvectionMat` moves `e_2 = Pi.single (Fin.last 1) 1` to `(1, 1) ≠ e_2`. -/
theorem vecMul_single_last_intLowerTransvectionMat_ne :
    Matrix.vecMul (Pi.single (Fin.last 1) (1 : ℤ)) intLowerTransvectionMat ≠
      Pi.single (Fin.last 1) 1 := by
  intro heq
  exact not_isMirabolicMatrix_intLowerTransvectionMat
    (isMirabolicMatrix_iff_vecMul_single_last.mpr heq)

end Automorphic.MirabolicSubgroup
