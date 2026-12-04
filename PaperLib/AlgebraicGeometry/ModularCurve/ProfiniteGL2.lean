module

public import PaperLib.NumberTheory.ShimuraVariety.GL2Subgroup
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Units

import Mathlib.Data.Nat.Factorization.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Profinite $\mathrm{GL}_2(\widehat{\mathbb{Z}})$, Congruence Subgroups, and Agreeable Closures

Group theory of $\mathrm{GL}_2(\widehat{\mathbb{Z}})$ and $\mathrm{SL}_2(\widehat{\mathbb{Z}})$
over `Additive TauCeti.zHat`, building on `TauCeti.zHat.toZMod` and
`TauCeti.zHat.ringEquivPiPadicInt`.

## Main declarations

* `Matrix.GeneralLinearGroup.gcdPos`: greatest common divisor on `ℕ+`.
* `Matrix.GeneralLinearGroup.negIdGL2`, `withNegIdGL2`, `scalarSubgroupGL2`, `unipotentBorelGL2`:
  $-I_2$, $\langle H, -I_2 \rangle$, $R^\times I_2$, and $B_1(R)$ over any commutative ring $R$.
* `Matrix.GeneralLinearGroup.gl2ZHatProj`, `sl2ZHatProj`, `gl2ZHatEquivPiPadic`,
  `sl2ZHatEquivPiPadic`, `gl2ZHatProj_surjective`, `sl2ZHatProj_surjective`: modulo-$n$ reductions,
  divisibility compatibility, surjectivity, and Chinese remainder product isomorphisms.
* `Matrix.GeneralLinearGroup.ker_gl2ZHatProj_mul_ker_gl2ZHatProj`,
  `ker_gl2ZHatProj_sup_ker_gl2ZHatProj`, `ker_sl2ZHatProj_mul_ker_sl2ZHatProj`,
  `ker_sl2ZHatProj_sup_ker_sl2ZHatProj`: $(\ker \pi_n)(\ker \pi_m) = \ker \pi_{\gcd(m, n)}$.
* `Matrix.GeneralLinearGroup.IsCongruenceGL2ZHatSubgroup`, `gl2ZHatLevel`,
  `gl2ZHatLevel_dvd_of_ker_le`, `borelGL2Mod`, `borelGL2ZHat`, `unipotentBorelGL2Mod`,
  `unipotentBorelGL2ZHat`, `borelGL2ZHat_eq_ker_sup_of_dvd`: open congruence subgroups, minimal
  level with exact divisibility, and Borel subgroups $B_0(n), B_1(n)$.
* `Matrix.GeneralLinearGroup.sl2PrincipalCongruence`, `HasSL2ZHatLevel`, `sl2ZHatLevel`,
  `sl2PrincipalCongruence_sup_borelGL2ZHat`, `coprimeFactorsGL2ZHat`, `agreeableClosureAt`,
  `agreeableClosure`, `hasSL2ZHatLevel_commutator`,
  `prime_dvd_of_dvd_gl2ZHatLevel_agreeableClosure`: $\mathrm{SL}_2$-level,
  $(\ker \pi'_m) B_0(n) = B_0(\gcd(m, n))$, and Zywina's agreeable closure.
-/

public noncomputable section

open Matrix TauCeti
open scoped MatrixGroups Pointwise commutatorElement

namespace Matrix.GeneralLinearGroup

universe u

/-! ### Elementary $2 \times 2$ matrix constructors and modular helpers (private) -/

private lemma zmod_cast_one {m n : ℕ} (h : m ∣ n) : (ZMod.cast (1 : ZMod n) : ZMod m) = 1 := by
  rw [← ZMod.castHom_apply (h := h) (R := ZMod m), map_one]

private def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

private lemma mat2_mul {R : Type*} [CommRing R] (a b c d a' b' c' d' : R) :
    mat2 a b c d * mat2 a' b' c' d' =
      mat2 (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma mat2_one {R : Type*} [CommRing R] : mat2 (1 : R) 0 0 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]

private def diagGL2 {R : Type*} [CommRing R] (u v : Rˣ) : GL (Fin 2) R where
  val := mat2 (u : R) 0 0 (v : R)
  inv := mat2 ((u⁻¹ : Rˣ) : R) 0 0 ((v⁻¹ : Rˣ) : R)
  val_inv := by rw [mat2_mul]; simp [mat2_one]
  inv_val := by rw [mat2_mul]; simp [mat2_one]

private lemma det_diagGL2 {R : Type*} [CommRing R] (u v : Rˣ) : (diagGL2 u v).det = u * v := by
  apply Units.ext; simp [diagGL2, mat2, Matrix.det_fin_two]

private def upperTransvGL2 {R : Type*} [CommRing R] (x : R) : GL (Fin 2) R where
  val := mat2 1 x 0 1
  inv := mat2 1 (-x) 0 1
  val_inv := by rw [mat2_mul]; simp [mat2_one]
  inv_val := by rw [mat2_mul]; simp [mat2_one]

private def lowerTransvGL2 {R : Type*} [CommRing R] (x : R) : GL (Fin 2) R where
  val := mat2 1 0 x 1
  inv := mat2 1 0 (-x) 1
  val_inv := by rw [mat2_mul]; simp [mat2_one]
  inv_val := by rw [mat2_mul]; simp [mat2_one]

private def upperTriGL2 {R : Type*} [CommRing R] (u v : Rˣ) (b : R) : GL (Fin 2) R where
  val := mat2 (u : R) b 0 (v : R)
  inv := mat2 ((u⁻¹ : Rˣ) : R) (-(((u⁻¹ : Rˣ) : R) * b * ((v⁻¹ : Rˣ) : R))) 0 ((v⁻¹ : Rˣ) : R)
  val_inv := by
    rw [mat2_mul]
    have h01 : (u : R) * -(((u⁻¹ : Rˣ) : R) * b * ((v⁻¹ : Rˣ) : R)) + b * ((v⁻¹ : Rˣ) : R) = 0 := by
      linear_combination -b * ((v⁻¹ : Rˣ) : R) * (Units.mul_inv u)
    rw [h01]; simp [mat2_one]
  inv_val := by
    rw [mat2_mul]
    have h01 : ((u⁻¹ : Rˣ) : R) * b + -(((u⁻¹ : Rˣ) : R) * b * ((v⁻¹ : Rˣ) : R)) * (v : R) = 0 := by
      linear_combination -((u⁻¹ : Rˣ) : R) * b * (Units.inv_mul v)
    rw [h01]; simp [mat2_one]

private lemma upperTransvGL2_add {R : Type*} [CommRing R] (x y : R) :
    upperTransvGL2 x * upperTransvGL2 y = upperTransvGL2 (x + y) := by
  ext i j; change (mat2 (1 : R) x 0 1 * mat2 1 y 0 1) i j = mat2 1 (x + y) 0 1 i j
  rw [mat2_mul]; fin_cases i <;> fin_cases j <;> simp [mat2, add_comm]

private lemma commutator_diag_upperTransv {R : Type*} [CommRing R] (u : Rˣ) (x : R) :
    ⁅diagGL2 u 1, upperTransvGL2 x⁆ = upperTransvGL2 (((u : R) - 1) * x) := by
  rw [commutatorElement_def]; ext i j
  change (mat2 (u : R) 0 0 1 * mat2 1 x 0 1 * mat2 ((u⁻¹ : Rˣ) : R) 0 0 1 *
    mat2 1 (-x) 0 1) i j = mat2 1 (((u : R) - 1) * x) 0 1 i j
  rw [mat2_mul, mat2_mul, mat2_mul]; fin_cases i <;> fin_cases j <;> simp [mat2, sub_mul]; ring

private lemma commutator_diag_inv_lowerTransv {R : Type*} [CommRing R] (u : Rˣ) (x : R) :
    ⁅(diagGL2 u 1)⁻¹, lowerTransvGL2 x⁆ = lowerTransvGL2 (((u : R) - 1) * x) := by
  rw [commutatorElement_def, inv_inv]; ext i j
  change (mat2 ((u⁻¹ : Rˣ) : R) 0 0 1 * mat2 1 0 x 1 * mat2 (u : R) 0 0 1 *
    mat2 1 0 (-x) 1) i j = mat2 1 0 (((u : R) - 1) * x) 1 i j
  rw [mat2_mul, mat2_mul, mat2_mul]; fin_cases i <;> fin_cases j <;> simp [mat2, sub_mul]; ring

private lemma diag_sl2_eq_transv_prod {R : Type*} [CommRing R] (a : Rˣ) :
    diagGL2 a a⁻¹ = upperTransvGL2 ((a : R) - 1) * lowerTransvGL2 1 *
      upperTransvGL2 (((a⁻¹ : Rˣ) : R) - 1) * lowerTransvGL2 (-(a : R)) := by
  ext i j
  change mat2 (a : R) 0 0 ((a⁻¹ : Rˣ) : R) i j =
    (mat2 (1 : R) ((a : R) - 1) 0 1 * mat2 (1 : R) 0 1 1 *
      mat2 (1 : R) (((a⁻¹ : Rˣ) : R) - 1) 0 1 * mat2 (1 : R) 0 (-(a : R)) 1) i j
  rw [mat2_mul, mat2_mul, mat2_mul]
  have hmul : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := Units.mul_inv a
  fin_cases i <;> fin_cases j <;> dsimp [mat2]
  · linear_combination (a : R) * hmul
  · linear_combination -hmul
  · linear_combination hmul
  · ring

private lemma diag_sl2_eq_small_transv_prod {R : Type*} [CommRing R] (x y : R)
    (a : Rˣ) (ha : (a : R) = 1 + x * y) :
    diagGL2 a a⁻¹ = lowerTransvGL2 (-(y * ((a⁻¹ : Rˣ) : R))) * upperTransvGL2 x *
      lowerTransvGL2 y * upperTransvGL2 (-(x * ((a⁻¹ : Rˣ) : R))) := by
  ext i j
  change mat2 (a : R) 0 0 ((a⁻¹ : Rˣ) : R) i j =
    (mat2 (1 : R) 0 (-(y * ((a⁻¹ : Rˣ) : R))) 1 * mat2 (1 : R) x 0 1 *
      mat2 (1 : R) 0 y 1 * mat2 (1 : R) (-(x * ((a⁻¹ : Rˣ) : R))) 0 1) i j
  rw [mat2_mul, mat2_mul, mat2_mul]
  have hmul : (1 + x * y) * ((a⁻¹ : Rˣ) : R) = 1 := by rw [← ha, Units.mul_inv]
  fin_cases i <;> fin_cases j <;> dsimp [mat2]
  · linear_combination ha
  · linear_combination x * hmul
  · linear_combination y * hmul
  · linear_combination (1 - x * y * ((a⁻¹ : Rˣ) : R)) * hmul

private lemma sl2_bruhat_of_isUnit_topLeft {R : Type*} [CommRing R] (g : GL (Fin 2) R)
    (hdet : g.det = 1) (a : Rˣ) (ha : (a : R) = g.1 0 0) :
    g = lowerTransvGL2 (g.1 1 0 * ((a⁻¹ : Rˣ) : R)) * diagGL2 a a⁻¹ *
      upperTransvGL2 (((a⁻¹ : Rˣ) : R) * g.1 0 1) := by
  have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using congrArg Units.val hdet
  have hmul : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := Units.mul_inv a
  ext i j
  change g.1 i j = (mat2 (1 : R) 0 (g.1 1 0 * ((a⁻¹ : Rˣ) : R)) 1 *
    mat2 (a : R) 0 0 ((a⁻¹ : Rˣ) : R) * mat2 (1 : R) (((a⁻¹ : Rˣ) : R) * g.1 0 1) 0 1) i j
  rw [mat2_mul, mat2_mul]; fin_cases i <;> fin_cases j <;> dsimp [mat2]
  · linear_combination -ha
  · linear_combination -g.1 0 1 * hmul
  · linear_combination -g.1 1 0 * hmul
  · linear_combination ((a⁻¹ : Rˣ) : R) * hd - g.1 1 1 * hmul -
      g.1 1 0 * g.1 0 1 * ((a⁻¹ : Rˣ) : R) * hmul + g.1 1 1 * ((a⁻¹ : Rˣ) : R) * ha

/-! ### Positive-integer greatest common divisor -/

/-- The positive-integer greatest common divisor $\gcd(m, n) \in \mathbb{N}_+$. -/
def gcdPos (m n : ℕ+) : ℕ+ := ⟨Nat.gcd m n, Nat.gcd_pos_of_pos_left n m.pos⟩
theorem gcdPos_def (m n : ℕ+) :
    gcdPos m n = ⟨Nat.gcd m n, Nat.gcd_pos_of_pos_left n m.pos⟩ := by rfl
@[simp, grind =] theorem coe_gcdPos (m n : ℕ+) : (gcdPos m n : ℕ) = Nat.gcd m n := by rfl
theorem gcdPos_comm (m n : ℕ+) : gcdPos m n = gcdPos n m := Subtype.ext (Nat.gcd_comm m n)
theorem gcdPos_dvd_left (m n : ℕ+) : (gcdPos m n : ℕ) ∣ m := Nat.gcd_dvd_left m n
theorem gcdPos_dvd_right (m n : ℕ+) : (gcdPos m n : ℕ) ∣ n := Nat.gcd_dvd_right m n
@[simp] theorem gcdPos_self (n : ℕ+) : gcdPos n n = n := Subtype.ext (Nat.gcd_self n)
theorem gcdPos_eq_left_of_dvd {m n : ℕ+} (h : (m : ℕ) ∣ n) : gcdPos m n = m :=
  Subtype.ext (Nat.gcd_eq_left h)
theorem gcdPos_eq_right_of_dvd {m n : ℕ+} (h : (n : ℕ) ∣ m) : gcdPos m n = n :=
  Subtype.ext (Nat.gcd_eq_right h)

/-! ### Negative identity, scalar matrices, and unipotent Borel subgroups over commutative rings -/

section CommRingSubgroups

/-- The negative identity matrix $-I_2 \in \mathrm{GL}_2(R)$ over a commutative ring $R$. -/
def negIdGL2 (R : Type*) [CommRing R] : GL (Fin 2) R := -1

section
variable {R S : Type*} [CommRing R] [CommRing S]

theorem negIdGL2_def : negIdGL2 R = -1 := by rfl
@[simp, grind =] theorem val_negIdGL2 :
    ((negIdGL2 R : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = -1 := by rfl
@[simp] theorem negIdGL2_mul (g : GL (Fin 2) R) : negIdGL2 R * g = -g := neg_one_mul g
@[simp] theorem mul_negIdGL2 (g : GL (Fin 2) R) : g * negIdGL2 R = -g := mul_neg_one g
theorem negIdGL2_mul_self : negIdGL2 R * negIdGL2 R = 1 := by simp [negIdGL2_def]
@[simp] theorem map_negIdGL2 (f : R →+* S) :
    Matrix.GeneralLinearGroup.map f (negIdGL2 R) = negIdGL2 S := by
  ext i j
  change f ((-1 : Matrix (Fin 2) (Fin 2) R) i j) = (-1 : Matrix (Fin 2) (Fin 2) S) i j
  fin_cases i <;> fin_cases j <;> simp

/-- Enlargement $\langle H, -I_2 \rangle \le \mathrm{GL}_2(R)$ obtained by adjoining $-I_2$ to a
subgroup $H \le \mathrm{GL}_2(R)$. -/
def withNegIdGL2 (H : Subgroup (GL (Fin 2) R)) : Subgroup (GL (Fin 2) R) where
  carrier := {g | g ∈ H ∨ -g ∈ H}
  one_mem' := Or.inl H.one_mem
  mul_mem' {a b} ha hb := by
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl (H.mul_mem ha hb)
    · exact Or.inr (by simpa [mul_neg] using H.mul_mem ha hb)
    · exact Or.inr (by simpa [neg_mul] using H.mul_mem ha hb)
    · exact Or.inl (by simpa [neg_mul_neg] using H.mul_mem ha hb)
  inv_mem' {a} ha := by
    rcases ha with ha | ha
    · exact Or.inl (H.inv_mem ha)
    · exact Or.inr (by simpa [Units.inv_neg] using H.inv_mem ha)

theorem withNegIdGL2_def (H : Subgroup (GL (Fin 2) R)) :
    (withNegIdGL2 H : Set (GL (Fin 2) R)) = {g | g ∈ H ∨ -g ∈ H} := by rfl
@[simp, grind =] theorem mem_withNegIdGL2_iff {H : Subgroup (GL (Fin 2) R)} {g : GL (Fin 2) R} :
    g ∈ withNegIdGL2 H ↔ g ∈ H ∨ -g ∈ H := by rfl
theorem le_withNegIdGL2 (H : Subgroup (GL (Fin 2) R)) : H ≤ withNegIdGL2 H := fun _ ↦ Or.inl
theorem negIdGL2_mem_withNegIdGL2 (H : Subgroup (GL (Fin 2) R)) :
    negIdGL2 R ∈ withNegIdGL2 H := Or.inr (by simp [negIdGL2_def])
theorem withNegIdGL2_eq_self_of_negIdGL2_mem {H : Subgroup (GL (Fin 2) R)}
    (h : negIdGL2 R ∈ H) : withNegIdGL2 H = H := by
  refine le_antisymm ?_ (le_withNegIdGL2 H)
  rintro g (hg | hg)
  · exact hg
  · simpa [negIdGL2_mul] using H.mul_mem h hg
@[simp] theorem withNegIdGL2_idem (H : Subgroup (GL (Fin 2) R)) :
    withNegIdGL2 (withNegIdGL2 H) = withNegIdGL2 H :=
  withNegIdGL2_eq_self_of_negIdGL2_mem (negIdGL2_mem_withNegIdGL2 H)

/-- `withNegIdGL2 H` equals the subgroup join $H \sqcup \langle -I_2 \rangle$. -/
theorem withNegIdGL2_eq_sup (H : Subgroup (GL (Fin 2) R)) :
    withNegIdGL2 H = H ⊔ Subgroup.zpowers (negIdGL2 R) := by
  refine le_antisymm ?_ (sup_le (le_withNegIdGL2 H)
    (Subgroup.zpowers_le.mpr (negIdGL2_mem_withNegIdGL2 H)))
  rintro g (hg | hg)
  · exact Subgroup.mem_sup_left hg
  · simpa [negIdGL2_mul] using (H ⊔ Subgroup.zpowers (negIdGL2 R)).mul_mem
      (Subgroup.mem_sup_right (Subgroup.mem_zpowers (negIdGL2 R))) (Subgroup.mem_sup_left hg)

theorem comap_withNegIdGL2 (f : R →+* S) (H : Subgroup (GL (Fin 2) S)) :
    (withNegIdGL2 H).comap (Matrix.GeneralLinearGroup.map f) =
      withNegIdGL2 (H.comap (Matrix.GeneralLinearGroup.map f)) := by
  ext g
  have hmap_neg : Matrix.GeneralLinearGroup.map f (-g) = -(Matrix.GeneralLinearGroup.map f g) := by
    rw [← negIdGL2_mul, map_mul, map_negIdGL2, negIdGL2_mul]
  simp [Subgroup.mem_comap, mem_withNegIdGL2_iff, hmap_neg]

end

/-- The central subgroup $R^\times I_2 \le \mathrm{GL}_2(R)$ of invertible scalar matrices. -/
def scalarSubgroupGL2 (R : Type*) [CommRing R] : Subgroup (GL (Fin 2) R) :=
  (Units.map (Matrix.scalar (Fin 2) : R →+* Matrix (Fin 2) (Fin 2) R).toMonoidHom).range

section
variable {R : Type*} [CommRing R]

theorem scalarSubgroupGL2_def :
    scalarSubgroupGL2 R =
      (Units.map (Matrix.scalar (Fin 2) : R →+* Matrix (Fin 2) (Fin 2) R).toMonoidHom).range := by
  rfl
@[simp, grind =] theorem mem_scalarSubgroupGL2_iff {g : GL (Fin 2) R} :
    g ∈ scalarSubgroupGL2 R ↔ ∃ u : Rˣ, (g : Matrix (Fin 2) (Fin 2) R) =
      Matrix.scalar (Fin 2) (u : R) := by
  rw [scalarSubgroupGL2_def]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, hu ▸ rfl⟩, fun ⟨u, hu⟩ ↦ ⟨u, Units.ext hu.symm⟩⟩

/-- Every scalar matrix lies in the center of $\mathrm{GL}_2(R)$. -/
theorem scalarSubgroupGL2_le_center :
    scalarSubgroupGL2 R ≤ Subgroup.center (GL (Fin 2) R) := fun g hg ↦ by
  rw [Subgroup.mem_center_iff]
  rcases mem_scalarSubgroupGL2_iff.mp hg with ⟨u, hu⟩
  intro x; apply Units.ext
  change (x : Matrix (Fin 2) (Fin 2) R) * (g : Matrix (Fin 2) (Fin 2) R) =
    (g : Matrix (Fin 2) (Fin 2) R) * (x : Matrix (Fin 2) (Fin 2) R)
  rw [hu]; exact (Matrix.scalar_commute (u : R) (fun _ ↦ mul_comm _ _) _).symm

/-- The scalar subgroup $R^\times I_2$ is normal in $\mathrm{GL}_2(R)$. -/
instance instNormalScalarSubgroupGL2 : (scalarSubgroupGL2 R).Normal where
  conj_mem g hg h := by
    simpa [Subgroup.mem_center_iff.mp (scalarSubgroupGL2_le_center hg) h] using hg

theorem negIdGL2_mem_scalarSubgroupGL2 : negIdGL2 R ∈ scalarSubgroupGL2 R := by
  refine mem_scalarSubgroupGL2_iff.mpr ⟨-1, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar]

theorem scalarSubgroupGL2_le_upperTriangularSubgroup :
    scalarSubgroupGL2 R ≤ upperTriangularSubgroup R := fun _ hg ↦ by
  rcases mem_scalarSubgroupGL2_iff.mp hg with ⟨u, hu⟩
  rw [mem_upperTriangularSubgroup_iff, hu]; simp [Matrix.scalar]

end

/-- The unipotent Borel subgroup
$B_1(R) = \{\begin{psmallmatrix} 1 & b \\ 0 & c \end{psmallmatrix} : b \in R, c \in R^\times\}
\le \mathrm{GL}_2(R)$. -/
def unipotentBorelGL2 (R : Type*) [CommRing R] : Subgroup (GL (Fin 2) R) where
  carrier := {g | g.1 1 0 = 0 ∧ g.1 0 0 = 1}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] at ha hb ⊢
    exact ⟨by rw [ha.1, hb.1, zero_mul, mul_zero, add_zero],
      by rw [ha.2, hb.2, hb.1, mul_one, mul_zero, add_zero]⟩
  inv_mem' {a} ha := by
    have hinv_ut : a⁻¹.1 1 0 = 0 :=
      mem_upperTriangularSubgroup_iff.mp
        ((upperTriangularSubgroup R).inv_mem (mem_upperTriangularSubgroup_iff.mpr ha.1))
    have hmul00 : (a⁻¹.1 * a.1) 0 0 = 1 := by rw [Units.inv_mul]; rfl
    rw [Matrix.mul_apply, Fin.sum_univ_two, ha.2, ha.1, mul_one, mul_zero, add_zero] at hmul00
    exact ⟨hinv_ut, hmul00⟩

section
variable {R : Type*} [CommRing R]

theorem unipotentBorelGL2_def :
    (unipotentBorelGL2 R : Set (GL (Fin 2) R)) = {g | g.1 1 0 = 0 ∧ g.1 0 0 = 1} := by rfl
@[simp, grind =] theorem mem_unipotentBorelGL2_iff {g : GL (Fin 2) R} :
    g ∈ unipotentBorelGL2 R ↔ g.1 1 0 = 0 ∧ g.1 0 0 = 1 := by rfl
theorem unipotentBorelGL2_le_upperTriangularSubgroup :
    unipotentBorelGL2 R ≤ upperTriangularSubgroup R := fun _ hg ↦ hg.1

end

end CommRingSubgroups

/-! ### Projections and Chinese remainder product decompositions -/

section ProjectionsAndDecomposition

/-- Modulo-$n$ reduction $\pi_n : \mathrm{GL}_2(\widehat{\mathbb{Z}}) \to
\mathrm{GL}_2(\mathbb{Z} / n\mathbb{Z})$. -/
def gl2ZHatProj (n : ℕ+) : GL (Fin 2) (Additive zHat.{u}) →* GL (Fin 2) (ZMod n) :=
  Matrix.GeneralLinearGroup.map (zHat.toZMod.{u} n)
theorem gl2ZHatProj_def (n : ℕ+) :
    gl2ZHatProj.{u} n = Matrix.GeneralLinearGroup.map (zHat.toZMod.{u} n) := by rfl
@[simp, grind =] theorem gl2ZHatProj_apply_entry (n : ℕ+)
    (g : GL (Fin 2) (Additive zHat.{u})) (i j : Fin 2) :
    (gl2ZHatProj.{u} n g).1 i j = zHat.toZMod.{u} n (g.1 i j) := by rfl

/-- Divisibility compatibility of `gl2ZHatProj` along $m \mid n$. -/
theorem map_castHom_comp_gl2ZHatProj {m n : ℕ+} (h : (m : ℕ) ∣ n) :
    (Matrix.GeneralLinearGroup.map (ZMod.castHom h (ZMod m))).comp (gl2ZHatProj.{u} n) =
      gl2ZHatProj.{u} m := by
  rw [gl2ZHatProj_def, gl2ZHatProj_def, ← Matrix.GeneralLinearGroup.map_comp,
    zHat.castHom_comp_toZMod h]

theorem ker_gl2ZHatProj_le_of_dvd {m n : ℕ+} (h : (m : ℕ) ∣ n) :
    (gl2ZHatProj.{u} n).ker ≤ (gl2ZHatProj.{u} m).ker := fun g hg ↦ by
  rw [MonoidHom.mem_ker] at hg ⊢
  rw [← map_castHom_comp_gl2ZHatProj.{u} h, MonoidHom.comp_apply, hg, map_one]

@[simp] theorem ker_gl2ZHatProj_one : (gl2ZHatProj.{u} 1).ker = ⊤ := by
  have : Subsingleton (ZMod (1 : ℕ+)) := by change Subsingleton (ZMod 1); infer_instance
  ext g; simp only [MonoidHom.mem_ker, Subgroup.mem_top, iff_true]
  ext i j; exact Subsingleton.elim _ _

/-- Modulo-$n$ reduction $\pi'_n : \mathrm{SL}_2(\widehat{\mathbb{Z}}) \to
\mathrm{SL}_2(\mathbb{Z} / n\mathbb{Z})$. -/
def sl2ZHatProj (n : ℕ+) :
    Matrix.SpecialLinearGroup (Fin 2) (Additive zHat.{u}) →*
      Matrix.SpecialLinearGroup (Fin 2) (ZMod n) :=
  Matrix.SpecialLinearGroup.map (zHat.toZMod.{u} n)
theorem sl2ZHatProj_def (n : ℕ+) :
    sl2ZHatProj.{u} n = Matrix.SpecialLinearGroup.map (zHat.toZMod.{u} n) := by rfl
@[simp, grind =] theorem sl2ZHatProj_apply_entry (n : ℕ+)
    (g : Matrix.SpecialLinearGroup (Fin 2) (Additive zHat.{u})) (i j : Fin 2) :
    (sl2ZHatProj.{u} n g).1 i j = zHat.toZMod.{u} n (g.1 i j) := by rfl

/-- Divisibility compatibility of `sl2ZHatProj` along $m \mid n$. -/
theorem map_castHom_comp_sl2ZHatProj {m n : ℕ+} (h : (m : ℕ) ∣ n) :
    (Matrix.SpecialLinearGroup.map (ZMod.castHom h (ZMod m))).comp (sl2ZHatProj.{u} n) =
      sl2ZHatProj.{u} m := by
  ext g i j
  change ZMod.castHom h (ZMod m) (zHat.toZMod.{u} n (g.1 i j)) = zHat.toZMod.{u} m (g.1 i j)
  rw [ZMod.castHom_apply, zHat.cast_toZMod h]

theorem ker_sl2ZHatProj_le_of_dvd {m n : ℕ+} (h : (m : ℕ) ∣ n) :
    (sl2ZHatProj.{u} n).ker ≤ (sl2ZHatProj.{u} m).ker := fun g hg ↦ by
  rw [MonoidHom.mem_ker] at hg ⊢
  rw [← map_castHom_comp_sl2ZHatProj.{u} h, MonoidHom.comp_apply, hg, map_one]

@[simp] theorem ker_sl2ZHatProj_one : (sl2ZHatProj.{u} 1).ker = ⊤ := by
  have : Subsingleton (ZMod (1 : ℕ+)) := by change Subsingleton (ZMod 1); infer_instance
  ext g; simp only [MonoidHom.mem_ker, Subgroup.mem_top, iff_true]
  ext i j; exact Subsingleton.elim _ _

theorem gl2ZHatProj_comp_toGL (n : ℕ+) :
    (gl2ZHatProj.{u} n).comp Matrix.SpecialLinearGroup.toGL =
      Matrix.SpecialLinearGroup.toGL.comp (sl2ZHatProj.{u} n) := by ext g i j; rfl

private def liftPiPadicMatrix (f : ∀ ℓ : Nat.Primes, Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) :
    Matrix (Fin 2) (Fin 2) (Additive zHat.{u}) :=
  Matrix.of fun i j ↦ zHat.ringEquivPiPadicInt.{u}.symm fun ℓ ↦ f ℓ i j

private lemma component_liftPiPadicMatrix (f : ∀ ℓ : Nat.Primes, Matrix (Fin 2) (Fin 2) ℤ_[ℓ])
    (ℓ : Nat.Primes) (i j : Fin 2) :
    zHat.component (ℓ : ℕ) (liftPiPadicMatrix.{u} f i j) = f ℓ i j := by simp [liftPiPadicMatrix]

private lemma liftPiPadicMatrix_mul (f g : ∀ ℓ : Nat.Primes, Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) :
    liftPiPadicMatrix.{u} f * liftPiPadicMatrix.{u} g =
      liftPiPadicMatrix.{u} fun ℓ ↦ f ℓ * g ℓ :=
  Matrix.ext fun i j ↦ zHat.ext_of_component fun p hp ↦ by
    let ℓ : Nat.Primes := ⟨p, hp.out⟩
    have hc (M : ∀ q : Nat.Primes, Matrix (Fin 2) (Fin 2) ℤ_[q]) (a b : Fin 2) :
        zHat.component p (liftPiPadicMatrix.{u} M a b) = M ℓ a b :=
      component_liftPiPadicMatrix.{u} M ℓ a b
    simp only [Matrix.mul_apply, map_sum, map_mul, hc]

private lemma liftPiPadicMatrix_one : liftPiPadicMatrix.{u} (fun _ ↦ 1) = 1 :=
  Matrix.ext fun i j ↦ zHat.ext_of_component fun p hp ↦ by
    rw [component_liftPiPadicMatrix.{u} _ ⟨p, hp.out⟩]
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.one_apply_ne h]

/-- Chinese remainder product isomorphism
$\mathrm{GL}_2(\widehat{\mathbb{Z}}) \simeq \prod_{\ell} \mathrm{GL}_2(\mathbb{Z}_\ell)$. -/
def gl2ZHatEquivPiPadic :
    GL (Fin 2) (Additive zHat.{u}) ≃* ∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ] where
  toFun g ℓ := Matrix.GeneralLinearGroup.map (zHat.component.{u} (ℓ : ℕ)) g
  invFun f :=
    { val := liftPiPadicMatrix.{u} fun ℓ ↦ (f ℓ).1
      inv := liftPiPadicMatrix.{u} fun ℓ ↦ (f ℓ)⁻¹.1
      val_inv := by
        rw [liftPiPadicMatrix_mul]; simpa [Units.mul_inv] using liftPiPadicMatrix_one.{u}
      inv_val := by
        rw [liftPiPadicMatrix_mul]; simpa [Units.inv_mul] using liftPiPadicMatrix_one.{u} }
  left_inv g := Units.ext <| Matrix.ext fun i j ↦ zHat.ext_of_component fun p hp ↦
    component_liftPiPadicMatrix.{u} _ ⟨p, hp.out⟩ i j
  right_inv f := funext fun ℓ ↦ Units.ext <| Matrix.ext fun i j ↦
    component_liftPiPadicMatrix.{u} (fun q ↦ (f q).1) ℓ i j
  map_mul' g₁ g₂ := funext fun ℓ ↦
    map_mul (Matrix.GeneralLinearGroup.map (zHat.component.{u} (ℓ : ℕ))) g₁ g₂

@[simp, grind =] theorem gl2ZHatEquivPiPadic_apply (g : GL (Fin 2) (Additive zHat.{u}))
    (ℓ : Nat.Primes) :
    gl2ZHatEquivPiPadic.{u} g ℓ =
      Matrix.GeneralLinearGroup.map (zHat.component.{u} (ℓ : ℕ)) g := by rfl
@[simp] theorem gl2ZHatEquivPiPadic_symm_component (f : ∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ])
    (ℓ : Nat.Primes) :
    Matrix.GeneralLinearGroup.map (zHat.component.{u} (ℓ : ℕ))
      (gl2ZHatEquivPiPadic.{u}.symm f) = f ℓ :=
  congr_fun (gl2ZHatEquivPiPadic.{u}.apply_symm_apply f) ℓ
@[simp] theorem gl2ZHatEquivPiPadic_symm_entry (f : ∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ])
    (i j : Fin 2) :
    (gl2ZHatEquivPiPadic.{u}.symm f).1 i j =
      zHat.ringEquivPiPadicInt.{u}.symm fun ℓ ↦ (f ℓ).1 i j := by rfl

/-- Chinese remainder product isomorphism
$\mathrm{SL}_2(\widehat{\mathbb{Z}}) \simeq \prod_{\ell} \mathrm{SL}_2(\mathbb{Z}_\ell)$. -/
def sl2ZHatEquivPiPadic :
    Matrix.SpecialLinearGroup (Fin 2) (Additive zHat.{u}) ≃*
      ∀ ℓ : Nat.Primes, Matrix.SpecialLinearGroup (Fin 2) ℤ_[ℓ] where
  toFun g ℓ := Matrix.SpecialLinearGroup.map (zHat.component.{u} (ℓ : ℕ)) g
  invFun f :=
    ⟨liftPiPadicMatrix.{u} fun ℓ ↦ (f ℓ).1, zHat.ext_of_component fun p hp ↦ by
      let ℓ : Nat.Primes := ⟨p, hp.out⟩
      have hc (a b : Fin 2) :
          zHat.component p (liftPiPadicMatrix.{u} (fun q ↦ (f q).1) a b) = (f ℓ).1 a b :=
        component_liftPiPadicMatrix.{u} (fun q ↦ (f q).1) ℓ a b
      have hdet :
          zHat.component p (liftPiPadicMatrix.{u} (fun q ↦ (f q).1)).det = (f ℓ).1.det := by
        simp only [Matrix.det_fin_two, map_sub, map_mul, hc]
      rw [hdet, (f ℓ).prop, map_one]⟩
  left_inv g := Subtype.ext <| Matrix.ext fun i j ↦ zHat.ext_of_component fun p hp ↦
    component_liftPiPadicMatrix.{u} _ ⟨p, hp.out⟩ i j
  right_inv f := funext fun ℓ ↦ Subtype.ext <| Matrix.ext fun i j ↦
    component_liftPiPadicMatrix.{u} (fun q ↦ (f q).1) ℓ i j
  map_mul' g₁ g₂ := funext fun ℓ ↦
    map_mul (Matrix.SpecialLinearGroup.map (zHat.component.{u} (ℓ : ℕ))) g₁ g₂

@[simp, grind =] theorem sl2ZHatEquivPiPadic_apply
    (g : Matrix.SpecialLinearGroup (Fin 2) (Additive zHat.{u})) (ℓ : Nat.Primes) :
    sl2ZHatEquivPiPadic.{u} g ℓ =
      Matrix.SpecialLinearGroup.map (zHat.component.{u} (ℓ : ℕ)) g := by rfl
@[simp] theorem sl2ZHatEquivPiPadic_symm_component
    (f : ∀ ℓ : Nat.Primes, Matrix.SpecialLinearGroup (Fin 2) ℤ_[ℓ]) (ℓ : Nat.Primes) :
    Matrix.SpecialLinearGroup.map (zHat.component.{u} (ℓ : ℕ))
      (sl2ZHatEquivPiPadic.{u}.symm f) = f ℓ :=
  congr_fun (sl2ZHatEquivPiPadic.{u}.apply_symm_apply f) ℓ
theorem gl2ZHatEquivPiPadic_toGL (g : Matrix.SpecialLinearGroup (Fin 2) (Additive zHat.{u}))
    (ℓ : Nat.Primes) :
    gl2ZHatEquivPiPadic.{u} (Matrix.SpecialLinearGroup.toGL g) ℓ =
      Matrix.SpecialLinearGroup.toGL (sl2ZHatEquivPiPadic.{u} g ℓ) := by ext i j; rfl

/-- Surjectivity of $\widehat{\mathbb{Z}}^\times \to (\mathbb{Z}/n\mathbb{Z})^\times$ for every
positive integer $n$. -/
theorem toZMod_units_surjective (n : ℕ+) :
    Function.Surjective (Units.map (zHat.toZMod.{u} n).toMonoidHom) := fun u ↦ by
  have hex : ∀ ℓ : Nat.Primes, ∃ v : ℤ_[ℓ]ˣ,
      PadicInt.toZModPow ((n : ℕ).factorization ℓ) (v : ℤ_[ℓ]) = ZMod.cast (u : ZMod n) := by
    intro ℓ; set k : ℕ := (n : ℕ).factorization ℓ
    by_cases hk : k = 0
    · refine ⟨1, ?_⟩
      have : Subsingleton (ZMod ((ℓ : ℕ) ^ k)) := by rw [hk, pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    · have hord : (ℓ : ℕ) ^ k ∣ (n : ℕ) := Nat.ordProj_dvd n ℓ
      let uℓ : (ZMod ((ℓ : ℕ) ^ k))ˣ := ZMod.unitsMap hord u
      let x : ℤ_[ℓ] := ((uℓ : ZMod ((ℓ : ℕ) ^ k)).val : ℤ_[ℓ])
      have hx_mod : PadicInt.toZModPow k x = (uℓ : ZMod ((ℓ : ℕ) ^ k)) := by simp [x]
      have hx_unit : IsUnit x := by
        by_contra hnot
        have hz1 : PadicInt.toZModPow 1 x = 0 := (PadicInt.toZModPow_eq_zero_iff_dvd 1 x).mpr
          (by simpa using (PadicInt.norm_lt_one_iff_dvd x).mp (PadicInt.not_isUnit_iff.mp hnot))
        have h1le : 1 ≤ k := Nat.pos_of_ne_zero hk
        have hcast : (ZMod.cast (uℓ : ZMod ((ℓ : ℕ) ^ k)) : ZMod ((ℓ : ℕ) ^ 1)) = 0 := by
          rw [← hx_mod, PadicInt.cast_toZModPow 1 k h1le, hz1]
        have hu1 : IsUnit (ZMod.cast (uℓ : ZMod ((ℓ : ℕ) ^ k)) : ZMod ((ℓ : ℕ) ^ 1)) := by
          simpa [ZMod.castHom_apply] using
            uℓ.isUnit.map (ZMod.castHom (pow_dvd_pow (ℓ : ℕ) h1le) (ZMod ((ℓ : ℕ) ^ 1)))
        rw [hcast] at hu1
        have : Nontrivial (ZMod ((ℓ : ℕ) ^ 1)) :=
          ZMod.nontrivial_iff.mpr (by simpa using ℓ.2.ne_one)
        exact not_isUnit_zero hu1
      exact ⟨hx_unit.unit, by simpa [uℓ, ZMod.unitsMap_def, ZMod.castHom_apply] using hx_mod⟩
  choose f hf using hex
  refine ⟨zHat.unitsEquivPiPadicInt.{u}.symm f, Units.ext ?_⟩
  refine ZMod.eq_of_forall_cast_eq_of_prime_pow_dvd fun p k hp _ hpk ↦ ?_
  have : Fact p.Prime := ⟨hp⟩; let ℓ : Nat.Primes := ⟨p, hp⟩
  have hk_le : k ≤ (n : ℕ).factorization ℓ := (hp.pow_dvd_iff_le_factorization n.ne_zero).mp hpk
  have h1 :
      (ZMod.cast (zHat.toZMod.{u} n (zHat.unitsEquivPiPadicInt.{u}.symm f : Additive zHat.{u})) :
        ZMod (p ^ k)) = PadicInt.toZModPow k (f ℓ : ℤ_[ℓ]) := by
    rw [zHat.cast_toZMod_eq_toZModPow_component n hpk,
      zHat.component_unitsEquivPiPadicInt_symm.{u} f ℓ]
  have h2 : PadicInt.toZModPow k (f ℓ : ℤ_[ℓ]) = (ZMod.cast (u : ZMod n) : ZMod (p ^ k)) := by
    rw [← PadicInt.cast_toZModPow k ((n : ℕ).factorization ℓ) hk_le (f ℓ : ℤ_[ℓ]), hf ℓ]
    have hcomp := RingHom.congr_fun
      (ZMod.castHom_comp (pow_dvd_pow p hk_le) (Nat.ordProj_dvd n p)) (u : ZMod n)
    rw [RingHom.comp_apply, ZMod.castHom_apply, ZMod.castHom_apply, ZMod.castHom_apply] at hcomp
    exact hcomp
  simpa [Units.coe_map] using h1.trans h2

/-- Surjectivity of $\pi'_n : \mathrm{SL}_2(\widehat{\mathbb{Z}}) \to
\mathrm{SL}_2(\mathbb{Z} / n\mathbb{Z})$. -/
theorem sl2ZHatProj_surjective (n : ℕ+) : Function.Surjective (sl2ZHatProj.{u} n) := by
  have hcomp :
      (sl2ZHatProj.{u} n).comp
        (Matrix.SpecialLinearGroup.map (Int.castRingHom (Additive zHat.{u}))) =
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) := by
    ext g i j
    change zHat.toZMod.{u} n ((g.1 i j : ℤ) : Additive zHat.{u}) = ((g.1 i j : ℤ) : ZMod n); simp
  have hsurj : Function.Surjective ((sl2ZHatProj.{u} n).comp
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (Additive zHat.{u})))) := by
    rw [hcomp]; exact Matrix.SpecialLinearGroup.map_intCast_zmod_surjective
  exact Function.Surjective.of_comp hsurj

/-- Surjectivity of $\pi_n : \mathrm{GL}_2(\widehat{\mathbb{Z}}) \to
\mathrm{GL}_2(\mathbb{Z} / n\mathbb{Z})$. -/
theorem gl2ZHatProj_surjective (n : ℕ+) : Function.Surjective (gl2ZHatProj.{u} n) := fun g ↦ by
  obtain ⟨u, hu⟩ := toZMod_units_surjective.{u} n g.det
  let dHat : GL (Fin 2) (Additive zHat.{u}) := diagGL2 u 1
  let dMod : GL (Fin 2) (ZMod n) := diagGL2 g.det 1
  have hd_map : gl2ZHatProj.{u} n dHat = dMod := by
    ext i j
    have hu_val : zHat.toZMod.{u} n (u : Additive zHat.{u}) = (g.det : ZMod n) :=
      congrArg Units.val hu
    fin_cases i <;> fin_cases j <;> simp [dHat, dMod, diagGL2, mat2, hu_val]
  have hdet1 : (dMod⁻¹ * g).det = 1 := by
    rw [map_mul, map_inv, det_diagGL2, mul_one, inv_mul_cancel]
  obtain ⟨sHat, hsHat⟩ := sl2ZHatProj_surjective.{u} n
    (⟨(dMod⁻¹ * g).1, congrArg Units.val hdet1⟩ : Matrix.SpecialLinearGroup (Fin 2) (ZMod n))
  refine ⟨dHat * Matrix.SpecialLinearGroup.toGL sHat, ?_⟩
  rw [map_mul, hd_map]
  have htoGL : gl2ZHatProj.{u} n (Matrix.SpecialLinearGroup.toGL sHat) = dMod⁻¹ * g := by
    have h1 := DFunLike.congr_fun (gl2ZHatProj_comp_toGL.{u} n) sHat
    simp only [MonoidHom.comp_apply] at h1; rw [h1, hsHat]; ext i j; rfl
  rw [htoGL, mul_inv_cancel_left]

end ProjectionsAndDecomposition

/-! ### Kernel product theorem $(\ker \pi_n)(\ker \pi_m) = \ker \pi_{\gcd(m, n)}$ -/

section KernelProduct

/-- Componentwise characterization of $\ker \pi_n \le \mathrm{GL}_2(\widehat{\mathbb{Z}})$. -/
theorem mem_ker_gl2ZHatProj_iff_forall_prime_pow (n : ℕ+)
    (g : GL (Fin 2) (Additive zHat.{u})) :
    g ∈ (gl2ZHatProj.{u} n).ker ↔
      ∀ ℓ : Nat.Primes,
        Matrix.GeneralLinearGroup.map (PadicInt.toZModPow ((n : ℕ).factorization ℓ))
          (gl2ZHatEquivPiPadic.{u} g ℓ) = 1 := by
  constructor
  · intro hg ℓ; rw [MonoidHom.mem_ker] at hg; ext i j
    have hord : (ℓ : ℕ) ^ ((n : ℕ).factorization ℓ) ∣ (n : ℕ) := Nat.ordProj_dvd n ℓ
    have hij : zHat.toZMod.{u} n (g.1 i j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod n)) i j := by
      simpa using congrArg (fun M : GL (Fin 2) (ZMod n) ↦ M.1 i j) hg
    change PadicInt.toZModPow ((n : ℕ).factorization ℓ) (zHat.component (ℓ : ℕ) (g.1 i j)) =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod ((ℓ : ℕ) ^ ((n : ℕ).factorization ℓ)))) i j
    rw [← zHat.cast_toZMod_eq_toZModPow_component n hord (g.1 i j), hij]
    by_cases h : i = j
    · subst h; simpa using zmod_cast_one hord
    · simp [Matrix.one_apply_ne h]
  · intro h; rw [MonoidHom.mem_ker]; ext i j
    change zHat.toZMod.{u} n (g.1 i j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod n)) i j
    refine ZMod.eq_of_forall_cast_eq_of_prime_pow_dvd fun p k hp _ hpk ↦ ?_
    have : Fact p.Prime := ⟨hp⟩; let ℓ : Nat.Primes := ⟨p, hp⟩
    have hk_le : k ≤ (n : ℕ).factorization ℓ := (hp.pow_dvd_iff_le_factorization n.ne_zero).mp hpk
    rw [zHat.cast_toZMod_eq_toZModPow_component n hpk (g.1 i j),
      ← PadicInt.cast_toZModPow k ((n : ℕ).factorization ℓ) hk_le]
    have hℓ := congrArg
      (fun M : GL (Fin 2) (ZMod ((ℓ : ℕ) ^ ((n : ℕ).factorization ℓ))) ↦ M.1 i j) (h ℓ)
    change PadicInt.toZModPow ((n : ℕ).factorization ℓ) (zHat.component p (g.1 i j)) =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ ((n : ℕ).factorization ℓ)))) i j at hℓ
    rw [hℓ]
    by_cases hij : i = j
    · subst hij; simpa using (zmod_cast_one (pow_dvd_pow p hk_le)).trans (zmod_cast_one hpk).symm
    · simp [Matrix.one_apply_ne hij]

/-- Componentwise characterization of $\ker \pi'_n \le \mathrm{SL}_2(\widehat{\mathbb{Z}})$. -/
theorem mem_ker_sl2ZHatProj_iff_forall_prime_pow (n : ℕ+)
    (g : Matrix.SpecialLinearGroup (Fin 2) (Additive zHat.{u})) :
    g ∈ (sl2ZHatProj.{u} n).ker ↔
      ∀ ℓ : Nat.Primes,
        Matrix.SpecialLinearGroup.map (PadicInt.toZModPow ((n : ℕ).factorization ℓ))
          (sl2ZHatEquivPiPadic.{u} g ℓ) = 1 := by
  have hmem : g ∈ (sl2ZHatProj.{u} n).ker ↔
      Matrix.SpecialLinearGroup.toGL g ∈ (gl2ZHatProj.{u} n).ker := by
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    have h1 := DFunLike.congr_fun (gl2ZHatProj_comp_toGL.{u} n) g
    simp only [MonoidHom.comp_apply] at h1; rw [h1]
    exact ⟨fun h ↦ by rw [h, map_one],
      fun h ↦ Matrix.SpecialLinearGroup.toGL_injective (by simpa using h)⟩
  rw [hmem, mem_ker_gl2ZHatProj_iff_forall_prime_pow]
  refine forall_congr' fun ℓ ↦ ?_; rw [gl2ZHatEquivPiPadic_toGL]
  constructor
  · intro h; ext i j; exact congrArg
      (fun M : GL (Fin 2) (ZMod ((ℓ : ℕ) ^ ((n : ℕ).factorization ℓ))) ↦ M.1 i j) h
  · intro h; ext i j; exact congrArg
      (fun M : Matrix.SpecialLinearGroup (Fin 2) (ZMod ((ℓ : ℕ) ^ ((n : ℕ).factorization ℓ))) ↦
        M.1 i j) h

private lemma pi_ker_mul_eq_gcd {G : Type*} [Group G] {F : Nat.Primes → Type*}
    [∀ ℓ, Group (F ℓ)] (e : G ≃* ∀ ℓ : Nat.Primes, F ℓ)
    (K : ℕ+ → Subgroup G) (P : ∀ ℓ : Nat.Primes, ℕ → F ℓ → Prop) (hP1 : ∀ ℓ k, P ℓ k 1)
    (hK_le : ∀ {a b : ℕ+}, (a : ℕ) ∣ b → K b ≤ K a)
    (hK_iff : ∀ (k : ℕ+) (g : G), g ∈ K k ↔ ∀ ℓ : Nat.Primes, P ℓ ((k : ℕ).factorization ℓ) (e g ℓ))
    (m n : ℕ+) : (K n : Set G) * (K m : Set G) = (K (gcdPos m n) : Set G) := by
  ext g; constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact (K (gcdPos m n)).mul_mem (hK_le (gcdPos_dvd_right m n) ha)
      (hK_le (gcdPos_dvd_left m n) hb)
  · intro hg; rw [SetLike.mem_coe, hK_iff] at hg; classical
    let aFam : ∀ ℓ, F ℓ := fun ℓ ↦
      if (n : ℕ).factorization ℓ ≤ (m : ℕ).factorization ℓ then e g ℓ else 1
    let bFam : ∀ ℓ, F ℓ := fun ℓ ↦
      if (n : ℕ).factorization ℓ ≤ (m : ℕ).factorization ℓ then 1 else e g ℓ
    refine ⟨e.symm aFam, (hK_iff n _).mpr fun ℓ ↦ ?_, e.symm bFam, (hK_iff m _).mpr fun ℓ ↦ ?_, ?_⟩
    · rw [congr_fun (e.apply_symm_apply aFam) ℓ]; dsimp only [aFam]; split_ifs with hle
      · have hmin : (gcdPos m n : ℕ).factorization ℓ = (n : ℕ).factorization ℓ := by
          rw [coe_gcdPos, Nat.factorization_gcd m.ne_zero n.ne_zero, Finsupp.inf_apply,
            min_eq_right hle]
        have hgℓ := hg ℓ; rw [hmin] at hgℓ; exact hgℓ
      · exact hP1 ℓ _
    · rw [congr_fun (e.apply_symm_apply bFam) ℓ]; dsimp only [bFam]; split_ifs with hle
      · exact hP1 ℓ _
      · have hmin : (gcdPos m n : ℕ).factorization ℓ = (m : ℕ).factorization ℓ := by
          rw [coe_gcdPos, Nat.factorization_gcd m.ne_zero n.ne_zero, Finsupp.inf_apply,
            min_eq_left (le_of_not_ge hle)]
        have hgℓ := hg ℓ; rw [hmin] at hgℓ; exact hgℓ
    · apply e.injective; funext ℓ
      rw [map_mul, Pi.mul_apply, congr_fun (e.apply_symm_apply aFam) ℓ,
        congr_fun (e.apply_symm_apply bFam) ℓ]; dsimp only [aFam, bFam]; split_ifs <;> simp

/-- **Kernel product theorem in $\mathrm{GL}_2(\widehat{\mathbb{Z}})$ (set product form)**:
$(\ker \pi_n)(\ker \pi_m) = \ker \pi_{\gcd(m, n)}$. -/
theorem ker_gl2ZHatProj_mul_ker_gl2ZHatProj (m n : ℕ+) :
    ((gl2ZHatProj.{u} n).ker : Set (GL (Fin 2) (Additive zHat.{u}))) *
        ((gl2ZHatProj.{u} m).ker : Set (GL (Fin 2) (Additive zHat.{u}))) =
      ((gl2ZHatProj.{u} (gcdPos m n)).ker : Set (GL (Fin 2) (Additive zHat.{u}))) :=
  pi_ker_mul_eq_gcd gl2ZHatEquivPiPadic.{u} (fun k ↦ (gl2ZHatProj.{u} k).ker)
    (fun _ k x ↦ Matrix.GeneralLinearGroup.map (PadicInt.toZModPow k) x = 1)
    (fun _ _ ↦ map_one _) ker_gl2ZHatProj_le_of_dvd mem_ker_gl2ZHatProj_iff_forall_prime_pow m n

/-- **Kernel product theorem in $\mathrm{GL}_2(\widehat{\mathbb{Z}})$ (subgroup join form)**:
$\ker \pi_n \sqcup \ker \pi_m = \ker \pi_{\gcd(m, n)}$. -/
theorem ker_gl2ZHatProj_sup_ker_gl2ZHatProj (m n : ℕ+) :
    (gl2ZHatProj.{u} n).ker ⊔ (gl2ZHatProj.{u} m).ker = (gl2ZHatProj.{u} (gcdPos m n)).ker :=
  SetLike.coe_injective <| by
    rw [Subgroup.normal_mul]; exact ker_gl2ZHatProj_mul_ker_gl2ZHatProj m n

/-- **Kernel product theorem in $\mathrm{SL}_2(\widehat{\mathbb{Z}})$ (set product form)**:
$(\ker \pi'_n)(\ker \pi'_m) = \ker \pi'_{\gcd(m, n)}$. -/
theorem ker_sl2ZHatProj_mul_ker_sl2ZHatProj (m n : ℕ+) :
    ((sl2ZHatProj.{u} n).ker : Set (Matrix.SpecialLinearGroup (Fin 2) (Additive zHat.{u}))) *
        ((sl2ZHatProj.{u} m).ker : Set (Matrix.SpecialLinearGroup (Fin 2) (Additive zHat.{u}))) =
      ((sl2ZHatProj.{u} (gcdPos m n)).ker :
        Set (Matrix.SpecialLinearGroup (Fin 2) (Additive zHat.{u}))) :=
  pi_ker_mul_eq_gcd sl2ZHatEquivPiPadic.{u} (fun k ↦ (sl2ZHatProj.{u} k).ker)
    (fun _ k x ↦ Matrix.SpecialLinearGroup.map (PadicInt.toZModPow k) x = 1)
    (fun _ _ ↦ map_one _) ker_sl2ZHatProj_le_of_dvd mem_ker_sl2ZHatProj_iff_forall_prime_pow m n

/-- **Kernel product theorem in $\mathrm{SL}_2(\widehat{\mathbb{Z}})$ (subgroup join form)**:
$\ker \pi'_n \sqcup \ker \pi'_m = \ker \pi'_{\gcd(m, n)}$. -/
theorem ker_sl2ZHatProj_sup_ker_sl2ZHatProj (m n : ℕ+) :
    (sl2ZHatProj.{u} n).ker ⊔ (sl2ZHatProj.{u} m).ker = (sl2ZHatProj.{u} (gcdPos m n)).ker :=
  SetLike.coe_injective <| by
    rw [Subgroup.normal_mul]; exact ker_sl2ZHatProj_mul_ker_sl2ZHatProj m n

end KernelProduct

/-! ### Minimal level helper for congruence families (private) -/

private def minPosLevel {G : Type*} [Group G] (K : ℕ+ → Subgroup G) (H : Subgroup G) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, ∃ hm : 0 < m, K ⟨m, hm⟩ ≤ H then Nat.find h else 0
private lemma minPosLevel_pos_iff {G : Type*} [Group G] {K : ℕ+ → Subgroup G} {H : Subgroup G} :
    0 < minPosLevel K H ↔ ∃ n : ℕ+, K n ≤ H := by
  classical
  dsimp only [minPosLevel]; split_ifs with h
  · exact ⟨fun _ ↦ let ⟨m, hm, hle⟩ := h; ⟨⟨m, hm⟩, hle⟩, fun _ ↦ (Nat.find_spec h).1⟩
  · exact ⟨fun h0 ↦ (Nat.lt_irrefl 0 h0).elim, fun ⟨n, hn⟩ ↦ (h ⟨(n : ℕ), n.pos, hn⟩).elim⟩
private lemma minPosLevel_spec {G : Type*} [Group G] {K : ℕ+ → Subgroup G} {H : Subgroup G}
    (h : ∃ n : ℕ+, K n ≤ H) : K ⟨minPosLevel K H, minPosLevel_pos_iff.mpr h⟩ ≤ H := by
  classical
  obtain ⟨n, hn⟩ := h
  have hex : ∃ m : ℕ, ∃ hm : 0 < m, K ⟨m, hm⟩ ≤ H := ⟨(n : ℕ), n.pos, hn⟩
  have heq : (⟨minPosLevel K H, minPosLevel_pos_iff.mpr ⟨n, hn⟩⟩ : ℕ+) =
      ⟨Nat.find hex, (Nat.find_spec hex).1⟩ := by
    apply Subtype.ext; dsimp only [minPosLevel]; split_ifs; rfl
  rw [heq]; exact (Nat.find_spec hex).2
private lemma minPosLevel_le {G : Type*} [Group G] {K : ℕ+ → Subgroup G} {H : Subgroup G}
    {n : ℕ+} (hn : K n ≤ H) : minPosLevel K H ≤ n := by
  classical
  have hex : ∃ m : ℕ, ∃ hm : 0 < m, K ⟨m, hm⟩ ≤ H := ⟨(n : ℕ), n.pos, hn⟩
  dsimp only [minPosLevel]; split_ifs; exact Nat.find_min' hex ⟨n.pos, hn⟩
private lemma minPosLevel_dvd {G : Type*} [Group G] {K : ℕ+ → Subgroup G}
    (hsup : ∀ m n : ℕ+, K n ⊔ K m = K (gcdPos m n)) {H : Subgroup G} {n : ℕ+}
    (hn : K n ≤ H) : minPosLevel K H ∣ n := by
  let L : ℕ+ := ⟨minPosLevel K H, minPosLevel_pos_iff.mpr ⟨n, hn⟩⟩
  have hgcd : K (gcdPos L n) ≤ H := by rw [← hsup L n]; exact sup_le hn (minPosLevel_spec ⟨n, hn⟩)
  have heq : Nat.gcd L n = L :=
    le_antisymm (Nat.le_of_dvd L.pos (gcdPos_dvd_left L n)) (minPosLevel_le hgcd)
  change (L : ℕ) ∣ (n : ℕ); rw [← heq]; exact Nat.gcd_dvd_right L n

/-! ### Open congruence subgroups, minimal level, and Borel subgroups $B_0(n), B_1(n)$ -/

section CongruenceAndBorel

/-- A subgroup $H \le \mathrm{GL}_2(\widehat{\mathbb{Z}})$ is a congruence (open) subgroup if it
contains $\ker \pi_n$ for some positive integer $n$. -/
def IsCongruenceGL2ZHatSubgroup (H : Subgroup (GL (Fin 2) (Additive zHat.{u}))) : Prop :=
  ∃ n : ℕ+, (gl2ZHatProj.{u} n).ker ≤ H
theorem isCongruenceGL2ZHatSubgroup_def (H : Subgroup (GL (Fin 2) (Additive zHat.{u}))) :
    IsCongruenceGL2ZHatSubgroup H = (∃ n : ℕ+, (gl2ZHatProj.{u} n).ker ≤ H) := by rfl
theorem isCongruenceGL2ZHatSubgroup_iff {H : Subgroup (GL (Fin 2) (Additive zHat.{u}))} :
    IsCongruenceGL2ZHatSubgroup H ↔ ∃ n : ℕ+, (gl2ZHatProj.{u} n).ker ≤ H := by rfl
theorem IsCongruenceGL2ZHatSubgroup.mono {H₁ H₂ : Subgroup (GL (Fin 2) (Additive zHat.{u}))}
    (hle : H₁ ≤ H₂) (h : IsCongruenceGL2ZHatSubgroup H₁) : IsCongruenceGL2ZHatSubgroup H₂ :=
  let ⟨n, hn⟩ := isCongruenceGL2ZHatSubgroup_iff.mp h
  isCongruenceGL2ZHatSubgroup_iff.mpr ⟨n, hn.trans hle⟩
theorem isCongruenceGL2ZHatSubgroup_comap (n : ℕ+) (K : Subgroup (GL (Fin 2) (ZMod n))) :
    IsCongruenceGL2ZHatSubgroup (K.comap (gl2ZHatProj.{u} n)) :=
  isCongruenceGL2ZHatSubgroup_iff.mpr
    ⟨n, fun _ hg ↦ by simp [Subgroup.mem_comap, MonoidHom.mem_ker.mp hg]⟩

/-- If $\ker \pi_n \le H$, then $H = \pi_n^{-1}(\pi_n(H))$. -/
theorem eq_comap_map_of_ker_le {n : ℕ+} {H : Subgroup (GL (Fin 2) (Additive zHat.{u}))}
    (h : (gl2ZHatProj.{u} n).ker ≤ H) :
    H = (H.map (gl2ZHatProj.{u} n)).comap (gl2ZHatProj.{u} n) := by
  rw [Subgroup.comap_map_eq, sup_eq_left.mpr h]
theorem map_comap_gl2ZHatProj (n : ℕ+) (K : Subgroup (GL (Fin 2) (ZMod n))) :
    (K.comap (gl2ZHatProj.{u} n)).map (gl2ZHatProj.{u} n) = K :=
  Subgroup.map_comap_eq_self_of_surjective (gl2ZHatProj_surjective.{u} n) K

/-- Minimal level of $H \le \mathrm{GL}_2(\widehat{\mathbb{Z}})$ (least $n \in \mathbb{N}_+$ with
$\ker \pi_n \le H$, totalized to $0$ outside congruence subgroups). -/
def gl2ZHatLevel (H : Subgroup (GL (Fin 2) (Additive zHat.{u}))) : ℕ :=
  minPosLevel (fun n ↦ (gl2ZHatProj.{u} n).ker) H
theorem gl2ZHatLevel_pos_iff {H : Subgroup (GL (Fin 2) (Additive zHat.{u}))} :
    0 < gl2ZHatLevel H ↔ IsCongruenceGL2ZHatSubgroup H := minPosLevel_pos_iff
theorem gl2ZHatLevel_eq_zero_iff {H : Subgroup (GL (Fin 2) (Additive zHat.{u}))} :
    gl2ZHatLevel H = 0 ↔ ¬ IsCongruenceGL2ZHatSubgroup H := by
  rw [← gl2ZHatLevel_pos_iff, Nat.pos_iff_ne_zero, not_not]
/-- Every congruence subgroup $H$ contains $\ker \pi_{\mathrm{level}(H)}$. -/
theorem ker_le_of_gl2ZHatLevel {H : Subgroup (GL (Fin 2) (Additive zHat.{u}))}
    (h : IsCongruenceGL2ZHatSubgroup H) :
    (gl2ZHatProj.{u} ⟨gl2ZHatLevel H, gl2ZHatLevel_pos_iff.mpr h⟩).ker ≤ H :=
  minPosLevel_spec (isCongruenceGL2ZHatSubgroup_iff.mp h)
theorem gl2ZHatLevel_le_of_ker_le {H : Subgroup (GL (Fin 2) (Additive zHat.{u}))} {n : ℕ+}
    (hn : (gl2ZHatProj.{u} n).ker ≤ H) : gl2ZHatLevel H ≤ n := minPosLevel_le hn
/-- **Exact divisibility of level**: if $\ker \pi_n \le H$, then `gl2ZHatLevel H ∣ n`. -/
theorem gl2ZHatLevel_dvd_of_ker_le {H : Subgroup (GL (Fin 2) (Additive zHat.{u}))} {n : ℕ+}
    (hn : (gl2ZHatProj.{u} n).ker ≤ H) : gl2ZHatLevel H ∣ n :=
  minPosLevel_dvd ker_gl2ZHatProj_sup_ker_gl2ZHatProj.{u} hn
theorem gl2ZHatLevel_dvd_of_le {H₁ H₂ : Subgroup (GL (Fin 2) (Additive zHat.{u}))}
    (h₁ : IsCongruenceGL2ZHatSubgroup H₁) (hle : H₁ ≤ H₂) :
    gl2ZHatLevel H₂ ∣ gl2ZHatLevel H₁ :=
  gl2ZHatLevel_dvd_of_ker_le (n := ⟨gl2ZHatLevel H₁, gl2ZHatLevel_pos_iff.mpr h₁⟩)
    ((ker_le_of_gl2ZHatLevel h₁).trans hle)
@[simp] theorem gl2ZHatLevel_top :
    gl2ZHatLevel (⊤ : Subgroup (GL (Fin 2) (Additive zHat.{u}))) = 1 := by
  have hle : gl2ZHatLevel (⊤ : Subgroup (GL (Fin 2) (Additive zHat.{u}))) ≤ 1 :=
    gl2ZHatLevel_le_of_ker_le (n := 1) le_top
  have hpos := gl2ZHatLevel_pos_iff.mpr
    (isCongruenceGL2ZHatSubgroup_iff.mpr ⟨1, le_top (a := (gl2ZHatProj.{u} 1).ker)⟩)
  omega

/-- The modulo-$n$ upper-triangular Borel subgroup
$B_0(n) \le \mathrm{GL}_2(\mathbb{Z}/n\mathbb{Z})$. -/
def borelGL2Mod (n : ℕ+) : Subgroup (GL (Fin 2) (ZMod n)) := upperTriangularSubgroup (ZMod n)
theorem borelGL2Mod_def (n : ℕ+) : borelGL2Mod n = upperTriangularSubgroup (ZMod n) := by rfl
@[simp, grind =] theorem mem_borelGL2Mod_iff {n : ℕ+} {g : GL (Fin 2) (ZMod n)} :
    g ∈ borelGL2Mod n ↔ g.1 1 0 = 0 := by rfl

/-- The open Borel congruence subgroup
$B_0(n) = \pi_n^{-1}(B_0(n)) \le \mathrm{GL}_2(\widehat{\mathbb{Z}})$. -/
def borelGL2ZHat (n : ℕ+) : Subgroup (GL (Fin 2) (Additive zHat.{u})) :=
  (borelGL2Mod n).comap (gl2ZHatProj.{u} n)
theorem borelGL2ZHat_def (n : ℕ+) :
    borelGL2ZHat.{u} n = (borelGL2Mod n).comap (gl2ZHatProj.{u} n) := by rfl
@[simp, grind =] theorem mem_borelGL2ZHat_iff {n : ℕ+} {g : GL (Fin 2) (Additive zHat.{u})} :
    g ∈ borelGL2ZHat.{u} n ↔ zHat.toZMod.{u} n (g.1 1 0) = 0 := by rfl

/-- The modulo-$n$ unipotent Borel subgroup $B_1(n) \le \mathrm{GL}_2(\mathbb{Z}/n\mathbb{Z})$. -/
def unipotentBorelGL2Mod (n : ℕ+) : Subgroup (GL (Fin 2) (ZMod n)) := unipotentBorelGL2 (ZMod n)
theorem unipotentBorelGL2Mod_def (n : ℕ+) :
    unipotentBorelGL2Mod n = unipotentBorelGL2 (ZMod n) := by rfl
@[simp, grind =] theorem mem_unipotentBorelGL2Mod_iff {n : ℕ+} {g : GL (Fin 2) (ZMod n)} :
    g ∈ unipotentBorelGL2Mod n ↔ g.1 1 0 = 0 ∧ g.1 0 0 = 1 := by rfl

/-- The open unipotent Borel subgroup
$B_1(n) = \pi_n^{-1}(B_1(n)) \le \mathrm{GL}_2(\widehat{\mathbb{Z}})$. -/
def unipotentBorelGL2ZHat (n : ℕ+) : Subgroup (GL (Fin 2) (Additive zHat.{u})) :=
  (unipotentBorelGL2Mod n).comap (gl2ZHatProj.{u} n)
theorem unipotentBorelGL2ZHat_def (n : ℕ+) :
    unipotentBorelGL2ZHat.{u} n = (unipotentBorelGL2Mod n).comap (gl2ZHatProj.{u} n) := by rfl
@[simp, grind =] theorem mem_unipotentBorelGL2ZHat_iff {n : ℕ+}
    {g : GL (Fin 2) (Additive zHat.{u})} :
    g ∈ unipotentBorelGL2ZHat.{u} n ↔
      zHat.toZMod.{u} n (g.1 1 0) = 0 ∧ zHat.toZMod.{u} n (g.1 0 0) = 1 := by rfl

theorem ker_le_borelGL2ZHat (n : ℕ+) : (gl2ZHatProj.{u} n).ker ≤ borelGL2ZHat.{u} n :=
  fun _ hg ↦ by simp [borelGL2ZHat_def, Subgroup.mem_comap, MonoidHom.mem_ker.mp hg]
theorem isCongruenceGL2ZHatSubgroup_borelGL2ZHat (n : ℕ+) :
    IsCongruenceGL2ZHatSubgroup (borelGL2ZHat.{u} n) :=
  isCongruenceGL2ZHatSubgroup_iff.mpr ⟨n, ker_le_borelGL2ZHat n⟩
theorem ker_le_unipotentBorelGL2ZHat (n : ℕ+) :
    (gl2ZHatProj.{u} n).ker ≤ unipotentBorelGL2ZHat.{u} n :=
  fun _ hg ↦ by simp [unipotentBorelGL2ZHat_def, Subgroup.mem_comap, MonoidHom.mem_ker.mp hg]
theorem isCongruenceGL2ZHatSubgroup_unipotentBorelGL2ZHat (n : ℕ+) :
    IsCongruenceGL2ZHatSubgroup (unipotentBorelGL2ZHat.{u} n) :=
  isCongruenceGL2ZHatSubgroup_iff.mpr ⟨n, ker_le_unipotentBorelGL2ZHat n⟩
theorem unipotentBorelGL2ZHat_le_borelGL2ZHat (n : ℕ+) :
    unipotentBorelGL2ZHat.{u} n ≤ borelGL2ZHat.{u} n := fun _ hg ↦ hg.1
theorem borelGL2ZHat_le_of_dvd {m n : ℕ+} (h : (n : ℕ) ∣ m) :
    borelGL2ZHat.{u} m ≤ borelGL2ZHat.{u} n := fun _ hg ↦ by
  rw [mem_borelGL2ZHat_iff] at hg ⊢; rw [← zHat.cast_toZMod h, hg, ZMod.cast_zero]
theorem unipotentBorelGL2ZHat_le_of_dvd {m n : ℕ+} (h : (n : ℕ) ∣ m) :
    unipotentBorelGL2ZHat.{u} m ≤ unipotentBorelGL2ZHat.{u} n := fun _ hg ↦ by
  rw [mem_unipotentBorelGL2ZHat_iff] at hg ⊢
  exact ⟨by rw [← zHat.cast_toZMod h, hg.1, ZMod.cast_zero],
    by rw [← zHat.cast_toZMod h, hg.2, zmod_cast_one h]⟩
theorem scalarSubgroupGL2_le_borelGL2ZHat (n : ℕ+) :
    scalarSubgroupGL2 (Additive zHat.{u}) ≤ borelGL2ZHat.{u} n := fun _ hg ↦ by
  rcases mem_scalarSubgroupGL2_iff.mp hg with ⟨v, hv⟩
  rw [mem_borelGL2ZHat_iff, hv]; simp [Matrix.scalar]
theorem negIdGL2_mem_borelGL2ZHat (n : ℕ+) :
    negIdGL2 (Additive zHat.{u}) ∈ borelGL2ZHat.{u} n :=
  scalarSubgroupGL2_le_borelGL2ZHat n negIdGL2_mem_scalarSubgroupGL2

/-- For any $n \mid m$, $B_0(n) = \ker \pi_n \sqcup B_0(m)$ in
$\mathrm{GL}_2(\widehat{\mathbb{Z}})$. -/
theorem borelGL2ZHat_eq_ker_sup_of_dvd {m n : ℕ+} (h : (n : ℕ) ∣ m) :
    borelGL2ZHat.{u} n = (gl2ZHatProj.{u} n).ker ⊔ borelGL2ZHat.{u} m := by
  refine le_antisymm ?_ (sup_le (ker_le_borelGL2ZHat n) (borelGL2ZHat_le_of_dvd h))
  intro g hg; rw [mem_borelGL2ZHat_iff] at hg
  set gn : GL (Fin 2) (ZMod n) := gl2ZHatProj.{u} n g
  have h10 : gn.1 1 0 = 0 := hg
  have hdet : IsUnit (gn.1 0 0 * gn.1 1 1) := by
    rw [← show gn.1.det = gn.1 0 0 * gn.1 1 1 by rw [Matrix.det_fin_two, h10, mul_zero, sub_zero]]
    exact gn.det.isUnit
  obtain ⟨a, ha⟩ := toZMod_units_surjective.{u} n (isUnit_of_mul_isUnit_left hdet).unit
  obtain ⟨d, hd⟩ := toZMod_units_surjective.{u} n (isUnit_of_mul_isUnit_right hdet).unit
  obtain ⟨bInt, hbInt⟩ := ZMod.intCast_surjective (gn.1 0 1)
  let uMat : GL (Fin 2) (Additive zHat.{u}) := upperTriGL2 a d (bInt : Additive zHat.{u})
  have hu_mem : uMat ∈ borelGL2ZHat.{u} m := by
    rw [mem_borelGL2ZHat_iff]; change zHat.toZMod.{u} m 0 = 0; simp
  have hu_proj : gl2ZHatProj.{u} n uMat = gn := by
    ext i j
    have ha_val : zHat.toZMod.{u} n (a : Additive zHat.{u}) = gn.1 0 0 := congrArg Units.val ha
    have hd_val : zHat.toZMod.{u} n (d : Additive zHat.{u}) = gn.1 1 1 := congrArg Units.val hd
    have hb_val : zHat.toZMod.{u} n (bInt : Additive zHat.{u}) = gn.1 0 1 := by simpa using hbInt
    fin_cases i <;> fin_cases j <;> simp [uMat, upperTriGL2, mat2, ha_val, hd_val, hb_val, h10]
  have hker : g * uMat⁻¹ ∈ (gl2ZHatProj.{u} n).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hu_proj, mul_inv_cancel]
  simpa [mul_assoc] using ((gl2ZHatProj.{u} n).ker ⊔ borelGL2ZHat.{u} m).mul_mem
    (Subgroup.mem_sup_left hker) (Subgroup.mem_sup_right hu_mem)

/-- The exact level of $B_0(n)$ is $n$. -/
theorem gl2ZHatLevel_borelGL2ZHat (n : ℕ+) : gl2ZHatLevel (borelGL2ZHat.{u} n) = n := by
  have hdvd1 := gl2ZHatLevel_dvd_of_ker_le (ker_le_borelGL2ZHat.{u} n)
  let L : ℕ+ := ⟨gl2ZHatLevel (borelGL2ZHat.{u} n),
    gl2ZHatLevel_pos_iff.mpr (isCongruenceGL2ZHatSubgroup_borelGL2ZHat n)⟩
  let t : GL (Fin 2) (Additive zHat.{u}) := lowerTransvGL2 (L : Additive zHat.{u})
  have ht_ker : t ∈ (gl2ZHatProj.{u} L).ker := by
    rw [MonoidHom.mem_ker]; ext i j; fin_cases i <;> fin_cases j <;> simp [t, lowerTransvGL2, mat2]
  have hmod : ((L : ℕ) : ZMod n) = 0 := by
    simpa [mem_borelGL2ZHat_iff, t, lowerTransvGL2, mat2] using
      ker_le_of_gl2ZHatLevel (isCongruenceGL2ZHatSubgroup_borelGL2ZHat n) ht_ker
  exact Nat.dvd_antisymm hdvd1 ((ZMod.natCast_eq_zero_iff (L : ℕ) (n : ℕ)).mp hmod)

/-- The exact level of $B_1(n)$ is $n$. -/
theorem gl2ZHatLevel_unipotentBorelGL2ZHat (n : ℕ+) :
    gl2ZHatLevel (unipotentBorelGL2ZHat.{u} n) = n := by
  have hdvd1 := gl2ZHatLevel_dvd_of_ker_le (ker_le_unipotentBorelGL2ZHat.{u} n)
  have hdvd2 := gl2ZHatLevel_dvd_of_le (isCongruenceGL2ZHatSubgroup_unipotentBorelGL2ZHat.{u} n)
    (unipotentBorelGL2ZHat_le_borelGL2ZHat n)
  rw [gl2ZHatLevel_borelGL2ZHat n] at hdvd2; exact Nat.dvd_antisymm hdvd1 hdvd2

end CongruenceAndBorel

/-! ### $\mathrm{SL}_2$-principal congruence subgroups, $\mathrm{SL}_2$-level, agreeable closure -/

section SL2LevelAndAgreeableClosure

/-- The principal congruence subgroup
$\ker \pi'_n = \ker \pi_n \cap \mathrm{SL}_2(\widehat{\mathbb{Z}})$ inside
$\mathrm{GL}_2(\widehat{\mathbb{Z}})$. -/
def sl2PrincipalCongruence (n : ℕ+) : Subgroup (GL (Fin 2) (Additive zHat.{u})) :=
  (sl2ZHatProj.{u} n).ker.map Matrix.SpecialLinearGroup.toGL
theorem sl2PrincipalCongruence_def (n : ℕ+) :
    sl2PrincipalCongruence.{u} n =
      (sl2ZHatProj.{u} n).ker.map Matrix.SpecialLinearGroup.toGL := by rfl

@[simp, grind =] theorem mem_sl2PrincipalCongruence_iff {n : ℕ+}
    {g : GL (Fin 2) (Additive zHat.{u})} :
    g ∈ sl2PrincipalCongruence.{u} n ↔ g ∈ (gl2ZHatProj.{u} n).ker ∧ g.det = 1 := by
  rw [sl2PrincipalCongruence_def, Subgroup.mem_map]; constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨?_, Matrix.SpecialLinearGroup.coeToGL_det s⟩
    rw [MonoidHom.mem_ker]
    have h1 := DFunLike.congr_fun (gl2ZHatProj_comp_toGL.{u} n) s
    simp only [MonoidHom.comp_apply] at h1; rw [h1, MonoidHom.mem_ker.mp hs, map_one]
  · rintro ⟨hg, hdet⟩
    let s : Matrix.SpecialLinearGroup (Fin 2) (Additive zHat.{u}) := ⟨g.1, congrArg Units.val hdet⟩
    refine ⟨s, ?_, Units.ext rfl⟩; rw [MonoidHom.mem_ker]
    have h1 := DFunLike.congr_fun (gl2ZHatProj_comp_toGL.{u} n) s
    simp only [MonoidHom.comp_apply] at h1; apply Matrix.SpecialLinearGroup.toGL_injective
    have hs_eq : Matrix.SpecialLinearGroup.toGL s = g := Units.ext rfl
    rw [← h1, hs_eq, MonoidHom.mem_ker.mp hg, map_one]

theorem sl2PrincipalCongruence_eq_ker_inf_det_ker (n : ℕ+) :
    sl2PrincipalCongruence.{u} n =
      (gl2ZHatProj.{u} n).ker ⊓ Matrix.GeneralLinearGroup.det.ker := by
  ext g; simp [mem_sl2PrincipalCongruence_iff, MonoidHom.mem_ker]

/-- `sl2PrincipalCongruence n` is a normal subgroup of $\mathrm{GL}_2(\widehat{\mathbb{Z}})$. -/
instance instNormalSl2PrincipalCongruence (n : ℕ+) : (sl2PrincipalCongruence.{u} n).Normal := by
  rw [sl2PrincipalCongruence_eq_ker_inf_det_ker]; infer_instance

theorem sl2PrincipalCongruence_le_of_dvd {m n : ℕ+} (h : (m : ℕ) ∣ n) :
    sl2PrincipalCongruence.{u} n ≤ sl2PrincipalCongruence.{u} m :=
  Subgroup.map_mono (ker_sl2ZHatProj_le_of_dvd h)
theorem sl2PrincipalCongruence_sup (m n : ℕ+) :
    sl2PrincipalCongruence.{u} n ⊔ sl2PrincipalCongruence.{u} m =
      sl2PrincipalCongruence.{u} (gcdPos m n) := by
  rw [sl2PrincipalCongruence_def, sl2PrincipalCongruence_def, sl2PrincipalCongruence_def,
    ← Subgroup.map_sup, ker_sl2ZHatProj_sup_ker_sl2ZHatProj]
theorem sl2PrincipalCongruence_mul (m n : ℕ+) :
    (sl2PrincipalCongruence.{u} n : Set (GL (Fin 2) (Additive zHat.{u}))) *
        (sl2PrincipalCongruence.{u} m : Set (GL (Fin 2) (Additive zHat.{u}))) =
      (sl2PrincipalCongruence.{u} (gcdPos m n) : Set (GL (Fin 2) (Additive zHat.{u}))) := by
  rw [← Subgroup.normal_mul, sl2PrincipalCongruence_sup]

/-- A subgroup $H \le \mathrm{GL}_2(\widehat{\mathbb{Z}})$ has an $\mathrm{SL}_2$-level if it
contains $\ker \pi'_m$ for some $m \in \mathbb{N}_+$. -/
def HasSL2ZHatLevel (H : Subgroup (GL (Fin 2) (Additive zHat.{u}))) : Prop :=
  ∃ m : ℕ+, sl2PrincipalCongruence.{u} m ≤ H
theorem hasSL2ZHatLevel_def (H : Subgroup (GL (Fin 2) (Additive zHat.{u}))) :
    HasSL2ZHatLevel H = (∃ m : ℕ+, sl2PrincipalCongruence.{u} m ≤ H) := by rfl
theorem hasSL2ZHatLevel_iff {H : Subgroup (GL (Fin 2) (Additive zHat.{u}))} :
    HasSL2ZHatLevel H ↔ ∃ m : ℕ+, sl2PrincipalCongruence.{u} m ≤ H := by rfl
theorem IsCongruenceGL2ZHatSubgroup.hasSL2ZHatLevel
    {H : Subgroup (GL (Fin 2) (Additive zHat.{u}))} (h : IsCongruenceGL2ZHatSubgroup H) :
    HasSL2ZHatLevel H :=
  let ⟨n, hn⟩ := isCongruenceGL2ZHatSubgroup_iff.mp h
  hasSL2ZHatLevel_iff.mpr ⟨n, fun _ hg ↦ hn (mem_sl2PrincipalCongruence_iff.mp hg).1⟩

/-- The $\mathrm{SL}_2$-level of $H \le \mathrm{GL}_2(\widehat{\mathbb{Z}})$ (least
$m \in \mathbb{N}_+$ with $\ker \pi'_m \le H$, totalized to $0$ when none exists). -/
def sl2ZHatLevel (H : Subgroup (GL (Fin 2) (Additive zHat.{u}))) : ℕ :=
  minPosLevel sl2PrincipalCongruence.{u} H
theorem sl2ZHatLevel_pos_iff {H : Subgroup (GL (Fin 2) (Additive zHat.{u}))} :
    0 < sl2ZHatLevel H ↔ HasSL2ZHatLevel H := minPosLevel_pos_iff
theorem sl2ZHatLevel_eq_zero_iff {H : Subgroup (GL (Fin 2) (Additive zHat.{u}))} :
    sl2ZHatLevel H = 0 ↔ ¬ HasSL2ZHatLevel H := by
  rw [← sl2ZHatLevel_pos_iff, Nat.pos_iff_ne_zero, not_not]
theorem sl2PrincipalCongruence_le_of_sl2ZHatLevel
    {H : Subgroup (GL (Fin 2) (Additive zHat.{u}))} (h : HasSL2ZHatLevel H) :
    sl2PrincipalCongruence.{u} ⟨sl2ZHatLevel H, sl2ZHatLevel_pos_iff.mpr h⟩ ≤ H :=
  minPosLevel_spec (hasSL2ZHatLevel_iff.mp h)
theorem sl2ZHatLevel_le_of_le {H : Subgroup (GL (Fin 2) (Additive zHat.{u}))} {m : ℕ+}
    (hm : sl2PrincipalCongruence.{u} m ≤ H) : sl2ZHatLevel H ≤ m := minPosLevel_le hm
/-- **Exact divisibility of $\mathrm{SL}_2$-level**: if $\ker \pi'_m \le H$, then
`sl2ZHatLevel H ∣ m`. -/
theorem sl2ZHatLevel_dvd_of_le {H : Subgroup (GL (Fin 2) (Additive zHat.{u}))} {m : ℕ+}
    (hm : sl2PrincipalCongruence.{u} m ≤ H) : sl2ZHatLevel H ∣ m :=
  minPosLevel_dvd sl2PrincipalCongruence_sup.{u} hm
theorem sl2ZHatLevel_dvd_gl2ZHatLevel {H : Subgroup (GL (Fin 2) (Additive zHat.{u}))}
    (h : IsCongruenceGL2ZHatSubgroup H) : sl2ZHatLevel H ∣ gl2ZHatLevel H :=
  sl2ZHatLevel_dvd_of_le (m := ⟨gl2ZHatLevel H, gl2ZHatLevel_pos_iff.mpr h⟩)
    (fun _ hg ↦ ker_le_of_gl2ZHatLevel h (mem_sl2PrincipalCongruence_iff.mp hg).1)

/-- **Borel absorption of $\mathrm{SL}_2$-principal congruence subgroups (join form)**:
$\ker \pi'_m \sqcup B_0(n) = B_0(\gcd(m, n))$. -/
theorem sl2PrincipalCongruence_sup_borelGL2ZHat (m n : ℕ+) :
    sl2PrincipalCongruence.{u} m ⊔ borelGL2ZHat.{u} n = borelGL2ZHat.{u} (gcdPos m n) := by
  have hker_le : (gl2ZHatProj.{u} m).ker ≤ sl2PrincipalCongruence.{u} m ⊔ borelGL2ZHat.{u} n := by
    intro A hA; let d : (Additive zHat.{u})ˣ := A.det
    let D : GL (Fin 2) (Additive zHat.{u}) := diagGL2 1 d⁻¹
    have hd_mod : zHat.toZMod.{u} m (d : Additive zHat.{u}) = 1 := by
      have h1 : (gl2ZHatProj.{u} m A).det = 1 := by rw [MonoidHom.mem_ker.mp hA, map_one]
      simpa [d, Matrix.det_fin_two] using congrArg Units.val h1
    have hd_inv_mod :
        zHat.toZMod.{u} m ((d⁻¹ : (Additive zHat.{u})ˣ) : Additive zHat.{u}) = 1 := by
      have hmul : zHat.toZMod.{u} m (d : Additive zHat.{u}) *
          zHat.toZMod.{u} m ((d⁻¹ : (Additive zHat.{u})ˣ) : Additive zHat.{u}) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [hd_mod, one_mul] at hmul; exact hmul
    have hD_ker : D ∈ (gl2ZHatProj.{u} m).ker := by
      rw [MonoidHom.mem_ker]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [D, diagGL2, mat2, hd_inv_mod]
    have hAD_sl : A * D ∈ sl2PrincipalCongruence.{u} m := by
      rw [mem_sl2PrincipalCongruence_iff]
      exact ⟨(gl2ZHatProj.{u} m).ker.mul_mem hA hD_ker, by
        rw [map_mul, det_diagGL2, one_mul]; exact mul_inv_cancel d⟩
    have hD_inv_borel : D⁻¹ ∈ borelGL2ZHat.{u} n := by
      rw [mem_borelGL2ZHat_iff]; change zHat.toZMod.{u} n 0 = 0; simp
    simpa [mul_assoc] using (sl2PrincipalCongruence.{u} m ⊔ borelGL2ZHat.{u} n).mul_mem
      (Subgroup.mem_sup_left hAD_sl) (Subgroup.mem_sup_right hD_inv_borel)
  have h1 : sl2PrincipalCongruence.{u} m ⊔ borelGL2ZHat.{u} n =
      (gl2ZHatProj.{u} m).ker ⊔ borelGL2ZHat.{u} n := le_antisymm
    (sup_le (fun _ hg ↦ Subgroup.mem_sup_left (mem_sl2PrincipalCongruence_iff.mp hg).1)
      le_sup_right)
    (sup_le hker_le le_sup_right)
  rw [h1, ← sup_eq_right.mpr (ker_le_borelGL2ZHat n), ← sup_assoc,
    sup_comm (gl2ZHatProj.{u} m).ker, ker_gl2ZHatProj_sup_ker_gl2ZHatProj.{u} m n,
    ← borelGL2ZHat_eq_ker_sup_of_dvd (gcdPos_dvd_right m n)]

/-- **Borel absorption of $\mathrm{SL}_2$-principal congruence subgroups (set product form)**:
$(\ker \pi'_m) B_0(n) = B_0(\gcd(m, n))$. -/
theorem sl2PrincipalCongruence_mul_borelGL2ZHat (m n : ℕ+) :
    (sl2PrincipalCongruence.{u} m : Set (GL (Fin 2) (Additive zHat.{u}))) *
        (borelGL2ZHat.{u} n : Set (GL (Fin 2) (Additive zHat.{u}))) =
      (borelGL2ZHat.{u} (gcdPos m n) : Set (GL (Fin 2) (Additive zHat.{u}))) := by
  rw [← Subgroup.normal_mul, sl2PrincipalCongruence_sup_borelGL2ZHat]

/-- The prime-coprime factor subgroup $\prod_{p \nmid n} \mathrm{GL}_2(\mathbb{Z}_p) \le
\mathrm{GL}_2(\widehat{\mathbb{Z}})$. -/
def coprimeFactorsGL2ZHat (n : ℕ) : Subgroup (GL (Fin 2) (Additive zHat.{u})) where
  carrier := {g | ∀ ℓ : Nat.Primes, (ℓ : ℕ) ∣ n → gl2ZHatEquivPiPadic.{u} g ℓ = 1}
  one_mem' _ _ := by simp
  mul_mem' {a b} ha hb ℓ hℓ := by rw [map_mul, Pi.mul_apply, ha ℓ hℓ, hb ℓ hℓ, one_mul]
  inv_mem' {a} ha ℓ hℓ := by rw [map_inv, Pi.inv_apply, ha ℓ hℓ, inv_one]
theorem coprimeFactorsGL2ZHat_def (n : ℕ) :
    (coprimeFactorsGL2ZHat.{u} n : Set (GL (Fin 2) (Additive zHat.{u}))) =
      {g | ∀ ℓ : Nat.Primes, (ℓ : ℕ) ∣ n → gl2ZHatEquivPiPadic.{u} g ℓ = 1} := by rfl
@[simp, grind =] theorem mem_coprimeFactorsGL2ZHat_iff {n : ℕ}
    {g : GL (Fin 2) (Additive zHat.{u})} :
    g ∈ coprimeFactorsGL2ZHat.{u} n ↔
      ∀ ℓ : Nat.Primes, (ℓ : ℕ) ∣ n → gl2ZHatEquivPiPadic.{u} g ℓ = 1 := by rfl

/-- The prime-coprime factor subgroup $\prod_{p \nmid n} \mathrm{GL}_2(\mathbb{Z}_p)$ is normal in
$\mathrm{GL}_2(\widehat{\mathbb{Z}})$. -/
instance instNormalCoprimeFactorsGL2ZHat (n : ℕ) : (coprimeFactorsGL2ZHat.{u} n).Normal where
  conj_mem g hg h ℓ hℓ := by
    rw [mem_coprimeFactorsGL2ZHat_iff] at hg
    rw [map_mul, map_mul, map_inv, Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, hg ℓ hℓ, mul_one,
      mul_inv_cancel]

theorem coprimeFactorsGL2ZHat_le_ker {m : ℕ+} {n : ℕ} (h : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ n) :
    coprimeFactorsGL2ZHat.{u} n ≤ (gl2ZHatProj.{u} m).ker := fun g hg ↦ by
  rw [mem_ker_gl2ZHatProj_iff_forall_prime_pow]; intro ℓ
  by_cases hd : (ℓ : ℕ) ∣ m
  · rw [mem_coprimeFactorsGL2ZHat_iff.mp hg ℓ (h ℓ ℓ.2 hd), map_one]
  · have : Subsingleton (ZMod ((ℓ : ℕ) ^ ((m : ℕ).factorization ℓ))) := by
      rw [Nat.factorization_eq_zero_of_not_dvd hd, pow_zero]; infer_instance
    ext i j; exact Subsingleton.elim _ _

theorem coprimeFactorsGL2ZHat_le_borelGL2ZHat_of_dvd {m : ℕ+} {n : ℕ} (h : (m : ℕ) ∣ n) :
    coprimeFactorsGL2ZHat.{u} n ≤ borelGL2ZHat.{u} m :=
  (coprimeFactorsGL2ZHat_le_ker fun _ _ hpm ↦ hpm.trans h).trans (ker_le_borelGL2ZHat m)

/-- The agreeable closure of $H \le \mathrm{GL}_2(\widehat{\mathbb{Z}})$ relative to a modulus $n$:
$\widehat{\mathbb{Z}}^\times \cdot H \cdot \prod_{p \nmid n} \mathrm{GL}_2(\mathbb{Z}_p)$. -/
def agreeableClosureAt (H : Subgroup (GL (Fin 2) (Additive zHat.{u}))) (n : ℕ) :
    Subgroup (GL (Fin 2) (Additive zHat.{u})) :=
  scalarSubgroupGL2 (Additive zHat.{u}) ⊔ H ⊔ coprimeFactorsGL2ZHat.{u} n
theorem agreeableClosureAt_def (H : Subgroup (GL (Fin 2) (Additive zHat.{u}))) (n : ℕ) :
    agreeableClosureAt H n =
      scalarSubgroupGL2 (Additive zHat.{u}) ⊔ H ⊔ coprimeFactorsGL2ZHat.{u} n := by rfl

/-- The agreeable closure of $H \le \mathrm{GL}_2(\widehat{\mathbb{Z}})$:
$\mathcal{G}(H) = \widehat{\mathbb{Z}}^\times \cdot H \cdot
\prod_{p \nmid m} \mathrm{GL}_2(\mathbb{Z}_p)$, where $m$ is the $\mathrm{SL}_2$-level of
$[H, H]$. -/
def agreeableClosure (H : Subgroup (GL (Fin 2) (Additive zHat.{u}))) :
    Subgroup (GL (Fin 2) (Additive zHat.{u})) :=
  agreeableClosureAt H (sl2ZHatLevel ⁅H, H⁆)
theorem agreeableClosure_def (H : Subgroup (GL (Fin 2) (Additive zHat.{u}))) :
    agreeableClosure H =
      scalarSubgroupGL2 (Additive zHat.{u}) ⊔ H ⊔
        coprimeFactorsGL2ZHat.{u} (sl2ZHatLevel ⁅H, H⁆) := by rfl
theorem le_agreeableClosure (H : Subgroup (GL (Fin 2) (Additive zHat.{u}))) :
    H ≤ agreeableClosure H := le_sup_right.trans le_sup_left
theorem scalarSubgroupGL2_le_agreeableClosure (H : Subgroup (GL (Fin 2) (Additive zHat.{u}))) :
    scalarSubgroupGL2 (Additive zHat.{u}) ≤ agreeableClosure H := le_sup_left.trans le_sup_left
theorem coprimeFactorsGL2ZHat_le_agreeableClosure
    (H : Subgroup (GL (Fin 2) (Additive zHat.{u}))) :
    coprimeFactorsGL2ZHat.{u} (sl2ZHatLevel ⁅H, H⁆) ≤ agreeableClosure H := le_sup_right
theorem isCongruenceGL2ZHatSubgroup_agreeableClosure
    {H : Subgroup (GL (Fin 2) (Additive zHat.{u}))} (h : IsCongruenceGL2ZHatSubgroup H) :
    IsCongruenceGL2ZHatSubgroup (agreeableClosure H) := h.mono (le_agreeableClosure H)

/-- Absorption of $\ker \pi_k$ inside the agreeable closure whenever $\ker \pi_k \le H$. -/
theorem agreeableClosure_eq_sup_normal {H : Subgroup (GL (Fin 2) (Additive zHat.{u}))} {k : ℕ+}
    (hk : (gl2ZHatProj.{u} k).ker ≤ H) :
    agreeableClosure H =
      H ⊔ ((gl2ZHatProj.{u} k).ker ⊔ scalarSubgroupGL2 (Additive zHat.{u}) ⊔
        coprimeFactorsGL2ZHat.{u} (sl2ZHatLevel ⁅H, H⁆)) := by
  rw [agreeableClosure_def, ← sup_eq_left.mpr hk]; ac_rfl

/-- Every prime dividing the level of `agreeableClosureAt H n` (for a congruence subgroup $H$)
divides $n$. -/
theorem prime_dvd_of_dvd_gl2ZHatLevel_agreeableClosureAt
    {H : Subgroup (GL (Fin 2) (Additive zHat.{u}))} (h : IsCongruenceGL2ZHatSubgroup H)
    {n p : ℕ} (hp : p.Prime) (hpd : p ∣ gl2ZHatLevel (agreeableClosureAt H n)) : p ∣ n := by
  obtain ⟨k, hk⟩ := isCongruenceGL2ZHatSubgroup_iff.mp h
  let S : Finset ℕ := (k : ℕ).primeFactors.filter (· ∣ n)
  let k₁ : ℕ := ∏ q ∈ S, q ^ ((k : ℕ).factorization q)
  have hk₁_pos : 0 < k₁ := Finset.prod_pos fun q hq ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _
  let k₁Pos : ℕ+ := ⟨k₁, hk₁_pos⟩
  have hker_le : (gl2ZHatProj.{u} k₁Pos).ker ≤ agreeableClosureAt H n := by
    intro g hg; rw [mem_ker_gl2ZHatProj_iff_forall_prime_pow] at hg; classical
    let aFam : ∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ] := fun ℓ ↦
      if (ℓ : ℕ) ∣ n then gl2ZHatEquivPiPadic.{u} g ℓ else 1
    let bFam : ∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ] := fun ℓ ↦
      if (ℓ : ℕ) ∣ n then 1 else gl2ZHatEquivPiPadic.{u} g ℓ
    let a := gl2ZHatEquivPiPadic.{u}.symm aFam; let b := gl2ZHatEquivPiPadic.{u}.symm bFam
    have ha : a ∈ (gl2ZHatProj.{u} k).ker := by
      rw [mem_ker_gl2ZHatProj_iff_forall_prime_pow]; intro ℓ
      rw [gl2ZHatEquivPiPadic_apply, gl2ZHatEquivPiPadic_symm_component]; dsimp only [aFam]
      split_ifs with hℓn
      · by_cases hℓk : (ℓ : ℕ) ∣ k
        · have hmemS : (ℓ : ℕ) ∈ S :=
            Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨ℓ.2, hℓk, k.ne_zero⟩, hℓn⟩
          have hfact : k₁.factorization ℓ = (k : ℕ).factorization ℓ := by
            rw [Nat.factorization_prod fun q hq ↦ (pow_pos (Nat.prime_of_mem_primeFactors
                (Finset.mem_filter.mp hq).1).pos _).ne',
              Finset.sum_apply', Finset.sum_eq_single (ℓ : ℕ)]
            · rw [ℓ.2.factorization_pow, Finsupp.single_eq_same]
            · intro q hq hne
              rw [(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).factorization_pow,
                Finsupp.single_eq_of_ne (Ne.symm hne)]
            · intro hnot; exact (hnot hmemS).elim
          have hgℓ := hg ℓ
          change Matrix.GeneralLinearGroup.map (PadicInt.toZModPow (k₁.factorization ℓ))
            (gl2ZHatEquivPiPadic.{u} g ℓ) = 1 at hgℓ
          rw [hfact] at hgℓ; exact hgℓ
        · have : Subsingleton (ZMod ((ℓ : ℕ) ^ ((k : ℕ).factorization ℓ))) := by
            rw [Nat.factorization_eq_zero_of_not_dvd hℓk, pow_zero]; infer_instance
          ext i j; exact Subsingleton.elim _ _
      · simp
    have hb : b ∈ coprimeFactorsGL2ZHat.{u} n := fun ℓ hℓn ↦ by
      rw [gl2ZHatEquivPiPadic_apply, gl2ZHatEquivPiPadic_symm_component]; simp [bFam, hℓn]
    have hab : a * b = g := by
      apply gl2ZHatEquivPiPadic.{u}.injective; funext ℓ
      rw [map_mul, Pi.mul_apply, gl2ZHatEquivPiPadic_apply, gl2ZHatEquivPiPadic_symm_component,
        gl2ZHatEquivPiPadic_apply, gl2ZHatEquivPiPadic_symm_component]
      dsimp only [aFam, bFam]; split_ifs <;> simp
    rw [← hab]; exact (agreeableClosureAt H n).mul_mem
      (Subgroup.mem_sup_left (Subgroup.mem_sup_right (hk ha))) (Subgroup.mem_sup_right hb)
  have hpk₁ : p ∣ k₁ := hpd.trans (gl2ZHatLevel_dvd_of_ker_le hker_le)
  obtain ⟨q, hqS, hpq⟩ := hp.prime.exists_mem_finset_dvd hpk₁
  rw [(Nat.prime_dvd_prime_iff_eq hp
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqS).1)).mp (hp.dvd_of_dvd_pow hpq)]
  exact (Finset.mem_filter.mp hqS).2

private lemma padic_isUnit_of_toZModPow_one {ℓ : Nat.Primes} (r : ℤ_[ℓ])
    (hr : PadicInt.toZModPow 1 r = 1) : IsUnit r := by
  by_contra hnot
  have hz : PadicInt.toZModPow 1 r = 0 := (PadicInt.toZModPow_eq_zero_iff_dvd 1 r).mpr
    (by simpa using (PadicInt.norm_lt_one_iff_dvd r).mp (PadicInt.not_isUnit_iff.mp hnot))
  have : Nontrivial (ZMod ((ℓ : ℕ) ^ 1)) := ZMod.nontrivial_iff.mpr (by simpa using ℓ.2.ne_one)
  exact one_ne_zero (hr.symm.trans hz)

private lemma exists_seven_commutators_padic_zero (ℓ : Nat.Primes) (hℓ2 : (ℓ : ℕ) ≠ 2)
    (g : GL (Fin 2) ℤ_[ℓ]) (hdet : g.det = 1) :
    ∃ x y : Fin 7 → GL (Fin 2) ℤ_[ℓ],
      g = ⁅x 0, y 0⁆ * ⁅x 1, y 1⁆ * ⁅x 2, y 2⁆ * ⁅x 3, y 3⁆ *
        ⁅x 4, y 4⁆ * ⁅x 5, y 5⁆ * ⁅x 6, y 6⁆ := by
  have h2_unit : IsUnit (2 : ℤ_[ℓ]) := by
    by_contra hnot
    have hz : PadicInt.toZModPow 1 ((2 : ℕ) : ℤ_[ℓ]) = 0 :=
      (PadicInt.toZModPow_eq_zero_iff_dvd 1 _).mpr
        (by simpa using (PadicInt.norm_lt_one_iff_dvd 2).mp (PadicInt.not_isUnit_iff.mp hnot))
    rw [map_natCast] at hz
    exact hℓ2 ((Nat.prime_dvd_prime_iff_eq ℓ.2 Nat.prime_two).mp
      (by simpa [pow_one] using (ZMod.natCast_eq_zero_iff 2 ((ℓ : ℕ) ^ 1)).mp hz))
  let u2 : ℤ_[ℓ]ˣ := h2_unit.unit
  have hu2_sub : (u2 : ℤ_[ℓ]) - 1 = 1 := by change (2 : ℤ_[ℓ]) - 1 = 1; norm_num
  have hU : ∀ w, ⁅diagGL2 u2 1, upperTransvGL2 w⁆ = upperTransvGL2 w := fun w ↦ by
    rw [commutator_diag_upperTransv, hu2_sub, one_mul]
  have hL : ∀ w, ⁅(diagGL2 u2 1)⁻¹, lowerTransvGL2 w⁆ = lowerTransvGL2 w := fun w ↦ by
    rw [commutator_diag_inv_lowerTransv, hu2_sub, one_mul]
  have hex_t : ∃ t : ℤ_[ℓ], IsUnit (g.1 0 0 + t * g.1 1 0) := by
    by_cases h00 : IsUnit (g.1 0 0)
    · exact ⟨0, by simpa using h00⟩
    · refine ⟨1, ?_⟩; by_contra hsum
      have hd0 : ((ℓ : ℕ) : ℤ_[ℓ]) ∣ g.1 0 0 :=
        (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp h00)
      have hd1 : ((ℓ : ℕ) : ℤ_[ℓ]) ∣ g.1 1 0 := by
        simpa using dvd_sub ((PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hsum))
          hd0
      have hd_det : ((ℓ : ℕ) : ℤ_[ℓ]) ∣ g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 :=
        dvd_sub (dvd_mul_of_dvd_left hd0 _) (dvd_mul_of_dvd_right hd1 _)
      rw [show g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 by
        simpa [Matrix.det_fin_two] using congrArg Units.val hdet] at hd_det
      have hz : PadicInt.toZModPow 1 (1 : ℤ_[ℓ]) = 0 :=
        (PadicInt.toZModPow_eq_zero_iff_dvd 1 1).mpr (by simpa using hd_det)
      have : Nontrivial (ZMod ((ℓ : ℕ) ^ 1)) := ZMod.nontrivial_iff.mpr (by simpa using ℓ.2.ne_one)
      rw [map_one] at hz; exact one_ne_zero hz
  obtain ⟨t, ht⟩ := hex_t; let g' : GL (Fin 2) ℤ_[ℓ] := upperTransvGL2 t * g
  have hg'_00 : g'.1 0 0 = g.1 0 0 + t * g.1 1 0 := by
    change (mat2 1 t 0 1 * g.1) 0 0 = _; simp [mat2, Matrix.mul_apply, Fin.sum_univ_two]
  have hg'_det : g'.det = 1 := by
    rw [map_mul, hdet, mul_one]; apply Units.ext; simp [upperTransvGL2, mat2, Matrix.det_fin_two]
  let α : ℤ_[ℓ]ˣ := ht.unit; let αi : ℤ_[ℓ] := ((α⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ])
  have hleft : upperTransvGL2 (-t) * g' = g := by
    dsimp only [g']; rw [← mul_assoc, upperTransvGL2_add, neg_add_cancel]
    have h1 : upperTransvGL2 (0 : ℤ_[ℓ]) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [upperTransvGL2, mat2]
    rw [h1, one_mul]
  have htarget : g = upperTransvGL2 (-t) * lowerTransvGL2 (g'.1 1 0 * αi) *
      upperTransvGL2 ((α : ℤ_[ℓ]) - 1) * lowerTransvGL2 1 * upperTransvGL2 (αi - 1) *
      lowerTransvGL2 (-(α : ℤ_[ℓ])) * upperTransvGL2 (αi * g'.1 0 1) := by
    have hb := sl2_bruhat_of_isUnit_topLeft g' hg'_det α hg'_00.symm
    calc g = upperTransvGL2 (-t) * g' := hleft.symm
      _ = upperTransvGL2 (-t) * (lowerTransvGL2 (g'.1 1 0 * αi) * diagGL2 α α⁻¹ *
          upperTransvGL2 (αi * g'.1 0 1)) := by congr 1
      _ = _ := by rw [diag_sl2_eq_transv_prod α]; simp only [αi, mul_assoc]
  refine ⟨![diagGL2 u2 1, (diagGL2 u2 1)⁻¹, diagGL2 u2 1, (diagGL2 u2 1)⁻¹,
      diagGL2 u2 1, (diagGL2 u2 1)⁻¹, diagGL2 u2 1],
    ![upperTransvGL2 (-t), lowerTransvGL2 (g'.1 1 0 * αi), upperTransvGL2 ((α : ℤ_[ℓ]) - 1),
      lowerTransvGL2 1, upperTransvGL2 (αi - 1), lowerTransvGL2 (-(α : ℤ_[ℓ])),
      upperTransvGL2 (αi * g'.1 0 1)], ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hU, hL]; exact htarget

private lemma exists_seven_commutators_padic_pos (ℓ : Nat.Primes) (a : ℕ) (ha : a ≠ 0)
    (g : GL (Fin 2) ℤ_[ℓ]) (hdet : g.det = 1)
    (hg : Matrix.GeneralLinearGroup.map (PadicInt.toZModPow (4 * a)) g = 1) :
    ∃ x y : Fin 7 → GL (Fin 2) ℤ_[ℓ],
      (∀ i, Matrix.GeneralLinearGroup.map (PadicInt.toZModPow a) (x i) = 1) ∧
      (∀ i, Matrix.GeneralLinearGroup.map (PadicInt.toZModPow a) (y i) = 1) ∧
      g = ⁅x 0, y 0⁆ * ⁅x 1, y 1⁆ * ⁅x 2, y 2⁆ * ⁅x 3, y 3⁆ *
        ⁅x 4, y 4⁆ * ⁅x 5, y 5⁆ * ⁅x 6, y 6⁆ := by
  let p : ℤ_[ℓ] := ((ℓ : ℕ) : ℤ_[ℓ]); have h4a_ge : 1 ≤ 4 * a := by omega
  have hker_entry : ∀ i j : Fin 2, PadicInt.toZModPow (4 * a) (g.1 i j) =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod ((ℓ : ℕ) ^ (4 * a)))) i j := fun i j ↦ by
    simpa using congrArg (fun M : GL (Fin 2) (ZMod ((ℓ : ℕ) ^ (4 * a))) ↦ M.1 i j) hg
  have h4a_split : p ^ (4 * a) = p ^ (2 * a) * p ^ (2 * a) := by
    rw [← pow_add, show 2 * a + 2 * a = 4 * a by omega]
  obtain ⟨z00, hz00⟩ := (PadicInt.toZModPow_eq_zero_iff_dvd (4 * a) (g.1 0 0 - 1)).mp
    (by rw [map_sub, hker_entry 0 0, map_one]; simp)
  obtain ⟨z10, hz10⟩ := (PadicInt.toZModPow_eq_zero_iff_dvd (4 * a) (g.1 1 0)).mp
    (by simpa using hker_entry 1 0)
  obtain ⟨z01, hz01⟩ := (PadicInt.toZModPow_eq_zero_iff_dvd (4 * a) (g.1 0 1)).mp
    (by simpa using hker_entry 0 1)
  have hα_mod1 : PadicInt.toZModPow 1 (g.1 0 0) = 1 := by
    rw [← PadicInt.cast_toZModPow 1 (4 * a) h4a_ge, hker_entry 0 0]
    exact zmod_cast_one (pow_dvd_pow (ℓ : ℕ) h4a_ge)
  let α : ℤ_[ℓ]ˣ := (padic_isUnit_of_toZModPow_one (g.1 0 0) hα_mod1).unit
  let αi : ℤ_[ℓ] := ((α⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ])
  have hu_mod1 : PadicInt.toZModPow 1 (1 + p ^ a) = 1 := by
    rw [map_add, map_one, (PadicInt.toZModPow_eq_zero_iff_dvd 1 _).mpr
      (by simpa [p] using dvd_pow_self p ha), add_zero]
  let u : ℤ_[ℓ]ˣ := (padic_isUnit_of_toZModPow_one _ hu_mod1).unit
  have hu_sub : (u : ℤ_[ℓ]) - 1 = p ^ a := by change (1 + p ^ a) - 1 = _; ring
  have hu_mod_a : PadicInt.toZModPow a (u : ℤ_[ℓ]) = 1 := by
    change PadicInt.toZModPow a (1 + p ^ a) = 1
    rw [map_add, map_one, (PadicInt.toZModPow_eq_zero_iff_dvd a _).mpr dvd_rfl, add_zero]
  have hD_ker : Matrix.GeneralLinearGroup.map (PadicInt.toZModPow a) (diagGL2 u 1) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL2, mat2, hu_mod_a]
  have hDinv_ker : Matrix.GeneralLinearGroup.map (PadicInt.toZModPow a) (diagGL2 u 1)⁻¹ = 1 := by
    rw [map_inv, hD_ker, inv_one]
  have hU_ker : ∀ w, Matrix.GeneralLinearGroup.map (PadicInt.toZModPow a)
      (upperTransvGL2 (p ^ a * w)) = 1 := fun w ↦ by
    have hp := (PadicInt.toZModPow_eq_zero_iff_dvd a _).mpr (dvd_mul_right (p ^ a) w)
    ext i j; fin_cases i <;> fin_cases j <;> simp [upperTransvGL2, mat2, hp]
  have hL_ker : ∀ w, Matrix.GeneralLinearGroup.map (PadicInt.toZModPow a)
      (lowerTransvGL2 (p ^ a * w)) = 1 := fun w ↦ by
    have hp := (PadicInt.toZModPow_eq_zero_iff_dvd a _).mpr (dvd_mul_right (p ^ a) w)
    ext i j; fin_cases i <;> fin_cases j <;> simp [lowerTransvGL2, mat2, hp]
  have hU_comm : ∀ w, ⁅diagGL2 u 1, upperTransvGL2 (p ^ a * w)⁆ =
      upperTransvGL2 (p ^ (2 * a) * w) := fun w ↦ by
    rw [commutator_diag_upperTransv, hu_sub, ← mul_assoc, ← pow_add, show a + a = 2 * a by omega]
  have hL_comm : ∀ w, ⁅(diagGL2 u 1)⁻¹, lowerTransvGL2 (p ^ a * w)⁆ =
      lowerTransvGL2 (p ^ (2 * a) * w) := fun w ↦ by
    rw [commutator_diag_inv_lowerTransv, hu_sub, ← mul_assoc, ← pow_add,
      show a + a = 2 * a by omega]
  let x0 : ℤ_[ℓ] := p ^ (2 * a); let y0 : ℤ_[ℓ] := p ^ (2 * a) * z00
  have hg00_eq : (α : ℤ_[ℓ]) = 1 + x0 * y0 := by
    change g.1 0 0 = 1 + x0 * y0; dsimp only [x0, y0, p]
    linear_combination hz00 + h4a_split * z00
  have htarget : g = lowerTransvGL2 (p ^ (2 * a) * (p ^ (2 * a) * z10 * αi)) *
      lowerTransvGL2 (p ^ (2 * a) * (-(z00 * αi))) * upperTransvGL2 (p ^ (2 * a) * 1) *
      lowerTransvGL2 (p ^ (2 * a) * z00) * upperTransvGL2 (p ^ (2 * a) * (-αi)) *
      upperTransvGL2 (p ^ (2 * a) * (αi * p ^ (2 * a) * z01)) := by
    have h10 : p ^ (2 * a) * (p ^ (2 * a) * z10 * αi) = g.1 1 0 * αi := by
      dsimp only [p]; rw [hz10, h4a_split]; ring
    have h01 : p ^ (2 * a) * (αi * p ^ (2 * a) * z01) = αi * g.1 0 1 := by
      dsimp only [p]; rw [hz01, h4a_split]; ring
    have hy0 : p ^ (2 * a) * (-(z00 * αi)) = -(y0 * αi) := by dsimp only [y0]; ring
    have hx0 : p ^ (2 * a) * (-αi) = -(x0 * αi) := by dsimp only [x0]; ring
    rw [h10, h01, hy0, hx0, mul_one]
    calc g = lowerTransvGL2 (g.1 1 0 * αi) * diagGL2 α α⁻¹ * upperTransvGL2 (αi * g.1 0 1) :=
            sl2_bruhat_of_isUnit_topLeft g hdet α rfl
      _ = _ := by
            rw [diag_sl2_eq_small_transv_prod x0 y0 α hg00_eq]; simp only [x0, y0, αi, mul_assoc]
  refine ⟨![1, (diagGL2 u 1)⁻¹, (diagGL2 u 1)⁻¹, diagGL2 u 1,
      (diagGL2 u 1)⁻¹, diagGL2 u 1, diagGL2 u 1],
    ![1, lowerTransvGL2 (p ^ a * (p ^ (2 * a) * z10 * αi)),
      lowerTransvGL2 (p ^ a * (-(z00 * αi))), upperTransvGL2 (p ^ a * 1),
      lowerTransvGL2 (p ^ a * z00), upperTransvGL2 (p ^ a * (-αi)),
      upperTransvGL2 (p ^ a * (αi * p ^ (2 * a) * z01))],
    fun i ↦ by fin_cases i <;> first | exact map_one _ | exact hD_ker | exact hDinv_ker,
    fun i ↦ by fin_cases i <;> first | exact map_one _ | exact hL_ker _ | exact hU_ker _, ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, commutatorElement_self,
    one_mul, hU_comm, hL_comm]; exact htarget

/-- For every congruence subgroup $H \le \mathrm{GL}_2(\widehat{\mathbb{Z}})$, its commutator
subgroup $[H, H]$ has a positive $\mathrm{SL}_2$-level. -/
theorem hasSL2ZHatLevel_commutator {H : Subgroup (GL (Fin 2) (Additive zHat.{u}))}
    (h : IsCongruenceGL2ZHatSubgroup H) : HasSL2ZHatLevel ⁅H, H⁆ := by
  obtain ⟨k, hk⟩ := isCongruenceGL2ZHatSubgroup_iff.mp h
  let k' : ℕ+ := ⟨2 * k, Nat.mul_pos (by decide) k.pos⟩
  have hk'_le : (gl2ZHatProj.{u} k').ker ≤ H :=
    (ker_gl2ZHatProj_le_of_dvd (Dvd.intro_left 2 rfl)).trans hk
  let m : ℕ+ := ⟨(k' : ℕ) ^ 4, pow_pos k'.pos 4⟩
  refine hasSL2ZHatLevel_iff.mpr ⟨m, fun g hg ↦ ?_⟩
  obtain ⟨hg_ker, hg_det⟩ := mem_sl2PrincipalCongruence_iff.mp hg
  rw [mem_ker_gl2ZHatProj_iff_forall_prime_pow] at hg_ker
  have hcomp : ∀ ℓ : Nat.Primes, ∃ x y : Fin 7 → GL (Fin 2) ℤ_[ℓ],
      (∀ i, Matrix.GeneralLinearGroup.map
        (PadicInt.toZModPow ((k' : ℕ).factorization ℓ)) (x i) = 1) ∧
      (∀ i, Matrix.GeneralLinearGroup.map
        (PadicInt.toZModPow ((k' : ℕ).factorization ℓ)) (y i) = 1) ∧
      gl2ZHatEquivPiPadic.{u} g ℓ = ⁅x 0, y 0⁆ * ⁅x 1, y 1⁆ * ⁅x 2, y 2⁆ * ⁅x 3, y 3⁆ *
        ⁅x 4, y 4⁆ * ⁅x 5, y 5⁆ * ⁅x 6, y 6⁆ := fun ℓ ↦ by
    have hdet_ℓ : (gl2ZHatEquivPiPadic.{u} g ℓ).det = 1 := by
      apply Units.ext; simpa [Matrix.det_fin_two] using
        congrArg (fun x : Additive zHat.{u} ↦ zHat.component (ℓ : ℕ) x) (congrArg Units.val hg_det)
    by_cases ha : (k' : ℕ).factorization ℓ = 0
    · have hℓ2 : (ℓ : ℕ) ≠ 2 := fun h2 ↦ by
        have hpos := Nat.Prime.factorization_pos_of_dvd Nat.prime_two k'.ne_zero
          (Dvd.intro (k : ℕ) rfl)
        rw [h2] at ha; omega
      obtain ⟨x, y, hxy⟩ := exists_seven_commutators_padic_zero ℓ hℓ2 _ hdet_ℓ
      have : Subsingleton (ZMod ((ℓ : ℕ) ^ ((k' : ℕ).factorization ℓ))) := by
        rw [ha, pow_zero]; infer_instance
      exact ⟨x, y, fun _ ↦ by ext i j; exact Subsingleton.elim _ _,
        fun _ ↦ by ext i j; exact Subsingleton.elim _ _, hxy⟩
    · have hgℓ := hg_ker ℓ
      rw [show (m : ℕ).factorization ℓ = 4 * (k' : ℕ).factorization ℓ by
        simp [m, Nat.factorization_pow]] at hgℓ
      exact exists_seven_commutators_padic_pos ℓ _ ha _ hdet_ℓ hgℓ
  choose x y hx hy hprod using hcomp
  let X : Fin 7 → GL (Fin 2) (Additive zHat.{u}) :=
    fun i ↦ gl2ZHatEquivPiPadic.{u}.symm fun ℓ ↦ x ℓ i
  let Y : Fin 7 → GL (Fin 2) (Additive zHat.{u}) :=
    fun i ↦ gl2ZHatEquivPiPadic.{u}.symm fun ℓ ↦ y ℓ i
  have hX : ∀ i, X i ∈ H := fun i ↦ hk'_le <| (mem_ker_gl2ZHatProj_iff_forall_prime_pow k' _).mpr
    fun ℓ ↦ by rw [gl2ZHatEquivPiPadic_apply, gl2ZHatEquivPiPadic_symm_component]; exact hx ℓ i
  have hY : ∀ i, Y i ∈ H := fun i ↦ hk'_le <| (mem_ker_gl2ZHatProj_iff_forall_prime_pow k' _).mpr
    fun ℓ ↦ by rw [gl2ZHatEquivPiPadic_apply, gl2ZHatEquivPiPadic_symm_component]; exact hy ℓ i
  have hg_prod : g = ⁅X 0, Y 0⁆ * ⁅X 1, Y 1⁆ * ⁅X 2, Y 2⁆ * ⁅X 3, Y 3⁆ *
      ⁅X 4, Y 4⁆ * ⁅X 5, Y 5⁆ * ⁅X 6, Y 6⁆ := by
    apply gl2ZHatEquivPiPadic.{u}.injective; funext ℓ
    rw [hprod ℓ]; simp only [map_mul, map_inv, commutatorElement_def,
      gl2ZHatEquivPiPadic_apply, X, Y, gl2ZHatEquivPiPadic_symm_component]
  rw [hg_prod]
  have hm (i : Fin 7) : ⁅X i, Y i⁆ ∈ ⁅H, H⁆ := Subgroup.commutator_mem_commutator (hX i) (hY i)
  exact ⁅H, H⁆.mul_mem (⁅H, H⁆.mul_mem (⁅H, H⁆.mul_mem (⁅H, H⁆.mul_mem
    (⁅H, H⁆.mul_mem (⁅H, H⁆.mul_mem (hm 0) (hm 1)) (hm 2)) (hm 3)) (hm 4)) (hm 5)) (hm 6)

/-- Every prime dividing the level of `agreeableClosure H` (for a congruence subgroup $H$) divides
the $\mathrm{SL}_2$-level of $[H, H]$. -/
theorem prime_dvd_of_dvd_gl2ZHatLevel_agreeableClosure
    {H : Subgroup (GL (Fin 2) (Additive zHat.{u}))} (h : IsCongruenceGL2ZHatSubgroup H)
    {p : ℕ} (hp : p.Prime) (hpd : p ∣ gl2ZHatLevel (agreeableClosure H)) :
    p ∣ sl2ZHatLevel ⁅H, H⁆ := prime_dvd_of_dvd_gl2ZHatLevel_agreeableClosureAt h hp hpd

end SL2LevelAndAgreeableClosure

/-! ### Non-vacuity witnesses at levels $2, 3, 6$ and non-congruence counterexample -/

section Witnesses

/-- Concrete witness: $B_0(2)$ has exact level $2$. -/
theorem gl2ZHatLevel_borelGL2ZHat_two : gl2ZHatLevel (borelGL2ZHat.{u} 2) = 2 :=
  gl2ZHatLevel_borelGL2ZHat 2
/-- Concrete witness: $B_0(6)$ has exact level $6$. -/
theorem gl2ZHatLevel_borelGL2ZHat_six : gl2ZHatLevel (borelGL2ZHat.{u} 6) = 6 :=
  gl2ZHatLevel_borelGL2ZHat 6
/-- Concrete witness: $\ker \pi_2 \sqcup \ker \pi_3 = \mathrm{GL}_2(\widehat{\mathbb{Z}})$. -/
theorem ker_gl2ZHatProj_two_sup_three :
    (gl2ZHatProj.{u} 2).ker ⊔ (gl2ZHatProj.{u} 3).ker = ⊤ := by
  have hgcd : gcdPos 3 2 = 1 := Subtype.ext (by decide)
  rw [ker_gl2ZHatProj_sup_ker_gl2ZHatProj.{u} 3 2, hgcd, ker_gl2ZHatProj_one]
/-- Concrete witness: $B_1(3)$ is strictly contained in $B_0(3)$. -/
theorem unipotentBorelGL2ZHat_three_lt_borelGL2ZHat_three :
    unipotentBorelGL2ZHat.{u} 3 < borelGL2ZHat.{u} 3 := by
  refine lt_of_le_of_ne (unipotentBorelGL2ZHat_le_borelGL2ZHat 3) fun heq ↦ ?_
  have hmem : negIdGL2 (Additive zHat.{u}) ∈ unipotentBorelGL2ZHat.{u} 3 :=
    heq ▸ negIdGL2_mem_borelGL2ZHat 3
  rw [mem_unipotentBorelGL2ZHat_iff] at hmem
  have h00 : zHat.toZMod.{u} 3 (-1 : Additive zHat.{u}) = 1 := by
    simpa [val_negIdGL2] using hmem.2
  rw [map_neg, map_one] at h00; exact (by decide : (-1 : ZMod 3) ≠ 1) h00
/-- Concrete witness: $B_0(3)$ is strictly contained in $\mathrm{GL}_2(\widehat{\mathbb{Z}})$. -/
theorem borelGL2ZHat_three_lt_top : borelGL2ZHat.{u} 3 < ⊤ := by
  refine lt_of_le_of_ne le_top fun heq ↦ ?_
  have hmem : lowerTransvGL2 (1 : Additive zHat.{u}) ∈ borelGL2ZHat.{u} 3 := by rw [heq]; trivial
  have h10 : zHat.toZMod.{u} 3 (1 : Additive zHat.{u}) = 0 := by
    simpa [mem_borelGL2ZHat_iff, lowerTransvGL2, mat2] using hmem
  rw [map_one] at h10; exact (by decide : (1 : ZMod 3) ≠ 0) h10
/-- Concrete witness at level $6$: $\ker \pi'_2 \sqcup B_0(6) = B_0(2)$. -/
theorem sl2PrincipalCongruence_two_sup_borelGL2ZHat_six :
    sl2PrincipalCongruence.{u} 2 ⊔ borelGL2ZHat.{u} 6 = borelGL2ZHat.{u} 2 := by
  have hgcd : gcdPos 2 6 = 2 := Subtype.ext (by decide)
  rw [sl2PrincipalCongruence_sup_borelGL2ZHat, hgcd]

/-- Negative witness: $\bot \le \mathrm{GL}_2(\widehat{\mathbb{Z}})$ has no
$\mathrm{SL}_2$-level. -/
theorem not_hasSL2ZHatLevel_bot :
    ¬ HasSL2ZHatLevel (⊥ : Subgroup (GL (Fin 2) (Additive zHat.{u}))) := by
  intro h; obtain ⟨n, hn⟩ := hasSL2ZHatLevel_iff.mp h
  let t : GL (Fin 2) (Additive zHat.{u}) := lowerTransvGL2 (n : Additive zHat.{u})
  have ht_sl : t ∈ sl2PrincipalCongruence.{u} n := by
    rw [mem_sl2PrincipalCongruence_iff]
    exact ⟨by rw [MonoidHom.mem_ker]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [t, lowerTransvGL2, mat2],
      by apply Units.ext; simp [t, lowerTransvGL2, mat2, Matrix.det_fin_two]⟩
  have h10 := congrArg (fun M : GL (Fin 2) (Additive zHat.{u}) ↦ M.1 1 0)
    (Subgroup.mem_bot.mp (hn ht_sl))
  simp [t, lowerTransvGL2, mat2] at h10
/-- Negative witness: $\bot \le \mathrm{GL}_2(\widehat{\mathbb{Z}})$ is not a congruence
subgroup. -/
theorem not_isCongruenceGL2ZHatSubgroup_bot :
    ¬ IsCongruenceGL2ZHatSubgroup (⊥ : Subgroup (GL (Fin 2) (Additive zHat.{u}))) :=
  fun h ↦ not_hasSL2ZHatLevel_bot h.hasSL2ZHatLevel
@[simp] theorem gl2ZHatLevel_bot :
    gl2ZHatLevel (⊥ : Subgroup (GL (Fin 2) (Additive zHat.{u}))) = 0 :=
  gl2ZHatLevel_eq_zero_iff.mpr not_isCongruenceGL2ZHatSubgroup_bot
@[simp] theorem sl2ZHatLevel_bot :
    sl2ZHatLevel (⊥ : Subgroup (GL (Fin 2) (Additive zHat.{u}))) = 0 :=
  sl2ZHatLevel_eq_zero_iff.mpr not_hasSL2ZHatLevel_bot
end Witnesses

end Matrix.GeneralLinearGroup
