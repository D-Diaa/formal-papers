/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import PaperLib.GroupTheory.Profinite.Massey.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Nilpotent

/-!
# Dwyer's Upper-Unitriangular Correspondence for Higher Massey Products

For a topological group `G` and modulus `p : ℕ`, Dwyer's correspondence (*Homology, Massey products
and maps between groups*, J. Pure Appl. Algebra 6 (1975), 177–190) characterizes both the
definedness and the vanishing of an `n`-fold Massey product `⟨α₀, …, α_{n-1}⟩` with trivial
`ZMod p` coefficients in terms of continuous homomorphisms into the upper-unitriangular group
`U_{n+1}(ZMod p)` and its central quotient `U_{n+1}(ZMod p) ⧸ Z(U_{n+1}(ZMod p))`. All results in
this module are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Specifically, for `2 ≤ n` and any modulus `p : ℕ`:
1. The center of `upperUnitriangularGroup (Fin (n + 1)) R` (for `1 ≤ n` and any ring `R`) equals
   the `n`-th superdiagonal subgroup `superdiagonalSubgroup n`, consisting of the corner
   transvections `cornerTransvection hn a = 1 + a E_{0, n}`.
2. `0 ∈ masseyProduct p G α` holds if and only if there exists a continuous homomorphism
   `ρ : G →ₜ* upperUnitriangularGroup (Fin (n + 1)) (ZMod p)` whose `(h, h + 1)` superdiagonal
   entry is `cohomFpEval p G (α h)` for every `h : Fin n` (Dwyer's criterion, part (b)).
3. `(masseyProduct p G α).Nonempty` holds (when `[NeZero p]`) if and only if there exists a
   continuous homomorphism `ρbar : G →ₜ* unitriangularModCenter n (ZMod p)` whose `(h, h + 1)`
   superdiagonal entry is `cohomFpEval p G (α h)` for every `h : Fin n` (Dwyer's criterion,
   part (a)).
4. If `(masseyProduct p G α).Nonempty` (`n : ℕ`) and `α h₀ = 0` for some `h₀ : Fin n`, then
   `0 ∈ masseyProduct p G α` (Blumer–Cassella–Quadrelli, J. Pure Appl. Algebra 227 (2023),
   Lemma 2.5(a)).

## Main definitions

* `ProfiniteMassey.cornerTransvectionMatrix`, `ProfiniteMassey.cornerTransvection`,
  `ProfiniteMassey.cornerTransvectionHom`: the corner transvection `1 + a E_{0, n}` in
  `U_{n+1}(R)` and its additive-to-multiplicative group homomorphism.
* `ProfiniteMassey.unitriangularModCenter`, `ProfiniteMassey.unitriangularModCenterMk`,
  `ProfiniteMassey.unitriangularSuperdiagHom`, `ProfiniteMassey.unitriangularModCenterSuperdiag`:
  the central quotient `U_{n+1}(R) ⧸ Z(U_{n+1}(R))` and its non-corner superdiagonal readouts.
* `ProfiniteMassey.mkUpperUnitriangular`, `ProfiniteMassey.MasseyCochains.ofUnitriangularHom`,
  `ProfiniteMassey.MasseyCochains.toUnitriangularHom`,
  `ProfiniteMassey.MasseyCochains.toUnitriangularModCenterHom`: assembly and extraction bridges
  between `MasseyCochains` defining systems and continuous representations into `U_{n+1}(ZMod p)`
  and `unitriangularModCenter n (ZMod p)`.

## Main results

* `PaperLib.ProfiniteMassey.cornerTransvection_injective`,
  `PaperLib.ProfiniteMassey.cornerTransvectionHom_injective`,
  `ProfiniteMassey.cornerTransvection_mem_center`,
  `ProfiniteMassey.eq_cornerTransvection_of_mem_center`,
  `ProfiniteMassey.center_upperUnitriangularGroup_eq_superdiagonalSubgroup`: injectivity of corner
  transvections and identification of `Z(U_{n+1}(R))` with `superdiagonalSubgroup n` for `1 ≤ n`.
* `ProfiniteMassey.zero_mem_masseyProduct_iff_exists_unitriangularHom`: Dwyer's criterion,
  part (b), characterizing `0 ∈ masseyProduct p G α`.
* `ProfiniteMassey.masseyProduct_nonempty_iff_exists_unitriangularModCenterHom`: Dwyer's criterion,
  part (a), characterizing `(masseyProduct p G α).Nonempty`.
* `ProfiniteMassey.zero_mem_masseyProduct_of_eq_zero`: vanishing of a defined Massey product
  whenever one of its entries vanishes.

## References

* S. Blumer, A. Cassella, and C. Quadrelli, J. Pure Appl. Algebra **227** (2023), Lemma 2.5(a).
* W. G. Dwyer, *Homology, Massey products and maps between groups*, J. Pure Appl. Algebra **6**
  (1975), 177–190, `doi:10.1016/0022-4049(75)90006-7`.
* J. Gärtner, *Higher Massey products in the cohomology of mild pro-p-groups*, Journal of Algebra
  (2014), `doi:10.1016/j.jalgebra.2014.07.023`.
* J. P. May, *Matric Massey products*, J. Algebra **12** (1969), 533–568,
  `doi:10.1016/0021-8693(69)90027-1`.
* J. Mináč and N. D. Tân, *Triple Massey products and Galois theory*, Journal of the European
  Mathematical Society (2016), `doi:10.4171/jems/665`.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, Springer-Verlag, Berlin
  (2008), `doi:10.1007/978-3-540-37889-1`.
* L. Ribes and P. Zalesskii, *Profinite Groups*, Springer-Verlag, Berlin (2010),
  `doi:10.1007/978-3-642-01642-4`.
* J.-P. Serre, *Galois Cohomology*, Springer-Verlag, Berlin (1997),
  `doi:10.1007/978-3-642-59141-9`.

## Tags

Massey product, Dwyer correspondence, upper-unitriangular group, profinite group, group cohomology
-/

public section

namespace ProfiniteMassey

open Matrix TauCeti TauCeti.UpperUnitriangularGroup
open scoped commutatorElement

universe u

-- Preferring the ring path keeps a single additive structure on `ZMod p`.
attribute [local instance 2000] Ring.toAddCommGroup

/-! ### 1. Corner transvections and the center of `upperUnitriangularGroup` -/

section CornerTransvection

variable {R : Type*} [Ring R]

private lemma zero_ne_last_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    (0 : Fin (n + 1)) ≠ Fin.last n := by
  simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]
  omega

/-- The raw `(n + 1) × (n + 1)` matrix `1 + a E_{0, n}` with `a : R` in the top-right corner. -/
@[expose] def cornerTransvectionMatrix (n : ℕ) (a : R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  1 + Matrix.single 0 (Fin.last n) a

/-- Entrywise evaluation of `ProfiniteMassey.cornerTransvectionMatrix`. -/
theorem cornerTransvectionMatrix_apply (n : ℕ) (a : R) (i j : Fin (n + 1)) :
    cornerTransvectionMatrix n a i j =
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j +
        if i = 0 ∧ j = Fin.last n then a else 0 := by
  simp only [cornerTransvectionMatrix, Matrix.add_apply, Matrix.single_apply]
  congr 1
  simp only [eq_comm]

/-- Every corner transvection matrix `1 + a E_{0, n}` (`1 ≤ n`) is upper unitriangular. -/
theorem isUpperUnitriangular_cornerTransvectionMatrix {n : ℕ} (hn : 1 ≤ n) (a : R) :
    (cornerTransvectionMatrix n a).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [id_eq] at hij
    rw [cornerTransvectionMatrix_apply, Matrix.one_apply_ne hij.ne', zero_add, ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩
    exact absurd hij (by simp)
  · rw [cornerTransvectionMatrix_apply, Matrix.one_apply_eq]
    have hnot : ¬(i = 0 ∧ i = Fin.last n) := fun h ↦
      zero_ne_last_of_one_le hn (h.1.symm.trans h.2)
    simp [hnot]

/-- The central corner transvection `1 + a E_{0, n} ∈ U_{n+1}(R)` for `1 ≤ n`. -/
@[expose] noncomputable def cornerTransvection {n : ℕ} (hn : 1 ≤ n) (a : R) :
    upperUnitriangularGroup (Fin (n + 1)) R :=
  ⟨(isUpperUnitriangular_cornerTransvectionMatrix hn a).toGL,
    UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup _⟩

/-- Entrywise evaluation of `ProfiniteMassey.cornerTransvection`. -/
@[simp, grind =] theorem coe_cornerTransvection_apply {n : ℕ} (hn : 1 ≤ n) (a : R)
    (i j : Fin (n + 1)) :
    ((cornerTransvection hn a : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j =
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j +
        if i = 0 ∧ j = Fin.last n then a else 0 := by
  change (isUpperUnitriangular_cornerTransvectionMatrix hn a).toGL.val i j = _
  rw [IsUpperUnitriangular.coe_toGL, cornerTransvectionMatrix_apply]

/-- The zero corner transvection is the identity matrix. -/
@[simp, grind =] theorem cornerTransvection_zero {n : ℕ} (hn : 1 ≤ n) :
    cornerTransvection hn (0 : R) = 1 := by
  ext i j hij
  simp [Matrix.one_apply_ne hij.ne]

/-- Corner transvections convert addition in `R` into multiplication in `U_{n+1}(R)`. -/
@[simp, grind =] theorem cornerTransvection_add {n : ℕ} (hn : 1 ≤ n) (a b : R) :
    cornerTransvection hn (a + b) = cornerTransvection hn a * cornerTransvection hn b := by
  apply Subtype.ext
  apply Units.ext
  simp only [Subgroup.coe_mul, Units.val_mul]
  change (isUpperUnitriangular_cornerTransvectionMatrix hn (a + b)).toGL.val =
    (isUpperUnitriangular_cornerTransvectionMatrix hn a).toGL.val *
      (isUpperUnitriangular_cornerTransvectionMatrix hn b).toGL.val
  rw [IsUpperUnitriangular.coe_toGL, IsUpperUnitriangular.coe_toGL, IsUpperUnitriangular.coe_toGL]
  have hsingle : Matrix.single (0 : Fin (n + 1)) (Fin.last n) a *
      Matrix.single (0 : Fin (n + 1)) (Fin.last n) b = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = 0
    · subst hk
      have hne : Fin.last n ≠ (0 : Fin (n + 1)) := (zero_ne_last_of_one_le hn).symm
      simp [Matrix.single_apply, hne]
    · have hne : (0 : Fin (n + 1)) ≠ k := Ne.symm hk
      simp [Matrix.single_apply, hne]
  have hadd : Matrix.single (0 : Fin (n + 1)) (Fin.last n) (a + b) =
      Matrix.single 0 (Fin.last n) a + Matrix.single 0 (Fin.last n) b := by
    ext i j
    simp only [Matrix.add_apply, Matrix.single_apply]
    split_ifs <;> simp
  simp only [cornerTransvectionMatrix, hadd, add_mul, mul_add, one_mul, mul_one, hsingle, add_zero,
    add_assoc]

/-- `cornerTransvection hn` as a group homomorphism from `(R, +)` to `U_{n+1}(R)`. -/
@[expose] noncomputable def cornerTransvectionHom {n : ℕ} (hn : 1 ≤ n) :
    Multiplicative R →* upperUnitriangularGroup (Fin (n + 1)) R where
  toFun x := cornerTransvection hn (Multiplicative.toAdd x)
  map_one' := cornerTransvection_zero hn
  map_mul' x y := cornerTransvection_add hn (Multiplicative.toAdd x) (Multiplicative.toAdd y)

/-- Negation inside `cornerTransvection` corresponds to group inversion. -/
@[simp, grind =] theorem cornerTransvection_neg {n : ℕ} (hn : 1 ≤ n) (a : R) :
    cornerTransvection hn (-a) = (cornerTransvection hn a)⁻¹ := by
  have h : cornerTransvection hn (-a) * cornerTransvection hn a = 1 := by
    rw [← cornerTransvection_add, neg_add_cancel, cornerTransvection_zero]
  exact eq_inv_of_mul_eq_one_left h

/-- Subtraction inside `cornerTransvection` corresponds to division in `U_{n+1}(R)`. -/
@[simp, grind =] theorem cornerTransvection_sub {n : ℕ} (hn : 1 ≤ n) (a b : R) :
    cornerTransvection hn (a - b) = cornerTransvection hn a * (cornerTransvection hn b)⁻¹ := by
  rw [sub_eq_add_neg, cornerTransvection_add, cornerTransvection_neg]

/-- Scalar multiplication by `k : ℕ` inside `cornerTransvection` corresponds to group power. -/
theorem cornerTransvection_nsmul {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (a : R) :
    cornerTransvection hn (k • a) = (cornerTransvection hn a) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, cornerTransvection_add, pow_succ, ih]

/-- Scalar multiplication by `k : ℤ` inside `cornerTransvection` corresponds to integer power. -/
theorem cornerTransvection_zsmul {n : ℕ} (hn : 1 ≤ n) (k : ℤ) (a : R) :
    cornerTransvection hn (k • a) = (cornerTransvection hn a) ^ k := by
  cases k with
  | ofNat m =>
    change cornerTransvection hn ((m : ℤ) • a) = (cornerTransvection hn a) ^ (m : ℤ)
    rw [natCast_zsmul, cornerTransvection_nsmul, zpow_natCast]
  | negSucc m =>
    rw [negSucc_zsmul, cornerTransvection_neg, cornerTransvection_nsmul, zpow_negSucc]

private lemma isUpperUnitriangular_mul_single_corner {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : M.IsUpperUnitriangular) (a : R) :
    M * Matrix.single (0 : Fin (n + 1)) (Fin.last n) a =
      Matrix.single 0 (Fin.last n) a := by
  ext i j
  rw [Matrix.mul_apply, Matrix.single_apply]
  by_cases hj : j = Fin.last n
  · subst hj
    have hterm : ∀ k : Fin (n + 1),
        M i k * Matrix.single (0 : Fin (n + 1)) (Fin.last n) a k (Fin.last n) =
        if k = 0 then M i 0 * a else 0 := by
      intro k
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simp [hk0, Ne.symm hk0]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hi : i = 0
    · subst hi; simp [hM.apply_diag]
    · simp [Ne.symm hi, hM.isUpperTriangular (Fin.pos_of_ne_zero hi)]
  · have hlnj : Fin.last n ≠ j := Ne.symm hj
    have hsum : (∑ k : Fin (n + 1),
        M i k * Matrix.single (0 : Fin (n + 1)) (Fin.last n) a k j) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [hlnj]
    rw [hsum, ite_eq_right fun h ↦ hlnj h.2]

private lemma single_corner_mul_isUpperUnitriangular {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : M.IsUpperUnitriangular) (a : R) :
    Matrix.single (0 : Fin (n + 1)) (Fin.last n) a * M =
      Matrix.single 0 (Fin.last n) a := by
  ext i j
  rw [Matrix.mul_apply, Matrix.single_apply]
  by_cases hi : i = 0
  · subst hi
    have hterm : ∀ k : Fin (n + 1),
        Matrix.single (0 : Fin (n + 1)) (Fin.last n) a 0 k * M k j =
        if k = Fin.last n then a * M (Fin.last n) j else 0 := by
      intro k
      by_cases hkn : k = Fin.last n
      · subst hkn; simp
      · simp [hkn, Ne.symm hkn]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hj : j = Fin.last n
    · subst hj; simp [hM.apply_diag]
    · have h0 : M (Fin.last n) j = 0 :=
        hM.isUpperTriangular (lt_of_le_of_ne (Fin.le_last j) hj)
      rw [ite_eq_right fun h ↦ hj h.2.symm, h0, mul_zero]
  · have h0i : (0 : Fin (n + 1)) ≠ i := Ne.symm hi
    have hsum : (∑ k : Fin (n + 1),
        Matrix.single (0 : Fin (n + 1)) (Fin.last n) a i k * M k j) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [h0i]
    rw [hsum, ite_eq_right fun h ↦ h0i h.1]

/-- Every corner transvection `1 + a E_{0, n}` lies in the center of `U_{n+1}(R)`. -/
theorem cornerTransvection_mem_center {n : ℕ} (hn : 1 ≤ n) (a : R) :
    cornerTransvection hn a ∈ Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R) := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Subtype.ext
  apply Units.ext
  simp only [Subgroup.coe_mul, Units.val_mul]
  change ((g : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *
      (isUpperUnitriangular_cornerTransvectionMatrix hn a).toGL.val =
    (isUpperUnitriangular_cornerTransvectionMatrix hn a).toGL.val *
      ((g : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
  rw [IsUpperUnitriangular.coe_toGL]
  have hg := UpperUnitriangularGroup.isUpperUnitriangular g
  simp only [cornerTransvectionMatrix, mul_add, add_mul, mul_one, one_mul]
  rw [isUpperUnitriangular_mul_single_corner hg a,
    single_corner_mul_isUpperUnitriangular hg a]

/-- Every corner transvection commutes with every element of `U_{n+1}(R)`. -/
theorem commute_cornerTransvection {n : ℕ} (hn : 1 ≤ n) (a : R)
    (g : upperUnitriangularGroup (Fin (n + 1)) R) :
    Commute (cornerTransvection hn a) g :=
  (Subgroup.mem_center_iff.mp (cornerTransvection_mem_center hn a) g).symm

private lemma mul_cornerTransvection_apply {n : ℕ} (hn : 1 ≤ n)
    (U : upperUnitriangularGroup (Fin (n + 1)) R) (a : R) (i j : Fin (n + 1)) :
    (((U * cornerTransvection hn a : upperUnitriangularGroup (Fin (n + 1)) R) :
        GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j =
      ((U : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j +
        if i = 0 ∧ j = Fin.last n then a else 0 := by
  have hmat : (((U * cornerTransvection hn a : upperUnitriangularGroup (Fin (n + 1)) R) :
        GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) =
      ((U : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) +
        Matrix.single 0 (Fin.last n) a := by
    change U.val.val * (isUpperUnitriangular_cornerTransvectionMatrix hn a).toGL.val = U.val.val + _
    rw [IsUpperUnitriangular.coe_toGL, cornerTransvectionMatrix, mul_add, mul_one,
      isUpperUnitriangular_mul_single_corner (UpperUnitriangularGroup.isUpperUnitriangular U) a]
  rw [hmat, Matrix.add_apply, Matrix.single_apply]
  simp only [eq_comm]

private lemma isUpperUnitriangular_elementary {n : ℕ} {i j : Fin (n + 1)} (hij : i < j) :
    ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) + Matrix.single i j 1).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
  · dsimp only [id_eq] at hab
    rw [Matrix.add_apply, Matrix.one_apply_ne hab.ne', Matrix.single_apply, zero_add]
    have hnot : ¬(i = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩
      exact lt_asymm hij hab
    simp [hnot]
  · rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
    have hnot : ¬(i = a ∧ j = a) := by
      rintro ⟨rfl, rfl⟩
      exact lt_irrefl _ hij
    simp [hnot]

private lemma one_add_single_mul_apply {n : ℕ} (p q r s : Fin (n + 1))
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    ((((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) + Matrix.single p q 1) * M :
        Matrix (Fin (n + 1)) (Fin (n + 1)) R)) r s =
      M r s + if p = r then M q s else 0 := by
  rw [add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  have hterm : ∀ k : Fin (n + 1),
      Matrix.single p q (1 : R) r k * M k s =
        if k = q then (if p = r then M q s else 0) else 0 := by
    intro k
    by_cases hkq : k = q
    · subst hkq
      by_cases hpr : p = r <;> simp [hpr]
    · simp [hkq, Ne.symm hkq]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma mul_one_add_single_apply {n : ℕ} (p q r s : Fin (n + 1))
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    ((M * ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) + Matrix.single p q 1) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) R)) r s =
      M r s + if q = s then M r p else 0 := by
  rw [mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  have hterm : ∀ k : Fin (n + 1),
      M r k * Matrix.single p q (1 : R) k s =
        if k = p then (if q = s then M r p else 0) else 0 := by
    intro k
    by_cases hkp : k = p
    · subst hkp
      by_cases hqs : q = s <;> simp [hqs]
    · simp [hkp, Ne.symm hkp]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Every central element of `U_{n+1}(R)` (`1 ≤ n`) is a corner transvection `1 + a E_{0, n}`. -/
theorem eq_cornerTransvection_of_mem_center {n : ℕ} (hn : 1 ≤ n)
    {z : upperUnitriangularGroup (Fin (n + 1)) R}
    (hz : z ∈ Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) :
    z = cornerTransvection hn
      (((z : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) 0 (Fin.last n)) := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    ((z : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
  ext i j hij
  rw [coe_cornerTransvection_apply, Matrix.one_apply_ne hij.ne, zero_add]
  by_cases h0n : i = 0 ∧ j = Fin.last n
  · rw [ite_eq_left_iff.2 fun h ↦ absurd h0n h, h0n.1, h0n.2]
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h h0n]
    change M i j = 0
    by_cases hi0 : i = 0
    · subst hi0
      have hjn : j < Fin.last n := lt_of_le_of_ne (Fin.le_last j) fun h ↦ h0n ⟨rfl, h⟩
      let e : upperUnitriangularGroup (Fin (n + 1)) R :=
        ⟨(isUpperUnitriangular_elementary hjn).toGL,
          UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup _⟩
      have hmat : ((((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) +
            Matrix.single j (Fin.last n) 1) * M : Matrix (Fin (n + 1)) (Fin (n + 1)) R))
            0 (Fin.last n) =
          ((M * ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) +
            Matrix.single j (Fin.last n) 1) : Matrix (Fin (n + 1)) (Fin (n + 1)) R))
            0 (Fin.last n) := by
        have heq :=
          congrArg (fun g : upperUnitriangularGroup (Fin (n + 1)) R ↦ g.val.val 0 (Fin.last n))
            (Subgroup.mem_center_iff.mp hz e)
        simpa only [Subgroup.coe_mul, Units.val_mul, e, IsUpperUnitriangular.coe_toGL] using heq
      rw [one_add_single_mul_apply, mul_one_add_single_apply] at hmat
      simp only [hij.ne', ite_false, ite_true, add_zero] at hmat
      exact add_left_cancel (hmat.symm.trans (add_zero (M 0 (Fin.last n))).symm)
    · have h0i : (0 : Fin (n + 1)) < i := Fin.pos_of_ne_zero hi0
      let e : upperUnitriangularGroup (Fin (n + 1)) R :=
        ⟨(isUpperUnitriangular_elementary h0i).toGL,
          UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup _⟩
      have hmat : ((((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) +
            Matrix.single 0 i 1) * M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)) 0 j =
          ((M * ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) +
            Matrix.single 0 i 1) : Matrix (Fin (n + 1)) (Fin (n + 1)) R)) 0 j := by
        have heq := congrArg (fun g : upperUnitriangularGroup (Fin (n + 1)) R ↦ g.val.val 0 j)
          (Subgroup.mem_center_iff.mp hz e)
        simpa only [Subgroup.coe_mul, Units.val_mul, e, IsUpperUnitriangular.coe_toGL] using heq
      rw [one_add_single_mul_apply, mul_one_add_single_apply] at hmat
      simp only [hij.ne, ite_false, ite_true, add_zero] at hmat
      exact add_left_cancel (hmat.trans (add_zero (M 0 j)).symm)

/-- **Center of `U_{n+1}(R)`**: for `1 ≤ n` and any ring `R`, the center of
`upperUnitriangularGroup (Fin (n + 1)) R` coincides with `superdiagonalSubgroup n`. -/
theorem center_upperUnitriangularGroup_eq_superdiagonalSubgroup {n : ℕ} (hn : 1 ≤ n) :
    Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R) =
      superdiagonalSubgroup (R := R) (n := n + 1) n := by
  ext z
  constructor
  · intro hz
    rw [eq_cornerTransvection_of_mem_center hn hz, mem_superdiagonalSubgroup_iff]
    intro i j hij
    rw [coe_cornerTransvection_apply, ite_eq_right_iff.2, add_zero]
    rintro ⟨rfl, rfl⟩
    simp only [Fin.val_zero, Fin.val_last] at hij
    omega
  · intro hz
    have hz' : z = cornerTransvection hn
        (((z : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) 0 (Fin.last n)) := by
      ext i j hij
      rw [coe_cornerTransvection_apply, Matrix.one_apply_ne hij.ne, zero_add]
      by_cases h0n : i = 0 ∧ j = Fin.last n
      · rw [ite_eq_left_iff.2 fun h ↦ absurd h0n h, h0n.1, h0n.2]
      · rw [ite_eq_right_iff.2 fun h ↦ absurd h h0n]
        have hlt : j.val < i.val + n := by
          have : i.val ≠ 0 ∨ j.val ≠ n := by
            by_contra h
            push Not at h
            exact h0n ⟨Fin.ext h.1, Fin.ext h.2⟩
          have : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
          have : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
          omega
        have hmem := (mem_superdiagonalSubgroup_iff n z).mp hz i j hlt
        simpa [Matrix.one_apply_ne hij.ne] using hmem
    rw [hz']
    exact cornerTransvection_mem_center hn _

end CornerTransvection

/-! ### 2. The central quotient `Ū_{n+1}(R)` and superdiagonal readouts -/

section ModCenter

/-- The quotient `U_{n+1}(R) ⧸ Z(U_{n+1}(R))` of the upper-unitriangular group by its center. -/
@[expose] def unitriangularModCenter (n : ℕ) (R : Type*) [Ring R] : Type _ :=
  upperUnitriangularGroup (Fin (n + 1)) R ⧸
    Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)

/-- Quotient group structure on `Ū_{n+1}(R)`. -/
instance instGroupUnitriangularModCenter (n : ℕ) (R : Type*) [Ring R] :
    Group (unitriangularModCenter n R) :=
  QuotientGroup.Quotient.group _

/-- Quotient topology on `Ū_{n+1}(R)` induced from `U_{n+1}(R)`. -/
instance instTopologicalSpaceUnitriangularModCenter (n : ℕ) (R : Type*) [Ring R]
    [TopologicalSpace R] : TopologicalSpace (unitriangularModCenter n R) :=
  instTopologicalSpaceQuotient

/-- Topological group structure on `Ū_{n+1}(R)` when `R` is a topological ring. -/
instance instIsTopologicalGroupUnitriangularModCenter (n : ℕ) (R : Type*) [Ring R]
    [TopologicalSpace R] [IsTopologicalRing R] :
    IsTopologicalGroup (unitriangularModCenter n R) :=
  QuotientGroup.instIsTopologicalGroup _

/-- Discrete topology on `Ū_{n+1}(ZMod p)` for `[NeZero p]`. -/
instance instDiscreteTopologyUnitriangularModCenterZMod (n p : ℕ) [NeZero p] :
    DiscreteTopology (unitriangularModCenter n (ZMod p)) := by
  change DiscreteTopology (upperUnitriangularGroup (Fin (n + 1)) (ZMod p) ⧸
    Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) (ZMod p)))
  rw [discreteTopology_iff_isOpen_singleton_one]
  exact isOpen_discrete _

/-- The canonical quotient homomorphism `U_{n+1}(R) →* Ū_{n+1}(R)`. -/
@[expose] def unitriangularModCenterMk (n : ℕ) (R : Type*) [Ring R] :
    upperUnitriangularGroup (Fin (n + 1)) R →* unitriangularModCenter n R :=
  QuotientGroup.mk' (Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R))

/-- The canonical projection `unitriangularModCenterMk n R` is surjective. -/
theorem unitriangularModCenterMk_surjective (n : ℕ) (R : Type*) [Ring R] :
    Function.Surjective (unitriangularModCenterMk n R) :=
  QuotientGroup.mk'_surjective _

/-- The `(h, h + 1)` superdiagonal entry as a homomorphism on `U_{n+1}(R)`. -/
@[expose] def unitriangularSuperdiagHom {n : ℕ} {R : Type*} [Ring R] (h : Fin n) :
    upperUnitriangularGroup (Fin (n + 1)) R →* Multiplicative R where
  toFun g := Multiplicative.ofAdd
    (((g : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) h.castSucc h.succ)
  map_one' := by
    apply Multiplicative.toAdd.injective
    simp [Matrix.one_apply_ne h.castSucc_lt_succ.ne]
  map_mul' g₁ g₂ := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd, Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, toAdd_mul]
    have hg₁ := UpperUnitriangularGroup.isUpperUnitriangular g₁
    have hg₂ := UpperUnitriangularGroup.isUpperUnitriangular g₂
    have hsummand : ∀ k : Fin (n + 1),
        ((g₁ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) h.castSucc k *
          ((g₂ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) k h.succ =
        (if k = h.castSucc then
            ((g₂ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) h.castSucc h.succ
          else 0) +
        (if k = h.succ then
            ((g₁ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) h.castSucc h.succ
          else 0) := by
      intro k
      by_cases hk1 : k = h.castSucc
      · subst hk1
        simp [h.castSucc_lt_succ.ne]
      · by_cases hk2 : k = h.succ
        · subst hk2
          simp [h.castSucc_lt_succ.ne']
        · by_cases hlt : k < h.castSucc
          · have h0 :
                ((g₁ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) h.castSucc k =
                  0 :=
              hg₁.isUpperTriangular hlt
            rw [h0, zero_mul, ite_eq_right fun h1 ↦ absurd h1 hk1,
              ite_eq_right fun h2 ↦ absurd h2 hk2, add_zero]
          · have hgt : h.succ < k := by
              have hne1 : h.castSucc.val ≠ k.val := Fin.val_ne_of_ne (Ne.symm hk1)
              have hne2 : h.succ.val ≠ k.val := Fin.val_ne_of_ne (Ne.symm hk2)
              have hnotlt : ¬(k.val < h.castSucc.val) := hlt
              change h.succ.val < k.val
              simp only [Fin.val_castSucc, Fin.val_succ] at *
              omega
            have h0 :
                ((g₂ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) k h.succ = 0 :=
              hg₂.isUpperTriangular hgt
            rw [h0, mul_zero, ite_eq_right fun h1 ↦ absurd h1 hk1,
              ite_eq_right fun h2 ↦ absurd h2 hk2, add_zero]
    simp_rw [hsummand, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      add_comm]

/-- Evaluation of `ProfiniteMassey.unitriangularSuperdiagHom`. -/
@[simp, grind =] theorem unitriangularSuperdiagHom_apply {n : ℕ} {R : Type*} [Ring R]
    (h : Fin n) (g : upperUnitriangularGroup (Fin (n + 1)) R) :
    Multiplicative.toAdd (unitriangularSuperdiagHom h g) =
      ((g : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) h.castSucc h.succ := rfl

/-- Every non-corner superdiagonal homomorphism vanishes on the center of `U_{n+1}(R)`. -/
theorem unitriangularSuperdiagHom_eq_one_of_mem_center {n : ℕ} {R : Type*} [Ring R]
    (h : Fin n) (hne : (h.castSucc, h.succ) ≠ (0, Fin.last n))
    (z : upperUnitriangularGroup (Fin (n + 1)) R)
    (hz : z ∈ Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) :
    unitriangularSuperdiagHom h z = 1 := by
  have hn1 : 1 ≤ n := Nat.one_le_of_lt h.isLt
  rw [eq_cornerTransvection_of_mem_center hn1 hz]
  apply Multiplicative.toAdd.injective
  rw [unitriangularSuperdiagHom_apply, coe_cornerTransvection_apply,
    Matrix.one_apply_ne h.castSucc_lt_succ.ne, zero_add,
    ite_eq_right fun h0 ↦ absurd (Prod.ext h0.1 h0.2) hne, toAdd_one]

/-- The `(h, h + 1)` superdiagonal entry descended to `Ū_{n+1}(R)` for every non-corner
superdiagonal index `(h.castSucc, h.succ) ≠ (0, Fin.last n)`. -/
@[expose] noncomputable def unitriangularModCenterSuperdiag {n : ℕ} {R : Type*} [Ring R]
    (h : Fin n) (hne : (h.castSucc, h.succ) ≠ (0, Fin.last n)) :
    unitriangularModCenter n R →* Multiplicative R :=
  QuotientGroup.lift (Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R))
    (unitriangularSuperdiagHom h) (unitriangularSuperdiagHom_eq_one_of_mem_center h hne)

/-- Evaluation of `ProfiniteMassey.unitriangularModCenterSuperdiag` on a quotient element. -/
@[simp, grind =] theorem unitriangularModCenterSuperdiag_mk {n : ℕ} {R : Type*} [Ring R]
    (h : Fin n) (hne : (h.castSucc, h.succ) ≠ (0, Fin.last n))
    (g : upperUnitriangularGroup (Fin (n + 1)) R) :
    unitriangularModCenterSuperdiag h hne (unitriangularModCenterMk n R g) =
      unitriangularSuperdiagHom h g :=
  QuotientGroup.lift_mk' _ _ g

end ModCenter

/-! ### 3. Continuity into finite-modulus upper-unitriangular groups -/

section Continuity

/-- A map into `U_{n+1}(ZMod p)` is continuous whenever every matrix entry is continuous. -/
theorem continuous_upperUnitriangularGroup_of_entries {G : Type u} [TopologicalSpace G]
    {n p : ℕ} (f : G → upperUnitriangularGroup (Fin (n + 1)) (ZMod p))
    (hf : ∀ i j : Fin (n + 1),
      Continuous (fun g ↦ ((f g : GL (Fin (n + 1)) (ZMod p)) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p)) i j)) :
    Continuous f := by
  let entryMap : upperUnitriangularGroup (Fin (n + 1)) (ZMod p) →
      (Fin (n + 1) → Fin (n + 1) → ZMod p) :=
    fun U i j ↦ ((U : GL (Fin (n + 1)) (ZMod p)) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p)) i j
  have hinj : Function.Injective entryMap := by
    intro U₁ U₂ h
    ext i j _
    exact congrFun (congrFun h i) j
  have hcomp : f = Function.invFun entryMap ∘ (entryMap ∘ f) := by
    funext g
    exact (Function.leftInverse_invFun hinj (f g)).symm
  rw [hcomp]
  exact continuous_of_discreteTopology.comp (continuous_pi fun i ↦ continuous_pi fun j ↦ hf i j)

end Continuity

/-! ### 4. Assembly and extraction between `MasseyCochains` and `U_{n+1}(ZMod p)` -/

section Assembly

variable {p : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Assemble an upper-unitriangular group element from strictly upper-triangular entries
`a : Fin (n + 1) → Fin (n + 1) → R`. -/
@[expose] noncomputable def mkUpperUnitriangular {n : ℕ} {R : Type*} [Ring R]
    (a : Fin (n + 1) → Fin (n + 1) → R) : upperUnitriangularGroup (Fin (n + 1)) R :=
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun i j ↦ if i = j then 1 else if i < j then a i j else 0
  have hM : M.IsUpperUnitriangular := by
    rw [Matrix.isUpperUnitriangular_def]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ by simp [M]⟩
    dsimp only [id_eq] at hij
    simp [M, hij.ne', not_lt_of_gt hij]
  ⟨hM.toGL, UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hM⟩

/-- Entrywise evaluation of `ProfiniteMassey.mkUpperUnitriangular`. -/
@[simp, grind =] theorem coe_mkUpperUnitriangular_apply {n : ℕ} {R : Type*} [Ring R]
    (a : Fin (n + 1) → Fin (n + 1) → R) (i j : Fin (n + 1)) :
    ((mkUpperUnitriangular a : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j =
      if i = j then 1 else if i < j then a i j else 0 := by
  change (IsUpperUnitriangular.toGL _).val i j = _
  rw [IsUpperUnitriangular.coe_toGL]
  rfl

private lemma upperUnitriangular_mul_apply_of_lt {n : ℕ} {R : Type*} [Ring R]
    (U₁ U₂ : upperUnitriangularGroup (Fin (n + 1)) R) {i j : Fin (n + 1)} (hij : i < j) :
    (((U₁ * U₂ : upperUnitriangularGroup (Fin (n + 1)) R) :
        GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j =
      ((U₁ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j +
        ((U₂ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j +
        ∑ k ∈ Finset.Ioo i j,
          ((U₁ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i k *
            ((U₂ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) k j := by
  simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply]
  have hU₁ := UpperUnitriangularGroup.isUpperUnitriangular U₁
  have hU₂ := UpperUnitriangularGroup.isUpperUnitriangular U₂
  have hsummand : ∀ k : Fin (n + 1),
      ((U₁ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i k *
        ((U₂ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) k j =
      (if k = i then
          ((U₂ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j
        else 0) +
      (if k = j then
          ((U₁ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j
        else 0) +
      if k ∈ Finset.Ioo i j then
        ((U₁ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i k *
          ((U₂ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) k j
      else 0 := by
    intro k
    by_cases hki : k = i
    · subst hki; simp [hij.ne]
    · by_cases hkj : k = j
      · subst hkj; simp [hij.ne']
      · rw [ite_eq_right_iff.2 fun h ↦ absurd h hki, ite_eq_right_iff.2 fun h ↦ absurd h hkj]
        by_cases hlt1 : i < k
        · by_cases hlt2 : k < j
          · simp [hlt1, hlt2]
          · have hgt2 : j < k := lt_of_le_of_ne (not_lt.mp hlt2) (Ne.symm hkj)
            simp [hlt1, hlt2, hU₂.isUpperTriangular hgt2]
        · have hgt1 : k < i := lt_of_le_of_ne (not_lt.mp hlt1) hki
          simp [hlt1, hU₁.isUpperTriangular hgt1]
  calc
    ∑ k : Fin (n + 1),
        ((U₁ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i k *
          ((U₂ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) k j
      = ∑ k : Fin (n + 1),
          ((if k = i then
              ((U₂ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j
            else 0) +
          (if k = j then
              ((U₁ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j
            else 0) +
          if k ∈ Finset.Ioo i j then
            ((U₁ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i k *
              ((U₂ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) k j
          else 0) :=
        Finset.sum_congr rfl fun k _ ↦ hsummand k
    _ = ((U₁ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j +
          ((U₂ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j +
          ∑ k ∈ Finset.Ioo i j,
            ((U₁ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i k *
              ((U₂ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) k j := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Finset.sum_ite_mem, Finset.univ_inter]
        abel

private lemma mul_mkUpperUnitriangular_apply_of_lt {n : ℕ} {R : Type*} [Ring R]
    (a b : Fin (n + 1) → Fin (n + 1) → R) {i j : Fin (n + 1)} (hij : i < j) :
    (((mkUpperUnitriangular a * mkUpperUnitriangular b :
        upperUnitriangularGroup (Fin (n + 1)) R) : GL (Fin (n + 1)) R) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j =
      a i j + b i j + ∑ k ∈ Finset.Ioo i j, a i k * b k j := by
  rw [upperUnitriangular_mul_apply_of_lt _ _ hij]
  simp only [coe_mkUpperUnitriangular_apply, hij.ne, hij, ite_false, ite_true]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hik, hkj⟩ := Finset.mem_Ioo.mp hk
  simp [hik.ne, hik, hkj.ne, hkj]

private lemma mem_Ioo_ne_corner_left {n : ℕ} {i j k : Fin (n + 1)} (hk : k ∈ Finset.Ioo i j) :
    i < k ∧ (i, k) ≠ (0, Fin.last n) := by
  obtain ⟨hik, hkj⟩ := Finset.mem_Ioo.mp hk
  refine ⟨hik, fun h ↦ ?_⟩
  have hkn : k = Fin.last n := congrArg Prod.snd h
  subst hkn
  exact not_lt_of_ge (Fin.le_last j) hkj

private lemma mem_Ioo_ne_corner_right {n : ℕ} {i j k : Fin (n + 1)} (hk : k ∈ Finset.Ioo i j) :
    k < j ∧ (k, j) ≠ (0, Fin.last n) := by
  obtain ⟨hik, hkj⟩ := Finset.mem_Ioo.mp hk
  refine ⟨hkj, fun h ↦ ?_⟩
  have hk0 : k = 0 := congrArg Prod.fst h
  subst hk0
  exact not_lt_of_ge (Fin.zero_le i) hik

/-- Extract a `MasseyCochains` defining system from a continuous homomorphism
`ρ : G →ₜ* U_{n+1}(ZMod p)` whose superdiagonal matches `α`. -/
@[expose] def MasseyCochains.ofUnitriangularHom {n : ℕ} {α : Fin n → cohomFp p G 1}
    (ρ : G →ₜ* upperUnitriangularGroup (Fin (n + 1)) (ZMod p))
    (hsuper : ∀ h : Fin n, (h.castSucc, h.succ) ≠ (0, Fin.last n) → ∀ g : G,
      ((ρ g : GL (Fin (n + 1)) (ZMod p)) : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p))
        h.castSucc h.succ = cohomFpEval p G (α h) g) :
    MasseyCochains p G α where
  entry i j g :=
    if i < j ∧ (i, j) ≠ (0, Fin.last n) then
      ((ρ g : GL (Fin (n + 1)) (ZMod p)) : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p)) i j
    else 0
  entry_eq_zero_of_le i j hij := funext fun _ ↦ by
    simp [not_lt_of_ge hij]
  entry_corner_eq_zero := funext fun _ ↦ by simp
  continuous_entry i j := by
    by_cases hcond : i < j ∧ (i, j) ≠ (0, Fin.last n)
    · convert (Units.continuous_val.comp (continuous_subtype_val.comp ρ.continuous)).matrix_elem
        i j using 1
      funext g
      exact ite_eq_left_iff.2 fun h ↦ absurd hcond h
    · convert continuous_const (y := (0 : ZMod p)) using 1
      funext g
      exact ite_eq_right_iff.2 fun h ↦ absurd h hcond
  entry_superdiag h hne g := by
    rw [ite_eq_left_iff.2 fun h0 ↦ absurd ⟨h.castSucc_lt_succ, hne⟩ h0]
    exact hsuper h hne g
  entry_mul i j hij hne g₁ g₂ := by
    have hcond : i < j ∧ (i, j) ≠ (0, Fin.last n) := ⟨hij, hne⟩
    rw [ite_eq_left_iff.2 fun h0 ↦ absurd hcond h0,
      ite_eq_left_iff.2 fun h0 ↦ absurd hcond h0,
      ite_eq_left_iff.2 fun h0 ↦ absurd hcond h0, map_mul,
      upperUnitriangular_mul_apply_of_lt _ _ hij]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [ite_eq_left_iff.2 fun h0 ↦ absurd (mem_Ioo_ne_corner_left hk) h0,
      ite_eq_left_iff.2 fun h0 ↦ absurd (mem_Ioo_ne_corner_right hk) h0]

/-- Assemble a continuous homomorphism `G →ₜ* U_{n+1}(ZMod p)` from a
`MasseyCochains` system `C` and a continuous corner primitive `f : G → ZMod p`. -/
@[expose] noncomputable def MasseyCochains.toUnitriangularHom {n : ℕ}
    {α : Fin n → cohomFp p G 1} (C : MasseyCochains p G α) (f : G → ZMod p)
    (hf : Continuous f)
    (hmul : ∀ g₁ g₂ : G,
      f (g₁ * g₂) = f g₁ + f g₂ +
        ∑ k ∈ Finset.Ioo 0 (Fin.last n), C.entry 0 k g₁ * C.entry k (Fin.last n) g₂) :
    G →ₜ* upperUnitriangularGroup (Fin (n + 1)) (ZMod p) where
  toFun g := mkUpperUnitriangular fun i j ↦
    if (i, j) = (0, Fin.last n) then f g else C.entry i j g
  map_one' := by
    ext i j hij
    simp only [coe_mkUpperUnitriangular_apply, hij.ne, hij, ite_false, ite_true,
      OneMemClass.coe_one, Units.val_one, Matrix.one_apply_ne hij.ne]
    split_ifs with h0n
    · exact C.apply_one_eq_zero_of_mul_eq_add_masseyCocycleFun hmul
    · exact C.entry_one_eq_zero i j
  map_mul' g₁ g₂ := by
    ext i j hij
    rw [mul_mkUpperUnitriangular_apply_of_lt _ _ hij, coe_mkUpperUnitriangular_apply,
      ite_eq_right_iff.2 fun h ↦ absurd h hij.ne, ite_eq_left_iff.2 fun h ↦ absurd hij h]
    by_cases h0n : (i, j) = (0, Fin.last n)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0n
      simp only [ite_true, hmul g₁ g₂]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_right_iff.2 fun h ↦ absurd h (mem_Ioo_ne_corner_left hk).2,
        ite_eq_right_iff.2 fun h ↦ absurd h (mem_Ioo_ne_corner_right hk).2]
    · simp only [ite_eq_right_iff.2 fun h ↦ absurd h h0n, C.entry_mul i j hij h0n g₁ g₂]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_right_iff.2 fun h ↦ absurd h (mem_Ioo_ne_corner_left hk).2,
        ite_eq_right_iff.2 fun h ↦ absurd h (mem_Ioo_ne_corner_right hk).2]
  continuous_toFun := by
    refine continuous_upperUnitriangularGroup_of_entries _ fun i j ↦ ?_
    simp only [coe_mkUpperUnitriangular_apply]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      exact continuous_const
    · simp only [hij, ite_false]
      by_cases hlt : i < j
      · simp only [hlt, ite_true]
        by_cases h0n : (i, j) = (0, Fin.last n)
        · simpa [h0n] using hf
        · simpa [h0n] using C.continuous_entry i j
      · simp only [hlt, ↓reduceIte]
        exact continuous_const

/-- Superdiagonal entries of `MasseyCochains.toUnitriangularHom` agree with `cohomFpEval`. -/
theorem MasseyCochains.toUnitriangularHom_superdiag {n : ℕ} (hn : 2 ≤ n)
    {α : Fin n → cohomFp p G 1} (C : MasseyCochains p G α) (f : G → ZMod p)
    (hf : Continuous f)
    (hmul : ∀ g₁ g₂ : G,
      f (g₁ * g₂) = f g₁ + f g₂ +
        ∑ k ∈ Finset.Ioo 0 (Fin.last n), C.entry 0 k g₁ * C.entry k (Fin.last n) g₂)
    (h : Fin n) (g : G) :
    ((C.toUnitriangularHom f hf hmul g : GL (Fin (n + 1)) (ZMod p)) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p)) h.castSucc h.succ =
      cohomFpEval p G (α h) g := by
  have hne := superdiag_ne_corner_of_two_le (n := n) hn h
  simp only [toUnitriangularHom, ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    coe_mkUpperUnitriangular_apply, h.castSucc_lt_succ.ne, ite_false, h.castSucc_lt_succ, ite_true]
  rw [ite_eq_right_iff.2 fun h0 ↦ absurd h0 hne]
  exact C.entry_superdiag_of_two_le hn h g

/-- Project a `MasseyCochains` defining system `C` to a continuous homomorphism
`G →ₜ* Ū_{n+1}(ZMod p)` (`1 ≤ n`). -/
@[expose] noncomputable def MasseyCochains.toUnitriangularModCenterHom {n : ℕ} (hn : 1 ≤ n)
    {α : Fin n → cohomFp p G 1} (C : MasseyCochains p G α) :
    G →ₜ* unitriangularModCenter n (ZMod p) where
  toFun g := unitriangularModCenterMk n (ZMod p) (mkUpperUnitriangular fun i j ↦ C.entry i j g)
  map_one' := by
    have h1 : mkUpperUnitriangular (fun i j ↦ C.entry i j 1) = 1 := by
      ext i j hij
      simp [coe_mkUpperUnitriangular_apply, hij.ne, hij, C.entry_one_eq_zero]
    rw [h1, map_one]
  map_mul' g₁ g₂ := by
    rw [← map_mul (unitriangularModCenterMk n (ZMod p))]
    change QuotientGroup.mk' (Subgroup.center _) _ = QuotientGroup.mk' (Subgroup.center _) _
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_iff_div_mem]
    have hprod :
        mkUpperUnitriangular (fun i j ↦ C.entry i j (g₁ * g₂)) *
          cornerTransvection hn (C.masseyCocycleFun (g₁, g₂)) =
        mkUpperUnitriangular (fun i j ↦ C.entry i j g₁) *
          mkUpperUnitriangular (fun i j ↦ C.entry i j g₂) := by
      ext i j hij
      rw [mul_cornerTransvection_apply hn, mul_mkUpperUnitriangular_apply_of_lt _ _ hij,
        coe_mkUpperUnitriangular_apply, ite_eq_right_iff.2 fun h ↦ absurd h hij.ne,
        ite_eq_left_iff.2 fun h ↦ absurd hij h]
      by_cases h0n : i = 0 ∧ j = Fin.last n
      · obtain ⟨rfl, rfl⟩ := h0n
        simp [C.entry_corner_apply, C.masseyCocycleFun_apply]
      · rw [ite_eq_right_iff.2 fun h ↦ absurd h h0n, add_zero,
          C.entry_mul i j hij (fun h ↦ h0n ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩) g₁ g₂]
    have hdiv :
        mkUpperUnitriangular (fun i j ↦ C.entry i j (g₁ * g₂)) /
          (mkUpperUnitriangular (fun i j ↦ C.entry i j g₁) *
            mkUpperUnitriangular (fun i j ↦ C.entry i j g₂)) =
        cornerTransvection hn (-C.masseyCocycleFun (g₁, g₂)) := by
      rw [← hprod, div_eq_mul_inv, _root_.mul_inv_rev,
        (commute_cornerTransvection hn (C.masseyCocycleFun (g₁, g₂)) _).inv_left.inv_right.eq,
        ← mul_assoc, mul_inv_cancel, one_mul, cornerTransvection_neg]
    rw [hdiv]
    exact cornerTransvection_mem_center hn _
  continuous_toFun := by
    refine continuous_of_discreteTopology.comp ?_
    refine continuous_upperUnitriangularGroup_of_entries _ fun i j ↦ ?_
    simp only [coe_mkUpperUnitriangular_apply]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      exact continuous_const
    · simp only [hij, ite_false]
      by_cases hlt : i < j
      · simpa [hlt] using C.continuous_entry i j
      · simp only [hlt, ↓reduceIte]
        exact continuous_const

/-- Superdiagonal entries of `MasseyCochains.toUnitriangularModCenterHom` agree with
`cohomFpEval`. -/
theorem MasseyCochains.toUnitriangularModCenterHom_superdiag {n : ℕ} (hn : 1 ≤ n)
    {α : Fin n → cohomFp p G 1} (C : MasseyCochains p G α)
    (h : Fin n) (hne : (h.castSucc, h.succ) ≠ (0, Fin.last n)) (g : G) :
    Multiplicative.toAdd
        (unitriangularModCenterSuperdiag h hne (C.toUnitriangularModCenterHom hn g)) =
      cohomFpEval p G (α h) g := by
  change Multiplicative.toAdd
      (unitriangularModCenterSuperdiag h hne
        (unitriangularModCenterMk n (ZMod p) (mkUpperUnitriangular fun i j ↦ C.entry i j g))) =
    cohomFpEval p G (α h) g
  simp only [unitriangularModCenterSuperdiag_mk, unitriangularSuperdiagHom_apply,
    coe_mkUpperUnitriangular_apply, h.castSucc_lt_succ.ne, ite_false, h.castSucc_lt_succ, ite_true]
  exact C.entry_superdiag h hne g

end Assembly

/-! ### 5. Dwyer's correspondence and zero-entry vanishing -/

section Dwyer

variable {p : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

/-- **Dwyer's correspondence, part (b)** (Dwyer 1975; Blumer–Cassella–Quadrelli 2023): for `2 ≤ n`,
`0 ∈ masseyProduct p G α` holds if and only if there exists a continuous homomorphism
`ρ : G →ₜ* U_{n+1}(ZMod p)` whose `(h, h + 1)` superdiagonal entry equals `cohomFpEval p G (α h)`
for every `h : Fin n`. -/
theorem zero_mem_masseyProduct_iff_exists_unitriangularHom {n : ℕ} (hn : 2 ≤ n)
    (α : Fin n → cohomFp p G 1) :
    0 ∈ masseyProduct p G α ↔
      ∃ ρ : G →ₜ* upperUnitriangularGroup (Fin (n + 1)) (ZMod p),
        ∀ h : Fin n, ∀ g : G,
          ((ρ g : GL (Fin (n + 1)) (ZMod p)) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p)) h.castSucc h.succ =
            cohomFpEval p G (α h) g := by
  rw [zero_mem_masseyProduct_iff]
  constructor
  · rintro ⟨C, f, hf, hmul⟩
    exact ⟨C.toUnitriangularHom f hf hmul, C.toUnitriangularHom_superdiag hn f hf hmul⟩
  · rintro ⟨ρ, hsuper⟩
    let C := MasseyCochains.ofUnitriangularHom ρ fun h _ g ↦ hsuper h g
    let f : G → ZMod p := fun g ↦
      ((ρ g : GL (Fin (n + 1)) (ZMod p)) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p)) 0 (Fin.last n)
    have hf : Continuous f :=
      (Units.continuous_val.comp (continuous_subtype_val.comp ρ.continuous)).matrix_elem
        0 (Fin.last n)
    refine ⟨C, f, hf, fun g₁ g₂ ↦ ?_⟩
    have h0n : (0 : Fin (n + 1)) < Fin.last n :=
      Fin.pos_of_ne_zero (zero_ne_last_of_one_le (by omega)).symm
    change ((ρ (g₁ * g₂) : GL (Fin (n + 1)) (ZMod p)) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p)) 0 (Fin.last n) = _
    rw [map_mul, upperUnitriangular_mul_apply_of_lt _ _ h0n]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    dsimp only [C, MasseyCochains.ofUnitriangularHom]
    rw [ite_eq_left_iff.2 fun h ↦ absurd (mem_Ioo_ne_corner_left hk) h,
      ite_eq_left_iff.2 fun h ↦ absurd (mem_Ioo_ne_corner_right hk) h]

/-- **Dwyer's correspondence, part (a)** (Dwyer 1975; Blumer–Cassella–Quadrelli 2023): for `2 ≤ n`
and `[NeZero p]`, `(masseyProduct p G α).Nonempty` holds if and only if there exists a continuous
homomorphism `ρbar : G →ₜ* Ū_{n+1}(ZMod p)` whose `(h, h + 1)` superdiagonal entry equals
`cohomFpEval p G (α h)` for every `h : Fin n`. -/
theorem masseyProduct_nonempty_iff_exists_unitriangularModCenterHom [NeZero p] {n : ℕ} (hn : 2 ≤ n)
    (α : Fin n → cohomFp p G 1) :
    (masseyProduct p G α).Nonempty ↔
      ∃ ρbar : G →ₜ* unitriangularModCenter n (ZMod p),
        ∀ h : Fin n, ∀ g : G,
          Multiplicative.toAdd
              (unitriangularModCenterSuperdiag h
                (MasseyCochains.superdiag_ne_corner_of_two_le (n := n) hn h) (ρbar g)) =
            cohomFpEval p G (α h) g := by
  rw [masseyProduct_nonempty_iff_nonempty]
  constructor
  · rintro ⟨C⟩
    exact ⟨C.toUnitriangularModCenterHom (by omega), fun h g ↦
      C.toUnitriangularModCenterHom_superdiag (by omega) h
        (MasseyCochains.superdiag_ne_corner_of_two_le (n := n) hn h) g⟩
  · rintro ⟨ρbar, hsuper⟩
    let sec : unitriangularModCenter n (ZMod p) → upperUnitriangularGroup (Fin (n + 1)) (ZMod p) :=
      Function.surjInv (unitriangularModCenterMk_surjective n (ZMod p))
    have hsec : ∀ x, unitriangularModCenterMk n (ZMod p) (sec x) = x :=
      Function.surjInv_eq (unitriangularModCenterMk_surjective n (ZMod p))
    refine ⟨{
      entry := fun i j g ↦
        if i < j ∧ (i, j) ≠ (0, Fin.last n) then
          ((sec (ρbar g) : GL (Fin (n + 1)) (ZMod p)) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p)) i j
        else 0
      entry_eq_zero_of_le := fun i j hij ↦ funext fun _ ↦ by simp [not_lt_of_ge hij]
      entry_corner_eq_zero := funext fun _ ↦ by simp
      continuous_entry := fun i j ↦
        (continuous_of_discreteTopology (f := fun x : unitriangularModCenter n (ZMod p) ↦
          if i < j ∧ (i, j) ≠ (0, Fin.last n) then
            ((sec x : GL (Fin (n + 1)) (ZMod p)) :
              Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p)) i j
          else 0)).comp ρbar.continuous
      entry_superdiag := fun h hne g ↦ by
        rw [ite_eq_left_iff.2 fun h0 ↦ absurd ⟨h.castSucc_lt_succ, hne⟩ h0]
        have heq := congrArg (unitriangularModCenterSuperdiag h hne) (hsec (ρbar g))
        have hval := congrArg Multiplicative.toAdd heq
        rw [unitriangularModCenterSuperdiag_mk, unitriangularSuperdiagHom_apply] at hval
        exact hval.trans (hsuper h g)
      entry_mul := fun i j hij hne g₁ g₂ ↦ by
        have hcond : i < j ∧ (i, j) ≠ (0, Fin.last n) := ⟨hij, hne⟩
        rw [ite_eq_left_iff.2 fun h0 ↦ absurd hcond h0,
          ite_eq_left_iff.2 fun h0 ↦ absurd hcond h0,
          ite_eq_left_iff.2 fun h0 ↦ absurd hcond h0]
        -- Lift the homomorphism relation in `Ū_{n+1}(ZMod p)` modulo the corner center.
        have hq : unitriangularModCenterMk n (ZMod p) (sec (ρbar (g₁ * g₂))) =
            unitriangularModCenterMk n (ZMod p) (sec (ρbar g₁) * sec (ρbar g₂)) := by
          rw [hsec, map_mul, map_mul, hsec, hsec]
        change QuotientGroup.mk' (Subgroup.center _) _ = QuotientGroup.mk' (Subgroup.center _) _
          at hq
        rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_iff_div_mem] at hq
        have hn1 : 1 ≤ n := by omega
        let c : ZMod p :=
          (((sec (ρbar (g₁ * g₂)) / (sec (ρbar g₁) * sec (ρbar g₂)) :
              upperUnitriangularGroup (Fin (n + 1)) (ZMod p)) :
            GL (Fin (n + 1)) (ZMod p)) :
              Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p)) 0 (Fin.last n)
        have hmul_eq : sec (ρbar (g₁ * g₂)) =
            (sec (ρbar g₁) * sec (ρbar g₂)) * cornerTransvection hn1 c := by
          have hz := eq_cornerTransvection_of_mem_center hn1 hq
          rw [div_eq_iff_eq_mul.mp hz, (commute_cornerTransvection hn1 c _).eq]
        rw [hmul_eq, mul_cornerTransvection_apply hn1,
          ite_eq_right_iff.2 fun h0 ↦ absurd (Prod.ext h0.1 h0.2) hne, add_zero,
          upperUnitriangular_mul_apply_of_lt _ _ hij]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [ite_eq_left_iff.2 fun h0 ↦ absurd (mem_Ioo_ne_corner_left hk) h0,
          ite_eq_left_iff.2 fun h0 ↦ absurd (mem_Ioo_ne_corner_right hk) h0]
    }⟩

/-- **Zero-entry vanishing** (Blumer–Cassella–Quadrelli, J. Pure Appl. Algebra 227 (2023),
Lemma 2.5(a)): if an `n`-fold Massey product `⟨α₀, …, α_{n-1}⟩` is defined and some entry
`α h₀ = 0`, then `0 ∈ masseyProduct p G α`. -/
theorem zero_mem_masseyProduct_of_eq_zero {n : ℕ} {α : Fin n → cohomFp p G 1}
    (hne : (masseyProduct p G α).Nonempty) (h₀ : Fin n) (hzero : α h₀ = 0) :
    0 ∈ masseyProduct p G α := by
  obtain ⟨C⟩ := (masseyProduct_nonempty_iff_nonempty α).1 hne
  let cut : Fin (n + 1) → Fin (n + 1) → Prop := fun i j ↦ i ≤ h₀.castSucc ∧ h₀.succ ≤ j
  have hcut_split : ∀ {i k j : Fin (n + 1)}, cut i j → cut i k ∨ cut k j := by
    intro i k j ⟨hi, hj⟩
    by_cases hk : k ≤ h₀.castSucc
    · exact Or.inr ⟨hk, hj⟩
    · refine Or.inl ⟨hi, ?_⟩
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hk ⊢
      omega
  let C' : MasseyCochains p G α :=
    { entry := fun i j g ↦ if cut i j then 0 else C.entry i j g
      entry_eq_zero_of_le := fun i j hij ↦ funext fun g ↦ by
        split_ifs
        · rfl
        · exact C.entry_apply_eq_zero_of_le hij g
      entry_corner_eq_zero := funext fun _ ↦ by
        rw [ite_eq_left_iff.2 fun h ↦ absurd ⟨Fin.zero_le _, Fin.le_last _⟩ h]
        rfl
      continuous_entry := fun i j ↦ by
        by_cases hcut : cut i j
        · convert continuous_const (y := (0 : ZMod p)) using 1
          funext g
          exact ite_eq_left_iff.2 fun h ↦ absurd hcut h
        · convert C.continuous_entry i j using 1
          funext g
          exact ite_eq_right_iff.2 fun h ↦ absurd h hcut
      entry_superdiag := fun h hne' g ↦ by
        by_cases hh : h = h₀
        · subst hh
          rw [ite_eq_left_iff.2 fun h0 ↦ absurd ⟨le_rfl, le_rfl⟩ h0, hzero, cohomFpEval_zero]
        · have hnotcut : ¬cut h.castSucc h.succ := by
            rintro ⟨h1, h2⟩
            apply hh
            ext
            simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at h1 h2
            omega
          rw [ite_eq_right_iff.2 fun h0 ↦ absurd h0 hnotcut]
          exact C.entry_superdiag h hne' g
      entry_mul := fun i j hij hne' g₁ g₂ ↦ by
        by_cases hcut : cut i j
        · rw [ite_eq_left_iff.2 fun h0 ↦ absurd hcut h0,
            ite_eq_left_iff.2 fun h0 ↦ absurd hcut h0,
            ite_eq_left_iff.2 fun h0 ↦ absurd hcut h0]
          have hsum0 : ∑ k ∈ Finset.Ioo i j,
              (if cut i k then (0 : ZMod p) else C.entry i k g₁) *
              (if cut k j then 0 else C.entry k j g₂) = 0 := by
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            rcases hcut_split (k := k) hcut with hik | hkj
            · rw [ite_eq_left_iff.2 fun h0 ↦ absurd hik h0, zero_mul]
            · rw [ite_eq_left_iff.2 fun h0 ↦ absurd hkj h0, mul_zero]
          rw [hsum0]; abel
        · have hnotcut_ik : ∀ k ∈ Finset.Ioo i j, ¬cut i k := fun k hk ⟨h1, h2⟩ ↦
            hcut ⟨h1, le_trans h2 (Finset.mem_Ioo.mp hk).2.le⟩
          have hnotcut_kj : ∀ k ∈ Finset.Ioo i j, ¬cut k j := fun k hk ⟨h1, h2⟩ ↦
            hcut ⟨le_trans (Finset.mem_Ioo.mp hk).1.le h1, h2⟩
          rw [ite_eq_right_iff.2 fun h0 ↦ absurd h0 hcut,
            ite_eq_right_iff.2 fun h0 ↦ absurd h0 hcut,
            ite_eq_right_iff.2 fun h0 ↦ absurd h0 hcut,
            C.entry_mul i j hij hne' g₁ g₂]
          congr 1
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [ite_eq_right_iff.2 fun h0 ↦ absurd h0 (hnotcut_ik k hk),
            ite_eq_right_iff.2 fun h0 ↦ absurd h0 (hnotcut_kj k hk)] }
  refine ⟨C', (C'.masseyValue_eq_zero_iff).2 ⟨0, continuous_const, fun g₁ g₂ ↦ ?_⟩⟩
  simp only [Pi.zero_apply, zero_add]
  symm
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  change (if cut 0 k then (0 : ZMod p) else C.entry 0 k g₁) *
      (if cut k (Fin.last n) then 0 else C.entry k (Fin.last n) g₂) = 0
  rcases hcut_split (i := 0) (k := k) (j := Fin.last n) ⟨Fin.zero_le _, Fin.le_last _⟩ with
    h0k | hkn
  · rw [ite_eq_left_iff.2 fun h0 ↦ absurd h0k h0, zero_mul]
  · rw [ite_eq_left_iff.2 fun h0 ↦ absurd hkn h0, mul_zero]

end Dwyer

end ProfiniteMassey

namespace PaperLib

open Matrix TauCeti TauCeti.UpperUnitriangularGroup ProfiniteMassey

namespace ProfiniteMassey

section CornerTransvection

variable {R : Type*} [Ring R]

/-- For `1 ≤ n`, `ProfiniteMassey.cornerTransvection hn` is injective. -/
theorem cornerTransvection_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (cornerTransvection (R := R) hn) := by
  intro a b hab
  have h0n := congrArg
    (fun g : upperUnitriangularGroup (Fin (n + 1)) R ↦
      ((g : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) 0 (Fin.last n)) hab
  simpa [Matrix.one_apply_ne (zero_ne_last_of_one_le hn)] using h0n

/-- For `1 ≤ n`, `ProfiniteMassey.cornerTransvectionHom hn` is injective. -/
theorem cornerTransvectionHom_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (cornerTransvectionHom (R := R) hn) :=
  fun _ _ h ↦ Multiplicative.toAdd.injective (cornerTransvection_injective hn h)

end CornerTransvection

end ProfiniteMassey

end PaperLib
