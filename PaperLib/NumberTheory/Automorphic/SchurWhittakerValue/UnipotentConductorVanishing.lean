/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Unipotent Superdiagonal Characters, Conductor Zero, and Non-Dominant Whittaker Vanishing

Foundations for unramified spherical Whittaker functions on $\mathrm{GL}_n(F)$ over a
discrete-valued field $F$ with valuation subring $\mathcal{O}$ and nonzero $\varpi \in \mathcal{O}$:
integral subgroup `integralGL`, upper unipotent subgroup `upperUnipotent`, root subgroups
`elementaryUnipotent`, coweight torus `diagCoweight`, superdiagonal character `whittakerChar`,
conductor-zero predicate `IsConductorZeroChar`, **Casselman–Shalika non-dominant torus vanishing**
(`casselman_shalika_non_dominant_vanishing`), Mackey double-coset Whittaker functions
`doubleCosetWhittaker`, dominant-torus uniqueness on `iwasawaSubset`, explicit $\mathrm{GL}_1$ and
$\mathrm{GL}_2$ Iwasawa decompositions, and concrete witnesses and sharpness over $\mathbb{Q}$.

## References

* W. Casselman and J. Shalika (1980), *Compos. Math.* 41, 207–231 (Lemma 5.1).
* D. Bump (1997), *Automorphic Forms and Representations*, Cambridge Univ. Press,
  Proposition 4.6.4 and §§4.6–4.7.
* J. A. Shalika (1974), *Ann. of Math.* (2) 100, 171–193.
-/

public section

namespace PaperLib.Automorphic.UnipotentConductorVanishing

open Matrix

/-! ### 1. Maximal Compact Integral Subgroup of $\mathrm{GL}_n(F)$ -/

section IntegralGL
variable {F : Type*} [CommRing F]

/-- Integral subgroup $\mathrm{GL}_n(\mathcal{O}) \le \mathrm{GL}_n(F)$ of invertible matrices
whose entries and inverse entries belong to $\mathcal{O}$. -/
@[expose] def integralGL (n : ℕ) (𝒪 : Subring F) : Subgroup (GL (Fin n) F) where
  carrier := {g : GL (Fin n) F | (∀ i j, g.1 i j ∈ 𝒪) ∧ (∀ i j, (g⁻¹).1 i j ∈ 𝒪)}
  one_mem' := by
    have hone : ∀ i j : Fin n, (1 : GL (Fin n) F).1 i j ∈ 𝒪 := fun i j => by
      change (1 : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪
      rw [Matrix.one_apply]
      split_ifs
      · exact 𝒪.one_mem
      · exact 𝒪.zero_mem
    exact ⟨hone, fun i j => inv_one (G := GL (Fin n) F) ▸ hone i j⟩
  mul_mem' {a b} ha hb := ⟨fun i j => by
      change (a.1 * b.1) i j ∈ 𝒪
      rw [Matrix.mul_apply]
      exact 𝒪.sum_mem fun k _ => 𝒪.mul_mem (ha.1 i k) (hb.1 k j),
    fun i j => by
      rw [_root_.mul_inv_rev]
      change ((b⁻¹).1 * (a⁻¹).1) i j ∈ 𝒪
      rw [Matrix.mul_apply]
      exact 𝒪.sum_mem fun k _ => 𝒪.mul_mem (hb.2 i k) (ha.2 k j)⟩
  inv_mem' {a} ha := ⟨ha.2, fun i j => (inv_inv a).symm ▸ ha.1 i j⟩

theorem mem_integralGL_iff {n : ℕ} {𝒪 : Subring F} {g : GL (Fin n) F} :
    g ∈ integralGL n 𝒪 ↔ (∀ i j, g.1 i j ∈ 𝒪) ∧ (∀ i j, (g⁻¹).1 i j ∈ 𝒪) := Iff.rfl

/-- `g ∈ integralGL n 𝒪` iff `g` lies in the image of `Matrix.GeneralLinearGroup.map 𝒪.subtype`. -/
theorem mem_integralGL_iff_exists_gl_subring {n : ℕ} {𝒪 : Subring F} {g : GL (Fin n) F} :
    g ∈ integralGL n 𝒪 ↔
      ∃ k₀ : GL (Fin n) 𝒪, Matrix.GeneralLinearGroup.map 𝒪.subtype k₀ = g := by
  constructor
  · intro hg
    let A : Matrix (Fin n) (Fin n) 𝒪 := fun i j => ⟨g.1 i j, hg.1 i j⟩
    let B : Matrix (Fin n) (Fin n) 𝒪 := fun i j => ⟨(g⁻¹).1 i j, hg.2 i j⟩
    have hA : RingHom.mapMatrix 𝒪.subtype A = g.1 := Matrix.ext fun _ _ => rfl
    have hB : RingHom.mapMatrix 𝒪.subtype B = (g⁻¹).1 := Matrix.ext fun _ _ => rfl
    have hAB : A * B = 1 := Matrix.ext fun i j => Subtype.ext (by
      change (RingHom.mapMatrix 𝒪.subtype (A * B)) i j = (RingHom.mapMatrix 𝒪.subtype 1) i j
      rw [map_mul, hA, hB, Units.mul_inv g, map_one])
    have hBA : B * A = 1 := Matrix.ext fun i j => Subtype.ext (by
      change (RingHom.mapMatrix 𝒪.subtype (B * A)) i j = (RingHom.mapMatrix 𝒪.subtype 1) i j
      rw [map_mul, hB, hA, Units.inv_mul g, map_one])
    exact ⟨⟨A, B, hAB, hBA⟩, Matrix.GeneralLinearGroup.ext fun _ _ => rfl⟩
  · rintro ⟨k₀, rfl⟩
    refine ⟨fun i j => (k₀.1 i j).2, fun i j => ?_⟩
    rw [← map_inv]
    exact ((k₀⁻¹).1 i j).2

/-- `integralGL n 𝒪` equals `(Matrix.GeneralLinearGroup.map 𝒪.subtype).range`. -/
theorem integralGL_eq_map_subtype_range (n : ℕ) (𝒪 : Subring F) :
    integralGL n 𝒪 = (Matrix.GeneralLinearGroup.map (n := Fin n) 𝒪.subtype).range :=
  SetLike.ext fun _ => mem_integralGL_iff_exists_gl_subring

/-- Determinant characterization: `g ∈ integralGL n 𝒪` iff entries lie in `𝒪` and `det g ∈ 𝒪ˣ`. -/
theorem mem_integralGL_iff_entries_and_isUnit_det {n : ℕ} {𝒪 : Subring F} {g : GL (Fin n) F} :
    g ∈ integralGL n 𝒪 ↔ (∀ i j, g.1 i j ∈ 𝒪) ∧ ∃ u : 𝒪ˣ, (u.1 : F) = g.1.det := by
  constructor
  · intro hg
    obtain ⟨k₀, rfl⟩ := mem_integralGL_iff_exists_gl_subring.mp hg
    refine ⟨fun i j => (k₀.1 i j).2, Matrix.GeneralLinearGroup.det k₀, ?_⟩
    change (k₀.1.det : F) = (RingHom.mapMatrix 𝒪.subtype k₀.1).det
    rw [← RingHom.map_det]
    rfl
  · rintro ⟨hent, u, hu⟩
    rw [mem_integralGL_iff_exists_gl_subring]
    let A : Matrix (Fin n) (Fin n) 𝒪 := fun i j => ⟨g.1 i j, hent i j⟩
    have hmap : RingHom.mapMatrix 𝒪.subtype A = g.1 := Matrix.ext fun _ _ => rfl
    have hdet_eq : A.det = u.1 := Subtype.ext (by
      change 𝒪.subtype A.det = (u.1 : F)
      rw [RingHom.map_det, hmap, hu])
    have hisunit : IsUnit A.det := hdet_eq ▸ u.isUnit
    refine ⟨Matrix.GeneralLinearGroup.mk'' A hisunit, Matrix.GeneralLinearGroup.ext fun i j => ?_⟩
    change ((Matrix.GeneralLinearGroup.mk'' A hisunit).1 i j : F) = g.1 i j
    rw [Matrix.GeneralLinearGroup.val_mk'' A hisunit]

/-- Diagonal matrix in `GL (Fin n) F` built from a tuple of units in `𝒪ˣ`. -/
@[expose] def diagUnitsGL {n : ℕ} {𝒪 : Subring F} (d : Fin n → 𝒪ˣ) : GL (Fin n) F where
  val := Matrix.diagonal fun i => (d i).1.1
  inv := Matrix.diagonal fun i => ((d i)⁻¹).1.1
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i => ((d i).1.1 : F) * ((d i)⁻¹).1.1) = fun _ => (1 : F) :=
      funext fun i => congrArg Subtype.val (congrArg Units.val (mul_inv_cancel (d i)))
    rw [h1, Matrix.diagonal_one]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i => (((d i)⁻¹).1.1 : F) * (d i).1.1) = fun _ => (1 : F) :=
      funext fun i => congrArg Subtype.val (congrArg Units.val (inv_mul_cancel (d i)))
    rw [h1, Matrix.diagonal_one]

@[simp] theorem diagUnitsGL_val {n : ℕ} {𝒪 : Subring F} (d : Fin n → 𝒪ˣ) :
    (diagUnitsGL d).1 = Matrix.diagonal fun i => (d i).1.1 := rfl

theorem diagUnitsGL_mem_integralGL {n : ℕ} {𝒪 : Subring F} (d : Fin n → 𝒪ˣ) :
    diagUnitsGL d ∈ integralGL n 𝒪 := by
  have hdiag : ∀ (f : Fin n → 𝒪) (i j : Fin n),
      Matrix.diagonal (fun m => (f m : F)) i j ∈ 𝒪 := fun f i j => by
    rw [Matrix.diagonal_apply]
    split_ifs
    · exact (f i).2
    · exact 𝒪.zero_mem
  exact ⟨hdiag fun m => (d m).1, hdiag fun m => ((d m)⁻¹).1⟩
end IntegralGL

/-! ### 2. Maximal Upper-Triangular Unipotent Subgroup and Elementary Root Subgroups -/

section UpperUnipotent
/-- Predicate on square matrices asserting `1`s on the diagonal and `0`s strictly below it. -/
@[expose] def IsUpperUnipotentMatrix {n : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i : Fin n, M i i = 1) ∧ (∀ i j : Fin n, j < i → M i j = 0)

theorem isUpperUnipotentMatrix_one {n : ℕ} {R : Type*} [Semiring R] :
    IsUpperUnipotentMatrix (1 : Matrix (Fin n) (Fin n) R) :=
  ⟨fun i => Matrix.one_apply_eq i, fun _ _ hij => Matrix.one_apply_ne (ne_of_gt hij)⟩

theorem isUpperUnipotentMatrix_one_add_single {n : ℕ} {R : Type*} [Semiring R]
    {i j : Fin n} (hij : i < j) (x : R) :
    IsUpperUnipotentMatrix (1 + Matrix.single i j x) := by
  refine ⟨fun p => ?_, fun p q hpq => ?_⟩
  · rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply_of_ne]
    · exact add_zero 1
    · rintro ⟨rfl, rfl⟩
      exact lt_irrefl _ hij
  · rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hpq), Matrix.single_apply_of_ne]
    · exact add_zero 0
    · rintro ⟨rfl, rfl⟩
      exact lt_asymm hij hpq

theorem IsUpperUnipotentMatrix.isUpperTriangular {n : ℕ} {R : Type*} [Semiring R]
    {M : Matrix (Fin n) (Fin n) R} (hM : IsUpperUnipotentMatrix M) : M.IsUpperTriangular :=
  fun i j hij => hM.2 i j hij

theorem IsUpperUnipotentMatrix.mul {n : ℕ} {R : Type*} [Semiring R]
    {M N : Matrix (Fin n) (Fin n) R}
    (hM : IsUpperUnipotentMatrix M) (hN : IsUpperUnipotentMatrix N) :
    IsUpperUnipotentMatrix (M * N) := by
  refine ⟨fun i => ?_, fun i j hij => (hM.isUpperTriangular.mul hN.isUpperTriangular) hij⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [hM.1 i, hN.1 i, one_mul]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [hM.2 i k hlt, zero_mul]
    · rw [hN.2 k i hgt, mul_zero]
  · exact fun hi => False.elim (hi (Finset.mem_univ i))

theorem IsUpperUnipotentMatrix.det_eq_one {n : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin n) (Fin n) R} (hM : IsUpperUnipotentMatrix M) : M.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular hM.isUpperTriangular]
  exact Finset.prod_eq_one fun i _ => hM.1 i

/-- Backward row induction: if `M` is upper unipotent and `M * B = 1`, `B` is upper unipotent. -/
theorem IsUpperUnipotentMatrix.of_mul_eq_one {n : ℕ} {R : Type*} [Semiring R]
    {M B : Matrix (Fin n) (Fin n) R}
    (hM : IsUpperUnipotentMatrix M) (hMB : M * B = 1) : IsUpperUnipotentMatrix B := by
  have hsub : ∀ (d : ℕ) (i j : Fin n), n - i.1 = d → j < i → B i j = 0 := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i j hd hij
      have hzero : (M * B) i j = 0 := hMB ▸ Matrix.one_apply_ne (ne_of_gt hij)
      rw [Matrix.mul_apply, Finset.sum_eq_single i] at hzero
      · rwa [hM.1 i, one_mul] at hzero
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [hM.2 i k hlt, zero_mul]
        · have hk_lt : n - k.1 < d := by
            have _hk_bd : k.1 < n := k.2
            have _hi_lt : i.1 < k.1 := hgt
            omega
          rw [ih (n - k.1) hk_lt k j rfl (lt_trans hij hgt), mul_zero]
      · exact fun hi => False.elim (hi (Finset.mem_univ i))
  refine ⟨fun i => ?_, fun i j hij => hsub (n - i.1) i j rfl hij⟩
  have hone : (M * B) i i = 1 := by rw [hMB, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at hone
  · rwa [hM.1 i, one_mul] at hone
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [hM.2 i k hlt, zero_mul]
    · rw [hsub (n - k.1) k i rfl hgt, mul_zero]
  · exact fun hi => False.elim (hi (Finset.mem_univ i))

/-- Maximal upper-triangular unipotent subgroup $U_n(F) \le \mathrm{GL}_n(F)$. -/
@[expose] def upperUnipotent (n : ℕ) (F : Type*) [Field F] : Subgroup (GL (Fin n) F) where
  carrier := {g : GL (Fin n) F | IsUpperUnipotentMatrix g.1}
  one_mem' := isUpperUnipotentMatrix_one
  mul_mem' := fun {_ _} ha hb => ha.mul hb
  inv_mem' := fun {a} ha => ha.of_mul_eq_one (Units.mul_inv a)

variable {n : ℕ} {F : Type*} [Field F]

theorem mem_upperUnipotent_iff {g : GL (Fin n) F} :
    g ∈ upperUnipotent n F ↔ (∀ i : Fin n, g.1 i i = 1) ∧ (∀ i j : Fin n, j < i → g.1 i j = 0) :=
  Iff.rfl

@[simp] theorem upperUnipotent_diag_eq_one (u : upperUnipotent n F) (i : Fin n) : u.1.1 i i = 1 :=
  u.2.1 i

theorem upperUnipotent_apply_of_lt (u : upperUnipotent n F) {i j : Fin n} (hij : j < i) :
    u.1.1 i j = 0 := u.2.2 i j hij

@[simp] theorem det_of_mem_upperUnipotent {g : GL (Fin n) F} (hg : g ∈ upperUnipotent n F) :
    g.1.det = 1 := IsUpperUnipotentMatrix.det_eq_one hg

/-- Construct an element of `GL (Fin n) F` from an upper-unipotent matrix `M` over `F`. -/
@[expose] def mkUpperUnipotent (M : Matrix (Fin n) (Fin n) F)
    (hdiag : ∀ i : Fin n, M i i = 1) (hsub : ∀ i j : Fin n, j < i → M i j = 0) : GL (Fin n) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero M
    (IsUpperUnipotentMatrix.det_eq_one ⟨hdiag, hsub⟩ ▸ one_ne_zero)

@[simp] theorem mkUpperUnipotent_val (M : Matrix (Fin n) (Fin n) F)
    (hdiag : ∀ i : Fin n, M i i = 1) (hsub : ∀ i j : Fin n, j < i → M i j = 0) :
    (mkUpperUnipotent M hdiag hsub).1 = M := rfl

theorem mkUpperUnipotent_mem_upperUnipotent (M : Matrix (Fin n) (Fin n) F)
    (hdiag : ∀ i : Fin n, M i i = 1) (hsub : ∀ i j : Fin n, j < i → M i j = 0) :
    mkUpperUnipotent M hdiag hsub ∈ upperUnipotent n F := ⟨hdiag, hsub⟩

theorem upperUnipotent_mem_integralGL_iff {𝒪 : Subring F} (u : upperUnipotent n F) :
    u.1 ∈ integralGL n 𝒪 ↔ ∀ i j : Fin n, u.1.1 i j ∈ 𝒪 := by
  rw [mem_integralGL_iff_entries_and_isUnit_det]
  exact ⟨fun h => h.1, fun hent => ⟨hent, 1, (det_of_mem_upperUnipotent u.2).symm⟩⟩

theorem one_add_single_mul_one_add_single {R : Type*} [Semiring R]
    {i j : Fin n} (hij : i ≠ j) (x y : R) :
    (1 + Matrix.single i j x) * (1 + Matrix.single i j y) = 1 + Matrix.single i j (x + y) := by
  rw [mul_add, add_mul, add_mul, mul_one, one_mul, mul_one,
    Matrix.single_mul_single_of_ne x i j i hij.symm y, add_zero, add_assoc, ← Matrix.single_add]

/-- Root elementary unipotent homomorphism `Multiplicative F →* GL (Fin n) F` (`i < j`). -/
@[expose]
def elementaryUnipotent {i j : Fin n} (hij : i < j) : Multiplicative F →* GL (Fin n) F where
  toFun a :=
    { val := 1 + Matrix.single i j (Multiplicative.toAdd a)
      inv := 1 + Matrix.single i j (-Multiplicative.toAdd a)
      val_inv := by
        rw [one_add_single_mul_one_add_single hij.ne, add_neg_cancel, Matrix.single_zero, add_zero]
      inv_val := by
        rw [one_add_single_mul_one_add_single hij.ne, neg_add_cancel, Matrix.single_zero,
          add_zero] }
  map_one' := Matrix.GeneralLinearGroup.ext fun _ _ => by simp [Matrix.single_zero]
  map_mul' a b := Matrix.GeneralLinearGroup.ext fun p q => by
    change (1 + Matrix.single i j (Multiplicative.toAdd a + Multiplicative.toAdd b)) p q =
      ((1 + Matrix.single i j (Multiplicative.toAdd a)) *
        (1 + Matrix.single i j (Multiplicative.toAdd b))) p q
    rw [one_add_single_mul_one_add_single hij.ne]

@[simp] theorem elementaryUnipotent_ofAdd_val {i j : Fin n} (hij : i < j) (x : F) :
    (elementaryUnipotent hij (Multiplicative.ofAdd x)).1 = 1 + Matrix.single i j x := rfl

@[simp] theorem elementaryUnipotent_ofAdd_inv_val {i j : Fin n} (hij : i < j) (x : F) :
    ((elementaryUnipotent hij (Multiplicative.ofAdd x))⁻¹).1 = 1 + Matrix.single i j (-x) := rfl

theorem elementaryUnipotent_mem_upperUnipotent {i j : Fin n} (hij : i < j)
    (a : Multiplicative F) : elementaryUnipotent hij a ∈ upperUnipotent n F :=
  isUpperUnipotentMatrix_one_add_single hij (Multiplicative.toAdd a)

/-- Lifted root elementary unipotent homomorphism into `upperUnipotent n F`. -/
@[expose] def elementaryUpperUnipotent {i j : Fin n} (hij : i < j) :
    Multiplicative F →* upperUnipotent n F :=
  (elementaryUnipotent hij).codRestrict (upperUnipotent n F)
    (elementaryUnipotent_mem_upperUnipotent hij)

@[simp] theorem elementaryUpperUnipotent_coe {i j : Fin n} (hij : i < j) (a : Multiplicative F) :
    (elementaryUpperUnipotent hij a : GL (Fin n) F) = elementaryUnipotent hij a := rfl

/-- `elementaryUnipotent hij (ofAdd x)` lies in `integralGL n 𝒪` iff `x ∈ 𝒪`. -/
theorem elementaryUnipotent_mem_integralGL_iff {𝒪 : Subring F}
    {i j : Fin n} (hij : i < j) (x : F) :
    elementaryUnipotent hij (Multiplicative.ofAdd x) ∈ integralGL n 𝒪 ↔ x ∈ 𝒪 := by
  rw [upperUnipotent_mem_integralGL_iff
    ⟨_, elementaryUnipotent_mem_upperUnipotent hij (Multiplicative.ofAdd x)⟩]
  refine ⟨fun hent => ?_, fun hx p q => ?_⟩
  · have h := hent i j
    rwa [elementaryUnipotent_ofAdd_val, Matrix.add_apply, Matrix.one_apply_ne hij.ne,
      Matrix.single_apply_same, zero_add] at h
  · rw [elementaryUnipotent_ofAdd_val, Matrix.add_apply]
    refine 𝒪.add_mem ?_ ?_
    · rw [Matrix.one_apply]
      split_ifs
      · exact 𝒪.one_mem
      · exact 𝒪.zero_mem
    · rw [Matrix.single_apply]
      split_ifs
      · exact hx
      · exact 𝒪.zero_mem
end UpperUnipotent

/-! ### 3. Diagonal Coweight Torus and Exact Root Conjugation -/

section DiagCoweight
variable {n : ℕ} {F : Type*} [Field F]

/-- Diagonal coweight torus element $\mathrm{diag}(\varpi^{\lambda_0}, \dots,
\varpi^{\lambda_{n-1}})$ in `GL (Fin n) F` for nonzero `ϖ : F` and `lam : Fin n → ℤ`. -/
@[expose] def diagCoweight (ϖ : F) (hϖ : ϖ ≠ 0) (lam : Fin n → ℤ) : GL (Fin n) F where
  val := Matrix.diagonal fun i => ϖ ^ lam i
  inv := Matrix.diagonal fun i => ϖ ^ (-lam i)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i : Fin n => ϖ ^ lam i * ϖ ^ (-lam i)) = fun _ => (1 : F) :=
      funext fun i => by rw [← zpow_add₀ hϖ, add_neg_cancel, zpow_zero]
    rw [h1, Matrix.diagonal_one]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i : Fin n => ϖ ^ (-lam i) * ϖ ^ lam i) = fun _ => (1 : F) :=
      funext fun i => by rw [← zpow_add₀ hϖ, neg_add_cancel, zpow_zero]
    rw [h1, Matrix.diagonal_one]

@[simp] theorem diagCoweight_val (ϖ : F) (hϖ : ϖ ≠ 0) (lam : Fin n → ℤ) :
    (diagCoweight ϖ hϖ lam).1 = Matrix.diagonal fun i => ϖ ^ lam i := rfl

@[simp] theorem diagCoweight_inv (ϖ : F) (hϖ : ϖ ≠ 0) (lam : Fin n → ℤ) :
    (diagCoweight ϖ hϖ lam)⁻¹ = diagCoweight ϖ hϖ (-lam) :=
  Matrix.GeneralLinearGroup.ext fun _ _ => rfl

@[simp] theorem diagCoweight_zero (ϖ : F) (hϖ : ϖ ≠ 0) : diagCoweight (n := n) ϖ hϖ 0 = 1 :=
  Matrix.GeneralLinearGroup.ext fun _ _ => by simp [Matrix.diagonal_one]

theorem diagCoweight_add (ϖ : F) (hϖ : ϖ ≠ 0) (lam mu : Fin n → ℤ) :
    diagCoweight ϖ hϖ (lam + mu) = diagCoweight ϖ hϖ lam * diagCoweight ϖ hϖ mu := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change Matrix.diagonal (fun m => ϖ ^ (lam m + mu m)) i j =
    (Matrix.diagonal (fun m => ϖ ^ lam m) * Matrix.diagonal (fun m => ϖ ^ mu m)) i j
  rw [Matrix.diagonal_mul_diagonal]
  rw [show (fun m : Fin n => ϖ ^ (lam m + mu m)) = fun m => ϖ ^ lam m * ϖ ^ mu m from
    funext fun m => zpow_add₀ hϖ (lam m) (mu m)]

theorem det_diagCoweight (ϖ : F) (hϖ : ϖ ≠ 0) (lam : Fin n → ℤ) :
    (diagCoweight ϖ hϖ lam).1.det = ϖ ^ (∑ i : Fin n, lam i) := by
  rw [diagCoweight_val, Matrix.det_diagonal]
  induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add₀ hϖ, ih]

/-- Bundled coweight torus group homomorphism `Multiplicative (Fin n → ℤ) →* GL (Fin n) F`. -/
@[expose]
def diagCoweightHom (ϖ : F) (hϖ : ϖ ≠ 0) : Multiplicative (Fin n → ℤ) →* GL (Fin n) F where
  toFun a := diagCoweight ϖ hϖ (Multiplicative.toAdd a)
  map_one' := diagCoweight_zero ϖ hϖ
  map_mul' a b := diagCoweight_add ϖ hϖ (Multiplicative.toAdd a) (Multiplicative.toAdd b)

@[simp] theorem diagCoweightHom_ofAdd (ϖ : F) (hϖ : ϖ ≠ 0) (lam : Fin n → ℤ) :
    diagCoweightHom ϖ hϖ (Multiplicative.ofAdd lam) = diagCoweight ϖ hϖ lam := rfl

@[simp] theorem diagCoweightHom_one (ϖ : F) (hϖ : ϖ ≠ 0) :
    diagCoweightHom (n := n) ϖ hϖ 1 = 1 := map_one _

theorem diagonal_mul_single_mul_diagonal {R : Type*} [CommSemiring R]
    (d₁ d₂ : Fin n → R) (i j : Fin n) (x : R) :
    Matrix.diagonal d₁ * Matrix.single i j x * Matrix.diagonal d₂ =
      Matrix.single i j (d₁ i * d₂ j * x) := by
  ext p q
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single_apply, Matrix.single_apply]
  split_ifs with hpq
  · rcases hpq with ⟨rfl, rfl⟩
    ring
  · ring

/-- **Right Torus Conjugation Identity**:
$\mathrm{diag}(\varpi^\lambda)^{-1} (I + x E_{i,j}) \mathrm{diag}(\varpi^\lambda)
= I + \varpi^{\lambda_j - \lambda_i} x E_{i,j}$. -/
theorem diagCoweight_inv_conj_elementaryUnipotent
    (ϖ : F) (hϖ : ϖ ≠ 0) (lam : Fin n → ℤ) {i j : Fin n} (hij : i < j) (x : F) :
    (diagCoweight ϖ hϖ lam)⁻¹ * elementaryUnipotent hij (Multiplicative.ofAdd x) *
        diagCoweight ϖ hϖ lam =
      elementaryUnipotent hij (Multiplicative.ofAdd (ϖ ^ (lam j - lam i) * x)) := by
  apply Matrix.GeneralLinearGroup.ext
  intro p q
  change (Matrix.diagonal (fun m => ϖ ^ (-lam m)) * (1 + Matrix.single i j x) *
      Matrix.diagonal (fun m => ϖ ^ lam m)) p q =
    (1 + Matrix.single i j (ϖ ^ (lam j - lam i) * x)) p q
  rw [mul_add, add_mul, mul_one, Matrix.diagonal_mul_diagonal]
  have h1 : (fun m : Fin n => ϖ ^ (-lam m) * ϖ ^ lam m) = fun _ => (1 : F) :=
    funext fun m => by rw [← zpow_add₀ hϖ, neg_add_cancel, zpow_zero]
  rw [h1, Matrix.diagonal_one, diagonal_mul_single_mul_diagonal, ← zpow_add₀ hϖ]
  have hexp : -lam i + lam j = lam j - lam i := by omega
  rw [hexp]

/-- **Left Torus Conjugation Identity**:
$\mathrm{diag}(\varpi^\lambda) (I + x E_{i,j}) \mathrm{diag}(\varpi^\lambda)^{-1}
= I + \varpi^{\lambda_i - \lambda_j} x E_{i,j}$. -/
theorem diagCoweight_conj_elementaryUnipotent
    (ϖ : F) (hϖ : ϖ ≠ 0) (lam : Fin n → ℤ) {i j : Fin n} (hij : i < j) (x : F) :
    diagCoweight ϖ hϖ lam * elementaryUnipotent hij (Multiplicative.ofAdd x) *
        (diagCoweight ϖ hϖ lam)⁻¹ =
      elementaryUnipotent hij (Multiplicative.ofAdd (ϖ ^ (lam i - lam j) * x)) := by
  rw [diagCoweight_inv]
  have hneg := diagCoweight_inv_conj_elementaryUnipotent ϖ hϖ (-lam) hij x
  rw [diagCoweight_inv, neg_neg] at hneg
  have hsub : (-lam) j - (-lam) i = lam i - lam j := by
    simp only [Pi.neg_apply]
    omega
  rwa [hsub] at hneg

/-- **Intertwining Identity**: $(I + x E_{i,j}) \mathrm{diag}(\varpi^\lambda)
= \mathrm{diag}(\varpi^\lambda) (I + \varpi^{\lambda_j - \lambda_i} x E_{i,j})$. -/
theorem elementaryUnipotent_mul_diagCoweight
    (ϖ : F) (hϖ : ϖ ≠ 0) (lam : Fin n → ℤ) {i j : Fin n} (hij : i < j) (x : F) :
    elementaryUnipotent hij (Multiplicative.ofAdd x) * diagCoweight ϖ hϖ lam =
      diagCoweight ϖ hϖ lam *
        elementaryUnipotent hij (Multiplicative.ofAdd (ϖ ^ (lam j - lam i) * x)) := by
  rw [← diagCoweight_inv_conj_elementaryUnipotent ϖ hϖ lam hij x]
  group
end DiagCoweight

/-! ### 4. Generic Superdiagonal Character and Conductor-Zero Condition -/

section WhittakerCharacter
variable {n : ℕ} {F C : Type*} [Field F] [CommRing C]

/-- For upper-unipotent matrices `u, v`, every superdiagonal entry `(u * v)_{k, k+1}` equals
`u_{k, k+1} + v_{k, k+1}`. -/
theorem upperUnipotent_mul_superdiag_apply (u v : upperUnipotent n F) (k : Fin (n - 1)) :
    (u * v).1.1 ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ =
      u.1.1 ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ +
        v.1.1 ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ := by
  let i : Fin n := ⟨k.1, by omega⟩
  let j : Fin n := ⟨k.1 + 1, by omega⟩
  have hij : i ≠ j := Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self k.1))
  change (u.1.1 * v.1.1) i j = u.1.1 i j + v.1.1 i j
  rw [Matrix.mul_apply]
  have hsub : (∑ m : Fin n, u.1.1 i m * v.1.1 m j) =
      ∑ m ∈ ({i, j} : Finset (Fin n)), u.1.1 i m * v.1.1 m j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    have hmi : m.1 ≠ k.1 := fun h => hm.1 (Fin.ext h)
    have hmj : m.1 ≠ k.1 + 1 := fun h => hm.2 (Fin.ext h)
    by_cases hlt : m.1 < k.1
    · rw [upperUnipotent_apply_of_lt u (hlt : m < i), zero_mul]
    · have hj_lt_m : j < m := by
        change k.1 + 1 < m.1
        omega
      rw [upperUnipotent_apply_of_lt v hj_lt_m, mul_zero]
  rw [hsub, Finset.sum_pair hij, upperUnipotent_diag_eq_one u i, upperUnipotent_diag_eq_one v j]
  ring

/-- Superdiagonal additive projection `upperUnipotent n F →* Multiplicative F` sending
$u \mapsto \sum_{k=0}^{n-2} u_{k, k+1}$. -/
@[expose] def superdiagSum : upperUnipotent n F →* Multiplicative F where
  toFun u := Multiplicative.ofAdd (∑ k : Fin (n - 1), u.1.1 ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩)
  map_one' := by
    have hzero : (∑ k : Fin (n - 1),
        (1 : upperUnipotent n F).1.1 ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun k _ =>
        Matrix.one_apply_ne (Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self k.1)))
    rw [hzero, ofAdd_zero]
  map_mul' u v := by
    rw [← ofAdd_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => upperUnipotent_mul_superdiag_apply u v k

@[simp] theorem toAdd_superdiagSum (u : upperUnipotent n F) :
    Multiplicative.toAdd (superdiagSum u) =
      ∑ k : Fin (n - 1), u.1.1 ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ := rfl

/-- On a simple positive root `(k, k+1)`, `superdiagSum` recovers `ofAdd x`. -/
@[simp] theorem superdiagSum_elementaryUpperUnipotent_simple (k : Fin (n - 1)) (x : F) :
    superdiagSum (elementaryUpperUnipotent
        (show (⟨k.1, by omega⟩ : Fin n) < (⟨k.1 + 1, by omega⟩ : Fin n) by
          exact Nat.lt_succ_self k.1)
        (Multiplicative.ofAdd x)) = Multiplicative.ofAdd x := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_superdiagSum, toAdd_ofAdd, Finset.sum_eq_single k]
  · simp only [elementaryUpperUnipotent_coe, elementaryUnipotent_ofAdd_val, Matrix.add_apply,
      Matrix.single_apply_same]
    rw [Matrix.one_apply_ne (Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self k.1))), zero_add]
  · intro m _ hmk
    simp only [elementaryUpperUnipotent_coe, elementaryUnipotent_ofAdd_val, Matrix.add_apply]
    rw [Matrix.one_apply_ne (Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self m.1))),
      Matrix.single_apply_of_ne, zero_add]
    rintro ⟨hi, _⟩
    exact hmk (Fin.ext (congrArg Fin.val hi).symm)
  · exact fun hk => False.elim (hk (Finset.mem_univ k))

/-- On any non-simple positive root (`i.1 + 1 < j.1`), `superdiagSum` vanishes identically. -/
theorem superdiagSum_elementaryUpperUnipotent_of_lt_succ
    {i j : Fin n} (hij : i < j) (hns : i.1 + 1 < j.1) (x : F) :
    superdiagSum (elementaryUpperUnipotent hij (Multiplicative.ofAdd x)) = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_superdiagSum, toAdd_one]
  refine Finset.sum_eq_zero fun m _ => ?_
  simp only [elementaryUpperUnipotent_coe, elementaryUnipotent_ofAdd_val, Matrix.add_apply]
  rw [Matrix.one_apply_ne (Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self m.1))),
    Matrix.single_apply_of_ne, zero_add]
  rintro ⟨hi, hj⟩
  have h1 : i.1 = m.1 := congrArg Fin.val hi
  have h2 : j.1 = m.1 + 1 := congrArg Fin.val hj
  omega

/-- Generic Whittaker character $\psi_U = \psi \circ \sigma : U_n(F) \to C^\times$. -/
@[expose]
def whittakerChar (ψ : Multiplicative F →* Cˣ) : upperUnipotent n F →* Cˣ := ψ.comp superdiagSum

@[simp] theorem whittakerChar_apply (ψ : Multiplicative F →* Cˣ) (u : upperUnipotent n F) :
    whittakerChar ψ u = ψ (superdiagSum u) := rfl

theorem whittakerChar_elementaryUpperUnipotent_simple
    (ψ : Multiplicative F →* Cˣ) (k : Fin (n - 1)) (x : F) :
    whittakerChar ψ (elementaryUpperUnipotent
        (show (⟨k.1, by omega⟩ : Fin n) < (⟨k.1 + 1, by omega⟩ : Fin n) by
          exact Nat.lt_succ_self k.1)
        (Multiplicative.ofAdd x)) = ψ (Multiplicative.ofAdd x) := by
  rw [whittakerChar_apply, superdiagSum_elementaryUpperUnipotent_simple]

theorem whittakerChar_elementaryUpperUnipotent_of_lt_succ (ψ : Multiplicative F →* Cˣ)
    {i j : Fin n} (hij : i < j) (hns : i.1 + 1 < j.1) (x : F) :
    whittakerChar ψ (elementaryUpperUnipotent hij (Multiplicative.ofAdd x)) = 1 := by
  rw [whittakerChar_apply, superdiagSum_elementaryUpperUnipotent_of_lt_succ hij hns, map_one]

/-- Conductor-zero predicate ($\mathfrak{f}(\psi) = \mathcal{O}$): trivial on $\mathcal{O}$ and
nontrivial on $\varpi^{-1} \mathcal{O}$. -/
@[expose] def IsConductorZeroChar (𝒪 : Subring F) (ϖ : F) (ψ : Multiplicative F →* Cˣ) : Prop :=
  (∀ x ∈ 𝒪, ψ (Multiplicative.ofAdd x) = 1) ∧
    (∃ x₀ : F, ϖ * x₀ ∈ 𝒪 ∧ ψ (Multiplicative.ofAdd x₀) ≠ 1)

/-- If $\psi$ vanishes on $\mathcal{O}$, `whittakerChar ψ` is trivial on
$U_n(F) \cap \mathrm{GL}_n(\mathcal{O})$. -/
theorem whittakerChar_eq_one_of_mem_integralGL {𝒪 : Subring F} {ψ : Multiplicative F →* Cˣ}
    (hψ_int : ∀ x ∈ 𝒪, ψ (Multiplicative.ofAdd x) = 1)
    {u : upperUnipotent n F} (hu : u.1 ∈ integralGL n 𝒪) : whittakerChar ψ u = 1 :=
  hψ_int _ (𝒪.sum_mem fun k _ => hu.1 ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩)

/-- Scaling $\varpi$ by any unit $v \in \mathcal{O}^\times$ preserves `IsConductorZeroChar`. -/
theorem isConductorZeroChar_unit_mul_iff {𝒪 : Subring F} {ϖ : F} {ψ : Multiplicative F →* Cˣ}
    (v : 𝒪ˣ) : IsConductorZeroChar 𝒪 ((v.1 : F) * ϖ) ψ ↔ IsConductorZeroChar 𝒪 ϖ ψ := by
  constructor
  · rintro ⟨htriv, x₀, hx₀_mem, hx₀_ne⟩
    refine ⟨htriv, x₀, ?_, hx₀_ne⟩
    have hmul : (((v⁻¹).1 : F) * (((v.1 : F) * ϖ) * x₀)) ∈ 𝒪 := 𝒪.mul_mem (v⁻¹).1.2 hx₀_mem
    have hv_cancel : ((v⁻¹).1 : F) * (v.1 : F) = 1 :=
      congrArg Subtype.val (congrArg Units.val (inv_mul_cancel v))
    have hrew : ((v⁻¹).1 : F) * (((v.1 : F) * ϖ) * x₀) = ϖ * x₀ := by
      linear_combination (ϖ * x₀) * hv_cancel
    rwa [hrew] at hmul
  · rintro ⟨htriv, x₀, hx₀_mem, hx₀_ne⟩
    refine ⟨htriv, x₀, ?_, hx₀_ne⟩
    exact (show ((v.1 : F) * ϖ) * x₀ = (v.1 : F) * (ϖ * x₀) by ring) ▸ 𝒪.mul_mem v.1.2 hx₀_mem
end WhittakerCharacter

/-! ### 5. Spherical Whittaker Functions and Casselman–Shalika Non-Dominant Vanishing -/

section CasselmanShalikaVanishing
variable {n : ℕ} {F C : Type*} [Field F] [CommRing C]

/-- Spherical Whittaker transformation law: $W(u g k) = \psi_U(u) W(g)$ for all $u \in U_n(F)$,
$g \in \mathrm{GL}_n(F)$, and $k \in \mathrm{GL}_n(\mathcal{O})$. -/
@[expose] def IsSphericalWhittaker (𝒪 : Subring F) (ψ : Multiplicative F →* Cˣ)
    (W : GL (Fin n) F → C) : Prop :=
  ∀ (u : upperUnipotent n F) (g : GL (Fin n) F) (k : integralGL n 𝒪),
    W (u.1 * g * k.1) = ((whittakerChar ψ u).1 : C) * W g

theorem IsSphericalWhittaker.mul_left {𝒪 : Subring F} {ψ : Multiplicative F →* Cˣ}
    {W : GL (Fin n) F → C} (hW : IsSphericalWhittaker 𝒪 ψ W)
    (u : upperUnipotent n F) (g : GL (Fin n) F) :
    W (u.1 * g) = ((whittakerChar ψ u).1 : C) * W g := by simpa using hW u g 1

theorem IsSphericalWhittaker.mul_right {𝒪 : Subring F} {ψ : Multiplicative F →* Cˣ}
    {W : GL (Fin n) F → C} (hW : IsSphericalWhittaker 𝒪 ψ W)
    (g : GL (Fin n) F) (k : integralGL n 𝒪) : W (g * k.1) = W g := by simpa using hW 1 g k

theorem isSphericalWhittaker_zero (𝒪 : Subring F) (ψ : Multiplicative F →* Cˣ) :
    IsSphericalWhittaker 𝒪 ψ (0 : GL (Fin n) F → C) := fun _ _ _ => by simp

theorem IsSphericalWhittaker.add {𝒪 : Subring F} {ψ : Multiplicative F →* Cˣ}
    {W₁ W₂ : GL (Fin n) F → C}
    (hW₁ : IsSphericalWhittaker 𝒪 ψ W₁) (hW₂ : IsSphericalWhittaker 𝒪 ψ W₂) :
    IsSphericalWhittaker 𝒪 ψ (W₁ + W₂) :=
  fun u g k => by simp only [Pi.add_apply, hW₁ u g k, hW₂ u g k, mul_add]

theorem IsSphericalWhittaker.smul {𝒪 : Subring F} {ψ : Multiplicative F →* Cˣ}
    {W : GL (Fin n) F → C} (c : C) (hW : IsSphericalWhittaker 𝒪 ψ W) :
    IsSphericalWhittaker 𝒪 ψ (c • W) := fun u g k => by
  simp only [Pi.smul_apply, smul_eq_mul, hW u g k]
  ring

/-- The $C$-submodule of spherical Whittaker functions inside `GL (Fin n) F → C`. -/
@[expose] def sphericalWhittakerSubmodule (n : ℕ) (𝒪 : Subring F) (ψ : Multiplicative F →* Cˣ) :
    Submodule C (GL (Fin n) F → C) where
  carrier := {W | IsSphericalWhittaker 𝒪 ψ W}
  zero_mem' := isSphericalWhittaker_zero 𝒪 ψ
  add_mem' := IsSphericalWhittaker.add
  smul_mem' c _ hW := IsSphericalWhittaker.smul c hW

@[simp] theorem mem_sphericalWhittakerSubmodule_iff {𝒪 : Subring F} {ψ : Multiplicative F →* Cˣ}
    {W : GL (Fin n) F → C} :
    W ∈ sphericalWhittakerSubmodule n 𝒪 ψ ↔ IsSphericalWhittaker 𝒪 ψ W := Iff.rfl

theorem zero_mem_sphericalWhittakerSubmodule (𝒪 : Subring F) (ψ : Multiplicative F →* Cˣ) :
    (0 : GL (Fin n) F → C) ∈ sphericalWhittakerSubmodule n 𝒪 ψ := isSphericalWhittaker_zero 𝒪 ψ

/-- If $n \ge 2$ and $\psi$ is nontrivial on $\mathcal{O}$, every spherical Whittaker function into
an integral domain $C$ vanishes at $1 \in \mathrm{GL}_n(F)$. -/
theorem sphericalWhittaker_one_eq_zero_of_nontrivial_on_subring (hn : 2 ≤ n) [IsDomain C]
    {𝒪 : Subring F} {ψ : Multiplicative F →* Cˣ} {W : GL (Fin n) F → C}
    (hW : IsSphericalWhittaker 𝒪 ψ W)
    {x : F} (hx_mem : x ∈ 𝒪) (hx_ne : ψ (Multiplicative.ofAdd x) ≠ 1) : W 1 = 0 := by
  let k₀ : Fin (n - 1) := ⟨0, by omega⟩
  have hij : (⟨k₀.1, by omega⟩ : Fin n) < ⟨k₀.1 + 1, by omega⟩ := Nat.lt_succ_self 0
  let u := elementaryUpperUnipotent hij (Multiplicative.ofAdd x)
  let k : integralGL n 𝒪 :=
    ⟨elementaryUnipotent hij (Multiplicative.ofAdd x),
      (elementaryUnipotent_mem_integralGL_iff hij x).mpr hx_mem⟩
  have hleft : W u.1 = ((ψ (Multiplicative.ofAdd x)).1 : C) * W 1 := by
    simpa [u, whittakerChar_elementaryUpperUnipotent_simple] using hW.mul_left u 1
  have hright : W u.1 = W 1 := by simpa [u, k] using hW.mul_right 1 k
  have hdiff : (((ψ (Multiplicative.ofAdd x)).1 : C) - 1) * W 1 = 0 := by
    rw [sub_mul, one_mul, ← hleft, hright, sub_self]
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr fun hv => hx_ne (Units.ext hv))

/-- `lam : Fin n → α` over a linear order fails to be antitone iff `lam k < lam (k + 1)` for some
adjacent index `k`. -/
theorem not_antitone_iff_exists_adjacent_lt {α : Type*} [LinearOrder α] {lam : Fin n → α} :
    ¬ Antitone lam ↔ ∃ k : Fin (n - 1), lam ⟨k.1, by omega⟩ < lam ⟨k.1 + 1, by omega⟩ := by
  constructor
  · contrapose!
    intro hadj i j hij
    have hstep : ∀ (d : ℕ) (p q : Fin n), q.1 - p.1 = d → p ≤ q → lam q ≤ lam p := by
      intro d
      induction d with
      | zero =>
        intro p q hd hpq
        have hpq_eq : p = q := Fin.ext (by
          have _hle : p.1 ≤ q.1 := hpq
          omega)
        rw [hpq_eq]
      | succ m ih =>
        intro p q hd hpq
        have _hle : p.1 ≤ q.1 := hpq
        let r : Fin n := ⟨p.1 + m, by omega⟩
        let k : Fin (n - 1) := ⟨p.1 + m, by omega⟩
        have hq_eq : q = ⟨k.1 + 1, by omega⟩ := Fin.ext (by
          change q.1 = p.1 + m + 1
          omega)
        have hr_sub : r.1 - p.1 = m := by
          change p.1 + m - p.1 = m
          omega
        exact le_trans (hq_eq ▸ hadj k) (ih p r hr_sub (Nat.le_add_right p.1 m))
    exact hstep (j.1 - i.1) i j rfl hij
  · rintro ⟨k, hk⟩ hant
    exact not_le_of_gt hk (hant (Nat.le_succ k.1))

/-- **Adjacent-Inversion Vanishing Lemma**: if `lam k < lam (k + 1)`, every spherical Whittaker
function `W` for a conductor-zero character `ψ` vanishes at `diagCoweight ϖ hϖ lam`. -/
theorem sphericalWhittaker_diagCoweight_eq_zero_of_adjacent_lt [IsDomain C]
    {𝒪 : Subring F} {ϖ : F} (hϖ_mem : ϖ ∈ 𝒪) (hϖ : ϖ ≠ 0)
    {ψ : Multiplicative F →* Cˣ} (hψ : IsConductorZeroChar 𝒪 ϖ ψ)
    {W : GL (Fin n) F → C} (hW : IsSphericalWhittaker 𝒪 ψ W) {lam : Fin n → ℤ}
    (k : Fin (n - 1)) (hk : lam ⟨k.1, by omega⟩ < lam ⟨k.1 + 1, by omega⟩) :
    W (diagCoweight ϖ hϖ lam) = 0 := by
  let i : Fin n := ⟨k.1, by omega⟩
  let j : Fin n := ⟨k.1 + 1, by omega⟩
  have hij : i < j := Nat.lt_succ_self k.1
  have hij_lam : lam i < lam j := hk
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hψ.2
  let m : ℕ := (lam j - lam i - 1).toNat
  have hm_eq : lam j - lam i = (m : ℤ) + 1 := by omega
  have hscaled_mem : ϖ ^ (lam j - lam i) * x₀ ∈ 𝒪 := by
    rw [hm_eq, zpow_add₀ hϖ, zpow_natCast, zpow_one, mul_assoc]
    exact 𝒪.mul_mem (𝒪.pow_mem hϖ_mem m) hx₀_mem
  let u₀ : upperUnipotent n F := elementaryUpperUnipotent hij (Multiplicative.ofAdd x₀)
  let k₀ : integralGL n 𝒪 :=
    ⟨elementaryUnipotent hij (Multiplicative.ofAdd (ϖ ^ (lam j - lam i) * x₀)),
      (elementaryUnipotent_mem_integralGL_iff hij _).mpr hscaled_mem⟩
  have hleft : W (u₀.1 * diagCoweight ϖ hϖ lam) =
      ((ψ (Multiplicative.ofAdd x₀)).1 : C) * W (diagCoweight ϖ hϖ lam) := by
    rw [hW.mul_left u₀ (diagCoweight ϖ hϖ lam), whittakerChar_elementaryUpperUnipotent_simple]
  have hright : W (u₀.1 * diagCoweight ϖ hϖ lam) = W (diagCoweight ϖ hϖ lam) := by
    change W (elementaryUnipotent hij (Multiplicative.ofAdd x₀) * diagCoweight ϖ hϖ lam) = _
    rw [elementaryUnipotent_mul_diagCoweight ϖ hϖ lam hij x₀]
    exact hW.mul_right (diagCoweight ϖ hϖ lam) k₀
  have hdiff : (((ψ (Multiplicative.ofAdd x₀)).1 : C) - 1) * W (diagCoweight ϖ hϖ lam) = 0 := by
    rw [sub_mul, one_mul, ← hleft, hright, sub_self]
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr fun hv => hx₀_ne (Units.ext hv))

/-- **Casselman–Shalika Non-Dominant Torus Vanishing (Casselman–Shalika Lemma 5.1, Bump
Proposition 4.6.4)**: for conductor-zero `ψ` and spherical Whittaker `W` into a domain `C`,
`W (diagCoweight ϖ hϖ lam) = 0` whenever `¬ Antitone lam`. -/
theorem casselman_shalika_non_dominant_vanishing [IsDomain C]
    {𝒪 : Subring F} {ϖ : F} (hϖ_mem : ϖ ∈ 𝒪) (hϖ : ϖ ≠ 0)
    {ψ : Multiplicative F →* Cˣ} (hψ : IsConductorZeroChar 𝒪 ϖ ψ)
    {W : GL (Fin n) F → C} (hW : IsSphericalWhittaker 𝒪 ψ W)
    {lam : Fin n → ℤ} (hndom : ¬ Antitone lam) : W (diagCoweight ϖ hϖ lam) = 0 := by
  obtain ⟨k, hk⟩ := not_antitone_iff_exists_adjacent_lt.mp hndom
  exact sphericalWhittaker_diagCoweight_eq_zero_of_adjacent_lt hϖ_mem hϖ hψ hW k hk

/-- **Dominant Support Corollary**: if $W(\mathrm{diag}(\varpi^\lambda)) \ne 0$, `Antitone lam`. -/
theorem antitone_of_sphericalWhittaker_diagCoweight_ne_zero [IsDomain C]
    {𝒪 : Subring F} {ϖ : F} (hϖ_mem : ϖ ∈ 𝒪) (hϖ : ϖ ≠ 0)
    {ψ : Multiplicative F →* Cˣ} (hψ : IsConductorZeroChar 𝒪 ϖ ψ)
    {W : GL (Fin n) F → C} (hW : IsSphericalWhittaker 𝒪 ψ W)
    {lam : Fin n → ℤ} (hne : W (diagCoweight ϖ hϖ lam) ≠ 0) : Antitone lam := by
  by_contra hndom
  exact hne (casselman_shalika_non_dominant_vanishing hϖ_mem hϖ hψ hW hndom)

/-- Mackey double-coset Whittaker function supported on
$U_n(F) \cdot g_0 \cdot \mathrm{GL}_n(\mathcal{O})$, evaluating to $\psi_U(u)$ on $u g_0 k$. -/
@[expose] noncomputable def doubleCosetWhittaker (𝒪 : Subring F) (ψ : Multiplicative F →* Cˣ)
    (g₀ g : GL (Fin n) F) : C := by
  classical
  exact if h : ∃ (u : upperUnipotent n F) (k : integralGL n 𝒪), g = u.1 * g₀ * k.1
    then ((whittakerChar ψ h.choose).1 : C)
    else 0

theorem doubleCosetWhittaker_mul_eq {𝒪 : Subring F} {ψ : Multiplicative F →* Cˣ}
    {g₀ : GL (Fin n) F}
    (hcompat : ∀ v : upperUnipotent n F,
      g₀⁻¹ * v.1 * g₀ ∈ integralGL n 𝒪 → whittakerChar ψ v = 1)
    (u : upperUnipotent n F) (k : integralGL n 𝒪) :
    doubleCosetWhittaker 𝒪 ψ g₀ (u.1 * g₀ * k.1) = ((whittakerChar ψ u).1 : C) := by
  classical
  have hex : ∃ (u₀ : upperUnipotent n F) (k₀ : integralGL n 𝒪),
      u.1 * g₀ * k.1 = u₀.1 * g₀ * k₀.1 := ⟨u, k, rfl⟩
  unfold doubleCosetWhittaker
  rw [dite_eq_left hex]
  obtain ⟨k₀, hk₀⟩ := hex.choose_spec
  let u₀ := hex.choose
  have hconj : g₀⁻¹ * (u⁻¹ * u₀).1 * g₀ = (k * k₀⁻¹).1 := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    calc
      g₀⁻¹ * ((u.1)⁻¹ * u₀.1) * g₀ = g₀⁻¹ * (u.1)⁻¹ * (u₀.1 * g₀ * k₀.1) * (k₀.1)⁻¹ := by group
      _ = g₀⁻¹ * (u.1)⁻¹ * (u.1 * g₀ * k.1) * (k₀.1)⁻¹ := by rw [← hk₀]
      _ = k.1 * (k₀.1)⁻¹ := by group
  have htriv : whittakerChar ψ (u⁻¹ * u₀) = 1 := hcompat (u⁻¹ * u₀) (hconj ▸ (k * k₀⁻¹).2)
  rw [map_mul, map_inv, inv_mul_eq_one] at htriv
  rw [htriv.symm]

theorem doubleCosetWhittaker_self {𝒪 : Subring F} {ψ : Multiplicative F →* Cˣ} {g₀ : GL (Fin n) F}
    (hcompat : ∀ v : upperUnipotent n F,
      g₀⁻¹ * v.1 * g₀ ∈ integralGL n 𝒪 → whittakerChar ψ v = 1) :
    doubleCosetWhittaker 𝒪 ψ g₀ g₀ = 1 := by
  have h1 : g₀ = (1 : upperUnipotent n F).1 * g₀ * (1 : integralGL n 𝒪).1 := by simp
  nth_rw 2 [h1]
  rw [doubleCosetWhittaker_mul_eq hcompat 1 1, map_one, Units.val_one]

/-- Mackey double-coset spherical Whittaker criterion: whenever
$g_0^{-1} v g_0 \in \mathrm{GL}_n(\mathcal{O}) \implies \psi_U(v) = 1$ for all $v \in U_n(F)$,
`doubleCosetWhittaker 𝒪 ψ g₀` satisfies `IsSphericalWhittaker 𝒪 ψ`. -/
theorem isSphericalWhittaker_doubleCosetWhittaker {𝒪 : Subring F} {ψ : Multiplicative F →* Cˣ}
    {g₀ : GL (Fin n) F}
    (hcompat : ∀ v : upperUnipotent n F,
      g₀⁻¹ * v.1 * g₀ ∈ integralGL n 𝒪 → whittakerChar ψ v = 1) :
    IsSphericalWhittaker 𝒪 ψ (doubleCosetWhittaker 𝒪 ψ g₀) := by
  classical
  intro u g k
  by_cases hg : ∃ (u₀ : upperUnipotent n F) (k₀ : integralGL n 𝒪), g = u₀.1 * g₀ * k₀.1
  · obtain ⟨u₀, k₀, rfl⟩ := hg
    have hprod : u.1 * (u₀.1 * g₀ * k₀.1) * k.1 = (u * u₀).1 * g₀ * (k₀ * k).1 := by
      simp [mul_assoc]
    rw [hprod, doubleCosetWhittaker_mul_eq hcompat (u * u₀) (k₀ * k),
      doubleCosetWhittaker_mul_eq hcompat u₀ k₀, map_mul, Units.val_mul]
  · have hprod_not : ¬ ∃ (u₁ : upperUnipotent n F) (k₁ : integralGL n 𝒪),
        u.1 * g * k.1 = u₁.1 * g₀ * k₁.1 := by
      rintro ⟨u₁, k₁, heq⟩
      refine hg ⟨u⁻¹ * u₁, k₁ * k⁻¹, ?_⟩
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      calc
        g = (u.1)⁻¹ * (u.1 * g * k.1) * (k.1)⁻¹ := by group
        _ = (u.1)⁻¹ * (u₁.1 * g₀ * k₁.1) * (k.1)⁻¹ := by rw [heq]
        _ = (u.1)⁻¹ * u₁.1 * g₀ * (k₁.1 * (k.1)⁻¹) := by group
    unfold doubleCosetWhittaker
    rw [dite_eq_right hprod_not, dite_eq_right hg, mul_zero]

/-- Canonical spherical Whittaker function on $U_n(F) \cdot \mathrm{GL}_n(\mathcal{O})$. -/
@[expose] noncomputable def unitCosetWhittaker (𝒪 : Subring F) (ψ : Multiplicative F →* Cˣ) :
    GL (Fin n) F → C := doubleCosetWhittaker 𝒪 ψ 1

@[simp] theorem unitCosetWhittaker_one {𝒪 : Subring F} {ψ : Multiplicative F →* Cˣ}
    (hψ_int : ∀ x ∈ 𝒪, ψ (Multiplicative.ofAdd x) = 1) :
    unitCosetWhittaker (n := n) 𝒪 ψ 1 = 1 :=
  doubleCosetWhittaker_self fun _ hv =>
    whittakerChar_eq_one_of_mem_integralGL hψ_int (by simpa using hv)

theorem isSphericalWhittaker_unitCosetWhittaker {𝒪 : Subring F} {ψ : Multiplicative F →* Cˣ}
    (hψ_int : ∀ x ∈ 𝒪, ψ (Multiplicative.ofAdd x) = 1) :
    IsSphericalWhittaker (n := n) 𝒪 ψ (unitCosetWhittaker 𝒪 ψ) :=
  isSphericalWhittaker_doubleCosetWhittaker fun _ hv =>
    whittakerChar_eq_one_of_mem_integralGL hψ_int (by simpa using hv)

theorem unitCosetWhittaker_mem_sphericalWhittakerSubmodule
    {𝒪 : Subring F} {ψ : Multiplicative F →* Cˣ}
    (hψ_int : ∀ x ∈ 𝒪, ψ (Multiplicative.ofAdd x) = 1) :
    unitCosetWhittaker (n := n) 𝒪 ψ ∈ sphericalWhittakerSubmodule n 𝒪 ψ :=
  isSphericalWhittaker_unitCosetWhittaker hψ_int
end CasselmanShalikaVanishing

/-! ### 6. Iwasawa Subset, Dominant-Torus Uniqueness, and $\mathrm{GL}_2$ Iwasawa -/

section Iwasawa
variable {n : ℕ} {F C : Type*} [Field F] [CommRing C]

/-- Iwasawa subset $U_n(F) \cdot A_n(\varpi^{\mathbb{Z}}) \cdot \mathrm{GL}_n(\mathcal{O})
\subseteq \mathrm{GL}_n(F)$. -/
@[expose] def iwasawaSubset (𝒪 : Subring F) (ϖ : F) (hϖ : ϖ ≠ 0) : Set (GL (Fin n) F) :=
  {g : GL (Fin n) F | ∃ (u : upperUnipotent n F) (lam : Fin n → ℤ) (k : integralGL n 𝒪),
    g = u.1 * diagCoweight ϖ hϖ lam * k.1}

@[simp] theorem one_mem_iwasawaSubset (𝒪 : Subring F) (ϖ : F) (hϖ : ϖ ≠ 0) :
    (1 : GL (Fin n) F) ∈ iwasawaSubset 𝒪 ϖ hϖ := ⟨1, 0, 1, by simp⟩

@[simp] theorem diagCoweight_mem_iwasawaSubset (𝒪 : Subring F) (ϖ : F) (hϖ : ϖ ≠ 0)
    (lam : Fin n → ℤ) : diagCoweight ϖ hϖ lam ∈ iwasawaSubset 𝒪 ϖ hϖ := ⟨1, lam, 1, by simp⟩

theorem subringUnit_inv_coe {𝒪 : Subring F} (w : 𝒪ˣ) : ((w⁻¹).1 : F) = (w.1 : F)⁻¹ :=
  (inv_eq_of_mul_eq_one_right
    (congrArg Subtype.val (congrArg Units.val (mul_inv_cancel w)))).symm

theorem div_mem_subring_of_uniformizer_pow {𝒪 : Subring F} {ϖ : F}
    (hϖ_mem : ϖ ∈ 𝒪) (hϖ : ϖ ≠ 0) {x y : F} {ux uy : 𝒪ˣ} {mx my : ℤ}
    (hx : x = (ux.1 : F) * ϖ ^ mx) (hy : y = (uy.1 : F) * ϖ ^ my) (hle : my ≤ mx) :
    x / y ∈ 𝒪 := by
  let m : ℕ := (mx - my).toNat
  have hm_eq : mx - my = (m : ℤ) := by omega
  have hdiv : x / y = ((ux * uy⁻¹).1 : F) * ϖ ^ m := by
    calc
      x / y = ((ux.1 : F) * ϖ ^ mx) / ((uy.1 : F) * ϖ ^ my) := by rw [← hx, ← hy]
      _ = ((ux.1 : F) * (uy.1 : F)⁻¹) * (ϖ ^ mx / ϖ ^ my) := by ring
      _ = ((ux * uy⁻¹).1 : F) * ϖ ^ (mx - my) := by
        rw [Units.val_mul, Submonoid.coe_mul, subringUnit_inv_coe uy, ← zpow_sub₀ hϖ]
      _ = ((ux * uy⁻¹).1 : F) * ϖ ^ m := by rw [hm_eq, zpow_natCast]
  exact hdiv ▸ 𝒪.mul_mem (ux * uy⁻¹).1.2 (𝒪.pow_mem hϖ_mem m)

/-- Determinant valuation-sum invariance on Iwasawa factorizations when $\varpi \in \mathcal{O}$
and $\varpi^{-1} \notin \mathcal{O}$. -/
theorem sum_coweight_eq_of_iwasawa_eq {𝒪 : Subring F} {ϖ : F}
    (hϖ_mem : ϖ ∈ 𝒪) (hϖ : ϖ ≠ 0) (hϖ_inv_not_mem : ϖ⁻¹ ∉ 𝒪)
    {u₁ u₂ : upperUnipotent n F} {lam₁ lam₂ : Fin n → ℤ} {k₁ k₂ : integralGL n 𝒪}
    (heq : u₁.1 * diagCoweight ϖ hϖ lam₁ * k₁.1 = u₂.1 * diagCoweight ϖ hϖ lam₂ * k₂.1) :
    ∑ i : Fin n, lam₁ i = ∑ i : Fin n, lam₂ i := by
  obtain ⟨_, v₁, hv₁⟩ := mem_integralGL_iff_entries_and_isUnit_det.mp k₁.2
  obtain ⟨_, v₂, hv₂⟩ := mem_integralGL_iff_entries_and_isUnit_det.mp k₂.2
  have hdet := congrArg (fun x : GL (Fin n) F => x.1.det) heq
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, det_of_mem_upperUnipotent u₁.2,
    det_of_mem_upperUnipotent u₂.2, det_diagCoweight, one_mul, ← hv₁, ← hv₂] at hdet
  have hno_lt : ∀ {a b : ℤ} {w₁ w₂ : 𝒪ˣ},
      ϖ ^ a * (w₁.1 : F) = ϖ ^ b * (w₂.1 : F) → ¬ a < b := by
    intro a b w₁ w₂ hab hlt
    have hw₁_ne : (w₁.1 : F) ≠ 0 :=
      left_ne_zero_of_mul_eq_one (congrArg Subtype.val (congrArg Units.val (mul_inv_cancel w₁)))
    have hmem : ((w₂.1 : F) * ϖ ^ b) / ((w₁.1 : F) * ϖ ^ (a + 1)) ∈ 𝒪 :=
      div_mem_subring_of_uniformizer_pow hϖ_mem hϖ rfl rfl (by omega)
    have hquot : ((w₂.1 : F) * ϖ ^ b) / ((w₁.1 : F) * ϖ ^ (a + 1)) = ϖ⁻¹ := by
      have hcomm : (w₂.1 : F) * ϖ ^ b = (w₁.1 : F) * ϖ ^ a := by linear_combination -hab
      have hc_ne : (w₁.1 : F) * ϖ ^ a ≠ 0 := mul_ne_zero hw₁_ne (zpow_ne_zero a hϖ)
      rw [hcomm, zpow_add₀ hϖ, zpow_one, ← mul_assoc, div_mul_eq_div_div, div_self hc_ne, one_div]
    exact hϖ_inv_not_mem (hquot ▸ hmem)
  have h1 := hno_lt hdet
  have h2 := hno_lt hdet.symm
  omega

/-- **Dominant-Torus Uniqueness on the Iwasawa Subset**: spherical Whittaker functions $W_1, W_2$
for a conductor-zero character agreeing on dominant torus elements agree on `iwasawaSubset`. -/
theorem sphericalWhittaker_eqOn_iwasawaSubset_of_dominant [IsDomain C]
    {𝒪 : Subring F} {ϖ : F} (hϖ_mem : ϖ ∈ 𝒪) (hϖ : ϖ ≠ 0)
    {ψ : Multiplicative F →* Cˣ} (hψ : IsConductorZeroChar 𝒪 ϖ ψ) {W₁ W₂ : GL (Fin n) F → C}
    (hW₁ : IsSphericalWhittaker 𝒪 ψ W₁) (hW₂ : IsSphericalWhittaker 𝒪 ψ W₂)
    (hdom : ∀ lam : Fin n → ℤ, Antitone lam →
      W₁ (diagCoweight ϖ hϖ lam) = W₂ (diagCoweight ϖ hϖ lam)) :
    ∀ g ∈ iwasawaSubset 𝒪 ϖ hϖ, W₁ g = W₂ g := by
  rintro g ⟨u, lam, k, rfl⟩
  rw [hW₁ u (diagCoweight ϖ hϖ lam) k, hW₂ u (diagCoweight ϖ hϖ lam) k]
  congr 1
  by_cases hanti : Antitone lam
  · exact hdom lam hanti
  · rw [casselman_shalika_non_dominant_vanishing hϖ_mem hϖ hψ hW₁ hanti,
      casselman_shalika_non_dominant_vanishing hϖ_mem hϖ hψ hW₂ hanti]

/-- Predicate asserting $\mathrm{GL}_n(F) = U_n(F) \cdot A_n(\varpi^{\mathbb{Z}}) \cdot
\mathrm{GL}_n(\mathcal{O})$. -/
@[expose] def IsIwasawaField (n : ℕ) (𝒪 : Subring F) (ϖ : F) (hϖ : ϖ ≠ 0) : Prop :=
  ∀ g : GL (Fin n) F, g ∈ iwasawaSubset (n := n) 𝒪 ϖ hϖ

/-- **Global Spherical Whittaker Determination Under Iwasawa Decomposition**. -/
theorem sphericalWhittaker_eq_of_dominant_of_isIwasawaField [IsDomain C]
    {𝒪 : Subring F} {ϖ : F} (hϖ_mem : ϖ ∈ 𝒪) (hϖ : ϖ ≠ 0) (hiw : IsIwasawaField n 𝒪 ϖ hϖ)
    {ψ : Multiplicative F →* Cˣ} (hψ : IsConductorZeroChar 𝒪 ϖ ψ) {W₁ W₂ : GL (Fin n) F → C}
    (hW₁ : IsSphericalWhittaker 𝒪 ψ W₁) (hW₂ : IsSphericalWhittaker 𝒪 ψ W₂)
    (hdom : ∀ lam : Fin n → ℤ, Antitone lam →
      W₁ (diagCoweight ϖ hϖ lam) = W₂ (diagCoweight ϖ hϖ lam)) : W₁ = W₂ :=
  funext fun g =>
    sphericalWhittaker_eqOn_iwasawaSubset_of_dominant hϖ_mem hϖ hψ hW₁ hW₂ hdom g (hiw g)

/-- Uniformizer-valued field: $\varpi \in \mathcal{O} \setminus \{0\}$ and every $x \in F^\times$
factors as $x = u \varpi^m$ ($u \in \mathcal{O}^\times$, $m \in \mathbb{Z}$). -/
@[expose] def IsUniformizerValuedField (𝒪 : Subring F) (ϖ : F) : Prop :=
  ϖ ∈ 𝒪 ∧ ϖ ≠ 0 ∧ ∀ x : F, x ≠ 0 → ∃ (u : 𝒪ˣ) (m : ℤ), x = (u.1 : F) * ϖ ^ m

/-- **Explicit $\mathrm{GL}_1$ Iwasawa Decomposition** over any uniformizer-valued field. -/
theorem isIwasawaField_one {𝒪 : Subring F} {ϖ : F}
    (hval : IsUniformizerValuedField 𝒪 ϖ) : IsIwasawaField 1 𝒪 ϖ hval.2.1 := by
  intro g
  have hg00_ne : g.1 0 0 ≠ 0 := by
    have hdet : g.1.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero g
    rwa [Matrix.det_fin_one] at hdet
  obtain ⟨u, m, hm⟩ := hval.2.2 (g.1 0 0) hg00_ne
  refine ⟨1, fun _ => m, ⟨diagUnitsGL fun _ => u, diagUnitsGL_mem_integralGL _⟩, ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i
  fin_cases j
  change g.1 0 0 = ((1 : Matrix (Fin 1) (Fin 1) F) * Matrix.diagonal (fun _ : Fin 1 => ϖ ^ m) *
      Matrix.diagonal (fun _ : Fin 1 => (u.1 : F))) 0 0
  rw [one_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, hm, mul_comm]

/-- Construct an explicit $2 \times 2$ unimodular matrix in `integralGL 2 𝒪` from `a, b, c, d ∈ 𝒪`
with `a * d - b * c = 1`. -/
@[expose] def mkIntegralSL2 {𝒪 : Subring F}
    (a b c d : F) (ha : a ∈ 𝒪) (hb : b ∈ 𝒪) (hc : c ∈ 𝒪) (hd : d ∈ 𝒪)
    (hdet : a * d - b * c = 1) : integralGL 2 𝒪 := by
  let M : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![a, b], ![c, d]]
  have hMdet : M.det = 1 := by simpa [M, Matrix.det_fin_two_of] using hdet
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M (hMdet ▸ one_ne_zero),
    mem_integralGL_iff_entries_and_isUnit_det.mpr ⟨?_, 1, hMdet.symm⟩⟩
  intro i j
  fin_cases i
  · fin_cases j
    · exact ha
    · exact hb
  · fin_cases j
    · exact hc
    · exact hd

@[simp] theorem det_mkIntegralSL2 {𝒪 : Subring F}
    (a b c d : F) (ha : a ∈ 𝒪) (hb : b ∈ 𝒪) (hc : c ∈ 𝒪) (hd : d ∈ 𝒪)
    (hdet : a * d - b * c = 1) :
    (mkIntegralSL2 a b c d ha hb hc hd hdet).1.1.det = 1 := by
  simpa [mkIntegralSL2, Matrix.det_fin_two_of] using hdet

theorem mul_mkIntegralSL2_apply_one_zero {𝒪 : Subring F}
    (g : GL (Fin 2) F) (a b c d : F) (ha : a ∈ 𝒪) (hb : b ∈ 𝒪) (hc : c ∈ 𝒪) (hd : d ∈ 𝒪)
    (hdet : a * d - b * c = 1) :
    (g * (mkIntegralSL2 a b c d ha hb hc hd hdet).1).1 1 0 = g.1 1 0 * a + g.1 1 1 * c := by
  change (g.1 * (mkIntegralSL2 a b c d ha hb hc hd hdet).1.1) 1 0 = g.1 1 0 * a + g.1 1 1 * c
  simp only [mkIntegralSL2, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Upper-triangular factorization on $\mathrm{GL}_2(F)$: any invertible matrix $B$ with
$B_{1,0} = 0$ belongs to `iwasawaSubset 𝒪 ϖ` over a uniformizer-valued field. -/
theorem upperTriangular_mem_iwasawaSubset_two {𝒪 : Subring F} {ϖ : F}
    (hval : IsUniformizerValuedField 𝒪 ϖ) (B : GL (Fin 2) F) (hB10 : B.1 1 0 = 0) :
    B ∈ iwasawaSubset 𝒪 ϖ hval.2.1 := by
  have hdet : B.1 0 0 * B.1 1 1 ≠ 0 := by
    have hd : B.1.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero B
    rwa [Matrix.det_fin_two, hB10, mul_zero, sub_zero] at hd
  obtain ⟨u₀, m₀, hm₀⟩ := hval.2.2 (B.1 0 0) (left_ne_zero_of_mul hdet)
  obtain ⟨u₁, m₁, hm₁⟩ := hval.2.2 (B.1 1 1) (right_ne_zero_of_mul hdet)
  have hij : (0 : Fin 2) < 1 := Fin.zero_lt_one
  let lam : Fin 2 → ℤ := ![m₀, m₁]
  let d : Fin 2 → 𝒪ˣ := ![u₀, u₁]
  refine ⟨elementaryUpperUnipotent hij (Multiplicative.ofAdd (B.1 0 1 / B.1 1 1)), lam,
    ⟨diagUnitsGL d, diagUnitsGL_mem_integralGL d⟩, ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  simp only [Matrix.GeneralLinearGroup.coe_mul, elementaryUpperUnipotent_coe,
    elementaryUnipotent_ofAdd_val, diagCoweight_val, diagUnitsGL_val, Matrix.mul_diagonal]
  fin_cases i
  · fin_cases j
    · simp [lam, d, hm₀, mul_comm]
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply,
        Matrix.one_apply_ne Fin.zero_ne_one, Matrix.single_apply_same, zero_add,
        lam, d, Matrix.cons_val_one]
      calc
        B.1 0 1 = (B.1 0 1 / B.1 1 1) * B.1 1 1 :=
          (div_mul_cancel₀ (B.1 0 1) (right_ne_zero_of_mul hdet)).symm
        _ = (B.1 0 1 / B.1 1 1) * ((u₁.1 : F) * ϖ ^ m₁) := by rw [hm₁]
        _ = B.1 0 1 / B.1 1 1 * ϖ ^ m₁ * (u₁.1 : F) := by ring
  · fin_cases j
    · simp [hB10]
    · simp [lam, d, hm₁, mul_comm]

/-- **Explicit $\mathrm{GL}_2$ Iwasawa Decomposition** over any uniformizer-valued field. -/
theorem isIwasawaField_two {𝒪 : Subring F} {ϖ : F}
    (hval : IsUniformizerValuedField 𝒪 ϖ) : IsIwasawaField 2 𝒪 ϖ hval.2.1 := by
  intro g
  suffices hred : ∃ k₁ : integralGL 2 𝒪, (g * k₁.1).1 1 0 = 0 by
    obtain ⟨k₁, hk₁⟩ := hred
    obtain ⟨u, lam, k₂, hgk₁⟩ := upperTriangular_mem_iwasawaSubset_two hval (g * k₁.1) hk₁
    refine ⟨u, lam, k₂ * k₁⁻¹, ?_⟩
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    calc
      g = (g * k₁.1) * (k₁.1)⁻¹ := by group
      _ = (u.1 * diagCoweight ϖ hval.2.1 lam * k₂.1) * (k₁.1)⁻¹ := by rw [hgk₁]
      _ = u.1 * diagCoweight ϖ hval.2.1 lam * (k₂.1 * (k₁.1)⁻¹) := by group
  let c : F := g.1 1 0
  let d : F := g.1 1 1
  by_cases hc : c = 0
  · exact ⟨1, by simpa using hc⟩
  · by_cases hd : d = 0
    · refine ⟨mkIntegralSL2 0 1 (-1) 0 𝒪.zero_mem 𝒪.one_mem (𝒪.neg_mem 𝒪.one_mem) 𝒪.zero_mem
        (by ring), ?_⟩
      rw [mul_mkIntegralSL2_apply_one_zero]
      linear_combination -1 * hd
    · obtain ⟨uc, mc, hmc⟩ := hval.2.2 c hc
      obtain ⟨ud, md, hmd⟩ := hval.2.2 d hd
      by_cases hle : md ≤ mc
      · have hq : c / d ∈ 𝒪 := div_mem_subring_of_uniformizer_pow hval.1 hval.2.1 hmc hmd hle
        refine ⟨mkIntegralSL2 1 0 (-(c / d)) 1 𝒪.one_mem 𝒪.zero_mem (𝒪.neg_mem hq) 𝒪.one_mem
          (by ring), ?_⟩
        rw [mul_mkIntegralSL2_apply_one_zero]
        linear_combination -(mul_div_cancel₀ c hd)
      · have hr : d / c ∈ 𝒪 :=
          div_mem_subring_of_uniformizer_pow hval.1 hval.2.1 hmd hmc (by omega)
        refine ⟨mkIntegralSL2 (d / c) 1 (-1) 0 hr 𝒪.one_mem (𝒪.neg_mem 𝒪.one_mem) 𝒪.zero_mem
          (by ring), ?_⟩
        rw [mul_mkIntegralSL2_apply_one_zero]
        linear_combination mul_div_cancel₀ d hc
end Iwasawa

/-! ### 7. Concrete Unconditional Witnesses and Sharpness Theorems -/

section ConcreteWitnessesAndSharpness
/-- The subring $\mathbb{Z} \subseteq \mathbb{Q}$ realized as `(Int.castRingHom ℚ).range`. -/
@[expose] def intSubringRat : Subring ℚ := (Int.castRingHom ℚ).range

theorem mem_intSubringRat_iff {x : ℚ} : x ∈ intSubringRat ↔ ∃ m : ℤ, (m : ℚ) = x := Iff.rfl

theorem natCast_mem_intSubringRat (k : ℕ) : (k : ℚ) ∈ intSubringRat := ⟨k, by norm_cast⟩

/-- Complex exponential additive character $x \mapsto e^{2 \pi i x} \in \mathbb{C}^\times$ on
$\mathbb{Q}$. -/
@[expose] noncomputable def ratAddCharComplex : Multiplicative ℚ →* ℂˣ where
  toFun a := Units.mk0
    (Complex.exp (((Multiplicative.toAdd a : ℚ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)))
    (Complex.exp_ne_zero _)
  map_one' := Units.ext (by simp)
  map_mul' a b := by
    apply Units.ext
    change Complex.exp
        ((((Multiplicative.toAdd a : ℚ) + (Multiplicative.toAdd b : ℚ) : ℚ) : ℂ) *
          (2 * (Real.pi : ℂ) * Complex.I)) =
      Complex.exp (((Multiplicative.toAdd a : ℚ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) *
        Complex.exp (((Multiplicative.toAdd b : ℚ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))
    push_cast
    rw [add_mul, Complex.exp_add]

@[simp] theorem ratAddCharComplex_ofAdd_val (x : ℚ) :
    ((ratAddCharComplex (Multiplicative.ofAdd x)).1 : ℂ) =
      Complex.exp ((x : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := rfl

theorem ratAddCharComplex_eq_one_of_mem_intSubringRat {x : ℚ} (hx : x ∈ intSubringRat) :
    ratAddCharComplex (Multiplicative.ofAdd x) = 1 := by
  obtain ⟨m, rfl⟩ := hx
  apply Units.ext
  rw [ratAddCharComplex_ofAdd_val, Units.val_one, eq_intCast, Rat.cast_intCast]
  exact Complex.exp_int_mul_two_pi_mul_I m

theorem ratAddCharComplex_inv_nat_ne_one {p : ℕ} (hp : 2 ≤ p) :
    ratAddCharComplex (Multiplicative.ofAdd ((p : ℚ)⁻¹)) ≠ 1 := by
  intro heq
  have hval : Complex.exp ((((p : ℚ)⁻¹ : ℚ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
    simpa [ratAddCharComplex_ofAdd_val] using congrArg Units.val heq
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hval
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hrat_eq : (((p : ℚ)⁻¹ : ℚ) : ℂ) = (m : ℂ) := mul_right_cancel₀ h2pi_ne hm
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul_eq : (1 : ℂ) = (p : ℂ) * (m : ℂ) := by
    push_cast at hrat_eq
    rw [← mul_inv_cancel₀ hp_ne, hrat_eq]
  have hint : (p : ℤ) * m = 1 := by exact_mod_cast hmul_eq.symm
  have hp_le : p ≤ 1 := Nat.le_of_dvd Nat.one_pos (Int.ofNat_dvd_left.mp ⟨m, hint.symm⟩)
  omega

/-- **First Concrete Conductor-Zero Witness** (`F = ℚ`, `𝒪 = ℤ`, `ϖ = 2`). -/
private theorem witness_isConductorZeroChar_intSubringRat_two :
    IsConductorZeroChar intSubringRat (2 : ℚ) ratAddCharComplex :=
  ⟨fun _ hx => ratAddCharComplex_eq_one_of_mem_intSubringRat hx, (2 : ℚ)⁻¹,
    (show (2 : ℚ) * (2 : ℚ)⁻¹ = 1 by norm_num) ▸ intSubringRat.one_mem,
    ratAddCharComplex_inv_nat_ne_one (by omega : 2 ≤ 2)⟩

/-- **Second Concrete Conductor-Zero Witness** (`F = ℚ`, `𝒪 = ℤ`, `ϖ = 3`). -/
private theorem witness_isConductorZeroChar_intSubringRat_three :
    IsConductorZeroChar intSubringRat (3 : ℚ) ratAddCharComplex :=
  ⟨fun _ hx => ratAddCharComplex_eq_one_of_mem_intSubringRat hx, (3 : ℚ)⁻¹,
    (show (3 : ℚ) * (3 : ℚ)⁻¹ = 1 by norm_num) ▸ intSubringRat.one_mem,
    ratAddCharComplex_inv_nat_ne_one (by omega : 2 ≤ 3)⟩

theorem not_antitone_zero_one : ¬ Antitone (![0, 1] : Fin 2 → ℤ) :=
  not_antitone_iff_exists_adjacent_lt.mpr ⟨⟨0, by omega⟩, by simp⟩

/-- Concrete non-vacuity theorem on $\mathrm{GL}_2(\mathbb{Q})$ inhabiting all hypotheses of
`casselman_shalika_non_dominant_vanishing` (`W (diag(1, 1)) = 1` and `W (diag(1, 2)) = 0`). -/
private theorem witness_casselman_shalika_gl2_rat :
    ∃ W : GL (Fin 2) ℚ → ℂ,
      IsSphericalWhittaker intSubringRat ratAddCharComplex W ∧
        W (diagCoweight (2 : ℚ) two_ne_zero ![0, 0]) = 1 ∧
        W (diagCoweight (2 : ℚ) two_ne_zero ![0, 1]) = 0 := by
  let W := unitCosetWhittaker (n := 2) intSubringRat ratAddCharComplex
  have hW : IsSphericalWhittaker intSubringRat ratAddCharComplex W :=
    isSphericalWhittaker_unitCosetWhittaker fun _ hx =>
      ratAddCharComplex_eq_one_of_mem_intSubringRat hx
  refine ⟨W, hW, ?_, casselman_shalika_non_dominant_vanishing (natCast_mem_intSubringRat 2)
    two_ne_zero witness_isConductorZeroChar_intSubringRat_two hW not_antitone_zero_one⟩
  rw [show (![0, 0] : Fin 2 → ℤ) = 0 from List.ofFn_inj.mp rfl, diagCoweight_zero]
  exact unitCosetWhittaker_one fun _ hx => ratAddCharComplex_eq_one_of_mem_intSubringRat hx

/-- The $p$-adic local valuation subring
$\mathbb{Z}_{(p)} = \{q \in \mathbb{Q} \mid p \nmid \mathrm{den}(q)\}$ for a prime $p$. -/
@[expose] def pAdicLocalSubring (p : ℕ) (hp : Nat.Prime p) : Subring ℚ where
  carrier := {q : ℚ | ¬ p ∣ q.den}
  zero_mem' := hp.not_dvd_one
  one_mem' := hp.not_dvd_one
  add_mem' {a b} ha hb hdvd :=
    (hp.dvd_mul.mp (dvd_trans hdvd (Rat.add_den_dvd a b))).elim ha hb
  mul_mem' {a b} ha hb hdvd :=
    (hp.dvd_mul.mp (dvd_trans hdvd (Rat.mul_den_dvd a b))).elim ha hb
  neg_mem' {a} ha := by
    change ¬ p ∣ (-a).den
    rwa [Rat.neg_den]

@[simp] theorem mem_pAdicLocalSubring_iff {p : ℕ} {hp : Nat.Prime p} {q : ℚ} :
    q ∈ pAdicLocalSubring p hp ↔ ¬ p ∣ q.den := Iff.rfl

/-- Concrete dyadic valuation subring $\mathbb{Z}_{(2)} \subseteq \mathbb{Q}$. -/
@[expose] def dyadicLocalSubring : Subring ℚ := pAdicLocalSubring 2 Nat.prime_two

/-- Concrete triadic valuation subring $\mathbb{Z}_{(3)} \subseteq \mathbb{Q}$. -/
@[expose] def triadicLocalSubring : Subring ℚ := pAdicLocalSubring 3 Nat.prime_three

theorem mem_pAdicLocalSubring_of_padicValRat_nonneg {p : ℕ} (hp : Nat.Prime p)
    {q : ℚ} (hnonneg : 0 ≤ padicValRat p q) : q ∈ pAdicLocalSubring p hp := by
  rw [mem_pAdicLocalSubring_iff]
  intro hdvd
  have hnot_dvd_num : ¬ p ∣ q.num.natAbs := fun hdvd_num =>
    hp.not_dvd_one (q.reduced ▸ Nat.dvd_gcd hdvd_num hdvd)
  have hnum_val : padicValInt p q.num = 0 :=
    padicValInt.eq_zero_of_not_dvd fun hdvd_z => hnot_dvd_num (Int.natCast_dvd.mp hdvd_z)
  have hden_ne : multiplicity p q.den ≠ 0 := by
    rw [← padicValInt.of_nat, ne_eq, padicValInt.eq_zero_iff]
    rintro (hp1 | hden0 | hnot_dvd)
    · exact hp.ne_one hp1
    · exact q.den_nz (Int.natCast_eq_zero.mp hden0)
    · exact hnot_dvd (Int.natCast_dvd_natCast.mpr hdvd)
  rw [padicValRat_def, hnum_val] at hnonneg
  omega

/-- Every prime $p$ equips $(\mathbb{Q}, \mathbb{Z}_{(p)}, p)$ with `IsUniformizerValuedField`. -/
theorem isUniformizerValuedField_pAdicLocalSubring (p : ℕ) (hp : Nat.Prime p) :
    IsUniformizerValuedField (pAdicLocalSubring p hp) (p : ℚ) := by
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp_mem : (p : ℚ) ∈ pAdicLocalSubring p hp := by
    rw [mem_pAdicLocalSubring_iff, Rat.den_natCast]
    exact hp.not_dvd_one
  refine ⟨hp_mem, hp_ne, fun x hx => ?_⟩
  let m : ℤ := padicValRat p x
  let r : ℚ := x * (p : ℚ) ^ (-m)
  have hr_ne : r ≠ 0 := mul_ne_zero hx (zpow_ne_zero (-m) hp_ne)
  have hr_val : padicValRat p r = 0 := by
    rw [@padicValRat.mul p ⟨hp⟩ _ _ hx (zpow_ne_zero (-m) hp_ne), @padicValRat.zpow p ⟨hp⟩,
      padicValRat.self hp.one_lt]
    change m + (-m) * 1 = 0
    omega
  have hr_mem : r ∈ pAdicLocalSubring p hp :=
    mem_pAdicLocalSubring_of_padicValRat_nonneg hp (by rw [hr_val])
  have hrinv_val : padicValRat p r⁻¹ = 0 := by rw [@padicValRat.inv p ⟨hp⟩, hr_val, neg_zero]
  have hrinv_mem : r⁻¹ ∈ pAdicLocalSubring p hp :=
    mem_pAdicLocalSubring_of_padicValRat_nonneg hp (by rw [hrinv_val])
  refine ⟨⟨⟨r, hr_mem⟩, ⟨r⁻¹, hrinv_mem⟩, Subtype.ext (mul_inv_cancel₀ hr_ne),
    Subtype.ext (inv_mul_cancel₀ hr_ne)⟩, m, ?_⟩
  change x = r * (p : ℚ) ^ m
  calc
    x = x * ((p : ℚ) ^ (-m) * (p : ℚ) ^ m) := by
      rw [← zpow_add₀ hp_ne, neg_add_cancel, zpow_zero, mul_one]
    _ = r * (p : ℚ) ^ m := by ring

/-- **First Concrete `IsUniformizerValuedField` Witness**: $(\mathbb{Q}, \mathbb{Z}_{(2)}, 2)$. -/
private theorem witness_isUniformizerValuedField_dyadic :
    IsUniformizerValuedField dyadicLocalSubring (2 : ℚ) :=
  isUniformizerValuedField_pAdicLocalSubring 2 Nat.prime_two

/-- **Second Concrete `IsUniformizerValuedField` Witness**: $(\mathbb{Q}, \mathbb{Z}_{(3)}, 3)$. -/
private theorem witness_isUniformizerValuedField_triadic :
    IsUniformizerValuedField triadicLocalSubring (3 : ℚ) :=
  isUniformizerValuedField_pAdicLocalSubring 3 Nat.prime_three

/-- **First Concrete $\mathrm{GL}_2$ `IsIwasawaField` Witness**: $(\mathbb{Z}_{(2)}, 2)$. -/
private theorem witness_isIwasawaField_two_dyadic :
    IsIwasawaField 2 dyadicLocalSubring (2 : ℚ) two_ne_zero :=
  isIwasawaField_two witness_isUniformizerValuedField_dyadic

/-- **Second Concrete $\mathrm{GL}_2$ `IsIwasawaField` Witness**: $(\mathbb{Z}_{(3)}, 3)$. -/
private theorem witness_isIwasawaField_two_triadic :
    IsIwasawaField 2 triadicLocalSubring (3 : ℚ) (by norm_num) :=
  isIwasawaField_two witness_isUniformizerValuedField_triadic

/-- **Sharpness Theorem 1 (Trivial Character Failure)**: when $\psi = 1$, `IsConductorZeroChar`
fails and $W = 1$ on $\mathrm{GL}_2(\mathbb{Q})$ is spherical with $W(\mathrm{diag}(1, 2)) = 1$. -/
theorem exists_sphericalWhittaker_ne_zero_non_dominant_of_trivialChar :
    ¬ IsConductorZeroChar intSubringRat (2 : ℚ) (1 : Multiplicative ℚ →* ℂˣ) ∧
      ∃ W : GL (Fin 2) ℚ → ℂ,
        IsSphericalWhittaker intSubringRat (1 : Multiplicative ℚ →* ℂˣ) W ∧
          ¬ Antitone (![0, 1] : Fin 2 → ℤ) ∧
          W (diagCoweight (2 : ℚ) two_ne_zero ![0, 1]) ≠ 0 :=
  ⟨fun ⟨_, _, _, hx₀_ne⟩ => hx₀_ne rfl, fun _ => 1, fun _ _ _ => by simp [whittakerChar],
    not_antitone_zero_one, one_ne_zero⟩

/-- Shifted additive character $\psi_{\mathrm{ram}}(x) = e^{4 \pi i x}$ on $\mathbb{Q}$. -/
@[expose] noncomputable def ramifiedDoubleAddCharComplex : Multiplicative ℚ →* ℂˣ where
  toFun a := ratAddCharComplex (Multiplicative.ofAdd (2 * Multiplicative.toAdd a))
  map_one' := by simp
  map_mul' a b := by
    change ratAddCharComplex
        (Multiplicative.ofAdd (2 * (Multiplicative.toAdd a + Multiplicative.toAdd b))) =
      ratAddCharComplex (Multiplicative.ofAdd (2 * Multiplicative.toAdd a)) *
        ratAddCharComplex (Multiplicative.ofAdd (2 * Multiplicative.toAdd b))
    rw [mul_add, ofAdd_add, map_mul]

/-- Spherical Whittaker function on $\mathrm{GL}_2(\mathbb{Q})$ supported on the non-dominant
double coset $U_2(\mathbb{Q}) \cdot \mathrm{diag}(1, 2) \cdot \mathrm{GL}_2(\mathbb{Z})$ for
$\psi_{\mathrm{ram}}$. -/
@[expose] noncomputable def ramifiedCosetWhittaker : GL (Fin 2) ℚ → ℂ :=
  doubleCosetWhittaker intSubringRat ramifiedDoubleAddCharComplex
    (diagCoweight (2 : ℚ) two_ne_zero ![0, 1])

theorem ramifiedCosetWhittaker_compat (v : upperUnipotent 2 ℚ)
    (hv : (diagCoweight (2 : ℚ) two_ne_zero ![0, 1])⁻¹ * v.1 *
        diagCoweight (2 : ℚ) two_ne_zero ![0, 1] ∈ integralGL 2 intSubringRat) :
    whittakerChar ramifiedDoubleAddCharComplex v = 1 := by
  have hmat : ((diagCoweight (2 : ℚ) two_ne_zero ![0, 1])⁻¹ * v.1 *
      diagCoweight (2 : ℚ) two_ne_zero ![0, 1]).1 0 1 = 2 * v.1.1 0 1 := by
    change (Matrix.diagonal (fun m : Fin 2 => (2 : ℚ) ^ (-(![0, 1] m : ℤ))) * v.1.1 *
        Matrix.diagonal (fun m : Fin 2 => (2 : ℚ) ^ (![0, 1] m : ℤ))) 0 1 = 2 * v.1.1 0 1
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    norm_num
    ring
  have hsum : superdiagSum v = Multiplicative.ofAdd (v.1.1 0 1) := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_superdiagSum, toAdd_ofAdd, Fin.sum_univ_one]
    rfl
  rw [whittakerChar_apply, hsum]
  exact ratAddCharComplex_eq_one_of_mem_intSubringRat (hmat ▸ hv.1 0 1)

theorem ramifiedCosetWhittaker_diag_eq_one :
    ramifiedCosetWhittaker (diagCoweight (2 : ℚ) two_ne_zero ![0, 1]) = 1 :=
  doubleCosetWhittaker_self ramifiedCosetWhittaker_compat

/-- **Sharpness Theorem 2 (Nontrivial Ramified-Shift Character Failure)**:
$\psi_{\mathrm{ram}}(x) = e^{4 \pi i x}$ is nontrivial yet fails `IsConductorZeroChar`, and
`ramifiedCosetWhittaker` is spherical with value $1$ at non-dominant $\mathrm{diag}(1, 2)$. -/
theorem exists_sphericalWhittaker_ne_zero_non_dominant_of_ramifiedChar :
    ramifiedDoubleAddCharComplex (Multiplicative.ofAdd ((4 : ℚ)⁻¹)) ≠ 1 ∧
      ¬ IsConductorZeroChar intSubringRat (2 : ℚ) ramifiedDoubleAddCharComplex ∧
      IsSphericalWhittaker intSubringRat ramifiedDoubleAddCharComplex ramifiedCosetWhittaker ∧
      ramifiedCosetWhittaker (diagCoweight (2 : ℚ) two_ne_zero ![0, 1]) = 1 := by
  refine ⟨?_, fun ⟨_, _, hx₀_mem, hx₀_ne⟩ =>
    hx₀_ne (ratAddCharComplex_eq_one_of_mem_intSubringRat hx₀_mem),
    isSphericalWhittaker_doubleCosetWhittaker ramifiedCosetWhittaker_compat,
    ramifiedCosetWhittaker_diag_eq_one⟩
  change ratAddCharComplex (Multiplicative.ofAdd (2 * (4 : ℚ)⁻¹)) ≠ 1
  rw [show (2 : ℚ) * (4 : ℚ)⁻¹ = (2 : ℚ)⁻¹ by norm_num]
  exact ratAddCharComplex_inv_nat_ne_one (by omega : 2 ≤ 2)

/-- Left-$(U_n(F), \psi_U)$-equivariant function supported on $U_n(F) \cdot g_0$. -/
@[expose] noncomputable def leftOrbitWhittaker {n : ℕ} {F C : Type*} [Field F] [CommRing C]
    (ψ : Multiplicative F →* Cˣ) (g₀ g : GL (Fin n) F) : C := by
  classical
  exact if h : ∃ u : upperUnipotent n F, g = u.1 * g₀
    then ((whittakerChar ψ h.choose).1 : C)
    else 0

theorem leftOrbitWhittaker_mul_eq {n : ℕ} {F C : Type*} [Field F] [CommRing C]
    (ψ : Multiplicative F →* Cˣ) (g₀ : GL (Fin n) F) (u : upperUnipotent n F) :
    leftOrbitWhittaker ψ g₀ (u.1 * g₀) = ((whittakerChar ψ u).1 : C) := by
  classical
  have hex : ∃ u₀ : upperUnipotent n F, u.1 * g₀ = u₀.1 * g₀ := ⟨u, rfl⟩
  unfold leftOrbitWhittaker
  have hu_eq : hex.choose = u := Subtype.ext (mul_right_cancel hex.choose_spec.symm)
  rw [dite_eq_left hex, hu_eq]

theorem leftOrbitWhittaker_self {n : ℕ} {F C : Type*} [Field F] [CommRing C]
    (ψ : Multiplicative F →* Cˣ) (g₀ : GL (Fin n) F) : leftOrbitWhittaker ψ g₀ g₀ = 1 := by
  simpa using leftOrbitWhittaker_mul_eq ψ g₀ 1

/-- **Sharpness Theorem 3 (Necessity of Right $K$-Invariance)**: dropping right
$\mathrm{GL}_2(\mathbb{Z})$-invariance allows a left $(U_2(\mathbb{Q}), \psi_U)$-equivariant
function for conductor-zero `ratAddCharComplex` taking value $1$ at $\mathrm{diag}(1, 2)$. -/
theorem exists_leftEquivariant_ne_zero_non_dominant_without_rightInvariance :
    IsConductorZeroChar intSubringRat (2 : ℚ) ratAddCharComplex ∧
      ∃ W : GL (Fin 2) ℚ → ℂ,
        (∀ (u : upperUnipotent 2 ℚ) (g : GL (Fin 2) ℚ),
          W (u.1 * g) = ((whittakerChar ratAddCharComplex u).1 : ℂ) * W g) ∧
        W (diagCoweight (2 : ℚ) two_ne_zero ![0, 1]) = 1 ∧
        ¬ IsSphericalWhittaker intSubringRat ratAddCharComplex W := by
  let a₀ : GL (Fin 2) ℚ := diagCoweight (2 : ℚ) two_ne_zero ![0, 1]
  let W := leftOrbitWhittaker ratAddCharComplex a₀
  have hval : W a₀ = 1 := leftOrbitWhittaker_self ratAddCharComplex a₀
  refine ⟨witness_isConductorZeroChar_intSubringRat_two, W, ?_, hval, fun hW => one_ne_zero
    (hval ▸ casselman_shalika_non_dominant_vanishing (natCast_mem_intSubringRat 2) two_ne_zero
      witness_isConductorZeroChar_intSubringRat_two hW not_antitone_zero_one)⟩
  classical
  intro u g
  by_cases hg : ∃ u₀ : upperUnipotent 2 ℚ, g = u₀.1 * a₀
  · obtain ⟨u₀, rfl⟩ := hg
    have hprod : u.1 * (u₀.1 * a₀) = (u * u₀).1 * a₀ := by simp [mul_assoc]
    change leftOrbitWhittaker ratAddCharComplex a₀ (u.1 * (u₀.1 * a₀)) =
      ((whittakerChar ratAddCharComplex u).1 : ℂ) *
        leftOrbitWhittaker ratAddCharComplex a₀ (u₀.1 * a₀)
    rw [hprod, leftOrbitWhittaker_mul_eq, leftOrbitWhittaker_mul_eq, map_mul, Units.val_mul]
  · have hprod_not : ¬ ∃ u₁ : upperUnipotent 2 ℚ, u.1 * g = u₁.1 * a₀ := by
      rintro ⟨u₁, heq⟩
      refine hg ⟨u⁻¹ * u₁, ?_⟩
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      have hg_eq : g = (u.1)⁻¹ * (u.1 * g) := by group
      rw [hg_eq, heq, ← mul_assoc]
    change leftOrbitWhittaker ratAddCharComplex a₀ (u.1 * g) =
      ((whittakerChar ratAddCharComplex u).1 : ℂ) * leftOrbitWhittaker ratAddCharComplex a₀ g
    unfold leftOrbitWhittaker
    rw [dite_eq_right hprod_not, dite_eq_right hg, mul_zero]
end ConcreteWitnessesAndSharpness

end PaperLib.Automorphic.UnipotentConductorVanishing
