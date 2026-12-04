module

public import PaperLib.RepresentationTheory.ClassicalGroups.SymplecticWeyl
public import Mathlib.Data.ZMod.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Transvection

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.FreeModule.PID
import TauCeti.LinearAlgebra.Submodule.Primitive

/-!
# Integral Symplectic Involutions and Braden's Normal Form

This module proves surjectivity of the reduction homomorphism `Sp(2m, ℤ) ↠ Sp(2m, 𝔽₂)` (and more
generally `Sp(2m, R) ↠ Sp(2m, K)` for any surjective ring homomorphism onto a field `K`) together
with Braden's normal form theorem classifying involutions in `Sp(2m, ℤ)` up to conjugacy.

1. **Surjectivity of reduction homomorphisms**:
   - Naturality `TauCeti.GLSymplecticFin.map_symplecticTransvection` of symplectic transvections
     under arbitrary commutative ring homomorphisms.
   - `TauCeti.GLSymplecticFin.surjective_map_of_surjective`: any surjective ring homomorphism
     `R →+* K` onto a field induces a surjective group homomorphism
     `GLSymplecticFin m R →* GLSymplecticFin m K`.
   - `TauCeti.GLSymplecticFin.surjective_map_zmod_two`: specialization to `Sp(2m, ℤ) ↠ Sp(2m, 𝔽₂)`.
2. **Braden's normal form for integral symplectic involutions**:
   - Signed involution coordinates `TauCeti.GLSymplecticFin.bradenPerm` and
     `TauCeti.GLSymplecticFin.bradenSign`, assembling the symmetric involutive block
     `TauCeti.GLSymplecticFin.bradenBlock p q t h = I_p ⊕ (-I_q) ⊕ Q^{⊕ t}` (`Q = [[0, 1], [1, 0]]`)
     and the canonical symplectic involution
     `TauCeti.GLSymplecticFin.bradenSymplecticNormal p q t h ∈ Sp(2m, ℤ)`.
   - `TauCeti.GLSymplecticFin.exists_isConj_bradenSymplecticNormal`: every involution
     `S ∈ Sp(2m, ℤ)` (`S ^ 2 = 1`) is conjugate in `Sp(2m, ℤ)` to `bradenSymplecticNormal p q t h`
     for some `p, q, t : ℕ` with `p + q + 2 * t = m`.
3. **Modulo-2 corollaries and witnesses**:
   - `TauCeti.GLSymplecticFin.map_zmod_two_bradenSymplecticNormal_eq_one_of_t_eq_zero`: normal
     forms with `t = 0` reduce to `1` modulo `2`.
   - `TauCeti.GLSymplecticFin.exists_eq_one_or_isConj_map_bradenSymplecticNormal_three`: the
     modulo-2 reduction of any involution in `Sp(6, ℤ)` is either `1` or conjugate in `Sp(6, 𝔽₂)`
     to the reduction of `bradenSymplecticNormal 1 0 1 rfl`.
   - Sharpness and nontriviality witnesses at `m = 1` (`JFin 1 ℤ` has square `-1 ≠ 1` and is not
     conjugate to any Braden normal form) and `m = 3` (the modulo-2 reduction of
     `bradenSymplecticNormal 1 0 1 rfl` is nontrivial).

## Main declarations

* `TauCeti.GLSymplecticFin.map_symplecticTransvection`,
  `TauCeti.GLSymplecticFin.surjective_map_of_surjective`,
  `TauCeti.GLSymplecticFin.surjective_map_zmod_two`
* `TauCeti.GLSymplecticFin.bradenPerm`, `TauCeti.GLSymplecticFin.bradenSign`,
  `TauCeti.GLSymplecticFin.bradenBlock`, `TauCeti.GLSymplecticFin.bradenSymplecticNormal`,
  `TauCeti.GLSymplecticFin.bradenSymplecticNormal_sq`
* `TauCeti.GLSymplecticFin.exists_isConj_bradenSymplecticNormal`
* `TauCeti.GLSymplecticFin.map_zmod_two_bradenSymplecticNormal_eq_one_of_t_eq_zero`,
  `TauCeti.GLSymplecticFin.exists_eq_one_or_isConj_map_bradenSymplecticNormal_three`
* `TauCeti.GLSymplecticFin.symJFin_one_sq_ne_one`,
  `TauCeti.GLSymplecticFin.not_isConj_symJFin_one_bradenSymplecticNormal`,
  `TauCeti.GLSymplecticFin.map_zmod_two_bradenSymplecticNormal_three_ne_one`
-/

@[expose] public section

open Matrix Module Submodule

namespace TauCeti.GLSymplecticFin

/-! ### Surjectivity of reduction homomorphisms onto fields -/

section ReductionSurjectivity

private theorem coe_map_matrix {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}
    (f : R →+* S) (M : GLSymplecticFin m R) :
    (((GLSymplecticFin.map m R f M : GLSymplecticFin m S) : GL (Fin (m + m)) S) :
        Matrix (Fin (m + m)) (Fin (m + m)) S) =
      (((M : GL (Fin (m + m)) R) : Matrix (Fin (m + m)) (Fin (m + m)) R)).map f := by
  rw [GLSymplecticFin.coe_map]
  rfl

/-- Entrywise ring homomorphisms carry symplectic transvections to symplectic transvections. -/
@[simp]
theorem map_symplecticTransvection {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}
    (f : R →+* S) (v : Fin (m + m) → R) (c : R) :
    GLSymplecticFin.map m R f (symplecticTransvection v c) =
      symplecticTransvection (f ∘ v) (f c) := by
  refine Subtype.ext (Units.ext ?_)
  ext i j
  rw [coe_map_matrix, coe_symplecticTransvection, coe_symplecticTransvection]
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct, map_add, map_mul, map_sum,
    Function.comp_apply]
  have h1 : f (if i = j then (1 : R) else 0) = if i = j then (1 : S) else 0 := by
    split_ifs <;> simp
  rw [h1]
  congr 3
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hJ : f (JFin m R k j) = JFin m S k j := by
    simpa [Matrix.map_apply] using congrFun (congrFun (JFin_map m f) k) j
  rw [hJ]

/-- Any surjective ring homomorphism `f : R →+* K` onto a field induces a surjective homomorphism
`Sp(2m, R) ↠ Sp(2m, K)`. -/
theorem surjective_map_of_surjective {R K : Type*} [CommRing R] [Field K] (m : ℕ)
    {f : R →+* K} (hf : Function.Surjective f) :
    Function.Surjective (GLSymplecticFin.map m R f) := by
  rw [← MonoidHom.range_eq_top]
  refine eq_top_of_symplecticTransvection_mem (GLSymplecticFin.map m R f).range fun v c ↦ ?_
  choose v' hv' using fun i ↦ hf (v i)
  obtain ⟨c', hc'⟩ := hf c
  refine ⟨symplecticTransvection v' c', ?_⟩
  rw [map_symplecticTransvection, hc', show f ∘ v' = v from funext hv']

/-- The modulo-2 reduction homomorphism `Sp(2m, ℤ) →* Sp(2m, 𝔽₂)` is surjective for every `m`. -/
theorem surjective_map_zmod_two (m : ℕ) :
    Function.Surjective (GLSymplecticFin.map m ℤ (Int.castRingHom (ZMod 2))) :=
  surjective_map_of_surjective m ZMod.intCast_surjective

end ReductionSurjectivity

/-! ### Braden's normal form matrices -/

section BradenNormalMatrices

/-- Index involution underlying the Braden normal form block `I_p ⊕ (-I_q) ⊕ Q^{⊕ t}`: fixes
indices below `p + q` and swaps adjacent pairs `(p + q + 2k, p + q + 2k + 1)` above `p + q`. -/
def bradenPerm {m : ℕ} (p q t : ℕ) (h : p + q + 2 * t = m) (i : Fin m) : Fin m :=
  if _ : i.val < p + q then i
  else if _ : (i.val - (p + q)) % 2 = 0 then ⟨i.val + 1, by omega⟩
  else ⟨i.val - 1, by omega⟩

/-- Unfolding identity for `TauCeti.GLSymplecticFin.bradenPerm`. -/
theorem bradenPerm_def {m : ℕ} (p q t : ℕ) (h : p + q + 2 * t = m) (i : Fin m) :
    bradenPerm p q t h i =
      if _ : i.val < p + q then i
      else if _ : (i.val - (p + q)) % 2 = 0 then ⟨i.val + 1, by omega⟩
      else ⟨i.val - 1, by omega⟩ :=
  rfl

/-- `bradenPerm` is an involution on `Fin m`. -/
@[simp]
theorem bradenPerm_involutive {m : ℕ} (p q t : ℕ) (h : p + q + 2 * t = m) (i : Fin m) :
    bradenPerm p q t h (bradenPerm p q t h i) = i := by
  by_cases h1 : i.val < p + q
  · simp [bradenPerm_def, h1]
  · by_cases h2 : (i.val - (p + q)) % 2 = 0
    · have h3 : bradenPerm p q t h i = ⟨i.val + 1, by omega⟩ := by simp [bradenPerm_def, h1, h2]
      rw [h3, bradenPerm_def]
      have h4 : ¬ i.val + 1 < p + q := by omega
      have h5 : ¬ (i.val + 1 - (p + q)) % 2 = 0 := by omega
      ext; simp [h4, h5]
    · have h3 : bradenPerm p q t h i = ⟨i.val - 1, by omega⟩ := by simp [bradenPerm_def, h1, h2]
      rw [h3, bradenPerm_def]
      have h4 : ¬ i.val - 1 < p + q := by omega
      have h5 : (i.val - 1 - (p + q)) % 2 = 0 := by omega
      ext; simp [h4, h5]; omega

/-- `bradenPerm` fixes every index when `t = 0`. -/
@[simp]
theorem bradenPerm_zero {m : ℕ} (p q : ℕ) (h : p + q + 2 * 0 = m) (i : Fin m) :
    bradenPerm p q 0 h i = i := by
  simp only [bradenPerm_def]
  have hi : i.val < p + q := by omega
  simp [hi]

/-- Sign factor of the Braden normal form block `I_p ⊕ (-I_q) ⊕ Q^{⊕ t}`: `+1` on `[0, p)`,
`-1` on `[p, p + q)`, and `+1` on `[p + q, m)`. -/
def bradenSign {m : ℕ} (p q : ℕ) (i : Fin m) : ℤ :=
  if i.val < p then 1 else if i.val < p + q then -1 else 1

/-- Unfolding identity for `TauCeti.GLSymplecticFin.bradenSign`. -/
theorem bradenSign_def {m : ℕ} (p q : ℕ) (i : Fin m) :
    bradenSign p q i = if i.val < p then 1 else if i.val < p + q then -1 else 1 :=
  rfl

/-- `bradenSign` is invariant under `bradenPerm`. -/
@[simp]
theorem bradenSign_bradenPerm {m : ℕ} (p q t : ℕ) (h : p + q + 2 * t = m) (i : Fin m) :
    bradenSign p q (bradenPerm p q t h i) = bradenSign p q i := by
  by_cases h1 : i.val < p + q
  · simp [bradenPerm_def, h1]
  · have h2 : ¬ i.val < p := by omega
    by_cases h3 : (i.val - (p + q)) % 2 = 0
    · have hp : bradenPerm p q t h i = ⟨i.val + 1, by omega⟩ := by simp [bradenPerm_def, h1, h3]
      rw [hp, bradenSign_def, bradenSign_def]
      simp [h1, h2, show ¬ i.val + 1 < p by omega, show ¬ i.val + 1 < p + q by omega]
    · have hp : bradenPerm p q t h i = ⟨i.val - 1, by omega⟩ := by simp [bradenPerm_def, h1, h3]
      rw [hp, bradenSign_def, bradenSign_def]
      simp [h1, h2, show ¬ i.val - 1 < p by omega, show ¬ i.val - 1 < p + q by omega]

/-- Every value of `bradenSign` squares to `1`. -/
@[simp]
theorem bradenSign_mul_self {m : ℕ} (p q : ℕ) (i : Fin m) :
    bradenSign p q i * bradenSign p q i = 1 := by
  simp only [bradenSign_def]
  split_ifs <;> norm_num

/-- Every value of `bradenSign` reduces to `1` modulo `2`. -/
@[simp]
theorem intCast_bradenSign_zmod_two {m : ℕ} (p q : ℕ) (i : Fin m) :
    ((bradenSign p q i : ℤ) : ZMod 2) = 1 := by
  simp only [bradenSign_def]
  split_ifs <;> decide

/-- The `m × m` symmetric involutive integer block `I_p ⊕ (-I_q) ⊕ Q^{⊕ t}` (where
`Q = [[0, 1], [1, 0]]`) defined entrywise via `Matrix.of`. -/
def bradenBlock {m : ℕ} (p q t : ℕ) (h : p + q + 2 * t = m) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j ↦ if j = bradenPerm p q t h i then bradenSign p q i else 0

/-- Unfolding identity for `TauCeti.GLSymplecticFin.bradenBlock`. -/
theorem bradenBlock_def {m : ℕ} (p q t : ℕ) (h : p + q + 2 * t = m) :
    bradenBlock p q t h =
      Matrix.of fun i j ↦ if j = bradenPerm p q t h i then bradenSign p q i else 0 :=
  rfl

/-- Entry formula for `TauCeti.GLSymplecticFin.bradenBlock`. -/
@[simp]
theorem bradenBlock_apply {m : ℕ} (p q t : ℕ) (h : p + q + 2 * t = m) (i j : Fin m) :
    bradenBlock p q t h i j = if j = bradenPerm p q t h i then bradenSign p q i else 0 :=
  rfl

/-- `bradenBlock` is symmetric: `(bradenBlock p q t h)ᵀ = bradenBlock p q t h`. -/
@[simp]
theorem bradenBlock_transpose {m : ℕ} (p q t : ℕ) (h : p + q + 2 * t = m) :
    (bradenBlock p q t h)ᵀ = bradenBlock p q t h := by
  ext i j
  simp only [Matrix.transpose_apply, bradenBlock_apply]
  have hiff : i = bradenPerm p q t h j ↔ j = bradenPerm p q t h i := by
    constructor <;> intro hij <;> rw [hij, bradenPerm_involutive]
  by_cases hij : j = bradenPerm p q t h i
  · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd (hiff.mpr hij) h'),
      ite_eq_left_iff.mpr (fun h' ↦ absurd hij h'), hij, bradenSign_bradenPerm]
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd (hiff.mp h') hij),
      ite_eq_right_iff.mpr (fun h' ↦ absurd h' hij)]

/-- `bradenBlock` is an involution: `bradenBlock p q t h * bradenBlock p q t h = 1`. -/
@[simp]
theorem bradenBlock_mul_self {m : ℕ} (p q t : ℕ) (h : p + q + 2 * t = m) :
    bradenBlock p q t h * bradenBlock p q t h = 1 := by
  ext i j
  simp only [Matrix.mul_apply, bradenBlock_apply, Matrix.one_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, bradenPerm_involutive, bradenSign_bradenPerm]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- The canonical Braden normal form symplectic involution
`diag(bradenBlock p q t h, bradenBlock p q t h)` in `GLSymplecticFin m ℤ`, in the `JFin m ℤ`
block convention transported along `finSumFinEquiv`. -/
def bradenSymplecticNormal {m : ℕ} (p q t : ℕ) (h : p + q + 2 * t = m) :
    GLSymplecticFin m ℤ :=
  symplecticGroupMulEquivGLSymplecticFin ℤ m
    ⟨Matrix.fromBlocks (bradenBlock p q t h) 0 0 (bradenBlock p q t h),
      SymplecticGroup.fromBlocks_diagonal_mem
        (by rw [bradenBlock_transpose, bradenBlock_mul_self])⟩

/-- Unfolding identity for `TauCeti.GLSymplecticFin.bradenSymplecticNormal`. -/
theorem bradenSymplecticNormal_def {m : ℕ} (p q t : ℕ) (h : p + q + 2 * t = m) :
    bradenSymplecticNormal p q t h =
      symplecticGroupMulEquivGLSymplecticFin ℤ m
        ⟨Matrix.fromBlocks (bradenBlock p q t h) 0 0 (bradenBlock p q t h),
          SymplecticGroup.fromBlocks_diagonal_mem
            (by rw [bradenBlock_transpose, bradenBlock_mul_self])⟩ :=
  rfl

/-- Underlying matrix of `bradenSymplecticNormal`: block diagonal
`fromBlocks (bradenBlock p q t h) 0 0 (bradenBlock p q t h)` transported along `finSumFinEquiv`. -/
@[simp]
theorem coe_bradenSymplecticNormal {m : ℕ} (p q t : ℕ) (h : p + q + 2 * t = m) :
    (((bradenSymplecticNormal p q t h : GLSymplecticFin m ℤ) : GL (Fin (m + m)) ℤ) :
        Matrix (Fin (m + m)) (Fin (m + m)) ℤ) =
      (Matrix.fromBlocks (bradenBlock p q t h) 0 0 (bradenBlock p q t h)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  ext r s
  rw [bradenSymplecticNormal_def, coe_symplecticGroupMulEquivGLSymplecticFin_apply]
  rfl

/-- Every Braden normal form matrix is an involution in `GLSymplecticFin m ℤ`. -/
@[simp]
theorem bradenSymplecticNormal_sq {m : ℕ} (p q t : ℕ) (h : p + q + 2 * t = m) :
    (bradenSymplecticNormal p q t h) ^ 2 = 1 := by
  refine Subtype.ext (Units.ext ?_)
  rw [sq, Subgroup.coe_mul, Units.val_mul, coe_bradenSymplecticNormal,
    Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp only [bradenBlock_mul_self, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  ext r s
  simp only [Matrix.submatrix_apply, Subgroup.coe_one, Units.val_one, Matrix.one_apply]
  rcases h1 : finSumFinEquiv.symm r with i | i <;>
    rcases h2 : finSumFinEquiv.symm s with j | j <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Matrix.zero_apply]
  · have hiff : i = j ↔ r = s := by
      rw [← finSumFinEquiv.symm.injective.eq_iff, h1, h2, Sum.inl.injEq]
    simp [hiff]
  · simp [show r ≠ s from fun hrs ↦ Sum.inl_ne_inr (h1.symm.trans (hrs ▸ h2))]
  · simp [show r ≠ s from fun hrs ↦ Sum.inr_ne_inl (h1.symm.trans (hrs ▸ h2))]
  · have hiff : i = j ↔ r = s := by
      rw [← finSumFinEquiv.symm.injective.eq_iff, h1, h2, Sum.inr.injEq]
    simp [hiff]

end BradenNormalMatrices

/-! ### Abstract symplectic lattice helpers for Braden's theorem -/

section LatticeHelpers

/-- A `Fin 2`-basis of `span ℤ {u, v}` whenever `![u, v]` is `ℤ`-linearly independent. -/
private noncomputable def basisOfPair {M : Type*} [AddCommGroup M] {u v : M}
    (hli : LinearIndependent ℤ ![u, v]) :
    Module.Basis (Fin 2) ℤ (Submodule.span ℤ ({u, v} : Set M)) :=
  let W := Submodule.span ℤ ({u, v} : Set M)
  let vec : Fin 2 → W := fun i ↦
    ⟨![u, v] i, by fin_cases i <;> exact Submodule.subset_span (by simp)⟩
  Module.Basis.mk
    (LinearIndependent.of_comp W.subtype (by
      rwa [show (W.subtype ∘ vec) = ![u, v] from funext fun i ↦ by fin_cases i <;> rfl]))
    (by
      rintro ⟨x, hx⟩ _
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
      rw [show (⟨a • u + b • v, hx⟩ : W) = a • vec 0 + b • vec 1 from Subtype.ext rfl]
      exact Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ b (Submodule.subset_span ⟨1, rfl⟩)))

private theorem bilinform_apply_involution_self {M : Type*} [AddCommGroup M]
    {ω : LinearMap.BilinForm ℤ M} (hω : ω.IsAlt) {T : M →ₗ[ℤ] M}
    (hT2 : ∀ x, T (T x) = x) (hTω : ∀ x y, ω (T x) (T y) = ω x y) (x : M) :
    ω x (T x) = 0 := by
  have h1 : ω x (T x) = ω (T x) x := by simpa [hT2 x] using (hTω x (T x)).symm
  have h2 : ω (T x) x = -ω x (T x) := by rw [← hω.neg_eq]
  omega

/-- Every nonzero vector in a unimodular alternating `ℤ`-lattice is a nonzero multiple of a
primitive vector pairing to `1` with some lattice vector. -/
private theorem exists_primitive_of_ne_zero {M : Type*} [AddCommGroup M]
    {ω : LinearMap.BilinForm ℤ M} (huni : Function.Bijective ω) {u₀ : M} (hu₀ : u₀ ≠ 0) :
    ∃ (d : ℤ) (u z : M), d ≠ 0 ∧ d • u = u₀ ∧ ω u z = 1 := by
  let I : Ideal ℤ := LinearMap.range (ω u₀)
  let d : ℤ := Submodule.IsPrincipal.generator I
  have hdvd : ∀ y : M, d ∣ ω u₀ y := fun y ↦ by
    obtain ⟨c, hc⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp ⟨y, rfl⟩
    exact ⟨c, by rw [hc, smul_eq_mul, mul_comm]⟩
  have hd_ne : d ≠ 0 := fun hd0 ↦ hu₀ <| huni.1 <| by
    ext y; obtain ⟨c, hc⟩ := hdvd y; simp [hc, hd0]
  let ψ : M →ₗ[ℤ] ℤ :=
    { toFun := fun y ↦ ω u₀ y / d
      map_add' := fun x y ↦ by
        obtain ⟨a, ha⟩ := hdvd x; obtain ⟨b, hb⟩ := hdvd y
        rw [map_add, ha, hb, ← mul_add, Int.mul_ediv_cancel_left _ hd_ne,
          Int.mul_ediv_cancel_left _ hd_ne, Int.mul_ediv_cancel_left _ hd_ne]
      map_smul' := fun r x ↦ by
        obtain ⟨a, ha⟩ := hdvd x
        simp only [map_smul, smul_eq_mul, RingHom.id_apply, ha]
        rw [mul_left_comm, Int.mul_ediv_cancel_left _ hd_ne, Int.mul_ediv_cancel_left _ hd_ne] }
  have hψ : ∀ y : M, d * ψ y = ω u₀ y := fun y ↦ by
    obtain ⟨a, ha⟩ := hdvd y
    simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, ha, Int.mul_ediv_cancel_left _ hd_ne]
  obtain ⟨u, hu⟩ := huni.2 ψ
  have hdu : d • u = u₀ := huni.1 <| LinearMap.ext fun y ↦ by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, LinearMap.congr_fun hu y, hψ]
  obtain ⟨z, hz⟩ := Submodule.IsPrincipal.generator_mem I
  refine ⟨d, u, z, hd_ne, hdu, mul_left_cancel₀ hd_ne ?_⟩
  calc d * ω u z = ω (d • u) z := by simp
    _ = d * 1 := by rw [hdu, hz, mul_one]

/-- Splitting off a hyperbolic pair `(e, f)` (`ω f e = 1`) leaves a free, finitely generated,
unimodular alternating orthogonal complement `M'` of rank `finrank ℤ M - 2`. -/
private theorem orthogonal_span_pair_properties {M : Type*} [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M]
    {ω : LinearMap.BilinForm ℤ M} (hω : ω.IsAlt) (huni : Function.Bijective ω)
    {e f : M} (hfe : ω f e = 1) :
    let M' := ω.orthogonal (Submodule.span ℤ ({e, f} : Set M))
    Module.Free ℤ M' ∧ Module.Finite ℤ M' ∧ Module.finrank ℤ M' + 2 = Module.finrank ℤ M ∧
      (ω.restrict M').IsAlt ∧ Function.Bijective (ω.restrict M') := by
  intro M'
  set W := Submodule.span ℤ ({e, f} : Set M)
  have hef : ω e f = -1 := by rw [← hω.neg_eq, hfe]
  let p : M →ₗ[ℤ] M := LinearMap.id - (ω f).smulRight e + (ω e).smulRight f
  have hp_apply : ∀ x, p x = x - ω f x • e + ω e x • f := fun x ↦ by simp [p]
  have hp_mem : ∀ x, p x ∈ M' := fun x ↦ by
    rw [hp_apply]; exact hω.sub_smul_add_smul_mem_orthogonal_span_pair hfe x
  have hcompl : IsCompl W M' := by
    refine ⟨Submodule.disjoint_def.mpr fun x hxW hxM' ↦ ?_, codisjoint_iff.mpr <| eq_top_iff.mpr
      fun x _ ↦ ?_⟩
    · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hxW
      have he : ω e (a • e + b • f) = 0 := hxM' e (Submodule.subset_span (by simp))
      have hf : ω f (a • e + b • f) = 0 := hxM' f (Submodule.subset_span (by simp))
      simp only [map_add, map_smul, smul_eq_mul, hω.self_eq_zero, hef, hfe, mul_zero, mul_neg,
        mul_one, zero_add, add_zero, neg_eq_zero] at he hf
      simp [he, hf]
    · rw [show x = (ω f x • e - ω e x • f) + p x by rw [hp_apply]; abel]
      exact Submodule.add_mem_sup
        (Submodule.sub_mem W (Submodule.smul_mem W _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem W _ (Submodule.subset_span (by simp)))) (hp_mem x)
  have hfree : Module.Free ℤ M' := Submodule.free_of_isPrincipalIdealRing M'
  have hfin : Module.Finite ℤ M' := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian M')
  have hWfree : Module.Free ℤ W := Submodule.free_of_isPrincipalIdealRing W
  have hWfin : Module.Finite ℤ W := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian W)
  have hrank : Module.finrank ℤ M' + 2 = Module.finrank ℤ M := by
    have hWrank : Module.finrank ℤ W = 2 := by
      rw [Module.finrank_eq_card_basis
        (basisOfPair (hω.linearIndependent_pair_of_apply_eq_one hfe)), Fintype.card_fin]
    have heq := (Submodule.prodEquivOfIsCompl W M' hcompl).finrank_eq
    rw [Module.finrank_prod, hWrank] at heq; omega
  have huni' : Function.Bijective (ω.restrict M') := by
    refine ⟨fun x y hxy ↦ Subtype.ext <| huni.1 <| LinearMap.ext fun z ↦ ?_, fun φ ↦ ?_⟩
    · have horth : ∀ w : M', ω w.1 (ω f z • e - ω e z • f) = 0 := fun w ↦ by
        rw [map_sub, map_smul, map_smul, ← hω.neg_eq e w.1, ← hω.neg_eq f w.1,
          w.2 e (Submodule.subset_span (by simp)), w.2 f (Submodule.subset_span (by simp))]; simp
      rw [show z = (ω f z • e - ω e z • f) + p z by rw [hp_apply]; abel,
        map_add, map_add, horth x, horth y, zero_add, zero_add]
      exact LinearMap.congr_fun hxy ⟨p z, hp_mem z⟩
    · let p' : M →ₗ[ℤ] M' := p.codRestrict M' hp_mem
      obtain ⟨x, hx⟩ := huni.2 (φ.comp p')
      have hxM' : x ∈ M' := fun w hw ↦ by
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hw
        have hpw : p (a • e + b • f) = 0 := by
          rw [hp_apply]
          simp only [map_add, map_smul, smul_eq_mul, hω.self_eq_zero, hfe, hef, mul_zero,
            mul_one, mul_neg, add_zero, zero_add, neg_smul]; abel
        have h1 : ω x (a • e + b • f) = φ (p' (a • e + b • f)) :=
          LinearMap.congr_fun hx (a • e + b • f)
        rw [show p' (a • e + b • f) = 0 from Subtype.ext hpw, map_zero] at h1
        rw [← hω.neg_eq, h1, neg_zero]
      refine ⟨⟨x, hxM'⟩, LinearMap.ext fun y ↦ ?_⟩
      have hpy : p' y.1 = y := Subtype.ext <| by
        change p y.1 = y.1
        rw [hp_apply, y.2 f (Submodule.subset_span (by simp)),
          y.2 e (Submodule.subset_span (by simp))]; simp
      simpa [hpy] using LinearMap.congr_fun hx y.1
  exact ⟨hfree, hfin, hrank, fun x ↦ hω x.1, huni'⟩

/-- Over a field, for a nondegenerate bilinear form `ω₂` and an `ω₂`-self-adjoint endomorphism `F`
on a finite-dimensional space `V`, every vector orthogonal to `ker F` lies in `range F`. -/
private theorem mem_range_of_orth_ker {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {ω₂ : LinearMap.BilinForm K V} (hnd : ω₂.Nondegenerate)
    {F : V →ₗ[K] V} (hadj : ∀ v w, ω₂ (F v) w = ω₂ v (F w))
    {u : V} (hu : ∀ k ∈ LinearMap.ker F, ω₂ u k = 0) : u ∈ LinearMap.range F := by
  let K₀ : Submodule K V := LinearMap.ker F
  let Kperp : Submodule K V := LinearMap.ker ((K₀.subtype.dualMap).comp ω₂)
  have hKperp : ∀ v : V, v ∈ Kperp ↔ ∀ k ∈ K₀, ω₂ v k = 0 := fun v ↦ by
    simp only [Kperp, LinearMap.mem_ker, LinearMap.comp_apply]
    exact ⟨fun hv k hk ↦ LinearMap.congr_fun hv ⟨k, hk⟩,
      fun hv ↦ LinearMap.ext fun ⟨k, hk⟩ ↦ hv k hk⟩
  have hW_le : LinearMap.range F ≤ Kperp := by
    rintro _ ⟨v, rfl⟩; rw [hKperp]; intro k hk; rw [hadj, LinearMap.mem_ker.mp hk, map_zero]
  have hω₂_surj : Function.Surjective ω₂ := by
    rw [← LinearMap.range_eq_top]
    refine Submodule.eq_top_of_finrank_eq ?_
    have hinj : Function.Injective ω₂ := fun x y hxy ↦ sub_eq_zero.mp (hnd.1 (x - y) fun z ↦ by
      simpa [map_sub, sub_eq_zero] using LinearMap.congr_fun hxy z)
    rw [LinearMap.finrank_range_of_inj hinj, Subspace.dual_finrank_eq]
  have hdual_surj : Function.Surjective K₀.subtype.dualMap := fun φ ↦ by
    obtain ⟨K₁, hK₁⟩ := K₀.exists_isCompl
    refine ⟨φ.comp (K₀.projectionOnto K₁ hK₁), LinearMap.ext fun k ↦ ?_⟩
    simp [LinearMap.dualMap_apply, Submodule.projectionOnto_apply_left hK₁]
  have hW_eq : LinearMap.range F = Kperp := by
    refine Submodule.eq_of_le_of_finrank_eq hW_le ?_
    have h1 := LinearMap.finrank_range_add_finrank_ker F
    have h2 := LinearMap.finrank_range_add_finrank_ker ((K₀.subtype.dualMap).comp ω₂)
    have hcomp : Function.Surjective ((K₀.subtype.dualMap).comp ω₂) := fun φ ↦ by
      obtain ⟨ψ, hψ⟩ := hdual_surj φ; obtain ⟨v, hv⟩ := hω₂_surj ψ; exact ⟨v, by simp [hv, hψ]⟩
    rw [LinearMap.range_eq_top.mpr hcomp, finrank_top, Subspace.dual_finrank_eq] at h2
    change Module.finrank K (LinearMap.range F) + Module.finrank K K₀ = Module.finrank K V at h1
    change Module.finrank K K₀ + Module.finrank K Kperp = Module.finrank K V at h2; omega
  rw [hW_eq, hKperp]; exact hu

/-- Mod-2 duality step in Braden's proof: if `u ∈ L₊` pairs evenly with every `y ∈ L₊`, then
`u = e₁ + T e₁` for some `e₁ ∈ M`. -/
private theorem exists_add_involution_eq_of_even_pairing {M : Type*} [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M]
    {ω : LinearMap.BilinForm ℤ M} (huni : Function.Bijective ω)
    {T : M →ₗ[ℤ] M} (hT2 : ∀ x, T (T x) = x) (hTω : ∀ x y, ω (T x) (T y) = ω x y)
    {u : M} (hu : T u = u) (heven : ∀ y : M, T y = y → (2 : ℤ) ∣ ω u y) :
    ∃ e₁ : M, e₁ + T e₁ = u := by
  let n := Module.finrank ℤ M
  let b : Module.Basis (Fin n) ℤ M := Module.finBasis ℤ M
  let V := Fin n → ZMod 2
  let π : M →ₗ[ℤ] V :=
    { toFun := fun x i ↦ ((b.repr x i : ℤ) : ZMod 2)
      map_add' := fun x y ↦ funext fun i ↦ by
        change ((b.repr (x + y) i : ℤ) : ZMod 2) =
          ((b.repr x i : ℤ) : ZMod 2) + ((b.repr y i : ℤ) : ZMod 2); simp
      map_smul' := fun r x ↦ funext fun i ↦ by
        change ((b.repr (r • x) i : ℤ) : ZMod 2) = r • _; simp [zsmul_eq_mul] }
  have hπ_surj : Function.Surjective π := fun v ↦ by
    refine ⟨∑ i : Fin n, ((v i).val : ℤ) • b i, funext fun j ↦ ?_⟩
    change ((b.repr (∑ i : Fin n, ((v i).val : ℤ) • b i) j : ℤ) : ZMod 2) = v j
    rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]; simp [Finsupp.single_apply]
  have hπ_zero : ∀ x : M, π x = 0 ↔ ∃ r : M, x = (2 : ℤ) • r := fun x ↦ ⟨fun hx ↦ by
    have hdvd : ∀ i : Fin n, (2 : ℤ) ∣ b.repr x i := fun i ↦
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (congrFun hx i)
    refine ⟨∑ i : Fin n, (b.repr x i / 2) • b i, ?_⟩
    conv_lhs => rw [← b.sum_repr x]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, Int.mul_ediv_cancel' (hdvd i)],
    by
      rintro ⟨r, rfl⟩; funext i
      change ((b.repr ((2 : ℤ) • r) i : ℤ) : ZMod 2) = 0
      simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul,
        Int.cast_ofNat, show (2 : ZMod 2) = 0 by decide, zero_mul]⟩
  let G : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j ↦ ω (b i) (b j)
  let G₂ : Matrix (Fin n) (Fin n) (ZMod 2) := G.map (Int.castRingHom (ZMod 2))
  have hG₂_det : G₂.det ≠ 0 := by
    choose g hg using fun i : Fin n ↦ huni.2 (b.coord i)
    let H : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j ↦ b.repr (g i) j
    have hHG : H * G = 1 := by
      ext i j; simp only [Matrix.mul_apply, H, G, Matrix.of_apply, Matrix.one_apply]
      have h1 : ω (g i) (b j) = if i = j then 1 else 0 := by
        simpa [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
          using LinearMap.congr_fun (hg i) (b j)
      rw [← h1]; conv_rhs => rw [← b.sum_repr (g i)]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact right_ne_zero_of_mul_eq_one <| show (H.map (Int.castRingHom (ZMod 2))).det * G₂.det = 1
      by rw [← Matrix.det_mul, ← Matrix.map_mul, hHG,
        Matrix.map_one (Int.castRingHom (ZMod 2)) (map_zero _) (map_one _), Matrix.det_one]
  let ω₂ : LinearMap.BilinForm (ZMod 2) V := Matrix.toBilin' G₂
  have hω₂_π : ∀ x y : M, ω₂ (π x) (π y) = ((ω x y : ℤ) : ZMod 2) := fun x y ↦ by
    have hxy : ω x y = ∑ i, ∑ j, b.repr x i * (ω (b i) (b j) * b.repr y j) := by
      conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hxy, Matrix.toBilin'_apply']
    simp only [Matrix.mulVec, dotProduct, G₂, G, Matrix.map_apply, Matrix.of_apply, π,
      LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sum, Int.cast_mul, eq_intCast]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
  have hω₂_nd : ω₂.Nondegenerate := by
    rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (Pi.basisFun (ZMod 2) (Fin n))]
    rwa [show LinearMap.BilinForm.toMatrix (Pi.basisFun (ZMod 2) (Fin n)) ω₂ = G₂ by
      ext i j; simp [ω₂]]
  let A : Matrix (Fin n) (Fin n) ℤ := LinearMap.toMatrix b b T
  let T₂ : V →ₗ[ZMod 2] V := Matrix.mulVecLin (A.map (Int.castRingHom (ZMod 2)))
  have hT₂_π : ∀ x : M, T₂ (π x) = π (T x) := fun x ↦ funext fun i ↦ by
    have hcoord : b.repr (T x) i = ∑ j, A i j * b.repr x j := by
      simpa [A, Matrix.mulVec, dotProduct] using
        (congrFun (LinearMap.toMatrix_mulVec_repr b b T x) i).symm
    change ∑ j, ((A i j : ℤ) : ZMod 2) * ((b.repr x j : ℤ) : ZMod 2) =
      ((b.repr (T x) i : ℤ) : ZMod 2)
    rw [hcoord, Int.cast_sum]; exact Finset.sum_congr rfl fun j _ ↦ (Int.cast_mul _ _).symm
  have hT₂_sq : ∀ v : V, T₂ (T₂ v) = v := fun v ↦ by
    obtain ⟨x, rfl⟩ := hπ_surj v; rw [hT₂_π, hT₂_π, hT2]
  have hT₂_ω : ∀ v w : V, ω₂ (T₂ v) (T₂ w) = ω₂ v w := fun v w ↦ by
    obtain ⟨x, rfl⟩ := hπ_surj v; obtain ⟨y, rfl⟩ := hπ_surj w
    rw [hT₂_π, hT₂_π, hω₂_π, hω₂_π, hTω]
  let F : V →ₗ[ZMod 2] V := T₂ + LinearMap.id
  have hF_adj : ∀ v w : V, ω₂ (F v) w = ω₂ v (F w) := fun v w ↦ by
    simp only [F, LinearMap.add_apply, LinearMap.id_apply, map_add]
    rw [show ω₂ (T₂ v) w = ω₂ v (T₂ w) by simpa [hT₂_sq v] using (hT₂_ω (T₂ v) w).symm]
  have hu_range : π u ∈ LinearMap.range F := mem_range_of_orth_ker hω₂_nd hF_adj fun k hk ↦ by
    obtain ⟨y, rfl⟩ := hπ_surj k
    obtain ⟨a, ha⟩ := (hπ_zero (T y + y)).mp (by
      simpa [F, hT₂_π, map_add] using LinearMap.mem_ker.mp hk)
    have ha_pos : T a = a := smul_right_injective M (by norm_num : (2 : ℤ) ≠ 0) (by
      change (2 : ℤ) • T a = (2 : ℤ) • a; rw [← map_smul, ← ha, map_add, hT2, add_comm])
    have hya_neg : T (y - a) = -(y - a) := by rw [map_sub, ha_pos, eq_sub_of_add_eq ha]; module
    have huya : ω u (y - a) = 0 := by
      have h1 : ω u (y - a) = -ω u (y - a) := by
        simpa [hu, hya_neg] using (hTω u (y - a)).symm
      omega
    rw [hω₂_π, show ω u y = ω u a by rw [show y = a + (y - a) by abel, map_add, huya, add_zero]]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (heven a ha_pos)
  obtain ⟨v, hv⟩ := hu_range
  obtain ⟨x, rfl⟩ := hπ_surj v
  obtain ⟨r, hr⟩ := (hπ_zero (u - (T x + x))).mp (by
    rw [map_sub, map_add, ← hT₂_π, show T₂ (π x) + π x = π u from hv, sub_self])
  have hr_pos : T r = r := smul_right_injective M (by norm_num : (2 : ℤ) ≠ 0) (by
    change (2 : ℤ) • T r = (2 : ℤ) • r
    rw [← map_smul, ← hr, map_sub, map_add, hu, hT2, add_comm x (T x)])
  exact ⟨x + r, by rw [map_add, hr_pos, eq_add_of_sub_eq hr]; module⟩

/-- Rank-4 hyperbolic-pair extraction in Case C of Braden's theorem: given primitive `u ∈ L₊`
and `e₁ ∈ M` with `e₁ + T e₁ = u`, produces a `T`-invariant symplectic 4-tuple `(e₁', e₂', f₁, f₂)`
with `T e₁' = e₂'`, `T f₁ = f₂`, `ω f₁ e₁' = 1`, `ω f₂ e₂' = 1`, and all cross pairings `0`. -/
private theorem exists_symplectic_quartet_of_add_involution_eq {M : Type*} [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M]
    {ω : LinearMap.BilinForm ℤ M} (hω : ω.IsAlt) (huni : Function.Bijective ω)
    {T : M →ₗ[ℤ] M} (hT2 : ∀ x, T (T x) = x) (hTω : ∀ x y, ω (T x) (T y) = ω x y)
    {u z e₁ : M} (huz : ω u z = 1) (he₁ : e₁ + T e₁ = u) :
    ∃ e₁' e₂' f₁ f₂ : M,
      T e₁' = e₂' ∧ T e₂' = e₁' ∧ T f₁ = f₂ ∧ T f₂ = f₁ ∧
      ω e₁' e₂' = 0 ∧ ω f₁ f₂ = 0 ∧
      ω f₁ e₁' = 1 ∧ ω f₁ e₂' = 0 ∧ ω f₂ e₁' = 0 ∧ ω f₂ e₂' = 1 := by
  let w₀ : M := e₁ - T e₁
  have hw₀_neg : T w₀ = -w₀ := by simp only [w₀, map_sub, hT2, neg_sub]
  have hnot_even : ∀ y : M, u ≠ (2 : ℤ) • y := fun y hy ↦ by
    have h1 : (1 : ℤ) = 2 * ω y z := by simpa [hy] using huz.symm
    omega
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hnot_even e₁ (by rw [← he₁, (sub_eq_zero.mp h0).symm]; module)
  obtain ⟨d, w, z', hd_ne, hdw, hwz'⟩ := exists_primitive_of_ne_zero huni hw₀_ne
  have hw_neg : T w = -w := smul_right_injective M hd_ne (by
    change d • T w = d • (-w); rw [← map_smul, hdw, hw₀_neg, ← hdw, smul_neg])
  have hd_odd : ¬ (2 : ℤ) ∣ d := by
    rintro ⟨k, rfl⟩
    refine hnot_even (e₁ - k • w) ?_
    have h1 : u + (2 * k) • w = (2 : ℤ) • e₁ := by rw [hdw]; simp only [w₀, ← he₁]; module
    rw [eq_sub_of_add_eq h1]; module
  obtain ⟨k, hk⟩ : ∃ k : ℤ, d = 2 * k + 1 := ⟨d / 2, by omega⟩
  let e₁' : M := e₁ - k • w
  let e₂' : M := T e₁'
  have hTe₁' : T e₁' = e₂' := rfl
  have hTe₂' : T e₂' = e₁' := hT2 e₁'
  have hsum' : e₁' + e₂' = u := by simp only [e₁', e₂', map_sub, map_smul, hw_neg, ← he₁]; module
  have hdiff' : e₁' - e₂' = w := by
    have h1 : e₁' - e₂' = w₀ - (2 * k) • w := by
      simp only [e₁', e₂', w₀, map_sub, map_smul, hw_neg]; module
    rw [h1, ← hdw, hk]; module
  let K : Submodule ℤ M := Submodule.span ℤ ({e₁', e₂'} : Set M)
  have hli : LinearIndependent ℤ ![e₁', e₂'] := by
    rw [LinearIndependent.pair_iff]; intro a b hab
    have hpos : (a + b) • u = 0 := by
      have h1 := congrArg (fun x ↦ x + T x) hab
      simp only [map_add, map_smul, map_zero, add_zero, hTe₁', hTe₂'] at h1
      rw [← hsum', show (a + b) • (e₁' + e₂') = a • e₁' + b • e₂' + (a • e₂' + b • e₁') by module,
        h1]
    have hneg : (a - b) • w = 0 := by
      have h1 := congrArg (fun x ↦ x - T x) hab
      simp only [map_add, map_smul, map_zero, sub_zero, hTe₁', hTe₂'] at h1
      rw [← hdiff', show (a - b) • (e₁' - e₂') = a • e₁' + b • e₂' - (a • e₂' + b • e₁') by module,
        h1]
    have hab1 : a + b = 0 := (smul_eq_zero.mp hpos).resolve_right (fun h0 ↦ by simp [h0] at huz)
    have hab2 : a - b = 0 := (smul_eq_zero.mp hneg).resolve_right (fun h0 ↦ by simp [h0] at hwz')
    omega
  have hsat : ∀ (c : ℤ) (v : M), c ≠ 0 → c • v ∈ K → v ∈ K := fun c v hc hcv ↦ by
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hcv
    have hpos : c • (v + T v) = (a + b) • u := by
      have h1 := congrArg (fun x ↦ x + T x) hab
      simp only [map_add, map_smul, hTe₁', hTe₂'] at h1
      calc c • (v + T v) = c • v + c • T v := by module
        _ = a • e₁' + b • e₂' + (a • e₂' + b • e₁') := h1.symm
        _ = (a + b) • u := by rw [← hsum']; module
    have hneg : c • (v - T v) = (a - b) • w := by
      have h1 := congrArg (fun x ↦ x - T x) hab
      simp only [map_add, map_smul, hTe₁', hTe₂'] at h1
      calc c • (v - T v) = c • v - c • T v := by module
        _ = a • e₁' + b • e₂' - (a • e₂' + b • e₁') := h1.symm
        _ = (a - b) • w := by rw [← hdiff']; module
    let α : ℤ := ω (v + T v) z
    let β : ℤ := ω (v - T v) z'
    have hα : a + b = c * α := by simpa [α, huz, mul_add] using (congrArg (fun x ↦ ω x z) hpos).symm
    have hβ : a - b = c * β := by simpa [β, hwz'] using (congrArg (fun x ↦ ω x z') hneg).symm
    have hv_pos : v + T v = α • u := smul_right_injective M hc (by
      change c • (v + T v) = c • (α • u); rw [hpos, hα, mul_smul])
    have hv_neg : v - T v = β • w := smul_right_injective M hc (by
      change c • (v - T v) = c • (β • w); rw [hneg, hβ, mul_smul])
    have h2v : (2 : ℤ) • v = α • u + β • w := by rw [← hv_pos, ← hv_neg]; module
    have hpar : (α - β) • u = (2 : ℤ) • (v - β • e₁') := by
      have huw : u + w = (2 : ℤ) • e₁' := by rw [← hsum', ← hdiff']; module
      calc (α - β) • u = α • u + β • w - β • (u + w) := by module
        _ = (2 : ℤ) • v - β • ((2 : ℤ) • e₁') := by rw [← h2v, huw]
        _ = (2 : ℤ) • (v - β • e₁') := by module
    let q : ℤ := ω (v - β • e₁') z
    have hαβ : α - β = 2 * q := by simpa [q, huz] using congrArg (fun x ↦ ω x z) hpar
    have hv_eq : v = (β + q) • e₁' + q • e₂' :=
      smul_right_injective M (by norm_num : (2 : ℤ) ≠ 0) (by
        change (2 : ℤ) • v = (2 : ℤ) • ((β + q) • e₁' + q • e₂')
        rw [h2v, show α = β + 2 * q by omega, ← hsum', ← hdiff']; module)
    rw [hv_eq]
    exact Submodule.add_mem K (Submodule.smul_mem K _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem K _ (Submodule.subset_span (by simp)))
  obtain ⟨K', hK'⟩ :=
    (K.exists_isCompl_iff_isTorsionFree_quotient).mpr (K.isTorsionFree_quotient_of_smul_mem hsat)
  let bK : Module.Basis (Fin 2) ℤ K := basisOfPair hli
  let φ : M →ₗ[ℤ] ℤ := (bK.coord 0).comp (K.projectionOnto K' hK')
  have hφ_basis : ∀ i : Fin 2, φ (bK i).1 = if i = 0 then 1 else 0 := fun i ↦ by
    simp only [φ, LinearMap.comp_apply, Submodule.projectionOnto_apply_left hK' (bK i),
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hφ1 : φ e₁' = 1 := by simpa [bK, basisOfPair] using hφ_basis 0
  have hφ2 : φ e₂' = 0 := by simpa [bK, basisOfPair] using hφ_basis 1
  obtain ⟨f₁, hf₁⟩ := huni.2 φ
  have hf₁e₁ : ω f₁ e₁' = 1 := by simpa [hφ1] using LinearMap.congr_fun hf₁ e₁'
  have hf₁e₂ : ω f₁ e₂' = 0 := by simpa [hφ2] using LinearMap.congr_fun hf₁ e₂'
  exact ⟨e₁', e₂', f₁, T f₁, hTe₁', hTe₂', rfl, hT2 f₁,
    bilinform_apply_involution_self hω hT2 hTω e₁',
    bilinform_apply_involution_self hω hT2 hTω f₁, hf₁e₁, hf₁e₂,
    by rw [← hTe₂', hTω, hf₁e₂], by rw [← hTe₁', hTω, hf₁e₁]⟩

/-- Structured index type `Fin p ⊕ Fin q ⊕ (Fin t × Fin 2)` for the Braden decomposition. -/
private abbrev BradenIdx (p q t : ℕ) := Fin p ⊕ Fin q ⊕ (Fin t × Fin 2)

private def bradenIdxSign {p q t : ℕ} : BradenIdx p q t → ℤ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => -1
  | Sum.inr (Sum.inr _) => 1

private def bradenIdxSwap {p q t : ℕ} : BradenIdx p q t → BradenIdx p q t
  | Sum.inl i => Sum.inl i
  | Sum.inr (Sum.inl j) => Sum.inr (Sum.inl j)
  | Sum.inr (Sum.inr (k, b)) => Sum.inr (Sum.inr (k, ⟨1 - b.val, by omega⟩))

private def bradenIdxEquiv {m p q t : ℕ} (h : p + q + 2 * t = m) :
    Fin m ≃ BradenIdx p q t where
  toFun i :=
    if h1 : i.val < p then Sum.inl ⟨i.val, h1⟩
    else if h2 : i.val < p + q then Sum.inr (Sum.inl ⟨i.val - p, by omega⟩)
    else Sum.inr (Sum.inr (⟨(i.val - (p + q)) / 2, by omega⟩, ⟨(i.val - (p + q)) % 2, by omega⟩))
  invFun
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr (Sum.inl j) => ⟨p + j.val, by omega⟩
    | Sum.inr (Sum.inr (k, b)) => ⟨p + q + 2 * k.val + b.val, by omega⟩
  left_inv i := by
    dsimp only
    by_cases h1 : i.val < p
    · simp [h1]
    · by_cases h2 : i.val < p + q
      · simp only [h1, ↓reduceDIte, h2]; ext; dsimp only; omega
      · simp only [h1, ↓reduceDIte, h2]; ext; dsimp only; omega
  right_inv x := by
    rcases x with i | j | ⟨k, b⟩
    · simp [i.isLt]
    · simp [show ¬ p + j.val < p by omega, show p + j.val < p + q by omega]
    · have hk := k.isLt
      have hb := b.isLt
      have h1 : ¬ p + q + 2 * k.val + b.val < p := by omega
      have h2 : ¬ p + q + 2 * k.val + b.val < p + q := by omega
      simp only [h1, ↓reduceDIte, h2, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
      omega

private theorem bradenIdxEquiv_perm {m p q t : ℕ} (h : p + q + 2 * t = m) (i : Fin m) :
    bradenIdxEquiv h (bradenPerm p q t h i) = bradenIdxSwap (bradenIdxEquiv h i) := by
  have hi := i.isLt
  simp only [bradenIdxEquiv, Equiv.coe_fn_mk, bradenPerm_def]
  by_cases h1 : i.val < p + q
  · simp only [h1, ↓reduceDIte]
    by_cases h0 : i.val < p <;> simp [h0, bradenIdxSwap]
  · simp only [h1, ↓reduceDIte]
    have h0 : ¬ i.val < p := by omega
    by_cases h2 : (i.val - (p + q)) % 2 = 0
    · have ha : ¬ i.val + 1 < p := by omega
      have hb : ¬ i.val + 1 < p + q := by omega
      simp only [h2, ↓reduceDIte, ha, hb, h0, bradenIdxSwap, Sum.inr.injEq, Prod.mk.injEq,
        Fin.ext_iff]
      omega
    · have ha : ¬ i.val - 1 < p := by omega
      have hb : ¬ i.val - 1 < p + q := by omega
      simp only [h2, ↓reduceDIte, ha, hb, h0, bradenIdxSwap, Sum.inr.injEq, Prod.mk.injEq,
        Fin.ext_iff]
      omega

private theorem bradenIdxSign_equiv {m p q t : ℕ} (h : p + q + 2 * t = m) (i : Fin m) :
    bradenIdxSign (bradenIdxEquiv h i) = bradenSign p q i := by
  simp only [bradenIdxEquiv, Equiv.coe_fn_mk, bradenSign_def]
  split_ifs <;> rfl

/-- Symplectic pairing condition on a pair of indexed families `(e, f)`. -/
private def IsSympPair {ι M : Type*} [DecidableEq ι] [AddCommGroup M]
    (ω : LinearMap.BilinForm ℤ M) (e f : ι → M) : Prop :=
  ∀ x y, ω (e x) (e y) = 0 ∧ ω (f x) (f y) = 0 ∧ ω (f x) (e y) = if x = y then 1 else 0

/-- Orthogonal direct sum of two symplectic families along `Sum.elim` and an index equivalence. -/
private theorem isSympPair_sum_equiv {ι ι₁ ι₂ M : Type*} [DecidableEq ι] [DecidableEq ι₁]
    [DecidableEq ι₂] [AddCommGroup M] {ω : LinearMap.BilinForm ℤ M} (hω : ω.IsAlt)
    (σ : ι ≃ ι₁ ⊕ ι₂) {e₁ f₁ : ι₁ → M} {e₂ f₂ : ι₂ → M}
    (h1 : IsSympPair ω e₁ f₁) (h2 : IsSympPair ω e₂ f₂)
    (horth : ∀ a b, ω (e₁ a) (e₂ b) = 0 ∧ ω (f₁ a) (e₂ b) = 0 ∧
      ω (e₁ a) (f₂ b) = 0 ∧ ω (f₁ a) (f₂ b) = 0) :
    IsSympPair ω (Sum.elim e₁ e₂ ∘ σ) (Sum.elim f₁ f₂ ∘ σ) := by
  have hrev : ∀ a b : M, ω a b = 0 → ω b a = 0 := fun a b h ↦ by rw [← hω.neg_eq, h, neg_zero]
  intro x y
  have hite : (if x = y then (1 : ℤ) else 0) = if σ x = σ y then 1 else 0 := by
    simp [σ.apply_eq_iff_eq]
  simp only [Function.comp_apply, hite]
  rcases σ x with a | a <;> rcases σ y with b | b
  · simpa using h1 a b
  · simp [(horth a b).1, (horth a b).2.2.2, (horth a b).2.1]
  · simp [hrev _ _ (horth b a).1, hrev _ _ (horth b a).2.2.2, hrev _ _ (horth b a).2.2.1]
  · simpa using h2 a b

/-- Lattice Braden decomposition predicate on `(M, ω, T)` for rank `2 * m`. -/
private def HasBradenDecomp (m : ℕ) (M : Type) [AddCommGroup M]
    (ω : LinearMap.BilinForm ℤ M) (T : M →ₗ[ℤ] M) : Prop :=
  ∃ (p q t : ℕ), p + q + 2 * t = m ∧ ∃ (e f : BradenIdx p q t → M),
    IsSympPair ω e f ∧
    (∀ x, T (e x) = bradenIdxSign x • e (bradenIdxSwap x) ∧
      T (f x) = bradenIdxSign x • f (bradenIdxSwap x))

private def bradenIdxConsP (p q t : ℕ) : BradenIdx (p + 1) q t ≃ Unit ⊕ BradenIdx p q t where
  toFun
    | Sum.inl i => Fin.cases (Sum.inl ()) (fun i' ↦ Sum.inr (Sum.inl i')) i
    | Sum.inr y => Sum.inr (Sum.inr y)
  invFun
    | Sum.inl () => Sum.inl 0 | Sum.inr (Sum.inl i') => Sum.inl i'.succ
    | Sum.inr (Sum.inr y) => Sum.inr y
  left_inv | Sum.inl i => Fin.cases rfl (fun _ ↦ rfl) i | Sum.inr _ => rfl
  right_inv | Sum.inl () => rfl | Sum.inr (Sum.inl _) => rfl | Sum.inr (Sum.inr _) => rfl

private def bradenIdxConsQ (p q t : ℕ) : BradenIdx p (q + 1) t ≃ Unit ⊕ BradenIdx p q t where
  toFun
    | Sum.inl i => Sum.inr (Sum.inl i)
    | Sum.inr (Sum.inl j) => Fin.cases (Sum.inl ()) (fun j' ↦ Sum.inr (Sum.inr (Sum.inl j'))) j
    | Sum.inr (Sum.inr z) => Sum.inr (Sum.inr (Sum.inr z))
  invFun
    | Sum.inl () => Sum.inr (Sum.inl 0) | Sum.inr (Sum.inl i) => Sum.inl i
    | Sum.inr (Sum.inr (Sum.inl j')) => Sum.inr (Sum.inl j'.succ)
    | Sum.inr (Sum.inr (Sum.inr z)) => Sum.inr (Sum.inr z)
  left_inv
    | Sum.inl _ => rfl | Sum.inr (Sum.inl j) => Fin.cases rfl (fun _ ↦ rfl) j
    | Sum.inr (Sum.inr _) => rfl
  right_inv
    | Sum.inl () => rfl | Sum.inr (Sum.inl _) => rfl
    | Sum.inr (Sum.inr (Sum.inl _)) => rfl | Sum.inr (Sum.inr (Sum.inr _)) => rfl

private def bradenIdxConsT (p q t : ℕ) : BradenIdx p q (t + 1) ≃ Fin 2 ⊕ BradenIdx p q t where
  toFun
    | Sum.inl i => Sum.inr (Sum.inl i)
    | Sum.inr (Sum.inl j) => Sum.inr (Sum.inr (Sum.inl j))
    | Sum.inr (Sum.inr (k, b)) =>
        Fin.cases (Sum.inl b) (fun k' ↦ Sum.inr (Sum.inr (Sum.inr (k', b)))) k
  invFun
    | Sum.inl b => Sum.inr (Sum.inr (0, b)) | Sum.inr (Sum.inl i) => Sum.inl i
    | Sum.inr (Sum.inr (Sum.inl j)) => Sum.inr (Sum.inl j)
    | Sum.inr (Sum.inr (Sum.inr (k', b))) => Sum.inr (Sum.inr (k'.succ, b))
  left_inv
    | Sum.inl _ => rfl | Sum.inr (Sum.inl _) => rfl
    | Sum.inr (Sum.inr (k, _)) => Fin.cases rfl (fun _ ↦ rfl) k
  right_inv
    | Sum.inl _ => rfl | Sum.inr (Sum.inl _) => rfl
    | Sum.inr (Sum.inr (Sum.inl _)) => rfl | Sum.inr (Sum.inr (Sum.inr _)) => rfl

/-- Prepends a `T`-eigenspace hyperbolic pair `(u, v)` (`T u = s • u`, `T v = s • v`, `s = ±1`)
to a Braden decomposition of its orthogonal complement. -/
private theorem bradenDecomp_cons_eigen {m : ℕ} {M : Type} [AddCommGroup M]
    {ω : LinearMap.BilinForm ℤ M} (hω : ω.IsAlt) {T : M →ₗ[ℤ] M} {s : ℤ} (hs : s = 1 ∨ s = -1)
    {u v : M} (hTu : T u = s • u) (hTv : T v = s • v) (hvu : ω v u = 1)
    {M' : Submodule ℤ M} (hM' : M' = ω.orthogonal (Submodule.span ℤ ({u, v} : Set M)))
    {T' : M' →ₗ[ℤ] M'} (hT' : ∀ x : M', (T' x).1 = T x.1)
    (hm : 1 ≤ m) (hsub : HasBradenDecomp (m - 1) M' (ω.restrict M') T') :
    HasBradenDecomp m M ω T := by
  subst hM'
  obtain ⟨p', q', t', h', e', f', hpair', hact'⟩ := hsub
  have h1 : IsSympPair ω (fun _ : Unit ↦ u) (fun _ : Unit ↦ v) := fun _ _ ↦
    ⟨hω u, hω v, by simp [hvu]⟩
  have horth : ∀ (_ : Unit) (y : BradenIdx p' q' t'),
      ω u (e' y).1 = 0 ∧ ω v (e' y).1 = 0 ∧ ω u (f' y).1 = 0 ∧ ω v (f' y).1 = 0 := fun _ y ↦
    ⟨(e' y).2 u (Submodule.subset_span (by simp)), (e' y).2 v (Submodule.subset_span (by simp)),
      (f' y).2 u (Submodule.subset_span (by simp)), (f' y).2 v (Submodule.subset_span (by simp))⟩
  have hact_val : ∀ y, T (e' y).1 = bradenIdxSign y • (e' (bradenIdxSwap y)).1 ∧
      T (f' y).1 = bradenIdxSign y • (f' (bradenIdxSwap y)).1 := fun y ↦
    ⟨by rw [← hT', (hact' y).1]; rfl, by rw [← hT', (hact' y).2]; rfl⟩
  rcases hs with rfl | rfl
  · refine ⟨p' + 1, q', t', by omega, _, _,
      isSympPair_sum_equiv hω (bradenIdxConsP p' q' t') h1 hpair' horth, fun x ↦ ?_⟩
    rcases x with i | (j | ⟨k, b⟩)
    · refine Fin.cases ?_ (fun i' ↦ hact_val (Sum.inl i')) i
      simp [bradenIdxConsP, bradenIdxSign, bradenIdxSwap, hTu, hTv]
    · exact hact_val (Sum.inr (Sum.inl j))
    · exact hact_val (Sum.inr (Sum.inr (k, b)))
  · refine ⟨p', q' + 1, t', by omega, _, _,
      isSympPair_sum_equiv hω (bradenIdxConsQ p' q' t') h1 hpair' horth, fun x ↦ ?_⟩
    rcases x with i | (j | ⟨k, b⟩)
    · exact hact_val (Sum.inl i)
    · refine Fin.cases ?_ (fun j' ↦ hact_val (Sum.inr (Sum.inl j'))) j
      simp [bradenIdxConsQ, bradenIdxSign, bradenIdxSwap, hTu, hTv]
    · exact hact_val (Sum.inr (Sum.inr (k, b)))

/-- Prepends a swapped symplectic quartet `(e₁', e₂', f₁, f₂)` to a Braden decomposition of its
rank `2(m - 2)` orthogonal complement. -/
private theorem bradenDecomp_cons_quartet {m : ℕ} {M : Type} [AddCommGroup M]
    {ω : LinearMap.BilinForm ℤ M} (hω : ω.IsAlt) {T : M →ₗ[ℤ] M}
    {e₁' e₂' f₁ f₂ : M} (hTe₁' : T e₁' = e₂') (hTe₂' : T e₂' = e₁')
    (hTf₁ : T f₁ = f₂) (hTf₂ : T f₂ = f₁) (he₁e₂ : ω e₁' e₂' = 0) (hf₁f₂ : ω f₁ f₂ = 0)
    (hf₁e₁ : ω f₁ e₁' = 1) (hf₁e₂ : ω f₁ e₂' = 0) (hf₂e₁ : ω f₂ e₁' = 0) (hf₂e₂ : ω f₂ e₂' = 1)
    {M₂ : Type} [AddCommGroup M₂] (ι : M₂ →ₗ[ℤ] M) (T₂ : M₂ →ₗ[ℤ] M₂)
    (hιT : ∀ x, ι (T₂ x) = T (ι x))
    (hM₂_orth : ∀ x : M₂, ω e₁' (ι x) = 0 ∧ ω f₁ (ι x) = 0 ∧ ω e₂' (ι x) = 0 ∧ ω f₂ (ι x) = 0)
    (hm : 2 ≤ m) (hsub : HasBradenDecomp (m - 2) M₂ (ω.comp ι ι) T₂) :
    HasBradenDecomp m M ω T := by
  obtain ⟨p', q', t', h', e', f', hpair', hact'⟩ := hsub
  have hpair_ι : IsSympPair ω (ι ∘ e') (ι ∘ f') := hpair'
  have hq_pair : IsSympPair ω (fun b : Fin 2 ↦ if b = 0 then e₁' else e₂')
      (fun b : Fin 2 ↦ if b = 0 then f₁ else f₂) := fun b c ↦ by
    have he₂e₁ : ω e₂' e₁' = 0 := by rw [← hω.neg_eq, he₁e₂, neg_zero]
    have hf₂f₁ : ω f₂ f₁ = 0 := by rw [← hω.neg_eq, hf₁f₂, neg_zero]
    fin_cases b <;> fin_cases c <;>
      simp [hω e₁', hω e₂', hω f₁, hω f₂, he₁e₂, he₂e₁, hf₁f₂, hf₂f₁, hf₁e₁, hf₁e₂, hf₂e₁, hf₂e₂]
  have hq_orth : ∀ (b : Fin 2) (y : BradenIdx p' q' t'),
      ω (if b = 0 then e₁' else e₂') (ι (e' y)) = 0 ∧
      ω (if b = 0 then f₁ else f₂) (ι (e' y)) = 0 ∧
      ω (if b = 0 then e₁' else e₂') (ι (f' y)) = 0 ∧
      ω (if b = 0 then f₁ else f₂) (ι (f' y)) = 0 := fun b y ↦ by
    fin_cases b <;> simp [hM₂_orth (e' y), hM₂_orth (f' y)]
  have hact_ι : ∀ y, T (ι (e' y)) = bradenIdxSign y • ι (e' (bradenIdxSwap y)) ∧
      T (ι (f' y)) = bradenIdxSign y • ι (f' (bradenIdxSwap y)) := fun y ↦
    ⟨by rw [← hιT, (hact' y).1, map_smul], by rw [← hιT, (hact' y).2, map_smul]⟩
  refine ⟨p', q', t' + 1, by omega, _, _,
    isSympPair_sum_equiv hω (bradenIdxConsT p' q' t') hq_pair hpair_ι hq_orth, fun x ↦ ?_⟩
  rcases x with i | (j | ⟨k, b⟩)
  · exact hact_ι (Sum.inl i)
  · exact hact_ι (Sum.inr (Sum.inl j))
  · refine Fin.cases ?_ (fun k' ↦ hact_ι (Sum.inr (Sum.inr (k', b)))) k
    fin_cases b <;> simp [bradenIdxConsT, bradenIdxSign, bradenIdxSwap, hTe₁', hTe₂', hTf₁, hTf₂]

/-- Lattice Braden decomposition theorem by strong induction on `m`. -/
private theorem exists_braden_decomp :
    ∀ (m : ℕ) (M : Type) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M],
      Module.finrank ℤ M = 2 * m →
      ∀ (ω : LinearMap.BilinForm ℤ M), ω.IsAlt → Function.Bijective ω →
      ∀ (T : M →ₗ[ℤ] M), (∀ x, T (T x) = x) → (∀ x y, ω (T x) (T y) = ω x y) →
      HasBradenDecomp m M ω T := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro M _ _ _ hrank ω hω huni T hT2 hTω
    by_cases hm : m = 0
    · subst hm
      have hempty : BradenIdx 0 0 0 → False := fun
        | Sum.inl i => i.elim0 | Sum.inr (Sum.inl j) => j.elim0
        | Sum.inr (Sum.inr ⟨k, _⟩) => k.elim0
      exact ⟨0, 0, 0, rfl, fun x ↦ (hempty x).elim, fun x ↦ (hempty x).elim,
        fun x _ ↦ (hempty x).elim, fun x ↦ (hempty x).elim⟩
    have split_eigen : ∀ (s : ℤ) (hs : s = 1 ∨ s = -1) (u v : M),
        T u = s • u → T v = s • v → ω v u = 1 → HasBradenDecomp m M ω T := by
      intro s hs u v hTu hTv hvu
      obtain ⟨hfree', hfin', hrank', halt', huni'⟩ :=
        orthogonal_span_pair_properties hω huni hvu
      set M' := ω.orthogonal (Submodule.span ℤ ({u, v} : Set M))
      have hTM' : ∀ x : M', T x.1 ∈ M' := fun x w hw ↦ by
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hw
        have hTw : T (a • u + b • v) = s • (a • u + b • v) := by
          simp only [map_add, map_smul, hTu, hTv]; module
        have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
        have h1 : ω (a • u + b • v) (T x.1) = s * ω (a • u + b • v) x.1 := by
          calc ω (a • u + b • v) (T x.1) = s * (s * ω (a • u + b • v) (T x.1)) := by
                rw [← mul_assoc, hs2, one_mul]
            _ = s * ω (T (a • u + b • v)) (T x.1) := by
                rw [hTw, map_smul, LinearMap.smul_apply, smul_eq_mul]
            _ = s * ω (a • u + b • v) x.1 := by rw [hTω]
        rw [h1, x.2 _ hw, mul_zero]
      let T' : M' →ₗ[ℤ] M' := (T.comp M'.subtype).codRestrict M' hTM'
      exact bradenDecomp_cons_eigen hω hs hTu hTv hvu rfl (fun _ ↦ rfl) (by omega) <|
        ih (m - 1) (by omega) M' (by omega) (ω.restrict M') halt' huni' T'
          (fun x ↦ Subtype.ext (hT2 x.1)) (fun x y ↦ hTω x.1 y.1)
    by_cases hA : ∃ u v : M, T u = u ∧ T v = v ∧ ω v u = 1
    · rcases hA with ⟨u, v, hTu, hTv, hvu⟩
      exact split_eigen 1 (Or.inl rfl) u v (by simpa using hTu) (by simpa using hTv) hvu
    by_cases hB : ∃ u v : M, T u = -u ∧ T v = -v ∧ ω v u = 1
    · rcases hB with ⟨u, v, hTu, hTv, hvu⟩
      exact split_eigen (-1) (Or.inr rfl) u v (by simpa using hTu) (by simpa using hTv) hvu
    have hu₀_ex : ∃ u₀ : M, T u₀ = u₀ ∧ u₀ ≠ 0 := by
      by_contra! hzero
      have hneg_all : ∀ x : M, T x = -x := fun x ↦ eq_neg_of_add_eq_zero_right <| by
        by_contra hne; exact hne (hzero (x + T x) (by simp [hT2, add_comm]))
      have hnt : Nontrivial M := Module.nontrivial_of_finrank_pos (R := ℤ) (by omega)
      obtain ⟨x₀, hx₀⟩ := exists_ne (0 : M)
      obtain ⟨_, u, z, _, _, huz⟩ := exists_primitive_of_ne_zero huni hx₀
      exact hB ⟨u, -z, hneg_all u, hneg_all (-z), by
        rw [map_neg, LinearMap.neg_apply, ← hω.neg_eq, neg_neg, huz]⟩
    obtain ⟨u₀, hTu₀, hu₀_ne⟩ := hu₀_ex
    obtain ⟨d, u, z, hd_ne, hdu, huz⟩ := exists_primitive_of_ne_zero huni hu₀_ne
    have hTu : T u = u := smul_right_injective M hd_ne (by
      change d • T u = d • u; rw [← map_smul, hdu, hTu₀])
    have heven : ∀ y : M, T y = y → (2 : ℤ) ∣ ω u y := fun y hTy ↦ by
      by_contra hodd
      let k : ℤ := ω u y / 2; have hk : ω u y = 2 * k + 1 := by omega
      let v : M := -(y - k • (z + T z))
      have hTv : T v = v := by
        simp only [v, map_neg, map_sub, map_smul, map_add, hTy, hT2, add_comm z (T z)]
      have huzTz : ω u (z + T z) = 2 := by
        rw [map_add, show ω u (T z) = ω u z by conv_lhs => rw [← hTu]; exact hTω u z, huz]
        norm_num
      have hvu : ω v u = 1 := by
        rw [← hω.neg_eq, show ω u v = -1 by
          simp only [v, map_neg, map_sub, map_smul, smul_eq_mul, huzTz, hk]; ring, neg_neg]
      exact hA ⟨u, v, hTu, hTv, hvu⟩
    obtain ⟨e₁, he₁⟩ := exists_add_involution_eq_of_even_pairing huni hT2 hTω hTu heven
    obtain ⟨e₁', e₂', f₁, f₂, hTe₁', hTe₂', hTf₁, hTf₂, he₁e₂, hf₁f₂,
      hf₁e₁, hf₁e₂, hf₂e₁, hf₂e₂⟩ :=
      exists_symplectic_quartet_of_add_involution_eq hω huni hT2 hTω huz he₁
    obtain ⟨hfree1, hfin1, hrank1, halt1, huni1⟩ := orthogonal_span_pair_properties hω huni hf₁e₁
    set M₁ := ω.orthogonal (Submodule.span ℤ ({e₁', f₁} : Set M))
    have he₂_M₁ : e₂' ∈ M₁ := fun w hw ↦ by
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hw; simp [he₁e₂, hf₁e₂]
    have hf₂_M₁ : f₂ ∈ M₁ := fun w hw ↦ by
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hw
      simp [show ω e₁' f₂ = 0 by rw [← hω.neg_eq, hf₂e₁, neg_zero], hf₁f₂]
    obtain ⟨hfree2, hfin2, hrank2, halt2, huni2⟩ := orthogonal_span_pair_properties halt1 huni1
      (show (ω.restrict M₁) ⟨f₂, hf₂_M₁⟩ ⟨e₂', he₂_M₁⟩ = 1 from hf₂e₂)
    set M₂ := (ω.restrict M₁).orthogonal
      (Submodule.span ℤ ({(⟨e₂', he₂_M₁⟩ : M₁), ⟨f₂, hf₂_M₁⟩} : Set M₁))
    have hM₂_orth : ∀ x : M₂,
        ω e₁' x.1.1 = 0 ∧ ω f₁ x.1.1 = 0 ∧ ω e₂' x.1.1 = 0 ∧ ω f₂ x.1.1 = 0 := fun x ↦
      ⟨x.1.2 e₁' (Submodule.subset_span (by simp)), x.1.2 f₁ (Submodule.subset_span (by simp)),
        x.2 ⟨e₂', he₂_M₁⟩ (Submodule.subset_span (by simp)),
        x.2 ⟨f₂, hf₂_M₁⟩ (Submodule.subset_span (by simp))⟩
    have hTM₂_1 : ∀ x : M₂, T x.1.1 ∈ M₁ := fun x w hw ↦ by
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hw
      rw [show ω (a • e₁' + b • f₁) (T x.1.1) = ω (T (a • e₁' + b • f₁)) x.1.1 by
        simpa [hT2] using (hTω (a • e₁' + b • f₁) (T x.1.1)).symm, map_add, map_smul, map_smul,
        hTe₁', hTf₁]
      simp [(hM₂_orth x).2.2.1, (hM₂_orth x).2.2.2]
    have hTM₂_2 : ∀ x : M₂, (⟨T x.1.1, hTM₂_1 x⟩ : M₁) ∈ M₂ := fun x w hw ↦ by
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hw
      change ω (a • e₂' + b • f₂) (T x.1.1) = 0
      rw [show ω (a • e₂' + b • f₂) (T x.1.1) = ω (T (a • e₂' + b • f₂)) x.1.1 by
        simpa [hT2] using (hTω (a • e₂' + b • f₂) (T x.1.1)).symm, map_add, map_smul, map_smul,
        hTe₂', hTf₂]
      simp [(hM₂_orth x).1, (hM₂_orth x).2.1]
    let T₂ : M₂ →ₗ[ℤ] M₂ :=
      { toFun := fun x ↦ ⟨⟨T x.1.1, hTM₂_1 x⟩, hTM₂_2 x⟩
        map_add' := fun x y ↦ Subtype.ext (Subtype.ext (map_add T x.1.1 y.1.1))
        map_smul' := fun r x ↦ Subtype.ext (Subtype.ext (map_smul T r x.1.1)) }
    exact bradenDecomp_cons_quartet hω hTe₁' hTe₂' hTf₁ hTf₂ he₁e₂ hf₁f₂ hf₁e₁ hf₁e₂ hf₂e₁ hf₂e₂
      (M₁.subtype.comp M₂.subtype) T₂ (fun _ ↦ rfl) hM₂_orth (by omega) <|
      ih (m - 2) (by omega) M₂ (by omega) ((ω.restrict M₁).restrict M₂) halt2 huni2 T₂
        (fun x ↦ Subtype.ext (Subtype.ext (hT2 x.1.1))) (fun x y ↦ hTω x.1.1 y.1.1)

end LatticeHelpers

/-! ### Braden's normal form theorem in `Sp(2m, ℤ)` -/

section BradenTheorem

/-- **Braden's normal form theorem**: every integral symplectic involution `S ∈ Sp(2m, ℤ)`
(`S ^ 2 = 1`) is conjugate in `Sp(2m, ℤ)` to `bradenSymplecticNormal p q t h` for some
`p, q, t : ℕ` with `p + q + 2 * t = m`. -/
theorem exists_isConj_bradenSymplecticNormal {m : ℕ}
    (S : GLSymplecticFin m ℤ) (hS : S ^ 2 = 1) :
    ∃ (p q t : ℕ) (h : p + q + 2 * t = m),
      IsConj S (bradenSymplecticNormal p q t h) := by
  let M := Fin (m + m) → ℤ
  let Sm : Matrix (Fin (m + m)) (Fin (m + m)) ℤ :=
    ((S : GL (Fin (m + m)) ℤ) : Matrix (Fin (m + m)) (Fin (m + m)) ℤ)
  let ω : LinearMap.BilinForm ℤ M := Matrix.toBilin' (JFin m ℤ)
  have hω_eval : ∀ x y : M, ω x y = x ⬝ᵥ (JFin m ℤ *ᵥ y) := Matrix.toBilin'_apply' (JFin m ℤ)
  have hω : ω.IsAlt := fun x ↦ by rw [hω_eval]; exact dotProduct_JFin_mulVec_self x
  have huni : Function.Bijective ω := by
    let inv : (M →ₗ[ℤ] ℤ) → M := fun φ ↦ (fun i ↦ φ (Pi.single i 1)) ᵥ* (-JFin m ℤ)
    refine Function.bijective_iff_has_inverse.mpr
      ⟨inv, fun x ↦ ?_, fun φ ↦ LinearMap.ext fun y ↦ ?_⟩
    · have h1 : (fun i ↦ ω x (Pi.single i 1)) = x ᵥ* JFin m ℤ := funext fun i ↦ by
        rw [hω_eval, Matrix.dotProduct_mulVec, dotProduct_single, mul_one]
      simp only [inv, h1, Matrix.vecMul_vecMul, Matrix.mul_neg, JFin_mul_self, neg_neg,
        Matrix.vecMul_one]
    · rw [hω_eval, Matrix.dotProduct_mulVec]
      simp only [inv, Matrix.vecMul_vecMul, Matrix.neg_mul, JFin_mul_self, neg_neg,
        Matrix.vecMul_one]
      have hy : y = ∑ i, y i • Pi.single i (1 : ℤ) := funext fun j ↦ by
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hy, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  let T : M →ₗ[ℤ] M := Matrix.mulVecLin Sm
  have hSm2 : Sm * Sm = 1 := by
    simpa [Sm, sq] using congrArg (fun g : GLSymplecticFin m ℤ ↦
      ((g : GL (Fin (m + m)) ℤ) : Matrix (Fin (m + m)) (Fin (m + m)) ℤ)) hS
  have hT2 : ∀ x : M, T (T x) = x := fun x ↦ by
    change Sm *ᵥ (Sm *ᵥ x) = x; rw [Matrix.mulVec_mulVec, hSm2, Matrix.one_mulVec]
  have hTω : ∀ x y : M, ω (T x) (T y) = ω x y := fun x y ↦ by
    have hmem : Smᵀ * JFin m ℤ * Sm = JFin m ℤ := GLSymplecticFin.mem_iff'.mp S.2
    rw [hω_eval, hω_eval]
    change (Sm *ᵥ x) ⬝ᵥ (JFin m ℤ *ᵥ (Sm *ᵥ y)) = x ⬝ᵥ (JFin m ℤ *ᵥ y)
    rw [← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, hmem,
      ← Matrix.dotProduct_mulVec]
  obtain ⟨p, q, t, h, e₀, f₀, hpair₀, hact₀⟩ :=
    exists_braden_decomp m M (by rw [Module.finrank_fin_fun]; omega) ω hω huni T hT2 hTω
  let e : Fin m → M := e₀ ∘ bradenIdxEquiv h
  let f : Fin m → M := f₀ ∘ bradenIdxEquiv h
  have hpair : ∀ i j : Fin m,
      ω (e i) (e j) = 0 ∧ ω (f i) (f j) = 0 ∧ ω (f i) (e j) = if i = j then 1 else 0 := fun i j ↦ by
    simpa [e, f, Equiv.apply_eq_iff_eq] using hpair₀ (bradenIdxEquiv h i) (bradenIdxEquiv h j)
  have hact : ∀ j : Fin m,
      T (e j) = bradenSign p q j • e (bradenPerm p q t h j) ∧
        T (f j) = bradenSign p q j • f (bradenPerm p q t h j) := fun j ↦ by
    simpa [e, f, bradenIdxEquiv_perm, bradenIdxSign_equiv] using hact₀ (bradenIdxEquiv h j)
  let v : Fin (m + m) → M := Sum.elim e f ∘ finSumFinEquiv.symm
  let P : Matrix (Fin (m + m)) (Fin (m + m)) ℤ := Matrix.of fun r c ↦ v c r
  have hP_symp : Pᵀ * JFin m ℤ * P = JFin m ℤ := by
    ext c d
    have hcd : (Pᵀ * JFin m ℤ * P) c d = ω (v c) (v d) := by
      rw [hω_eval]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply, Matrix.mulVec,
        dotProduct]
      simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hcd, JFin_eq_submatrix, Matrix.submatrix_apply]; simp only [v, Function.comp_apply]
    rcases finSumFinEquiv.symm c with i | i <;> rcases finSumFinEquiv.symm d with j | j
    · simp [(hpair i j).1, Matrix.J]
    · simp [show ω (e i) (f j) = -(if j = i then (1 : ℤ) else 0) by
        rw [← hω.neg_eq, (hpair j i).2.2], Matrix.J, Matrix.one_apply, eq_comm]
    · simp [(hpair i j).2.2, Matrix.J, Matrix.one_apply]
    · simp [(hpair i j).2.1, Matrix.J]
  have hP_left : (-JFin m ℤ * Pᵀ * JFin m ℤ) * P = 1 := by
    calc (-JFin m ℤ * Pᵀ * JFin m ℤ) * P = -JFin m ℤ * (Pᵀ * JFin m ℤ * P) := by
          simp [Matrix.mul_assoc]
      _ = 1 := by rw [hP_symp, Matrix.neg_mul, JFin_mul_self, neg_neg]
  let Pg : GLSymplecticFin m ℤ :=
    ⟨⟨P, -JFin m ℤ * Pᵀ * JFin m ℤ, mul_eq_one_comm.mp hP_left, hP_left⟩,
      GLSymplecticFin.mem_iff'.mpr hP_symp⟩
  have hSP : S * Pg = Pg * bradenSymplecticNormal p q t h := by
    refine Subtype.ext (Units.ext (Matrix.ext fun r c ↦ ?_))
    have hR : (P * (((bradenSymplecticNormal p q t h : GLSymplecticFin m ℤ) :
        GL (Fin (m + m)) ℤ) : Matrix (Fin (m + m)) (Fin (m + m)) ℤ)) r c = (T (v c)) r := by
      rw [coe_bradenSymplecticNormal, Matrix.mul_apply, ← finSumFinEquiv.sum_comp]
      simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, P, Matrix.of_apply, v,
        Function.comp_apply, Fintype.sum_sum_type]
      have hperm_iff : ∀ j k : Fin m, j = bradenPerm p q t h k ↔ k = bradenPerm p q t h j :=
        fun j k ↦ ⟨fun hk ↦ by rw [hk, bradenPerm_involutive],
          fun hk ↦ by rw [hk, bradenPerm_involutive]⟩
      rcases finSumFinEquiv.symm c with j | j
      · simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
          mul_zero, Finset.sum_const_zero, add_zero, Sum.elim_inl, bradenBlock_apply,
          hperm_iff j, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          bradenSign_bradenPerm]
        have hact_e := congrFun (hact j).1 r
        rw [Pi.smul_apply, smul_eq_mul] at hact_e; rw [hact_e, mul_comm]
      · simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
          mul_zero, Finset.sum_const_zero, zero_add, Sum.elim_inr, bradenBlock_apply,
          hperm_iff j, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          bradenSign_bradenPerm]
        have hact_f := congrFun (hact j).2 r
        rw [Pi.smul_apply, smul_eq_mul] at hact_f; rw [hact_f, mul_comm]
    exact hR.symm
  exact ⟨p, q, t, h, isConj_iff.mpr ⟨Pg⁻¹, by rw [inv_inv, mul_assoc, hSP, inv_mul_cancel_left]⟩⟩

end BradenTheorem

/-! ### Modulo-2 corollaries and witnesses -/

section ModTwoAndWitnesses

/-- Any Braden normal form with `t = 0` reduces to the identity matrix in `Sp(2m, 𝔽₂)`. -/
theorem map_zmod_two_bradenSymplecticNormal_eq_one_of_t_eq_zero {m p q : ℕ}
    (h : p + q + 2 * 0 = m) :
    GLSymplecticFin.map m ℤ (Int.castRingHom (ZMod 2))
      (bradenSymplecticNormal p q 0 h) = 1 := by
  refine Subtype.ext (Units.ext (Matrix.ext fun r s ↦ ?_))
  rw [coe_map_matrix, Matrix.map_apply, coe_bradenSymplecticNormal, Matrix.submatrix_apply]
  simp only [Subgroup.coe_one, Units.val_one, Matrix.one_apply, eq_intCast]
  rcases h1 : finSumFinEquiv.symm r with i | i <;>
    rcases h2 : finSumFinEquiv.symm s with j | j <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, bradenBlock_apply, bradenPerm_zero,
      Int.cast_zero]
  · have hiff : j = i ↔ r = s := by
      rw [← finSumFinEquiv.symm.injective.eq_iff, h1, h2, Sum.inl.injEq, eq_comm]
    by_cases hji : j = i <;> simp [hji, hiff.mp, mt hiff.mpr]
  · simp [show r ≠ s from fun hrs ↦ Sum.inl_ne_inr (h1.symm.trans (hrs ▸ h2))]
  · simp [show r ≠ s from fun hrs ↦ Sum.inr_ne_inl (h1.symm.trans (hrs ▸ h2))]
  · have hiff : j = i ↔ r = s := by
      rw [← finSumFinEquiv.symm.injective.eq_iff, h1, h2, Sum.inr.injEq, eq_comm]
    by_cases hji : j = i <;> simp [hji, hiff.mp, mt hiff.mpr]

/-- For `m = 3`, the modulo-2 reduction of any integral symplectic involution in `Sp(6, ℤ)` is
either the identity or conjugate in `Sp(6, 𝔽₂)` to the reduction of
`bradenSymplecticNormal 1 0 1 rfl`. -/
theorem exists_eq_one_or_isConj_map_bradenSymplecticNormal_three
    (S : GLSymplecticFin 3 ℤ) (hS : S ^ 2 = 1) :
    GLSymplecticFin.map 3 ℤ (Int.castRingHom (ZMod 2)) S = 1 ∨
      IsConj (GLSymplecticFin.map 3 ℤ (Int.castRingHom (ZMod 2)) S)
        (GLSymplecticFin.map 3 ℤ (Int.castRingHom (ZMod 2))
          (bradenSymplecticNormal 1 0 1 rfl)) := by
  obtain ⟨p, q, t, h, hconj⟩ := exists_isConj_bradenSymplecticNormal S hS
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  have hconj2 : IsConj (GLSymplecticFin.map 3 ℤ (Int.castRingHom (ZMod 2)) S)
      (GLSymplecticFin.map 3 ℤ (Int.castRingHom (ZMod 2)) (bradenSymplecticNormal p q t h)) :=
    isConj_iff.mpr ⟨GLSymplecticFin.map 3 ℤ (Int.castRingHom (ZMod 2)) c, by
      rw [← map_inv, ← map_mul, ← map_mul, hc]⟩
  rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
  · left; rw [map_zmod_two_bradenSymplecticNormal_eq_one_of_t_eq_zero h] at hconj2
    exact isConj_one_right.mp hconj2.symm
  · right
    have hpq : p + q = 1 := by omega
    have heq :
        GLSymplecticFin.map 3 ℤ (Int.castRingHom (ZMod 2)) (bradenSymplecticNormal p q 1 h) =
          GLSymplecticFin.map 3 ℤ (Int.castRingHom (ZMod 2))
            (bradenSymplecticNormal 1 0 1 rfl) := by
      refine Subtype.ext (Units.ext (Matrix.ext fun r s ↦ ?_))
      rw [coe_map_matrix, coe_map_matrix, Matrix.map_apply, Matrix.map_apply,
        coe_bradenSymplecticNormal, coe_bradenSymplecticNormal, Matrix.submatrix_apply,
        Matrix.submatrix_apply]
      have hperm : ∀ i : Fin 3, bradenPerm p q 1 h i = bradenPerm 1 0 1 rfl i := fun i ↦ by
        simp only [bradenPerm_def, hpq]
      rcases finSumFinEquiv.symm r with i | i <;> rcases finSumFinEquiv.symm s with j | j <;>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, bradenBlock_apply, hperm, eq_intCast]
      · split_ifs <;> simp
      · split_ifs <;> simp
    rwa [heq] at hconj2

/-- The standard symplectic form `JFin 1 ℤ` viewed as an element of `Sp(2, ℤ)` does not satisfy
`S ^ 2 = 1`, witnessing sharpness of the involution hypothesis in Braden's theorem. -/
theorem symJFin_one_sq_ne_one :
    (symplecticGroupMulEquivGLSymplecticFin ℤ 1 (SymplecticGroup.symJ (Fin 1) ℤ)) ^ 2 ≠ 1 := by
  intro hsq
  have h00 := congrArg (fun g : GLSymplecticFin 1 ℤ ↦
    (((g : GL (Fin (1 + 1)) ℤ) : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℤ) 0 0)) hsq
  have hJ :
      (((symplecticGroupMulEquivGLSymplecticFin ℤ 1 (SymplecticGroup.symJ (Fin 1) ℤ) :
          GLSymplecticFin 1 ℤ) : GL (Fin (1 + 1)) ℤ) :
          Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℤ) = JFin 1 ℤ := by
    ext r s; rw [coe_symplecticGroupMulEquivGLSymplecticFin_apply, JFin_eq_submatrix]; rfl
  rw [sq, Subgroup.coe_mul, Units.val_mul, hJ, JFin_mul_self] at h00
  simp at h00

/-- The standard symplectic matrix `JFin 1 ℤ ∈ Sp(2, ℤ)` is not conjugate to any Braden normal
form `bradenSymplecticNormal p q t h`. -/
theorem not_isConj_symJFin_one_bradenSymplecticNormal (p q t : ℕ) (h : p + q + 2 * t = 1) :
    ¬ IsConj (symplecticGroupMulEquivGLSymplecticFin ℤ 1 (SymplecticGroup.symJ (Fin 1) ℤ))
        (bradenSymplecticNormal p q t h) := by
  intro hconj
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  have hsq : IsConj
      ((symplecticGroupMulEquivGLSymplecticFin ℤ 1 (SymplecticGroup.symJ (Fin 1) ℤ)) ^ 2)
      ((bradenSymplecticNormal p q t h) ^ 2) := isConj_iff.mpr ⟨c, by rw [← conj_pow, hc]⟩
  rw [bradenSymplecticNormal_sq] at hsq
  exact symJFin_one_sq_ne_one (isConj_one_right.mp hsq.symm)

/-- At `m = 3`, the modulo-2 reduction of `bradenSymplecticNormal 1 0 1 rfl` is nontrivial in
`Sp(6, 𝔽₂)`. -/
theorem map_zmod_two_bradenSymplecticNormal_three_ne_one :
    GLSymplecticFin.map 3 ℤ (Int.castRingHom (ZMod 2))
      (bradenSymplecticNormal 1 0 1 rfl) ≠ 1 := by
  intro h1
  let r : Fin (3 + 3) := finSumFinEquiv (Sum.inl (1 : Fin 3))
  let s : Fin (3 + 3) := finSumFinEquiv (Sum.inl (2 : Fin 3))
  have hrs := congrArg (fun g : GLSymplecticFin 3 (ZMod 2) ↦
    (((g : GL (Fin (3 + 3)) (ZMod 2)) : Matrix (Fin (3 + 3)) (Fin (3 + 3)) (ZMod 2)) r s)) h1
  rw [coe_map_matrix, Matrix.map_apply, coe_bradenSymplecticNormal, Matrix.submatrix_apply,
    finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
    bradenBlock_apply, show bradenPerm 1 0 1 rfl (1 : Fin 3) = (2 : Fin 3) by simp [bradenPerm_def],
    show bradenSign 1 0 (1 : Fin 3) = 1 by simp [bradenSign_def]] at hrs
  have hne : r ≠ s := finSumFinEquiv.injective.ne (Sum.inl_injective.ne (by decide))
  simp [Matrix.one_apply_ne hne] at hrs

end ModTwoAndWitnesses

end TauCeti.GLSymplecticFin
