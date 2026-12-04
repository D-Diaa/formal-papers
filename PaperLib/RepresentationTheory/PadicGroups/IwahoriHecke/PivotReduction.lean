module

public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.Defs
public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
public import Mathlib.LinearAlgebra.Matrix.Transvection

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Constructive Iwahori Gauss–Bruhat Elimination and Double-Coset Surjectivity

This module develops constructive Gauss–Bruhat pivot elimination in `GL_n(F)` over any discretely
valued field `F` with discrete valuation ring `𝒪[F]`, proving surjectivity of the Bruhat–Iwahori
double-coset cover together with the integral Bruhat, Iwahori–Iwasawa, Iwasawa, and Cartan
decompositions:

1. **Elementary Iwahori generators**: `PadicGroups.pivotTransvection`, `PadicGroups.pivotRowScale`,
   `PadicGroups.pivotDiagGL_mem_iwahoriSubgroup`, `PadicGroups.pivotPerm_mem_integralGLSubgroup`.
2. **Global-minimum-valuation pivot reduction**: fixed-size `Fin n × Fin n` constructive row and
   column elimination over `𝒪[F]` by shears in `PadicGroups.iwahoriSubgroup F n`.
3. **Bruhat–Iwahori, Iwasawa, and Cartan decompositions**: `PadicGroups.iwahoriGaussDoubleCoset`,
   `PadicGroups.exists_iwahori_bruhat_decomposition`, `PadicGroups.exists_iwahori_bruhat_integral`,
   `PadicGroups.iwahori_iwasawa_bruhat_decomposition`, `PadicGroups.iwahori_iwasawa_decomposition`,
   and `PadicGroups.iwahori_cartan_decomposition`.

## References

* N. Iwahori and H. Matsumoto (1965), Publ. Math. IHES 25, 5–48, F. Bruhat and J. Tits (1972),
  Publ. Math. IHES 41, 5–251, and D. Bump (1997), §§4.6–4.7.
-/

@[expose] public section

namespace PadicGroups

open ValuativeRel IsLocalRing

/-! ### 1. Elementary Transvections, Diagonal Scalings, and Integral Permutations -/

section ElementaryGenerators

/-- Elementary transvection `1 + c E_{ij}` in `GL_n(F)` for distinct indices `i ≠ j`. -/
noncomputable def pivotTransvection {F : Type*} [Field F] {n : ℕ}
    (i j : Fin n) (hij : i ≠ j) (c : F) : Matrix.GeneralLinearGroup (Fin n) F :=
  Matrix.GeneralLinearGroup.transvection i j hij c

@[simp]
theorem pivotTransvection_val {F : Type*} [Field F] {n : ℕ}
    (i j : Fin n) (hij : i ≠ j) (c : F) :
    (pivotTransvection i j hij c : Matrix (Fin n) (Fin n) F) = Matrix.transvection i j c :=
  rfl

@[simp]
theorem pivotTransvection_zero {F : Type*} [Field F] {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    pivotTransvection i j hij (0 : F) = 1 :=
  Units.ext (Matrix.transvection_zero i j)

theorem pivotTransvection_mul_same {F : Type*} [Field F] {n : ℕ}
    (i j : Fin n) (hij : i ≠ j) (c d : F) :
    pivotTransvection i j hij c * pivotTransvection i j hij d =
      pivotTransvection i j hij (c + d) :=
  Units.ext (Matrix.transvection_mul_transvection_same i j hij c d)

@[simp]
theorem pivotTransvection_inv {F : Type*} [Field F] {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : F) :
    (pivotTransvection i j hij c)⁻¹ = pivotTransvection i j hij (-c) :=
  Units.ext rfl

@[simp]
theorem pivotTransvection_mul_left_same {F : Type*} [Field F] {n : ℕ}
    (i j : Fin n) (hij : i ≠ j) (c : F) (g : Matrix.GeneralLinearGroup (Fin n) F) (b : Fin n) :
    ((pivotTransvection i j hij c * g : Matrix.GeneralLinearGroup (Fin n) F) :
      Matrix (Fin n) (Fin n) F) i b = g.1 i b + c * g.1 j b := by
  rw [Units.val_mul, pivotTransvection_val, Matrix.transvection_mul_apply_same]

@[simp]
theorem pivotTransvection_mul_left_of_ne {F : Type*} [Field F] {n : ℕ}
    (i j : Fin n) (hij : i ≠ j) (c : F) (g : Matrix.GeneralLinearGroup (Fin n) F)
    {a : Fin n} (ha : a ≠ i) (b : Fin n) :
    ((pivotTransvection i j hij c * g : Matrix.GeneralLinearGroup (Fin n) F) :
      Matrix (Fin n) (Fin n) F) a b = g.1 a b := by
  rw [Units.val_mul, pivotTransvection_val, Matrix.transvection_mul_apply_of_ne i j a b ha]

@[simp]
theorem pivotTransvection_mul_right_same {F : Type*} [Field F] {n : ℕ}
    (i j : Fin n) (hij : i ≠ j) (c : F) (g : Matrix.GeneralLinearGroup (Fin n) F) (a : Fin n) :
    ((g * pivotTransvection i j hij c : Matrix.GeneralLinearGroup (Fin n) F) :
      Matrix (Fin n) (Fin n) F) a j = g.1 a j + c * g.1 a i := by
  rw [Units.val_mul, pivotTransvection_val, Matrix.mul_transvection_apply_same]

@[simp]
theorem pivotTransvection_mul_right_of_ne {F : Type*} [Field F] {n : ℕ}
    (i j : Fin n) (hij : i ≠ j) (c : F) (g : Matrix.GeneralLinearGroup (Fin n) F)
    (a : Fin n) {b : Fin n} (hb : b ≠ j) :
    ((g * pivotTransvection i j hij c : Matrix.GeneralLinearGroup (Fin n) F) :
      Matrix (Fin n) (Fin n) F) a b = g.1 a b := by
  rw [Units.val_mul, pivotTransvection_val, Matrix.mul_transvection_apply_of_ne i j a b hb]

/-- Strictly upper-triangular transvections (`i < j`) lie in the Borel subgroup `B_n(F)`. -/
theorem pivotTransvection_mem_upperTriangularGroup {F : Type*} [Field F] {n : ℕ}
    {i j : Fin n} (hij : i < j) (c : F) :
    pivotTransvection i j (ne_of_lt hij) c ∈ TauCeti.upperTriangularGroup (Fin n) F := by
  rw [TauCeti.UpperTriangularGroup.mem_iff]
  intro a b hba
  have hab : a ≠ b := ne_of_gt hba
  have h1 : (1 : Matrix (Fin n) (Fin n) F) a b = 0 := Matrix.one_apply_ne hab
  have hne : ¬ (i = a ∧ j = b) := fun ⟨ha, hb⟩ ↦ lt_asymm hij (ha.symm ▸ hb.symm ▸ hba)
  have h2 : Matrix.single i j c a b = 0 := by
    rw [Matrix.single]
    simp only [Matrix.of_apply, hne, ↓reduceIte]
  rw [pivotTransvection_val, Matrix.transvection, Matrix.add_apply, h1, h2, add_zero]

/-- Single-row unit scaling matrix `diag(1, ..., u, ..., 1)` in `GL_n(F)` at row `i`. -/
noncomputable def pivotRowScale {F : Type*} [Field F] {n : ℕ}
    (i : Fin n) (u : Fˣ) : Matrix.GeneralLinearGroup (Fin n) F :=
  TauCeti.diagGL (Pi.mulSingle i u)

@[simp]
theorem pivotRowScale_val {F : Type*} [Field F] {n : ℕ} (i : Fin n) (u : Fˣ) :
    (pivotRowScale i u : Matrix (Fin n) (Fin n) F) =
      Matrix.diagonal (fun a ↦ ((Pi.mulSingle (M := fun _ : Fin n ↦ Fˣ) i u a : Fˣ) : F)) := by
  rw [pivotRowScale, TauCeti.diagGL_coe]

@[simp]
theorem pivotRowScale_one {F : Type*} [Field F] {n : ℕ} (i : Fin n) :
    pivotRowScale i (1 : Fˣ) = 1 := by
  rw [pivotRowScale, Pi.mulSingle_one, map_one]

theorem pivotRowScale_mul {F : Type*} [Field F] {n : ℕ} (i : Fin n) (u v : Fˣ) :
    pivotRowScale i u * pivotRowScale i v = pivotRowScale i (u * v) := by
  rw [pivotRowScale, pivotRowScale, pivotRowScale, ← map_mul, Pi.mulSingle_mul]

@[simp]
theorem pivotRowScale_inv {F : Type*} [Field F] {n : ℕ} (i : Fin n) (u : Fˣ) :
    (pivotRowScale i u)⁻¹ = pivotRowScale i u⁻¹ := by
  rw [pivotRowScale, pivotRowScale, ← map_inv, Pi.mulSingle_inv]

@[simp]
theorem pivotRowScale_mul_left_same {F : Type*} [Field F] {n : ℕ}
    (i : Fin n) (u : Fˣ) (g : Matrix.GeneralLinearGroup (Fin n) F) (b : Fin n) :
    ((pivotRowScale i u * g : Matrix.GeneralLinearGroup (Fin n) F) :
      Matrix (Fin n) (Fin n) F) i b = (u : F) * g.1 i b := by
  rw [Units.val_mul, pivotRowScale_val, Matrix.diagonal_mul, Pi.mulSingle_eq_same]

@[simp]
theorem pivotRowScale_mul_left_of_ne {F : Type*} [Field F] {n : ℕ}
    (i : Fin n) (u : Fˣ) (g : Matrix.GeneralLinearGroup (Fin n) F)
    {a : Fin n} (ha : a ≠ i) (b : Fin n) :
    ((pivotRowScale i u * g : Matrix.GeneralLinearGroup (Fin n) F) :
      Matrix (Fin n) (Fin n) F) a b = g.1 a b := by
  rw [Units.val_mul, pivotRowScale_val, Matrix.diagonal_mul, Pi.mulSingle_eq_of_ne ha,
    Units.val_one, one_mul]

/-- Every single-row scaling matrix lies in the upper-triangular Borel subgroup `B_n(F)`. -/
theorem pivotRowScale_mem_upperTriangularGroup {F : Type*} [Field F] {n : ℕ}
    (i : Fin n) (u : Fˣ) :
    pivotRowScale i u ∈ TauCeti.upperTriangularGroup (Fin n) F := by
  rw [pivotRowScale, ← TauCeti.UpperTriangularGroup.coe_diagonalHom]
  exact (TauCeti.UpperTriangularGroup.diagonalHom (Pi.mulSingle i u)).property

private lemma row_has_nonzero_entry {F : Type*} [Field F] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) (r : Fin n) :
    ∃ j : Fin n, g.1 r j ≠ 0 := by
  by_contra hzero
  push Not at hzero
  have hmul : (g.1 * (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) F).1) r r = 1 := by
    rw [Units.mul_inv]
    exact Matrix.one_apply_eq r
  rw [Matrix.mul_apply, Finset.sum_eq_zero (fun j _ ↦ by rw [hzero j, zero_mul])] at hmul
  exact zero_ne_one hmul

private lemma exists_leftClearCol_upper {F : Type*} [Field F] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) (i₀ j₀ : Fin n)
    (hpiv : g.1 i₀ j₀ = 1) (hrow : ∀ b, b ≠ j₀ → g.1 i₀ b = 0)
    (S : Finset (Fin n)) (hS : ∀ i ∈ S, i < i₀) :
    ∃ U ∈ TauCeti.upperTriangularGroup (Fin n) F,
      (∀ i ∈ S, (U * g).1 i j₀ = 0) ∧
      (∀ a, a ∉ S → ∀ b, (U * g).1 a b = g.1 a b) ∧
      (∀ a b, b ≠ j₀ → (U * g).1 a b = g.1 a b) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨1, (TauCeti.upperTriangularGroup (Fin n) F).one_mem,
      fun i hi ↦ False.elim (Finset.notMem_empty i hi),
      fun a _ b ↦ by rw [one_mul], fun a b _ ↦ by rw [one_mul]⟩
  | insert i₁ S' hi₁ ih =>
    have hi₁_lt : i₁ < i₀ := hS i₁ (Finset.mem_insert_self i₁ S')
    have hi₁_ne : i₁ ≠ i₀ := ne_of_lt hi₁_lt
    have hS' : ∀ i ∈ S', i < i₀ := fun i hi ↦ hS i (Finset.mem_insert_of_mem hi)
    have hi₀_not : i₀ ∉ S' := fun h ↦ lt_irrefl i₀ (hS' i₀ h)
    obtain ⟨U', hU'mem, hU'zero, hU'out, hU'col⟩ := ih hS'
    let T : Matrix.GeneralLinearGroup (Fin n) F := pivotTransvection i₁ i₀ hi₁_ne (-g.1 i₁ j₀)
    have hTmem : T ∈ TauCeti.upperTriangularGroup (Fin n) F :=
      pivotTransvection_mem_upperTriangularGroup hi₁_lt (-g.1 i₁ j₀)
    refine ⟨T * U', (TauCeti.upperTriangularGroup (Fin n) F).mul_mem hTmem hU'mem, ?_, ?_, ?_⟩
    · intro i hi
      rw [mul_assoc]
      rcases Finset.mem_insert.mp hi with hi_eq | hi'
      · rw [hi_eq, pivotTransvection_mul_left_same, hU'out i₁ hi₁ j₀, hU'out i₀ hi₀_not j₀, hpiv]
        ring
      · rw [pivotTransvection_mul_left_of_ne i₁ i₀ hi₁_ne _ (U' * g)
          (fun h ↦ hi₁ (h ▸ hi')) j₀]
        exact hU'zero i hi'
    · intro a ha b
      rw [mul_assoc, pivotTransvection_mul_left_of_ne i₁ i₀ hi₁_ne _ (U' * g)
        (fun h : a = i₁ ↦ ha (h ▸ Finset.mem_insert_self i₁ S')) b]
      exact hU'out a (fun h ↦ ha (Finset.mem_insert_of_mem h)) b
    · intro a b hb
      rw [mul_assoc]
      by_cases ha : a = i₁
      · rw [ha, pivotTransvection_mul_left_same, hU'out i₁ hi₁ b, hU'out i₀ hi₀_not b,
          hrow b hb, mul_zero, add_zero]
      · rw [pivotTransvection_mul_left_of_ne i₁ i₀ hi₁_ne _ (U' * g) ha b]
        exact hU'col a b hb

section ValuedField

variable {F : Type*} [Field F] [ValuativeRel F]

private lemma integralGLHom_transvection {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c₀ : 𝒪[F]) :
    integralGLHom F n (Matrix.GeneralLinearGroup.transvection i j hij c₀) =
      pivotTransvection i j hij (c₀ : F) := by
  apply Units.ext
  ext a b
  have hmap :
      ((integralGLHom F n (Matrix.GeneralLinearGroup.transvection i j hij c₀) :
          Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) a b =
        algebraMap 𝒪[F] F ((Matrix.transvection i j c₀) a b) := rfl
  rw [hmap, pivotTransvection_val, Matrix.transvection, Matrix.transvection,
    Matrix.add_apply, Matrix.add_apply, map_add]
  congr 1
  · by_cases hab : a = b
    · subst hab
      simp only [Matrix.one_apply_eq, map_one]
    · simp only [Matrix.one_apply_ne hab, map_zero]
  · by_cases h : i = a ∧ j = b
    · rcases h with ⟨rfl, rfl⟩
      simp only [Matrix.single_apply_same]
      rfl
    · rw [Matrix.single, Matrix.single]
      simp only [Matrix.of_apply, h, ↓reduceIte, map_zero]

/-- Any transvection with integral parameter `c ∈ 𝒪[F]` lies in `GL_n(𝒪_F) ≤ GL_n(F)`. -/
theorem pivotTransvection_mem_integralGLSubgroup {n : ℕ}
    (i j : Fin n) (hij : i ≠ j) {c : F} (hc : c ∈ 𝒪[F]) :
    pivotTransvection i j hij c ∈ integralGLSubgroup F n :=
  ⟨Matrix.GeneralLinearGroup.transvection i j hij ⟨c, hc⟩,
    integralGLHom_transvection i j hij ⟨c, hc⟩⟩

/-- Upper-triangular integral transvections (`i < j`, `c ∈ 𝒪[F]`) lie in `iwahoriSubgroup F n`. -/
theorem pivotTransvection_mem_iwahoriSubgroup_of_lt {n : ℕ}
    {i j : Fin n} (hij : i < j) {c : F} (hc : c ∈ 𝒪[F]) :
    pivotTransvection i j (ne_of_lt hij) c ∈ iwahoriSubgroup F n := by
  let c₀ : 𝒪[F] := ⟨c, hc⟩
  rw [← integralGLHom_transvection i j (ne_of_lt hij) c₀, integralGLHom_mem_iwahoriSubgroup_iff,
    mem_iwahoriIntSubgroup_iff, TauCeti.UpperTriangularGroup.mem_iff]
  intro a b hba
  have hab : a ≠ b := ne_of_gt hba
  have h1 : (1 : Matrix (Fin n) (Fin n) 𝒪[F]) a b = 0 := Matrix.one_apply_ne hab
  have hne : ¬ (i = a ∧ j = b) := fun ⟨ha, hb⟩ ↦ lt_asymm hij (ha.symm ▸ hb.symm ▸ hba)
  have h2 : Matrix.single i j c₀ a b = 0 := by
    rw [Matrix.single]
    simp only [Matrix.of_apply, hne, ↓reduceIte]
  have hmap :
      ((residueGLHom F n (Matrix.GeneralLinearGroup.transvection i j (ne_of_lt hij) c₀) :
          Matrix.GeneralLinearGroup (Fin n) 𝓀[F]) : Matrix (Fin n) (Fin n) 𝓀[F]) a b =
        IsLocalRing.residue 𝒪[F] ((Matrix.transvection i j c₀) a b) := rfl
  rw [hmap, Matrix.transvection, Matrix.add_apply, h1, h2, add_zero, map_zero]

/-- Lower-triangular transvections (`j < i`) with parameter in `𝓂_F` lie in
`iwahoriSubgroup F n`. -/
theorem pivotTransvection_mem_iwahoriSubgroup_of_gt {n : ℕ}
    {i j : Fin n} (hji : j < i) {c : F}
    (hc : ∃ c₀ : 𝒪[F], (c₀ : F) = c ∧ c₀ ∈ IsLocalRing.maximalIdeal 𝒪[F]) :
    pivotTransvection i j (ne_of_gt hji) c ∈ iwahoriSubgroup F n := by
  rcases hc with ⟨c₀, rfl, hc₀⟩
  rw [← integralGLHom_transvection i j (ne_of_gt hji) c₀, integralGLHom_mem_iwahoriSubgroup_iff,
    mem_iwahoriIntSubgroup_iff, TauCeti.UpperTriangularGroup.mem_iff]
  intro a b hba
  have hab : a ≠ b := ne_of_gt hba
  have h1 : (1 : Matrix (Fin n) (Fin n) 𝒪[F]) a b = 0 := Matrix.one_apply_ne hab
  have hmap :
      ((residueGLHom F n (Matrix.GeneralLinearGroup.transvection i j (ne_of_gt hji) c₀) :
          Matrix.GeneralLinearGroup (Fin n) 𝓀[F]) : Matrix (Fin n) (Fin n) 𝓀[F]) a b =
        IsLocalRing.residue 𝒪[F] ((Matrix.transvection i j c₀) a b) := rfl
  rw [hmap, Matrix.transvection, Matrix.add_apply, h1, zero_add]
  by_cases h : i = a ∧ j = b
  · rcases h with ⟨rfl, rfl⟩
    rw [Matrix.single_apply_same]
    exact (IsLocalRing.residue_eq_zero_iff c₀).mpr hc₀
  · rw [Matrix.single]
    simp only [Matrix.of_apply, h, ↓reduceIte, map_zero]

/-- Unified Iwahori membership criterion for elementary transvections `1 + c E_{ij}` (`i ≠ j`). -/
theorem pivotTransvection_mem_iwahoriSubgroup {n : ℕ}
    (i j : Fin n) (hij : i ≠ j) (c : F)
    (h : (i < j ∧ c ∈ 𝒪[F]) ∨
      (j < i ∧ ∃ c₀ : 𝒪[F], (c₀ : F) = c ∧ c₀ ∈ IsLocalRing.maximalIdeal 𝒪[F])) :
    pivotTransvection i j hij c ∈ iwahoriSubgroup F n := by
  rcases h with ⟨hlt, hc⟩ | ⟨hgt, hc⟩
  · exact pivotTransvection_mem_iwahoriSubgroup_of_lt hlt hc
  · exact pivotTransvection_mem_iwahoriSubgroup_of_gt hgt hc

/-- Diagonal matrices whose entries and inverse entries lie in `𝒪[F]` belong to
`iwahoriSubgroup F n`. -/
theorem pivotDiagGL_mem_iwahoriSubgroup {n : ℕ} (d : Fin n → Fˣ)
    (hd : ∀ i : Fin n, (d i : F) ∈ 𝒪[F] ∧ (((d i)⁻¹ : Fˣ) : F) ∈ 𝒪[F]) :
    TauCeti.diagGL d ∈ iwahoriSubgroup F n := by
  let d₀ : Fin n → 𝒪[F]ˣ := fun i ↦
    { val := ⟨(d i : F), (hd i).1⟩
      inv := ⟨(((d i)⁻¹ : Fˣ) : F), (hd i).2⟩
      val_inv := Subtype.ext (Units.mul_inv (d i))
      inv_val := Subtype.ext (Units.inv_mul (d i)) }
  have hmap : integralGLHom F n (TauCeti.diagGL d₀) = TauCeti.diagGL d := by
    apply Units.ext
    ext a b
    have hm :
        ((integralGLHom F n (TauCeti.diagGL d₀) : Matrix.GeneralLinearGroup (Fin n) F) :
          Matrix (Fin n) (Fin n) F) a b =
        algebraMap 𝒪[F] F ((TauCeti.diagGL d₀ : Matrix (Fin n) (Fin n) 𝒪[F]) a b) := rfl
    rw [hm, TauCeti.diagGL_apply, TauCeti.diagGL_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      rfl
    · simp only [hab, ↓reduceIte, map_zero]
  rw [← hmap, integralGLHom_mem_iwahoriSubgroup_iff, mem_iwahoriIntSubgroup_iff,
    TauCeti.UpperTriangularGroup.mem_iff]
  intro a b hba
  have hab : a ≠ b := ne_of_gt hba
  have hres :
      ((residueGLHom F n (TauCeti.diagGL d₀) : Matrix.GeneralLinearGroup (Fin n) 𝓀[F]) :
        Matrix (Fin n) (Fin n) 𝓀[F]) a b =
      IsLocalRing.residue 𝒪[F] ((TauCeti.diagGL d₀ : Matrix (Fin n) (Fin n) 𝒪[F]) a b) := rfl
  rw [hres, TauCeti.diagGL_apply]
  simp only [hab, ↓reduceIte, map_zero]

/-- Scaling a single row by a unit of `𝒪[F]` gives an element of `iwahoriSubgroup F n`. -/
theorem pivotRowScale_mem_iwahoriSubgroup {n : ℕ} (i : Fin n) (u : 𝒪[F]ˣ) :
    pivotRowScale i (Units.map (algebraMap 𝒪[F] F).toMonoidHom u) ∈ iwahoriSubgroup F n := by
  apply pivotDiagGL_mem_iwahoriSubgroup
  intro a
  by_cases ha : a = i
  · subst ha
    rw [Pi.mulSingle_eq_same, ← map_inv]
    exact ⟨(u : 𝒪[F]).2, ((u⁻¹ : 𝒪[F]ˣ) : 𝒪[F]).2⟩
  · rw [Pi.mulSingle_eq_of_ne ha, inv_one, Units.val_one]
    exact ⟨one_mem 𝒪[F], one_mem 𝒪[F]⟩

/-- Every permutation matrix `P_σ` (`σ ∈ S_n`) lies in `integralGLSubgroup F n = GL_n(𝒪_F)`. -/
theorem pivotPerm_mem_integralGLSubgroup {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    TauCeti.permutationGL (k := F) σ ∈ integralGLSubgroup F n :=
  ⟨TauCeti.permutationGL (k := 𝒪[F]) σ, TauCeti.map_permutationGL (algebraMap 𝒪[F] F) σ⟩

private lemma zpow_mem_integer_eq_zero
    {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) {ϖ : Fˣ} (hϖ : (ϖ₀ : F) = (ϖ : F))
    {m : ℤ} (hpos : ((ϖ ^ m : Fˣ) : F) ∈ 𝒪[F]) (hneg : ((ϖ ^ (-m) : Fˣ) : F) ∈ 𝒪[F]) :
    m = 0 := by
  have hnot_pos : ∀ k : ℕ, 1 ≤ k → ((ϖ ^ (-(k : ℤ)) : Fˣ) : F) ∉ 𝒪[F] := by
    intro k hk hmem
    let a : 𝒪[F] := ⟨((ϖ ^ (-(k : ℤ)) : Fˣ) : F), hmem⟩
    have hmul_F : ((ϖ₀ ^ k * a : 𝒪[F]) : F) = ((1 : 𝒪[F]) : F) := by
      change (ϖ₀ : F) ^ k * ((ϖ ^ (-(k : ℤ)) : Fˣ) : F) = 1
      rw [hϖ, Units.val_zpow_eq_zpow_val, ← zpow_natCast,
        ← zpow_add₀ (Units.ne_zero ϖ), add_neg_cancel, zpow_zero]
    have hmul_O : ϖ₀ ^ k * a = 1 := Subtype.ext hmul_F
    let k' : ℕ := k - 1
    have hk_split : k = 1 + k' := by omega
    rw [hk_split, pow_add, pow_one, mul_assoc] at hmul_O
    exact hϖ₀.not_isUnit (IsUnit.of_mul_eq_one (ϖ₀ ^ k' * a) hmul_O)
  rcases lt_trichotomy m 0 with hlt | rfl | hgt
  · exfalso
    let k : ℕ := (-m).toNat
    have hk_eq : -((k : ℤ)) = m := by omega
    exact hnot_pos k (by omega) (hk_eq.symm ▸ hpos)
  · rfl
  · exfalso
    let k : ℕ := m.toNat
    have hk_eq : (k : ℤ) = m := by omega
    exact hnot_pos k (by omega) (hk_eq.symm ▸ hneg)

private lemma exists_leftClearCol_iwahori {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) (i₀ j₀ : Fin n) (hpiv : g.1 i₀ j₀ ≠ 0)
    (S : Finset (Fin n)) (hi₀ : i₀ ∉ S)
    (hcond : ∀ i ∈ S,
      (i < i₀ → -g.1 i j₀ / g.1 i₀ j₀ ∈ 𝒪[F]) ∧
      (i₀ < i → ∃ c₀ : 𝒪[F], (c₀ : F) = -g.1 i j₀ / g.1 i₀ j₀ ∧
        c₀ ∈ IsLocalRing.maximalIdeal 𝒪[F])) :
    ∃ L ∈ iwahoriSubgroup F n,
      (∀ i ∈ S, (L * g).1 i j₀ = 0) ∧
      (∀ a, a ∉ S → ∀ b, (L * g).1 a b = g.1 a b) ∧
      (∀ a b, g.1 i₀ b = 0 → (L * g).1 a b = g.1 a b) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨1, (iwahoriSubgroup F n).one_mem,
      fun i hi ↦ False.elim (Finset.notMem_empty i hi),
      fun a _ b ↦ by rw [one_mul], fun a b _ ↦ by rw [one_mul]⟩
  | insert i₁ S' hi₁ ih =>
    have hi₀_ne_i₁ : i₀ ≠ i₁ := fun h ↦ hi₀ (h ▸ Finset.mem_insert_self i₁ S')
    have hi₁_ne : i₁ ≠ i₀ := hi₀_ne_i₁.symm
    have hi₀' : i₀ ∉ S' := fun h ↦ hi₀ (Finset.mem_insert_of_mem h)
    obtain ⟨L', hL'mem, hL'zero, hL'out, hL'col⟩ :=
      ih hi₀' (fun i hi ↦ hcond i (Finset.mem_insert_of_mem hi))
    let c : F := -g.1 i₁ j₀ / g.1 i₀ j₀
    let T : Matrix.GeneralLinearGroup (Fin n) F := pivotTransvection i₁ i₀ hi₁_ne c
    have hTmem : T ∈ iwahoriSubgroup F n := by
      apply pivotTransvection_mem_iwahoriSubgroup
      rcases lt_or_gt_of_ne hi₁_ne with hlt | hgt
      · exact Or.inl ⟨hlt, (hcond i₁ (Finset.mem_insert_self i₁ S')).1 hlt⟩
      · exact Or.inr ⟨hgt, (hcond i₁ (Finset.mem_insert_self i₁ S')).2 hgt⟩
    refine ⟨T * L', (iwahoriSubgroup F n).mul_mem hTmem hL'mem, ?_, ?_, ?_⟩
    · intro i hi
      rw [mul_assoc]
      rcases Finset.mem_insert.mp hi with hi_eq | hi'
      · rw [hi_eq, pivotTransvection_mul_left_same, hL'out i₁ hi₁ j₀, hL'out i₀ hi₀' j₀]
        dsimp only [c]
        field_simp
        ring
      · rw [pivotTransvection_mul_left_of_ne i₁ i₀ hi₁_ne c (L' * g)
          (fun h : i = i₁ ↦ hi₁ (h ▸ hi')) j₀]
        exact hL'zero i hi'
    · intro a ha b
      rw [mul_assoc, pivotTransvection_mul_left_of_ne i₁ i₀ hi₁_ne c (L' * g)
        (fun h : a = i₁ ↦ ha (h ▸ Finset.mem_insert_self i₁ S')) b]
      exact hL'out a (fun h ↦ ha (Finset.mem_insert_of_mem h)) b
    · intro a b hb0
      rw [mul_assoc]
      by_cases ha : a = i₁
      · rw [ha, pivotTransvection_mul_left_same, hL'out i₁ hi₁ b, hL'out i₀ hi₀' b, hb0,
          mul_zero, add_zero]
      · rw [pivotTransvection_mul_left_of_ne i₁ i₀ hi₁_ne c (L' * g) ha b]
        exact hL'col a b hb0

private lemma exists_rightClearRow_iwahori {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) (i₀ j₀ : Fin n) (hpiv : g.1 i₀ j₀ ≠ 0)
    (S : Finset (Fin n)) (hj₀ : j₀ ∉ S)
    (hcond : ∀ j ∈ S,
      (j₀ < j → -g.1 i₀ j / g.1 i₀ j₀ ∈ 𝒪[F]) ∧
      (j < j₀ → ∃ c₀ : 𝒪[F], (c₀ : F) = -g.1 i₀ j / g.1 i₀ j₀ ∧
        c₀ ∈ IsLocalRing.maximalIdeal 𝒪[F])) :
    ∃ R ∈ iwahoriSubgroup F n,
      (∀ j ∈ S, (g * R).1 i₀ j = 0) ∧
      (∀ a b, b ∉ S → (g * R).1 a b = g.1 a b) ∧
      (∀ a b, g.1 a j₀ = 0 → (g * R).1 a b = g.1 a b) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨1, (iwahoriSubgroup F n).one_mem,
      fun j hj ↦ False.elim (Finset.notMem_empty j hj),
      fun a b _ ↦ by rw [mul_one], fun a b _ ↦ by rw [mul_one]⟩
  | insert j₁ S' hj₁ ih =>
    have hj₀_ne : j₀ ≠ j₁ := fun h ↦ hj₀ (h ▸ Finset.mem_insert_self j₁ S')
    have hj₀' : j₀ ∉ S' := fun h ↦ hj₀ (Finset.mem_insert_of_mem h)
    obtain ⟨R', hR'mem, hR'zero, hR'out, hR'row⟩ :=
      ih hj₀' (fun j hj ↦ hcond j (Finset.mem_insert_of_mem hj))
    let c : F := -g.1 i₀ j₁ / g.1 i₀ j₀
    let T : Matrix.GeneralLinearGroup (Fin n) F := pivotTransvection j₀ j₁ hj₀_ne c
    have hTmem : T ∈ iwahoriSubgroup F n := by
      apply pivotTransvection_mem_iwahoriSubgroup
      rcases lt_or_gt_of_ne hj₀_ne with hlt | hgt
      · exact Or.inl ⟨hlt, (hcond j₁ (Finset.mem_insert_self j₁ S')).1 hlt⟩
      · exact Or.inr ⟨hgt, (hcond j₁ (Finset.mem_insert_self j₁ S')).2 hgt⟩
    refine ⟨R' * T, (iwahoriSubgroup F n).mul_mem hR'mem hTmem, ?_, ?_, ?_⟩
    · intro j hj
      rw [← mul_assoc]
      rcases Finset.mem_insert.mp hj with hj_eq | hj'
      · rw [hj_eq, pivotTransvection_mul_right_same, hR'out i₀ j₁ hj₁, hR'out i₀ j₀ hj₀']
        dsimp only [c]
        field_simp
        ring
      · rw [pivotTransvection_mul_right_of_ne j₀ j₁ hj₀_ne c (g * R') i₀
          (fun h ↦ hj₁ (h ▸ hj'))]
        exact hR'zero j hj'
    · intro a b hb
      rw [← mul_assoc, pivotTransvection_mul_right_of_ne j₀ j₁ hj₀_ne c (g * R') a
        (fun h : b = j₁ ↦ hb (h ▸ Finset.mem_insert_self j₁ S'))]
      exact hR'out a b (fun h ↦ hb (Finset.mem_insert_of_mem h))
    · intro a b ha0
      rw [← mul_assoc]
      by_cases hb : b = j₁
      · rw [hb, pivotTransvection_mul_right_same, hR'out a j₁ hj₁, hR'out a j₀ hj₀', ha0,
          mul_zero, add_zero]
      · rw [pivotTransvection_mul_right_of_ne j₀ j₁ hj₀_ne c (g * R') a hb]
        exact hR'row a b ha0

end ValuedField

end ElementaryGenerators

/-! ### 2. Discrete Valuation Ratios and Global-Min-Valuation Pivot Elimination -/

section DiscreteValuationElimination

private structure PivotStage {F : Type*} [Field F] (ϖ : Fˣ) (n k : ℕ) where
  mat : Matrix.GeneralLinearGroup (Fin n) F
  rows : Finset (Fin n)
  cols : Finset (Fin n)
  card_rows : rows.card = k
  card_cols : cols.card = k
  row_pivot : ∀ r ∈ rows, ∃ c ∈ cols, ∃ m : ℤ,
    mat.1 r c = ((ϖ ^ m : Fˣ) : F) ∧
    (∀ j, j ≠ c → mat.1 r j = 0) ∧
    (∀ i, i ≠ r → mat.1 i c = 0)
  col_zero : ∀ i, i ∉ rows → ∀ c ∈ cols, mat.1 i c = 0

private def pivotStageZero {F : Type*} [Field F] (ϖ : Fˣ) {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) : PivotStage ϖ n 0 where
  mat := g
  rows := ∅
  cols := ∅
  card_rows := Finset.card_empty
  card_cols := Finset.card_empty
  row_pivot r hr := False.elim (Finset.notMem_empty r hr)
  col_zero _ _ c hc := False.elim (Finset.notMem_empty c hc)

private lemma exists_monomialGL_of_pivotStage_full {F : Type*} [Field F] {ϖ : Fˣ} {n : ℕ}
    (st : PivotStage ϖ n n) :
    ∃ w : ExtendedAffineWeyl n, st.mat = monomialGL ϖ w := by
  have hrows_univ : st.rows = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [st.card_rows, Fintype.card_fin]
  have hrow_unique : ∀ i j l : Fin n, st.mat.1 i j ≠ 0 → st.mat.1 i l ≠ 0 → j = l := by
    intro i j l hij hil
    obtain ⟨c, _, _, _, hrc, _⟩ := st.row_pivot i (hrows_univ ▸ Finset.mem_univ i)
    have hjc : j = c := by
      by_contra hjne
      exact hij (hrc j hjne)
    have hlc : l = c := by
      by_contra hlne
      exact hil (hrc l hlne)
    exact hjc.trans hlc.symm
  obtain ⟨d, σ, hfactor⟩ :=
    TauCeti.exists_eq_diagGL_mul_permutationGL_of_forall_eq_of_ne_zero_of_ne_zero hrow_unique
  have hd_pow : ∀ i : Fin n, ∃ m : ℤ, d i = ϖ ^ m := by
    intro i
    obtain ⟨c, _, m, hval, hzero, _⟩ := st.row_pivot i (hrows_univ ▸ Finset.mem_univ i)
    have hperm_inv : σ (σ⁻¹ i) = i := by
      change (σ * σ⁻¹) i = i
      simp only [mul_inv_cancel, Equiv.Perm.coe_one, id_eq]
    have hentry : st.mat.1 i (σ⁻¹ i) = (d i : F) := by
      rw [hfactor, TauCeti.coe_mul_permutationGL_apply, hperm_inv, TauCeti.diagGL_apply]
      simp only [↓reduceIte]
    have hc_eq : σ⁻¹ i = c := by
      by_contra hne
      exact Units.ne_zero (d i) (hentry ▸ hzero (σ⁻¹ i) hne)
    exact ⟨m, Units.ext (by rw [← hentry, hc_eq, hval])⟩
  choose μ hμ using hd_pow
  refine ⟨⟨μ, σ⟩, ?_⟩
  rw [hfactor, funext hμ, ← coweightElem_mul_finiteWeylElem μ σ,
    monomialGL_coweightElem_mul_finiteWeylElem]

section DVR

variable {F : Type*} [Field F] [ValuativeRel F] [IsDiscreteValuationRing 𝒪[F]]

private noncomputable def pivotOrd (x : F) : ℤ :=
  WithZero.log (Ring.ordFrac 𝒪[F] x)

private lemma exists_zpow_mul_unit_of_ne_zero
    {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) {ϖ : Fˣ} (hϖ : (ϖ₀ : F) = (ϖ : F))
    {x : F} (hx : x ≠ 0) :
    ∃ u : 𝒪[F]ˣ, x = ((ϖ ^ pivotOrd (F := F) x : Fˣ) : F) * ((u : 𝒪[F]) : F) := by
  obtain ⟨m, u, hxu⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible (R := 𝒪[F]) hϖ₀ hx
  have halg : algebraMap 𝒪[F] F ϖ₀ = (ϖ : F) := hϖ
  have hx_eq : x = (ϖ : F) ^ m * ((u : 𝒪[F]) : F) := by
    rw [hxu, halg, Units.smul_def, Algebra.smul_def, mul_comm]
    rfl
  have hord_pi : Ring.ordFrac 𝒪[F] (ϖ : F) = WithZero.exp (1 : ℤ) :=
    halg ▸ Ring.ordFrac_irreducible (K := F) hϖ₀
  have hord_u : Ring.ordFrac 𝒪[F] ((u : 𝒪[F]) : F) = 1 :=
    Ring.ordFrac_of_isUnit (K := F) u.isUnit
  have hord_x : Ring.ordFrac 𝒪[F] x = WithZero.exp m := by
    rw [hx_eq, map_mul, map_zpow₀, hord_pi, hord_u,
      mul_one, ← WithZero.exp_zsmul, smul_eq_mul, mul_one]
  have hm : pivotOrd (F := F) x = m := by
    rw [pivotOrd, hord_x, WithZero.log_exp]
  exact ⟨u, by rw [hm, Units.val_zpow_eq_zpow_val, hx_eq]⟩

private lemma exists_integer_factor_neg_div
    {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) {ϖ : Fˣ} (hϖ : (ϖ₀ : F) = (ϖ : F))
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (hle : pivotOrd (F := F) x ≤ pivotOrd (F := F) y) :
    ∃ (d : ℕ) (v : 𝒪[F]ˣ),
      (d : ℤ) = pivotOrd (F := F) y - pivotOrd (F := F) x ∧
      ((-(ϖ₀ ^ d * (v : 𝒪[F])) : 𝒪[F]) : F) = -y / x := by
  obtain ⟨ux, hux⟩ := exists_zpow_mul_unit_of_ne_zero hϖ₀ hϖ hx
  obtain ⟨uy, huy⟩ := exists_zpow_mul_unit_of_ne_zero hϖ₀ hϖ hy
  let d : ℕ := (pivotOrd (F := F) y - pivotOrd (F := F) x).toNat
  have hd : (d : ℤ) = pivotOrd (F := F) y - pivotOrd (F := F) x :=
    Int.toNat_of_nonneg (sub_nonneg.mpr hle)
  have hsum : pivotOrd (F := F) x + (d : ℤ) = pivotOrd (F := F) y := by omega
  let v : 𝒪[F]ˣ := uy * ux⁻¹
  let c₀ : 𝒪[F] := -(ϖ₀ ^ d * (v : 𝒪[F]))
  have hu_cancel : ((v : 𝒪[F]) : F) * ((ux : 𝒪[F]) : F) = ((uy : 𝒪[F]) : F) := by
    have hmul_u : v * ux = uy := inv_mul_cancel_right uy ux
    have hmul := congrArg (fun z : 𝒪[F]ˣ ↦ ((z : 𝒪[F]) : F)) hmul_u
    simpa only [Units.val_mul, Subring.coe_mul] using hmul
  have hpow : ((ϖ₀ ^ d : 𝒪[F]) : F) = (ϖ : F) ^ (d : ℤ) := by
    rw [SubmonoidClass.coe_pow, hϖ, zpow_natCast]
  have hzpow :
      (ϖ : F) ^ (d : ℤ) * ((ϖ ^ pivotOrd (F := F) x : Fˣ) : F) =
        ((ϖ ^ pivotOrd (F := F) y : Fˣ) : F) := by
    rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
      ← zpow_add₀ (Units.ne_zero ϖ), add_comm, hsum]
  have hc_coe : (c₀ : F) = -(((ϖ₀ ^ d : 𝒪[F]) : F) * ((v : 𝒪[F]) : F)) := by
    simp only [c₀, NegMemClass.coe_neg, MulMemClass.coe_mul]
  have hc_mul : (c₀ : F) * x = -y := by
    calc
      (c₀ : F) * x
        = (c₀ : F) * (((ϖ ^ pivotOrd (F := F) x : Fˣ) : F) * ((ux : 𝒪[F]) : F)) :=
            congrArg (fun z ↦ (c₀ : F) * z) hux
      _ = -((((ϖ₀ ^ d : 𝒪[F]) : F) * ((ϖ ^ pivotOrd (F := F) x : Fˣ) : F)) *
            (((v : 𝒪[F]) : F) * ((ux : 𝒪[F]) : F))) := by
            rw [hc_coe]
            ring
      _ = -(((ϖ ^ pivotOrd (F := F) y : Fˣ) : F) * ((uy : 𝒪[F]) : F)) := by
            rw [hpow, hzpow, hu_cancel]
      _ = -y := by rw [← huy]
  exact ⟨d, v, hd, (eq_div_iff hx).mpr hc_mul⟩

private lemma neg_div_mem_integer_of_pivotOrd_le
    {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) {ϖ : Fˣ} (hϖ : (ϖ₀ : F) = (ϖ : F))
    {x y : F} (hx : x ≠ 0) (hy : y = 0 ∨ pivotOrd (F := F) x ≤ pivotOrd (F := F) y) :
    -y / x ∈ 𝒪[F] := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp only [neg_zero, zero_div]
    exact zero_mem 𝒪[F]
  · obtain ⟨d, v, _, hcoe⟩ := exists_integer_factor_neg_div hϖ₀ hϖ hx hy0
      (hy.resolve_left hy0)
    rw [← hcoe]
    exact (-(ϖ₀ ^ d * (v : 𝒪[F])) : 𝒪[F]).2

private lemma neg_div_mem_maximalIdeal_of_pivotOrd_lt
    {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) {ϖ : Fˣ} (hϖ : (ϖ₀ : F) = (ϖ : F))
    {x y : F} (hx : x ≠ 0) (hy : y = 0 ∨ pivotOrd (F := F) x < pivotOrd (F := F) y) :
    ∃ c₀ : 𝒪[F], (c₀ : F) = -y / x ∧ c₀ ∈ IsLocalRing.maximalIdeal 𝒪[F] := by
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨0, by simp only [ZeroMemClass.coe_zero, neg_zero, zero_div], Ideal.zero_mem _⟩
  · have hlt : pivotOrd (F := F) x < pivotOrd (F := F) y := hy.resolve_left hy0
    obtain ⟨d, v, hd, hcoe⟩ := exists_integer_factor_neg_div hϖ₀ hϖ hx hy0 (le_of_lt hlt)
    have hd_pos : 1 ≤ d := by omega
    let d' : ℕ := d - 1
    have hd_split : d = d' + 1 := (Nat.sub_add_cancel hd_pos).symm
    let c₀ : 𝒪[F] := -(ϖ₀ ^ d * (v : 𝒪[F]))
    have hϖ_max : ϖ₀ ∈ IsLocalRing.maximalIdeal 𝒪[F] := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact hϖ₀.not_isUnit
    have hc_factor : c₀ = -(ϖ₀ * (ϖ₀ ^ d' * (v : 𝒪[F]))) := by
      dsimp only [c₀]
      rw [hd_split, pow_succ']
      ring
    refine ⟨c₀, hcoe, ?_⟩
    rw [hc_factor, Ideal.neg_mem_iff]
    exact Ideal.mul_mem_right _ _ hϖ_max

private lemma exists_min_col_in_row {n : ℕ} (M : Matrix (Fin n) (Fin n) F)
    (cols : Finset (Fin n)) (i₀ : Fin n) {j_w : Fin n}
    (hjw_not : j_w ∉ cols) (hjw_nz : M i₀ j_w ≠ 0) :
    ∃ (j₀ : Fin n) (m : ℤ),
      j₀ ∉ cols ∧ M i₀ j₀ ≠ 0 ∧ pivotOrd (F := F) (M i₀ j₀) = m ∧
      m ≤ pivotOrd (F := F) (M i₀ j_w) ∧
      (∀ j, j ∉ cols → M i₀ j ≠ 0 →
        (j₀ < j → m ≤ pivotOrd (F := F) (M i₀ j)) ∧
        (j < j₀ → m < pivotOrd (F := F) (M i₀ j))) := by
  classical
  let rowAct : Finset (Fin n) := colsᶜ.filter (fun j ↦ M i₀ j ≠ 0)
  have hrowAct_ne : rowAct.Nonempty :=
    ⟨j_w, Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hjw_not, hjw_nz⟩⟩
  let m : ℤ := (rowAct.image (fun j ↦ pivotOrd (F := F) (M i₀ j))).min' (hrowAct_ne.image _)
  have hm_mem : m ∈ rowAct.image (fun j ↦ pivotOrd (F := F) (M i₀ j)) := Finset.min'_mem _ _
  have hm_le : ∀ j, j ∉ cols → M i₀ j ≠ 0 → m ≤ pivotOrd (F := F) (M i₀ j) := by
    intro j hj hnz
    exact Finset.min'_le _ _ (Finset.mem_image.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hj, hnz⟩, rfl⟩)
  let minCols : Finset (Fin n) := rowAct.filter (fun j ↦ pivotOrd (F := F) (M i₀ j) = m)
  have hminCols_ne : minCols.Nonempty := by
    rcases Finset.mem_image.mp hm_mem with ⟨j, hj, hjm⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjm⟩⟩
  let j₀ : Fin n := minCols.min' hminCols_ne
  have hj₀_min : j₀ ∈ minCols := Finset.min'_mem _ _
  have hj₀_act : j₀ ∈ rowAct := (Finset.mem_filter.mp hj₀_min).1
  refine ⟨j₀, m, Finset.mem_compl.mp (Finset.mem_filter.mp hj₀_act).1,
    (Finset.mem_filter.mp hj₀_act).2, (Finset.mem_filter.mp hj₀_min).2,
    hm_le j_w hjw_not hjw_nz, ?_⟩
  intro j hj hnz
  have hle : m ≤ pivotOrd (F := F) (M i₀ j) := hm_le j hj hnz
  refine ⟨fun _ ↦ hle, fun hlt ↦ lt_of_le_of_ne hle ?_⟩
  intro heq
  have hj_in : j ∈ minCols := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hj, hnz⟩, heq.symm⟩
  exact not_lt_of_ge (Finset.min'_le _ j hj_in) hlt

private lemma exists_optimal_pivot {ϖ : Fˣ} {n k : ℕ}
    (st : PivotStage ϖ n k) (hk : k < n) :
    ∃ (i₀ j₀ : Fin n) (m : ℤ),
      i₀ ∉ st.rows ∧ j₀ ∉ st.cols ∧ st.mat.1 i₀ j₀ ≠ 0 ∧
      pivotOrd (F := F) (st.mat.1 i₀ j₀) = m ∧
      (∀ i, i ∉ st.rows → st.mat.1 i j₀ ≠ 0 →
        (i < i₀ → m ≤ pivotOrd (F := F) (st.mat.1 i j₀)) ∧
        (i₀ < i → m < pivotOrd (F := F) (st.mat.1 i j₀))) ∧
      (∀ j, j ∉ st.cols → st.mat.1 i₀ j ≠ 0 →
        (j₀ < j → m ≤ pivotOrd (F := F) (st.mat.1 i₀ j)) ∧
        (j < j₀ → m < pivotOrd (F := F) (st.mat.1 i₀ j))) := by
  classical
  have hrows_compl : st.rowsᶜ.Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_compl, Fintype.card_fin, st.card_rows]
    omega
  obtain ⟨r₀, hr₀_compl⟩ := hrows_compl
  have hr₀ : r₀ ∉ st.rows := Finset.mem_compl.mp hr₀_compl
  obtain ⟨j_any, hj_any⟩ := row_has_nonzero_entry st.mat r₀
  have hj_any_not : j_any ∉ st.cols := fun hj_in ↦ hj_any (st.col_zero r₀ hr₀ j_any hj_in)
  let active : Finset (Fin n × Fin n) :=
    (st.rowsᶜ ×ˢ st.colsᶜ).filter (fun p ↦ st.mat.1 p.1 p.2 ≠ 0)
  have hactive_ne : active.Nonempty :=
    ⟨(r₀, j_any), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hr₀_compl, Finset.mem_compl.mpr hj_any_not⟩, hj_any⟩⟩
  let m : ℤ := (active.image (fun p ↦ pivotOrd (F := F) (st.mat.1 p.1 p.2))).min'
    (hactive_ne.image _)
  have hm_mem : m ∈ active.image (fun p ↦ pivotOrd (F := F) (st.mat.1 p.1 p.2)) :=
    Finset.min'_mem _ _
  have hm_le : ∀ i j, i ∉ st.rows → j ∉ st.cols → st.mat.1 i j ≠ 0 →
      m ≤ pivotOrd (F := F) (st.mat.1 i j) := by
    intro i j hi hj hij
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_compl.mpr hi, Finset.mem_compl.mpr hj⟩, hij⟩, rfl⟩)
  let minActive : Finset (Fin n × Fin n) :=
    active.filter (fun p ↦ pivotOrd (F := F) (st.mat.1 p.1 p.2) = m)
  have hminActive_ne : minActive.Nonempty := by
    rcases Finset.mem_image.mp hm_mem with ⟨p, hp, hpm⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hpm⟩⟩
  let i₀ : Fin n := (minActive.image Prod.fst).max' (hminActive_ne.image _)
  have hi₀_mem : i₀ ∈ minActive.image Prod.fst := Finset.max'_mem _ _
  rcases Finset.mem_image.mp hi₀_mem with ⟨⟨i_w, j₁⟩, hij₁_min, hi_w_eq⟩
  have hi_eq : i_w = i₀ := hi_w_eq
  rw [hi_eq] at hij₁_min
  have hij₁_act : (i₀, j₁) ∈ active := (Finset.mem_filter.mp hij₁_min).1
  have hij₁_ord : pivotOrd (F := F) (st.mat.1 i₀ j₁) = m := (Finset.mem_filter.mp hij₁_min).2
  have hi₀_not : i₀ ∉ st.rows :=
    Finset.mem_compl.mp ((Finset.mem_product.mp (Finset.mem_filter.mp hij₁_act).1).1)
  have hj₁_not : j₁ ∉ st.cols :=
    Finset.mem_compl.mp ((Finset.mem_product.mp (Finset.mem_filter.mp hij₁_act).1).2)
  obtain ⟨j₀, m_row, hj₀_not, hij₀_nz, hij₀_ord, hm_row_le, hrow_ord⟩ :=
    exists_min_col_in_row st.mat.1 st.cols i₀ hj₁_not (Finset.mem_filter.mp hij₁_act).2
  have hm_eq : m_row = m := le_antisymm (hij₁_ord ▸ hm_row_le)
    (hij₀_ord ▸ hm_le i₀ j₀ hi₀_not hj₀_not hij₀_nz)
  rw [hm_eq] at hij₀_ord hrow_ord
  refine ⟨i₀, j₀, m, hi₀_not, hj₀_not, hij₀_nz, hij₀_ord, ?_, hrow_ord⟩
  intro i hi hij_nz
  have hle : m ≤ pivotOrd (F := F) (st.mat.1 i j₀) := hm_le i j₀ hi hj₀_not hij_nz
  refine ⟨fun _ ↦ hle, fun hgt ↦ lt_of_le_of_ne hle ?_⟩
  intro heq
  have hmem_max : i ∈ minActive.image Prod.fst := Finset.mem_image.mpr
    ⟨(i, j₀), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_compl.mpr hi, Finset.mem_compl.mpr hj₀_not⟩, hij_nz⟩, heq.symm⟩, rfl⟩
  exact not_lt_of_ge (Finset.le_max' _ i hmem_max) hgt

private lemma row_clear_cond_of_ord
    {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) {ϖ : Fˣ} (hϖ : (ϖ₀ : F) = (ϖ : F)) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (cols : Finset (Fin n)) (i₀ j₀ : Fin n) (m : ℤ)
    (hpiv_nz : M i₀ j₀ ≠ 0) (hpiv_ord : pivotOrd (F := F) (M i₀ j₀) = m)
    (hrow_ord : ∀ j, j ∉ cols → M i₀ j ≠ 0 →
      (j₀ < j → m ≤ pivotOrd (F := F) (M i₀ j)) ∧
      (j < j₀ → m < pivotOrd (F := F) (M i₀ j))) :
    ∀ j ∈ colsᶜ.erase j₀,
      (j₀ < j → -M i₀ j / M i₀ j₀ ∈ 𝒪[F]) ∧
      (j < j₀ → ∃ c₀ : 𝒪[F], (c₀ : F) = -M i₀ j / M i₀ j₀ ∧
        c₀ ∈ IsLocalRing.maximalIdeal 𝒪[F]) := by
  intro j hj
  have hj_not : j ∉ cols := Finset.mem_compl.mp (Finset.mem_of_mem_erase hj)
  refine ⟨fun hlt ↦ neg_div_mem_integer_of_pivotOrd_le hϖ₀ hϖ hpiv_nz ?_,
    fun hgt ↦ neg_div_mem_maximalIdeal_of_pivotOrd_lt hϖ₀ hϖ hpiv_nz ?_⟩
  · rcases eq_or_ne (M i₀ j) 0 with h0 | hnz
    · exact Or.inl h0
    · exact Or.inr (hpiv_ord.symm ▸ (hrow_ord j hj_not hnz).1 hlt)
  · rcases eq_or_ne (M i₀ j) 0 with h0 | hnz
    · exact Or.inl h0
    · exact Or.inr (hpiv_ord.symm ▸ (hrow_ord j hj_not hnz).2 hgt)

private lemma pivotStage_step
    {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) {ϖ : Fˣ} (hϖ : (ϖ₀ : F) = (ϖ : F))
    {n k : ℕ} (st : PivotStage ϖ n k) (hk : k < n) :
    ∃ (st' : PivotStage ϖ n (k + 1)) (L R : Matrix.GeneralLinearGroup (Fin n) F),
      L ∈ iwahoriSubgroup F n ∧ R ∈ iwahoriSubgroup F n ∧ st'.mat = L * st.mat * R := by
  classical
  obtain ⟨i₀, j₀, m, hi₀_not, hj₀_not, hpiv_nz, hpiv_ord, hcol_ord, hrow_ord⟩ :=
    exists_optimal_pivot st hk
  let S_L : Finset (Fin n) := st.rowsᶜ.erase i₀
  have hi₀_not_SL : i₀ ∉ S_L := Finset.notMem_erase i₀ _
  have hcond_L : ∀ i ∈ S_L,
      (i < i₀ → -st.mat.1 i j₀ / st.mat.1 i₀ j₀ ∈ 𝒪[F]) ∧
      (i₀ < i → ∃ c₀ : 𝒪[F], (c₀ : F) = -st.mat.1 i j₀ / st.mat.1 i₀ j₀ ∧
        c₀ ∈ IsLocalRing.maximalIdeal 𝒪[F]) := by
    intro i hi
    have hi_not : i ∉ st.rows := Finset.mem_compl.mp (Finset.mem_of_mem_erase hi)
    refine ⟨fun hlt ↦ neg_div_mem_integer_of_pivotOrd_le hϖ₀ hϖ hpiv_nz ?_,
      fun hgt ↦ neg_div_mem_maximalIdeal_of_pivotOrd_lt hϖ₀ hϖ hpiv_nz ?_⟩
    · rcases eq_or_ne (st.mat.1 i j₀) 0 with h0 | hnz
      · exact Or.inl h0
      · exact Or.inr (hpiv_ord.symm ▸ (hcol_ord i hi_not hnz).1 hlt)
    · rcases eq_or_ne (st.mat.1 i j₀) 0 with h0 | hnz
      · exact Or.inl h0
      · exact Or.inr (hpiv_ord.symm ▸ (hcol_ord i hi_not hnz).2 hgt)
  obtain ⟨L₁, hL₁_mem, hL₁_zero, hL₁_out, hL₁_col⟩ :=
    exists_leftClearCol_iwahori st.mat i₀ j₀ hpiv_nz S_L hi₀_not_SL hcond_L
  let g₁ : Matrix.GeneralLinearGroup (Fin n) F := L₁ * st.mat
  have hg₁_row_i₀ : ∀ b : Fin n, g₁.1 i₀ b = st.mat.1 i₀ b :=
    fun b ↦ hL₁_out i₀ hi₀_not_SL b
  have hg₁_piv_nz : g₁.1 i₀ j₀ ≠ 0 := hg₁_row_i₀ j₀ ▸ hpiv_nz
  have hg₁_col_j₀ : ∀ a : Fin n, a ≠ i₀ → g₁.1 a j₀ = 0 := by
    intro a ha
    by_cases ha_in : a ∈ st.rows
    · have ha_not_SL : a ∉ S_L :=
        fun hmem ↦ (Finset.mem_compl.mp (Finset.mem_of_mem_erase hmem)) ha_in
      rw [hL₁_out a ha_not_SL j₀]
      obtain ⟨c_a, hc_a_in, _, _, hc_a_row, _⟩ := st.row_pivot a ha_in
      exact hc_a_row j₀ (fun h ↦ hj₀_not (h ▸ hc_a_in))
    · exact hL₁_zero a (Finset.mem_erase.mpr ⟨ha, Finset.mem_compl.mpr ha_in⟩)
  let S_R : Finset (Fin n) := st.colsᶜ.erase j₀
  have hj₀_not_SR : j₀ ∉ S_R := Finset.notMem_erase j₀ _
  have hcond_R : ∀ j ∈ S_R,
      (j₀ < j → -g₁.1 i₀ j / g₁.1 i₀ j₀ ∈ 𝒪[F]) ∧
      (j < j₀ → ∃ c₀ : 𝒪[F], (c₀ : F) = -g₁.1 i₀ j / g₁.1 i₀ j₀ ∧
        c₀ ∈ IsLocalRing.maximalIdeal 𝒪[F]) := by
    intro j hj
    rw [hg₁_row_i₀ j, hg₁_row_i₀ j₀]
    exact row_clear_cond_of_ord hϖ₀ hϖ st.mat.1 st.cols i₀ j₀ m hpiv_nz hpiv_ord hrow_ord j hj
  obtain ⟨R₁, hR₁_mem, hR₁_zero, hR₁_out, hR₁_row⟩ :=
    exists_rightClearRow_iwahori g₁ i₀ j₀ hg₁_piv_nz S_R hj₀_not_SR hcond_R
  let g₂ : Matrix.GeneralLinearGroup (Fin n) F := g₁ * R₁
  have hg₂_ne_row : ∀ a b : Fin n, a ≠ i₀ → g₂.1 a b = g₁.1 a b :=
    fun a b ha ↦ hR₁_row a b (hg₁_col_j₀ a ha)
  have hg₂_row_i₀ : ∀ j : Fin n, j ≠ j₀ → g₂.1 i₀ j = 0 := by
    intro j hj
    by_cases hj_in : j ∈ st.cols
    · have hj_not_SR : j ∉ S_R :=
        fun hmem ↦ (Finset.mem_compl.mp (Finset.mem_of_mem_erase hmem)) hj_in
      rw [hR₁_out i₀ j hj_not_SR, hg₁_row_i₀]
      exact st.col_zero i₀ hi₀_not j hj_in
    · exact hR₁_zero j (Finset.mem_erase.mpr ⟨hj, Finset.mem_compl.mpr hj_in⟩)
  obtain ⟨u, hu_eq⟩ := exists_zpow_mul_unit_of_ne_zero hϖ₀ hϖ hpiv_nz
  rw [hpiv_ord] at hu_eq
  let uF : Fˣ := Units.map (algebraMap 𝒪[F] F).toMonoidHom u⁻¹
  let D : Matrix.GeneralLinearGroup (Fin n) F := pivotRowScale i₀ uF
  let g₃ : Matrix.GeneralLinearGroup (Fin n) F := D * g₂
  have hg₃_piv : g₃.1 i₀ j₀ = ((ϖ ^ m : Fˣ) : F) := by
    have hu_inv : (uF : F) * ((u : 𝒪[F]) : F) = 1 := by
      have hm := congrArg (fun z : 𝒪[F] ↦ (z : F)) (Units.inv_mul u)
      exact show (((u⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) * ((u : 𝒪[F]) : F) = 1 from by
        simpa only [Subring.coe_mul, Subring.coe_one] using hm
    rw [pivotRowScale_mul_left_same, hR₁_out i₀ j₀ hj₀_not_SR, hg₁_row_i₀, hu_eq]
    calc
      (uF : F) * (((ϖ ^ m : Fˣ) : F) * ((u : 𝒪[F]) : F))
        = ((ϖ ^ m : Fˣ) : F) * ((uF : F) * ((u : 𝒪[F]) : F)) := by ring
      _ = ((ϖ ^ m : Fˣ) : F) := by rw [hu_inv, mul_one]
  have hg₃_row_i₀ : ∀ j : Fin n, j ≠ j₀ → g₃.1 i₀ j = 0 := by
    intro j hj
    rw [pivotRowScale_mul_left_same, hg₂_row_i₀ j hj, mul_zero]
  have hg₃_ne_row : ∀ a b : Fin n, a ≠ i₀ → g₃.1 a b = g₁.1 a b := by
    intro a b ha
    rw [pivotRowScale_mul_left_of_ne i₀ uF g₂ ha b, hg₂_ne_row a b ha]
  have hg₃_col_j₀ : ∀ i : Fin n, i ≠ i₀ → g₃.1 i j₀ = 0 :=
    fun i hi ↦ (hg₃_ne_row i j₀ hi).trans (hg₁_col_j₀ i hi)
  let st' : PivotStage ϖ n (k + 1) :=
    { mat := g₃
      rows := insert i₀ st.rows
      cols := insert j₀ st.cols
      card_rows := by rw [Finset.card_insert_of_notMem hi₀_not, st.card_rows]
      card_cols := by rw [Finset.card_insert_of_notMem hj₀_not, st.card_cols]
      row_pivot := by
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr_old
        · exact ⟨j₀, Finset.mem_insert_self j₀ st.cols, m, hg₃_piv, hg₃_row_i₀, hg₃_col_j₀⟩
        · have hr_ne : r ≠ i₀ := fun h ↦ hi₀_not (h ▸ hr_old)
          have hr_not_SL : r ∉ S_L :=
            fun hmem ↦ (Finset.mem_compl.mp (Finset.mem_of_mem_erase hmem)) hr_old
          obtain ⟨c, hc_old, m_r, hrc_val, hrc_row, hrc_col⟩ := st.row_pivot r hr_old
          refine ⟨c, Finset.mem_insert_of_mem hc_old, m_r, ?_, ?_, ?_⟩
          · rw [hg₃_ne_row r c hr_ne, hL₁_out r hr_not_SL c, hrc_val]
          · intro j hj
            rw [hg₃_ne_row r j hr_ne, hL₁_out r hr_not_SL j]
            exact hrc_row j hj
          · intro i hi
            by_cases hi_i₀ : i = i₀
            · subst hi_i₀
              exact hg₃_row_i₀ c (fun h ↦ hj₀_not (h ▸ hc_old))
            · rw [hg₃_ne_row i c hi_i₀, hL₁_col i c (st.col_zero i₀ hi₀_not c hc_old)]
              exact hrc_col i hi
      col_zero := by
        intro i hi c hc
        have hi_ne : i ≠ i₀ := fun h ↦ hi (h ▸ Finset.mem_insert_self i₀ st.rows)
        rcases Finset.mem_insert.mp hc with rfl | hc_old
        · exact hg₃_col_j₀ i hi_ne
        · rw [hg₃_ne_row i c hi_ne, hL₁_col i c (st.col_zero i₀ hi₀_not c hc_old)]
          exact st.col_zero i (fun h ↦ hi (Finset.mem_insert_of_mem h)) c hc_old }
  refine ⟨st', D * L₁, R₁,
    (iwahoriSubgroup F n).mul_mem (pivotRowScale_mem_iwahoriSubgroup i₀ u⁻¹) hL₁_mem,
    hR₁_mem, ?_⟩
  change D * ((L₁ * st.mat) * R₁) = (D * L₁) * st.mat * R₁
  simp only [mul_assoc]

private lemma exists_pivotStage_at
    {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) {ϖ : Fˣ} (hϖ : (ϖ₀ : F) = (ϖ : F))
    {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) F) :
    ∀ k : ℕ, k ≤ n →
      ∃ (st : PivotStage ϖ n k) (L R : Matrix.GeneralLinearGroup (Fin n) F),
        L ∈ iwahoriSubgroup F n ∧ R ∈ iwahoriSubgroup F n ∧ st.mat = L * g * R := by
  intro k hk
  induction k with
  | zero =>
    exact ⟨pivotStageZero ϖ g, 1, 1, (iwahoriSubgroup F n).one_mem,
      (iwahoriSubgroup F n).one_mem, by simp only [pivotStageZero, one_mul, mul_one]⟩
  | succ k ih =>
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    obtain ⟨st, L, R, hL, hR, hmat⟩ := ih (le_of_lt hk_lt)
    obtain ⟨st', L', R', hL', hR', hmat'⟩ := pivotStage_step hϖ₀ hϖ st hk_lt
    refine ⟨st', L' * L, R * R', (iwahoriSubgroup F n).mul_mem hL' hL,
      (iwahoriSubgroup F n).mul_mem hR hR', ?_⟩
    rw [hmat', hmat]
    simp only [mul_assoc]

end DVR

end DiscreteValuationElimination

/-! ### 3. Bruhat–Iwahori Double-Coset Surjectivity and Integral Bruhat Corollary -/

/-- The Bruhat–Iwahori double coset `I_n(F) ẇ_ϖ I_n(F)` in `GL_n(F)` attached to `w ∈ W̃_n`. -/
def iwahoriGaussDoubleCoset (F : Type*) [Field F] [ValuativeRel F] (ϖ : Fˣ) {n : ℕ}
    (w : ExtendedAffineWeyl n) : Set (Matrix.GeneralLinearGroup (Fin n) F) :=
  {g | ∃ h₁ ∈ iwahoriSubgroup F n, ∃ h₂ ∈ iwahoriSubgroup F n,
    g = h₁ * monomialGL ϖ w * h₂}

@[simp]
theorem iwahoriGaussDoubleCoset_mem_iff {F : Type*} [Field F] [ValuativeRel F]
    (ϖ : Fˣ) {n : ℕ} (w : ExtendedAffineWeyl n) (g : Matrix.GeneralLinearGroup (Fin n) F) :
    g ∈ iwahoriGaussDoubleCoset F ϖ w ↔
      ∃ h₁ ∈ iwahoriSubgroup F n, ∃ h₂ ∈ iwahoriSubgroup F n,
        g = h₁ * monomialGL ϖ w * h₂ :=
  Iff.rfl

/-- Every monomial representative `monomialGL ϖ w` lies in its own Bruhat–Iwahori double coset. -/
theorem iwahoriGaussDoubleCoset_self_mem {F : Type*} [Field F] [ValuativeRel F]
    (ϖ : Fˣ) {n : ℕ} (w : ExtendedAffineWeyl n) :
    monomialGL ϖ w ∈ iwahoriGaussDoubleCoset F ϖ w :=
  ⟨1, (iwahoriSubgroup F n).one_mem, 1, (iwahoriSubgroup F n).one_mem,
    by rw [one_mul, mul_one]⟩

/-- The identity Bruhat–Iwahori double coset `I_n(F) 1 I_n(F)` equals `I_n(F)`. -/
theorem iwahoriGaussDoubleCoset_one {F : Type*} [Field F] [ValuativeRel F]
    (ϖ : Fˣ) (n : ℕ) :
    iwahoriGaussDoubleCoset F ϖ (1 : ExtendedAffineWeyl n) =
      (iwahoriSubgroup F n : Set (Matrix.GeneralLinearGroup (Fin n) F)) := by
  ext g
  simp only [iwahoriGaussDoubleCoset_mem_iff, map_one, mul_one, SetLike.mem_coe]
  exact ⟨fun ⟨h₁, hh₁, h₂, hh₂, hg⟩ ↦ hg ▸ (iwahoriSubgroup F n).mul_mem hh₁ hh₂,
    fun hg ↦ ⟨g, hg, 1, (iwahoriSubgroup F n).one_mem, (mul_one g).symm⟩⟩

/-- **Constructive Bruhat–Iwahori double-coset decomposition over a discrete valuation ring**:
for any discretely valued field `F` with discrete valuation ring `𝒪[F]` and irreducible element
`ϖ₀ : 𝒪[F]` lifting to `ϖ : Fˣ`, every `g ∈ GL_n(F)` decomposes as `h₁ * monomialGL ϖ w * h₂`
with `w ∈ ExtendedAffineWeyl n` and `h₁, h₂ ∈ iwahoriSubgroup F n`. -/
theorem exists_iwahori_bruhat_decomposition_of_irreducible
    {F : Type*} [Field F] [ValuativeRel F] [IsDiscreteValuationRing 𝒪[F]]
    {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) {ϖ : Fˣ} (hϖ : (ϖ₀ : F) = (ϖ : F))
    (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) F) :
    ∃ (w : ExtendedAffineWeyl n) (h₁ h₂ : Matrix.GeneralLinearGroup (Fin n) F),
      h₁ ∈ iwahoriSubgroup F n ∧ h₂ ∈ iwahoriSubgroup F n ∧
        g = h₁ * monomialGL ϖ w * h₂ := by
  obtain ⟨st, L, R, hL, hR, hmat⟩ := exists_pivotStage_at hϖ₀ hϖ g n le_rfl
  obtain ⟨w, hw⟩ := exists_monomialGL_of_pivotStage_full st
  refine ⟨w, L⁻¹, R⁻¹, (iwahoriSubgroup F n).inv_mem hL, (iwahoriSubgroup F n).inv_mem hR, ?_⟩
  rw [← hw, hmat]
  group

/-- Over a discretely valued field `F` with DVR `𝒪[F]`, the Bruhat–Iwahori double cosets cover
all of `GL_n(F)`. -/
theorem iwahoriGauss_iUnion_doubleCoset_of_irreducible
    {F : Type*} [Field F] [ValuativeRel F] [IsDiscreteValuationRing 𝒪[F]]
    {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) {ϖ : Fˣ} (hϖ : (ϖ₀ : F) = (ϖ : F)) (n : ℕ) :
    (⋃ w : ExtendedAffineWeyl n, iwahoriGaussDoubleCoset F ϖ (n := n) w) = Set.univ := by
  ext g
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨w, h₁, h₂, hh₁, hh₂, hg⟩ :=
    exists_iwahori_bruhat_decomposition_of_irreducible hϖ₀ hϖ n g
  exact ⟨w, h₁, hh₁, h₂, hh₂, hg⟩

private lemma monomialGL_split {F : Type*} [Field F] (ϖ : Fˣ) {n : ℕ}
    (w : ExtendedAffineWeyl n) :
    monomialGL ϖ w =
      TauCeti.diagGL (fun i ↦ ϖ ^ (w.coweight i)) * TauCeti.permutationGL w.perm := by
  have hw_eta : w = ⟨w.coweight, w.perm⟩ := rfl
  conv_lhs => rw [hw_eta, ← coweightElem_mul_finiteWeylElem w.coweight w.perm]
  exact monomialGL_coweightElem_mul_finiteWeylElem ϖ w.coweight w.perm

/-- **Integral Bruhat decomposition over a DVR**: every `g ∈ GL_n(𝒪_F)` decomposes as
`h₁ * permutationGL σ * h₂` for some finite Weyl permutation `σ ∈ S_n` and `h₁, h₂ ∈ I_n(F)`. -/
theorem exists_iwahori_bruhat_integral_of_dvr
    {F : Type*} [Field F] [ValuativeRel F] [IsDiscreteValuationRing 𝒪[F]]
    (n : ℕ) {g : Matrix.GeneralLinearGroup (Fin n) F} (hg : g ∈ integralGLSubgroup F n) :
    ∃ (σ : Equiv.Perm (Fin n)) (h₁ h₂ : Matrix.GeneralLinearGroup (Fin n) F),
      h₁ ∈ iwahoriSubgroup F n ∧ h₂ ∈ iwahoriSubgroup F n ∧
        g = h₁ * TauCeti.permutationGL σ * h₂ := by
  obtain ⟨ϖ₀, hϖ₀⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  let ϖ : Fˣ := Units.mk0 (ϖ₀ : F) (fun h ↦ hϖ₀.ne_zero (Subtype.ext h))
  obtain ⟨w, h₁, h₂, hh₁, hh₂, hfac⟩ :=
    exists_iwahori_bruhat_decomposition_of_irreducible hϖ₀ (ϖ := ϖ) rfl n g
  have hK₁ : h₁⁻¹ ∈ integralGLSubgroup F n :=
    iwahoriSubgroup_le_integralGLSubgroup F n ((iwahoriSubgroup F n).inv_mem hh₁)
  have hK₂ : h₂⁻¹ ∈ integralGLSubgroup F n :=
    iwahoriSubgroup_le_integralGLSubgroup F n ((iwahoriSubgroup F n).inv_mem hh₂)
  have hmon_mem : monomialGL ϖ w ∈ integralGLSubgroup F n := by
    have hmon_eq : monomialGL ϖ w = h₁⁻¹ * g * h₂⁻¹ := by
      rw [hfac]
      group
    rw [hmon_eq]
    exact (integralGLSubgroup F n).mul_mem ((integralGLSubgroup F n).mul_mem hK₁ hg) hK₂
  have hdiag_mem : TauCeti.diagGL (fun i ↦ ϖ ^ (w.coweight i)) ∈ integralGLSubgroup F n := by
    have hdiag_eq :
        TauCeti.diagGL (fun i ↦ ϖ ^ (w.coweight i)) =
          monomialGL ϖ w * (TauCeti.permutationGL (k := F) w.perm)⁻¹ := by
      rw [monomialGL_split]
      group
    rw [hdiag_eq]
    exact (integralGLSubgroup F n).mul_mem hmon_mem
      ((integralGLSubgroup F n).inv_mem (pivotPerm_mem_integralGLSubgroup w.perm))
  have hdiag_inv_mem :
      TauCeti.diagGL (fun i ↦ ϖ ^ (-w.coweight i)) ∈ integralGLSubgroup F n := by
    have hinv_eq :
        TauCeti.diagGL (fun i ↦ ϖ ^ (-w.coweight i)) =
          (TauCeti.diagGL (fun i ↦ ϖ ^ (w.coweight i)))⁻¹ := by
      rw [← map_inv]
      exact congrArg TauCeti.diagGL (funext fun i ↦ zpow_neg ϖ (w.coweight i))
    rw [hinv_eq]
    exact (integralGLSubgroup F n).inv_mem hdiag_mem
  have hdiag_entry_mem : ∀ (μ : CoweightLattice n),
      TauCeti.diagGL (fun a ↦ ϖ ^ (μ a)) ∈ integralGLSubgroup F n →
      ∀ i : Fin n, ((ϖ ^ (μ i) : Fˣ) : F) ∈ 𝒪[F] := by
    rintro μ ⟨k₀, hk₀⟩ i
    have hentry := congrArg
      (fun x : Matrix.GeneralLinearGroup (Fin n) F ↦ (x : Matrix (Fin n) (Fin n) F) i i) hk₀
    rw [TauCeti.diagGL_apply] at hentry
    simp only [↓reduceIte] at hentry
    exact hentry ▸ (k₀.1 i i).2
  have hcoweight_zero : w.coweight = 0 := funext fun i ↦
    zpow_mem_integer_eq_zero hϖ₀ rfl
      (hdiag_entry_mem w.coweight hdiag_mem i)
      (hdiag_entry_mem (-w.coweight) hdiag_inv_mem i)
  refine ⟨w.perm, h₁, h₂, hh₁, hh₂, ?_⟩
  have hdiag_one : TauCeti.diagGL (fun i : Fin n ↦ ϖ ^ ((0 : CoweightLattice n) i)) = 1 := by
    rw [show (fun i : Fin n ↦ ϖ ^ ((0 : CoweightLattice n) i)) = 1 from
      funext fun _ ↦ zpow_zero ϖ, map_one]
  rw [hfac, monomialGL_split, hcoweight_zero, hdiag_one, one_mul]

/-- **Bruhat–Iwahori double-coset decomposition over a non-archimedean local field**: for any
uniformizer `ϖ` of `F`, every `g ∈ GL_n(F)` decomposes as `h₁ * monomialGL ϖ w * h₂` with
`w ∈ ExtendedAffineWeyl n` and `h₁, h₂ ∈ iwahoriSubgroup F n`. -/
theorem exists_iwahori_bruhat_decomposition
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) F) :
    ∃ (w : ExtendedAffineWeyl n) (h₁ h₂ : Matrix.GeneralLinearGroup (Fin n) F),
      h₁ ∈ iwahoriSubgroup F n ∧ h₂ ∈ iwahoriSubgroup F n ∧
        g = h₁ * monomialGL ϖ w * h₂ := by
  obtain ⟨ϖ₀, hϖ₀, hϖ_coe⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mp hϖ
  exact exists_iwahori_bruhat_decomposition_of_irreducible hϖ₀ hϖ_coe n g

/-- Over a non-archimedean local field `F`, the Bruhat–Iwahori double cosets cover `GL_n(F)`. -/
theorem iwahoriGauss_iUnion_doubleCoset
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (n : ℕ) :
    (⋃ w : ExtendedAffineWeyl n, iwahoriGaussDoubleCoset F ϖ (n := n) w) = Set.univ := by
  obtain ⟨ϖ₀, hϖ₀, hϖ_coe⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mp hϖ
  exact iwahoriGauss_iUnion_doubleCoset_of_irreducible hϖ₀ hϖ_coe n

/-- Integral Bruhat decomposition `GL_n(𝒪_F) = ⋃_{σ ∈ S_n} I_n(F) P_σ I_n(F)` over any
non-archimedean local field `F`. -/
theorem exists_iwahori_bruhat_integral
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ)
    {g : Matrix.GeneralLinearGroup (Fin n) F} (hg : g ∈ integralGLSubgroup F n) :
    ∃ (σ : Equiv.Perm (Fin n)) (h₁ h₂ : Matrix.GeneralLinearGroup (Fin n) F),
      h₁ ∈ iwahoriSubgroup F n ∧ h₂ ∈ iwahoriSubgroup F n ∧
        g = h₁ * TauCeti.permutationGL σ * h₂ :=
  exists_iwahori_bruhat_integral_of_dvr n hg

/-! ### 4. Iwahori–Iwasawa and Classical Iwasawa Decompositions -/

section Iwasawa

private structure IwasawaStage (F : Type*) [Field F] (n k : ℕ) where
  mat : Matrix.GeneralLinearGroup (Fin n) F
  cols : Finset (Fin n)
  card_cols : cols.card = k
  bot_pivot : ∀ r : Fin n, n - k ≤ r.val → ∃ c ∈ cols,
    mat.1 r c = 1 ∧
    (∀ j, j ≠ c → mat.1 r j = 0) ∧
    (∀ i, i ≠ r → mat.1 i c = 0)
  top_col_zero : ∀ i : Fin n, i.val < n - k → ∀ c ∈ cols, mat.1 i c = 0

private def iwasawaStageZero {F : Type*} [Field F] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) : IwasawaStage F n 0 where
  mat := g
  cols := ∅
  card_cols := Finset.card_empty
  bot_pivot r hr := False.elim (Nat.not_le_of_gt r.isLt hr)
  top_col_zero _ _ c hc := False.elim (Finset.notMem_empty c hc)

private lemma exists_perm_of_iwasawaStage_full {F : Type*} [Field F] {n : ℕ}
    (st : IwasawaStage F n n) :
    ∃ σ : Equiv.Perm (Fin n), st.mat = TauCeti.permutationGL σ := by
  let pst : PivotStage (1 : Fˣ) n n :=
    { mat := st.mat
      rows := Finset.univ
      cols := st.cols
      card_rows := Fintype.card_fin n
      card_cols := st.card_cols
      row_pivot := fun r _ ↦ by
        obtain ⟨c, hc, hval, hrow, hcol⟩ := st.bot_pivot r (by omega)
        exact ⟨c, hc, 0, by simpa only [zpow_zero, Units.val_one] using hval, hrow, hcol⟩
      col_zero := fun i hi ↦ False.elim (hi (Finset.mem_univ i)) }
  obtain ⟨w, hw⟩ := exists_monomialGL_of_pivotStage_full pst
  refine ⟨w.perm, ?_⟩
  have hdiag_one : TauCeti.diagGL (fun i : Fin n ↦ (1 : Fˣ) ^ (w.coweight i)) = 1 := by
    rw [show (fun i : Fin n ↦ (1 : Fˣ) ^ (w.coweight i)) = 1 from
      funext fun _ ↦ one_zpow _, map_one]
  rw [show st.mat = pst.mat from rfl, hw, monomialGL_split, hdiag_one, one_mul]

section DVRIwasawa

variable {F : Type*} [Field F] [ValuativeRel F] [IsDiscreteValuationRing 𝒪[F]]

private lemma iwasawaStage_step
    {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) {ϖ : Fˣ} (hϖ : (ϖ₀ : F) = (ϖ : F))
    {n k : ℕ} (st : IwasawaStage F n k) (hk : k < n) :
    ∃ (st' : IwasawaStage F n (k + 1)) (B H : Matrix.GeneralLinearGroup (Fin n) F),
      B ∈ TauCeti.upperTriangularGroup (Fin n) F ∧
      H ∈ iwahoriSubgroup F n ∧
      st'.mat = B * st.mat * H := by
  classical
  let i₀ : Fin n := ⟨n - 1 - k, by omega⟩
  have hi₀_lt : i₀.val < n - k := by
    change n - 1 - k < n - k
    omega
  obtain ⟨j_any, hj_any⟩ := row_has_nonzero_entry st.mat i₀
  have hj_any_not : j_any ∉ st.cols := fun hj_in ↦ hj_any (st.top_col_zero i₀ hi₀_lt j_any hj_in)
  obtain ⟨j₀, m, hj₀_not, hpiv_nz, hj₀_ord, _, hrow_ord⟩ :=
    exists_min_col_in_row st.mat.1 st.cols i₀ hj_any_not hj_any
  let S_R : Finset (Fin n) := st.colsᶜ.erase j₀
  have hj₀_not_SR : j₀ ∉ S_R := Finset.notMem_erase j₀ _
  obtain ⟨R₁, hR₁_mem, hR₁_zero, hR₁_out, hR₁_row⟩ :=
    exists_rightClearRow_iwahori st.mat i₀ j₀ hpiv_nz S_R hj₀_not_SR
      (row_clear_cond_of_ord hϖ₀ hϖ st.mat.1 st.cols i₀ j₀ m hpiv_nz hj₀_ord hrow_ord)
  let g₁ : Matrix.GeneralLinearGroup (Fin n) F := st.mat * R₁
  have hg₁_row_i₀ : ∀ j : Fin n, j ≠ j₀ → g₁.1 i₀ j = 0 := by
    intro j hj
    by_cases hj_in : j ∈ st.cols
    · rw [hR₁_out i₀ j (fun hm ↦ (Finset.mem_compl.mp (Finset.mem_of_mem_erase hm)) hj_in)]
      exact st.top_col_zero i₀ hi₀_lt j hj_in
    · exact hR₁_zero j (Finset.mem_erase.mpr ⟨hj, Finset.mem_compl.mpr hj_in⟩)
  have hg₁_bot : ∀ r : Fin n, n - k ≤ r.val → ∀ b : Fin n, g₁.1 r b = st.mat.1 r b := by
    intro r hr b
    obtain ⟨c_r, hc_r_in, _, hc_r_row, _⟩ := st.bot_pivot r hr
    exact hR₁_row r b (hc_r_row j₀ (fun h ↦ hj₀_not (h ▸ hc_r_in)))
  let D : Matrix.GeneralLinearGroup (Fin n) F :=
    pivotRowScale i₀ (Units.mk0 (st.mat.1 i₀ j₀) hpiv_nz)⁻¹
  let g₂ : Matrix.GeneralLinearGroup (Fin n) F := D * g₁
  have hg₂_piv : g₂.1 i₀ j₀ = 1 := by
    rw [pivotRowScale_mul_left_same, hR₁_out i₀ j₀ hj₀_not_SR, Units.val_inv_eq_inv_val,
      Units.val_mk0, inv_mul_cancel₀ hpiv_nz]
  have hg₂_row_i₀ : ∀ j : Fin n, j ≠ j₀ → g₂.1 i₀ j = 0 := by
    intro j hj
    rw [pivotRowScale_mul_left_same, hg₁_row_i₀ j hj, mul_zero]
  have hg₂_ne_row : ∀ a b : Fin n, a ≠ i₀ → g₂.1 a b = g₁.1 a b :=
    fun a b ha ↦ pivotRowScale_mul_left_of_ne i₀ _ g₁ ha b
  let S_U : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i < i₀)
  obtain ⟨U, hU_mem, hU_zero, hU_out, hU_col⟩ :=
    exists_leftClearCol_upper g₂ i₀ j₀ hg₂_piv hg₂_row_i₀ S_U
      (fun i hi ↦ (Finset.mem_filter.mp hi).2)
  let g₃ : Matrix.GeneralLinearGroup (Fin n) F := U * g₂
  have hg₃_ge : ∀ r : Fin n, i₀ ≤ r → ∀ b : Fin n, g₃.1 r b = g₂.1 r b :=
    fun r hr b ↦ hU_out r (fun hm ↦ not_lt_of_ge hr (Finset.mem_filter.mp hm).2) b
  have hg₃_col_j₀ : ∀ i : Fin n, i ≠ i₀ → g₃.1 i j₀ = 0 := by
    intro i hi
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · exact hU_zero i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
    · have hi_bot : n - k ≤ i.val := by
        have hgt_val : n - 1 - k < i.val := hgt
        omega
      rw [hg₃_ge i (le_of_lt hgt) j₀, hg₂_ne_row i j₀ hi, hg₁_bot i hi_bot j₀]
      obtain ⟨c_i, hc_i_in, _, hc_i_row, _⟩ := st.bot_pivot i hi_bot
      exact hc_i_row j₀ (fun h ↦ hj₀_not (h ▸ hc_i_in))
  let st' : IwasawaStage F n (k + 1) :=
    { mat := g₃
      cols := insert j₀ st.cols
      card_cols := by rw [Finset.card_insert_of_notMem hj₀_not, st.card_cols]
      bot_pivot := by
        intro r hr
        by_cases hr_eq : r = i₀
        · rw [hr_eq]
          exact ⟨j₀, Finset.mem_insert_self j₀ st.cols,
            (hg₃_ge i₀ le_rfl j₀).trans hg₂_piv,
            fun j hj ↦ (hg₃_ge i₀ le_rfl j).trans (hg₂_row_i₀ j hj), hg₃_col_j₀⟩
        · have hr_gt : i₀ < r := by
            rw [Fin.lt_def]
            change n - 1 - k < r.val
            have hne_val : r.val ≠ n - 1 - k := fun h ↦ hr_eq (Fin.ext h)
            omega
          have hr_bot : n - k ≤ r.val := by
            have hgt_val : n - 1 - k < r.val := hr_gt
            omega
          obtain ⟨c, hc_in, hc_val, hc_row, hc_col⟩ := st.bot_pivot r hr_bot
          have hc_ne : c ≠ j₀ := fun h ↦ hj₀_not (h ▸ hc_in)
          refine ⟨c, Finset.mem_insert_of_mem hc_in, ?_, ?_, ?_⟩
          · rw [hg₃_ge r (le_of_lt hr_gt) c, hg₂_ne_row r c hr_eq, hg₁_bot r hr_bot c, hc_val]
          · intro j hj
            rw [hg₃_ge r (le_of_lt hr_gt) j, hg₂_ne_row r j hr_eq, hg₁_bot r hr_bot j]
            exact hc_row j hj
          · intro i hi
            by_cases hi_eq : i = i₀
            · rw [hi_eq, hg₃_ge i₀ le_rfl c, hg₂_row_i₀ c hc_ne]
            · rw [hU_col i c hc_ne, hg₂_ne_row i c hi_eq,
                hR₁_out i c (fun hm ↦ (Finset.mem_compl.mp (Finset.mem_of_mem_erase hm)) hc_in)]
              exact hc_col i hi
      top_col_zero := by
        intro i hi c hc
        have hi_lt_i₀ : i < i₀ := by
          rw [Fin.lt_def]
          change i.val < n - 1 - k
          omega
        rcases Finset.mem_insert.mp hc with rfl | hc_in
        · exact hg₃_col_j₀ i (ne_of_lt hi_lt_i₀)
        · have hc_ne : c ≠ j₀ := fun h ↦ hj₀_not (h ▸ hc_in)
          rw [hU_col i c hc_ne, hg₂_ne_row i c (ne_of_lt hi_lt_i₀),
            hR₁_out i c (fun hm ↦ (Finset.mem_compl.mp (Finset.mem_of_mem_erase hm)) hc_in)]
          exact st.top_col_zero i (by omega) c hc_in }
  refine ⟨st', U * D, R₁,
    (TauCeti.upperTriangularGroup (Fin n) F).mul_mem hU_mem
      (pivotRowScale_mem_upperTriangularGroup i₀ _),
    hR₁_mem, ?_⟩
  change U * (D * (st.mat * R₁)) = (U * D) * st.mat * R₁
  simp only [mul_assoc]

private lemma exists_iwasawaStage_at
    {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) {ϖ : Fˣ} (hϖ : (ϖ₀ : F) = (ϖ : F))
    {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) F) :
    ∀ k : ℕ, k ≤ n →
      ∃ (st : IwasawaStage F n k) (B H : Matrix.GeneralLinearGroup (Fin n) F),
        B ∈ TauCeti.upperTriangularGroup (Fin n) F ∧
        H ∈ iwahoriSubgroup F n ∧
        st.mat = B * g * H := by
  intro k hk
  induction k with
  | zero =>
    exact ⟨iwasawaStageZero g, 1, 1, (TauCeti.upperTriangularGroup (Fin n) F).one_mem,
      (iwahoriSubgroup F n).one_mem, by simp only [iwasawaStageZero, one_mul, mul_one]⟩
  | succ k ih =>
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    obtain ⟨st, B, H, hB, hH, hmat⟩ := ih (le_of_lt hk_lt)
    obtain ⟨st', B', H', hB', hH', hmat'⟩ := iwasawaStage_step hϖ₀ hϖ st hk_lt
    refine ⟨st', B' * B, H * H',
      (TauCeti.upperTriangularGroup (Fin n) F).mul_mem hB' hB,
      (iwahoriSubgroup F n).mul_mem hH hH', ?_⟩
    rw [hmat', hmat]
    simp only [mul_assoc]

/-- **Refined Iwahori–Iwasawa decomposition over a DVR**: every `g ∈ GL_n(F)` decomposes as
`b * permutationGL σ * h` with `b ∈ B_n(F)`, `σ ∈ S_n`, and `h ∈ I_n(F)`. -/
theorem iwahori_iwasawa_bruhat_decomposition_of_dvr
    (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) F) :
    ∃ (b : Matrix.GeneralLinearGroup (Fin n) F) (σ : Equiv.Perm (Fin n))
      (h : Matrix.GeneralLinearGroup (Fin n) F),
      b ∈ TauCeti.upperTriangularGroup (Fin n) F ∧
      h ∈ iwahoriSubgroup F n ∧
      g = b * TauCeti.permutationGL σ * h := by
  obtain ⟨ϖ₀, hϖ₀⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  let ϖ : Fˣ := Units.mk0 (ϖ₀ : F) (fun h ↦ hϖ₀.ne_zero (Subtype.ext h))
  obtain ⟨st, B, H, hB, hH, hmat⟩ := exists_iwasawaStage_at hϖ₀ (ϖ := ϖ) rfl g n le_rfl
  obtain ⟨σ, hσ⟩ := exists_perm_of_iwasawaStage_full st
  refine ⟨B⁻¹, σ, H⁻¹, (TauCeti.upperTriangularGroup (Fin n) F).inv_mem hB,
    (iwahoriSubgroup F n).inv_mem hH, ?_⟩
  rw [← hσ, hmat]
  group

/-- **Left-Iwahori refined Iwasawa decomposition over a DVR**: every `g ∈ GL_n(F)` decomposes as
`h * permutationGL σ * b` with `h ∈ I_n(F)`, `σ ∈ S_n`, and `b ∈ B_n(F)`. -/
theorem iwahori_iwasawa_bruhat_left_of_dvr
    (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) F) :
    ∃ (h : Matrix.GeneralLinearGroup (Fin n) F) (σ : Equiv.Perm (Fin n))
      (b : Matrix.GeneralLinearGroup (Fin n) F),
      h ∈ iwahoriSubgroup F n ∧
      b ∈ TauCeti.upperTriangularGroup (Fin n) F ∧
      g = h * TauCeti.permutationGL σ * b := by
  obtain ⟨b, σ, h, hb, hh, hinv⟩ := iwahori_iwasawa_bruhat_decomposition_of_dvr n g⁻¹
  refine ⟨h⁻¹, σ⁻¹, b⁻¹, (iwahoriSubgroup F n).inv_mem hh,
    (TauCeti.upperTriangularGroup (Fin n) F).inv_mem hb, ?_⟩
  rw [show g = (g⁻¹)⁻¹ from (inv_inv g).symm, hinv, map_inv]
  group

/-- **Classical Iwasawa decomposition `GL_n(F) = K_n · B_n(F)` over a DVR**. -/
theorem iwahori_iwasawa_decomposition_of_dvr
    (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) F) :
    ∃ (k b : Matrix.GeneralLinearGroup (Fin n) F),
      k ∈ integralGLSubgroup F n ∧
      b ∈ TauCeti.upperTriangularGroup (Fin n) F ∧
      g = k * b := by
  obtain ⟨h, σ, b, hh, hb, hfac⟩ := iwahori_iwasawa_bruhat_left_of_dvr n g
  exact ⟨h * TauCeti.permutationGL σ, b,
    (integralGLSubgroup F n).mul_mem (iwahoriSubgroup_le_integralGLSubgroup F n hh)
      (pivotPerm_mem_integralGLSubgroup σ), hb, hfac⟩

/-- **Classical Iwasawa decomposition `GL_n(F) = B_n(F) · K_n` over a DVR**. -/
theorem iwahori_iwasawa_borel_left_of_dvr
    (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) F) :
    ∃ (b k : Matrix.GeneralLinearGroup (Fin n) F),
      b ∈ TauCeti.upperTriangularGroup (Fin n) F ∧
      k ∈ integralGLSubgroup F n ∧
      g = b * k := by
  obtain ⟨b, σ, h, hb, hh, hfac⟩ := iwahori_iwasawa_bruhat_decomposition_of_dvr n g
  exact ⟨b, TauCeti.permutationGL σ * h, hb,
    (integralGLSubgroup F n).mul_mem (pivotPerm_mem_integralGLSubgroup σ)
      (iwahoriSubgroup_le_integralGLSubgroup F n hh), by rw [hfac, mul_assoc]⟩

end DVRIwasawa

/-- **Refined Iwahori–Iwasawa decomposition `GL_n(F) = ⋃_{σ ∈ S_n} B_n(F) P_σ I_n(F)`** over any
non-archimedean local field `F`. -/
theorem iwahori_iwasawa_bruhat_decomposition
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) F) :
    ∃ (b : Matrix.GeneralLinearGroup (Fin n) F) (σ : Equiv.Perm (Fin n))
      (h : Matrix.GeneralLinearGroup (Fin n) F),
      b ∈ TauCeti.upperTriangularGroup (Fin n) F ∧ h ∈ iwahoriSubgroup F n ∧
        g = b * TauCeti.permutationGL σ * h :=
  iwahori_iwasawa_bruhat_decomposition_of_dvr n g

/-- **Iwasawa decomposition `GL_n(F) = K_n · B_n(F)`** over any non-archimedean local field `F`. -/
theorem iwahori_iwasawa_decomposition
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) F) :
    ∃ (k b : Matrix.GeneralLinearGroup (Fin n) F),
      k ∈ integralGLSubgroup F n ∧ b ∈ TauCeti.upperTriangularGroup (Fin n) F ∧ g = k * b :=
  iwahori_iwasawa_decomposition_of_dvr n g

/-- **Iwasawa decomposition `GL_n(F) = B_n(F) · K_n`** over any non-archimedean local field `F`. -/
theorem iwahori_iwasawa_decomposition_borel_left
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) F) :
    ∃ (b k : Matrix.GeneralLinearGroup (Fin n) F),
      b ∈ TauCeti.upperTriangularGroup (Fin n) F ∧ k ∈ integralGLSubgroup F n ∧ g = b * k :=
  iwahori_iwasawa_borel_left_of_dvr n g

end Iwasawa

/-! ### 5. Cartan Decomposition with Dominant Coweights -/

section Cartan

/-- Every coweight `μ ∈ X_*(T_n)` can be permuted into a dominant coweight `μ ∘ σ`. -/
theorem iwahori_cartan_exists_dominant_perm {n : ℕ} (μ : CoweightLattice n) :
    ∃ (μ_dom : CoweightLattice n) (σ : Equiv.Perm (Fin n)),
      IsDominantCoweight μ_dom ∧ ∀ i : Fin n, μ_dom i = μ (σ i) := by
  let σ : Equiv.Perm (Fin n) := Tuple.sort (-μ)
  refine ⟨fun i ↦ μ (σ i), σ, ?_, fun _ ↦ rfl⟩
  intro i j hij
  have hmono : (-μ) (σ i) ≤ (-μ) (σ j) := Tuple.monotone_sort (-μ) hij
  change -μ (σ i) ≤ -μ (σ j) at hmono
  change μ (σ j) ≤ μ (σ i)
  omega

/-- **Cartan decomposition over a discrete valuation ring**: for any irreducible `ϖ₀ : 𝒪[F]`
lifting to `ϖ : Fˣ`, every `g ∈ GL_n(F)` decomposes as `k₁ * diag(ϖ^μ) * k₂` with dominant
coweight `IsDominantCoweight μ` and `k₁, k₂ ∈ GL_n(𝒪_F)`. -/
theorem iwahori_cartan_decomposition_of_irreducible
    {F : Type*} [Field F] [ValuativeRel F] [IsDiscreteValuationRing 𝒪[F]]
    {ϖ₀ : 𝒪[F]} (hϖ₀ : Irreducible ϖ₀) {ϖ : Fˣ} (hϖ : (ϖ₀ : F) = (ϖ : F))
    (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) F) :
    ∃ (μ : CoweightLattice n) (k₁ k₂ : Matrix.GeneralLinearGroup (Fin n) F),
      IsDominantCoweight μ ∧ k₁ ∈ integralGLSubgroup F n ∧ k₂ ∈ integralGLSubgroup F n ∧
        g = k₁ * TauCeti.diagGL (fun i ↦ ϖ ^ (μ i)) * k₂ := by
  obtain ⟨w, h₁, h₂, hh₁, hh₂, hfac⟩ :=
    exists_iwahori_bruhat_decomposition_of_irreducible hϖ₀ hϖ n g
  obtain ⟨μ, σ, hdom, hμ⟩ := iwahori_cartan_exists_dominant_perm w.coweight
  have hconj : TauCeti.permutationGL (k := F) σ * TauCeti.diagGL (fun i ↦ ϖ ^ (μ i)) *
        (TauCeti.permutationGL (k := F) σ)⁻¹ = TauCeti.diagGL (fun i ↦ ϖ ^ (w.coweight i)) := by
    rw [TauCeti.permutationGL_mul_diagGL_mul_inv]
    refine congrArg TauCeti.diagGL (funext fun i ↦ ?_)
    have hperm_inv : σ (σ⁻¹ i) = i := by
      change (σ * σ⁻¹) i = i
      simp only [mul_inv_cancel, Equiv.Perm.coe_one, id_eq]
    rw [hμ (σ⁻¹ i), hperm_inv]
  have hK₁ : h₁ * TauCeti.permutationGL σ ∈ integralGLSubgroup F n :=
    (integralGLSubgroup F n).mul_mem (iwahoriSubgroup_le_integralGLSubgroup F n hh₁)
      (pivotPerm_mem_integralGLSubgroup σ)
  have hK₂ : (TauCeti.permutationGL (k := F) σ)⁻¹ * TauCeti.permutationGL w.perm * h₂ ∈
      integralGLSubgroup F n :=
    (integralGLSubgroup F n).mul_mem
      ((integralGLSubgroup F n).mul_mem
        ((integralGLSubgroup F n).inv_mem (pivotPerm_mem_integralGLSubgroup σ))
        (pivotPerm_mem_integralGLSubgroup w.perm))
      (iwahoriSubgroup_le_integralGLSubgroup F n hh₂)
  refine ⟨μ, h₁ * TauCeti.permutationGL σ,
    (TauCeti.permutationGL (k := F) σ)⁻¹ * TauCeti.permutationGL w.perm * h₂,
    hdom, hK₁, hK₂, ?_⟩
  rw [hfac, monomialGL_split, ← hconj]
  group

/-- **Cartan decomposition `GL_n(F) = K_n · diag(ϖ^μ) · K_n` over a non-archimedean local field**
with dominant coweight `IsDominantCoweight μ`. -/
theorem iwahori_cartan_decomposition
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) F) :
    ∃ (μ : CoweightLattice n) (k₁ k₂ : Matrix.GeneralLinearGroup (Fin n) F),
      IsDominantCoweight μ ∧ k₁ ∈ integralGLSubgroup F n ∧ k₂ ∈ integralGLSubgroup F n ∧
        g = k₁ * TauCeti.diagGL (fun i ↦ ϖ ^ (μ i)) * k₂ := by
  obtain ⟨ϖ₀, hϖ₀, hϖ_coe⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mp hϖ
  exact iwahori_cartan_decomposition_of_irreducible hϖ₀ hϖ_coe n g

/-- **Cartan decomposition in `monomialGL` form over a non-archimedean local field**: every
`g ∈ GL_n(F)` writes as `k₁ * monomialGL ϖ (coweightElem μ) * k₂` with `IsDominantCoweight μ` and
`k₁, k₂ ∈ GL_n(𝒪_F)`. -/
theorem iwahori_cartan_monomial_decomposition
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) F) :
    ∃ (μ : CoweightLattice n) (k₁ k₂ : Matrix.GeneralLinearGroup (Fin n) F),
      IsDominantCoweight μ ∧ k₁ ∈ integralGLSubgroup F n ∧ k₂ ∈ integralGLSubgroup F n ∧
        g = k₁ * monomialGL ϖ (coweightElem μ) * k₂ := by
  obtain ⟨μ, k₁, k₂, hdom, hk₁, hk₂, hfac⟩ := iwahori_cartan_decomposition F hϖ n g
  refine ⟨μ, k₁, k₂, hdom, hk₁, hk₂, ?_⟩
  have heq : coweightElem μ = coweightElem μ * finiteWeylElem 1 := by
    rw [finiteWeylElem_one, mul_one]
  rw [heq, monomialGL_coweightElem_mul_finiteWeylElem, map_one, mul_one, hfac]

end Cartan

end PadicGroups
