module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarBundleForm
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold

import TauCeti.Analysis.Calculus.DifferentialForm.Basic

/-!
# Pointwise Hermitian Exterior Algebra, Enoki Positivity, and Flat `ℂᵈ` Kähler Identities

This module develops the pointwise Hermitian exterior algebra on `Fin d → ℂ` and the first-order
flat Kähler identities needed for Enoki's injectivity theorem and Kodaira–Nakano–Bochner analysis:

* **Coordinate vectors, covectors, and operators**: standard real/imaginary basis vectors
  `stdRealVec`, `stdImagVec`, dual covectors `dxForm`, `dyForm`, `dzForm`, `dzBarForm`,
  left exterior multiplication `wedgeOne`, creation operators `extDz`, `extDzBar`, and interior
  contractions `intDz`, `intDzBar`, together with the complete CAR anticommutation algebra.
* **Lefschetz operators and Hermitian inner product**: the standard flat Kähler form
  `stdKahlerForm`, Lefschetz operator `lefschetzL`, dual Lefschetz operator `lefschetzLambda`,
  pointwise Hermitian inner product `hermFormInner`, adjointness `⟨L α, β⟩ = ⟨α, Λ β⟩`, and the
  pointwise commutators `[Λ, dz_a ∧ ·] = -2i ι_{∂/∂z̄_a}` and `[Λ, d z̄_a ∧ ·] = 2i ι_{∂/∂z_a}`.
* **Enoki's pointwise positivity identity**: for any `(1, 0)`-covector `α = ∑_a c_a dz_a` and any
  `(d, q)`-form `u` on `ℂᵈ`, `⟨i α ∧ ᾱ ∧ Λ u, u⟩ = |α ∧ Λ u|² ≥ 0`, with equality iff
  `α ∧ Λ u = 0`.
* **Flat `ℂᵈ` Kähler identities**: Wirtinger derivatives `wirtingerDel`, `wirtingerDelBar`, flat
  Dolbeault operators `flatDel`, `flatDelBar` (proved to agree with `TauCeti`'s `del` and
  `delBar`), formal adjoints `flatDelAdjoint`, `flatDelBarAdjoint`, `flatCodifferential`, and the
  first-order Kähler identities `[Λ, ∂] = i ∂̄^*` and `[Λ, ∂̄] = -i ∂^*`.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset Function Set Topology TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Manifold TauCeti.ComplexManifold ComplexConjugate

namespace AlgebraicGeometry.Kollar

section FlatKahlerAlgebra

/-- Standard real coordinate vector `e_a` (with `1` in slot `a`) on `Fin d → ℂ`. -/
def stdRealVec (d : ℕ) (a : Fin d) : Fin d → ℂ := Pi.single a (1 : ℂ)

/-- Standard imaginary coordinate vector `f_a = i e_a` on `Fin d → ℂ`. -/
def stdImagVec (d : ℕ) (a : Fin d) : Fin d → ℂ := Pi.single a Complex.I

/-- The `2d` real orthonormal basis vectors `(e_0, f_0, e_1, f_1, ...)` of `Fin d → ℂ`. -/
def stdRealBasisVec (d : ℕ) (r : Fin (2 * d)) : Fin d → ℂ :=
  if r.1 % 2 = 0 then stdRealVec d ⟨r.1 / 2, by omega⟩
  else stdImagVec d ⟨r.1 / 2, by omega⟩

/-- The real coordinate 1-form `dx_a : v ↦ (v_a).re` on `Fin d → ℂ`. -/
def dxForm (d : ℕ) (a : Fin d) : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Fin d → ℂ) ℂ (0 : Fin 1)
    ((Complex.ofRealCLM.comp Complex.reCLM).comp (ContinuousLinearMap.proj (R := ℝ) a))

/-- The imaginary coordinate 1-form `dy_a : v ↦ (v_a).im` on `Fin d → ℂ`. -/
def dyForm (d : ℕ) (a : Fin d) : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Fin d → ℂ) ℂ (0 : Fin 1)
    ((Complex.ofRealCLM.comp Complex.imCLM).comp (ContinuousLinearMap.proj (R := ℝ) a))

/-- The real coordinate covector dual to `stdRealBasisVec d r`. -/
def stdRealBasisForm (d : ℕ) (r : Fin (2 * d)) : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ :=
  if r.1 % 2 = 0 then dxForm d ⟨r.1 / 2, by omega⟩ else dyForm d ⟨r.1 / 2, by omega⟩

/-- The holomorphic coordinate 1-form `dz_a = dx_a + i dy_a : v ↦ v_a` on `Fin d → ℂ`. -/
def dzForm (d : ℕ) (a : Fin d) : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Fin d → ℂ) ℂ (0 : Fin 1)
    (ContinuousLinearMap.proj (R := ℝ) a)

/-- The antiholomorphic coordinate 1-form `d z̄_a = dx_a - i dy_a : v ↦ conj (v_a)`. -/
def dzBarForm (d : ℕ) (a : Fin d) : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Fin d → ℂ) ℂ (0 : Fin 1)
    (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj (R := ℝ) a))

@[simp] theorem dxForm_apply {d : ℕ} (a : Fin d) (v : Fin 1 → Fin d → ℂ) :
    dxForm d a v = ((v 0 a).re : ℂ) := rfl

@[simp] theorem dyForm_apply {d : ℕ} (a : Fin d) (v : Fin 1 → Fin d → ℂ) :
    dyForm d a v = ((v 0 a).im : ℂ) := rfl

@[simp] theorem dzForm_apply {d : ℕ} (a : Fin d) (v : Fin 1 → Fin d → ℂ) :
    dzForm d a v = v 0 a := rfl

@[simp] theorem dzBarForm_apply {d : ℕ} (a : Fin d) (v : Fin 1 → Fin d → ℂ) :
    dzBarForm d a v = conj (v 0 a) := rfl

/-- Decomposition `dz_a = dx_a + i dy_a`. -/
theorem dzForm_eq {d : ℕ} (a : Fin d) :
    dzForm d a = dxForm d a + Complex.I • dyForm d a := by
  ext v
  simp only [dzForm_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, dxForm_apply, dyForm_apply, smul_eq_mul]
  rw [mul_comm Complex.I, Complex.re_add_im]

/-- Decomposition `d z̄_a = dx_a - i dy_a`. -/
theorem dzBarForm_eq {d : ℕ} (a : Fin d) :
    dzBarForm d a = dxForm d a - Complex.I • dyForm d a := by
  ext v
  simp only [dzBarForm_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, dxForm_apply, dyForm_apply, smul_eq_mul]
  apply Complex.ext <;> simp

private lemma stdRealBasis_even {d : ℕ} (a : Fin d) :
    stdRealBasisForm d ⟨2 * a.1, by have := a.isLt; omega⟩ = dxForm d a ∧
      stdRealBasisVec d ⟨2 * a.1, by have := a.isLt; omega⟩ = stdRealVec d a := by
  have ha := a.isLt
  have hmod : (2 * a.1) % 2 = 0 := by omega
  exact ⟨by simp [stdRealBasisForm, hmod], by simp [stdRealBasisVec, hmod]⟩

private lemma stdRealBasis_odd {d : ℕ} (a : Fin d) :
    stdRealBasisForm d ⟨2 * a.1 + 1, by have := a.isLt; omega⟩ = dyForm d a ∧
      stdRealBasisVec d ⟨2 * a.1 + 1, by have := a.isLt; omega⟩ = stdImagVec d a := by
  have ha := a.isLt
  have hdiv : (⟨(2 * a.1 + 1) / 2, by omega⟩ : Fin d) = a := Fin.ext (by dsimp; omega)
  exact ⟨by simp [stdRealBasisForm, hdiv], by simp [stdRealBasisVec, hdiv]⟩

private lemma stdRealBasisForm_apply_vec {d : ℕ} (r s : Fin (2 * d)) :
    stdRealBasisForm d r ![stdRealBasisVec d s] = if r = s then 1 else 0 := by
  have hrlt := r.isLt; have hslt := s.isLt
  unfold stdRealBasisForm stdRealBasisVec stdRealVec stdImagVec
  by_cases hr : r.1 % 2 = 0 <;> by_cases hs : s.1 % 2 = 0 <;>
    by_cases hdiv : (⟨r.1 / 2, by omega⟩ : Fin d) = ⟨s.1 / 2, by omega⟩
  · have hval : r.1 / 2 = s.1 / 2 := congrArg Fin.val hdiv
    simp [hs, show r = s from Fin.ext (by omega)]
  · simp [hr, hs, show r ≠ s from fun h ↦ hdiv (by subst h; rfl), Pi.single_eq_of_ne hdiv]
  · simp [hr, hs, show r ≠ s from fun h ↦ hs (h ▸ hr), hdiv]
  · simp [hr, hs, show r ≠ s from fun h ↦ hs (h ▸ hr), Pi.single_eq_of_ne hdiv]
  · simp [hr, hs, show r ≠ s from fun h ↦ hr (h ▸ hs), hdiv]
  · simp [hr, hs, show r ≠ s from fun h ↦ hr (h ▸ hs), Pi.single_eq_of_ne hdiv]
  · have hval : r.1 / 2 = s.1 / 2 := congrArg Fin.val hdiv
    simp [hs, show r = s from Fin.ext (by omega)]
  · simp [hr, hs, show r ≠ s from fun h ↦ hdiv (by subst h; rfl), Pi.single_eq_of_ne hdiv]

private lemma vec_eq_sum_stdReal_stdImag {d : ℕ} (v : Fin d → ℂ) :
    v = ∑ a : Fin d, ((v a).re • stdRealVec d a + (v a).im • stdImagVec d a) := by
  ext b
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, stdRealVec, stdImagVec,
    Complex.real_smul]
  rw [Finset.sum_eq_single b]
  · simp [Complex.re_add_im]
  · intro a _ hab; simp [Pi.single_eq_of_ne hab.symm]
  · intro hb; exact absurd (Finset.mem_univ b) hb

private lemma add_conj_eq (z : ℂ) : z + conj z = 2 * (z.re : ℂ) := by
  apply Complex.ext
  · simp; ring
  · simp

private lemma sub_conj_eq (z : ℂ) : z - conj z = 2 * Complex.I * (z.im : ℂ) := by
  apply Complex.ext
  · simp
  · simp; ring

/-- Left exterior multiplication `β ↦ η ∧ β` by a `ℂ`-valued 1-form `η`, landing directly in
`Fin (k + 1)`-forms. -/
def wedgeOne {d k : ℕ} (η : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :
    ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) where
  toFun β := ContinuousAlternatingMap.alternatizeUncurryFin
    (((ContinuousLinearMap.toSpanSingleton ℂ β).restrictScalars ℝ).comp
      ((ContinuousAlternatingMap.ofSubsingleton ℝ (Fin d → ℂ) ℂ (0 : Fin 1)).symm η))
  map_add' β₁ β₂ := by
    ext v
    simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousAlternatingMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, smul_add, Finset.sum_add_distrib]
  map_smul' c β := by
    ext v
    simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, RingHom.id_apply, Finset.mul_sum, zsmul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Evaluation formula for `wedgeOne η β`. -/
theorem wedgeOne_apply {d k : ℕ} (η : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)
    (β : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (v : Fin (k + 1) → Fin d → ℂ) :
    wedgeOne η β v = ∑ i : Fin (k + 1), (-1 : ℂ) ^ (i : ℕ) * η ![v i] * β (i.removeNth v) := by
  simp only [wedgeOne, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousAlternatingMap.smul_apply, zsmul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h0 : ((ContinuousAlternatingMap.ofSubsingleton ℝ (Fin d → ℂ) ℂ (0 : Fin 1)).symm η) (v i) =
      η ![v i] := by
    change η (fun _ ↦ v i) = η ![v i]; congr 1; ext j; fin_cases j; rfl
  rw [h0]; push_cast; ring

/-- Additivity of `wedgeOne` in the 1-form argument. -/
theorem wedgeOne_add_left {d k : ℕ} (η₁ η₂ : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)
    (β : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    wedgeOne (η₁ + η₂) β = wedgeOne η₁ β + wedgeOne η₂ β := by
  ext v
  simp only [wedgeOne_apply, ContinuousAlternatingMap.add_apply, add_mul, mul_add,
    Finset.sum_add_distrib]

/-- Scalar homogeneity of `wedgeOne` in the 1-form argument. -/
theorem wedgeOne_smul_left {d k : ℕ} (c : ℂ) (η : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)
    (β : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    wedgeOne (c • η) β = c • wedgeOne η β := by
  ext v
  simp only [wedgeOne_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Finite-sum linearity of `wedgeOne` in the 1-form argument. -/
theorem wedgeOne_sum_left {ι : Type*} {d k : ℕ} (s : Finset ι)
    (f : ι → (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) (β : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    wedgeOne (∑ i ∈ s, f i) β = ∑ i ∈ s, wedgeOne (f i) β := by
  classical
  induction s using Finset.induction with
  | empty => ext v; simp [wedgeOne_apply]
  | insert a t ha ih => rw [Finset.sum_insert ha, wedgeOne_add_left, ih, Finset.sum_insert ha]

/-- Contraction of `η ∧ β` for a 0-form `β`. -/
theorem curryLeft_wedgeOne_zero {d : ℕ} (η : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)
    (β : (Fin d → ℂ) [⋀^Fin 0]→L[ℝ] ℂ) (u : Fin d → ℂ) :
    (wedgeOne η β).curryLeft u = η ![u] • β := by
  ext v
  rw [ContinuousAlternatingMap.curryLeft_apply_apply, wedgeOne_apply, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.cons_val_zero,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  exact congrArg (η ![u] * β ·) (Subsingleton.elim _ _)

/-- Graded Leibniz rule for contracting `η ∧ β` with a vector `u`. -/
theorem curryLeft_wedgeOne {d k : ℕ} (η : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)
    (β : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) (u : Fin d → ℂ) :
    (wedgeOne η β).curryLeft u = η ![u] • β - wedgeOne η (β.curryLeft u) := by
  ext v
  simp only [ContinuousAlternatingMap.curryLeft_apply_apply, wedgeOne_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  conv_lhs => rw [Fin.sum_univ_succ]
  have h0 : (0 : Fin (k + 2)).removeNth (Matrix.vecCons u v) = v := by
    ext i; simp [Fin.removeNth]
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.cons_val_zero, h0, Fin.val_succ,
    Matrix.cons_val_succ]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrm : j.succ.removeNth (Matrix.vecCons u v) = Matrix.vecCons u (j.removeNth v) := by
    ext i
    cases i using Fin.cases with
    | zero => simp [Fin.removeNth, Fin.succAbove]
    | succ m => simp [Fin.removeNth, Fin.succ_succAbove_succ]
  rw [hrm, pow_succ]; ring

/-- Anticommutativity of exterior multiplication by two 1-forms. -/
theorem wedgeOne_anticomm {d : ℕ} (η₁ η₂ : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :
    ∀ {k : ℕ} (β : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ),
      wedgeOne η₁ (wedgeOne η₂ β) = -wedgeOne η₂ (wedgeOne η₁ β)
  | 0, β => by
    ext v
    have hv : v = Matrix.vecCons (v 0) (Fin.tail v) := (Matrix.cons_head_tail v).symm
    rw [hv, ContinuousAlternatingMap.neg_apply]
    have h1 := congrArg (fun A : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ ↦ A (Fin.tail v))
      (curryLeft_wedgeOne η₁ (wedgeOne η₂ β) (v 0))
    have h2 := congrArg (fun A : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ ↦ A (Fin.tail v))
      (curryLeft_wedgeOne η₂ (wedgeOne η₁ β) (v 0))
    rw [curryLeft_wedgeOne_zero] at h1 h2
    simp only [ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, map_smul, smul_eq_mul] at h1 h2
    rw [h1, h2]; ring
  | k + 1, β => by
    ext v
    have hv : v = Matrix.vecCons (v 0) (Fin.tail v) := (Matrix.cons_head_tail v).symm
    rw [hv, ContinuousAlternatingMap.neg_apply]
    have h1 : (wedgeOne η₁ (wedgeOne η₂ β)).curryLeft (v 0) =
        η₁ ![v 0] • wedgeOne η₂ β - η₂ ![v 0] • wedgeOne η₁ β -
          wedgeOne η₂ (wedgeOne η₁ (β.curryLeft (v 0))) := by
      rw [curryLeft_wedgeOne, curryLeft_wedgeOne, map_sub, map_smul,
        wedgeOne_anticomm η₁ η₂ (β.curryLeft (v 0))]
      abel
    have h2 : (wedgeOne η₂ (wedgeOne η₁ β)).curryLeft (v 0) =
        η₂ ![v 0] • wedgeOne η₁ β - η₁ ![v 0] • wedgeOne η₂ β +
          wedgeOne η₂ (wedgeOne η₁ (β.curryLeft (v 0))) := by
      rw [curryLeft_wedgeOne, curryLeft_wedgeOne, map_sub, map_smul]; abel
    have h1v := congrArg (fun A : (Fin d → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ ↦ A (Fin.tail v)) h1
    have h2v := congrArg (fun A : (Fin d → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ ↦ A (Fin.tail v)) h2
    simp only [ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul] at h1v h2v
    rw [h1v, h2v]; ring

/-- Exterior multiplication `dz_a ∧ ·` on `Fin d → ℂ`. -/
def extDz {d k : ℕ} (a : Fin d) :
    ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :=
  wedgeOne (dzForm d a)

/-- Exterior multiplication `d z̄_a ∧ ·` on `Fin d → ℂ`. -/
def extDzBar {d k : ℕ} (a : Fin d) :
    ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :=
  wedgeOne (dzBarForm d a)

/-- Holomorphic interior contraction `ι_{∂/∂z_a} = (1/2)(ι_{e_a} - i ι_{f_a})`. -/
def intDz {d k : ℕ} (a : Fin d) :
    ((Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) where
  toFun β := (1 / 2 : ℂ) • (β.curryLeft (stdRealVec d a) -
    Complex.I • β.curryLeft (stdImagVec d a))
  map_add' _ _ := by ext v; simp; ring
  map_smul' _ _ := by ext v; simp; ring

/-- Antiholomorphic interior contraction `ι_{∂/∂z̄_a} = (1/2)(ι_{e_a} + i ι_{f_a})`. -/
def intDzBar {d k : ℕ} (a : Fin d) :
    ((Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) where
  toFun β := (1 / 2 : ℂ) • (β.curryLeft (stdRealVec d a) +
    Complex.I • β.curryLeft (stdImagVec d a))
  map_add' _ _ := by ext v; simp; ring
  map_smul' _ _ := by ext v; simp; ring

@[simp] theorem extDz_apply {d k : ℕ} (a : Fin d) (β : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    extDz a β = wedgeOne (dzForm d a) β := rfl

@[simp] theorem extDzBar_apply {d k : ℕ} (a : Fin d) (β : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    extDzBar a β = wedgeOne (dzBarForm d a) β := rfl

theorem intDz_apply {d k : ℕ} (a : Fin d) (β : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ)
    (v : Fin k → Fin d → ℂ) :
    intDz a β v = (1 / 2 : ℂ) * (β (Matrix.vecCons (stdRealVec d a) v) -
      Complex.I * β (Matrix.vecCons (stdImagVec d a) v)) := rfl

theorem intDzBar_apply {d k : ℕ} (a : Fin d) (β : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ)
    (v : Fin k → Fin d → ℂ) :
    intDzBar a β v = (1 / 2 : ℂ) * (β (Matrix.vecCons (stdRealVec d a) v) +
      Complex.I * β (Matrix.vecCons (stdImagVec d a) v)) := rfl

private lemma curryLeft_anticomm {d k : ℕ} (β : (Fin d → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ)
    (u w : Fin d → ℂ) : (β.curryLeft u).curryLeft w = -(β.curryLeft w).curryLeft u := by
  ext v
  simp only [ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousAlternatingMap.neg_apply]
  have h01 : (0 : Fin (k + 2)) ≠ 1 := Fin.ne_of_val_ne Nat.zero_ne_one
  have h := β.toAlternatingMap.map_swap (Matrix.vecCons w (Matrix.vecCons u v)) h01
  have hsw : (Matrix.vecCons w (Matrix.vecCons u v)) ∘ Equiv.swap (0 : Fin (k + 2)) 1 =
      Matrix.vecCons u (Matrix.vecCons w v) := by
    ext i
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      cases j using Fin.cases with
      | zero => simp
      | succ m =>
        have h1 : m.succ.succ ≠ (0 : Fin (k + 2)) := Fin.succ_ne_zero _
        have h2 : m.succ.succ ≠ (1 : Fin (k + 2)) := by
          intro heq; exact Fin.succ_ne_zero m (Fin.succ_injective _ heq)
        simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  rw [hsw] at h
  exact h

private lemma intComb_anticomm {d k : ℕ} (s₁ s₂ : ℂ) (a b : Fin d)
    (β : (Fin d → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) :
    (1 / 2 : ℂ) • ((((1 / 2 : ℂ) • (β.curryLeft (stdRealVec d b) +
        s₂ • β.curryLeft (stdImagVec d b))).curryLeft (stdRealVec d a)) +
      s₁ • (((1 / 2 : ℂ) • (β.curryLeft (stdRealVec d b) +
        s₂ • β.curryLeft (stdImagVec d b))).curryLeft (stdImagVec d a))) =
    -((1 / 2 : ℂ) • ((((1 / 2 : ℂ) • (β.curryLeft (stdRealVec d a) +
        s₁ • β.curryLeft (stdImagVec d a))).curryLeft (stdRealVec d b)) +
      s₂ • (((1 / 2 : ℂ) • (β.curryLeft (stdRealVec d a) +
        s₁ • β.curryLeft (stdImagVec d a))).curryLeft (stdImagVec d b)))) := by
  ext v
  have h1 := congrArg (fun A : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ ↦ A v)
    (curryLeft_anticomm β (stdRealVec d b) (stdRealVec d a))
  have h2 := congrArg (fun A : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ ↦ A v)
    (curryLeft_anticomm β (stdRealVec d b) (stdImagVec d a))
  have h3 := congrArg (fun A : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ ↦ A v)
    (curryLeft_anticomm β (stdImagVec d b) (stdRealVec d a))
  have h4 := congrArg (fun A : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ ↦ A v)
    (curryLeft_anticomm β (stdImagVec d b) (stdImagVec d a))
  simp only [ContinuousAlternatingMap.curryLeft_apply_apply,
    ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]; ring

/-- Anticommutativity of holomorphic contractions. -/
theorem intDz_intDz_anticomm {d k : ℕ} (a b : Fin d) (β : (Fin d → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) :
    intDz a (intDz b β) = -intDz b (intDz a β) := by
  simpa only [intDz, LinearMap.coe_mk, AddHom.coe_mk, neg_smul, ← sub_eq_add_neg] using
    intComb_anticomm (-Complex.I) (-Complex.I) a b β

/-- Anticommutativity of antiholomorphic contractions. -/
theorem intDzBar_intDzBar_anticomm {d k : ℕ} (a b : Fin d)
    (β : (Fin d → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) :
    intDzBar a (intDzBar b β) = -intDzBar b (intDzBar a β) :=
  intComb_anticomm Complex.I Complex.I a b β

/-- Anticommutativity of holomorphic and antiholomorphic contractions. -/
theorem intDz_intDzBar_anticomm {d k : ℕ} (a b : Fin d)
    (β : (Fin d → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) :
    intDz a (intDzBar b β) = -intDzBar b (intDz a β) := by
  simpa only [intDz, intDzBar, LinearMap.coe_mk, AddHom.coe_mk, neg_smul, ← sub_eq_add_neg] using
    intComb_anticomm (-Complex.I) Complex.I a b β

private lemma intSigned_wedgeOne {d k : ℕ} (s : ℂ) (a : Fin d)
    (η : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) (β : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    (1 / 2 : ℂ) • ((wedgeOne η β).curryLeft (stdRealVec d a) +
        s • (wedgeOne η β).curryLeft (stdImagVec d a)) +
      wedgeOne η ((1 / 2 : ℂ) • (β.curryLeft (stdRealVec d a) +
        s • β.curryLeft (stdImagVec d a))) =
      ((1 / 2 : ℂ) * (η ![stdRealVec d a] + s * η ![stdImagVec d a])) • β := by
  simp only [curryLeft_wedgeOne, map_smul, map_add]
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

private lemma intSigned_wedgeOne_zero {d : ℕ} (s : ℂ) (a : Fin d)
    (η : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) (β : (Fin d → ℂ) [⋀^Fin 0]→L[ℝ] ℂ) :
    (1 / 2 : ℂ) • ((wedgeOne η β).curryLeft (stdRealVec d a) +
        s • (wedgeOne η β).curryLeft (stdImagVec d a)) =
      ((1 / 2 : ℂ) * (η ![stdRealVec d a] + s * η ![stdImagVec d a])) • β := by
  simp only [curryLeft_wedgeOne_zero]
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

private lemma car_pairing_dz {d : ℕ} (a b : Fin d) :
    (1 / 2 : ℂ) * (dzForm d b ![stdRealVec d a] + (-Complex.I) * dzForm d b ![stdImagVec d a]) =
      if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst h
    simp only [↓reduceIte, dzForm_apply, Matrix.cons_val_zero, stdRealVec, stdImagVec,
      Pi.single_eq_same, neg_mul, Complex.I_mul_I]
    ring
  · simp [h, stdRealVec, stdImagVec]

private lemma car_pairing_dzBar {d : ℕ} (a b : Fin d) :
    (1 / 2 : ℂ) * (dzBarForm d b ![stdRealVec d a] + Complex.I * dzBarForm d b ![stdImagVec d a]) =
      if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst h
    simp only [↓reduceIte, dzBarForm_apply, Matrix.cons_val_zero, stdRealVec, stdImagVec,
      Pi.single_eq_same, map_one, Complex.conj_I, mul_neg, Complex.I_mul_I]
    ring
  · simp [h, stdRealVec, stdImagVec]

private lemma car_pairing_mixed_dzBar {d : ℕ} (a b : Fin d) :
    (1 / 2 : ℂ) *
      (dzBarForm d b ![stdRealVec d a] + (-Complex.I) * dzBarForm d b ![stdImagVec d a]) = 0 := by
  by_cases h : a = b
  · subst h
    simp only [dzBarForm_apply, Matrix.cons_val_zero, stdRealVec, stdImagVec, Pi.single_eq_same,
      map_one, Complex.conj_I, neg_mul, mul_neg, Complex.I_mul_I]
    ring
  · simp [stdRealVec, stdImagVec, Pi.single_eq_of_ne (Ne.symm h)]

private lemma car_pairing_mixed_dz {d : ℕ} (a b : Fin d) :
    (1 / 2 : ℂ) *
      (dzForm d b ![stdRealVec d a] + Complex.I * dzForm d b ![stdImagVec d a]) = 0 := by
  by_cases h : a = b
  · subst h
    simp only [dzForm_apply, Matrix.cons_val_zero, stdRealVec, stdImagVec, Pi.single_eq_same,
      Complex.I_mul_I]
    ring
  · simp [stdRealVec, stdImagVec, Pi.single_eq_of_ne (Ne.symm h)]

private lemma intDz_eq_signed {d k : ℕ} (a : Fin d) (β : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    intDz a β = (1 / 2 : ℂ) • (β.curryLeft (stdRealVec d a) +
      (-Complex.I) • β.curryLeft (stdImagVec d a)) := by
  ext v; simp [intDz_apply]; ring

private lemma intDzBar_eq_signed {d k : ℕ} (a : Fin d) (β : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    intDzBar a β = (1 / 2 : ℂ) • (β.curryLeft (stdRealVec d a) +
      Complex.I • β.curryLeft (stdImagVec d a)) := rfl

/-- Holomorphic CAR anticommutation relation `{ι_{∂/∂z_a}, dz_b ∧ ·} = δ_{ab}` in degree `k + 1`. -/
theorem intDz_extDz_add_extDz_intDz {d k : ℕ} (a b : Fin d)
    (β : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    intDz a (extDz b β) + extDz b (intDz a β) = if a = b then β else 0 := by
  rw [intDz_eq_signed, intDz_eq_signed, extDz_apply, extDz_apply, intSigned_wedgeOne,
    car_pairing_dz]
  split_ifs <;> (ext v; simp)

/-- Holomorphic CAR relation on `0`-forms: `ι_{∂/∂z_a}(dz_b ∧ β) = δ_{ab} β`. -/
theorem intDz_extDz_zero {d : ℕ} (a b : Fin d) (β : (Fin d → ℂ) [⋀^Fin 0]→L[ℝ] ℂ) :
    intDz a (extDz b β) = if a = b then β else 0 := by
  rw [intDz_eq_signed, extDz_apply, intSigned_wedgeOne_zero, car_pairing_dz]
  split_ifs <;> (ext v; simp)

/-- Antiholomorphic CAR relation `{ι_{∂/∂z̄_a}, d z̄_b ∧ ·} = δ_{ab}` in degree `k + 1`. -/
theorem intDzBar_extDzBar_add_extDzBar_intDzBar {d k : ℕ} (a b : Fin d)
    (β : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    intDzBar a (extDzBar b β) + extDzBar b (intDzBar a β) = if a = b then β else 0 := by
  rw [intDzBar_eq_signed, intDzBar_eq_signed, extDzBar_apply, extDzBar_apply, intSigned_wedgeOne,
    car_pairing_dzBar]
  split_ifs <;> (ext v; simp)

/-- Antiholomorphic CAR relation on `0`-forms: `ι_{∂/∂z̄_a}(d z̄_b ∧ β) = δ_{ab} β`. -/
theorem intDzBar_extDzBar_zero {d : ℕ} (a b : Fin d) (β : (Fin d → ℂ) [⋀^Fin 0]→L[ℝ] ℂ) :
    intDzBar a (extDzBar b β) = if a = b then β else 0 := by
  rw [intDzBar_eq_signed, extDzBar_apply, intSigned_wedgeOne_zero, car_pairing_dzBar]
  split_ifs <;> (ext v; simp)

/-- Mixed CAR anticommutation `{ι_{∂/∂z_a}, d z̄_b ∧ ·} = 0`. -/
theorem intDz_extDzBar_add_extDzBar_intDz {d k : ℕ} (a b : Fin d)
    (β : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    intDz a (extDzBar b β) + extDzBar b (intDz a β) = 0 := by
  rw [intDz_eq_signed, intDz_eq_signed, extDzBar_apply, extDzBar_apply, intSigned_wedgeOne,
    car_pairing_mixed_dzBar]
  ext v; simp

/-- Mixed CAR relation on `0`-forms: `ι_{∂/∂z_a}(d z̄_b ∧ β) = 0`. -/
theorem intDz_extDzBar_zero {d : ℕ} (a b : Fin d) (β : (Fin d → ℂ) [⋀^Fin 0]→L[ℝ] ℂ) :
    intDz a (extDzBar b β) = 0 := by
  rw [intDz_eq_signed, extDzBar_apply, intSigned_wedgeOne_zero, car_pairing_mixed_dzBar]
  ext v; simp

/-- Mixed CAR anticommutation `{ι_{∂/∂z̄_a}, dz_b ∧ ·} = 0`. -/
theorem intDzBar_extDz_add_extDz_intDzBar {d k : ℕ} (a b : Fin d)
    (β : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    intDzBar a (extDz b β) + extDz b (intDzBar a β) = 0 := by
  rw [intDzBar_eq_signed, intDzBar_eq_signed, extDz_apply, extDz_apply, intSigned_wedgeOne,
    car_pairing_mixed_dz]
  ext v; simp

/-- Mixed CAR relation on `0`-forms: `ι_{∂/∂z̄_a}(dz_b ∧ β) = 0`. -/
theorem intDzBar_extDz_zero {d : ℕ} (a b : Fin d) (β : (Fin d → ℂ) [⋀^Fin 0]→L[ℝ] ℂ) :
    intDzBar a (extDz b β) = 0 := by
  rw [intDzBar_eq_signed, extDz_apply, intSigned_wedgeOne_zero, car_pairing_mixed_dz]
  ext v; simp

/-- The standard flat Kähler 2-form `ω₀ = (i/2) ∑_a dz_a ∧ d z̄_a = ∑_a dx_a ∧ dy_a` on `ℂᵈ`. -/
def stdKahlerForm (d : ℕ) : (Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℂ :=
  ∑ a : Fin d, (Complex.I / 2) • extDz a (dzBarForm d a)

/-- Explicit formula for `stdKahlerForm d ![u, v] = ∑_a (Re(u_a) Im(v_a) - Im(u_a) Re(v_a))`. -/
theorem stdKahlerForm_apply {d : ℕ} (u v : Fin d → ℂ) :
    stdKahlerForm d ![u, v] =
      ∑ a : Fin d, (((u a).re * (v a).im - (u a).im * (v a).re : ℝ) : ℂ) := by
  simp only [stdKahlerForm, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, extDz_apply, wedgeOne_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fin.sum_univ_two]
  have hrm0 : (0 : Fin 2).removeNth ![u, v] 0 = v := rfl
  have hrm1 : (1 : Fin 2).removeNth ![u, v] 0 = u := rfl
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, dzForm_apply, dzBarForm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, hrm0, hrm1]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- The Lefschetz operator `L = ω₀ ∧ · = (i/2) ∑_a (dz_a ∧ ·) ∘ (d z̄_a ∧ ·)` on `Fin d → ℂ`. -/
def lefschetzL {d k : ℕ} :
    ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin d → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) :=
  ∑ a : Fin d, (Complex.I / 2) • ((extDz a).comp (extDzBar a))

/-- The dual Lefschetz operator `Λ = L^* = -2i ∑_a ι_{∂/∂z̄_a} ∘ ι_{∂/∂z_a}` on `Fin d → ℂ`. -/
def lefschetzLambda {d k : ℕ} :
    ((Fin d → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :=
  ∑ a : Fin d, (-2 * Complex.I) • ((intDzBar a).comp (intDz a))

@[simp] theorem lefschetzL_apply {d k : ℕ} (β : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    lefschetzL β = ∑ a : Fin d, (Complex.I / 2) • extDz a (extDzBar a β) := by
  simp [lefschetzL]

@[simp] theorem lefschetzLambda_apply {d k : ℕ} (β : (Fin d → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) :
    lefschetzLambda β = ∑ a : Fin d, (-2 * Complex.I) • intDzBar a (intDz a β) := by
  ext v; simp [lefschetzLambda]

/-- Coordinate representation of a `ℂ`-valued `k`-form on `Fin d → ℂ` in the standard real
orthonormal basis, indexed by `k`-element subsets of `Fin (2 * d)`. -/
def formCoords (d k : ℕ) :
    ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ]
      EuclideanSpace ℂ {S : Finset (Fin (2 * d)) // S ∈ Finset.powersetCard k Finset.univ} where
  toFun β := WithLp.toLp 2 fun S ↦
    β (fun i ↦ stdRealBasisVec d (S.1.orderEmbOfFin (Finset.mem_powersetCard.1 S.2).2 i))
  map_add' _ _ := by ext S; rfl
  map_smul' _ _ := by ext S; rfl

/-- Standard pointwise Hermitian inner product on `ℂ`-valued `k`-forms on `Fin d → ℂ`
(conjugate-linear in the first argument, linear in the second). -/
def hermFormInner {d k : ℕ} (α β : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) : ℂ :=
  inner ℂ (formCoords d k α) (formCoords d k β)

/-- Squared Hermitian pointwise norm `|α|²` of a `ℂ`-valued `k`-form on `Fin d → ℂ`. -/
def hermFormNormSq {d k : ℕ} (α : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) : ℝ :=
  ‖formCoords d k α‖ ^ 2

theorem hermFormInner_self {d k : ℕ} (α : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    hermFormInner α α = (hermFormNormSq α : ℂ) := by
  simp [hermFormInner, hermFormNormSq, inner_self_eq_norm_sq_to_K]

private def evalOnSet {d k : ℕ} (β : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ)
    (S : Finset (Fin (2 * d))) : ℂ :=
  if h : S.card = k then β (fun i ↦ stdRealBasisVec d (S.orderEmbOfFin h i)) else 0

private lemma hermFormInner_eq_sum {d k : ℕ} (α β : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    hermFormInner α β =
      ∑ S ∈ Finset.powersetCard k Finset.univ, evalOnSet β S * conj (evalOnSet α S) := by
  simp only [hermFormInner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, formCoords,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.star_apply, star_def]
  rw [Finset.sum_subtype (Finset.powersetCard k Finset.univ) (fun _ ↦ Iff.rfl)
    (fun S ↦ evalOnSet β S * conj (evalOnSet α S))]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hcard : S.1.card = k := (Finset.mem_powersetCard.1 S.2).2
  simp [evalOnSet, hcard]

/-- Positive definiteness of `hermFormNormSq`: `|α|² = 0 ↔ α = 0`. -/
theorem hermFormNormSq_eq_zero_iff {d k : ℕ} (α : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    hermFormNormSq α = 0 ↔ α = 0 := by
  rw [hermFormNormSq, sq_eq_zero_iff, norm_eq_zero]
  constructor
  · intro h
    have hbasis (idx : Fin k → Fin (2 * d)) : α (fun i ↦ stdRealBasisVec d (idx i)) = 0 := by
      by_cases hinj : Injective idx
      · let S : Finset (Fin (2 * d)) := Finset.univ.image idx
        have hcard : S.card = k := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
        have hSmem : S ∈ Finset.powersetCard k Finset.univ :=
          Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩
        let e : Fin k ≃ Fin k := Equiv.ofBijective
          (fun i ↦ (S.orderIsoOfFin hcard).symm
            ⟨idx i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
          (Finite.injective_iff_bijective.1 fun i j hij ↦
            hinj (congrArg Subtype.val ((S.orderIsoOfFin hcard).symm.injective hij)))
        have hperm : (fun i ↦ stdRealBasisVec d (idx i)) =
            (fun i ↦ stdRealBasisVec d (S.orderEmbOfFin hcard i)) ∘ e := by
          ext i
          have he : S.orderEmbOfFin hcard (e i) = idx i := congrArg Subtype.val
            ((S.orderIsoOfFin hcard).apply_symm_apply
              ⟨idx i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
          exact congrArg (fun r ↦ stdRealBasisVec d r _) he.symm
        change α.toAlternatingMap (fun i ↦ stdRealBasisVec d (idx i)) = 0
        rw [hperm, α.toAlternatingMap.map_perm]
        have hcoord : α.toAlternatingMap (fun i ↦ stdRealBasisVec d (S.orderEmbOfFin hcard i)) =
            0 := congrArg (fun x ↦ x ⟨S, hSmem⟩) h
        rw [hcoord, smul_zero]
      · rw [Injective] at hinj; push Not at hinj
        obtain ⟨i, j, hij, hne⟩ := hinj
        exact α.map_eq_zero_of_eq _ (congrArg (stdRealBasisVec d) hij) hne
    ext v
    have hv (i : Fin k) : v i = ∑ r : Fin (2 * d),
        ((stdRealBasisForm d r ![v i]).re) • stdRealBasisVec d r := by
      let e : Fin d × Fin 2 ≃ Fin (2 * d) := finProdFinEquiv.trans (finCongr (Nat.mul_comm d 2))
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      conv_lhs => rw [vec_eq_sum_stdReal_stdImag (v i)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Fin.sum_univ_two]
      have ha := a.isLt
      have he0 : e (a, 0) = ⟨2 * a.1, by omega⟩ := by ext; simp [e, finProdFinEquiv]
      have he1 : e (a, 1) = ⟨2 * a.1 + 1, by omega⟩ := by ext; simp [e, finProdFinEquiv]; omega
      rw [he0, he1, (stdRealBasis_even a).1, (stdRealBasis_even a).2,
        (stdRealBasis_odd a).1, (stdRealBasis_odd a).2]
      simp
    have hcomp : v = fun i ↦ ∑ r : Fin (2 * d),
        ((stdRealBasisForm d r ![v i]).re) • stdRealBasisVec d r := funext hv
    change α.toContinuousMultilinearMap v = 0
    rw [hcomp, α.toContinuousMultilinearMap.map_sum_finset]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    rw [α.toContinuousMultilinearMap.map_smul_univ]
    change _ • α (fun i ↦ stdRealBasisVec d (idx i)) = 0
    rw [hbasis idx, smul_zero]
  · intro h; subst h; simp

private lemma hermFormInner_wedgeOne_basis {d k : ℕ} (r : Fin (2 * d))
    (α : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (β : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    hermFormInner (wedgeOne (stdRealBasisForm d r) α) β =
      hermFormInner α (β.curryLeft (stdRealBasisVec d r)) := by
  classical
  rw [hermFormInner_eq_sum, hermFormInner_eq_sum,
    ← Finset.sum_filter_add_sum_filter_not (Finset.powersetCard (k + 1) Finset.univ) (r ∈ ·),
    ← Finset.sum_filter_add_sum_filter_not (Finset.powersetCard k Finset.univ) (r ∈ ·)]
  have hLHS0 : ∑ S ∈ (Finset.powersetCard (k + 1) Finset.univ).filter (fun S ↦ r ∉ S),
      evalOnSet β S * conj (evalOnSet (wedgeOne (stdRealBasisForm d r) α) S) = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hrS : r ∉ S := (Finset.mem_filter.1 hS).2
    have hcard : S.card = k + 1 := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hS).1).2
    have hw : evalOnSet (wedgeOne (stdRealBasisForm d r) α) S = 0 := by
      simp only [evalOnSet, hcard, ↓reduceDIte, wedgeOne_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : r ≠ S.orderEmbOfFin hcard i := fun h ↦ hrS (h ▸ Finset.orderEmbOfFin_mem S hcard i)
      rw [stdRealBasisForm_apply_vec, ite_eq_right_iff.2 fun h ↦ absurd h hne, mul_zero, zero_mul]
    rw [hw, map_zero, mul_zero]
  have hRHS0 : ∑ T ∈ (Finset.powersetCard k Finset.univ).filter (r ∈ ·),
      evalOnSet (β.curryLeft (stdRealBasisVec d r)) T * conj (evalOnSet α T) = 0 := by
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    have hrT : r ∈ T := (Finset.mem_filter.1 hT).2
    have hcard : T.card = k := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hT).1).2
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, T.orderEmbOfFin hcard i₀ = r := by
      rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact hrT
    have hcur : evalOnSet (β.curryLeft (stdRealBasisVec d r)) T = 0 := by
      simp only [evalOnSet, hcard, ↓reduceDIte, ContinuousAlternatingMap.curryLeft_apply_apply]
      exact β.map_eq_zero_of_eq _ (i := 0) (j := i₀.succ) (by simp [hi₀]) (Fin.succ_ne_zero i₀).symm
    rw [hcur, zero_mul]
  rw [hLHS0, add_zero, hRHS0, zero_add]
  refine Finset.sum_bij (fun S _ ↦ S.erase r) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
    exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem hS.2, hS.1.2]; omega⟩,
      Finset.notMem_erase r S⟩
  · intro S₁ hS₁ S₂ hS₂ hEq
    rw [← Finset.insert_erase (Finset.mem_filter.1 hS₁).2,
      ← Finset.insert_erase (Finset.mem_filter.1 hS₂).2, hEq]
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    refine ⟨insert r T, ?_, Finset.erase_insert hT.2⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hT.2, hT.1.2]⟩,
      Finset.mem_insert_self r T⟩
  · intro S hS
    have hrS : r ∈ S := (Finset.mem_filter.1 hS).2
    have hcard : S.card = k + 1 := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hS).1).2
    have hcard' : (S.erase r).card = k := by rw [Finset.card_erase_of_mem hrS, hcard]; omega
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (k + 1), S.orderEmbOfFin hcard i₀ = r := by
      rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact hrS
    have hrm_emb : i₀.removeNth (S.orderEmbOfFin hcard) = (S.erase r).orderEmbOfFin hcard' := by
      have hmono : StrictMono (i₀.removeNth (S.orderEmbOfFin hcard)) := fun a b hab ↦
        (S.orderEmbOfFin hcard).strictMono ((Fin.strictMono_succAbove i₀) hab)
      have hmem (j : Fin k) : i₀.removeNth (S.orderEmbOfFin hcard) j ∈ S.erase r :=
        Finset.mem_erase.2 ⟨fun h ↦ Fin.succAbove_ne i₀ j
            ((S.orderEmbOfFin hcard).injective (h.trans hi₀.symm)),
          Finset.orderEmbOfFin_mem S hcard _⟩
      exact funext fun j ↦ congrFun (Finset.orderEmbOfFin_unique hcard' hmem hmono) j
    have hw : evalOnSet (wedgeOne (stdRealBasisForm d r) α) S =
        (-1 : ℂ) ^ (i₀ : ℕ) * evalOnSet α (S.erase r) := by
      simp only [evalOnSet, hcard, hcard', ↓reduceDIte, wedgeOne_apply]
      rw [Finset.sum_eq_single i₀]
      · rw [hi₀, stdRealBasisForm_apply_vec]
        simp only [↓reduceIte, mul_one]
        congr 2; ext i : 1; exact congrArg (stdRealBasisVec d) (congrFun hrm_emb i)
      · intro j _ hji
        have hne : r ≠ S.orderEmbOfFin hcard j :=
          fun h ↦ hji ((S.orderEmbOfFin hcard).injective (h.symm.trans hi₀.symm))
        rw [stdRealBasisForm_apply_vec, ite_eq_right_iff.2 fun h ↦ absurd h hne, mul_zero,
          zero_mul]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hcur : evalOnSet (β.curryLeft (stdRealBasisVec d r)) (S.erase r) =
        (-1 : ℂ) ^ (i₀ : ℕ) * evalOnSet β S := by
      simp only [evalOnSet, hcard, hcard', ↓reduceDIte]
      have hins : (fun i ↦ stdRealBasisVec d (S.orderEmbOfFin hcard i)) =
          i₀.insertNth (stdRealBasisVec d r)
            (fun i ↦ stdRealBasisVec d ((S.erase r).orderEmbOfFin hcard' i)) := by
        ext j
        by_cases hj : j = i₀
        · subst hj; simp [hi₀]
        · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hj
          simp only [Fin.insertNth_apply_succAbove]
          exact congrArg (fun x ↦ stdRealBasisVec d x _) (congrFun hrm_emb m)
      rw [hins, β.map_insertNth']
      simp only [ContinuousAlternatingMap.curryLeft_apply_apply, zsmul_eq_mul]
      have hsign : ((-1 : ℂ) ^ (i₀ : ℕ)) * ((-1 : ℂ) ^ (i₀ : ℕ)) = 1 := by
        rw [← mul_pow]; norm_num
      push_cast
      linear_combination (β (Matrix.vecCons (stdRealBasisVec d r)
        fun i ↦ stdRealBasisVec d ((S.erase r).orderEmbOfFin hcard' i))) * hsign.symm
    rw [hw, hcur, map_mul]
    have hconj_sign : conj ((-1 : ℂ) ^ (i₀ : ℕ)) = (-1 : ℂ) ^ (i₀ : ℕ) := by simp
    rw [hconj_sign]; ring

private lemma hermFormInner_wedgeOne_comb {d k : ℕ} (s : ℂ) (a : Fin d)
    (α : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (β : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    hermFormInner (wedgeOne (dxForm d a + s • dyForm d a) α) β =
      hermFormInner α (β.curryLeft (stdRealVec d a) + conj s • β.curryLeft (stdImagVec d a)) := by
  have ha := a.isLt
  have h1 := hermFormInner_wedgeOne_basis ⟨2 * a.1, by omega⟩ α β
  have h2 := hermFormInner_wedgeOne_basis ⟨2 * a.1 + 1, by omega⟩ α β
  rw [(stdRealBasis_even a).1, (stdRealBasis_even a).2] at h1
  rw [(stdRealBasis_odd a).1, (stdRealBasis_odd a).2] at h2
  rw [wedgeOne_add_left, wedgeOne_smul_left]
  simp only [hermFormInner, map_add, map_smul, inner_add_left, inner_smul_left,
    inner_add_right, inner_smul_right, starRingEnd_apply]
  change hermFormInner (wedgeOne (dxForm d a) α) β +
      conj s * hermFormInner (wedgeOne (dyForm d a) α) β =
    hermFormInner α (β.curryLeft (stdRealVec d a)) +
      conj s * hermFormInner α (β.curryLeft (stdImagVec d a))
  rw [h1, h2]

/-- Adjointness of `extDz`: `⟨dz_a ∧ α, β⟩ = ⟨α, 2 ι_{∂/∂z_a} β⟩`. -/
theorem hermFormInner_extDz {d k : ℕ} (a : Fin d)
    (α : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (β : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    hermFormInner (extDz a α) β = hermFormInner α ((2 : ℂ) • intDz a β) := by
  rw [extDz_apply, dzForm_eq, hermFormInner_wedgeOne_comb]
  congr 1; ext v; simp [intDz_apply, sub_eq_add_neg]

/-- Adjointness of `extDzBar`: `⟨d z̄_a ∧ α, β⟩ = ⟨α, 2 ι_{∂/∂z̄_a} β⟩`. -/
theorem hermFormInner_extDzBar {d k : ℕ} (a : Fin d)
    (α : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (β : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    hermFormInner (extDzBar a α) β = hermFormInner α ((2 : ℂ) • intDzBar a β) := by
  have hdz : dzBarForm d a = dxForm d a + (-Complex.I) • dyForm d a := by
    ext v; simp [dzBarForm_eq]; ring
  rw [extDzBar_apply, hdz, hermFormInner_wedgeOne_comb]
  congr 1; ext v; simp [intDzBar_apply]

/-- `lefschetzLambda` is the Hermitian adjoint of `lefschetzL`: `⟨L α, β⟩ = ⟨α, Λ β⟩`. -/
theorem hermFormInner_lefschetzL {d k : ℕ}
    (α : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (β : (Fin d → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) :
    hermFormInner (lefschetzL α) β = hermFormInner α (lefschetzLambda β) := by
  simp only [lefschetzL_apply, lefschetzLambda_apply, hermFormInner, map_sum, map_smul,
    sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change conj (Complex.I / 2) * hermFormInner (extDz a (extDzBar a α)) β =
    (-2 * Complex.I) * hermFormInner α (intDzBar a (intDz a β))
  rw [hermFormInner_extDz, hermFormInner_extDzBar]
  simp only [hermFormInner, map_smul, inner_smul_right, map_div₀, Complex.conj_I, map_ofNat]
  ring

/-- Pointwise Lefschetz commutator `[Λ, dz_a ∧ ·] = -2i ι_{∂/∂z̄_a}` in degree `k + 2`. -/
theorem lefschetzLambda_extDz_sub {d k : ℕ} (a : Fin d)
    (β : (Fin d → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) :
    lefschetzLambda (extDz a β) - extDz a (lefschetzLambda β) =
      (-2 * Complex.I) • intDzBar a β := by
  rw [lefschetzLambda_apply, lefschetzLambda_apply, map_sum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single a]
  · rw [map_smul]
    have h1 := intDz_extDz_add_extDz_intDz a a β; simp only [↓reduceIte] at h1
    have h4 := eq_neg_of_add_eq_zero_left (intDzBar_extDz_add_extDz_intDzBar a a (intDz a β))
    rw [eq_sub_of_add_eq h1, map_sub, h4, sub_neg_eq_add]
    ext v; simp
  · intro b _ hba
    rw [map_smul]
    have h1 := intDz_extDz_add_extDz_intDz b a β; simp only [hba, ↓reduceIte] at h1
    have h4 := eq_neg_of_add_eq_zero_left (intDzBar_extDz_add_extDz_intDzBar b a (intDz b β))
    rw [eq_neg_of_add_eq_zero_left h1, map_neg, h4, _root_.neg_neg, sub_self]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Degree-1 Lefschetz commutator `Λ(dz_a ∧ β) = -2i ι_{∂/∂z̄_a} β` for `1`-forms `β`. -/
theorem lefschetzLambda_extDz_one {d : ℕ} (a : Fin d)
    (β : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :
    lefschetzLambda (extDz a β) = (-2 * Complex.I) • intDzBar a β := by
  rw [lefschetzLambda_apply, Finset.sum_eq_single a]
  · congr 1
    have h1 := intDz_extDz_add_extDz_intDz a a β; simp only [↓reduceIte] at h1
    rw [eq_sub_of_add_eq h1, map_sub, intDzBar_extDz_zero, sub_zero]
  · intro b _ hba
    have h1 := intDz_extDz_add_extDz_intDz b a β; simp only [hba, ↓reduceIte] at h1
    rw [eq_neg_of_add_eq_zero_left h1, map_neg, intDzBar_extDz_zero, neg_zero, smul_zero]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Pointwise Lefschetz commutator `[Λ, d z̄_a ∧ ·] = 2i ι_{∂/∂z_a}` in degree `k + 2`. -/
theorem lefschetzLambda_extDzBar_sub {d k : ℕ} (a : Fin d)
    (β : (Fin d → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) :
    lefschetzLambda (extDzBar a β) - extDzBar a (lefschetzLambda β) =
      (2 * Complex.I) • intDz a β := by
  rw [lefschetzLambda_apply, lefschetzLambda_apply, map_sum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single a]
  · rw [map_smul]
    have h1 := eq_neg_of_add_eq_zero_left (intDz_extDzBar_add_extDzBar_intDz a a β)
    have h2 := intDzBar_extDzBar_add_extDzBar_intDzBar a a (intDz a β)
    simp only [↓reduceIte] at h2
    rw [h1, map_neg, eq_sub_of_add_eq h2]
    ext v; simp; ring
  · intro b _ hba
    rw [map_smul]
    have h1 := eq_neg_of_add_eq_zero_left (intDz_extDzBar_add_extDzBar_intDz b a β)
    have h2 := intDzBar_extDzBar_add_extDzBar_intDzBar b a (intDz b β)
    simp only [hba, ↓reduceIte] at h2
    rw [h1, map_neg, eq_neg_of_add_eq_zero_left h2, _root_.neg_neg, sub_self]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Degree-1 Lefschetz commutator `Λ(d z̄_a ∧ β) = 2i ι_{∂/∂z_a} β` for `1`-forms `β`. -/
theorem lefschetzLambda_extDzBar_one {d : ℕ} (a : Fin d)
    (β : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :
    lefschetzLambda (extDzBar a β) = (2 * Complex.I) • intDz a β := by
  rw [lefschetzLambda_apply, Finset.sum_eq_single a]
  · rw [eq_neg_of_add_eq_zero_left (intDz_extDzBar_add_extDzBar_intDz a a β), map_neg,
      intDzBar_extDzBar_zero]
    simp only [↓reduceIte]; ext v; simp
  · intro b _ hba
    rw [eq_neg_of_add_eq_zero_left (intDz_extDzBar_add_extDzBar_intDz b a β), map_neg,
      intDzBar_extDzBar_zero]
    simp only [hba, ↓reduceIte, neg_zero, smul_zero]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma eval_vec_expand {d k : ℕ} (u : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ)
    (w : Fin d → ℂ) (tail : Fin k → Fin d → ℂ) :
    ∑ b : Fin d, (((w b).re : ℂ) * u (Matrix.vecCons (stdRealVec d b) tail) +
      ((w b).im : ℂ) * u (Matrix.vecCons (stdImagVec d b) tail)) =
      u (Matrix.vecCons w tail) := by
  conv_rhs => rw [vec_eq_sum_stdReal_stdImag w]
  change _ = u.curryLeft (∑ b : Fin d,
    ((w b).re • stdRealVec d b + (w b).im • stdImagVec d b)) tail
  simp only [map_sum, map_add, map_smul, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply, Complex.real_smul]

private lemma extDz_eq_zero_of_isOfType_top {d k q : ℕ}
    {u : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ}
    (hu : u.IsOfType (Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)) d q) (a : Fin d) :
    extDz a u = 0 := by
  have hsum_add : ∑ b : Fin d, (extDz b (intDz b u) + extDzBar b (intDzBar b u)) =
      ((k + 1 : ℂ)) • u := by
    ext v
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.add_apply,
      extDz_apply, extDzBar_apply, wedgeOne_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_congr rfl fun b _ ↦ (Finset.sum_add_distrib).symm, Finset.sum_comm]
    have hterm (i : Fin (k + 1)) :
        ∑ b : Fin d, ((-1 : ℂ) ^ (i : ℕ) * dzForm d b ![v i] * intDz b u (i.removeNth v) +
          (-1 : ℂ) ^ (i : ℕ) * dzBarForm d b ![v i] * intDzBar b u (i.removeNth v)) = u v := by
      have hsub : ∑ b : Fin d, ((-1 : ℂ) ^ (i : ℕ) * dzForm d b ![v i] * intDz b u (i.removeNth v) +
            (-1 : ℂ) ^ (i : ℕ) * dzBarForm d b ![v i] * intDzBar b u (i.removeNth v)) =
          (-1 : ℂ) ^ (i : ℕ) * ∑ b : Fin d,
            (((v i b).re : ℂ) * u (Matrix.vecCons (stdRealVec d b) (i.removeNth v)) +
             ((v i b).im : ℂ) * u (Matrix.vecCons (stdImagVec d b) (i.removeNth v))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [dzForm_apply, dzBarForm_apply, intDz_apply, intDzBar_apply,
          Matrix.cons_val_zero]
        linear_combination (1 / 2 : ℂ) * (-1 : ℂ) ^ (i : ℕ) *
            u (Matrix.vecCons (stdRealVec d b) (i.removeNth v)) * add_conj_eq (v i b) -
          (Complex.I / 2) * (-1 : ℂ) ^ (i : ℕ) *
            u (Matrix.vecCons (stdImagVec d b) (i.removeNth v)) * sub_conj_eq (v i b) -
          (-1 : ℂ) ^ (i : ℕ) * ((v i b).im : ℂ) *
            u (Matrix.vecCons (stdImagVec d b) (i.removeNth v)) * Complex.I_sq
      rw [hsub, eval_vec_expand]
      have hins : i.insertNth (v i) (i.removeNth v) = v := Fin.insertNth_self_removeNth i v
      conv_rhs => rw [← hins, u.map_insertNth']
      simp only [zsmul_eq_mul]; push_cast; ring
    simp only [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hsum_sub : Complex.I • ∑ b : Fin d, (extDz b (intDz b u) - extDzBar b (intDzBar b u)) =
      (Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)).alternatingDerivation u := by
    ext v
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.sub_apply, extDz_apply, extDzBar_apply, wedgeOne_apply,
      ContinuousLinearMap.alternatingDerivation_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun b _ ↦ (Finset.sum_sub_distrib _ _).symm, Finset.sum_comm,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : Complex.I * ∑ b : Fin d,
          ((-1 : ℂ) ^ (i : ℕ) * dzForm d b ![v i] * intDz b u (i.removeNth v) -
           (-1 : ℂ) ^ (i : ℕ) * dzBarForm d b ![v i] * intDzBar b u (i.removeNth v)) =
        (-1 : ℂ) ^ (i : ℕ) * ∑ b : Fin d,
          ((((Complex.I • v i) b).re : ℂ) * u (Matrix.vecCons (stdRealVec d b) (i.removeNth v)) +
           (((Complex.I • v i) b).im : ℂ) *
             u (Matrix.vecCons (stdImagVec d b) (i.removeNth v))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [dzForm_apply, dzBarForm_apply, intDz_apply, intDzBar_apply,
        Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add, Complex.ofReal_neg]
      linear_combination (Complex.I / 2) * (-1 : ℂ) ^ (i : ℕ) *
          u (Matrix.vecCons (stdRealVec d b) (i.removeNth v)) * sub_conj_eq (v i b) +
        (1 / 2 : ℂ) * (-1 : ℂ) ^ (i : ℕ) *
          u (Matrix.vecCons (stdImagVec d b) (i.removeNth v)) * add_conj_eq (v i b) +
        (-1 : ℂ) ^ (i : ℕ) * ((v i b).im : ℂ) *
          u (Matrix.vecCons (stdRealVec d b) (i.removeNth v)) * Complex.I_sq -
        (1 / 2 : ℂ) * (-1 : ℂ) ^ (i : ℕ) * (v i b + conj (v i b)) *
          u (Matrix.vecCons (stdImagVec d b) (i.removeNth v)) * Complex.I_sq
    rw [hsub, eval_vec_expand]
    have hupd : Function.update v i (Complex.I • v i) =
        i.insertNth (Complex.I • v i) (i.removeNth v) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [Fin.succAbove_ne, Fin.removeNth]
    rw [hupd, u.map_insertNth']
    simp only [zsmul_eq_mul]; push_cast; ring
  have hNhol : ∑ b : Fin d, extDz b (intDz b u) = (d : ℂ) • u := by
    have hder := hu.alternatingDerivation_eq
    rw [← hsum_sub] at hder
    have hsub' : ∑ b : Fin d, (extDz b (intDz b u) - extDzBar b (intDzBar b u)) =
        ((d : ℂ) - q) • u := by
      have h := congrArg (fun A : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ ↦ (-Complex.I) • A) hder
      simp only [smul_smul] at h
      have hI1 : (-Complex.I) * Complex.I = 1 := by simp [Complex.I_mul_I]
      have hI2 : (-Complex.I) * (((d : ℂ) - q) * Complex.I) = (d : ℂ) - q := by
        linear_combination -((d : ℂ) - q) * Complex.I_sq
      rw [hI1, one_smul, hI2] at h
      exact h
    have hdeg : d + q = k + 1 := (ContinuousAlternatingMap.isOfType_iff.1 hu).1
    ext v
    have h1 := congrArg (fun A : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ ↦ A v) hsum_add
    have h2 := congrArg (fun A : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ ↦ A v) hsub'
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      at h1 h2 ⊢
    have hdq : ((k + 1 : ℂ)) = (d : ℂ) + q := by exact_mod_cast hdeg.symm
    rw [hdq] at h1
    linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2
  have hCAR : ∑ b : Fin d, intDz b (extDz b u) = 0 := by
    have htot : ∑ b : Fin d, (intDz b (extDz b u) + extDz b (intDz b u)) = (d : ℂ) • u := by
      simp only [intDz_extDz_add_extDz_intDz, ↓reduceIte, Finset.sum_const, Finset.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℂ]
    rw [Finset.sum_add_distrib, hNhol] at htot
    exact add_right_cancel (b := (d : ℂ) • u) (by simpa using htot)
  have hnorm_sum : ∑ b : Fin d, hermFormNormSq (extDz b u) = 0 := by
    have h0 : hermFormInner u (∑ b : Fin d, (2 : ℂ) • intDz b (extDz b u)) = 0 := by
      rw [← Finset.smul_sum, hCAR, smul_zero, hermFormInner, map_zero, inner_zero_right]
    have heq : hermFormInner u (∑ b : Fin d, (2 : ℂ) • intDz b (extDz b u)) =
        ((∑ b : Fin d, hermFormNormSq (extDz b u) : ℝ) : ℂ) := by
      simp only [hermFormInner, map_sum, inner_sum]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      change hermFormInner u ((2 : ℂ) • intDz b (extDz b u)) = (hermFormNormSq (extDz b u) : ℂ)
      rw [← hermFormInner_extDz, hermFormInner_self]
    rw [heq] at h0
    exact Complex.ofReal_eq_zero.1 h0
  exact (hermFormNormSq_eq_zero_iff _).1
    ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg _).1 hnorm_sum a (Finset.mem_univ a))

/-- **Enoki's pointwise positivity identity** on `(d, q)`-forms on `ℂᵈ`:
for any `(1, 0)`-covector `α = ∑_a c_a dz_a`, its conjugate `αBar = ∑_a conj(c_a) d z̄_a`, and any
`(d, q)`-form `u` of degree `k + 2`,
`⟨i α ∧ αBar ∧ Λ u, u⟩ = |α ∧ Λ u|²`. -/
theorem enoki_pointwise_identity {d k q : ℕ} (c : Fin d → ℂ)
    (u : (Fin d → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ)
    (hu : u.IsOfType (Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)) d q) :
    let α : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ := ∑ a : Fin d, c a • dzForm d a
    let αBar : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ := ∑ a : Fin d, conj (c a) • dzBarForm d a
    hermFormInner (Complex.I • wedgeOne α (wedgeOne αBar (lefschetzLambda u))) u =
      (hermFormNormSq (wedgeOne α (lefschetzLambda u)) : ℂ) := by
  intro α αBar
  have hα_u : wedgeOne α u = 0 := by
    change wedgeOne (∑ a : Fin d, c a • dzForm d a) u = 0
    rw [wedgeOne_sum_left]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [wedgeOne_smul_left]
    change c a • extDz a u = 0
    rw [extDz_eq_zero_of_isOfType_top hu a]; ext v; simp
  have hcomm : -wedgeOne α (lefschetzLambda u) =
      (-2 * Complex.I) • ∑ a : Fin d, c a • intDzBar a u := by
    have hlin : lefschetzLambda (wedgeOne α u) - wedgeOne α (lefschetzLambda u) =
        ∑ a : Fin d, c a • (lefschetzLambda (extDz a u) - extDz a (lefschetzLambda u)) := by
      change lefschetzLambda (wedgeOne (∑ a : Fin d, c a • dzForm d a) u) -
          wedgeOne (∑ a : Fin d, c a • dzForm d a) (lefschetzLambda u) = _
      simp only [wedgeOne_sum_left, wedgeOne_smul_left, map_sum, map_smul,
        ← Finset.sum_sub_distrib, extDz_apply]
      exact Finset.sum_congr rfl fun a _ ↦ (smul_sub _ _ _).symm
    calc -wedgeOne α (lefschetzLambda u)
        = lefschetzLambda (wedgeOne α u) - wedgeOne α (lefschetzLambda u) := by
          rw [hα_u, map_zero, zero_sub]
      _ = ∑ a : Fin d, c a • (lefschetzLambda (extDz a u) - extDz a (lefschetzLambda u)) := hlin
      _ = ∑ a : Fin d, c a • ((-2 * Complex.I) • intDzBar a u) :=
          Finset.sum_congr rfl fun a _ ↦ by rw [lefschetzLambda_extDz_sub]
      _ = (-2 * Complex.I) • ∑ a : Fin d, c a • intDzBar a u := by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by rw [smul_comm]
  have hadj_u : (2 : ℂ) • ∑ a : Fin d, c a • intDzBar a u =
      (-Complex.I) • wedgeOne α (lefschetzLambda u) := by
    have h := congrArg (fun A : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ ↦ Complex.I • A) hcomm
    simp only [smul_neg, smul_smul] at h
    have hI : Complex.I * (-2 * Complex.I) = 2 := by linear_combination -2 * Complex.I_sq
    rw [hI] at h
    ext v; have hv := congrArg (fun A : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ ↦ A v) h
    simp only [ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul] at hv ⊢
    linear_combination -hv
  have hadj (γ : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
      hermFormInner (wedgeOne αBar γ) u =
        hermFormInner γ ((2 : ℂ) • ∑ a : Fin d, c a • intDzBar a u) := by
    have hαBar : wedgeOne αBar γ = ∑ a : Fin d, conj (c a) • extDzBar a γ := by
      change wedgeOne (∑ a : Fin d, conj (c a) • dzBarForm d a) γ = _
      rw [wedgeOne_sum_left]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [wedgeOne_smul_left, extDzBar_apply]
    rw [hαBar]
    simp only [hermFormInner, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, starRingEnd_apply, star_star]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change c a * hermFormInner (extDzBar a γ) u = 2 * (c a * hermFormInner γ (intDzBar a u))
    rw [hermFormInner_extDzBar]
    simp only [hermFormInner, map_smul, inner_smul_right]; ring
  rw [wedgeOne_anticomm α αBar, smul_neg, ← neg_smul]
  have hl : hermFormInner ((-Complex.I) • wedgeOne αBar (wedgeOne α (lefschetzLambda u))) u =
      Complex.I * hermFormInner (wedgeOne αBar (wedgeOne α (lefschetzLambda u))) u := by
    simp only [hermFormInner, map_smul, inner_smul_left]
    rw [map_neg, Complex.conj_I, _root_.neg_neg]
  rw [hl, hadj, hadj_u]
  simp only [hermFormInner, map_smul, inner_smul_right]
  rw [← hermFormInner, hermFormInner_self, ← mul_assoc]
  simp

/-- Nonnegativity of Enoki's pointwise curvature term on `(d, q)`-forms. -/
theorem enoki_pointwise_re_nonneg {d k q : ℕ} (c : Fin d → ℂ)
    (u : (Fin d → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ)
    (hu : u.IsOfType (Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)) d q) :
    let α : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ := ∑ a : Fin d, c a • dzForm d a
    let αBar : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ := ∑ a : Fin d, conj (c a) • dzBarForm d a
    0 ≤ (hermFormInner (Complex.I • wedgeOne α (wedgeOne αBar (lefschetzLambda u))) u).re := by
  intro α αBar
  rw [enoki_pointwise_identity c u hu, Complex.ofReal_re]
  exact sq_nonneg _

/-- Equality characterization for Enoki's pointwise curvature term: vanishing iff `α ∧ Λ u = 0`. -/
theorem enoki_pointwise_eq_zero_iff {d k q : ℕ} (c : Fin d → ℂ)
    (u : (Fin d → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ)
    (hu : u.IsOfType (Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)) d q) :
    let α : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ := ∑ a : Fin d, c a • dzForm d a
    let αBar : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ := ∑ a : Fin d, conj (c a) • dzBarForm d a
    hermFormInner (Complex.I • wedgeOne α (wedgeOne αBar (lefschetzLambda u))) u = 0 ↔
      wedgeOne α (lefschetzLambda u) = 0 := by
  intro α αBar
  rw [enoki_pointwise_identity c u hu, Complex.ofReal_eq_zero, hermFormNormSq_eq_zero_iff]

/-- Wirtinger derivative `∂f/∂z_a = (1/2)(∂f/∂x_a - i ∂f/∂y_a)` at `z ∈ ℂᵈ`. -/
def wirtingerDel {d : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (a : Fin d) (f : (Fin d → ℂ) → W) (z : Fin d → ℂ) : W :=
  (1 / 2 : ℂ) • (fderiv ℝ f z (stdRealVec d a) - Complex.I • fderiv ℝ f z (stdImagVec d a))

/-- Wirtinger derivative `∂f/∂z̄_a = (1/2)(∂f/∂x_a + i ∂f/∂y_a)` at `z ∈ ℂᵈ`. -/
def wirtingerDelBar {d : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (a : Fin d) (f : (Fin d → ℂ) → W) (z : Fin d → ℂ) : W :=
  (1 / 2 : ℂ) • (fderiv ℝ f z (stdRealVec d a) + Complex.I • fderiv ℝ f z (stdImagVec d a))

/-- Flat Dolbeault operator `∂β = ∑_a dz_a ∧ (∂β/∂z_a)` on `ℂᵈ`. -/
def flatDel {d k : ℕ} (β : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (z : Fin d → ℂ) :
    (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ :=
  ∑ a : Fin d, extDz a (wirtingerDel a β z)

/-- Flat Dolbeault operator `∂̄β = ∑_a d z̄_a ∧ (∂β/∂z̄_a)` on `ℂᵈ`. -/
def flatDelBar {d k : ℕ} (β : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (z : Fin d → ℂ) :
    (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ :=
  ∑ a : Fin d, extDzBar a (wirtingerDelBar a β z)

/-- Flat formal adjoint `∂^* β = -2 ∑_a ι_{∂/∂z_a}(∂β/∂z̄_a)` on `ℂᵈ`. -/
def flatDelAdjoint {d k : ℕ}
    (β : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) (z : Fin d → ℂ) :
    (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ :=
  (-2 : ℂ) • ∑ a : Fin d, intDz a (wirtingerDelBar a β z)

/-- Flat formal adjoint `∂̄^* β = -2 ∑_a ι_{∂/∂z̄_a}(∂β/∂z_a)` on `ℂᵈ`. -/
def flatDelBarAdjoint {d k : ℕ}
    (β : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) (z : Fin d → ℂ) :
    (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ :=
  (-2 : ℂ) • ∑ a : Fin d, intDzBar a (wirtingerDel a β z)

/-- Flat codifferential `d^* β = ∂^* β + ∂̄^* β = -∑_a (ι_{e_a} ∂_{x_a} + ι_{f_a} ∂_{y_a}) β`. -/
def flatCodifferential {d k : ℕ}
    (β : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) (z : Fin d → ℂ) :
    (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ :=
  flatDelAdjoint β z + flatDelBarAdjoint β z

/-- On `ℂᵈ`, the flat codifferential `∂^* + ∂̄^*` equals the standard Euclidean codifferential
`-∑_a (ι_{e_a} ∂_{x_a} + ι_{f_a} ∂_{y_a})`. -/
theorem flatCodifferential_eq_real_sum {d k : ℕ}
    (β : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) (z : Fin d → ℂ) :
    flatCodifferential β z =
      -∑ a : Fin d, ((fderiv ℝ β z (stdRealVec d a)).curryLeft (stdRealVec d a) +
        (fderiv ℝ β z (stdImagVec d a)).curryLeft (stdImagVec d a)) := by
  ext v
  simp only [flatCodifferential, flatDelAdjoint, flatDelBarAdjoint,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply, intDz_apply, intDzBar_apply,
    wirtingerDel, wirtingerDelBar, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply, smul_eq_mul]
  ring_nf; simp [Complex.I_sq]; ring

/-- On `ℂᵈ`, the exterior derivative splits as `dβ = ∂β + ∂̄β`. -/
theorem extDeriv_eq_flatDel_add_flatDelBar {d k : ℕ}
    (β : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) (z : Fin d → ℂ) :
    extDeriv β z = flatDel β z + flatDelBar β z := by
  ext v
  simp only [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousAlternatingMap.add_apply, flatDel, flatDelBar, ContinuousAlternatingMap.sum_apply,
    extDz_apply, extDzBar_apply, wedgeOne_apply]
  rw [← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun a _ ↦ (Finset.sum_add_distrib).symm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlin : fderiv ℝ β z (v i) (i.removeNth v) =
      ∑ a : Fin d, (((v i a).re : ℂ) * fderiv ℝ β z (stdRealVec d a) (i.removeNth v) +
        ((v i a).im : ℂ) * fderiv ℝ β z (stdImagVec d a) (i.removeNth v)) := by
    conv_lhs => rw [vec_eq_sum_stdReal_stdImag (v i)]
    simp only [map_sum, map_add, map_smul, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, Complex.real_smul]
  rw [hlin, zsmul_eq_mul]; push_cast; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [dzForm_apply, dzBarForm_apply, Matrix.cons_val_zero, wirtingerDel, wirtingerDelBar,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.sub_apply, smul_eq_mul]
  linear_combination -(1 / 2 : ℂ) * (-1 : ℂ) ^ (i : ℕ) *
      fderiv ℝ β z (stdRealVec d a) (i.removeNth v) * add_conj_eq (v i a) +
    (Complex.I / 2) * (-1 : ℂ) ^ (i : ℕ) *
      fderiv ℝ β z (stdImagVec d a) (i.removeNth v) * sub_conj_eq (v i a) +
    (-1 : ℂ) ^ (i : ℕ) * ((v i a).im : ℂ) *
      fderiv ℝ β z (stdImagVec d a) (i.removeNth v) * Complex.I_sq

private def curryLeftCLM {d k : ℕ} (u : Fin d → ℂ) :
    ((Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) →L[ℂ] ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun β ↦ β.curryLeft u
      map_add' := fun _ _ ↦ by ext v; rfl
      map_smul' := fun _ _ ↦ by ext v; rfl }
    ‖u‖ fun β ↦ by
      refine ContinuousAlternatingMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg u) (norm_nonneg β))
        fun v ↦ ?_
      calc ‖(β.curryLeft u) v‖ = ‖β (Matrix.vecCons u v)‖ := rfl
        _ ≤ ‖β‖ * ∏ i : Fin (k + 1), ‖Matrix.vecCons u v i‖ := β.le_opNorm _
        _ = ‖u‖ * ‖β‖ * ∏ i : Fin k, ‖v i‖ := by
          rw [Fin.prod_univ_succ]; simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]; ring

private def intDzCLM {d k : ℕ} (a : Fin d) :
    ((Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) →L[ℂ] ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :=
  (1 / 2 : ℂ) • (curryLeftCLM (stdRealVec d a) - Complex.I • curryLeftCLM (stdImagVec d a))

private def intDzBarCLM {d k : ℕ} (a : Fin d) :
    ((Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) →L[ℂ] ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :=
  (1 / 2 : ℂ) • (curryLeftCLM (stdRealVec d a) + Complex.I • curryLeftCLM (stdImagVec d a))

private def lefschetzLambdaCLM (d k : ℕ) :
    ((Fin d → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) →L[ℂ] ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :=
  ∑ a : Fin d, (-2 * Complex.I) • ((intDzBarCLM a).comp (intDzCLM a))

private lemma lefschetzLambdaCLM_apply {d k : ℕ} (β : (Fin d → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) :
    lefschetzLambdaCLM d k β = lefschetzLambda β := by
  have h1 (a : Fin d) (γ : (Fin d → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ) : intDzCLM a γ = intDz a γ := rfl
  have h2 (a : Fin d) (γ : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
      intDzBarCLM a γ = intDzBar a γ := rfl
  simp only [lefschetzLambdaCLM, lefschetzLambda_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply, h1, h2]

private lemma wirtingerDel_comp_clm {d : ℕ} {W₁ W₂ : Type*}
    [NormedAddCommGroup W₁] [NormedSpace ℂ W₁] [NormedAddCommGroup W₂] [NormedSpace ℂ W₂]
    (L : W₁ →L[ℂ] W₂) {f : (Fin d → ℂ) → W₁} {z : Fin d → ℂ} (hf : DifferentiableAt ℝ f z)
    (a : Fin d) : wirtingerDel a (fun y ↦ L (f y)) z = L (wirtingerDel a f z) := by
  have hD : fderiv ℝ (fun y ↦ L (f y)) z = (L.restrictScalars ℝ).comp (fderiv ℝ f z) :=
    ((L.restrictScalars ℝ).hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  simp [wirtingerDel, hD]

private lemma wirtingerDelBar_comp_clm {d : ℕ} {W₁ W₂ : Type*}
    [NormedAddCommGroup W₁] [NormedSpace ℂ W₁] [NormedAddCommGroup W₂] [NormedSpace ℂ W₂]
    (L : W₁ →L[ℂ] W₂) {f : (Fin d → ℂ) → W₁} {z : Fin d → ℂ} (hf : DifferentiableAt ℝ f z)
    (a : Fin d) : wirtingerDelBar a (fun y ↦ L (f y)) z = L (wirtingerDelBar a f z) := by
  have hD : fderiv ℝ (fun y ↦ L (f y)) z = (L.restrictScalars ℝ).comp (fderiv ℝ f z) :=
    ((L.restrictScalars ℝ).hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  simp [wirtingerDelBar, hD]

/-- **First flat Kähler identity** `[Λ, ∂] = i ∂̄^*` on `(k + 2)`-forms on `ℂᵈ`. -/
theorem lefschetzLambda_flatDel_sub {d k : ℕ}
    {β : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ} {z : Fin d → ℂ}
    (hβ : DifferentiableAt ℝ β z) :
    lefschetzLambda (flatDel β z) - flatDel (fun y ↦ lefschetzLambda (β y)) z =
      Complex.I • flatDelBarAdjoint β z := by
  simp only [flatDel, map_sum, ← Finset.sum_sub_distrib, flatDelBarAdjoint, smul_smul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hw : wirtingerDel a (fun y ↦ lefschetzLambda (β y)) z =
      lefschetzLambda (wirtingerDel a β z) := by
    have hfun : (fun y ↦ lefschetzLambda (β y)) = fun y ↦ lefschetzLambdaCLM d k (β y) :=
      funext fun y ↦ (lefschetzLambdaCLM_apply (β y)).symm
    rw [hfun, wirtingerDel_comp_clm (lefschetzLambdaCLM d k) hβ a, lefschetzLambdaCLM_apply]
  rw [hw, lefschetzLambda_extDz_sub]; congr 1; ring

/-- **First flat Kähler identity in degree 1**: `Λ(∂β) = i ∂̄^* β` on `1`-forms on `ℂᵈ`. -/
theorem lefschetzLambda_flatDel_one {d : ℕ}
    (β : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) (z : Fin d → ℂ) :
    lefschetzLambda (flatDel β z) = Complex.I • flatDelBarAdjoint β z := by
  simp only [flatDel, map_sum, flatDelBarAdjoint, smul_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [lefschetzLambda_extDz_one]; congr 1; ring

/-- **Second flat Kähler identity** `[Λ, ∂̄] = -i ∂^*` on `(k + 2)`-forms on `ℂᵈ`. -/
theorem lefschetzLambda_flatDelBar_sub {d k : ℕ}
    {β : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (k + 2)]→L[ℝ] ℂ} {z : Fin d → ℂ}
    (hβ : DifferentiableAt ℝ β z) :
    lefschetzLambda (flatDelBar β z) - flatDelBar (fun y ↦ lefschetzLambda (β y)) z =
      (-Complex.I) • flatDelAdjoint β z := by
  simp only [flatDelBar, map_sum, ← Finset.sum_sub_distrib, flatDelAdjoint, smul_smul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hw : wirtingerDelBar a (fun y ↦ lefschetzLambda (β y)) z =
      lefschetzLambda (wirtingerDelBar a β z) := by
    have hfun : (fun y ↦ lefschetzLambda (β y)) = fun y ↦ lefschetzLambdaCLM d k (β y) :=
      funext fun y ↦ (lefschetzLambdaCLM_apply (β y)).symm
    rw [hfun, wirtingerDelBar_comp_clm (lefschetzLambdaCLM d k) hβ a, lefschetzLambdaCLM_apply]
  rw [hw, lefschetzLambda_extDzBar_sub]; congr 1; ring

/-- **Second flat Kähler identity in degree 1**: `Λ(∂̄β) = -i ∂^* β` on `1`-forms on `ℂᵈ`. -/
theorem lefschetzLambda_flatDelBar_one {d : ℕ}
    (β : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) (z : Fin d → ℂ) :
    lefschetzLambda (flatDelBar β z) = (-Complex.I) • flatDelAdjoint β z := by
  simp only [flatDelBar, map_sum, flatDelAdjoint, smul_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [lefschetzLambda_extDzBar_one]; congr 1; ring

private lemma alternatingDerivation_wedgeOne {d k : ℕ}
    (η : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) (β : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    (Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)).alternatingDerivation (wedgeOne η β) =
      wedgeOne ((Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)).alternatingDerivation η) β +
        wedgeOne η
          ((Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)).alternatingDerivation β) := by
  ext v
  let J := Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)
  simp only [ContinuousLinearMap.alternatingDerivation_apply, ContinuousAlternatingMap.add_apply,
    wedgeOne_apply]
  have h1 : ∑ j : Fin (k + 1), ∑ i : Fin (k + 1),
        (-1 : ℂ) ^ (i : ℕ) * η ![Function.update v j (J (v j)) i] *
          β (i.removeNth (Function.update v j (J (v j)))) =
      ∑ i : Fin (k + 1), ((-1 : ℂ) ^ (i : ℕ) * η ![J (v i)] * β (i.removeNth v) +
        ∑ j ∈ Finset.univ.erase i,
          (-1 : ℂ) ^ (i : ℕ) * η ![v i] * β (i.removeNth (Function.update v j (J (v j))))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · have hrm : i.removeNth (Function.update v i (J (v i))) = i.removeNth v := by
        ext m; simp [Fin.removeNth, Fin.succAbove_ne]
      simp [hrm]
    · exact Finset.sum_congr rfl fun j hj ↦ by
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hj).symm]
  rw [h1, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero]
    have hη : η ![J (v i)] = η (Function.update ![v i] 0 (J (v i))) := by
      congr 1; ext j; fin_cases j; simp
    rw [hη]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j hj ↦ (Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hj)).choose)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro j₁ hj₁ j₂ hj₂ hEq
      have h1' := (Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hj₁)).choose_spec
      have h2' := (Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hj₂)).choose_spec
      rw [← h1', ← h2', hEq]
    · intro m _
      refine ⟨i.succAbove m, Finset.mem_erase.2 ⟨Fin.succAbove_ne i m, Finset.mem_univ _⟩, ?_⟩
      exact Fin.succAbove_right_injective
        (Fin.exists_succAbove_eq (Fin.succAbove_ne i m)).choose_spec
    · intro j hj
      set m := (Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hj)).choose
      have hm : i.succAbove m = j :=
        (Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hj)).choose_spec
      congr 2
      ext r
      by_cases hr : r = m
      · subst hr; simp [Fin.removeNth, hm, J]
      · simp [Fin.removeNth, hr, Function.update_of_ne (fun h ↦ hr
          (Fin.succAbove_right_injective (h.trans hm.symm)))]

/-- `dz_a` has bidegree `(1, 0)`. -/
theorem dzForm_isOfType {d : ℕ} (a : Fin d) :
    (dzForm d a).IsOfType (Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)) 1 0 := by
  refine ContinuousAlternatingMap.isOfType_iff.2 ⟨rfl, ?_⟩
  ext v; simp [ContinuousLinearMap.alternatingDerivation_apply]

/-- `d z̄_a` has bidegree `(0, 1)`. -/
theorem dzBarForm_isOfType {d : ℕ} (a : Fin d) :
    (dzBarForm d a).IsOfType (Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)) 0 1 := by
  refine ContinuousAlternatingMap.isOfType_iff.2 ⟨rfl, ?_⟩
  ext v; simp [ContinuousLinearMap.alternatingDerivation_apply]

/-- On flat `ℂᵈ`, `flatDel` and `flatDelBar` agree with `TauCeti`'s Dolbeault operators
`(ofComplexManifold _ _).del` and `(ofComplexManifold _ _).delBar`. -/
theorem flatDel_and_flatDelBar_eq {d k : ℕ}
    (β : SmoothForm 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) ℂ k) (z : Fin d → ℂ) :
    ((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).del β).1 z = flatDel β.1 z ∧
      ((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).delBar β).1 z = flatDelBar β.1 z := by
  let J0 := Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)
  have hpure (p q : ℕ) (γ : SmoothForm 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) ℂ k)
      (hγ : γ.IsOfType (ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)) p q) :
      ((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).del γ).1 z = flatDel γ.1 z ∧
        ((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).delBar γ).1 z = flatDelBar γ.1 z := by
    let ψ : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ := fun y ↦ γ.1 y
    have hγ_diff : Differentiable ℝ ψ :=
      (isSmoothForm_modelSpace_iff.1 γ.isSmoothForm).differentiable (by simp)
    have hdeg : p + q = k := (ContinuousAlternatingMap.isOfType_iff.1 (hγ.apply z)).1
    have hderiv_type (w : Fin d → ℂ) : (fderiv ℝ ψ z w).IsOfType J0 p q := by
      let T := (ContinuousAlternatingMap.fderivCompContinuousLinearMapCLM ℂ
        (ContinuousLinearMap.id ℝ (Fin d → ℂ)) (ι := Fin k)).flip J0
      have hT (α : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) : T α = J0.alternatingDerivation α := by
        simp only [T, ContinuousLinearMap.flip_apply,
          ContinuousAlternatingMap.fderivCompContinuousLinearMapCLM_apply,
          ← ContinuousLinearMap.alternatingDerivation_eq_fderivCompContinuousLinearMap]
      have hfun : T ∘ ψ = fun y ↦ (((p : ℂ) - q) * Complex.I) • ψ y := by
        funext y; change T (ψ y) = _; rw [hT]
        have hy := hγ.apply y; rw [toEndomorphism_ofComplexManifold] at hy
        exact hy.alternatingDerivation_eq
      have hD1 := T.hasFDerivAt.comp z (hγ_diff z).hasFDerivAt
      have hD2 := (hγ_diff z).hasFDerivAt.fun_const_smul (((p : ℂ) - q) * Complex.I)
      rw [hfun] at hD1
      refine ContinuousAlternatingMap.isOfType_iff.2 ⟨hdeg, ?_⟩
      simpa [hT] using congrArg (fun L ↦ L w) (hD1.unique hD2)
    have hdel_der : J0.alternatingDerivation (flatDel ψ z) =
        ((((p + 1 : ℕ) : ℂ) - q) * Complex.I) • flatDel ψ z := by
      simp only [flatDel, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [extDz_apply, alternatingDerivation_wedgeOne, (dzForm_isOfType a).alternatingDerivation_eq]
      have hw : J0.alternatingDerivation (wirtingerDel a ψ z) =
          (((p : ℂ) - q) * Complex.I) • wirtingerDel a ψ z := by
        simp only [wirtingerDel, map_smul, map_sub,
          (hderiv_type (stdRealVec d a)).alternatingDerivation_eq,
          (hderiv_type (stdImagVec d a)).alternatingDerivation_eq]
        ext v; simp; ring
      rw [hw, wedgeOne_smul_left, map_smul]; ext v; simp; ring
    have hdelBar_der : J0.alternatingDerivation (flatDelBar ψ z) =
        (((p : ℂ) - ((q + 1 : ℕ) : ℂ)) * Complex.I) • flatDelBar ψ z := by
      simp only [flatDelBar, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [extDzBar_apply, alternatingDerivation_wedgeOne,
        (dzBarForm_isOfType a).alternatingDerivation_eq]
      have hw : J0.alternatingDerivation (wirtingerDelBar a ψ z) =
          (((p : ℂ) - q) * Complex.I) • wirtingerDelBar a ψ z := by
        simp only [wirtingerDelBar, map_smul, map_add,
          (hderiv_type (stdRealVec d a)).alternatingDerivation_eq,
          (hderiv_type (stdImagVec d a)).alternatingDerivation_eq]
        ext v; simp; ring
      rw [hw, wedgeOne_smul_left, map_smul]; ext v; simp; ring
    have hsum : (((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).del γ).1 z :
          (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) +
        (((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).delBar γ).1 z :
          (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) = flatDel ψ z + flatDelBar ψ z := by
      have h1 := congrArg (fun η : SmoothForm 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) ℂ (k + 1) ↦ η.1 z)
        (mextDerivₗ_eq_del_add_delBar_ofComplexManifold (E := Fin d → ℂ) (M := Fin d → ℂ) γ)
      rw [mextDerivₗ_apply, mextDeriv_eq_extDeriv] at h1
      exact h1.symm.trans (extDeriv_eq_flatDel_add_flatDelBar ψ z)
    set A : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ :=
      ((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).del γ).1 z
    set B : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ :=
      ((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).delBar γ).1 z
    have hA_der : J0.alternatingDerivation A = ((((p + 1 : ℕ) : ℂ) - q) * Complex.I) • A := by
      have h := hγ.del.apply z; rw [toEndomorphism_ofComplexManifold] at h
      exact h.alternatingDerivation_eq
    have hB_der : J0.alternatingDerivation B = (((p : ℂ) - ((q + 1 : ℕ) : ℂ)) * Complex.I) • B := by
      have h := hγ.delBar.apply z; rw [toEndomorphism_ofComplexManifold] at h
      exact h.alternatingDerivation_eq
    have hdiff : A - flatDel ψ z = flatDelBar ψ z - B :=
      sub_eq_sub_iff_add_eq_add.2 (by rw [add_comm (flatDelBar ψ z)]; exact hsum)
    have hA_eq : A = flatDel ψ z := by
      have h1 : J0.alternatingDerivation (A - flatDel ψ z) =
          ((((p + 1 : ℕ) : ℂ) - q) * Complex.I) • (A - flatDel ψ z) := by
        rw [map_sub, hA_der, hdel_der, smul_sub]
      have h2 : J0.alternatingDerivation (flatDelBar ψ z - B) =
          (((p : ℂ) - ((q + 1 : ℕ) : ℂ)) * Complex.I) • (flatDelBar ψ z - B) := by
        rw [map_sub, hdelBar_der, hB_der, smul_sub]
      rw [← hdiff] at h2
      have h3 := h1.symm.trans h2
      ext v
      have h3v := congrArg (fun η : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ ↦ η v) h3
      simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
        smul_eq_mul, Nat.cast_add, Nat.cast_one] at h3v
      linear_combination (-Complex.I / 2) * h3v + (A v - flatDel ψ z v) * Complex.I_sq
    have hB_eq : B = flatDelBar ψ z := by
      rw [hA_eq, sub_self] at hdiff; exact (sub_eq_zero.1 hdiff.symm).symm
    exact ⟨hA_eq, hB_eq⟩
  have hβ_sum : β = ∑ pq ∈ Finset.antidiagonal k,
      (ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).typeProjection pq.1 pq.2 β :=
    ((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).sum_typeProjection β).symm
  let F (pq : ℕ × ℕ) : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ :=
    ((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).typeProjection pq.1 pq.2 β).1
  have hdiff_proj (pq : ℕ × ℕ) : DifferentiableAt ℝ (F pq) z :=
    ((isSmoothForm_modelSpace_iff.1
      ((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).typeProjection pq.1 pq.2 β).isSmoothForm
      ).differentiable (by simp)) z
  have hfderiv_sum : fderiv ℝ (fun y ↦ ∑ pq ∈ Finset.antidiagonal k, F pq y) z =
      ∑ pq ∈ Finset.antidiagonal k, fderiv ℝ (F pq) z :=
    (HasFDerivAt.fun_sum fun pq _ ↦ (hdiff_proj pq).hasFDerivAt).fderiv
  have hsmooth_sum {ι : Type} {m : ℕ} (s : Finset ι)
      (g : ι → SmoothForm 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) ℂ m) (y : Fin d → ℂ) :
      ((∑ i ∈ s, g i).1 y : (Fin d → ℂ) [⋀^Fin m]→L[ℝ] ℂ) = ∑ i ∈ s, (g i).1 y := by
    classical
    induction s using Finset.induction with
    | empty => rfl
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  have hfun_sum : (∑ pq ∈ Finset.antidiagonal k,
        (ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).typeProjection pq.1 pq.2 β).1 =
      fun y ↦ ∑ pq ∈ Finset.antidiagonal k, F pq y :=
    funext fun y ↦ hsmooth_sum (Finset.antidiagonal k)
      (fun pq ↦ (ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).typeProjection pq.1 pq.2 β) y
  constructor
  · conv_lhs => rw [hβ_sum]
    conv_rhs => rw [hβ_sum]
    rw [map_sum]
    have hdel_sum : flatDel (∑ pq ∈ Finset.antidiagonal k,
          (ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).typeProjection pq.1 pq.2 β).1 z =
        ∑ pq ∈ Finset.antidiagonal k, flatDel (F pq) z := by
      rw [hfun_sum]
      simp only [flatDel, wirtingerDel, hfderiv_sum, FunLike.coe_sum, Finset.sum_apply,
        Finset.smul_sum, ← Finset.sum_sub_distrib, map_sum]
      rw [Finset.sum_comm]
    rw [hsmooth_sum _ _ z, hdel_sum]
    refine Finset.sum_congr rfl fun pq hpq ↦ (hpure pq.1 pq.2 _
      ((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).isOfType_typeProjection
        (Finset.mem_antidiagonal.1 hpq) β)).1
  · conv_lhs => rw [hβ_sum]
    conv_rhs => rw [hβ_sum]
    rw [map_sum]
    have hdelBar_sum : flatDelBar (∑ pq ∈ Finset.antidiagonal k,
          (ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).typeProjection pq.1 pq.2 β).1 z =
        ∑ pq ∈ Finset.antidiagonal k, flatDelBar (F pq) z := by
      rw [hfun_sum]
      simp only [flatDelBar, wirtingerDelBar, hfderiv_sum, FunLike.coe_sum, Finset.sum_apply,
        Finset.smul_sum, ← Finset.sum_add_distrib, map_sum]
      rw [Finset.sum_comm]
    rw [hsmooth_sum _ _ z, hdelBar_sum]
    refine Finset.sum_congr rfl fun pq hpq ↦ (hpure pq.1 pq.2 _
      ((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).isOfType_typeProjection
        (Finset.mem_antidiagonal.1 hpq) β)).2

end FlatKahlerAlgebra

end AlgebraicGeometry.Kollar
