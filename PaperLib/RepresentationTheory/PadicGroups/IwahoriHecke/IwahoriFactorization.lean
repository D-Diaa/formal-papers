module

public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.Defs
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Matrix-Entry Characterizations, Pro-Unipotent Radical, and Iwahori Factorization

This module establishes the matrix-entry and valuation characterizations of the integral general
linear group and Iwahori subgroup, constructs the pro-unipotent radical and its reductive torus
quotient, and proves existence and uniqueness of the Iwahori triangular factorization over any
field `F` equipped with a `ValuativeRel`:

1. **Matrix-entry and valuation characterizations**: multiplicative equivalence
   `PadicGroups.integralGLSubgroupEquiv` with `GL_n(𝒪_F)`, explicit entrywise criteria
   `PadicGroups.mem_integralGLSubgroup_iff_entries`,
   `PadicGroups.mem_iwahoriIntSubgroup_iff_entries`, and
   `PadicGroups.mem_iwahoriSubgroup_iff_entries`, automatic unit diagonal
   `PadicGroups.iwahoriInt_isUnit_diag` and `PadicGroups.iwahoriSubgroup_valuation_diag_eq_one`,
   and valuation criteria `PadicGroups.mem_integralGLSubgroup_iff_valuation` and
   `PadicGroups.mem_iwahoriSubgroup_iff_valuation`.
2. **Pro-unipotent radical and residue-torus quotient**: the pro-unipotent radical
   `PadicGroups.proUnipotentIwahoriInt` and `PadicGroups.proUnipotentIwahori`, entrywise criteria
   `PadicGroups.mem_proUnipotentIwahoriInt_iff_entries` and
   `PadicGroups.mem_proUnipotentIwahori_iff_entries`, normality inside the Iwahori subgroup
   (`PadicGroups.proUnipotentIwahoriInt_normal`, `PadicGroups.proUnipotentIwahori_normal`), and
   the residue-torus isomorphism `PadicGroups.iwahoriIntQuotientProUnipotentEquiv`.
3. **Iwahori triangular factorization**: lower-unitriangular matrices
   `PadicGroups.IsLowerUnitriangular`, `PadicGroups.lowerUnitriangularSubgroup`, and the lower
   pro-unipotent subgroup `PadicGroups.iwahoriLowerIntSubgroup` and
   `PadicGroups.iwahoriLowerSubgroup`, together with Gaussian pivot-elimination existence and
   uniqueness `PadicGroups.iwahoriInt_factorization` and
   `PadicGroups.iwahoriInt_factorization_unique`.

## Main declarations

* `PadicGroups.integralGLSubgroupEquiv`, `PadicGroups.mem_integralGLSubgroup_iff_entries`,
  `PadicGroups.mem_integralGLSubgroup_iff_valuation`,
  `PadicGroups.integralGLSubgroup_valuation_det_eq_one`,
  `PadicGroups.mem_iwahoriIntSubgroup_iff_entries`, `PadicGroups.iwahoriInt_isUnit_diag`,
  `PadicGroups.mem_iwahoriSubgroup_iff_entries`, `PadicGroups.mem_iwahoriSubgroup_iff_valuation`
* `PadicGroups.proUnipotentIwahoriInt`, `PadicGroups.proUnipotentIwahori`,
  `PadicGroups.mem_proUnipotentIwahoriInt_iff_entries`,
  `PadicGroups.mem_proUnipotentIwahori_iff_entries`,
  `PadicGroups.iwahoriIntDiagResidueHom`, `PadicGroups.proUnipotentIwahoriInt_normal`,
  `PadicGroups.proUnipotentIwahori_normal`, `PadicGroups.iwahoriIntQuotientProUnipotentEquiv`
* `PadicGroups.IsLowerUnitriangular`, `PadicGroups.lowerUnitriangularSubgroup`,
  `PadicGroups.iwahoriLowerIntSubgroup`, `PadicGroups.iwahoriLowerSubgroup`,
  `PadicGroups.iwahoriInt_factorization`, `PadicGroups.iwahoriInt_factorization_unique`

## References

* N. Iwahori and H. Matsumoto (1965), *On some Bruhat decomposition and the structure of the
  Hecke rings of p-adic Chevalley groups*, Publ. Math. IHES 25, 5–48.
* D. Bump (1997), *Automorphic Forms and Representations*, Cambridge University Press,
  Sections 4.6–4.7.
-/

@[expose] public section

namespace PadicGroups

open Matrix ValuativeRel IsLocalRing

/-! ### 1. Matrix-Entry and Valuation Characterizations -/

section EntryCharacterization

variable (F : Type*) [Field F] [ValuativeRel F]

/-- Evaluation of `integralGLHom` as entrywise `Matrix.GeneralLinearGroup.map`. -/
theorem integralGLHom_apply {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) 𝒪[F]) :
    integralGLHom F n g = Matrix.GeneralLinearGroup.map (algebraMap 𝒪[F] F) g :=
  rfl

/-- Matrix-entry evaluation of `integralGLHom`. -/
@[simp]
theorem integralGLHom_val_apply {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) 𝒪[F])
    (i j : Fin n) :
    (integralGLHom F n g).1 i j = (g.1 i j : F) :=
  rfl

/-- Membership in `integralGLSubgroup F n` as range membership of `integralGLHom F n`. -/
theorem mem_integralGLSubgroup_iff_range {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) :
    g ∈ integralGLSubgroup F n ↔
      ∃ g₀ : Matrix.GeneralLinearGroup (Fin n) 𝒪[F], integralGLHom F n g₀ = g :=
  Iff.rfl

/-- Evaluation of `residueGLHom` as entrywise `Matrix.GeneralLinearGroup.map`. -/
theorem residueGLHom_apply {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) 𝒪[F]) :
    residueGLHom F n g = Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪[F]) g :=
  rfl

/-- Matrix-entry evaluation of `residueGLHom`. -/
@[simp]
theorem residueGLHom_val_apply {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) 𝒪[F])
    (i j : Fin n) :
    (residueGLHom F n g).1 i j = IsLocalRing.residue 𝒪[F] (g.1 i j) :=
  rfl

/-- Existential unfolding of membership in `iwahoriSubgroup F n`. -/
theorem mem_iwahoriSubgroup_iff_exists {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) :
    g ∈ iwahoriSubgroup F n ↔
      ∃ g₀ ∈ iwahoriIntSubgroup F n, integralGLHom F n g₀ = g :=
  Iff.rfl

/-- Canonical multiplicative isomorphism `integralGLSubgroup F n ≃* GL_n(𝒪_F)` inverse to the
injective scalar-extension homomorphism `integralGLHom F n`. -/
noncomputable def integralGLSubgroupEquiv (n : ℕ) :
    integralGLSubgroup F n ≃* Matrix.GeneralLinearGroup (Fin n) 𝒪[F] :=
  (MonoidHom.ofInjective (integralGLHom_injective F n)).symm

@[simp]
theorem integralGLHom_integralGLSubgroupEquiv {n : ℕ} (g : integralGLSubgroup F n) :
    integralGLHom F n (integralGLSubgroupEquiv F n g) = g.1 :=
  MonoidHom.apply_ofInjective_symm (integralGLHom_injective F n) g

@[simp]
theorem integralGLSubgroupEquiv_symm_apply {n : ℕ}
    (g₀ : Matrix.GeneralLinearGroup (Fin n) 𝒪[F]) :
    ((integralGLSubgroupEquiv F n).symm g₀ : Matrix.GeneralLinearGroup (Fin n) F) =
      integralGLHom F n g₀ :=
  rfl

/-- An element `g ∈ GL_n(F)` lies in `integralGLSubgroup F n` if and only if all matrix entries of
both `g` and `g⁻¹` belong to the valuation ring `𝒪[F]`. -/
theorem mem_integralGLSubgroup_iff_entries {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) :
    g ∈ integralGLSubgroup F n ↔
      (∀ i j : Fin n, g.1 i j ∈ 𝒪[F]) ∧ (∀ i j : Fin n, (g⁻¹).1 i j ∈ 𝒪[F]) := by
  rw [mem_integralGLSubgroup_iff_range]
  constructor
  · rintro ⟨g₀, rfl⟩
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [integralGLHom_val_apply]
      exact (g₀.1 i j).2
    · rw [← map_inv, integralGLHom_val_apply]
      exact ((g₀⁻¹).1 i j).2
  · rintro ⟨hg, hginv⟩
    let A : Matrix (Fin n) (Fin n) 𝒪[F] := fun i j ↦ ⟨g.1 i j, hg i j⟩
    let B : Matrix (Fin n) (Fin n) 𝒪[F] := fun i j ↦ ⟨(g⁻¹).1 i j, hginv i j⟩
    have hAB : A * B = 1 := by
      apply Matrix.ext
      intro i k
      apply Subtype.ext
      have hmul : (g.1 * (g⁻¹).1) i k = (1 : Matrix (Fin n) (Fin n) F) i k :=
        congrFun (congrFun g.mul_inv i) k
      rw [Matrix.mul_apply]
      push_cast
      simp only [A, B]
      rw [← Matrix.mul_apply, hmul]
      by_cases hik : i = k
      · subst hik
        simp
      · simp [Matrix.one_apply_ne hik]
    have hBA : B * A = 1 := by
      apply Matrix.ext
      intro i k
      apply Subtype.ext
      have hmul : ((g⁻¹).1 * g.1) i k = (1 : Matrix (Fin n) (Fin n) F) i k :=
        congrFun (congrFun g.inv_mul i) k
      rw [Matrix.mul_apply]
      push_cast
      simp only [A, B]
      rw [← Matrix.mul_apply, hmul]
      by_cases hik : i = k
      · subst hik
        simp
      · simp [Matrix.one_apply_ne hik]
    refine ⟨⟨A, B, hAB, hBA⟩, ?_⟩
    apply Units.ext
    ext i j
    rfl

/-- Valuation characterization of `integralGLSubgroup F n`: every entry of `g` and `g⁻¹` has
valuation at most `1`. -/
theorem mem_integralGLSubgroup_iff_valuation {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) :
    g ∈ integralGLSubgroup F n ↔
      (∀ i j : Fin n, valuation F (g.1 i j) ≤ 1) ∧
      (∀ i j : Fin n, valuation F ((g⁻¹).1 i j) ≤ 1) := by
  rw [mem_integralGLSubgroup_iff_entries]
  simp only [Valuation.mem_integer_iff]

/-- Every matrix in `integralGLSubgroup F n` has determinant of valuation `1`. -/
theorem integralGLSubgroup_valuation_det_eq_one {n : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin n) F} (hg : g ∈ integralGLSubgroup F n) :
    valuation F g.1.det = 1 := by
  obtain ⟨g₀, rfl⟩ := (mem_integralGLSubgroup_iff_range F g).mp hg
  have hmap := congrArg Units.val (Matrix.GeneralLinearGroup.map_det (algebraMap 𝒪[F] F) g₀)
  have hdet : (((Matrix.GeneralLinearGroup.det g₀ : 𝒪[F]ˣ) : 𝒪[F]) : F) =
      (integralGLHom F n g₀).1.det := by
    change algebraMap 𝒪[F] F ((Matrix.GeneralLinearGroup.det g₀ : 𝒪[F]ˣ) : 𝒪[F]) =
      (integralGLHom F n g₀).1.det
    simpa only [Units.coe_map, MonoidHom.coe_ofClass, Matrix.GeneralLinearGroup.val_det_apply,
      integralGLHom_apply] using hmap.symm
  rw [← hdet]
  exact (Valuation.integer.integers (valuation F)).valuation_unit
    (Matrix.GeneralLinearGroup.det g₀)

/-- Explicit matrix-entry criterion for `iwahoriIntSubgroup F n`: an element `g₀ ∈ GL_n(𝒪_F)` lies
in the integral Iwahori subgroup iff every strictly lower-triangular entry (`j < i`) lies in the
maximal ideal `𝓂[F]`. -/
theorem mem_iwahoriIntSubgroup_iff_entries {n : ℕ}
    (g₀ : Matrix.GeneralLinearGroup (Fin n) 𝒪[F]) :
    g₀ ∈ iwahoriIntSubgroup F n ↔
      ∀ i j : Fin n, j < i → g₀.1 i j ∈ IsLocalRing.maximalIdeal 𝒪[F] := by
  rw [mem_iwahoriIntSubgroup_iff, TauCeti.UpperTriangularGroup.mem_iff]
  constructor
  · intro hg i j hji
    rw [← IsLocalRing.residue_eq_zero_iff, ← residueGLHom_val_apply F g₀ i j]
    exact hg hji
  · intro hg i j hji
    change (residueGLHom F n g₀).1 i j = 0
    rw [residueGLHom_val_apply]
    exact (IsLocalRing.residue_eq_zero_iff (g₀.1 i j)).mpr (hg i j hji)

/-- Every diagonal entry of an element `g₀ ∈ iwahoriIntSubgroup F n` is automatically a unit in
`𝒪[F]`, because its residue modulo `𝓂[F]` is a diagonal entry of an invertible upper-triangular
matrix over `𝓀[F]`. -/
theorem iwahoriInt_isUnit_diag {n : ℕ} {g₀ : Matrix.GeneralLinearGroup (Fin n) 𝒪[F]}
    (hg₀ : g₀ ∈ iwahoriIntSubgroup F n) (i : Fin n) :
    IsUnit (g₀.1 i i) := by
  have hup : residueGLHom F n g₀ ∈ TauCeti.upperTriangularGroup (Fin n) 𝓀[F] :=
    (mem_iwahoriIntSubgroup_iff F g₀).mp hg₀
  let u : 𝓀[F]ˣ := TauCeti.UpperTriangularGroup.diag ⟨residueGLHom F n g₀, hup⟩ i
  have hu : (u : 𝓀[F]) = IsLocalRing.residue 𝒪[F] (g₀.1 i i) := by
    rw [← residueGLHom_val_apply F g₀ i i]
    exact TauCeti.UpperTriangularGroup.diag_apply_val ⟨residueGLHom F n g₀, hup⟩ i
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, ← hu]
  exact Units.ne_zero u

/-- Strictly lower-triangular entries of `g₀⁻¹` also lie in `𝓂[F]` when
`g₀ ∈ iwahoriIntSubgroup F n`. -/
theorem iwahoriInt_inv_subdiag_mem_maximalIdeal {n : ℕ}
    {g₀ : Matrix.GeneralLinearGroup (Fin n) 𝒪[F]}
    (hg₀ : g₀ ∈ iwahoriIntSubgroup F n) {i j : Fin n} (hji : j < i) :
    (g₀⁻¹).1 i j ∈ IsLocalRing.maximalIdeal 𝒪[F] :=
  (mem_iwahoriIntSubgroup_iff_entries F g₀⁻¹).mp ((iwahoriIntSubgroup F n).inv_mem hg₀) i j hji

/-- Equivalence between lifting an element of `F` to `𝓂[F]` and having valuation `< 1`. -/
theorem exists_maximalIdeal_lift_iff {x : F} :
    (∃ x₀ : 𝒪[F], (x₀ : F) = x ∧ x₀ ∈ 𝓂[F]) ↔ valuation F x < 1 := by
  constructor
  · rintro ⟨x₀, rfl, hx₀⟩
    exact (valuation F).mem_maximalIdeal_iff.mp hx₀
  · intro hx
    exact ⟨⟨x, (Valuation.mem_integer_iff (valuation F) x).mpr hx.le⟩, rfl,
      (valuation F).mem_maximalIdeal_iff.mpr hx⟩

/-- Minimal matrix-entry criterion for `iwahoriSubgroup F n`: `g` and `g⁻¹` have entries in `𝒪[F]`
and every strictly lower-triangular entry of `g` lifts to `𝓂[F]`. -/
theorem mem_iwahoriSubgroup_iff_entries_minimal {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) :
    g ∈ iwahoriSubgroup F n ↔
      (∀ i j : Fin n, g.1 i j ∈ 𝒪[F]) ∧
      (∀ i j : Fin n, (g⁻¹).1 i j ∈ 𝒪[F]) ∧
      (∀ i j : Fin n, j < i → ∃ x₀ : 𝒪[F], (x₀ : F) = g.1 i j ∧ x₀ ∈ 𝓂[F]) := by
  constructor
  · intro hg
    obtain ⟨g₀, hg₀, rfl⟩ := (mem_iwahoriSubgroup_iff_exists F g).mp hg
    obtain ⟨h₁, h₂⟩ := (mem_integralGLSubgroup_iff_entries F (integralGLHom F n g₀)).mp
      (iwahoriSubgroup_le_integralGLSubgroup F n hg)
    exact ⟨h₁, h₂, fun i j hji ↦
      ⟨g₀.1 i j, rfl, (mem_iwahoriIntSubgroup_iff_entries F g₀).mp hg₀ i j hji⟩⟩
  · rintro ⟨h₁, h₂, hsub⟩
    obtain ⟨g₀, rfl⟩ := (mem_integralGLSubgroup_iff_range F g).mp
      ((mem_integralGLSubgroup_iff_entries F g).mpr ⟨h₁, h₂⟩)
    rw [integralGLHom_mem_iwahoriSubgroup_iff, mem_iwahoriIntSubgroup_iff_entries]
    intro i j hji
    obtain ⟨x₀, hx₀, hxmem⟩ := hsub i j hji
    have heq : g₀.1 i j = x₀ := Subtype.ext hx₀.symm
    rwa [heq]

/-- Full explicit matrix-entry characterization of `iwahoriSubgroup F n` inside `GL_n(F)`: all
entries of `g` and `g⁻¹` lie in `𝒪[F]`, all strictly lower-triangular entries (`j < i`) of both `g`
and `g⁻¹` lie in `𝓂[F]`, and every diagonal entry `g.1 i i` belongs to `𝒪[F]ˣ`. -/
theorem mem_iwahoriSubgroup_iff_entries {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) :
    g ∈ iwahoriSubgroup F n ↔
      (∀ i j : Fin n, g.1 i j ∈ 𝒪[F]) ∧
      (∀ i j : Fin n, (g⁻¹).1 i j ∈ 𝒪[F]) ∧
      (∀ i j : Fin n, j < i → ∃ x₀ : 𝒪[F], (x₀ : F) = g.1 i j ∧ x₀ ∈ 𝓂[F]) ∧
      (∀ i j : Fin n, j < i → ∃ y₀ : 𝒪[F], (y₀ : F) = (g⁻¹).1 i j ∧ y₀ ∈ 𝓂[F]) ∧
      (∀ i : Fin n, ∃ u : 𝒪[F]ˣ, ((u : 𝒪[F]) : F) = g.1 i i) := by
  constructor
  · intro hg
    obtain ⟨h₁, h₂, h₃⟩ := (mem_iwahoriSubgroup_iff_entries_minimal F g).mp hg
    obtain ⟨_, _, h₄⟩ := (mem_iwahoriSubgroup_iff_entries_minimal F g⁻¹).mp
      ((iwahoriSubgroup F n).inv_mem hg)
    obtain ⟨g₀, hg₀, hmap⟩ := (mem_iwahoriSubgroup_iff_exists F g).mp hg
    refine ⟨h₁, h₂, h₃, h₄, fun i ↦ ?_⟩
    obtain ⟨u, hu⟩ := iwahoriInt_isUnit_diag F hg₀ i
    exact ⟨u, by rw [hu, ← integralGLHom_val_apply F g₀ i i, hmap]⟩
  · rintro ⟨h₁, h₂, h₃, _, _⟩
    exact (mem_iwahoriSubgroup_iff_entries_minimal F g).mpr ⟨h₁, h₂, h₃⟩

/-- Every diagonal entry of an element `g ∈ iwahoriSubgroup F n` has valuation `1`. -/
theorem iwahoriSubgroup_valuation_diag_eq_one {n : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin n) F} (hg : g ∈ iwahoriSubgroup F n) (i : Fin n) :
    valuation F (g.1 i i) = 1 := by
  obtain ⟨_, _, _, _, hdiag⟩ := (mem_iwahoriSubgroup_iff_entries F g).mp hg
  obtain ⟨u, hu⟩ := hdiag i
  rw [← hu]
  exact (Valuation.integer.integers (valuation F)).valuation_unit u

/-- Valuation characterization of `iwahoriSubgroup F n`: entries of `g` and `g⁻¹` have valuation at
most `1`, and strictly lower-triangular entries of `g` have valuation strictly less than `1`. -/
theorem mem_iwahoriSubgroup_iff_valuation {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) :
    g ∈ iwahoriSubgroup F n ↔
      (∀ i j : Fin n, valuation F (g.1 i j) ≤ 1) ∧
      (∀ i j : Fin n, valuation F ((g⁻¹).1 i j) ≤ 1) ∧
      (∀ i j : Fin n, j < i → valuation F (g.1 i j) < 1) := by
  rw [mem_iwahoriSubgroup_iff_entries_minimal]
  simp only [Valuation.mem_integer_iff, exists_maximalIdeal_lift_iff]

end EntryCharacterization

/-! ### 2. Pro-Unipotent Radical and Iwahori Triangular Factorization -/

section ProUnipotentAndFactorization

/-- A square matrix is lower-unitriangular if it is lower-triangular and has `1` on the
diagonal. -/
def IsLowerUnitriangular {m : Type*} [LT m] {R : Type*} [Zero R] [One R]
    (M : Matrix m m R) : Prop :=
  M.IsLowerTriangular ∧ ∀ i : m, M i i = 1

/-- The identity matrix is lower-unitriangular. -/
@[simp]
theorem isLowerUnitriangular_one {m : Type*} [Preorder m] [DecidableEq m]
    {R : Type*} [Zero R] [One R] :
    IsLowerUnitriangular (1 : Matrix m m R) :=
  ⟨Matrix.blockTriangular_one, fun _ ↦ Matrix.one_apply_eq _⟩

/-- Lower-unitriangularity is equivalent to upper-unitriangularity of the transpose. -/
theorem isLowerUnitriangular_iff_transpose {m : Type*} [LT m] {R : Type*} [Zero R] [One R]
    (M : Matrix m m R) :
    IsLowerUnitriangular M ↔ (Matrix.transpose M).IsUpperUnitriangular := by
  rw [IsLowerUnitriangular, Matrix.isUpperUnitriangular_def]
  exact ⟨fun ⟨hlow, hdiag⟩ ↦ ⟨fun _ _ hji ↦ hlow hji, hdiag⟩,
    fun ⟨hup, hdiag⟩ ↦ ⟨fun _ _ hij ↦ hup hij, hdiag⟩⟩

/-- Products of lower-unitriangular matrices are lower-unitriangular. -/
theorem isLowerUnitriangular_mul {m : Type*} [Fintype m] [LinearOrder m]
    {R : Type*} [Semiring R] {A B : Matrix m m R}
    (hA : IsLowerUnitriangular A) (hB : IsLowerUnitriangular B) :
    IsLowerUnitriangular (A * B) := by
  refine ⟨hA.1.mul hB.1, fun i ↦ ?_⟩
  rw [Matrix.mul_apply_diag_of_isLowerTriangular hA.1 hB.1 i, hA.2 i, hB.2 i, one_mul]

/-- Every strictly lower-triangular elementary transvection (`j < i`) is lower-unitriangular. -/
theorem isLowerUnitriangular_transvection_of_gt {n : ℕ} {R : Type*} [CommRing R]
    {i j : Fin n} (hji : j < i) (c : R) :
    IsLowerUnitriangular (Matrix.transvection i j c) := by
  refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
  · have hab' : a < b := OrderDual.toDual_lt_toDual.mp hab
    have hpair : ¬ (i = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩
      exact lt_asymm hab' hji
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne (ne_of_lt hab'), zero_add,
      Matrix.single_apply]
    simp only [hpair, ite_false]
  · have hpair : ¬ (i = a ∧ j = a) := fun ⟨ha, hb⟩ ↦
      lt_irrefl i (ha.trans hb.symm ▸ hji)
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
    simp only [hpair, ite_false, add_zero]

/-- The subgroup of lower-unitriangular matrices in `GL_n(R)` over a commutative ring `R`. -/
def lowerUnitriangularSubgroup (n : ℕ) (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) R) where
  carrier := {g | IsLowerUnitriangular g.1}
  one_mem' := isLowerUnitriangular_one
  mul_mem' := fun {_ _} hg hh ↦ isLowerUnitriangular_mul hg hh
  inv_mem' := by
    intro g hg
    change IsLowerUnitriangular g.1 at hg
    change IsLowerUnitriangular (g⁻¹).1
    rw [isLowerUnitriangular_iff_transpose] at hg ⊢
    let gT : Matrix.GeneralLinearGroup (Fin n) R :=
      { val := Matrix.transpose g.1
        inv := Matrix.transpose (g⁻¹).1
        val_inv := by
          rw [← Matrix.transpose_mul, g.inv_mul, Matrix.transpose_one]
        inv_val := by
          rw [← Matrix.transpose_mul, g.mul_inv, Matrix.transpose_one] }
    have hgT : gT ∈ TauCeti.upperUnitriangularGroup (Fin n) R :=
      TauCeti.UpperUnitriangularGroup.mem_iff.mpr hg
    exact TauCeti.UpperUnitriangularGroup.mem_iff.mp
      ((TauCeti.upperUnitriangularGroup (Fin n) R).inv_mem hgT)

@[simp]
theorem mem_lowerUnitriangularSubgroup_iff {n : ℕ} {R : Type*} [CommRing R]
    {g : Matrix.GeneralLinearGroup (Fin n) R} :
    g ∈ lowerUnitriangularSubgroup n R ↔ IsLowerUnitriangular g.1 :=
  Iff.rfl

variable (F : Type*) [Field F] [ValuativeRel F]

/-- The integral pro-unipotent radical `I_n^+(𝒪_F) ≤ GL_n(𝒪_F)`, defined as the preimage of the
upper-unitriangular subgroup `U_n(𝓀_F)` under reduction modulo `𝓂[F]`. -/
noncomputable def proUnipotentIwahoriInt (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) 𝒪[F]) :=
  (TauCeti.upperUnitriangularGroup (Fin n) 𝓀[F]).comap (residueGLHom F n)

/-- The pro-unipotent radical `I_n^+(F) ≤ GL_n(F)` of the Iwahori subgroup, consisting of integral
invertible matrices congruent modulo `𝓂[F]` to upper-unitriangular matrices. -/
noncomputable def proUnipotentIwahori (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) F) :=
  (proUnipotentIwahoriInt F n).map (integralGLHom F n)

@[simp]
theorem mem_proUnipotentIwahoriInt_iff {n : ℕ}
    (g₀ : Matrix.GeneralLinearGroup (Fin n) 𝒪[F]) :
    g₀ ∈ proUnipotentIwahoriInt F n ↔
      residueGLHom F n g₀ ∈ TauCeti.upperUnitriangularGroup (Fin n) 𝓀[F] :=
  Iff.rfl

@[simp]
theorem integralGLHom_mem_proUnipotentIwahori_iff {n : ℕ}
    (g₀ : Matrix.GeneralLinearGroup (Fin n) 𝒪[F]) :
    integralGLHom F n g₀ ∈ proUnipotentIwahori F n ↔ g₀ ∈ proUnipotentIwahoriInt F n :=
  Subgroup.mem_map_iff_mem (integralGLHom_injective F n)

/-- `proUnipotentIwahoriInt F n` is a subgroup of `iwahoriIntSubgroup F n`. -/
theorem proUnipotentIwahoriInt_le_iwahoriIntSubgroup (n : ℕ) :
    proUnipotentIwahoriInt F n ≤ iwahoriIntSubgroup F n :=
  Subgroup.comap_mono TauCeti.UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup

/-- `proUnipotentIwahori F n` is a subgroup of `iwahoriSubgroup F n`. -/
theorem proUnipotentIwahori_le_iwahoriSubgroup (n : ℕ) :
    proUnipotentIwahori F n ≤ iwahoriSubgroup F n :=
  Subgroup.map_mono (proUnipotentIwahoriInt_le_iwahoriIntSubgroup F n)

/-- Explicit matrix-entry criterion for `proUnipotentIwahoriInt F n`: strictly lower-triangular
entries lie in `𝓂[F]` and diagonal entries are congruent to `1` modulo `𝓂[F]`. -/
theorem mem_proUnipotentIwahoriInt_iff_entries {n : ℕ}
    (g₀ : Matrix.GeneralLinearGroup (Fin n) 𝒪[F]) :
    g₀ ∈ proUnipotentIwahoriInt F n ↔
      (∀ i j : Fin n, j < i → g₀.1 i j ∈ 𝓂[F]) ∧
      (∀ i : Fin n, g₀.1 i i - 1 ∈ 𝓂[F]) := by
  rw [mem_proUnipotentIwahoriInt_iff, TauCeti.UpperUnitriangularGroup.mem_iff,
    Matrix.isUpperUnitriangular_def]
  constructor
  · rintro ⟨hup, hdiag⟩
    have hiw : g₀ ∈ iwahoriIntSubgroup F n :=
      (mem_iwahoriIntSubgroup_iff F g₀).mpr (TauCeti.UpperTriangularGroup.mem_iff.mpr hup)
    refine ⟨(mem_iwahoriIntSubgroup_iff_entries F g₀).mp hiw, fun i ↦ ?_⟩
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_one, sub_eq_zero,
      ← residueGLHom_val_apply F g₀ i i]
    exact hdiag i
  · rintro ⟨hsub, hdiag⟩
    have hiw : g₀ ∈ iwahoriIntSubgroup F n :=
      (mem_iwahoriIntSubgroup_iff_entries F g₀).mpr hsub
    refine ⟨TauCeti.UpperTriangularGroup.mem_iff.mp ((mem_iwahoriIntSubgroup_iff F g₀).mp hiw),
      fun i ↦ ?_⟩
    change (residueGLHom F n g₀).1 i i = 1
    rw [residueGLHom_val_apply, ← sub_eq_zero, ← map_one (IsLocalRing.residue 𝒪[F]), ← map_sub]
    exact (IsLocalRing.residue_eq_zero_iff (g₀.1 i i - 1)).mpr (hdiag i)

/-- Explicit matrix-entry criterion for `proUnipotentIwahori F n` inside `GL_n(F)`. -/
theorem mem_proUnipotentIwahori_iff_entries {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) :
    g ∈ proUnipotentIwahori F n ↔
      g ∈ integralGLSubgroup F n ∧
      (∀ i j : Fin n, j < i → ∃ x₀ : 𝒪[F], (x₀ : F) = g.1 i j ∧ x₀ ∈ 𝓂[F]) ∧
      (∀ i : Fin n, ∃ y₀ : 𝒪[F], (y₀ : F) = g.1 i i - 1 ∧ y₀ ∈ 𝓂[F]) := by
  constructor
  · rintro ⟨g₀, hg₀, rfl⟩
    obtain ⟨hsub, hdiag⟩ := (mem_proUnipotentIwahoriInt_iff_entries F g₀).mp hg₀
    refine ⟨⟨g₀, rfl⟩, fun i j hji ↦ ⟨g₀.1 i j, rfl, hsub i j hji⟩,
      fun i ↦ ⟨g₀.1 i i - 1, ?_, hdiag i⟩⟩
    rw [integralGLHom_val_apply, AddSubgroupClass.coe_sub, OneMemClass.coe_one]
  · rintro ⟨hint, hsub, hdiag⟩
    obtain ⟨g₀, rfl⟩ := (mem_integralGLSubgroup_iff_range F g).mp hint
    rw [integralGLHom_mem_proUnipotentIwahori_iff, mem_proUnipotentIwahoriInt_iff_entries]
    refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨x₀, hx₀, hxmem⟩ := hsub i j hji
      have heq : g₀.1 i j = x₀ := Subtype.ext hx₀.symm
      rwa [heq]
    · obtain ⟨y₀, hy₀, hymem⟩ := hdiag i
      have heq : g₀.1 i i - 1 = y₀ := by
        apply Subtype.ext
        rw [AddSubgroupClass.coe_sub, OneMemClass.coe_one, hy₀, integralGLHom_val_apply]
      rwa [heq]

/-- Residue-field diagonal torus homomorphism `I_n^{\mathrm{int}}(F) →* (Fin n → 𝓀[F]ˣ)` obtained
by composing reduction modulo `𝓂[F]` with the Borel diagonal projection. -/
noncomputable def iwahoriIntDiagResidueHom (n : ℕ) :
    iwahoriIntSubgroup F n →* (Fin n → 𝓀[F]ˣ) :=
  (TauCeti.UpperTriangularGroup.diag (m := Fin n) (R := 𝓀[F])).comp
    (((residueGLHom F n).domRestrict (iwahoriIntSubgroup F n)).codRestrict
      (TauCeti.upperTriangularGroup (Fin n) 𝓀[F]) fun g ↦ g.2)

@[simp]
theorem iwahoriIntDiagResidueHom_apply_val {n : ℕ} (g : iwahoriIntSubgroup F n) (i : Fin n) :
    ((iwahoriIntDiagResidueHom F n g i : 𝓀[F]ˣ) : 𝓀[F]) =
      IsLocalRing.residue 𝒪[F] (g.1.1 i i) := by
  change ((TauCeti.UpperTriangularGroup.diag ⟨residueGLHom F n g.1, g.2⟩ i : 𝓀[F]ˣ) : 𝓀[F]) =
    IsLocalRing.residue 𝒪[F] (g.1.1 i i)
  rw [TauCeti.UpperTriangularGroup.diag_apply_val, residueGLHom_val_apply]

/-- The kernel of `iwahoriIntDiagResidueHom F n` is `proUnipotentIwahoriInt F n` viewed inside
`iwahoriIntSubgroup F n`. -/
theorem ker_iwahoriIntDiagResidueHom (n : ℕ) :
    (iwahoriIntDiagResidueHom F n).ker =
      (proUnipotentIwahoriInt F n).subgroupOf (iwahoriIntSubgroup F n) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_proUnipotentIwahoriInt_iff]
  exact TauCeti.UpperTriangularGroup.diag_eq_one_iff (g := ⟨residueGLHom F n g.1, g.2⟩)

/-- `proUnipotentIwahoriInt F n` is a normal subgroup inside `iwahoriIntSubgroup F n`. -/
theorem proUnipotentIwahoriInt_normal (n : ℕ) :
    Subgroup.Normal ((proUnipotentIwahoriInt F n).subgroupOf (iwahoriIntSubgroup F n)) := by
  rw [← ker_iwahoriIntDiagResidueHom F n]
  exact (iwahoriIntDiagResidueHom F n).normal_ker

scoped instance instNormalProUnipotentIwahoriInt (n : ℕ) :
    Subgroup.Normal ((proUnipotentIwahoriInt F n).subgroupOf (iwahoriIntSubgroup F n)) :=
  proUnipotentIwahoriInt_normal F n

/-- Conjugation by any element of `iwahoriIntSubgroup F n` stabilizes
`proUnipotentIwahoriInt F n`. -/
theorem proUnipotentIwahoriInt_conj_mem {n : ℕ}
    {g₀ u₀ : Matrix.GeneralLinearGroup (Fin n) 𝒪[F]}
    (hg₀ : g₀ ∈ iwahoriIntSubgroup F n) (hu₀ : u₀ ∈ proUnipotentIwahoriInt F n) :
    g₀ * u₀ * g₀⁻¹ ∈ proUnipotentIwahoriInt F n := by
  have hu_sub : (⟨u₀, proUnipotentIwahoriInt_le_iwahoriIntSubgroup F n hu₀⟩ :
      iwahoriIntSubgroup F n) ∈
      (proUnipotentIwahoriInt F n).subgroupOf (iwahoriIntSubgroup F n) := hu₀
  exact (proUnipotentIwahoriInt_normal F n).conj_mem _ hu_sub ⟨g₀, hg₀⟩

/-- `proUnipotentIwahori F n` is a normal subgroup inside `iwahoriSubgroup F n`. -/
theorem proUnipotentIwahori_normal (n : ℕ) :
    Subgroup.Normal ((proUnipotentIwahori F n).subgroupOf (iwahoriSubgroup F n)) := by
  refine ⟨fun u hu g ↦ ?_⟩
  rw [Subgroup.mem_subgroupOf] at hu ⊢
  obtain ⟨g₀, hg₀, hg_eq⟩ := (mem_iwahoriSubgroup_iff_exists F g.1).mp g.2
  obtain ⟨u₀, hu₀, hu_eq⟩ := hu
  have hconj : g.1 * u.1 * (g.1)⁻¹ = integralGLHom F n (g₀ * u₀ * g₀⁻¹) := by
    rw [← hg_eq, ← hu_eq, ← map_inv, ← map_mul, ← map_mul]
  change g.1 * u.1 * (g.1)⁻¹ ∈ proUnipotentIwahori F n
  rw [hconj, integralGLHom_mem_proUnipotentIwahori_iff]
  exact proUnipotentIwahoriInt_conj_mem F hg₀ hu₀

scoped instance instNormalProUnipotentIwahori (n : ℕ) :
    Subgroup.Normal ((proUnipotentIwahori F n).subgroupOf (iwahoriSubgroup F n)) :=
  proUnipotentIwahori_normal F n

/-- Conjugation by any element of `iwahoriSubgroup F n` stabilizes `proUnipotentIwahori F n`. -/
theorem proUnipotentIwahori_conj_mem {n : ℕ}
    {g u : Matrix.GeneralLinearGroup (Fin n) F}
    (hg : g ∈ iwahoriSubgroup F n) (hu : u ∈ proUnipotentIwahori F n) :
    g * u * g⁻¹ ∈ proUnipotentIwahori F n := by
  have hu_sub : (⟨u, proUnipotentIwahori_le_iwahoriSubgroup F n hu⟩ :
      iwahoriSubgroup F n) ∈
      (proUnipotentIwahori F n).subgroupOf (iwahoriSubgroup F n) := hu
  exact (proUnipotentIwahori_normal F n).conj_mem _ hu_sub ⟨g, hg⟩

/-- Surjectivity of `iwahoriIntDiagResidueHom F n` onto `Fin n → 𝓀[F]ˣ` via unit lifting along
`IsLocalRing.residue 𝒪[F]`. -/
theorem iwahoriIntDiagResidueHom_surjective (n : ℕ) :
    Function.Surjective (iwahoriIntDiagResidueHom F n) := by
  intro t
  have hlift : ∀ i : Fin n,
      ∃ u₀ : 𝒪[F]ˣ, IsLocalRing.residue 𝒪[F] (u₀ : 𝒪[F]) = (t i : 𝓀[F]) := by
    intro i
    obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective (t i : 𝓀[F])
    have hne : IsLocalRing.residue 𝒪[F] a ≠ 0 := ha ▸ Units.ne_zero (t i)
    obtain ⟨u₀, rfl⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit a).mp hne
    exact ⟨u₀, ha⟩
  choose u₀ hu₀ using hlift
  have hmem : TauCeti.diagGL u₀ ∈ iwahoriIntSubgroup F n := by
    rw [mem_iwahoriIntSubgroup_iff_entries]
    intro i j hji
    simp [ne_of_gt hji]
  refine ⟨⟨TauCeti.diagGL u₀, hmem⟩, ?_⟩
  funext i
  apply Units.ext
  rw [iwahoriIntDiagResidueHom_apply_val]
  simpa using hu₀ i

/-- Canonical isomorphism `I_n^{\mathrm{int}}(F) / I_n^+(𝒪_F) ≃* (Fin n → 𝓀[F]ˣ)` identifying the
reductive quotient of the Iwahori subgroup with the `𝓀[F]`-points of the diagonal torus. -/
noncomputable def iwahoriIntQuotientProUnipotentEquiv (n : ℕ) :
    (iwahoriIntSubgroup F n ⧸
      (proUnipotentIwahoriInt F n).subgroupOf (iwahoriIntSubgroup F n)) ≃*
      (Fin n → 𝓀[F]ˣ) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_iwahoriIntDiagResidueHom F n).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (iwahoriIntDiagResidueHom F n)
      (iwahoriIntDiagResidueHom_surjective F n))

/-- The lower pro-unipotent Iwahori factor `U_n^-(𝓂_F) ≤ GL_n(𝒪_F)` consisting of
lower-unitriangular matrices whose strictly lower-triangular entries lie in `𝓂[F]`. -/
noncomputable def iwahoriLowerIntSubgroup (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) 𝒪[F]) :=
  lowerUnitriangularSubgroup n 𝒪[F] ⊓ (residueGLHom F n).ker

/-- The embedded lower pro-unipotent Iwahori factor `U_n^-(𝓂_F) ≤ GL_n(F)`. -/
noncomputable def iwahoriLowerSubgroup (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) F) :=
  (iwahoriLowerIntSubgroup F n).map (integralGLHom F n)

/-- Matrix-entry characterization of `iwahoriLowerIntSubgroup F n`: lower-unitriangular matrices
over `𝒪[F]` with all subdiagonal entries (`j < i`) in `𝓂[F]`. -/
theorem mem_iwahoriLowerIntSubgroup_iff_entries {n : ℕ}
    (g₀ : Matrix.GeneralLinearGroup (Fin n) 𝒪[F]) :
    g₀ ∈ iwahoriLowerIntSubgroup F n ↔
      IsLowerUnitriangular g₀.1 ∧
      ∀ i j : Fin n, j < i → g₀.1 i j ∈ IsLocalRing.maximalIdeal 𝒪[F] := by
  constructor
  · rintro ⟨hlow, hker⟩
    have hlow' : IsLowerUnitriangular g₀.1 := hlow
    change residueGLHom F n g₀ = 1 at hker
    refine ⟨hlow', fun i j hji ↦ ?_⟩
    rw [← IsLocalRing.residue_eq_zero_iff, ← residueGLHom_val_apply F g₀ i j, hker]
    exact Matrix.one_apply_ne (ne_of_gt hji)
  · rintro ⟨hlow, hsub⟩
    have hlow_mem : g₀ ∈ lowerUnitriangularSubgroup n 𝒪[F] := hlow
    refine ⟨hlow_mem, ?_⟩
    change residueGLHom F n g₀ = 1
    apply Units.ext
    apply Matrix.ext
    intro i j
    rw [residueGLHom_val_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [hlow.1 hij, map_zero]
      exact (Matrix.one_apply_ne (ne_of_lt hij)).symm
    · rw [hlow.2 i, map_one]
      exact (Matrix.one_apply_eq i).symm
    · rw [(IsLocalRing.residue_eq_zero_iff (g₀.1 i j)).mpr (hsub i j hji)]
      exact (Matrix.one_apply_ne (ne_of_gt hji)).symm

/-- Every element of `iwahoriLowerIntSubgroup F n` lies in `proUnipotentIwahoriInt F n`. -/
theorem iwahoriLowerIntSubgroup_le_proUnipotentIwahoriInt (n : ℕ) :
    iwahoriLowerIntSubgroup F n ≤ proUnipotentIwahoriInt F n := by
  rintro g₀ ⟨_, hker⟩
  change residueGLHom F n g₀ = 1 at hker
  rw [mem_proUnipotentIwahoriInt_iff, hker]
  exact (TauCeti.upperUnitriangularGroup (Fin n) 𝓀[F]).one_mem

/-- Every upper-unitriangular matrix over `𝒪[F]` lies in `proUnipotentIwahoriInt F n`. -/
theorem upperUnitriangularGroup_le_proUnipotentIwahoriInt (n : ℕ) :
    TauCeti.upperUnitriangularGroup (Fin n) 𝒪[F] ≤ proUnipotentIwahoriInt F n := by
  intro g₀ hg₀
  rw [mem_proUnipotentIwahoriInt_iff, residueGLHom_apply,
    ← TauCeti.UpperUnitriangularGroup.coe_map (IsLocalRing.residue 𝒪[F]) ⟨g₀, hg₀⟩]
  exact (TauCeti.UpperUnitriangularGroup.map (IsLocalRing.residue 𝒪[F]) ⟨g₀, hg₀⟩).2

/-- Trailing block inclusion `1 ⊕ ·` placing `1` at `(0, 0)` and `M` on `Fin.succ × Fin.succ`. -/
private def matrixBlockCons {R : Type*} [Zero R] [One R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases 0 (fun j' ↦ M i' j') j) i

@[simp]
private lemma matrixBlockCons_zero_zero {R : Type*} [Zero R] [One R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) : matrixBlockCons M 0 0 = 1 := rfl

@[simp]
private lemma matrixBlockCons_zero_succ {R : Type*} [Zero R] [One R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (j : Fin m) : matrixBlockCons M 0 j.succ = 0 := rfl

@[simp]
private lemma matrixBlockCons_succ_zero {R : Type*} [Zero R] [One R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (i : Fin m) : matrixBlockCons M i.succ 0 = 0 := rfl

@[simp]
private lemma matrixBlockCons_succ_succ {R : Type*} [Zero R] [One R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (i j : Fin m) : matrixBlockCons M i.succ j.succ = M i j := rfl

private lemma matrixBlockCons_one {R : Type*} [Semiring R] (m : ℕ) :
    matrixBlockCons (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  apply Matrix.ext
  intro i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · simp
    · simp [Matrix.one_apply_ne (Fin.succ_ne_zero j').symm]
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · simp [Matrix.one_apply_ne (Fin.succ_ne_zero i')]
    · simp [Matrix.one_apply, Fin.succ_inj]

private lemma matrixBlockCons_mul {R : Type*} [Semiring R] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) R) :
    matrixBlockCons (A * B) = matrixBlockCons A * matrixBlockCons B := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · simp
    · simp
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · simp
    · simp [Matrix.mul_apply]

/-- Trailing block inclusion `1 ⊕ · : GL_m(R) →* GL_{m+1}(R)` at index `0`. -/
private def glBlockCons (R : Type*) [CommRing R] (m : ℕ) :
    Matrix.GeneralLinearGroup (Fin m) R →* Matrix.GeneralLinearGroup (Fin (m + 1)) R where
  toFun g :=
    { val := matrixBlockCons g.1
      inv := matrixBlockCons (g⁻¹).1
      val_inv := by rw [← matrixBlockCons_mul, g.mul_inv, matrixBlockCons_one]
      inv_val := by rw [← matrixBlockCons_mul, g.inv_mul, matrixBlockCons_one] }
  map_one' := Units.ext (matrixBlockCons_one m)
  map_mul' a b := Units.ext (matrixBlockCons_mul a.1 b.1)

@[simp]
private lemma glBlockCons_val {R : Type*} [CommRing R] {m : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin m) R) :
    (glBlockCons R m g).1 = matrixBlockCons g.1 :=
  rfl

private lemma glBlockCons_mem_iwahoriLowerIntSubgroup {m : ℕ}
    {u : Matrix.GeneralLinearGroup (Fin m) 𝒪[F]} (hu : u ∈ iwahoriLowerIntSubgroup F m) :
    glBlockCons 𝒪[F] m u ∈ iwahoriLowerIntSubgroup F (m + 1) := by
  rw [mem_iwahoriLowerIntSubgroup_iff_entries] at hu ⊢
  rcases hu with ⟨⟨hlow, hdiag⟩, hsub⟩
  refine ⟨⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩, fun i j hji ↦ ?_⟩
  · have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact absurd hij' (lt_irrefl 0)
      · simp
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact absurd hij' (Fin.not_lt_zero _)
      · rw [glBlockCons_val, matrixBlockCons_succ_succ]
        exact hlow (OrderDual.toDual_lt_toDual.mpr (Fin.succ_lt_succ_iff.mp hij'))
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · simp
    · simp [hdiag i']
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · exact absurd hji (Fin.not_lt_zero _)
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · rw [glBlockCons_val, matrixBlockCons_succ_zero]
        exact Ideal.zero_mem _
      · rw [glBlockCons_val, matrixBlockCons_succ_succ]
        exact hsub i' j' (Fin.succ_lt_succ_iff.mp hji)

private lemma glBlockCons_mem_diagonalTorus {R : Type*} [CommRing R] {m : ℕ}
    {t : Matrix.GeneralLinearGroup (Fin m) R} (ht : t ∈ TauCeti.diagonalTorus R m) :
    glBlockCons R m t ∈ TauCeti.diagonalTorus R (m + 1) := by
  rw [TauCeti.mem_diagonalTorus_iff] at ht ⊢
  intro i j hij
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact absurd rfl hij
    · simp
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · simp
    · rw [glBlockCons_val, matrixBlockCons_succ_succ]
      exact ht (fun h ↦ hij (congrArg Fin.succ h))

private lemma glBlockCons_mem_upperUnitriangularGroup {R : Type*} [CommRing R] {m : ℕ}
    {u : Matrix.GeneralLinearGroup (Fin m) R}
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin m) R) :
    glBlockCons R m u ∈ TauCeti.upperUnitriangularGroup (Fin (m + 1)) R := by
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def] at hu ⊢
  rcases hu with ⟨hup, hdiag⟩
  refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · have hji' : j < i := hji
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · exact absurd hji' (Fin.not_lt_zero _)
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · simp
      · rw [glBlockCons_val, matrixBlockCons_succ_succ]
        exact hup (Fin.succ_lt_succ_iff.mp hji')
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · simp
    · simp [hdiag i']

private def colZeroLowerMat {R : Type*} [Zero R] {m : ℕ} (v : Fin (m + 1) → R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  fun a b ↦ if a ≠ 0 ∧ b = 0 then v a else 0

private lemma colZeroLowerMat_sq {R : Type*} [Semiring R] {m : ℕ} (v : Fin (m + 1) → R) :
    colZeroLowerMat v * colZeroLowerMat v = 0 := by
  apply Matrix.ext
  intro a c
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases hb : b = 0
  · subst hb
    simp [colZeroLowerMat]
  · simp [colZeroLowerMat, hb]

private def colZeroLowerElim {R : Type*} [CommRing R] {m : ℕ}
    (v : Fin (m + 1) → R) : Matrix.GeneralLinearGroup (Fin (m + 1)) R where
  val := 1 + colZeroLowerMat v
  inv := 1 - colZeroLowerMat v
  val_inv := by
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, colZeroLowerMat_sq, sub_zero, sub_add_cancel]
  inv_val := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, colZeroLowerMat_sq, add_zero, add_sub_cancel_right]

@[simp]
private lemma colZeroLowerElim_val {R : Type*} [CommRing R] {m : ℕ}
    (v : Fin (m + 1) → R) (a b : Fin (m + 1)) :
    (colZeroLowerElim v).1 a b =
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) a b +
        (if a ≠ 0 ∧ b = 0 then v a else 0) := rfl

@[simp]
private lemma colZeroLowerElim_inv_val {R : Type*} [CommRing R] {m : ℕ}
    (v : Fin (m + 1) → R) (a b : Fin (m + 1)) :
    (colZeroLowerElim v)⁻¹.1 a b =
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) a b -
        (if a ≠ 0 ∧ b = 0 then v a else 0) := rfl

private def rowZeroUpperMat {R : Type*} [Zero R] {m : ℕ} (w : Fin (m + 1) → R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  fun a b ↦ if a = 0 ∧ b ≠ 0 then w b else 0

private lemma rowZeroUpperMat_sq {R : Type*} [Semiring R] {m : ℕ} (w : Fin (m + 1) → R) :
    rowZeroUpperMat w * rowZeroUpperMat w = 0 := by
  apply Matrix.ext
  intro a c
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases hb : b = 0
  · subst hb
    simp [rowZeroUpperMat]
  · simp [rowZeroUpperMat, hb]

private def rowZeroUpperElim {R : Type*} [CommRing R] {m : ℕ}
    (w : Fin (m + 1) → R) : Matrix.GeneralLinearGroup (Fin (m + 1)) R where
  val := 1 + rowZeroUpperMat w
  inv := 1 - rowZeroUpperMat w
  val_inv := by
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, rowZeroUpperMat_sq, sub_zero, sub_add_cancel]
  inv_val := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, rowZeroUpperMat_sq, add_zero, add_sub_cancel_right]

@[simp]
private lemma rowZeroUpperElim_val {R : Type*} [CommRing R] {m : ℕ}
    (w : Fin (m + 1) → R) (a b : Fin (m + 1)) :
    (rowZeroUpperElim w).1 a b =
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) a b +
        (if a = 0 ∧ b ≠ 0 then w b else 0) := rfl

@[simp]
private lemma rowZeroUpperElim_inv_val {R : Type*} [CommRing R] {m : ℕ}
    (w : Fin (m + 1) → R) (a b : Fin (m + 1)) :
    (rowZeroUpperElim w)⁻¹.1 a b =
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) a b -
        (if a = 0 ∧ b ≠ 0 then w b else 0) := rfl

private lemma colZeroLowerElim_mem_iwahoriLowerIntSubgroup {m : ℕ}
    {v : Fin (m + 1) → 𝒪[F]} (hv : ∀ a : Fin (m + 1), a ≠ 0 → v a ∈ 𝓂[F]) :
    colZeroLowerElim v ∈ iwahoriLowerIntSubgroup F (m + 1) := by
  rw [mem_iwahoriLowerIntSubgroup_iff_entries]
  refine ⟨⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩, fun i j hji ↦ ?_⟩
  · have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    have hjb : j ≠ 0 := fun hj0 ↦ Fin.not_lt_zero i (hj0 ▸ hij')
    rw [colZeroLowerElim_val, Matrix.one_apply_ne (ne_of_lt hij')]
    simp [hjb]
  · simp
  · have hi0 : i ≠ 0 := fun h0 ↦ Fin.not_lt_zero j (h0 ▸ hji)
    rw [colZeroLowerElim_val, Matrix.one_apply_ne (ne_of_gt hji), zero_add]
    by_cases hj0 : j = 0
    · simp only [hi0, hj0, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      exact hv i hi0
    · simp only [hj0, and_false, ↓reduceIte]
      exact Ideal.zero_mem _

private lemma rowZeroUpperElim_mem_upperUnitriangularGroup {R : Type*} [CommRing R] {m : ℕ}
    (w : Fin (m + 1) → R) :
    rowZeroUpperElim w ∈ TauCeti.upperUnitriangularGroup (Fin (m + 1)) R := by
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · have hji' : j < i := hji
    have hi0 : i ≠ 0 := fun h0 ↦ Fin.not_lt_zero j (h0 ▸ hji')
    rw [rowZeroUpperElim_val, Matrix.one_apply_ne (ne_of_gt hji')]
    simp [hi0]
  · simp

private lemma diagGL_zero_commute_glBlockCons {R : Type*} [CommRing R] {m : ℕ}
    (d₀ : Rˣ) (u : Matrix.GeneralLinearGroup (Fin m) R) :
    TauCeti.diagGL (fun a : Fin (m + 1) ↦ if a = 0 then d₀ else 1) * glBlockCons R m u =
      glBlockCons R m u * TauCeti.diagGL (fun a : Fin (m + 1) ↦ if a = 0 then d₀ else 1) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  simp only [Units.val_mul, TauCeti.diagGL_coe, glBlockCons_val, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · simp [mul_comm]
    · simp
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · simp
    · simp

private lemma diagonalTorus_le_upperTriangularGroup {R : Type*} [CommRing R] {n : ℕ} :
    TauCeti.diagonalTorus R n ≤ TauCeti.upperTriangularGroup (Fin n) R := by
  intro g hg
  obtain ⟨d, rfl⟩ := TauCeti.mem_diagonalTorus_iff_exists_diagGL.mp hg
  rw [TauCeti.UpperTriangularGroup.mem_iff]
  intro i j hji
  have hne : i ≠ j := ne_of_gt (show j < i from hji)
  simp [hne]

/-- **Iwahori triangular factorization** in `GL_n(𝒪_F)`: every element
`g₀ ∈ iwahoriIntSubgroup F n` decomposes as `u_lower * t_diag * u_upper` with
`u_lower ∈ iwahoriLowerIntSubgroup F n` (lower-unitriangular with subdiagonal entries in `𝓂[F]`),
`t_diag ∈ TauCeti.diagonalTorus 𝒪[F] n`, and
`u_upper ∈ TauCeti.upperUnitriangularGroup (Fin n) 𝒪[F]`. -/
theorem iwahoriInt_factorization {n : ℕ} {g₀ : Matrix.GeneralLinearGroup (Fin n) 𝒪[F]}
    (hg₀ : g₀ ∈ iwahoriIntSubgroup F n) :
    ∃ u_lower ∈ iwahoriLowerIntSubgroup F n,
      ∃ t_diag ∈ TauCeti.diagonalTorus 𝒪[F] n,
        ∃ u_upper ∈ TauCeti.upperUnitriangularGroup (Fin n) 𝒪[F],
          g₀ = u_lower * t_diag * u_upper := by
  induction n with
  | zero =>
    refine ⟨1, (iwahoriLowerIntSubgroup F 0).one_mem, 1,
      (TauCeti.diagonalTorus 𝒪[F] 0).one_mem, 1,
      (TauCeti.upperUnitriangularGroup (Fin 0) 𝒪[F]).one_mem, ?_⟩
    apply Units.ext
    apply Matrix.ext
    intro i
    exact Fin.elim0 i
  | succ m ih =>
    obtain ⟨d₀, hd₀⟩ := iwahoriInt_isUnit_diag F hg₀ 0
    let v : Fin (m + 1) → 𝒪[F] := fun a ↦ g₀.1 a 0 * (↑(d₀⁻¹) : 𝒪[F])
    let w : Fin (m + 1) → 𝒪[F] := fun b ↦ (↑(d₀⁻¹) : 𝒪[F]) * g₀.1 0 b
    let EL := colZeroLowerElim v
    let EU := rowZeroUpperElim w
    let D₀ := TauCeti.diagGL (fun a : Fin (m + 1) ↦ if a = 0 then d₀ else (1 : 𝒪[F]ˣ))
    have hd₀_inv_mul : (↑(d₀⁻¹) : 𝒪[F]) * (d₀ : 𝒪[F]) = 1 := Units.inv_mul d₀
    have hd₀_mul_inv : (d₀ : 𝒪[F]) * (↑(d₀⁻¹) : 𝒪[F]) = 1 := Units.mul_inv d₀
    have hv_mem : ∀ a : Fin (m + 1), a ≠ 0 → v a ∈ 𝓂[F] := fun a ha0 ↦
      Ideal.mul_mem_right _ 𝓂[F]
        ((mem_iwahoriIntSubgroup_iff_entries F g₀).mp hg₀ a 0 (Fin.pos_iff_ne_zero.mpr ha0))
    have hEL : EL ∈ iwahoriLowerIntSubgroup F (m + 1) :=
      colZeroLowerElim_mem_iwahoriLowerIntSubgroup F hv_mem
    have hEU : EU ∈ TauCeti.upperUnitriangularGroup (Fin (m + 1)) 𝒪[F] :=
      rowZeroUpperElim_mem_upperUnitriangularGroup w
    have hD₀ : D₀ ∈ TauCeti.diagonalTorus 𝒪[F] (m + 1) :=
      TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨_, rfl⟩
    have hEL_iw : EL ∈ iwahoriIntSubgroup F (m + 1) :=
      proUnipotentIwahoriInt_le_iwahoriIntSubgroup F (m + 1)
        (iwahoriLowerIntSubgroup_le_proUnipotentIwahoriInt F (m + 1) hEL)
    have hEU_iw : EU ∈ iwahoriIntSubgroup F (m + 1) :=
      proUnipotentIwahoriInt_le_iwahoriIntSubgroup F (m + 1)
        (upperUnitriangularGroup_le_proUnipotentIwahoriInt F (m + 1) hEU)
    have hD₀_iw : D₀ ∈ iwahoriIntSubgroup F (m + 1) := by
      rw [mem_iwahoriIntSubgroup_iff_entries]
      intro i j hji
      simp [D₀, ne_of_gt hji]
    let M₂ : Matrix.GeneralLinearGroup (Fin (m + 1)) 𝒪[F] := EL⁻¹ * g₀ * EU⁻¹
    let h : Matrix.GeneralLinearGroup (Fin (m + 1)) 𝒪[F] := D₀⁻¹ * M₂
    have hh_iw : h ∈ iwahoriIntSubgroup F (m + 1) :=
      (iwahoriIntSubgroup F (m + 1)).mul_mem ((iwahoriIntSubgroup F (m + 1)).inv_mem hD₀_iw)
        ((iwahoriIntSubgroup F (m + 1)).mul_mem
          ((iwahoriIntSubgroup F (m + 1)).mul_mem
            ((iwahoriIntSubgroup F (m + 1)).inv_mem hEL_iw) hg₀)
          ((iwahoriIntSubgroup F (m + 1)).inv_mem hEU_iw))
    have hM₁_zero : ∀ b : Fin (m + 1), (EL⁻¹ * g₀).1 0 b = g₀.1 0 b := by
      intro b
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_succ]
      have htail : ∑ x : Fin m, (EL⁻¹).1 0 x.succ * g₀.1 x.succ b = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have h0 : (EL⁻¹).1 0 x.succ = 0 := by
          simp [EL, Matrix.one_apply_ne (Fin.succ_ne_zero x).symm]
        rw [h0, zero_mul]
      have h00 : (EL⁻¹).1 0 0 = 1 := by simp [EL]
      rw [htail, add_zero, h00, one_mul]
    have hM₁_col : ∀ i' : Fin m, (EL⁻¹ * g₀).1 i'.succ 0 = 0 := by
      intro i'
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_succ]
      have h0 : (EL⁻¹).1 i'.succ 0 = -v i'.succ := by
        simp [EL, Matrix.one_apply_ne (Fin.succ_ne_zero i')]
      have htail : ∑ x : Fin m, (EL⁻¹).1 i'.succ x.succ * g₀.1 x.succ 0 = g₀.1 i'.succ 0 := by
        rw [Finset.sum_eq_single i']
        · have h1 : (EL⁻¹).1 i'.succ i'.succ = 1 := by simp [EL]
          rw [h1, one_mul]
        · intro x _ hx
          have hne : i'.succ ≠ x.succ := fun hs ↦ hx (Fin.succ_inj.mp hs).symm
          have hzx : (EL⁻¹).1 i'.succ x.succ = 0 := by
            simp [EL, Matrix.one_apply_ne hne]
          rw [hzx, zero_mul]
        · exact fun hi ↦ absurd (Finset.mem_univ i') hi
      rw [h0, htail]
      simp only [v, ← hd₀]
      calc
        -(g₀.1 i'.succ 0 * (↑(d₀⁻¹) : 𝒪[F])) * (d₀ : 𝒪[F]) + g₀.1 i'.succ 0
          = -(g₀.1 i'.succ 0 * ((↑(d₀⁻¹) : 𝒪[F]) * (d₀ : 𝒪[F]))) + g₀.1 i'.succ 0 := by ring
        _ = 0 := by rw [hd₀_inv_mul, mul_one, neg_add_cancel]
    have hM₂_col0 : ∀ a : Fin (m + 1), M₂.1 a 0 = (EL⁻¹ * g₀).1 a 0 := by
      intro a
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_succ]
      have htail : ∑ x : Fin m, (EL⁻¹ * g₀).1 a x.succ * (EU⁻¹).1 x.succ 0 = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have h0 : (EU⁻¹).1 x.succ 0 = 0 := by
          simp [EU, Matrix.one_apply_ne (Fin.succ_ne_zero x)]
        rw [h0, mul_zero]
      have h00 : (EU⁻¹).1 0 0 = 1 := by simp [EU]
      rw [htail, add_zero, h00, mul_one]
    have hM₂_row0 : ∀ j' : Fin m, M₂.1 0 j'.succ = 0 := by
      intro j'
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_succ, hM₁_zero 0]
      have h0 : (EU⁻¹).1 0 j'.succ = -w j'.succ := by
        simp [EU, Matrix.one_apply_ne (Fin.succ_ne_zero j').symm]
      have htail : ∑ x : Fin m, (EL⁻¹ * g₀).1 0 x.succ * (EU⁻¹).1 x.succ j'.succ =
          g₀.1 0 j'.succ := by
        rw [Finset.sum_eq_single j']
        · rw [hM₁_zero j'.succ]
          have h1 : (EU⁻¹).1 j'.succ j'.succ = 1 := by simp [EU]
          rw [h1, mul_one]
        · intro x _ hx
          have hne : x.succ ≠ j'.succ := fun hs ↦ hx (Fin.succ_inj.mp hs)
          have hzx : (EU⁻¹).1 x.succ j'.succ = 0 := by
            simp [EU, Matrix.one_apply_ne hne]
          rw [hzx, mul_zero]
        · exact fun hj ↦ absurd (Finset.mem_univ j') hj
      rw [h0, htail]
      simp only [w, ← hd₀]
      calc
        (d₀ : 𝒪[F]) * -((↑(d₀⁻¹) : 𝒪[F]) * g₀.1 0 j'.succ) + g₀.1 0 j'.succ
          = -(((d₀ : 𝒪[F]) * (↑(d₀⁻¹) : 𝒪[F])) * g₀.1 0 j'.succ) + g₀.1 0 j'.succ := by ring
        _ = 0 := by rw [hd₀_mul_inv, one_mul, neg_add_cancel]
    have hdinv : (D₀⁻¹).1 = Matrix.diagonal
        (fun a : Fin (m + 1) ↦ if a = 0 then (↑(d₀⁻¹) : 𝒪[F]) else 1) := by
      rw [← map_inv TauCeti.diagGL]
      apply Matrix.ext
      intro a b
      simp only [TauCeti.diagGL_coe, Matrix.diagonal_apply, Pi.inv_apply]
      split_ifs
      · rfl
      · simp
      · rfl
    have hh_00 : h.1 0 0 = 1 := by
      change ((D₀⁻¹).1 * M₂.1) 0 0 = 1
      rw [hdinv, Matrix.diagonal_mul]
      simp only [↓reduceIte, hM₂_col0 0, hM₁_zero 0, ← hd₀]
      exact hd₀_inv_mul
    have hh_row0 : ∀ j' : Fin m, h.1 0 j'.succ = 0 := by
      intro j'
      change ((D₀⁻¹).1 * M₂.1) 0 j'.succ = 0
      rw [hdinv, Matrix.diagonal_mul, hM₂_row0 j', mul_zero]
    have hh_col0 : ∀ i' : Fin m, h.1 i'.succ 0 = 0 := by
      intro i'
      change ((D₀⁻¹).1 * M₂.1) i'.succ 0 = 0
      rw [hdinv, Matrix.diagonal_mul, hM₂_col0 i'.succ, hM₁_col i', mul_zero]
    have hhinv_col0 : ∀ i' : Fin m, (h⁻¹).1 i'.succ 0 = 0 := by
      intro i'
      have hprod := congrFun (congrFun h.inv_mul i'.succ) 0
      rw [Matrix.mul_apply, Fin.sum_univ_succ, hh_00, mul_one] at hprod
      have htail : ∑ x : Fin m, (h⁻¹).1 i'.succ x.succ * h.1 x.succ 0 = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [hh_col0 x, mul_zero]
      rw [htail, add_zero, Matrix.one_apply_ne (Fin.succ_ne_zero i')] at hprod
      exact hprod
    let ASub : Matrix (Fin m) (Fin m) 𝒪[F] := fun i' j' ↦ h.1 i'.succ j'.succ
    let BSub : Matrix (Fin m) (Fin m) 𝒪[F] := fun i' j' ↦ (h⁻¹).1 i'.succ j'.succ
    have hABSub : ASub * BSub = 1 := by
      apply Matrix.ext
      intro i' k'
      have hprod := congrFun (congrFun h.mul_inv i'.succ) k'.succ
      rw [Matrix.mul_apply, Fin.sum_univ_succ, hh_col0 i', zero_mul, zero_add] at hprod
      rw [Matrix.mul_apply]
      simpa [ASub, BSub, Matrix.one_apply, Fin.succ_inj] using hprod
    have hBASub : BSub * ASub = 1 := by
      apply Matrix.ext
      intro i' k'
      have hprod := congrFun (congrFun h.inv_mul i'.succ) k'.succ
      rw [Matrix.mul_apply, Fin.sum_univ_succ, hhinv_col0 i', zero_mul, zero_add] at hprod
      rw [Matrix.mul_apply]
      simpa [ASub, BSub, Matrix.one_apply, Fin.succ_inj] using hprod
    let hSub : Matrix.GeneralLinearGroup (Fin m) 𝒪[F] := ⟨ASub, BSub, hABSub, hBASub⟩
    have hh_block : glBlockCons 𝒪[F] m hSub = h := by
      apply Units.ext
      apply Matrix.ext
      intro i j
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact hh_00.symm
        · exact (hh_row0 j').symm
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact (hh_col0 i').symm
        · rfl
    have hhSub_iw : hSub ∈ iwahoriIntSubgroup F m := by
      rw [mem_iwahoriIntSubgroup_iff_entries]
      intro i' j' hji'
      exact (mem_iwahoriIntSubgroup_iff_entries F h).mp hh_iw i'.succ j'.succ
        (Fin.succ_lt_succ_iff.mpr hji')
    obtain ⟨uL', huL', tD', htD', uU', huU', hfac'⟩ := ih hhSub_iw
    refine ⟨EL * glBlockCons 𝒪[F] m uL',
      (iwahoriLowerIntSubgroup F (m + 1)).mul_mem hEL
        (glBlockCons_mem_iwahoriLowerIntSubgroup F huL'),
      D₀ * glBlockCons 𝒪[F] m tD',
      (TauCeti.diagonalTorus 𝒪[F] (m + 1)).mul_mem hD₀ (glBlockCons_mem_diagonalTorus htD'),
      glBlockCons 𝒪[F] m uU' * EU,
      (TauCeti.upperUnitriangularGroup (Fin (m + 1)) 𝒪[F]).mul_mem
        (glBlockCons_mem_upperUnitriangularGroup huU') hEU, ?_⟩
    have hg₀_eq : g₀ = EL * D₀ * h * EU := by
      dsimp only [h, M₂]
      group
    rw [hg₀_eq, ← hh_block, hfac', map_mul, map_mul]
    calc
      EL * D₀ * (glBlockCons 𝒪[F] m uL' * glBlockCons 𝒪[F] m tD' * glBlockCons 𝒪[F] m uU') * EU
        = EL * (D₀ * glBlockCons 𝒪[F] m uL') * glBlockCons 𝒪[F] m tD' *
            (glBlockCons 𝒪[F] m uU' * EU) := by group
      _ = EL * (glBlockCons 𝒪[F] m uL' * D₀) * glBlockCons 𝒪[F] m tD' *
            (glBlockCons 𝒪[F] m uU' * EU) := by rw [diagGL_zero_commute_glBlockCons d₀ uL']
      _ = (EL * glBlockCons 𝒪[F] m uL') * (D₀ * glBlockCons 𝒪[F] m tD') *
            (glBlockCons 𝒪[F] m uU' * EU) := by group

/-- Uniqueness of the Iwahori triangular factorization in `GL_n(𝒪_F)`: the product map
`U_n^-(𝓂_F) × T_n(𝒪_F) × U_n^+(𝒪_F) → I_n^{\mathrm{int}}(F)` is injective. -/
theorem iwahoriInt_factorization_unique {n : ℕ}
    {uL₁ uL₂ tD₁ tD₂ uU₁ uU₂ : Matrix.GeneralLinearGroup (Fin n) 𝒪[F]}
    (huL₁ : uL₁ ∈ iwahoriLowerIntSubgroup F n)
    (huL₂ : uL₂ ∈ iwahoriLowerIntSubgroup F n)
    (htD₁ : tD₁ ∈ TauCeti.diagonalTorus 𝒪[F] n)
    (htD₂ : tD₂ ∈ TauCeti.diagonalTorus 𝒪[F] n)
    (huU₁ : uU₁ ∈ TauCeti.upperUnitriangularGroup (Fin n) 𝒪[F])
    (huU₂ : uU₂ ∈ TauCeti.upperUnitriangularGroup (Fin n) 𝒪[F])
    (heq : uL₁ * tD₁ * uU₁ = uL₂ * tD₂ * uU₂) :
    uL₁ = uL₂ ∧ tD₁ = tD₂ ∧ uU₁ = uU₂ := by
  have hB₁ : tD₁ * uU₁ ∈ TauCeti.upperTriangularGroup (Fin n) 𝒪[F] :=
    (TauCeti.upperTriangularGroup (Fin n) 𝒪[F]).mul_mem
      (diagonalTorus_le_upperTriangularGroup htD₁)
      (TauCeti.UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup huU₁)
  have hB₂ : tD₂ * uU₂ ∈ TauCeti.upperTriangularGroup (Fin n) 𝒪[F] :=
    (TauCeti.upperTriangularGroup (Fin n) 𝒪[F]).mul_mem
      (diagonalTorus_le_upperTriangularGroup htD₂)
      (TauCeti.UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup huU₂)
  have hrel : uL₂⁻¹ * uL₁ = (tD₂ * uU₂) * (tD₁ * uU₁)⁻¹ := by
    calc
      uL₂⁻¹ * uL₁ = uL₂⁻¹ * (uL₁ * (tD₁ * uU₁)) * (tD₁ * uU₁)⁻¹ := by group
      _ = uL₂⁻¹ * (uL₂ * (tD₂ * uU₂)) * (tD₁ * uU₁)⁻¹ := by
        have hassoc : uL₁ * (tD₁ * uU₁) = uL₂ * (tD₂ * uU₂) := by simpa [mul_assoc] using heq
        rw [hassoc]
      _ = (tD₂ * uU₂) * (tD₁ * uU₁)⁻¹ := by group
  have hlow : IsLowerUnitriangular (uL₂⁻¹ * uL₁).1 :=
    ((iwahoriLowerIntSubgroup F n).mul_mem ((iwahoriLowerIntSubgroup F n).inv_mem huL₂) huL₁).1
  have hup : uL₂⁻¹ * uL₁ ∈ TauCeti.upperTriangularGroup (Fin n) 𝒪[F] := by
    rw [hrel]
    exact (TauCeti.upperTriangularGroup (Fin n) 𝒪[F]).mul_mem hB₂
      ((TauCeti.upperTriangularGroup (Fin n) 𝒪[F]).inv_mem hB₁)
  have huL_one : uL₂⁻¹ * uL₁ = 1 := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [hlow.1 hij]
      exact (Matrix.one_apply_ne (ne_of_lt hij)).symm
    · rw [hlow.2 i]
      exact (Matrix.one_apply_eq i).symm
    · rw [TauCeti.UpperTriangularGroup.mem_iff.mp hup hji]
      exact (Matrix.one_apply_ne (ne_of_gt hji)).symm
  have huL_eq : uL₁ = uL₂ := (inv_mul_eq_one.mp huL_one).symm
  subst huL_eq
  have hBU : tD₁ * uU₁ = tD₂ * uU₂ := mul_left_cancel (by simpa only [mul_assoc] using heq)
  have hTU : tD₂⁻¹ * tD₁ = uU₂ * uU₁⁻¹ := by
    calc
      tD₂⁻¹ * tD₁ = tD₂⁻¹ * (tD₁ * uU₁) * uU₁⁻¹ := by group
      _ = tD₂⁻¹ * (tD₂ * uU₂) * uU₁⁻¹ := by rw [hBU]
      _ = uU₂ * uU₁⁻¹ := by group
  have hdiag : tD₂⁻¹ * tD₁ ∈ TauCeti.diagonalTorus 𝒪[F] n :=
    (TauCeti.diagonalTorus 𝒪[F] n).mul_mem ((TauCeti.diagonalTorus 𝒪[F] n).inv_mem htD₂) htD₁
  have hunitri : tD₂⁻¹ * tD₁ ∈ TauCeti.upperUnitriangularGroup (Fin n) 𝒪[F] := by
    rw [hTU]
    exact (TauCeti.upperUnitriangularGroup (Fin n) 𝒪[F]).mul_mem huU₂
      ((TauCeti.upperUnitriangularGroup (Fin n) 𝒪[F]).inv_mem huU₁)
  have htD_one : tD₂⁻¹ * tD₁ = 1 := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [TauCeti.UpperUnitriangularGroup.apply_diag ⟨tD₂⁻¹ * tD₁, hunitri⟩ i]
      exact (Matrix.one_apply_eq i).symm
    · rw [TauCeti.mem_diagonalTorus_iff.mp hdiag hij]
      exact (Matrix.one_apply_ne hij).symm
  have htD_eq : tD₁ = tD₂ := (inv_mul_eq_one.mp htD_one).symm
  subst htD_eq
  exact ⟨rfl, rfl, mul_left_cancel hBU⟩

end ProUnipotentAndFactorization

end PadicGroups
