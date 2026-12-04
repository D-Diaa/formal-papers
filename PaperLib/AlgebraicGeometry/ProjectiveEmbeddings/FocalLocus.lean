module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Focal Loci, Characteristic Maps, and Projective-Differential Jet Calculus

Reusable homological, determinantal, and projective-differential foundations for focal loci of
families of linear spaces over arbitrary rings and fields:

1. **Homological focal kernel equivalence (`LinearMap`)**: constructs the canonical `R`-linear
   equivalence `LinearMap.focalKernelEquiv : LinearMap.ker df ≃ₗ[R] LinearMap.ker χ` from a
   commutative ladder with exact top row `V₁ → V₂ → V₃ → 0`, left-exact bottom row
   `0 → W₁ → W₂ → W₃`, and bijective left vertical map `df₁ : V₁ → W₁`, deducing injectivity
   equivalence, finrank equality, and concrete `ℚ` witnesses.
2. **Homogeneous determinant degree (`MvPolynomial`)**: proves that the determinant of an `m × m`
   matrix of linear forms (or degree-`d` homogeneous polynomials) over a commutative ring `R` is
   homogeneous of degree `m` (resp. `m * d`), specializes to filling families of `k`-planes in
   `ℙʳ` (`m = r - k`), and provides nonvanishing and vanishing `ℚ` witnesses.
3. **Focal quadratic form of lines in `ℙ³` and 3rd-order jet calculus (`AlgebraicGeometry`)**:
   defines `lineFocalMatrix`, `lineFocalDet`, and `lineFocalPoly` using Mathlib's `dotProduct`,
   establishes degree and root bounds (`≤ 2`) over integral domains, proves the 3rd-order
   asymptotic Leibniz jet identities, double-focus multiplicity, and contact-order-3 vanishing,
   and gives `ℚ` witnesses.

## Main declarations

- `LinearMap.focalKernelMap`, `LinearMap.focalKernelEquiv`,
  `LinearMap.injective_iff_injective_characteristic`,
  `LinearMap.finrank_ker_eq_finrank_ker_characteristic`,
  `LinearMap.exists_focalKernelEquiv_finrank_one_rat`,
  `LinearMap.exists_focalKernelEquiv_injective_rat`
- `MvPolynomial.isHomogeneous_det_of_degree`, `MvPolynomial.isHomogeneous_det_of_linear`,
  `MvPolynomial.totalDegree_det_eq_of_linear`, `MvPolynomial.isHomogeneous_focalDet_filling`,
  `MvPolynomial.exists_isHomogeneous_det_ne_zero_rat`,
  `MvPolynomial.exists_isHomogeneous_det_eq_zero_rat`
- `AlgebraicGeometry.lineFocalMatrix`,
  `AlgebraicGeometry.lineFocalDet`, `AlgebraicGeometry.lineFocalPoly`,
  `AlgebraicGeometry.eval_lineFocalPoly`, `AlgebraicGeometry.natDegree_lineFocalPoly_le_two`,
  `AlgebraicGeometry.card_roots_lineFocalPoly_le_two`,
  `AlgebraicGeometry.card_finset_isRoot_lineFocalPoly_le_two`
- `AlgebraicGeometry.dotProduct_eq_zero_of_tangency`,
  `AlgebraicGeometry.lineFocalDet_eq_zero_of_tangent`,
  `AlgebraicGeometry.isRoot_zero_lineFocalPoly_of_tangent`,
  `AlgebraicGeometry.asymptotic_leibniz_identities`,
  `AlgebraicGeometry.lineFocalDet_asymptotic`, `AlgebraicGeometry.lineFocalPoly_asymptotic`,
  `AlgebraicGeometry.lineFocalPoly_asymptotic_ne_zero`,
  `AlgebraicGeometry.rootMultiplicity_zero_lineFocalPoly_asymptotic`,
  `AlgebraicGeometry.lineFocalPoly_asymptotic_eq_zero_of_contact_three`,
  `AlgebraicGeometry.lineFocalPoly_eq_C_mul_X_sq_of_asymptotic_jets`,
  `AlgebraicGeometry.exists_lineFocalPoly_double_root_rat`,
  `AlgebraicGeometry.exists_lineFocalPoly_contact_three_zero_rat`
-/

@[expose] public section

/-! ### Part 1: Homological focal kernel equivalence -/

namespace LinearMap

section FocalKernel

variable {R V₁ V₂ V₃ W₁ W₂ W₃ : Type*} [Ring R]
variable [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
variable [AddCommGroup V₃] [Module R V₃] [AddCommGroup W₁] [Module R W₁]
variable [AddCommGroup W₂] [Module R W₂] [AddCommGroup W₃] [Module R W₃]

/-- Given a commutative square `χ ∘ π = q ∘ df` of `R`-linear maps, the canonical `R`-linear map
`ker df →ₗ[R] ker χ` induced by restricting `π`. -/
def focalKernelMap (π : V₂ →ₗ[R] V₃) (df : V₂ →ₗ[R] W₂) (q : W₂ →ₗ[R] W₃) (χ : V₃ →ₗ[R] W₃)
    (hright : χ.comp π = q.comp df) : LinearMap.ker df →ₗ[R] LinearMap.ker χ where
  toFun v :=
    ⟨π v.1, by
      change χ (π v.1) = 0
      have h := DFunLike.congr_fun hright v.1
      simp only [comp_apply] at h
      rw [h, v.2, map_zero]⟩
  map_add' u v := Subtype.ext (map_add π u.1 v.1)
  map_smul' r v := Subtype.ext (map_smul π r v.1)

@[simp]
theorem focalKernelMap_apply (π : V₂ →ₗ[R] V₃) (df : V₂ →ₗ[R] W₂) (q : W₂ →ₗ[R] W₃)
    (χ : V₃ →ₗ[R] W₃) (hright : χ.comp π = q.comp df) (v : LinearMap.ker df) :
    (focalKernelMap π df q χ hright v : V₃) = π v := rfl

section Ladder

variable {i : V₁ →ₗ[R] V₂} {π : V₂ →ₗ[R] V₃} {df : V₂ →ₗ[R] W₂}
variable {df₁ : V₁ →ₗ[R] W₁} {j : W₁ →ₗ[R] W₂} {q : W₂ →ₗ[R] W₃} {χ : V₃ →ₗ[R] W₃}

/-- If `i, π` are exact, `j` and `df₁` are injective, and `df ∘ i = j ∘ df₁`, then
`focalKernelMap : ker df → ker χ` is injective. -/
theorem focalKernelMap_injective (hiπ : Function.Exact i π) (hj : Function.Injective j)
    (hdf₁ : Function.Injective df₁) (hleft : df.comp i = j.comp df₁)
    (hright : χ.comp π = q.comp df) :
    Function.Injective (focalKernelMap π df q χ hright) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  obtain ⟨v₁, hv₁⟩ := (hiπ v.1).mp (congrArg Subtype.val hv)
  have hleft_v₁ := DFunLike.congr_fun hleft v₁
  simp only [comp_apply] at hleft_v₁
  have hj0 : j (df₁ v₁) = j 0 := by rw [← hleft_v₁, hv₁, v.2, map_zero]
  have hv₁0 : v₁ = 0 := hdf₁ (by rw [hj hj0, map_zero])
  exact Subtype.ext (by rw [← hv₁, hv₁0, map_zero]; rfl)

/-- If `i, π` and `j, q` are exact, `π` and `df₁` are surjective, and both squares commute, then
`focalKernelMap : ker df → ker χ` is surjective. -/
theorem focalKernelMap_surjective (hiπ : Function.Exact i π) (hπ : Function.Surjective π)
    (hjq : Function.Exact j q) (hdf₁ : Function.Surjective df₁) (hleft : df.comp i = j.comp df₁)
    (hright : χ.comp π = q.comp df) :
    Function.Surjective (focalKernelMap π df q χ hright) := by
  intro w
  obtain ⟨v₂, hv₂⟩ := hπ w.1
  have hright_v₂ := DFunLike.congr_fun hright v₂
  simp only [comp_apply] at hright_v₂
  obtain ⟨w₁, hw₁⟩ := (hjq (df v₂)).mp (by rw [← hright_v₂, hv₂, w.2])
  obtain ⟨v₁, hv₁⟩ := hdf₁ w₁
  have hleft_v₁ := DFunLike.congr_fun hleft v₁
  simp only [comp_apply] at hleft_v₁
  have hmem : v₂ - i v₁ ∈ LinearMap.ker df := by
    change df (v₂ - i v₁) = 0
    rw [map_sub, hleft_v₁, hv₁, hw₁, sub_self]
  refine ⟨⟨v₂ - i v₁, hmem⟩, Subtype.ext ?_⟩
  change π (v₂ - i v₁) = w.1
  rw [map_sub, hv₂, hiπ.apply_apply_eq_zero v₁, sub_zero]

/-- **Homological Focal Kernel Equivalence**: in a commutative ladder of `R`-modules with top row
`V₁ → V₂ → V₃ → 0` exact, bottom row `0 → W₁ → W₂ → W₃` exact, and `df₁ : V₁ → W₁` bijective,
the map `v ↦ π v` defines an `R`-linear isomorphism `LinearMap.ker df ≃ₗ[R] LinearMap.ker χ`. -/
noncomputable def focalKernelEquiv (hiπ : Function.Exact i π) (hπ : Function.Surjective π)
    (hj : Function.Injective j) (hjq : Function.Exact j q) (hdf₁ : Function.Bijective df₁)
    (hleft : df.comp i = j.comp df₁) (hright : χ.comp π = q.comp df) :
    LinearMap.ker df ≃ₗ[R] LinearMap.ker χ :=
  LinearEquiv.ofBijective (focalKernelMap π df q χ hright)
    ⟨focalKernelMap_injective hiπ hj hdf₁.injective hleft hright,
     focalKernelMap_surjective hiπ hπ hjq hdf₁.surjective hleft hright⟩

@[simp]
theorem focalKernelEquiv_apply (hiπ : Function.Exact i π) (hπ : Function.Surjective π)
    (hj : Function.Injective j) (hjq : Function.Exact j q) (hdf₁ : Function.Bijective df₁)
    (hleft : df.comp i = j.comp df₁) (hright : χ.comp π = q.comp df) (v : LinearMap.ker df) :
    (focalKernelEquiv hiπ hπ hj hjq hdf₁ hleft hright v : V₃) = π v := rfl

@[simp]
theorem map_focalKernelEquiv_symm (hiπ : Function.Exact i π) (hπ : Function.Surjective π)
    (hj : Function.Injective j) (hjq : Function.Exact j q) (hdf₁ : Function.Bijective df₁)
    (hleft : df.comp i = j.comp df₁) (hright : χ.comp π = q.comp df) (w : LinearMap.ker χ) :
    π ((focalKernelEquiv hiπ hπ hj hjq hdf₁ hleft hright).symm w : V₂) = w :=
  congrArg Subtype.val ((focalKernelEquiv hiπ hπ hj hjq hdf₁ hleft hright).apply_symm_apply w)

/-- Under the hypotheses of `focalKernelEquiv`, `df` is injective if and only if the induced
characteristic map `χ` is injective. -/
theorem injective_iff_injective_characteristic (hiπ : Function.Exact i π)
    (hπ : Function.Surjective π) (hj : Function.Injective j) (hjq : Function.Exact j q)
    (hdf₁ : Function.Bijective df₁) (hleft : df.comp i = j.comp df₁)
    (hright : χ.comp π = q.comp df) :
    Function.Injective df ↔ Function.Injective χ := by
  let e := focalKernelEquiv hiπ hπ hj hjq hdf₁ hleft hright
  rw [← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff, Submodule.eq_bot_iff]
  refine ⟨fun h w hw ↦ ?_, fun h v hv ↦ ?_⟩
  · have hpre : (e.symm ⟨w, hw⟩ : V₂) = 0 := h _ (e.symm ⟨w, hw⟩).2
    have hval := map_focalKernelEquiv_symm hiπ hπ hj hjq hdf₁ hleft hright ⟨w, hw⟩
    rw [hpre, map_zero] at hval
    exact hval.symm
  · have h0 : e ⟨v, hv⟩ = 0 := Subtype.ext (h _ (e ⟨v, hv⟩).2)
    exact congrArg Subtype.val (e.injective (h0.trans (map_zero e).symm))

/-- Under the hypotheses of `focalKernelEquiv`, `ker df` and `ker χ` have equal `R`-finrank
(in particular equal vector-space dimension over any field). -/
theorem finrank_ker_eq_finrank_ker_characteristic (hiπ : Function.Exact i π)
    (hπ : Function.Surjective π) (hj : Function.Injective j) (hjq : Function.Exact j q)
    (hdf₁ : Function.Bijective df₁) (hleft : df.comp i = j.comp df₁)
    (hright : χ.comp π = q.comp df) :
    Module.finrank R (LinearMap.ker df) = Module.finrank R (LinearMap.ker χ) :=
  (focalKernelEquiv hiπ hπ hj hjq hdf₁ hleft hright).finrank_eq

end Ladder

end FocalKernel

section FocalKernelWitnesses

private lemma exact_inl_snd_rat :
    Function.Exact (LinearMap.inl ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ) := fun p ↦
  ⟨fun hp ↦ ⟨p.1, Prod.ext rfl hp.symm⟩, fun ⟨_, h⟩ ↦ by subst h; rfl⟩

/-- Concrete focal witness over `ℚ`: an explicit `2 × 2` ladder on `ℚ → ℚ × ℚ → ℚ` where both
`ker df` and `ker χ` have dimension `1` and `df` is not injective. -/
theorem exists_focalKernelEquiv_finrank_one_rat :
    ∃ (i : ℚ →ₗ[ℚ] ℚ × ℚ) (π : ℚ × ℚ →ₗ[ℚ] ℚ) (df : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ)
      (df₁ : ℚ →ₗ[ℚ] ℚ) (j : ℚ →ₗ[ℚ] ℚ × ℚ) (q : ℚ × ℚ →ₗ[ℚ] ℚ) (χ : ℚ →ₗ[ℚ] ℚ),
      Function.Exact i π ∧ Function.Surjective π ∧ Function.Injective j ∧
      Function.Exact j q ∧ Function.Bijective df₁ ∧
      df.comp i = j.comp df₁ ∧ χ.comp π = q.comp df ∧
      Module.finrank ℚ (LinearMap.ker df) = 1 ∧ Module.finrank ℚ (LinearMap.ker χ) = 1 ∧
      ¬ Function.Injective df := by
  let i := LinearMap.inl ℚ ℚ ℚ
  let π := LinearMap.snd ℚ ℚ ℚ
  let df : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ := i.comp (LinearMap.fst ℚ ℚ ℚ)
  let df₁ : ℚ →ₗ[ℚ] ℚ := LinearMap.id
  let χ : ℚ →ₗ[ℚ] ℚ := 0
  have hπ : Function.Surjective π := fun y ↦ ⟨(0, y), rfl⟩
  have hj : Function.Injective i := fun _ _ h ↦ congrArg Prod.fst h
  have hleft : df.comp i = i.comp df₁ := by ext <;> rfl
  have hright : χ.comp π = π.comp df := by ext <;> rfl
  have hχ : Module.finrank ℚ (LinearMap.ker χ) = 1 := by
    change Module.finrank ℚ (LinearMap.ker (0 : ℚ →ₗ[ℚ] ℚ)) = 1
    rw [LinearMap.ker_zero, finrank_top, CommSemiring.finrank_self]
  exact ⟨i, π, df, df₁, i, π, χ, exact_inl_snd_rat, hπ, hj, exact_inl_snd_rat,
    Function.bijective_id, hleft, hright,
    by rw [finrank_ker_eq_finrank_ker_characteristic exact_inl_snd_rat hπ hj exact_inl_snd_rat
      Function.bijective_id hleft hright, hχ], hχ, by
      rw [injective_iff_injective_characteristic exact_inl_snd_rat hπ hj exact_inl_snd_rat
        Function.bijective_id hleft hright]
      exact fun hinj ↦ zero_ne_one (hinj (rfl : χ 0 = χ 1))⟩

/-- Concrete non-focal witness over `ℚ`: an explicit `2 × 2` ladder on `ℚ → ℚ × ℚ → ℚ` where both
`df` and `χ` are injective with `0`-dimensional kernels. -/
theorem exists_focalKernelEquiv_injective_rat :
    ∃ (i : ℚ →ₗ[ℚ] ℚ × ℚ) (π : ℚ × ℚ →ₗ[ℚ] ℚ) (df : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ)
      (df₁ : ℚ →ₗ[ℚ] ℚ) (j : ℚ →ₗ[ℚ] ℚ × ℚ) (q : ℚ × ℚ →ₗ[ℚ] ℚ) (χ : ℚ →ₗ[ℚ] ℚ),
      Function.Exact i π ∧ Function.Surjective π ∧ Function.Injective j ∧
      Function.Exact j q ∧ Function.Bijective df₁ ∧
      df.comp i = j.comp df₁ ∧ χ.comp π = q.comp df ∧
      Module.finrank ℚ (LinearMap.ker df) = 0 ∧ Function.Injective df ∧ Function.Injective χ := by
  let i := LinearMap.inl ℚ ℚ ℚ
  let π := LinearMap.snd ℚ ℚ ℚ
  let df : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ := LinearMap.id
  let df₁ : ℚ →ₗ[ℚ] ℚ := LinearMap.id
  let χ : ℚ →ₗ[ℚ] ℚ := LinearMap.id
  have hπ : Function.Surjective π := fun y ↦ ⟨(0, y), rfl⟩
  have hj : Function.Injective i := fun _ _ h ↦ congrArg Prod.fst h
  have hleft : df.comp i = i.comp df₁ := by ext <;> rfl
  have hright : χ.comp π = π.comp df := by ext <;> rfl
  have hdf : Function.Injective df :=
    (injective_iff_injective_characteristic exact_inl_snd_rat hπ hj exact_inl_snd_rat
      Function.bijective_id hleft hright).mpr Function.injective_id
  exact ⟨i, π, df, df₁, i, π, χ, exact_inl_snd_rat, hπ, hj, exact_inl_snd_rat,
    Function.bijective_id, hleft, hright,
    by rw [LinearMap.ker_eq_bot.mpr hdf, finrank_bot], hdf, Function.injective_id⟩

end FocalKernelWitnesses

end LinearMap

/-! ### Part 2: Homogeneous determinant degree of linear-form matrices -/

namespace MvPolynomial

section HomogeneousDet

variable {R : Type*} [CommRing R]

/-- The determinant of a square matrix of homogeneous multivariate polynomials of degree `d` over
any commutative ring is homogeneous of degree `Fintype.card ι * d`. -/
theorem isHomogeneous_det_of_degree {σ ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (A : Matrix ι ι (MvPolynomial σ R)) (hA : ∀ i j, (A i j).IsHomogeneous d) :
    A.det.IsHomogeneous (Fintype.card ι * d) := by
  rw [Matrix.det_apply]
  refine IsHomogeneous.sum _ _ _ fun τ _ ↦ ?_
  have hprod : (∏ i : ι, A (τ i) i).IsHomogeneous (Fintype.card ι * d) := by
    simpa [Finset.sum_const, smul_eq_mul] using
      IsHomogeneous.prod Finset.univ (fun i : ι ↦ A (τ i) i) (fun _ ↦ d) fun i _ ↦ hA (τ i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hsign | hsign
  · simpa [hsign] using hprod
  · simpa [hsign] using hprod.neg

/-- The determinant of an `m × m` matrix of linear forms over any commutative ring is homogeneous
of degree `m`. -/
theorem isHomogeneous_det_of_linear {σ : Type*} {m : ℕ}
    (A : Matrix (Fin m) (Fin m) (MvPolynomial σ R)) (hA : ∀ i j, (A i j).IsHomogeneous 1) :
    A.det.IsHomogeneous m := by simpa using isHomogeneous_det_of_degree A hA

/-- If the determinant of an `m × m` matrix of linear forms is nonzero, its total degree equals
`m`. -/
theorem totalDegree_det_eq_of_linear {σ : Type*} {m : ℕ}
    (A : Matrix (Fin m) (Fin m) (MvPolynomial σ R)) (hA : ∀ i j, (A i j).IsHomogeneous 1)
    (hdet : A.det ≠ 0) : A.det.totalDegree = m :=
  (isHomogeneous_det_of_linear A hA).totalDegree hdet

/-- Specialization for filling families of `k`-planes in `ℙʳ` (`k ≤ r`): an `(r - k) × (r - k)`
focal matrix of linear forms in the `k + 1` homogeneous coordinates of `ℙᵏ` has determinant
homogeneous of degree `r - k`, and whenever `A.det ≠ 0` its total degree satisfies
`A.det.totalDegree + k = r`. -/
theorem isHomogeneous_focalDet_filling {r k : ℕ} (hkr : k ≤ r)
    (A : Matrix (Fin (r - k)) (Fin (r - k)) (MvPolynomial (Fin (k + 1)) R))
    (hA : ∀ i j, (A i j).IsHomogeneous 1) :
    A.det.IsHomogeneous (r - k) ∧ (A.det ≠ 0 → A.det.totalDegree + k = r) :=
  ⟨isHomogeneous_det_of_linear A hA, fun hdet ↦ by
    rw [totalDegree_det_eq_of_linear A hA hdet, Nat.sub_add_cancel hkr]⟩

end HomogeneousDet

section HomogeneousDetWitnesses

/-- Concrete nonvanishing witness over `ℚ`: `diag(X₀, …, X_{m-1})` has determinant `∏ i, X i ≠ 0`,
homogeneous of exact total degree `m`. -/
theorem exists_isHomogeneous_det_ne_zero_rat (m : ℕ) :
    ∃ A : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) ℚ),
      (∀ i j, (A i j).IsHomogeneous 1) ∧ A.det = ∏ i : Fin m, X i ∧
      A.det.IsHomogeneous m ∧ A.det ≠ 0 ∧ A.det.totalDegree = m := by
  let A : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) ℚ) :=
    Matrix.diagonal fun i ↦ (X i : MvPolynomial (Fin m) ℚ)
  have hA : ∀ i j, (A i j).IsHomogeneous 1 := fun i j ↦ by
    by_cases h : i = j
    · subst h; simpa [A] using isHomogeneous_X (R := ℚ) i
    · simpa [A, Matrix.diagonal_apply_ne _ h] using isHomogeneous_zero (σ := Fin m) ℚ 1
  have hdet : A.det = ∏ i : Fin m, X i := Matrix.det_diagonal
  have hhom : A.det.IsHomogeneous m := isHomogeneous_det_of_linear A hA
  have hne : A.det ≠ 0 := by rw [hdet, Finset.prod_ne_zero_iff]; exact fun i _ ↦ X_ne_zero i
  exact ⟨A, hA, hdet, hhom, hne, hhom.totalDegree hne⟩

/-- Concrete vanishing witness over `ℚ`: a `2 × 2` repeated-row matrix of linear forms has
identically zero determinant. -/
theorem exists_isHomogeneous_det_eq_zero_rat :
    ∃ A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℚ),
      (∀ i j, (A i j).IsHomogeneous 1) ∧ A.det = 0 := by
  let A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℚ) :=
    Matrix.of fun _ j ↦ (X j : MvPolynomial (Fin 2) ℚ)
  exact ⟨A, fun _ j ↦ isHomogeneous_X (R := ℚ) j,
    Matrix.det_zero_of_row_eq (i := (0 : Fin 2)) (j := 1) (by decide) rfl⟩

end HomogeneousDetWitnesses

end MvPolynomial

/-! ### Part 3: Focal quadratic form of lines in `ℙ³` and 3rd-order jet calculus -/

namespace AlgebraicGeometry

section LineFocalForm

open Polynomial

variable {R : Type*} [CommRing R]

/-- The `2 × 2` focal matrix of a 2-parameter filling family of lines in `ℙ³` cut out locally by
dual hyperplane jets `(a_u, a_v)` and `(b_u, b_v)`, evaluated at a homogeneous point `x ∈ R⁴`. -/
def lineFocalMatrix (a_u a_v b_u b_v x : Fin 4 → R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => dotProduct a_u x | 0, 1 => dotProduct a_v x
    | 1, 0 => dotProduct b_u x | 1, 1 => dotProduct b_v x

theorem lineFocalMatrix_def (a_u a_v b_u b_v x : Fin 4 → R) :
    lineFocalMatrix a_u a_v b_u b_v x = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => dotProduct a_u x | 0, 1 => dotProduct a_v x
      | 1, 0 => dotProduct b_u x | 1, 1 => dotProduct b_v x := rfl

@[simp, grind =]
theorem lineFocalMatrix_zero_zero (a_u a_v b_u b_v x : Fin 4 → R) :
    lineFocalMatrix a_u a_v b_u b_v x 0 0 = dotProduct a_u x := rfl

@[simp, grind =]
theorem lineFocalMatrix_zero_one (a_u a_v b_u b_v x : Fin 4 → R) :
    lineFocalMatrix a_u a_v b_u b_v x 0 1 = dotProduct a_v x := rfl

@[simp, grind =]
theorem lineFocalMatrix_one_zero (a_u a_v b_u b_v x : Fin 4 → R) :
    lineFocalMatrix a_u a_v b_u b_v x 1 0 = dotProduct b_u x := rfl

@[simp, grind =]
theorem lineFocalMatrix_one_one (a_u a_v b_u b_v x : Fin 4 → R) :
    lineFocalMatrix a_u a_v b_u b_v x 1 1 = dotProduct b_v x := rfl

theorem lineFocalMatrix_add (a_u a_v b_u b_v x y : Fin 4 → R) :
    lineFocalMatrix a_u a_v b_u b_v (x + y) =
      lineFocalMatrix a_u a_v b_u b_v x + lineFocalMatrix a_u a_v b_u b_v y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem lineFocalMatrix_smul (a_u a_v b_u b_v x : Fin 4 → R) (c : R) :
    lineFocalMatrix a_u a_v b_u b_v (c • x) = c • lineFocalMatrix a_u a_v b_u b_v x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The focal quadratic determinant of a filling family of lines in `ℙ³` at `x ∈ R⁴`. -/
def lineFocalDet (a_u a_v b_u b_v x : Fin 4 → R) : R := (lineFocalMatrix a_u a_v b_u b_v x).det

theorem lineFocalDet_def (a_u a_v b_u b_v x : Fin 4 → R) :
    lineFocalDet a_u a_v b_u b_v x = (lineFocalMatrix a_u a_v b_u b_v x).det := rfl

/-- Explicit `2 × 2` determinant expansion of `lineFocalDet`. -/
theorem lineFocalDet_eq (a_u a_v b_u b_v x : Fin 4 → R) :
    lineFocalDet a_u a_v b_u b_v x =
      dotProduct a_u x * dotProduct b_v x - dotProduct a_v x * dotProduct b_u x := by
  rw [lineFocalDet, Matrix.det_fin_two]; rfl

@[simp, grind =]
theorem lineFocalDet_zero (a_u a_v b_u b_v : Fin 4 → R) :
    lineFocalDet a_u a_v b_u b_v 0 = 0 := by simp [lineFocalDet_eq]

/-- `lineFocalDet` is homogeneous of degree `2` in `x`. -/
theorem lineFocalDet_smul (a_u a_v b_u b_v x : Fin 4 → R) (c : R) :
    lineFocalDet a_u a_v b_u b_v (c • x) = c ^ 2 * lineFocalDet a_u a_v b_u b_v x := by
  simp only [lineFocalDet_eq, dotProduct_smul, smul_eq_mul]; ring

/-- Quadratic expansion of `lineFocalDet` along `x₀ • p + x₁ • q`. -/
theorem lineFocalDet_linear_comb (a_u a_v b_u b_v p q : Fin 4 → R) (x₀ x₁ : R) :
    lineFocalDet a_u a_v b_u b_v (x₀ • p + x₁ • q) =
      x₀ ^ 2 * lineFocalDet a_u a_v b_u b_v p +
        x₀ * x₁ * (dotProduct a_u p * dotProduct b_v q + dotProduct a_u q * dotProduct b_v p -
          dotProduct a_v p * dotProduct b_u q - dotProduct a_v q * dotProduct b_u p) +
        x₁ ^ 2 * lineFocalDet a_u a_v b_u b_v q := by
  simp only [lineFocalDet_eq, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring

/-- The focal polynomial in `R[X]` restricting `lineFocalDet` to `t ↦ p + t • q`. -/
noncomputable def lineFocalPoly (a_u a_v b_u b_v p q : Fin 4 → R) : Polynomial R :=
  (C (dotProduct a_u p) + C (dotProduct a_u q) * X) *
      (C (dotProduct b_v p) + C (dotProduct b_v q) * X) -
    (C (dotProduct a_v p) + C (dotProduct a_v q) * X) *
      (C (dotProduct b_u p) + C (dotProduct b_u q) * X)

theorem lineFocalPoly_def (a_u a_v b_u b_v p q : Fin 4 → R) :
    lineFocalPoly a_u a_v b_u b_v p q =
      (C (dotProduct a_u p) + C (dotProduct a_u q) * X) *
          (C (dotProduct b_v p) + C (dotProduct b_v q) * X) -
        (C (dotProduct a_v p) + C (dotProduct a_v q) * X) *
          (C (dotProduct b_u p) + C (dotProduct b_u q) * X) := rfl

/-- Explicit quadratic normal form of `lineFocalPoly` in powers of `Polynomial.X`. -/
theorem lineFocalPoly_eq_quadratic (a_u a_v b_u b_v p q : Fin 4 → R) :
    lineFocalPoly a_u a_v b_u b_v p q =
      C (lineFocalDet a_u a_v b_u b_v p) +
        C (dotProduct a_u p * dotProduct b_v q + dotProduct a_u q * dotProduct b_v p -
          dotProduct a_v p * dotProduct b_u q - dotProduct a_v q * dotProduct b_u p) * X +
        C (lineFocalDet a_u a_v b_u b_v q) * X ^ 2 := by
  simp only [lineFocalPoly_def, lineFocalDet_eq, map_sub, map_add, map_mul]; ring

/-- Evaluating `lineFocalPoly` at `t : R` recovers `lineFocalDet` at `p + t • q`. -/
@[simp, grind =]
theorem eval_lineFocalPoly (a_u a_v b_u b_v p q : Fin 4 → R) (t : R) :
    eval t (lineFocalPoly a_u a_v b_u b_v p q) = lineFocalDet a_u a_v b_u b_v (p + t • q) := by
  simp only [lineFocalPoly_def, lineFocalDet_eq, dotProduct_add, dotProduct_smul, smul_eq_mul,
    eval_sub, eval_mul, eval_add, eval_C, eval_X]
  ring

@[simp]
theorem coeff_lineFocalPoly_zero (a_u a_v b_u b_v p q : Fin 4 → R) :
    (lineFocalPoly a_u a_v b_u b_v p q).coeff 0 = lineFocalDet a_u a_v b_u b_v p := by
  rw [coeff_zero_eq_eval_zero, eval_lineFocalPoly, zero_smul, add_zero]

@[simp]
theorem coeff_lineFocalPoly_two (a_u a_v b_u b_v p q : Fin 4 → R) :
    (lineFocalPoly a_u a_v b_u b_v p q).coeff 2 = lineFocalDet a_u a_v b_u b_v q := by
  rw [lineFocalPoly_eq_quadratic]
  simp only [coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]
  simp

/-- Every coefficient of `lineFocalPoly` in degree strictly greater than `2` vanishes. -/
theorem coeff_lineFocalPoly_of_gt_two (a_u a_v b_u b_v p q : Fin 4 → R) {n : ℕ} (hn : 2 < n) :
    (lineFocalPoly a_u a_v b_u b_v p q).coeff n = 0 := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  rw [lineFocalPoly_eq_quadratic]
  simp only [coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow, h0, h1, h2, ite_false, add_zero]

/-- The degree of `lineFocalPoly` is at most `2` in `WithBot ℕ`. -/
theorem degree_lineFocalPoly_le_two (a_u a_v b_u b_v p q : Fin 4 → R) :
    (lineFocalPoly a_u a_v b_u b_v p q).degree ≤ 2 := by
  rw [degree_le_iff_coeff_zero]
  exact fun _ hm ↦ coeff_lineFocalPoly_of_gt_two a_u a_v b_u b_v p q (by exact_mod_cast hm)

/-- The natural degree of `lineFocalPoly` is at most `2`. -/
theorem natDegree_lineFocalPoly_le_two (a_u a_v b_u b_v p q : Fin 4 → R) :
    (lineFocalPoly a_u a_v b_u b_v p q).natDegree ≤ 2 :=
  natDegree_le_of_degree_le (degree_lineFocalPoly_le_two a_u a_v b_u b_v p q)

/-- Over an integral domain, a nonzero focal polynomial `lineFocalPoly` has at most `2` roots
counted with multiplicity. -/
theorem card_roots_lineFocalPoly_le_two [IsDomain R] (a_u a_v b_u b_v p q : Fin 4 → R)
    (hne : lineFocalPoly a_u a_v b_u b_v p q ≠ 0) :
    (lineFocalPoly a_u a_v b_u b_v p q).roots.card ≤ 2 :=
  WithBot.coe_le_coe.mp
    ((card_roots hne).trans (degree_lineFocalPoly_le_two a_u a_v b_u b_v p q))

/-- Over an integral domain, if `lineFocalPoly` is nonzero then any finite set of affine focal
parameters `t` with `lineFocalDet a_u a_v b_u b_v (p + t • q) = 0` has cardinality at most `2`. -/
theorem card_finset_isRoot_lineFocalPoly_le_two [IsDomain R] (a_u a_v b_u b_v p q : Fin 4 → R)
    (hne : lineFocalPoly a_u a_v b_u b_v p q ≠ 0) (S : Finset R)
    (hS : ∀ t ∈ S, lineFocalDet a_u a_v b_u b_v (p + t • q) = 0) : S.card ≤ 2 := by
  classical
  have hsub : S.val ≤ (lineFocalPoly a_u a_v b_u b_v p q).roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro t ht
    rw [mem_roots hne, IsRoot, eval_lineFocalPoly]
    exact hS t (Finset.mem_def.mpr ht)
  exact (Multiset.card_le_card hsub).trans (card_roots_lineFocalPoly_le_two a_u a_v b_u b_v p q hne)

end LineFocalForm

section AsymptoticJets

open Polynomial

variable {R : Type*} [CommRing R]

/-- First-order tangency: if `a · p_u = 0` and `a_u · p + a · p_u = 0`, then `a_u · p = 0`. -/
theorem dotProduct_eq_zero_of_tangency {a a_u p p_u : Fin 4 → R}
    (h1 : dotProduct a p_u = 0) (h2 : dotProduct a_u p + dotProduct a p_u = 0) :
    dotProduct a_u p = 0 := by rw [h1, add_zero] at h2; exact h2

/-- If `a_u · p = 0` and `a_v · p = 0`, then `p` is a focus: `lineFocalDet = 0`. -/
theorem lineFocalDet_eq_zero_of_tangent {a_u a_v b_u b_v p : Fin 4 → R}
    (hu : dotProduct a_u p = 0) (hv : dotProduct a_v p = 0) :
    lineFocalDet a_u a_v b_u b_v p = 0 := by
  rw [lineFocalDet_eq, hu, hv, zero_mul, zero_mul, sub_self]

/-- Under first-order tangency (`a_u · p = 0` and `a_v · p = 0`), `t = 0` is a root of
`lineFocalPoly a_u a_v b_u b_v p q`. -/
theorem isRoot_zero_lineFocalPoly_of_tangent {a_u a_v b_u b_v p q : Fin 4 → R}
    (hu : dotProduct a_u p = 0) (hv : dotProduct a_v p = 0) :
    IsRoot (lineFocalPoly a_u a_v b_u b_v p q) 0 := by
  rw [IsRoot, eval_lineFocalPoly, zero_smul, add_zero]
  exact lineFocalDet_eq_zero_of_tangent hu hv

/-- **3rd-Order Asymptotic Leibniz Jet Identities**: from `a · p_u = 0`, `a · p_uu = 0`, and the
differentiated incidence relations up to order `3`, deduce `a_u · p = 0`, `a_u · p_u = 0`,
`a_uu · p = 0`, and `a_uu · p_u = a · p_uuu`. -/
theorem asymptotic_leibniz_identities {a a_u a_uu p p_u p_uu p_uuu : Fin 4 → R}
    (h1 : dotProduct a p_u = 0) (h2 : dotProduct a p_uu = 0)
    (h3 : dotProduct a_u p + dotProduct a p_u = 0)
    (h4 : dotProduct a_u p_u + dotProduct a p_uu = 0)
    (h5 : dotProduct a_uu p + dotProduct a_u p_u = 0)
    (h6 : dotProduct a_u p_uu + dotProduct a p_uuu = 0)
    (h7 : dotProduct a_uu p_u + 2 * dotProduct a_u p_uu + dotProduct a p_uuu = 0) :
    dotProduct a_u p = 0 ∧ dotProduct a_u p_u = 0 ∧ dotProduct a_uu p = 0 ∧
      dotProduct a_uu p_u = dotProduct a p_uuu := by
  have haup : dotProduct a_u p = 0 := dotProduct_eq_zero_of_tangency h1 h3
  have haupu : dotProduct a_u p_u = 0 := dotProduct_eq_zero_of_tangency h2 h4
  have hauup : dotProduct a_uu p = 0 := by rw [haupu, add_zero] at h5; exact h5
  have hauupu : dotProduct a_uu p_u = dotProduct a p_uuu := by
    rw [eq_neg_of_add_eq_zero_left h6] at h7
    exact sub_eq_zero.mp (by
      calc dotProduct a_uu p_u - dotProduct a p_uuu
          = dotProduct a_uu p_u + 2 * (-dotProduct a p_uuu) + dotProduct a p_uuu := by ring
        _ = 0 := h7)
  exact ⟨haup, haupu, hauup, hauupu⟩

/-- Asymptotic focal determinant formula along `x₀ • p + x₁ • p_u`. -/
theorem lineFocalDet_asymptotic {a_u a_v a_uu a_uv p p_u : Fin 4 → R}
    (h1 : dotProduct a_u p = 0) (h2 : dotProduct a_v p = 0)
    (h3 : dotProduct a_u p_u = 0) (h4 : dotProduct a_uu p = 0) (x₀ x₁ : R) :
    lineFocalDet a_u a_v a_uu a_uv (x₀ • p + x₁ • p_u) =
      -(x₁ ^ 2 * (dotProduct a_v p_u * dotProduct a_uu p_u)) := by
  simp only [lineFocalDet_eq, dotProduct_add, dotProduct_smul, smul_eq_mul, h1, h2, h3, h4]; ring

/-- Asymptotic focal polynomial formula: `lineFocalPoly = C (-(a_v · p_u * a_uu · p_u)) * X ^ 2`. -/
theorem lineFocalPoly_asymptotic {a_u a_v a_uu a_uv p p_u : Fin 4 → R}
    (h1 : dotProduct a_u p = 0) (h2 : dotProduct a_v p = 0)
    (h3 : dotProduct a_u p_u = 0) (h4 : dotProduct a_uu p = 0) :
    lineFocalPoly a_u a_v a_uu a_uv p p_u =
      C (-(dotProduct a_v p_u * dotProduct a_uu p_u)) * X ^ 2 := by
  simp only [lineFocalPoly_def, h1, h2, h3, h4, map_zero, zero_mul, add_zero, zero_add,
    zero_sub, map_neg, map_mul]
  ring

/-- Over an integral domain, if `a_v · p_u ≠ 0` and `a_uu · p_u ≠ 0` in the asymptotic regime,
then `lineFocalPoly a_u a_v a_uu a_uv p p_u` is nonzero. -/
theorem lineFocalPoly_asymptotic_ne_zero [IsDomain R] {a_u a_v a_uu a_uv p p_u : Fin 4 → R}
    (h1 : dotProduct a_u p = 0) (h2 : dotProduct a_v p = 0)
    (h3 : dotProduct a_u p_u = 0) (h4 : dotProduct a_uu p = 0)
    (hv : dotProduct a_v p_u ≠ 0) (huu : dotProduct a_uu p_u ≠ 0) :
    lineFocalPoly a_u a_v a_uu a_uv p p_u ≠ 0 := by
  rw [lineFocalPoly_asymptotic h1 h2 h3 h4]
  exact mul_ne_zero (C_ne_zero.mpr (neg_ne_zero.mpr (mul_ne_zero hv huu)))
    (pow_ne_zero 2 X_ne_zero)

/-- Over an integral domain, if `a_v · p_u ≠ 0` and `a_uu · p_u ≠ 0` in the asymptotic regime,
then `t = 0` is a double root (`rootMultiplicity = 2`) of `lineFocalPoly`. -/
theorem rootMultiplicity_zero_lineFocalPoly_asymptotic [IsDomain R]
    {a_u a_v a_uu a_uv p p_u : Fin 4 → R}
    (h1 : dotProduct a_u p = 0) (h2 : dotProduct a_v p = 0)
    (h3 : dotProduct a_u p_u = 0) (h4 : dotProduct a_uu p = 0)
    (hv : dotProduct a_v p_u ≠ 0) (huu : dotProduct a_uu p_u ≠ 0) :
    rootMultiplicity 0 (lineFocalPoly a_u a_v a_uu a_uv p p_u) = 2 := by
  rw [lineFocalPoly_asymptotic h1 h2 h3 h4,
    rootMultiplicity_C_mul (neg_ne_zero.mpr (mul_ne_zero hv huu))]
  simpa using rootMultiplicity_X_sub_C_pow (R := R) 0 2

/-- When `a_uu · p_u = 0` (contact order at least `3`) in the asymptotic regime,
`lineFocalPoly a_u a_v a_uu a_uv p p_u` vanishes identically. -/
theorem lineFocalPoly_asymptotic_eq_zero_of_contact_three {a_u a_v a_uu a_uv p p_u : Fin 4 → R}
    (h1 : dotProduct a_u p = 0) (h2 : dotProduct a_v p = 0)
    (h3 : dotProduct a_u p_u = 0) (h4 : dotProduct a_uu p = 0) (huu : dotProduct a_uu p_u = 0) :
    lineFocalPoly a_u a_v a_uu a_uv p p_u = 0 := by
  rw [lineFocalPoly_asymptotic h1 h2 h3 h4, huu, mul_zero, neg_zero, map_zero, zero_mul]

/-- Combined 3rd-order asymptotic jet focal formula: under the full 3rd-order asymptotic Leibniz
relations and `a_v · p = 0`, `lineFocalPoly = C (-(a_v · p_u * a · p_uuu)) * X ^ 2`. -/
theorem lineFocalPoly_eq_C_mul_X_sq_of_asymptotic_jets
    {a a_u a_v a_uu a_uv p p_u p_uu p_uuu : Fin 4 → R}
    (h1 : dotProduct a p_u = 0) (h2 : dotProduct a p_uu = 0)
    (h3 : dotProduct a_u p + dotProduct a p_u = 0) (hv0 : dotProduct a_v p = 0)
    (h4 : dotProduct a_u p_u + dotProduct a p_uu = 0)
    (h5 : dotProduct a_uu p + dotProduct a_u p_u = 0)
    (h6 : dotProduct a_u p_uu + dotProduct a p_uuu = 0)
    (h7 : dotProduct a_uu p_u + 2 * dotProduct a_u p_uu + dotProduct a p_uuu = 0) :
    lineFocalPoly a_u a_v a_uu a_uv p p_u =
      C (-(dotProduct a_v p_u * dotProduct a p_uuu)) * X ^ 2 := by
  obtain ⟨haup, haupu, hauup, hauupu⟩ := asymptotic_leibniz_identities h1 h2 h3 h4 h5 h6 h7
  rw [lineFocalPoly_asymptotic haup hv0 haupu hauup, hauupu]

end AsymptoticJets

section LineFocalWitnesses

/-- Concrete double-focus witness over `ℚ`: explicit nonzero 3rd-order jet vectors in `ℚ⁴`
satisfying all asymptotic Leibniz relations with `a_v · p_u = 1 ≠ 0` and `a · p_uuu = 1 ≠ 0`,
yielding a nonzero focal polynomial with `rootMultiplicity 0 = 2`. -/
theorem exists_lineFocalPoly_double_root_rat :
    ∃ (a a_u a_v a_uu a_uv p p_u p_uu p_uuu : Fin 4 → ℚ),
      dotProduct a p_u = 0 ∧ dotProduct a p_uu = 0 ∧
      dotProduct a_u p + dotProduct a p_u = 0 ∧ dotProduct a_v p = 0 ∧
      dotProduct a_u p_u + dotProduct a p_uu = 0 ∧ dotProduct a_uu p + dotProduct a_u p_u = 0 ∧
      dotProduct a_u p_uu + dotProduct a p_uuu = 0 ∧
      dotProduct a_uu p_u + 2 * dotProduct a_u p_uu + dotProduct a p_uuu = 0 ∧
      lineFocalPoly a_u a_v a_uu a_uv p p_u ≠ 0 ∧
      Polynomial.rootMultiplicity 0 (lineFocalPoly a_u a_v a_uu a_uv p p_u) = 2 := by
  refine ⟨Pi.single 3 1, Pi.single 2 (-1), Pi.single 1 1, Pi.single 1 1, Pi.single 0 1,
    Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, Pi.single 3 1,
    by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp; ring, ?_, ?_⟩
  · exact lineFocalPoly_asymptotic_ne_zero (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp)
  · exact rootMultiplicity_zero_lineFocalPoly_asymptotic (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp)

/-- Concrete contact-order-3 vanishing witness over `ℚ`: explicit nonzero 3rd-order jet vectors in
`ℚ⁴` satisfying all asymptotic Leibniz relations with `a_v · p_u = 1 ≠ 0` and `a · p_uuu = 0`,
yielding an identically zero focal polynomial. -/
theorem exists_lineFocalPoly_contact_three_zero_rat :
    ∃ (a a_u a_v a_uu a_uv p p_u p_uu p_uuu : Fin 4 → ℚ),
      a ≠ 0 ∧ p ≠ 0 ∧ p_u ≠ 0 ∧ dotProduct a_v p_u ≠ 0 ∧
      dotProduct a p_u = 0 ∧ dotProduct a p_uu = 0 ∧ dotProduct a p_uuu = 0 ∧
      dotProduct a_u p + dotProduct a p_u = 0 ∧ dotProduct a_v p = 0 ∧
      dotProduct a_u p_u + dotProduct a p_uu = 0 ∧ dotProduct a_uu p + dotProduct a_u p_u = 0 ∧
      dotProduct a_u p_uu + dotProduct a p_uuu = 0 ∧
      dotProduct a_uu p_u + 2 * dotProduct a_u p_uu + dotProduct a p_uuu = 0 ∧
      lineFocalPoly a_u a_v a_uu a_uv p p_u = 0 := by
  refine ⟨Pi.single 3 1, Pi.single 3 1, Pi.single 1 1, Pi.single 3 1, Pi.single 0 1,
    Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, Pi.single 2 1,
    fun h ↦ by simpa using congrFun h 3, fun h ↦ by simpa using congrFun h 0,
    fun h ↦ by simpa using congrFun h 1, by simp, by simp, by simp, by simp, by simp, by simp,
    by simp, by simp, by simp, by simp,
    lineFocalPoly_asymptotic_eq_zero_of_contact_three
      (by simp) (by simp) (by simp) (by simp) (by simp)⟩

end LineFocalWitnesses

end AlgebraicGeometry
