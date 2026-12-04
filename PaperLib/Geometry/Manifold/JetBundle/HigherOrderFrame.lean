module

public import PaperLib.Geometry.Manifold.JetBundle.HigherOrder
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList

import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Geometry.Manifold.DifferentialOperator.Coordinates
import TauCeti.Geometry.Manifold.MFDeriv.Localized

/-!
# First-Order Naturality, Coordinate Taylor Frames, and Matrix Continuity

Continuation of `PaperLib.Geometry.Manifold.JetBundle.HigherOrder`. This module establishes:
1. Canonical first-order isomorphism $T_x^{(1)} M \simeq_{\mathbb{R}} T_x M$ intertwining
   $D_x^{(1)} \phi$ with `mfderiv IM IN φ x`.
2. Coordinate Taylor equivalences `covelocityBasisEquiv` and `covelocityChartEquiv` identifying
   $T_x^{r*} M$ with `MultiIndex n r → ℝ`, plus `FiniteDimensional` and exact rank formulas
   $\dim_{\mathbb{R}} T_x^{r*} M = \dim_{\mathbb{R}} T_x^{(r)} M = \binom{n + r}{r} - 1 =
   \sum_{k = 1}^r \binom{n + k - 1}{k}$.
3. Dual local chart frames `higherTangentChartFrame`, continuous dependence of
   `higherDerivChartMatrix`, and invertible continuous overlap transitions
   `higherTangentTransition`.

## Main declarations

- `Manifold.covelocityOneEquivCotangent`, `Manifold.higherTangentOneEquiv`,
  `Manifold.higherTangentOneEquiv_naturality`, `Manifold.higherTangentOneEquiv_comp_higherDerivAt`.
- `Manifold.multiIndexDirList`, `Manifold.multiIndexDeriv`, `Manifold.covelocityBasisEquiv`,
  `Manifold.covelocityChartEquiv`, `Manifold.finrank_covelocitySpace_eq_choose`,
  `Manifold.finrank_covelocitySpace_eq_sum`, `Manifold.finrank_higherTangentSpace_eq_choose`,
  `Manifold.finrank_higherTangentSpace_eq_sum`.
- `Manifold.higherTangentBasisFrame`, `Manifold.higherTangentChartFrame`,
  `Manifold.higherTangentChartBasisVec`, `Manifold.higherDerivBasisMatrix`,
  `Manifold.higherDerivChartMatrix`, `Manifold.continuousOn_higherDerivChartMatrix`,
  `Manifold.higherTangentTransition`, `Manifold.continuousOn_higherTangentTransition`.
- `Manifold.higherDerivAt_two_planeBasisY`, `Manifold.higherDerivAt_two_planeBasisZ`,
  `Manifold.higherDerivAt_two_planeBasisYY`, `Manifold.higherDerivAt_two_planeBasisYZ`,
  `Manifold.higherDerivAt_two_planeBasisZZ`.
- `Manifold.finrank_higherTangentSpace_real_two`, `Manifold.finrank_higherTangentSpace_fin2_two`,
  `Manifold.finrank_higherTangentSpace_euclidean2_two`,
  `Manifold.higherDerivAt_one_sq_zero`, `Manifold.higherDerivAt_two_sq_zero_ne_zero`.
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

namespace Manifold

/-! ### Canonical first-order isomorphism $T_x^{(1)} M \simeq_{\mathbb{R}} T_x M$ -/

section FirstOrderIso

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]

omit [FiniteDimensional ℝ E₁] [IsManifold I₁ ∞ M₁] in
private theorem mvfderiv_apply_eq_fderiv_extChartAt {x : M₁}
    (f : C^∞⟮I₁, M₁; 𝓘(ℝ, ℝ), ℝ⟯) (w : TangentSpace I₁ x) :
    mvfderiv I₁ f x w = fderiv ℝ (⇑f ∘ (extChartAt I₁ x).symm) (extChartAt I₁ x x) w := by
  rw [mvfderiv_apply_eq_mfderiv_apply]
  have hw := ((f.contMDiff.mdifferentiable (by simp)).mdifferentiableAt (x := x)).hasMFDerivAt.2
  rw [I₁.range_eq_univ, hasFDerivWithinAt_univ] at hw
  exact (congrArg (fun L : E₁ →L[ℝ] ℝ ↦ L w) hw.fderiv).symm

private theorem mvfderiv_eq_of_hasSameJetAt_one {x : M₁}
    {f g : C^∞⟮I₁, M₁; 𝓘(ℝ, ℝ), ℝ⟯} (h : HasSameJetAt I₁ 𝓘(ℝ, ℝ) 1 x f g) :
    mvfderiv I₁ f x = mvfderiv I₁ g x := by
  have hd1 := ((hasSameJetAt_iff_extChartAt f.contMDiff g.contMDiff).mp h).2 1 le_rfl
  have hchartR : (extChartAt 𝓘(ℝ, ℝ) (f x) : ℝ → ℝ) = id := by ext t; simp
  rw [hchartR, Function.id_comp, Function.id_comp] at hd1; ext v
  let m : Fin 1 → E₁ := fun _ ↦ (v : E₁)
  have h1 := congrArg (fun M : E₁ [×1]→L[ℝ] ℝ ↦ M m) hd1
  rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply] at h1
  exact (mvfderiv_apply_eq_fderiv_extChartAt f v).trans
    (h1.trans (mvfderiv_apply_eq_fderiv_extChartAt g v).symm)

private theorem hasSameJetAt_one_of_mvfderiv_eq {x : M₁} {f g : C^∞⟮I₁, M₁; 𝓘(ℝ, ℝ), ℝ⟯}
    (hf0 : f x = 0) (hg0 : g x = 0) (hd : mvfderiv I₁ f x = mvfderiv I₁ g x) :
    HasSameJetAt I₁ 𝓘(ℝ, ℝ) 1 x f g := by
  refine (hasSameJetAt_iff_extChartAt f.contMDiff g.contMDiff).mpr
    ⟨hf0.trans hg0.symm, fun k hk ↦ ?_⟩
  have hchartR : (extChartAt 𝓘(ℝ, ℝ) (f x) : ℝ → ℝ) = id := by ext t; simp
  rw [hchartR, Function.id_comp, Function.id_comp]; interval_cases k
  · ext m; simp [Subsingleton.elim m Fin.elim0, hf0, hg0]
  · ext m; let w : TangentSpace I₁ x := m 0
    rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply,
      ← mvfderiv_apply_eq_fderiv_extChartAt f w, ← mvfderiv_apply_eq_fderiv_extChartAt g w, hd]

variable (I₁) in
/-- Canonical linear map $T_x^{1*} M_1 \to_{\mathbb{R}} (T_x M_1)^*$ sending `j_x^1 f` (`f x = 0`)
to `(mvfderiv I₁ f x).toLinearMap`. -/
noncomputable def covelocityOneToCotangent (x : M₁) :
    CovelocitySpace I₁ 1 x →ₗ[ℝ] Module.Dual ℝ (TangentSpace I₁ x) where
  toFun u := Quotient.lift
    (fun f : C^∞⟮I₁, M₁; 𝓘(ℝ, ℝ), ℝ⟯ ↦
      ((mvfderiv I₁ f x).toLinearMap : Module.Dual ℝ (TangentSpace I₁ x)))
    (fun _ _ h ↦ congrArg ContinuousLinearMap.toLinearMap (mvfderiv_eq_of_hasSameJetAt_one h)) u.1
  map_add' u v := by
    rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
    rcases covelocityMk_surjective v with ⟨g, hg, rfl⟩; ext w
    change mvfderiv I₁ (⇑f + ⇑g) x w = mvfderiv I₁ f x w + mvfderiv I₁ g x w
    exact congr($(mvfderiv_add (f.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
      (g.contMDiff.mdifferentiable (by simp)).mdifferentiableAt) w)
  map_smul' a u := by
    rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩; ext w
    change mvfderiv I₁ (a • ⇑f) x w = a • mvfderiv I₁ f x w
    exact congr($(TauCeti.mvfderiv_const_smul_field (I := I₁) (⇑f) x a) w)

@[simp]
theorem covelocityOneToCotangent_covelocityMk (x : M₁) (f : C^∞⟮I₁, M₁; 𝓘(ℝ, ℝ), ℝ⟯)
    (hf : f x = 0) (v : TangentSpace I₁ x) :
    covelocityOneToCotangent I₁ x (covelocityMk 1 f hf) v = mfderiv I₁ 𝓘(ℝ, ℝ) f x v :=
  mvfderiv_apply_eq_mfderiv_apply f x v

variable [T2Space M₁] [T2Space M₂]

variable (I₁) in
/-- Canonical linear isomorphism $T_x^{1*} M_1 \simeq_{\mathbb{R}} (T_x M_1)^*$ sending a 1-jet
`j_x^1 f` (`f x = 0`) to `(mfderiv I₁ 𝓘(ℝ, ℝ) f x).toLinearMap`. -/
noncomputable def covelocityOneEquivCotangent (x : M₁) :
    CovelocitySpace I₁ 1 x ≃ₗ[ℝ] Module.Dual ℝ (TangentSpace I₁ x) :=
  LinearEquiv.ofBijective (covelocityOneToCotangent I₁ x)
    ⟨fun u v huv ↦ by
      rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
      rcases covelocityMk_surjective v with ⟨g, hg, rfl⟩
      refine (covelocityMk_eq_iff 1 _ _ _ _).mpr (hasSameJetAt_one_of_mvfderiv_eq hf hg ?_)
      ext w; have hw := congrArg (· w) huv
      rwa [covelocityOneToCotangent_covelocityMk, covelocityOneToCotangent_covelocityMk,
        ← mvfderiv_apply_eq_mfderiv_apply, ← mvfderiv_apply_eq_mfderiv_apply] at hw,
    fun α ↦ by
      obtain ⟨f, hf0, hfd⟩ := TauCeti.exists_contMDiffMap_mvfderiv_eq (I := I₁) x (0 : ℝ)
        (LinearMap.toContinuousLinearMap (α : E₁ →ₗ[ℝ] ℝ))
      refine ⟨covelocityMk 1 f hf0, ?_⟩; ext v
      rw [covelocityOneToCotangent_covelocityMk, ← mvfderiv_apply_eq_mfderiv_apply, hfd]
      exact LinearMap.coe_toContinuousLinearMap' (α : E₁ →ₗ[ℝ] ℝ) ▸ rfl⟩

@[simp]
theorem covelocityOneEquivCotangent_covelocityMk (x : M₁) (f : C^∞⟮I₁, M₁; 𝓘(ℝ, ℝ), ℝ⟯)
    (hf : f x = 0) (v : TangentSpace I₁ x) :
    covelocityOneEquivCotangent I₁ x (covelocityMk 1 f hf) v = mfderiv I₁ 𝓘(ℝ, ℝ) f x v :=
  covelocityOneToCotangent_covelocityMk x f hf v

variable (I₁) in
/-- Canonical first-order isomorphism $T_x^{(1)} M_1 \simeq_{\mathbb{R}} T_x M_1$ identifying the
first-order tangent space `(CovelocitySpace I₁ 1 x)*` with `TangentSpace I₁ x`. -/
@[expose]
noncomputable def higherTangentOneEquiv (x : M₁) :
    HigherTangentSpace I₁ 1 x ≃ₗ[ℝ] TangentSpace I₁ x :=
  (covelocityOneEquivCotangent I₁ x).dualMap.symm.trans
    (Module.evalEquiv ℝ (TangentSpace I₁ x)).symm

@[simp]
theorem higherTangentOneEquiv_symm_apply_covelocityMk (x : M₁) (v : TangentSpace I₁ x)
    (f : C^∞⟮I₁, M₁; 𝓘(ℝ, ℝ), ℝ⟯) (hf : f x = 0) :
    (higherTangentOneEquiv I₁ x).symm v (covelocityMk 1 f hf) = mfderiv I₁ 𝓘(ℝ, ℝ) f x v :=
  covelocityOneEquivCotangent_covelocityMk x f hf v

/-- Naturality of `higherTangentOneEquiv`: the canonical isomorphism $T_x^{(1)} M \simeq T_x M$
intertwines $D_x^{(1)} \phi$ (`higherDerivAt I₁ I₂ 1 x φ hφ`) with `(mfderiv I₁ I₂ φ x).toLinearMap`
(`V2.tex`, §2.1, commutative square). -/
theorem higherTangentOneEquiv_naturality {x : M₁} {φ : M₁ → M₂} (hφ : ContMDiff I₁ I₂ ∞ φ)
    (v : HigherTangentSpace I₁ 1 x) :
    higherTangentOneEquiv I₂ (φ x) (higherDerivAt I₁ I₂ 1 x φ hφ v) =
      mfderiv I₁ I₂ φ x (higherTangentOneEquiv I₁ x v) := by
  apply (higherTangentOneEquiv I₂ (φ x)).symm.injective; rw [LinearEquiv.symm_apply_apply]
  obtain ⟨w, rfl⟩ := (higherTangentOneEquiv I₁ x).symm.surjective v
  rw [LinearEquiv.apply_symm_apply]; ext u
  rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
  rw [higherDerivAt_apply, covelocityPullback_covelocityMk,
    higherTangentOneEquiv_symm_apply_covelocityMk, higherTangentOneEquiv_symm_apply_covelocityMk]
  change mfderiv I₁ 𝓘(ℝ, ℝ) (⇑f ∘ φ) x w = mfderiv I₂ 𝓘(ℝ, ℝ) f (φ x) (mfderiv I₁ I₂ φ x w)
  rw [mfderiv_comp x (f.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    (hφ.mdifferentiable (by simp)).mdifferentiableAt, ContinuousLinearMap.comp_apply]

/-- Linear-map form of `higherTangentOneEquiv_naturality`:
`higherTangentOneEquiv ∘ₗ higherDerivAt 1 = mfderiv ∘ₗ higherTangentOneEquiv`. -/
theorem higherTangentOneEquiv_comp_higherDerivAt {x : M₁} {φ : M₁ → M₂}
    (hφ : ContMDiff I₁ I₂ ∞ φ) :
    (higherTangentOneEquiv I₂ (φ x)).toLinearMap.comp (higherDerivAt I₁ I₂ 1 x φ hφ) =
      (mfderiv I₁ I₂ φ x).toLinearMap.comp (higherTangentOneEquiv I₁ x).toLinearMap :=
  LinearMap.ext (higherTangentOneEquiv_naturality hφ)

end FirstOrderIso

/-! ### Coordinate Taylor equivalences and exact rank formulas -/

section TaylorCoordinates

/-- The list of basis directions `(b 0, …, b 0, …, b (n - 1), …, b (n - 1))` in `E` with `b i`
repeated `α i` times, for a multi-index `α : Fin n → ℕ`. -/
@[expose]
noncomputable def multiIndexDirList {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (b : Module.Basis (Fin n) ℝ E) (α : Fin n → ℕ) : List E :=
  (List.finRange n).flatMap fun i ↦ List.replicate (α i) (b i)

theorem multiIndexDirList_def {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (b : Module.Basis (Fin n) ℝ E) (α : Fin n → ℕ) :
    multiIndexDirList b α = (List.finRange n).flatMap fun i ↦ List.replicate (α i) (b i) := rfl

@[simp]
theorem length_multiIndexDirList {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (b : Module.Basis (Fin n) ℝ E) (α : Fin n → ℕ) :
    (multiIndexDirList b α).length = ∑ i, α i := by
  simp only [multiIndexDirList, List.length_flatMap, List.length_replicate]
  rw [← List.ofFn_eq_map, List.sum_ofFn]

@[simp]
theorem multiIndexDirList_zero {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (b : Module.Basis (Fin n) ℝ E) : multiIndexDirList b (0 : Fin n → ℕ) = [] := by
  simp [multiIndexDirList]

/-- The mixed partial derivative `∂^α g(z)` along a basis `b : Module.Basis (Fin n) ℝ E` for a
multi-index `α : Fin n → ℕ`, defined via `TauCeti.iteratedFDerivAlong`. -/
@[expose]
noncomputable def multiIndexDeriv {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin n) ℝ E) (α : Fin n → ℕ) (g : E → ℝ) (z : E) : ℝ :=
  TauCeti.iteratedFDerivAlong ℝ (multiIndexDirList b α) g z

theorem multiIndexDeriv_def {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin n) ℝ E) (α : Fin n → ℕ) (g : E → ℝ) (z : E) :
    multiIndexDeriv b α g z = TauCeti.iteratedFDerivAlong ℝ (multiIndexDirList b α) g z := rfl

@[simp]
theorem multiIndexDeriv_zero {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin n) ℝ E) (g : E → ℝ) (z : E) : multiIndexDeriv b 0 g z = g z := by
  simp [multiIndexDeriv]

section BasisEquiv

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem count_multiIndexDirList [DecidableEq E] (b : Module.Basis (Fin n) ℝ E)
    (β : Fin n → ℕ) (v : E) :
    (multiIndexDirList b β).count v = ∑ j : Fin n, if b j = v then β j else 0 := by
  simp only [multiIndexDirList, List.count_flatMap]; rw [← List.ofFn_eq_map, List.sum_ofFn]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [List.count_replicate]

private theorem multiIndexDirList_add_single_perm (b : Module.Basis (Fin n) ℝ E)
    (α : Fin n → ℕ) (i : Fin n) :
    (multiIndexDirList b (α + Pi.single i 1)).Perm (multiIndexDirList b α ++ [b i]) := by
  classical
  refine List.perm_iff_count.mpr fun v ↦ ?_
  rw [List.count_append, count_multiIndexDirList, count_multiIndexDirList,
    show [b i].count v = if b i = v then 1 else 0 by simp [List.count_singleton, beq_iff_eq]]
  have hsum : (∑ j : Fin n, if b j = v then (α + (Pi.single i 1 : Fin n → ℕ)) j else 0) =
      (∑ j : Fin n, if b j = v then α j else 0) +
        (∑ j : Fin n, if b j = v then (Pi.single i 1 : Fin n → ℕ) j else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (if b j = v then α j + (Pi.single i 1 : Fin n → ℕ) j else 0) = _; split_ifs <;> simp
  rw [hsum]; congr 1; rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- On smooth functions `f : C^∞(E, ℝ)`, `multiIndexDeriv b α f` agrees pointwise with the
algebraic derivation monomial `TauCeti.multiIndexDeriv` along `TauCeti.lineDerivation ℝ (b i)`. -/
private theorem multiIndexDeriv_eq_tauCeti_multiIndexDeriv
    (b : Module.Basis (Fin n) ℝ E) (α : Fin n → ℕ) (f : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, ℝ), ℝ⟯) (z : E) :
    multiIndexDeriv b α f z =
      TauCeti.multiIndexDeriv (fun i ↦ TauCeti.lineDerivation ℝ (b i))
        (fun i j ↦ TauCeti.commute_lineDerivation (b i) (b j)) α f z := by
  induction hk : ∑ j, α j generalizing α f z with
  | zero =>
    obtain rfl : α = 0 := funext fun j ↦ (Finset.sum_eq_zero_iff.mp hk) j (Finset.mem_univ j); simp
  | succ k ih =>
    obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by by_contra! hc; simp [hc] at hk
    have hle : Pi.single i 1 ≤ α := fun j ↦ by
      rcases eq_or_ne j i with rfl | hji
      · simpa [Nat.one_le_iff_ne_zero] using hi
      · simp [hji]
    let α' : Fin n → ℕ := α - Pi.single i 1
    have hα : α = α' + Pi.single i 1 := (tsub_add_cancel_of_le hle).symm
    have hα' : ∑ j, α' j = k := by
      simp only [hα, Pi.add_apply, Finset.sum_add_distrib, Fintype.sum_pi_single'] at hk; omega
    rw [hα, TauCeti.multiIndexDeriv_add_single, mul_apply_eq_comp, Derivation.coeFn_coe,
      ← ih α' _ z hα', multiIndexDeriv_def,
      (multiIndexDirList_add_single_perm b α' i).iteratedFDerivAlong_eq f.contMDiff.contDiff
        (by simp), TauCeti.iteratedFDerivAlong_append, multiIndexDeriv_def]
    congr 1; ext y; simp [TauCeti.lineDerivation_apply_apply]

variable [FiniteDimensional ℝ E]

/-- Evaluation of `multiIndexDeriv b α` at `z` on the normalized centered monomial
`(∏ i, (Nat.factorial (β i) : ℝ)⁻¹) * ∏ i, (b.coord i y - b.coord i z) ^ (β i)` gives `1` if
`α = β` and `0` otherwise. -/
private theorem multiIndexDeriv_centeredMonomial
    (b : Module.Basis (Fin n) ℝ E) (z : E) (α β : Fin n → ℕ) :
    multiIndexDeriv b α
      (fun y : E ↦ (∏ i : Fin n, ((Nat.factorial (β i) : ℝ))⁻¹) *
        ∏ i : Fin n, (b.coord i y - b.coord i z) ^ (β i)) z =
      if α = β then 1 else 0 := by
  let t : Fin n → C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, ℝ), ℝ⟯ := fun i ↦
    b.smoothCoord i - algebraMap ℝ C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, ℝ), ℝ⟯ (b.coord i z)
  let c : ℝ := ∏ i : Fin n, ((Nat.factorial (β i) : ℝ))⁻¹
  let P : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, ℝ), ℝ⟯ := c • ∏ i : Fin n, t i ^ β i
  have hprod_eval : ∀ (s : Finset (Fin n)) (y : E),
      (∏ i ∈ s, t i ^ β i) y = ∏ i ∈ s, (b.coord i y - b.coord i z) ^ (β i) := fun s y ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, ContMDiffMap.coe_mul, Pi.mul_apply, ih]
      congr 1; change ((t i) y) ^ (β i) = _; simp [t, Module.Basis.smoothCoord_apply]
  have hP_coe : ⇑P = fun y : E ↦ (∏ i : Fin n, ((Nat.factorial (β i) : ℝ))⁻¹) *
      ∏ i : Fin n, (b.coord i y - b.coord i z) ^ (β i) := by
    ext y; simp only [P, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, c, hprod_eval]
  rw [← hP_coe, multiIndexDeriv_eq_tauCeti_multiIndexDeriv b α P z]
  let d : Fin n → Derivation ℝ C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, ℝ), ℝ⟯ C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, ℝ), ℝ⟯ :=
    fun i ↦ TauCeti.lineDerivation ℝ (b i)
  have hd : ∀ i j, Commute (d i : Module.End ℝ C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, ℝ), ℝ⟯) (d j) :=
    fun i j ↦ TauCeti.commute_lineDerivation (b i) (b j)
  have hdt : ∀ i j, d i (t j) = if j = i then 1 else 0 := fun i j ↦ by
    simp only [d, t, map_sub, Derivation.map_algebraMap, sub_zero]
    exact b.lineDerivation_smoothCoord i j
  let χ : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, ℝ), ℝ⟯ →ₐ[ℝ] ℝ := ContMDiffMap.evalAlgHom z
  have ht : ∀ j, χ (t j) = 0 := fun j ↦ by
    simp [χ, t, ContMDiffMap.evalAlgHom_apply, Module.Basis.smoothCoord_apply]
  rw [← ContMDiffMap.evalAlgHom_apply ℝ z]
  change χ (TauCeti.multiIndexDeriv d hd α (c • ∏ i : Fin n, t i ^ β i)) = if α = β then 1 else 0
  rw [map_smul, map_smul, TauCeti.apply_multiIndexDeriv_prod_pow d hd χ hdt ht α β]
  split_ifs with hαβ
  · subst hαβ; simp only [smul_eq_mul, c, Nat.cast_prod]; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (α i)))
  · simp

private theorem sum_list_count_fin {m k : ℕ} (l : List (Fin m)) (hl : l.length = k) :
    ∑ i : Fin m, l.count i = k := by
  subst hl; induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.count_cons, beq_iff_eq, List.length_cons]
    rw [Finset.sum_add_distrib, ih]; simp

private theorem exists_contDiff_eventuallyEq_of_contDiffAt {g : E → ℝ} {z : E}
    (k : ℕ) (hg : ContDiffAt ℝ ∞ g z) :
    ∃ G : E → ℝ, ContDiff ℝ k G ∧ g =ᶠ[𝓝 z] G := by
  obtain ⟨U, hU, hgU⟩ := hg.contDiffOn (m := k) (by simp) (by simp)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.mp hU
  let c : ContDiffBump z := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  refine ⟨fun y ↦ c y • g y,
    contMDiff_iff_contDiff.mp (contMDiff_of_tsupport fun y hy ↦ ?_), ?_⟩
  · have hyc : y ∈ Metric.closedBall z (δ / 2) :=
      ((tsupport_smul_subset_left c g).trans c.tsupport_eq.le) hy
    have hyB : y ∈ Metric.ball z δ := lt_of_le_of_lt hyc (half_lt_self hδ0)
    have hcont : ContDiffAt ℝ k g y := (hgU.contDiffWithinAt (hδ hyB)).contDiffAt
      (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hyB) fun _ hw ↦ hδ hw)
    exact ((c.contDiffAt.of_le (by exact_mod_cast le_top)).smul hcont).contMDiffAt
  · filter_upwards [c.eventuallyEq_one] with y hy
    have hy1 : c y = 1 := hy; simp [hy1]

/-- If all `multiIndexDeriv b α g z` vanish for `1 ≤ ∑ i, α i ≤ r`, and `g z = 0`, then
`iteratedFDeriv ℝ k g z = 0` for all `k ≤ r` (assuming `ContDiffAt ℝ ∞ g z`). -/
private theorem iteratedFDeriv_eq_zero_of_multiIndexDeriv_eq_zero
    (b : Module.Basis (Fin n) ℝ E) {g : E → ℝ} {z : E} (hg : ContDiffAt ℝ ∞ g z)
    (hg0 : g z = 0) {r : ℕ} (hderiv : ∀ α : MultiIndex n r, multiIndexDeriv b α g z = 0) :
    ∀ k ≤ r, iteratedFDeriv ℝ k g z = 0 := by
  intro k hk
  obtain ⟨G, hG, hev⟩ := exists_contDiff_eventuallyEq_of_contDiffAt k hg
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
  rcases eq_or_ne k 0 with rfl | hk0
  · ext m; simp [Subsingleton.elim m Fin.elim0, ← hev.eq_of_nhds, hg0]
  · suffices hbasis : ∀ idx : Fin k → Fin n,
        iteratedFDeriv ℝ k G z (fun j ↦ b (idx j)) = 0 by
      ext v
      have hv : v = fun j ↦ ∑ i : Fin n, b.coord i (v j) • b i := by
        ext j; exact (b.sum_repr (v j)).symm
      rw [hv, ContinuousMultilinearMap.map_sum_finset]
      refine Finset.sum_eq_zero fun idx _ ↦ ?_
      rw [ContinuousMultilinearMap.map_smul_univ (iteratedFDeriv ℝ k G z)
        (fun j ↦ b.coord (idx j) (v j)) (fun j ↦ b (idx j)), hbasis idx, smul_zero]
    intro idx; classical
    let α_fun : Fin n → ℕ := fun i ↦ (List.ofFn idx).count i
    have hsum_α : ∑ i : Fin n, α_fun i = k := sum_list_count_fin (List.ofFn idx) List.length_ofFn
    let α : MultiIndex n r := ⟨α_fun, by omega, by omega⟩
    have hperm : (List.ofFn (fun j ↦ b (idx j))).Perm (multiIndexDirList b α) := by
      refine List.perm_iff_count.mpr fun w ↦ ?_
      rw [count_multiIndexDirList]
      by_cases hw : ∃ i : Fin n, b i = w
      · rcases hw with ⟨i₀, rfl⟩
        rw [Finset.sum_eq_single i₀]
        · simp only [↓reduceIte, α, α_fun, List.count_ofFn, b.injective.eq_iff]
        · intro i _ hi; simp [b.injective.ne hi]
        · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
      · have hw' : ∀ i : Fin n, b i ≠ w := fun i hbi ↦ hw ⟨i, hbi⟩
        have h0 : (List.ofFn (fun j ↦ b (idx j))).count w = 0 := List.count_eq_zero.mpr fun hm ↦ by
          obtain ⟨j, hj⟩ := List.mem_ofFn.mp hm; exact hw' (idx j) hj
        rw [h0]; exact (Finset.sum_eq_zero fun i _ ↦ by simp [hw' i]).symm
    rw [← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hG,
      hperm.iteratedFDerivAlong_eq hG (by simp),
      ← (hev.iteratedFDerivAlong (multiIndexDirList b α)).eq_of_nhds]
    exact hderiv α

/-- Smooth localization of a centered polynomial on a chart `(e, hx)` of a Hausdorff manifold `M`
modelled on `IM` (`[IM.Boundaryless]`). -/
private theorem exists_smooth_centeredMonomial_on_chart
    {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M] [T2Space M]
    (b : Module.Basis (Fin n) ℝ E) {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) {x : M} (hx : x ∈ e.source)
    (β : Fin n → ℕ) (hβ0 : 1 ≤ ∑ i, β i) :
    ∃ (f : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯), f x = 0 ∧
      ((f : M → ℝ) =ᶠ[𝓝 x] fun w ↦
        (∏ i : Fin n, ((Nat.factorial (β i) : ℝ))⁻¹) *
          ∏ i : Fin n, (b.coord i (e.extend IM w) - b.coord i (e.extend IM x)) ^ (β i)) ∧
      ∀ α : Fin n → ℕ,
        multiIndexDeriv b α (⇑f ∘ (e.extend IM).symm) (e.extend IM x) =
          if α = β then 1 else 0 := by
  obtain ⟨bump, -, hbump_sub⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := IM) x).mem_iff.mp (e.open_source.mem_nhds hx)
  let z₀ : E := e.extend IM x
  let P_E : E → ℝ := fun y ↦ (∏ i : Fin n, ((Nat.factorial (β i) : ℝ))⁻¹) *
    ∏ i : Fin n, (b.coord i y - b.coord i z₀) ^ (β i)
  have hP_smooth : ContDiff ℝ ∞ P_E := contDiff_const.mul (contDiff_prod fun i _ ↦
    (((LinearMap.toContinuousLinearMap (b.coord i)).contDiff).sub contDiff_const).pow (β i))
  let g_M : M → ℝ := fun w ↦ P_E (e.extend IM w)
  have hg_on : ContMDiffOn IM 𝓘(ℝ, ℝ) ∞ g_M e.source := fun w hw ↦
    (hP_smooth.contMDiff.contMDiffAt.comp w (e.contMDiffAt_extend he hw)).contMDiffWithinAt
  have hf_smooth : ContMDiff IM 𝓘(ℝ, ℝ) ∞ (fun w ↦ bump w • g_M w) :=
    contMDiff_of_tsupport fun w hw ↦ by
      have hwe : w ∈ e.source := hbump_sub (tsupport_smul_subset_left (bump : M → ℝ) g_M hw)
      exact bump.contMDiffAt.smul ((hg_on w hwe).contMDiffAt (e.open_source.mem_nhds hwe))
  let f : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fun w ↦ bump w • g_M w, hf_smooth⟩
  have hfx : f x = 0 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i, β i ≠ 0 := by by_contra! hc; simp [hc] at hβ0
    change bump x • P_E z₀ = 0
    have hP0 : P_E z₀ = 0 := by
      simp only [P_E, sub_self, mul_eq_zero]
      exact Or.inr (Finset.prod_eq_zero (Finset.mem_univ i₀) (zero_pow hi₀))
    simp [hP0]
  have hev_M : (f : M → ℝ) =ᶠ[𝓝 x] g_M := by
    filter_upwards [bump.eventuallyEq_one] with w hw; change bump w • g_M w = g_M w; simp [hw]
  refine ⟨f, hfx, hev_M, fun α ↦ ?_⟩
  have hev_E : (⇑f ∘ (e.extend IM).symm) =ᶠ[𝓝 z₀] P_E := by
    have h_tgt : (e.extend IM).target ∈ 𝓝 z₀ :=
      e.isOpen_extend_target.mem_nhds ((e.extend IM).map_source (by rwa [e.extend_source]))
    have h_cont : ContinuousAt (e.extend IM).symm z₀ := by
      have hon : ContMDiffOn 𝓘(ℝ, E) IM ∞ (e.extend IM).symm (e.extend IM).target := by
        rw [e.extend_target']; exact contMDiffOn_extend_symm he
      exact (hon.contMDiffAt h_tgt).continuousAt
    have h_pre : (e.extend IM).symm ⁻¹' {w | f w = g_M w} ∈ 𝓝 z₀ := by
      have h_left : (e.extend IM).symm (e.extend IM x) = x := e.extend_left_inv hx
      exact h_cont.preimage_mem_nhds (h_left.symm ▸ hev_M)
    filter_upwards [h_tgt, h_pre] with y hy hpre
    change f ((e.extend IM).symm y) = P_E y; rw [hpre]; simp only [g_M, (e.extend IM).right_inv hy]
  rw [multiIndexDeriv_def, (hev_E.iteratedFDerivAlong (multiIndexDirList b α)).eq_of_nhds,
    ← multiIndexDeriv_def]
  exact multiIndexDeriv_centeredMonomial b z₀ α β

end BasisEquiv

section ChartEquivAndRank

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]

omit [IsManifold IM ∞ M] in
private theorem multiIndexDeriv_eq_of_hasSameJetAt {n r : ℕ} (b : Module.Basis (Fin n) ℝ E)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas IM ∞ M) {x : M}
    (hx : x ∈ e.source) {f g : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯} (h : HasSameJetAt IM 𝓘(ℝ, ℝ) r x f g)
    (α : MultiIndex n r) :
    multiIndexDeriv b α (⇑f ∘ (e.extend IM).symm) (e.extend IM x) =
      multiIndexDeriv b α (⇑g ∘ (e.extend IM).symm) (e.extend IM x) := by
  have hchart := (hasSameJetAt_iff_extend f.contMDiff g.contMDiff he hx
    (IsManifold.chart_mem_maximalAtlas (f x)) (mem_chart_source ℝ (f x))).mp h
  have hchartR : ((chartAt ℝ (f x)).extend 𝓘(ℝ, ℝ) : ℝ → ℝ) = id := by ext t; simp
  let k := α.order
  have hdk := hchart.2 k α.order_le
  rw [hchartR, Function.id_comp, Function.id_comp] at hdk
  obtain ⟨F_loc, hF_cd, hevF⟩ := exists_contDiff_eventuallyEq_of_contDiffAt k
    (contDiffAt_comp_extend_symm he hx f.contMDiff.contMDiffAt)
  obtain ⟨G_loc, hG_cd, hevG⟩ := exists_contDiff_eventuallyEq_of_contDiffAt k
    (contDiffAt_comp_extend_symm he hx g.contMDiff.contMDiffAt)
  have hlen : (multiIndexDirList b α).length = k := length_multiIndexDirList b α
  let dirFn : Fin k → E := fun j ↦ (multiIndexDirList b α).get (j.cast hlen.symm)
  have hofFn : List.ofFn dirFn = multiIndexDirList b α :=
    List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp [dirFn]
  rw [multiIndexDeriv_def, multiIndexDeriv_def,
    (hevF.iteratedFDerivAlong (multiIndexDirList b α)).eq_of_nhds,
    (hevG.iteratedFDerivAlong (multiIndexDirList b α)).eq_of_nhds, ← hofFn,
    TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hF_cd,
    TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hG_cd,
    ← (hevF.iteratedFDeriv ℝ k).eq_of_nhds, ← (hevG.iteratedFDeriv ℝ k).eq_of_nhds]
  exact congrArg (· dirFn) hdk

variable (IM) in
/-- Linear map $T_x^{r*} M \to_{\mathbb{R}} (\mathrm{MultiIndex}\ n\ r \to \mathbb{R})$ reading
mixed partial derivatives along a basis `b : Module.Basis (Fin n) ℝ E` in a maximal-atlas chart
`e` at `x ∈ e.source`. -/
noncomputable def covelocityBasisLinearMap {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (r : ℕ) {x : M} (hx : x ∈ e.source) :
    CovelocitySpace IM r x →ₗ[ℝ] (MultiIndex n r → ℝ) where
  toFun u α := Quotient.lift
    (fun f : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯ ↦
      multiIndexDeriv b α (⇑f ∘ (e.extend IM).symm) (e.extend IM x))
    (fun _ _ h ↦ multiIndexDeriv_eq_of_hasSameJetAt b he hx h α) u.1
  map_add' u v := by
    rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
    rcases covelocityMk_surjective v with ⟨g, hg, rfl⟩
    ext α
    change multiIndexDeriv b α (⇑f ∘ (e.extend IM).symm + ⇑g ∘ (e.extend IM).symm)
        (e.extend IM x) = multiIndexDeriv b α (⇑f ∘ (e.extend IM).symm) (e.extend IM x) +
        multiIndexDeriv b α (⇑g ∘ (e.extend IM).symm) (e.extend IM x)
    obtain ⟨F_loc, hF_cd, hevF⟩ := exists_contDiff_eventuallyEq_of_contDiffAt α.order
      (contDiffAt_comp_extend_symm he hx f.contMDiff.contMDiffAt)
    obtain ⟨G_loc, hG_cd, hevG⟩ := exists_contDiff_eventuallyEq_of_contDiffAt α.order
      (contDiffAt_comp_extend_symm he hx g.contMDiff.contMDiffAt)
    rw [multiIndexDeriv_def, multiIndexDeriv_def, multiIndexDeriv_def,
      ((hevF.add hevG).iteratedFDerivAlong (multiIndexDirList b α)).eq_of_nhds,
      (hevF.iteratedFDerivAlong (multiIndexDirList b α)).eq_of_nhds,
      (hevG.iteratedFDerivAlong (multiIndexDirList b α)).eq_of_nhds,
      TauCeti.iteratedFDerivAlong_add hF_cd hG_cd _ (by simp [MultiIndex.order_def]), Pi.add_apply]
  map_smul' a u := by
    rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩; ext α
    change multiIndexDeriv b α ((a • ⇑f) ∘ (e.extend IM).symm) (e.extend IM x) =
      a * multiIndexDeriv b α (⇑f ∘ (e.extend IM).symm) (e.extend IM x)
    obtain ⟨F_loc, hF_cd, hev2⟩ := exists_contDiff_eventuallyEq_of_contDiffAt α.order
      (contDiffAt_comp_extend_symm he hx f.contMDiff.contMDiffAt)
    have hsmul : ((a • ⇑f) ∘ (e.extend IM).symm) = a • (⇑f ∘ (e.extend IM).symm) := rfl
    rw [multiIndexDeriv_def, multiIndexDeriv_def, hsmul,
      ((hev2.const_smul a).iteratedFDerivAlong (multiIndexDirList b α)).eq_of_nhds,
      (hev2.iteratedFDerivAlong (multiIndexDirList b α)).eq_of_nhds,
      TauCeti.iteratedFDerivAlong_const_smul hF_cd a _ (by simp [MultiIndex.order_def]),
      Pi.smul_apply, smul_eq_mul]

omit [IsManifold IM ∞ M] in
@[simp]
theorem covelocityBasisLinearMap_covelocityMk {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (r : ℕ) {x : M} (hx : x ∈ e.source) (f : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯) (hf : f x = 0)
    (α : MultiIndex n r) :
    covelocityBasisLinearMap IM b he r hx (covelocityMk r f hf) α =
      multiIndexDeriv b α (⇑f ∘ (e.extend IM).symm) (e.extend IM x) := by rfl

variable [T2Space M]

variable (IM) in
/-- Linear equivalence $T_x^{r*} M \simeq_{\mathbb{R}} (\mathrm{MultiIndex}\ n\ r \to \mathbb{R})$
associated to any basis `b : Module.Basis (Fin n) ℝ E` and any maximal-atlas chart `e` around
`x ∈ e.source`, sending `j_x^r f` (`f x = 0`) to `α ↦ ∂^α (f ∘ (e.extend IM).symm) (e.extend IM x)`
(`V2.tex`, §2.2 & §4). -/
noncomputable def covelocityBasisEquiv {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (r : ℕ) {x : M} (hx : x ∈ e.source) :
    CovelocitySpace IM r x ≃ₗ[ℝ] (MultiIndex n r → ℝ) :=
  LinearEquiv.ofBijective (covelocityBasisLinearMap IM b he r hx)
    ⟨fun u v huv ↦ by
      rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
      rcases covelocityMk_surjective v with ⟨g, hg, rfl⟩
      refine (covelocityMk_eq_iff r _ _ _ _).mpr ((hasSameJetAt_iff_extend (f := f) (g := g)
        f.contMDiff g.contMDiff he hx (IsManifold.chart_mem_maximalAtlas (f x))
        (mem_chart_source ℝ (f x))).mpr ⟨hf.trans hg.symm, fun k hk ↦ ?_⟩)
      have hchartR : ((chartAt ℝ (f x)).extend 𝓘(ℝ, ℝ) : ℝ → ℝ) = id := by ext t; simp
      rw [hchartR, Function.id_comp, Function.id_comp]
      have hf_cd := contDiffAt_comp_extend_symm he hx f.contMDiff.contMDiffAt
      have hg_cd := contDiffAt_comp_extend_symm he hx g.contMDiff.contMDiffAt
      rw [← sub_eq_zero,
        ← iteratedFDeriv_sub_apply (hf_cd.of_le (by simp)) (hg_cd.of_le (by simp))]
      refine iteratedFDeriv_eq_zero_of_multiIndexDeriv_eq_zero b (hf_cd.sub hg_cd) ?_ ?_ k hk
      · change f ((e.extend IM).symm (e.extend IM x)) -
          g ((e.extend IM).symm (e.extend IM x)) = 0
        rw [e.extend_left_inv hx, hf, hg, sub_self]
      · intro α
        have hfg0 : (f - g) x = 0 := by simp [hf, hg]
        change covelocityBasisLinearMap IM b he r hx (covelocityMk r (f - g) hfg0) α = 0
        rw [← covelocityMk_sub r f g hf hg, map_sub, Pi.sub_apply, sub_eq_zero]
        exact congrFun huv α,
    fun coeff ↦ by
      classical
      have h_choice : ∀ β : MultiIndex n r, ∃ u : CovelocitySpace IM r x, ∀ α : MultiIndex n r,
          covelocityBasisLinearMap IM b he r hx u α = if α = β then 1 else 0 := fun β ↦ by
        obtain ⟨f, hf0, -, hf_deriv⟩ :=
          exists_smooth_centeredMonomial_on_chart b he hx β.1 β.one_le_sum
        refine ⟨covelocityMk r f hf0, fun α ↦ ?_⟩
        rw [covelocityBasisLinearMap_covelocityMk, hf_deriv α.1]; simp [Subtype.ext_iff]
      choose u_basis hu_basis using h_choice
      refine ⟨∑ β : MultiIndex n r, coeff β • u_basis β, ?_⟩
      ext α; rw [map_sum, Finset.sum_apply]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, hu_basis, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]⟩

@[simp]
theorem covelocityBasisEquiv_covelocityMk {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (r : ℕ) {x : M} (hx : x ∈ e.source) (f : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯) (hf : f x = 0)
    (α : MultiIndex n r) :
    covelocityBasisEquiv IM b he r hx (covelocityMk r f hf) α =
      multiIndexDeriv b α (⇑f ∘ (e.extend IM).symm) (e.extend IM x) := by rfl

variable (IM) in
/-- Coordinate Taylor linear equivalence
$T_x^{r*} M \simeq_{\mathbb{R}} (\mathrm{MultiIndex}\ (\mathrm{finrank}_{\mathbb{R}} E)\ r \to
\mathbb{R})$ associated to a maximal-atlas chart `e` around `x ∈ e.source` using the canonical
basis `Module.finBasis ℝ E`. -/
@[expose]
noncomputable def covelocityChartEquiv
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (r : ℕ) {x : M} (hx : x ∈ e.source) :
    CovelocitySpace IM r x ≃ₗ[ℝ] (MultiIndex (Module.finrank ℝ E) r → ℝ) :=
  covelocityBasisEquiv IM (Module.finBasis ℝ E) he r hx

@[simp]
theorem covelocityChartEquiv_covelocityMk
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (r : ℕ) {x : M} (hx : x ∈ e.source) (f : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯) (hf : f x = 0)
    (α : MultiIndex (Module.finrank ℝ E) r) :
    covelocityChartEquiv IM he r hx (covelocityMk r f hf) α =
      multiIndexDeriv (Module.finBasis ℝ E) α (⇑f ∘ (e.extend IM).symm) (e.extend IM x) :=
  covelocityBasisEquiv_covelocityMk (Module.finBasis ℝ E) he r hx f hf α

variable (IM) in
/-- The $(1, r)$-covelocity space $T_x^{r*} M$ of a smooth finite-dimensional Hausdorff
boundaryless manifold is finite-dimensional over $\mathbb{R}$. -/
instance instFiniteDimensionalCovelocitySpace (r : ℕ) (x : M) :
    FiniteDimensional ℝ (CovelocitySpace IM r x) :=
  Module.Finite.equiv
    (covelocityChartEquiv IM (IsManifold.chart_mem_maximalAtlas x) r (mem_chart_source H x)).symm

variable (IM) in
/-- Exact dimension formula for the $(1, r)$-covelocity space:
$\dim_{\mathbb{R}} T_x^{r*} M = \binom{n + r}{r} - 1$, where $n = \dim_{\mathbb{R}} E$. -/
theorem finrank_covelocitySpace_eq_choose (r : ℕ) (x : M) :
    Module.finrank ℝ (CovelocitySpace IM r x) = Nat.choose (Module.finrank ℝ E + r) r - 1 := by
  rw [LinearEquiv.finrank_eq
    (covelocityChartEquiv IM (IsManifold.chart_mem_maximalAtlas x) r (mem_chart_source H x)),
    Module.finrank_pi, card_multiIndex_eq_choose]

variable (IM) in
/-- Exact homogeneous-sum dimension formula for the $(1, r)$-covelocity space:
$\dim_{\mathbb{R}} T_x^{r*} M = \sum_{k = 1}^r \binom{n + k - 1}{k}$. -/
theorem finrank_covelocitySpace_eq_sum (r : ℕ) (x : M) :
    Module.finrank ℝ (CovelocitySpace IM r x) =
      ∑ k ∈ Finset.Icc 1 r, Nat.choose (Module.finrank ℝ E + k - 1) k := by
  rw [LinearEquiv.finrank_eq
    (covelocityChartEquiv IM (IsManifold.chart_mem_maximalAtlas x) r (mem_chart_source H x)),
    Module.finrank_pi, card_multiIndex_eq_sum]

variable (IM) in
/-- The $r$-th order tangent space $T_x^{(r)} M = (T_x^{r*} M)^*$ of a smooth finite-dimensional
Hausdorff boundaryless manifold is finite-dimensional over $\mathbb{R}$. -/
instance instFiniteDimensionalHigherTangentSpace (r : ℕ) (x : M) :
    FiniteDimensional ℝ (HigherTangentSpace IM r x) :=
  inferInstanceAs (FiniteDimensional ℝ (Module.Dual ℝ (CovelocitySpace IM r x)))

variable (IM) in
/-- Exact dimension formula for the $r$-th order tangent space:
$\dim_{\mathbb{R}} T_x^{(r)} M = \binom{n + r}{r} - 1$, where $n = \dim_{\mathbb{R}} E$. -/
theorem finrank_higherTangentSpace_eq_choose (r : ℕ) (x : M) :
    Module.finrank ℝ (HigherTangentSpace IM r x) = Nat.choose (Module.finrank ℝ E + r) r - 1 := by
  rw [Subspace.dual_finrank_eq, finrank_covelocitySpace_eq_choose]

variable (IM) in
/-- Exact homogeneous-sum dimension formula for the $r$-th order tangent space:
$\dim_{\mathbb{R}} T_x^{(r)} M = \sum_{k = 1}^r \binom{n + k - 1}{k}$. -/
theorem finrank_higherTangentSpace_eq_sum (r : ℕ) (x : M) :
    Module.finrank ℝ (HigherTangentSpace IM r x) =
      ∑ k ∈ Finset.Icc 1 r, Nat.choose (Module.finrank ℝ E + k - 1) k := by
  rw [Subspace.dual_finrank_eq, finrank_covelocitySpace_eq_sum]

end ChartEquivAndRank

end TaylorCoordinates

/-! ### Local chart frames, matrix continuity, and overlap transitions -/

section LocalFramesAndContinuity

/-- Standard self-duality equivalence `(ι → ℝ) ≃ₗ[ℝ] Module.Dual ℝ (ι → ℝ)` on a finite index
type `ι`, mapping `c` to `d ↦ ∑ i, c i * d i`. -/
@[expose]
noncomputable def piDualEquiv (ι : Type*) [Fintype ι] :
    (ι → ℝ) ≃ₗ[ℝ] Module.Dual ℝ (ι → ℝ) :=
  LinearEquiv.ofLinearMap
    { toFun := fun c ↦
        { toFun := fun d ↦ ∑ i, c i * d i
          map_add' := fun d₁ d₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun a d ↦ by simp [mul_left_comm, Finset.mul_sum] }
      map_add' := fun c₁ c₂ ↦ by ext d; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by ext d; simp [mul_assoc, Finset.mul_sum] }
    { toFun := fun L i ↦ L (by classical exact Pi.single i 1)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (LinearMap.ext fun L ↦ LinearMap.ext fun d ↦ by
      classical
      have hd : d = ∑ i : ι, d i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hd]
      rw [map_sum]; simp [mul_comm])
    (LinearMap.ext fun c ↦ funext fun i ↦ by classical simp [Pi.single_apply])

section SingleManifoldFrames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M] [T2Space M]

variable (IM) in
/-- Local basis frame $(\mathrm{MultiIndex}\ n\ r \to \mathbb{R}) \simeq_{\mathbb{R}} T_x^{(r)} M$
associated to a basis `b : Module.Basis (Fin n) ℝ E` and a maximal-atlas chart `e` at
`x ∈ e.source`, normalized so that `(higherTangentBasisFrame IM b he r hx c) (j_x^r f) =
∑ α, c α * ∂^α (f ∘ (e.extend IM).symm) (e.extend IM x)`. -/
@[expose]
noncomputable def higherTangentBasisFrame {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (r : ℕ) {x : M} (hx : x ∈ e.source) :
    (MultiIndex n r → ℝ) ≃ₗ[ℝ] HigherTangentSpace IM r x :=
  (piDualEquiv (MultiIndex n r)).trans (covelocityBasisEquiv IM b he r hx).dualMap

@[simp]
theorem higherTangentBasisFrame_apply_covelocityMk {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (r : ℕ) {x : M} (hx : x ∈ e.source) (c : MultiIndex n r → ℝ)
    (f : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯) (hf : f x = 0) :
    higherTangentBasisFrame IM b he r hx c (covelocityMk r f hf) =
      ∑ α : MultiIndex n r,
        c α * multiIndexDeriv b α (⇑f ∘ (e.extend IM).symm) (e.extend IM x) := by
  change ∑ α : MultiIndex n r, c α * covelocityBasisEquiv IM b he r hx (covelocityMk r f hf) α = _
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [covelocityBasisEquiv_covelocityMk]

variable (IM) in
/-- The `α`-th basis vector `e_α ∈ T_x^{(r)} M` of `higherTangentBasisFrame`,
satisfying `e_α (j_x^r f) = ∂^α (f ∘ (e.extend IM).symm) (e.extend IM x)`. -/
@[expose]
noncomputable def higherTangentBasisVec {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (r : ℕ) {x : M} (hx : x ∈ e.source) (α : MultiIndex n r) :
    HigherTangentSpace IM r x :=
  higherTangentBasisFrame IM b he r hx (by classical exact Pi.single α 1)

@[simp]
theorem higherTangentBasisVec_apply_covelocityMk {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (r : ℕ) {x : M} (hx : x ∈ e.source) (α : MultiIndex n r)
    (f : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯) (hf : f x = 0) :
    higherTangentBasisVec IM b he r hx α (covelocityMk r f hf) =
      multiIndexDeriv b α (⇑f ∘ (e.extend IM).symm) (e.extend IM x) := by
  classical
  change (higherTangentBasisFrame IM b he r hx (Pi.single α 1)) (covelocityMk r f hf) = _
  rw [higherTangentBasisFrame_apply_covelocityMk]; simp [Pi.single_apply]

/-- Two vectors in `HigherTangentSpace IM r x` have coordinate tuple `c` in
`higherTangentBasisFrame` iff `v = ∑ α, c α • higherTangentBasisVec IM b he r hx α`. -/
theorem higherTangentBasisFrame_symm_eq_iff {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (r : ℕ) {x : M} (hx : x ∈ e.source) (v : HigherTangentSpace IM r x) (c : MultiIndex n r → ℝ) :
    (higherTangentBasisFrame IM b he r hx).symm v = c ↔
      v = ∑ α : MultiIndex n r, c α • higherTangentBasisVec IM b he r hx α := by
  have hframe : higherTangentBasisFrame IM b he r hx c =
      ∑ α : MultiIndex n r, c α • higherTangentBasisVec IM b he r hx α := by
    ext u; rcases covelocityMk_surjective u with ⟨f, hf, rfl⟩
    rw [higherTangentBasisFrame_apply_covelocityMk, LinearMap.sum_apply]
    simp [LinearMap.smul_apply, higherTangentBasisVec_apply_covelocityMk]
  rw [LinearEquiv.symm_apply_eq, hframe]

variable (IM) in
/-- Canonical chart frame $(\mathrm{MultiIndex}\ (\mathrm{finrank}_{\mathbb{R}} E)\ r \to
\mathbb{R}) \simeq_{\mathbb{R}} T_x^{(r)} M$ associated to a maximal-atlas chart `e` at
`x ∈ e.source` using `Module.finBasis ℝ E`. -/
@[expose]
noncomputable def higherTangentChartFrame (e : OpenPartialHomeomorph M H)
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) (r : ℕ) {x : M} (hx : x ∈ e.source) :
    (MultiIndex (Module.finrank ℝ E) r → ℝ) ≃ₗ[ℝ] HigherTangentSpace IM r x :=
  higherTangentBasisFrame IM (Module.finBasis ℝ E) he r hx

@[simp]
theorem higherTangentChartFrame_apply_covelocityMk (e : OpenPartialHomeomorph M H)
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) (r : ℕ) {x : M} (hx : x ∈ e.source)
    (c : MultiIndex (Module.finrank ℝ E) r → ℝ) (f : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯) (hf : f x = 0) :
    higherTangentChartFrame IM e he r hx c (covelocityMk r f hf) =
      ∑ α : MultiIndex (Module.finrank ℝ E) r,
        c α * multiIndexDeriv (Module.finBasis ℝ E) α
          (⇑f ∘ (e.extend IM).symm) (e.extend IM x) :=
  higherTangentBasisFrame_apply_covelocityMk (Module.finBasis ℝ E) he r hx c f hf

variable (IM) in
/-- The `α`-th basis vector `e_α ∈ T_x^{(r)} M` of `higherTangentChartFrame`. -/
@[expose]
noncomputable def higherTangentChartBasisVec (e : OpenPartialHomeomorph M H)
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) (r : ℕ) {x : M} (hx : x ∈ e.source)
    (α : MultiIndex (Module.finrank ℝ E) r) : HigherTangentSpace IM r x :=
  higherTangentBasisVec IM (Module.finBasis ℝ E) he r hx α

@[simp]
theorem higherTangentChartBasisVec_apply_covelocityMk (e : OpenPartialHomeomorph M H)
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) (r : ℕ) {x : M} (hx : x ∈ e.source)
    (α : MultiIndex (Module.finrank ℝ E) r) (f : C^∞⟮IM, M; 𝓘(ℝ, ℝ), ℝ⟯) (hf : f x = 0) :
    higherTangentChartBasisVec IM e he r hx α (covelocityMk r f hf) =
      multiIndexDeriv (Module.finBasis ℝ E) α (⇑f ∘ (e.extend IM).symm) (e.extend IM x) :=
  higherTangentBasisVec_apply_covelocityMk (Module.finBasis ℝ E) he r hx α f hf

end SingleManifoldFrames

section TwoVariableIteratedFDerivAlong

/-- Iterated directional derivative in the second variable of a two-variable map `H : E₁ × E₂ → ℝ`
equals the iterated directional derivative of `H` on `E₁ × E₂` along `(vs.map (.inr ℝ E₁ E₂))`. -/
private theorem iteratedFDerivAlong_snd_of_contDiffOn {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H_map : E₁ × E₂ → ℝ} {W : Set (E₁ × E₂)} (hW : IsOpen W)
    (hH : ContDiffOn ℝ ∞ H_map W) (vs : List E₂) {p : E₁ × E₂} (hp : p ∈ W) :
    TauCeti.iteratedFDerivAlong ℝ vs (fun y : E₂ ↦ H_map (p.1, y)) p.2 =
      TauCeti.iteratedFDerivAlong ℝ (vs.map (ContinuousLinearMap.inr ℝ E₁ E₂)) H_map p := by
  induction vs generalizing p with
  | nil => simp
  | cons v vs ih =>
    let inrL : E₂ →L[ℝ] E₁ × E₂ := ContinuousLinearMap.inr ℝ E₁ E₂
    have hsec : Continuous (fun y : E₂ ↦ (p.1, y)) := continuous_const.prodMk continuous_id
    have hev : TauCeti.iteratedFDerivAlong ℝ vs (fun y : E₂ ↦ H_map (p.1, y)) =ᶠ[𝓝 p.2]
        fun y : E₂ ↦ TauCeti.iteratedFDerivAlong ℝ (vs.map inrL) H_map (p.1, y) := by
      filter_upwards [hsec.continuousAt.preimage_mem_nhds (hW.mem_nhds hp)] with y hy
      exact ih (p := (p.1, y)) hy
    have hlen_lt : ((vs.map inrL).length : ℕ∞ω) < ∞ :=
      ENat.natCast_lt_of_coe_top_le_withTop le_rfl (vs.map inrL).length
    have hdiff_H : DifferentiableAt ℝ (TauCeti.iteratedFDerivAlong ℝ (vs.map inrL) H_map) p :=
      (hH.differentiableOn_iteratedFDerivAlong hW (vs.map inrL) hlen_lt).differentiableAt
        (hW.mem_nhds hp)
    have hsec_fd : HasFDerivAt (fun y : E₂ ↦ (p.1, y)) inrL p.2 := by
      have hprod := (hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2)
      have heq : (0 : E₂ →L[ℝ] E₁).prod (ContinuousLinearMap.id ℝ E₂) = inrL := by
        ext w <;> simp [inrL]
      rwa [heq] at hprod
    rw [TauCeti.iteratedFDerivAlong_cons_apply, List.map_cons,
      TauCeti.iteratedFDerivAlong_cons_apply, hev.fderiv_eq]
    have hcomp : HasFDerivAt
        (fun y : E₂ ↦ TauCeti.iteratedFDerivAlong ℝ (vs.map inrL) H_map (p.1, y))
        ((fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ (vs.map inrL) H_map) p).comp inrL) p.2 :=
      hdiff_H.hasFDerivAt.comp p.2 hsec_fd
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]

end TwoVariableIteratedFDerivAlong

section MatrixAndTransitions

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [T2Space M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [T2Space M₂]

variable (I₁ I₂) in
/-- Local coordinate matrix of `higherDerivAt I₁ I₂ r x φ hφ` in maximal-atlas charts `e` on `M₁`
and `e'` on `M₂` (with bases `b₁` of `E₁` and `b₂` of `E₂`): for `x ∈ e.source ∩ φ ⁻¹' e'.source`,
`higherDerivBasisMatrix I₁ I₂ b₁ b₂ e e' r φ x β α` is the `β`-coordinate in
`higherTangentBasisFrame` of `D_x^{(r)} φ (e_α)`. -/
@[expose]
noncomputable def higherDerivBasisMatrix {n₁ n₂ : ℕ}
    (b₁ : Module.Basis (Fin n₁) ℝ E₁) (b₂ : Module.Basis (Fin n₂) ℝ E₂)
    (e : OpenPartialHomeomorph M₁ H₁) (e' : OpenPartialHomeomorph M₂ H₂)
    (r : ℕ) (φ : M₁ → M₂) (x : M₁) (β : MultiIndex n₂ r) (α : MultiIndex n₁ r) : ℝ :=
  multiIndexDeriv b₁ α
    (fun z : E₁ ↦ (∏ j : Fin n₂, ((Nat.factorial (β j) : ℝ))⁻¹) *
      ∏ j : Fin n₂, (b₂.coord j (e'.extend I₂ (φ ((e.extend I₁).symm z))) -
        b₂.coord j (e'.extend I₂ (φ x))) ^ (β j))
    (e.extend I₁ x)

omit [FiniteDimensional ℝ E₁] [I₁.Boundaryless] [FiniteDimensional ℝ E₂] [I₂.Boundaryless]
  [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [T2Space M₁] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂] [T2Space M₂] in
theorem higherDerivBasisMatrix_def {n₁ n₂ : ℕ}
    (b₁ : Module.Basis (Fin n₁) ℝ E₁) (b₂ : Module.Basis (Fin n₂) ℝ E₂)
    (e : OpenPartialHomeomorph M₁ H₁) (e' : OpenPartialHomeomorph M₂ H₂)
    (r : ℕ) (φ : M₁ → M₂) (x : M₁) (β : MultiIndex n₂ r) (α : MultiIndex n₁ r) :
    higherDerivBasisMatrix I₁ I₂ b₁ b₂ e e' r φ x β α =
      multiIndexDeriv b₁ α
        (fun z : E₁ ↦ (∏ j : Fin n₂, ((Nat.factorial (β j) : ℝ))⁻¹) *
          ∏ j : Fin n₂, (b₂.coord j (e'.extend I₂ (φ ((e.extend I₁).symm z))) -
            b₂.coord j (e'.extend I₂ (φ x))) ^ (β j))
        (e.extend I₁ x) := rfl

/-- For `x ∈ e.source` and `φ x ∈ e'.source`, the linear operator represented by
`higherDerivBasisMatrix` intertwines `higherDerivAt I₁ I₂ r x φ hφ` in the local frames
`higherTangentBasisFrame I₁ b₁ he r hx` and `higherTangentBasisFrame I₂ b₂ he' r hφx`. -/
theorem higherTangentBasisFrame_symm_higherDerivAt {n₁ n₂ : ℕ}
    (b₁ : Module.Basis (Fin n₁) ℝ E₁) (b₂ : Module.Basis (Fin n₂) ℝ E₂)
    {e : OpenPartialHomeomorph M₁ H₁} (he : e ∈ IsManifold.maximalAtlas I₁ ∞ M₁)
    {e' : OpenPartialHomeomorph M₂ H₂} (he' : e' ∈ IsManifold.maximalAtlas I₂ ∞ M₂)
    (r : ℕ) {φ : M₁ → M₂} (hφ : ContMDiff I₁ I₂ ∞ φ) {x : M₁} (hx : x ∈ e.source)
    (hφx : φ x ∈ e'.source) (c : MultiIndex n₁ r → ℝ) (β : MultiIndex n₂ r) :
    (higherTangentBasisFrame I₂ b₂ he' r hφx).symm
        (higherDerivAt I₁ I₂ r x φ hφ (higherTangentBasisFrame I₁ b₁ he r hx c)) β =
      ∑ α : MultiIndex n₁ r, c α * higherDerivBasisMatrix I₁ I₂ b₁ b₂ e e' r φ x β α := by
  obtain ⟨f_β, hf_β0, hf_β_ev, hf_β_deriv⟩ :=
    exists_smooth_centeredMonomial_on_chart b₂ he' hφx β.1 β.one_le_sum
  set v' := higherDerivAt I₁ I₂ r x φ hφ (higherTangentBasisFrame I₁ b₁ he r hx c)
  set d := (higherTangentBasisFrame I₂ b₂ he' r hφx).symm v'
  have hd_eval : v' (covelocityMk r f_β hf_β0) = d β := by
    rw [show v' = higherTangentBasisFrame I₂ b₂ he' r hφx d from
      (LinearEquiv.apply_symm_apply _ v').symm, higherTangentBasisFrame_apply_covelocityMk]
    have hdelta : ∀ γ : MultiIndex n₂ r,
        multiIndexDeriv b₂ γ (⇑f_β ∘ (e'.extend I₂).symm) (e'.extend I₂ (φ x)) =
          if γ = β then 1 else 0 := fun γ ↦ by rw [hf_β_deriv γ.1]; simp [Subtype.ext_iff]
    simp only [hdelta, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← hd_eval]
  change higherTangentBasisFrame I₁ b₁ he r hx c
      (covelocityPullback I₁ I₂ r x φ hφ (covelocityMk r f_β hf_β0)) = _
  rw [covelocityPullback_covelocityMk, higherTangentBasisFrame_apply_covelocityMk]
  refine Finset.sum_congr rfl fun α _ ↦ congrArg (c α * ·) ?_
  let z₀ : E₁ := e.extend I₁ x
  have h_tgt : (e.extend I₁).target ∈ 𝓝 z₀ :=
    e.isOpen_extend_target.mem_nhds ((e.extend I₁).map_source (by rwa [e.extend_source]))
  have h_symm_cont : ContinuousAt (e.extend I₁).symm z₀ := by
    have hon : ContMDiffOn 𝓘(ℝ, E₁) I₁ ∞ (e.extend I₁).symm (e.extend I₁).target := by
      rw [e.extend_target']; exact contMDiffOn_extend_symm he
    exact (hon.contMDiffAt h_tgt).continuousAt
  have h_comp_cont : ContinuousAt (φ ∘ (e.extend I₁).symm) z₀ :=
    hφ.continuous.continuousAt.comp h_symm_cont
  have h0 : (φ ∘ (e.extend I₁).symm) z₀ = φ x := congrArg φ (e.extend_left_inv hx)
  have hev : (⇑(f_β.comp (contMDiffMapMk I₁ I₂ φ hφ)) ∘ (e.extend I₁).symm) =ᶠ[𝓝 z₀]
      fun z : E₁ ↦ (∏ j : Fin n₂, ((Nat.factorial (β j) : ℝ))⁻¹) *
        ∏ j : Fin n₂, (b₂.coord j (e'.extend I₂ (φ ((e.extend I₁).symm z))) -
          b₂.coord j (e'.extend I₂ (φ x))) ^ (β j) := by
    have hpre : ∀ᶠ z in 𝓝 z₀, f_β (φ ((e.extend I₁).symm z)) =
        (∏ j : Fin n₂, ((Nat.factorial (β j) : ℝ))⁻¹) *
          ∏ j : Fin n₂, (b₂.coord j (e'.extend I₂ (φ ((e.extend I₁).symm z))) -
            b₂.coord j (e'.extend I₂ (φ x))) ^ (β j) := by
      have hpre0 := h_comp_cont.preimage_mem_nhds (by rwa [h0])
      exact hpre0
    exact hpre
  rw [multiIndexDeriv_def, (hev.iteratedFDerivAlong (multiIndexDirList b₁ α)).eq_of_nhds]; rfl

/-- Evaluating `higherDerivAt` on a single basis vector `higherTangentBasisVec`:
`D_x^{(r)} φ (e_α) = ∑ β, higherDerivBasisMatrix ... β α • e'_β`. -/
theorem higherDerivAt_higherTangentBasisVec {n₁ n₂ : ℕ}
    (b₁ : Module.Basis (Fin n₁) ℝ E₁) (b₂ : Module.Basis (Fin n₂) ℝ E₂)
    {e : OpenPartialHomeomorph M₁ H₁} (he : e ∈ IsManifold.maximalAtlas I₁ ∞ M₁)
    {e' : OpenPartialHomeomorph M₂ H₂} (he' : e' ∈ IsManifold.maximalAtlas I₂ ∞ M₂)
    (r : ℕ) {φ : M₁ → M₂} (hφ : ContMDiff I₁ I₂ ∞ φ) {x : M₁} (hx : x ∈ e.source)
    (hφx : φ x ∈ e'.source) (α : MultiIndex n₁ r) :
    higherDerivAt I₁ I₂ r x φ hφ (higherTangentBasisVec I₁ b₁ he r hx α) =
      ∑ β : MultiIndex n₂ r,
        higherDerivBasisMatrix I₁ I₂ b₁ b₂ e e' r φ x β α •
          higherTangentBasisVec I₂ b₂ he' r hφx β := by
  classical
  refine (higherTangentBasisFrame_symm_eq_iff b₂ he' r hφx _ _).mp ?_
  ext β
  change (higherTangentBasisFrame I₂ b₂ he' r hφx).symm
    (higherDerivAt I₁ I₂ r x φ hφ (higherTangentBasisFrame I₁ b₁ he r hx (Pi.single α 1))) β = _
  rw [higherTangentBasisFrame_symm_higherDerivAt b₁ b₂ he he' r hφ hx hφx (Pi.single α 1) β]
  simp [Pi.single_apply]

omit [FiniteDimensional ℝ E₁] [TopologicalSpace H₁] [I₁.Boundaryless] [TopologicalSpace H₂]
  [I₂.Boundaryless] [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [T2Space M₁]
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [T2Space M₂] in
private theorem continuousOn_multiIndexDeriv_centered_comp {n₁ n₂ : ℕ}
    (b₁ : Module.Basis (Fin n₁) ℝ E₁) (b₂ : Module.Basis (Fin n₂) ℝ E₂)
    (α : Fin n₁ → ℕ) (β : Fin n₂ → ℕ) {V : Set E₁} (hV_open : IsOpen V)
    {Φ : E₁ → E₂} (hΦ_smooth : ContDiffOn ℝ ∞ Φ V) :
    ContinuousOn
      (fun p : E₂ × E₁ ↦ multiIndexDeriv b₁ α
        (fun z : E₁ ↦ (∏ j : Fin n₂, ((Nat.factorial (β j) : ℝ))⁻¹) *
          ∏ j : Fin n₂, (b₂.coord j (Φ z) - b₂.coord j p.1) ^ (β j)) p.2)
      (Set.univ ×ˢ V) := by
  let H_map : E₂ × E₁ → ℝ := fun p ↦ (∏ j : Fin n₂, ((Nat.factorial (β j) : ℝ))⁻¹) *
    ∏ j : Fin n₂, (b₂.coord j (Φ p.2) - b₂.coord j p.1) ^ (β j)
  let W : Set (E₂ × E₁) := Set.univ ×ˢ V
  have hW_open : IsOpen W := isOpen_univ.prod hV_open
  have hH_smooth : ContDiffOn ℝ ∞ H_map W := by
    refine contDiffOn_const.mul (contDiffOn_prod fun j _ ↦ ?_)
    let cj : E₂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b₂.coord j)
    have hj1 : ContDiffOn ℝ ∞ (fun p : E₂ × E₁ ↦ b₂.coord j (Φ p.2)) W :=
      cj.contDiff.comp_contDiffOn (hΦ_smooth.comp contDiff_snd.contDiffOn fun _ hp ↦ hp.2)
    exact (hj1.sub (cj.contDiff.comp contDiff_fst).contDiffOn).pow (β j)
  let dirs : List (E₂ × E₁) := (multiIndexDirList b₁ α).map (ContinuousLinearMap.inr ℝ E₂ E₁)
  have hdirs_le : (0 : ℕ∞ω) + dirs.length ≤ ∞ := by
    rw [zero_add]; exact (ENat.natCast_lt_of_coe_top_le_withTop le_rfl dirs.length).le
  exact ((hH_smooth.iteratedFDerivAlong hW_open dirs hdirs_le).continuousOn).congr fun p hp ↦
    iteratedFDerivAlong_snd_of_contDiffOn hW_open hH_smooth (multiIndexDirList b₁ α) hp

omit [FiniteDimensional ℝ E₁] [I₂.Boundaryless]
  [IsManifold I₁ ∞ M₁] [T2Space M₁] [IsManifold I₂ ∞ M₂] [T2Space M₂] in
/-- Continuity of `higherDerivBasisMatrix` on the open chart domain `e.source ∩ φ ⁻¹' e'.source`
for any smooth map `φ : M₁ → M₂`. -/
theorem continuousOn_higherDerivBasisMatrix {n₁ n₂ : ℕ}
    (b₁ : Module.Basis (Fin n₁) ℝ E₁) (b₂ : Module.Basis (Fin n₂) ℝ E₂)
    {e : OpenPartialHomeomorph M₁ H₁} (he : e ∈ IsManifold.maximalAtlas I₁ ∞ M₁)
    {e' : OpenPartialHomeomorph M₂ H₂} (he' : e' ∈ IsManifold.maximalAtlas I₂ ∞ M₂)
    (r : ℕ) {φ : M₁ → M₂} (hφ : ContMDiff I₁ I₂ ∞ φ) :
    ContinuousOn (fun x ↦ higherDerivBasisMatrix I₁ I₂ b₁ b₂ e e' r φ x)
      (e.source ∩ φ ⁻¹' e'.source) := by
  rw [continuousOn_pi]; intro β; rw [continuousOn_pi]; intro α
  have hsymm_mdiff : ContMDiffOn 𝓘(ℝ, E₁) I₁ ∞ (e.extend I₁).symm (e.extend I₁).target := by
    rw [e.extend_target']; exact contMDiffOn_extend_symm he
  have hV_open : IsOpen ((e.extend I₁).target ∩ (e.extend I₁).symm ⁻¹' (φ ⁻¹' e'.source)) :=
    hsymm_mdiff.continuousOn.isOpen_inter_preimage e.isOpen_extend_target
      (e'.open_source.preimage hφ.continuous)
  have hΦ_smooth : ContDiffOn ℝ ∞ (e'.extend I₂ ∘ φ ∘ (e.extend I₁).symm)
      ((e.extend I₁).target ∩ (e.extend I₁).symm ⁻¹' (φ ⁻¹' e'.source)) := fun z hz ↦ by
    have hsymm := hsymm_mdiff.contMDiffAt (e.isOpen_extend_target.mem_nhds hz.1)
    exact (contMDiffAt_iff_contDiffAt.mp ((e'.contMDiffAt_extend he' hz.2).comp z
      (hφ.contMDiffAt.comp z hsymm))).contDiffWithinAt
  have hφ_maps : Set.MapsTo φ (e.source ∩ φ ⁻¹' e'.source) (e'.extend I₂).source := fun x hx ↦ by
    rw [e'.extend_source]; exact hx.2
  have he_maps : e.source ∩ φ ⁻¹' e'.source ⊆ (e.extend I₁).source := fun x hx ↦ by
    rw [e.extend_source]; exact hx.1
  have hmap_cont : ContinuousOn (fun x : M₁ ↦ (e'.extend I₂ (φ x), e.extend I₁ x))
      (e.source ∩ φ ⁻¹' e'.source) :=
    (e'.continuousOn_extend.comp hφ.continuous.continuousOn hφ_maps).prodMk
      (e.continuousOn_extend.mono he_maps)
  have hmap_mem : Set.MapsTo (fun x : M₁ ↦ (e'.extend I₂ (φ x), e.extend I₁ x))
      (e.source ∩ φ ⁻¹' e'.source)
      (Set.univ ×ˢ ((e.extend I₁).target ∩ (e.extend I₁).symm ⁻¹' (φ ⁻¹' e'.source))) :=
    fun x hx ↦ ⟨trivial, (e.extend I₁).map_source (he_maps hx), by
      change φ ((e.extend I₁).symm (e.extend I₁ x)) ∈ e'.source
      rw [e.extend_left_inv hx.1]; exact hx.2⟩
  exact (ContinuousOn.comp
    (continuousOn_multiIndexDeriv_centered_comp b₁ b₂ α.1 β.1 hV_open hΦ_smooth)
    hmap_cont hmap_mem).congr fun _ _ ↦ rfl

variable (I₁ I₂) in
/-- Canonical local coordinate matrix of `higherDerivAt I₁ I₂ r x φ hφ` with respect to
`higherTangentChartFrame I₁ e he r hx` and `higherTangentChartFrame I₂ e' he' r hφx`
(using `Module.finBasis ℝ E₁` and `Module.finBasis ℝ E₂`). -/
@[expose]
noncomputable def higherDerivChartMatrix
    (e : OpenPartialHomeomorph M₁ H₁) (e' : OpenPartialHomeomorph M₂ H₂) (r : ℕ) (φ : M₁ → M₂)
    (x : M₁) (β : MultiIndex (Module.finrank ℝ E₂) r) (α : MultiIndex (Module.finrank ℝ E₁) r) :
    ℝ :=
  higherDerivBasisMatrix I₁ I₂ (Module.finBasis ℝ E₁) (Module.finBasis ℝ E₂) e e' r φ x β α

/-- `higherDerivChartMatrix` represents `higherDerivAt I₁ I₂ r x φ hφ` in the local chart frames
`higherTangentChartFrame I₁ e he r hx` and `higherTangentChartFrame I₂ e' he' r hφx`. -/
theorem higherTangentChartFrame_symm_higherDerivAt
    {e : OpenPartialHomeomorph M₁ H₁} (he : e ∈ IsManifold.maximalAtlas I₁ ∞ M₁)
    {e' : OpenPartialHomeomorph M₂ H₂} (he' : e' ∈ IsManifold.maximalAtlas I₂ ∞ M₂)
    (r : ℕ) {φ : M₁ → M₂} (hφ : ContMDiff I₁ I₂ ∞ φ) {x : M₁} (hx : x ∈ e.source)
    (hφx : φ x ∈ e'.source) (c : MultiIndex (Module.finrank ℝ E₁) r → ℝ)
    (β : MultiIndex (Module.finrank ℝ E₂) r) :
    (higherTangentChartFrame I₂ e' he' r hφx).symm
        (higherDerivAt I₁ I₂ r x φ hφ (higherTangentChartFrame I₁ e he r hx c)) β =
      ∑ α : MultiIndex (Module.finrank ℝ E₁) r,
        c α * higherDerivChartMatrix I₁ I₂ e e' r φ x β α :=
  higherTangentBasisFrame_symm_higherDerivAt
    (Module.finBasis ℝ E₁) (Module.finBasis ℝ E₂) he he' r hφ hx hφx c β

omit [I₂.Boundaryless] [IsManifold I₁ ∞ M₁] [T2Space M₁] [IsManifold I₂ ∞ M₂] [T2Space M₂] in
/-- For a smooth map `φ : M₁ → M₂` and maximal-atlas charts `e` on `M₁` and `e'` on `M₂`, the local
coordinate matrix `higherDerivChartMatrix I₁ I₂ e e' r φ x` of `higherDerivAt` depends continuously
on `x ∈ e.source ∩ φ ⁻¹' e'.source`. -/
theorem continuousOn_higherDerivChartMatrix
    {e : OpenPartialHomeomorph M₁ H₁} (he : e ∈ IsManifold.maximalAtlas I₁ ∞ M₁)
    {e' : OpenPartialHomeomorph M₂ H₂} (he' : e' ∈ IsManifold.maximalAtlas I₂ ∞ M₂)
    (r : ℕ) {φ : M₁ → M₂} (hφ : ContMDiff I₁ I₂ ∞ φ) :
    ContinuousOn (fun x ↦ higherDerivChartMatrix I₁ I₂ e e' r φ x)
      (e.source ∩ φ ⁻¹' e'.source) :=
  continuousOn_higherDerivBasisMatrix (Module.finBasis ℝ E₁) (Module.finBasis ℝ E₂) he he' r hφ

variable (I₁) in
/-- Chart overlap transition isomorphism for `HigherTangentSpace I₁ r x` between two maximal-atlas
charts `e₁` and `e₂` containing `x ∈ e₁.source ∩ e₂.source`. -/
@[expose]
noncomputable def higherTangentTransition (e₁ e₂ : OpenPartialHomeomorph M₁ H₁)
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I₁ ∞ M₁) (he₂ : e₂ ∈ IsManifold.maximalAtlas I₁ ∞ M₁)
    (r : ℕ) {x : M₁} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) :
    (MultiIndex (Module.finrank ℝ E₁) r → ℝ) ≃ₗ[ℝ] (MultiIndex (Module.finrank ℝ E₁) r → ℝ) :=
  (higherTangentChartFrame I₁ e₁ he₁ r hx₁).trans (higherTangentChartFrame I₁ e₂ he₂ r hx₂).symm

@[simp]
theorem higherTangentTransition_apply (e₁ e₂ : OpenPartialHomeomorph M₁ H₁)
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I₁ ∞ M₁) (he₂ : e₂ ∈ IsManifold.maximalAtlas I₁ ∞ M₁)
    (r : ℕ) {x : M₁} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source)
    (c : MultiIndex (Module.finrank ℝ E₁) r → ℝ) :
    higherTangentTransition I₁ e₁ e₂ he₁ he₂ r hx₁ hx₂ c =
      (higherTangentChartFrame I₁ e₂ he₂ r hx₂).symm
        (higherTangentChartFrame I₁ e₁ he₁ r hx₁ c) := rfl

@[simp]
theorem higherTangentTransition_self (e₁ : OpenPartialHomeomorph M₁ H₁)
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I₁ ∞ M₁) (r : ℕ) {x : M₁} (hx₁ : x ∈ e₁.source) :
    higherTangentTransition I₁ e₁ e₁ he₁ he₁ r hx₁ hx₁ = LinearEquiv.refl ℝ _ := by
  ext c β; rw [higherTangentTransition_apply, LinearEquiv.symm_apply_apply, LinearEquiv.refl_apply]

@[simp]
theorem higherTangentTransition_symm (e₁ e₂ : OpenPartialHomeomorph M₁ H₁)
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I₁ ∞ M₁) (he₂ : e₂ ∈ IsManifold.maximalAtlas I₁ ∞ M₁)
    (r : ℕ) {x : M₁} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) :
    (higherTangentTransition I₁ e₁ e₂ he₁ he₂ r hx₁ hx₂).symm =
      higherTangentTransition I₁ e₂ e₁ he₂ he₁ r hx₂ hx₁ := rfl

theorem higherTangentTransition_trans (e₁ e₂ e₃ : OpenPartialHomeomorph M₁ H₁)
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I₁ ∞ M₁) (he₂ : e₂ ∈ IsManifold.maximalAtlas I₁ ∞ M₁)
    (he₃ : e₃ ∈ IsManifold.maximalAtlas I₁ ∞ M₁) (r : ℕ) {x : M₁}
    (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) (hx₃ : x ∈ e₃.source) :
    (higherTangentTransition I₁ e₁ e₂ he₁ he₂ r hx₁ hx₂).trans
        (higherTangentTransition I₁ e₂ e₃ he₂ he₃ r hx₂ hx₃) =
      higherTangentTransition I₁ e₁ e₃ he₁ he₃ r hx₁ hx₃ := by
  ext c β
  rw [LinearEquiv.trans_apply, higherTangentTransition_apply, higherTangentTransition_apply,
    LinearEquiv.apply_symm_apply, higherTangentTransition_apply]

/-- In coordinates, `higherTangentTransition I₁ e₁ e₂` is represented by
`higherDerivChartMatrix I₁ I₁ e₁ e₂ r id x` (the local matrix of `higherDerivAt ... id = id`). -/
theorem higherTangentTransition_apply_eq_matrix (e₁ e₂ : OpenPartialHomeomorph M₁ H₁)
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I₁ ∞ M₁) (he₂ : e₂ ∈ IsManifold.maximalAtlas I₁ ∞ M₁)
    (r : ℕ) {x : M₁} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source)
    (c : MultiIndex (Module.finrank ℝ E₁) r → ℝ) (β : MultiIndex (Module.finrank ℝ E₁) r) :
    higherTangentTransition I₁ e₁ e₂ he₁ he₂ r hx₁ hx₂ c β =
      ∑ α : MultiIndex (Module.finrank ℝ E₁) r,
        c α * higherDerivChartMatrix I₁ I₁ e₁ e₂ r (id : M₁ → M₁) x β α := by
  simpa only [higherDerivAt_id, LinearMap.id_apply, higherTangentTransition_apply] using
    higherTangentChartFrame_symm_higherDerivAt (I₁ := I₁) (I₂ := I₁) he₁ he₂ r (φ := id)
      contMDiff_id hx₁ hx₂ c β

variable (I₁) in
/-- Totalized continuous linear map on `MultiIndex (Module.finrank ℝ E₁) r → ℝ` representing the
chart-overlap transition `higherTangentTransition I₁ e₁ e₂` on `e₁.source ∩ e₂.source`. -/
@[expose]
noncomputable def higherTangentTransitionCLM
    (e₁ e₂ : OpenPartialHomeomorph M₁ H₁) (r : ℕ) (x : M₁) :
    (MultiIndex (Module.finrank ℝ E₁) r → ℝ) →L[ℝ] (MultiIndex (Module.finrank ℝ E₁) r → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c β ↦ ∑ α : MultiIndex (Module.finrank ℝ E₁) r,
        c α * higherDerivChartMatrix I₁ I₁ e₁ e₂ r (id : M₁ → M₁) x β α
      map_add' := fun c₁ c₂ ↦ by ext β; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by ext β; simp [mul_assoc, Finset.mul_sum] }

/-- On `e₁.source ∩ e₂.source`, `higherTangentTransitionCLM` agrees with the invertible linear
equivalence `higherTangentTransition`. -/
theorem higherTangentTransitionCLM_eq (e₁ e₂ : OpenPartialHomeomorph M₁ H₁)
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I₁ ∞ M₁) (he₂ : e₂ ∈ IsManifold.maximalAtlas I₁ ∞ M₁)
    (r : ℕ) {x : M₁} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source)
    (c : MultiIndex (Module.finrank ℝ E₁) r → ℝ) :
    higherTangentTransitionCLM I₁ e₁ e₂ r x c =
      higherTangentTransition I₁ e₁ e₂ he₁ he₂ r hx₁ hx₂ c := by
  ext β; exact (higherTangentTransition_apply_eq_matrix e₁ e₂ he₁ he₂ r hx₁ hx₂ c β).symm

omit [IsManifold I₁ ∞ M₁] [T2Space M₁] in
/-- Continuity of chart-overlap transitions `higherTangentTransitionCLM` (and of the transition
matrix `higherDerivChartMatrix I₁ I₁ e₁ e₂ r id`) on `e₁.source ∩ e₂.source`. -/
theorem continuousOn_higherTangentTransition (e₁ e₂ : OpenPartialHomeomorph M₁ H₁)
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I₁ ∞ M₁) (he₂ : e₂ ∈ IsManifold.maximalAtlas I₁ ∞ M₁)
    (r : ℕ) :
    ContinuousOn (higherTangentTransitionCLM I₁ e₁ e₂ r) (e₁.source ∩ e₂.source) := by
  let M_to_CLM :
      (MultiIndex (Module.finrank ℝ E₁) r → MultiIndex (Module.finrank ℝ E₁) r → ℝ) →ₗ[ℝ]
        ((MultiIndex (Module.finrank ℝ E₁) r → ℝ) →L[ℝ]
          (MultiIndex (Module.finrank ℝ E₁) r → ℝ)) :=
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap
        { toFun := fun c β ↦ ∑ α, c α * A β α
          map_add' := fun c₁ c₂ ↦ by ext β; simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun a c ↦ by ext β; simp [mul_assoc, Finset.mul_sum] }
      map_add' := fun A₁ A₂ ↦ by
        ext c β; simp [LinearMap.coe_toContinuousLinearMap', mul_add, Finset.sum_add_distrib]
      map_smul' := fun a A ↦ by
        ext c β; simp [LinearMap.coe_toContinuousLinearMap', mul_left_comm, Finset.mul_sum] }
  exact (LinearMap.toContinuousLinearMap M_to_CLM).continuous.comp_continuousOn
    (continuousOn_higherDerivChartMatrix he₁ he₂ r contMDiff_id)

end MatrixAndTransitions

end LocalFramesAndContinuity

end Manifold
