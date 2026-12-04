module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Block Lower-Triangular Causal Jacobians and Polyak–Łojasiewicz Inequalities

Reusable theory for finite-horizon causal maps, block lower-triangular Jacobian determinant
factorization, nonvanishing instantaneous block Jacobians under inverse-Lipschitz bounds, and
Polyak–Łojasiewicz (PL) gradient inequalities for quadratic compositions on Hilbert and
finite-horizon trajectory spaces.

## Main declarations

- `PaperLib.Matrix.IsBlockLowerTriangularFin`, `PaperLib.Matrix.isBlockLowerTriangularFin_def`,
  `PaperLib.Matrix.isBlockLowerTriangularFin_iff_blockTriangular`, `PaperLib.Matrix.diagBlock`,
  `PaperLib.Matrix.diagBlock_apply`,
  `PaperLib.Matrix.det_eq_prod_diagBlock_of_isBlockLowerTriangularFin`:
  block lower-triangular matrices indexed by `Fin (T + 1) × Fin m` and factorization of their
  determinants into the product of diagonal block determinants.
- `PaperLib.Optimization.IsCausalFinMap`, `PaperLib.Optimization.isCausalFinMap_def`,
  `PaperLib.Optimization.trajFlatEquiv`, `PaperLib.Optimization.trajFlatEquiv_apply`,
  `PaperLib.Optimization.trajFlatEquiv_apply_prod`,
  `PaperLib.Optimization.trajFlatEquiv_symm_apply`, `PaperLib.Optimization.instBlockDeriv`,
  `PaperLib.Optimization.instBlockDeriv_apply`: finite-horizon causal trajectory maps, coordinate
  flattening equivalences, and instantaneous block Fréchet derivatives.
- `PaperLib.Optimization.fderiv_causalFinMap_eq_zero_of_lt`,
  `PaperLib.Optimization.det_fderiv_causalFinMap_eq_prod`,
  `PaperLib.Optimization.det_flatFDeriv_causalFinMap_eq_prod`: vanishing strictly upper-triangular
  blocks and product factorization of the trajectory and flattened Jacobian determinants.
- `PaperLib.Optimization.invLipschitz_fderiv_norm_le`,
  `PaperLib.Optimization.fderiv_injective_of_invLipschitz`,
  `PaperLib.Optimization.det_fderiv_ne_zero_of_invLipschitz`,
  `PaperLib.Optimization.det_flatFDeriv_causalFinMap_ne_zero`,
  `PaperLib.Optimization.det_instBlockDeriv_ne_zero`:
  coercivity, injectivity, and nonvanishing global and instantaneous block determinants for
  inverse-Lipschitz causal maps.
- `PaperLib.Optimization.hasFDerivAt_half_norm_sq_comp`,
  `PaperLib.Optimization.polyakLojasiewicz_half_norm_sq_of_surjective`,
  `PaperLib.Optimization.polyakLojasiewicz_half_norm_sq_of_fderiv_norm`,
  `PaperLib.Optimization.polyakLojasiewicz_half_norm_sq`,
  `PaperLib.Optimization.trajHalfNormSqDeriv`, `PaperLib.Optimization.trajHalfNormSqDeriv_apply`,
  `PaperLib.Optimization.hasFDerivAt_trajHalfNormSq`,
  `PaperLib.Optimization.polyakLojasiewicz_trajHalfNormSq`,
  `PaperLib.Optimization.polyakLojasiewicz_trajHalfNormSq_of_sq_sum_le`: Fréchet derivatives and
  exact `μ ^ 2` Polyak–Łojasiewicz inequalities on real inner product spaces and finite-horizon
  trajectories.
- `PaperLib.Optimization.pl_linear_mu_counterexample`: `μ ^ 2` vs. `μ` sharpness counterexample.
-/

public section

namespace PaperLib.Matrix

/-- A real matrix indexed by `Fin (T + 1) × Fin m` is block lower-triangular if every entry in
block row `t₁` and block column `t₂` with `t₁ < t₂` vanishes. -/
def IsBlockLowerTriangularFin {T m : ℕ}
    (M : Matrix (Fin (T + 1) × Fin m) (Fin (T + 1) × Fin m) ℝ) : Prop :=
  ∀ t₁ t₂ : Fin (T + 1), t₁ < t₂ → ∀ i j : Fin m, M (t₁, i) (t₂, j) = 0

/-- Unfolding lemma for `PaperLib.Matrix.IsBlockLowerTriangularFin`. -/
theorem isBlockLowerTriangularFin_def {T m : ℕ}
    (M : Matrix (Fin (T + 1) × Fin m) (Fin (T + 1) × Fin m) ℝ) :
    IsBlockLowerTriangularFin M ↔
      ∀ t₁ t₂ : Fin (T + 1), t₁ < t₂ → ∀ i j : Fin m, M (t₁, i) (t₂, j) = 0 :=
  Iff.rfl

/-- Equivalence between `PaperLib.Matrix.IsBlockLowerTriangularFin` and Mathlib's
`Matrix.BlockTriangular` indexed by `OrderDual.toDual ∘ Prod.fst`. -/
theorem isBlockLowerTriangularFin_iff_blockTriangular {T m : ℕ}
    (M : Matrix (Fin (T + 1) × Fin m) (Fin (T + 1) × Fin m) ℝ) :
    IsBlockLowerTriangularFin M ↔ M.BlockTriangular (OrderDual.toDual ∘ Prod.fst) := by
  refine ⟨fun h p q hpq ↦ h p.1 q.1 (OrderDual.toDual_lt_toDual.mp hpq) p.2 q.2,
    fun h t₁ t₂ ht i j ↦ ?_⟩
  exact h (i := (t₁, i)) (j := (t₂, j)) (OrderDual.toDual_lt_toDual.mpr ht)

/-- The `t`-th `m × m` diagonal block of a matrix indexed by `Fin (T + 1) × Fin m`. -/
def diagBlock {T m : ℕ}
    (M : Matrix (Fin (T + 1) × Fin m) (Fin (T + 1) × Fin m) ℝ)
    (t : Fin (T + 1)) : Matrix (Fin m) (Fin m) ℝ :=
  _root_.Matrix.of fun i j ↦ M (t, i) (t, j)

/-- Entrywise evaluation of `PaperLib.Matrix.diagBlock`. -/
@[simp, grind =]
theorem diagBlock_apply {T m : ℕ}
    (M : Matrix (Fin (T + 1) × Fin m) (Fin (T + 1) × Fin m) ℝ)
    (t : Fin (T + 1)) (i j : Fin m) :
    diagBlock M t i j = M (t, i) (t, j) := by
  rfl

/-- The determinant of a block lower-triangular matrix indexed by `Fin (T + 1) × Fin m` equals
the product of the determinants of its `T + 1` diagonal blocks. -/
theorem det_eq_prod_diagBlock_of_isBlockLowerTriangularFin {T m : ℕ}
    {M : Matrix (Fin (T + 1) × Fin m) (Fin (T + 1) × Fin m) ℝ}
    (hM : IsBlockLowerTriangularFin M) :
    M.det = ∏ t : Fin (T + 1), (diagBlock M t).det := by
  have hbt : M.BlockTriangular (OrderDual.toDual ∘ Prod.fst) :=
    (isBlockLowerTriangularFin_iff_blockTriangular M).mp hM
  rw [hbt.det_fintype]
  refine Fintype.prod_equiv OrderDual.ofDual _ _ fun k ↦ ?_
  let t : Fin (T + 1) := OrderDual.ofDual k
  let e : Fin m ≃
      { p : Fin (T + 1) × Fin m // (OrderDual.toDual ∘ Prod.fst) p = k } :=
    { toFun := fun j ↦ ⟨(t, j), rfl⟩
      invFun := fun p ↦ p.1.2
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨⟨t', j⟩, h⟩
        have ht' : t' = t := OrderDual.toDual.injective h
        subst ht'
        rfl }
  rw [← _root_.Matrix.det_reindex_self e]
  congr 1
  ext i j
  obtain ⟨⟨i₁, i₂⟩, hi⟩ := i
  obtain ⟨⟨j₁, j₂⟩, hj⟩ := j
  have hi' : i₁ = t := OrderDual.toDual.injective hi
  have hj' : j₁ = t := OrderDual.toDual.injective hj
  subst hi' hj'
  rfl

end PaperLib.Matrix

namespace PaperLib.Optimization

/-! ### Causal finite-horizon maps and block-triangular Jacobian determinants -/

/-- A map on finite-horizon trajectories `Fin (T + 1) → EuclideanSpace ℝ (Fin m)` is causal if
the output up to time `t` depends only on the input trajectory up to time `t`. -/
def IsCausalFinMap {T m : ℕ}
    (F : (Fin (T + 1) → EuclideanSpace ℝ (Fin m)) →
      (Fin (T + 1) → EuclideanSpace ℝ (Fin m))) : Prop :=
  ∀ y y' t, (∀ s ≤ t, y' s = y s) → ∀ s ≤ t, F y' s = F y s

/-- Unfolding lemma for `PaperLib.Optimization.IsCausalFinMap`. -/
theorem isCausalFinMap_def {T m : ℕ}
    (F : (Fin (T + 1) → EuclideanSpace ℝ (Fin m)) →
      (Fin (T + 1) → EuclideanSpace ℝ (Fin m))) :
    IsCausalFinMap F ↔
      ∀ y y' t, (∀ s ≤ t, y' s = y s) → ∀ s ≤ t, F y' s = F y s :=
  Iff.rfl

/-- Continuous linear equivalence flattening a finite-horizon trajectory in
`Fin (T + 1) → EuclideanSpace ℝ (Fin m)` to `Fin ((T + 1) * m) → ℝ` via `finProdFinEquiv`. -/
noncomputable def trajFlatEquiv (T m : ℕ) :
    (Fin (T + 1) → EuclideanSpace ℝ (Fin m)) ≃L[ℝ] (Fin ((T + 1) * m) → ℝ) where
  toFun y k := y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z t := (EuclideanSpace.equiv (Fin m) ℝ).symm fun j : Fin m ↦ z (finProdFinEquiv (t, j))
  left_inv y := by
    ext t j
    simp
  right_inv z := by
    ext k
    change z (finProdFinEquiv (finProdFinEquiv.symm k)) = z k
    rw [finProdFinEquiv.apply_symm_apply]
  continuous_toFun := continuous_pi fun k ↦
    (EuclideanSpace.proj (finProdFinEquiv.symm k).2).continuous.comp (continuous_apply _)
  continuous_invFun := continuous_pi fun _ ↦
    (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp (continuous_pi fun _ ↦ continuous_apply _)

/-- Pointwise evaluation of `PaperLib.Optimization.trajFlatEquiv`. -/
@[simp, grind =]
theorem trajFlatEquiv_apply (T m : ℕ)
    (y : Fin (T + 1) → EuclideanSpace ℝ (Fin m)) (k : Fin ((T + 1) * m)) :
    trajFlatEquiv T m y k = y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  rfl

/-- Product-index evaluation of `PaperLib.Optimization.trajFlatEquiv`. -/
@[grind =]
theorem trajFlatEquiv_apply_prod (T m : ℕ)
    (y : Fin (T + 1) → EuclideanSpace ℝ (Fin m)) (t : Fin (T + 1)) (j : Fin m) :
    trajFlatEquiv T m y (finProdFinEquiv (t, j)) = y t j := by
  simp

/-- Pointwise evaluation of the inverse of `PaperLib.Optimization.trajFlatEquiv`. -/
@[simp, grind =]
theorem trajFlatEquiv_symm_apply (T m : ℕ)
    (z : Fin ((T + 1) * m) → ℝ) (t : Fin (T + 1)) (j : Fin m) :
    (trajFlatEquiv T m).symm z t j = z (finProdFinEquiv (t, j)) := by
  rfl

/-- The instantaneous diagonal block derivative at step `t` of a continuous linear operator on
finite-horizon trajectories, sending `v` to the time-`t` component of `DF` applied to the
impulse trajectory supported at `t` with value `v`. -/
noncomputable def instBlockDeriv {T m : ℕ}
    (DF : (Fin (T + 1) → EuclideanSpace ℝ (Fin m)) →L[ℝ]
      (Fin (T + 1) → EuclideanSpace ℝ (Fin m)))
    (t : Fin (T + 1)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun v := DF (Function.update 0 t v) t
  map_add' v₁ v₂ := by
    have h : Function.update (0 : Fin (T + 1) → EuclideanSpace ℝ (Fin m)) t (v₁ + v₂) =
        Function.update (0 : Fin (T + 1) → EuclideanSpace ℝ (Fin m)) t v₁ +
          Function.update (0 : Fin (T + 1) → EuclideanSpace ℝ (Fin m)) t v₂ := by
      ext s
      by_cases hs : s = t <;> simp [hs]
    simp [h]
  map_smul' c v := by
    have h : Function.update (0 : Fin (T + 1) → EuclideanSpace ℝ (Fin m)) t (c • v) =
        c • Function.update (0 : Fin (T + 1) → EuclideanSpace ℝ (Fin m)) t v := by
      ext s
      by_cases hs : s = t <;> simp [hs]
    simp [h]
  cont := by
    refine (continuous_apply t).comp (DF.continuous.comp ?_)
    rw [continuous_pi_iff]
    intro s
    by_cases hs : s = t
    · subst hs
      have hid :
          (fun v : EuclideanSpace ℝ (Fin m) ↦
            Function.update (0 : Fin (T + 1) → EuclideanSpace ℝ (Fin m)) s v s) = id := by
        funext v
        simp
      rw [hid]
      exact continuous_id
    · have hconst :
          (fun v : EuclideanSpace ℝ (Fin m) ↦
            Function.update (0 : Fin (T + 1) → EuclideanSpace ℝ (Fin m)) t v s) =
            fun _ ↦ 0 := by
        funext v
        rw [Function.update_of_ne hs]
        rfl
      rw [hconst]
      exact continuous_const

/-- Evaluation of `PaperLib.Optimization.instBlockDeriv`. -/
@[simp, grind =]
theorem instBlockDeriv_apply {T m : ℕ}
    (DF : (Fin (T + 1) → EuclideanSpace ℝ (Fin m)) →L[ℝ]
      (Fin (T + 1) → EuclideanSpace ℝ (Fin m)))
    (t : Fin (T + 1)) (v : EuclideanSpace ℝ (Fin m)) :
    instBlockDeriv DF t v = DF (Function.update 0 t v) t := by
  rfl

/-- For a differentiable causal finite-horizon map, perturbing the input at time `t₂` produces
zero derivative response at any earlier time `t₁ < t₂`. -/
theorem fderiv_causalFinMap_eq_zero_of_lt {T m : ℕ}
    {F : (Fin (T + 1) → EuclideanSpace ℝ (Fin m)) →
      (Fin (T + 1) → EuclideanSpace ℝ (Fin m))}
    {DF : (Fin (T + 1) → EuclideanSpace ℝ (Fin m)) →L[ℝ]
      (Fin (T + 1) → EuclideanSpace ℝ (Fin m))}
    {y : Fin (T + 1) → EuclideanSpace ℝ (Fin m)}
    (hF : IsCausalFinMap F) (hDF : HasFDerivAt F DF y)
    {t₁ t₂ : Fin (T + 1)} (ht : t₁ < t₂) (v : EuclideanSpace ℝ (Fin m)) :
    DF (Function.update 0 t₂ v) t₁ = 0 := by
  let E := Fin (T + 1) → EuclideanSpace ℝ (Fin m)
  let h : E := Function.update 0 t₂ v
  let g : ℝ → E := fun r ↦ y + r • h
  have hconst_fun : (fun r : ℝ ↦ F (g r) t₁) = fun _ ↦ F y t₁ := by
    funext r
    refine hF y (g r) t₁ (fun s hs ↦ ?_) t₁ le_rfl
    have hs_ne : s ≠ t₂ := ne_of_lt (lt_of_le_of_lt hs ht)
    change y s + r • Function.update (0 : E) t₂ v s = y s
    rw [Function.update_of_ne hs_ne, Pi.zero_apply, smul_zero, add_zero]
  have hconst : HasDerivAt (fun r : ℝ ↦ F (g r) t₁) 0 0 := by
    rw [hconst_fun]
    exact hasDerivAt_const 0 (F y t₁)
  have hg0 : g 0 = y := by simp [g]
  have hline : HasDerivAt g h 0 := by
    have h0 : HasFDerivAt (fun r : ℝ ↦ r • h) ((ContinuousLinearMap.id ℝ ℝ).smulRight h) 0 :=
      ((ContinuousLinearMap.id ℝ ℝ).smulRight h).hasFDerivAt
    have h1 : HasFDerivAt g ((ContinuousLinearMap.id ℝ ℝ).smulRight h) 0 := h0.const_add y
    simpa only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] using
      h1.hasDerivAt
  have hF0 : HasFDerivAt F DF (g 0) := by
    rw [hg0]
    exact hDF
  let proj : E →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (T + 1) ↦ EuclideanSpace ℝ (Fin m)) t₁
  have hcomp : HasDerivAt (fun r : ℝ ↦ F (g r) t₁) (proj (DF h)) 0 :=
    (proj.hasFDerivAt.comp (g 0) hF0).comp_hasDerivAt 0 hline
  exact hcomp.unique hconst

/-- The determinant of the flattened Fréchet derivative of a causal finite-horizon map equals the
product of the determinants of its instantaneous block derivatives. -/
theorem det_flatFDeriv_causalFinMap_eq_prod {T m : ℕ}
    {F : (Fin (T + 1) → EuclideanSpace ℝ (Fin m)) →
      (Fin (T + 1) → EuclideanSpace ℝ (Fin m))}
    {DF : (Fin (T + 1) → EuclideanSpace ℝ (Fin m)) →L[ℝ]
      (Fin (T + 1) → EuclideanSpace ℝ (Fin m))}
    {y : Fin (T + 1) → EuclideanSpace ℝ (Fin m)}
    (hF : IsCausalFinMap F) (hDF : HasFDerivAt F DF y) :
    (((trajFlatEquiv T m).toContinuousLinearMap.comp
      (DF.comp (trajFlatEquiv T m).symm.toContinuousLinearMap) :
        (Fin ((T + 1) * m) → ℝ) →L[ℝ] (Fin ((T + 1) * m) → ℝ)) :
      (Fin ((T + 1) * m) → ℝ) →ₗ[ℝ] (Fin ((T + 1) * m) → ℝ)).det =
      ∏ t : Fin (T + 1),
        (instBlockDeriv DF t : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).det := by
  let E := Fin (T + 1) → EuclideanSpace ℝ (Fin m)
  let Fflat := Fin ((T + 1) * m) → ℝ
  let e := trajFlatEquiv T m
  let DFflat : Fflat →L[ℝ] Fflat :=
    e.toContinuousLinearMap.comp (DF.comp e.symm.toContinuousLinearMap)
  let M : Matrix (Fin (T + 1) × Fin m) (Fin (T + 1) × Fin m) ℝ :=
    _root_.Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
      (LinearMap.toMatrix' (DFflat : Fflat →ₗ[ℝ] Fflat))
  have he_single : ∀ (t₂ : Fin (T + 1)) (j : Fin m),
      e.symm (Pi.single (finProdFinEquiv (t₂, j)) (1 : ℝ)) =
        Function.update (0 : E) t₂ (EuclideanSpace.single j (1 : ℝ)) := by
    intro t₂ j
    ext s i
    by_cases hs : s = t₂
    · subst hs
      simp [e, Pi.single_apply, EuclideanSpace.single]
    · have hne : finProdFinEquiv (s, i) ≠ finProdFinEquiv (t₂, j) := by
        intro h
        exact hs (Prod.ext_iff.mp (finProdFinEquiv.injective h)).1
      rw [trajFlatEquiv_symm_apply, Pi.single_eq_of_ne hne, Function.update_of_ne hs]
      rfl
  have hM_entry : ∀ (t₁ t₂ : Fin (T + 1)) (i j : Fin m),
      M (t₁, i) (t₂, j) = DF (Function.update 0 t₂ (EuclideanSpace.single j 1)) t₁ i := by
    intro t₁ t₂ i j
    simp only [M, _root_.Matrix.reindex_apply, _root_.Matrix.submatrix_apply, Equiv.symm_symm,
      LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
    change e (DF (e.symm (Pi.single (finProdFinEquiv (t₂, j)) (1 : ℝ))))
      (finProdFinEquiv (t₁, i)) = _
    rw [he_single t₂ j, trajFlatEquiv_apply_prod]
  have hM_lt : PaperLib.Matrix.IsBlockLowerTriangularFin M := by
    intro t₁ t₂ ht i j
    rw [hM_entry t₁ t₂ i j, fderiv_causalFinMap_eq_zero_of_lt hF hDF ht]
    rfl
  rw [← LinearMap.det_toMatrix' (DFflat : Fflat →ₗ[ℝ] Fflat),
    ← _root_.Matrix.det_reindex_self finProdFinEquiv.symm,
    PaperLib.Matrix.det_eq_prod_diagBlock_of_isBlockLowerTriangularFin hM_lt]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b
    (instBlockDeriv DF t : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))]
  congr 1
  ext i j
  rw [PaperLib.Matrix.diagBlock_apply, hM_entry t t i j, LinearMap.toMatrix_apply]
  simp [b, instBlockDeriv]

/-- The determinant of the Fréchet derivative of a causal finite-horizon map equals the product
of the determinants of its instantaneous block derivatives. -/
theorem det_fderiv_causalFinMap_eq_prod {T m : ℕ}
    {F : (Fin (T + 1) → EuclideanSpace ℝ (Fin m)) →
      (Fin (T + 1) → EuclideanSpace ℝ (Fin m))}
    {DF : (Fin (T + 1) → EuclideanSpace ℝ (Fin m)) →L[ℝ]
      (Fin (T + 1) → EuclideanSpace ℝ (Fin m))}
    {y : Fin (T + 1) → EuclideanSpace ℝ (Fin m)}
    (hF : IsCausalFinMap F) (hDF : HasFDerivAt F DF y) :
    (DF : (Fin (T + 1) → EuclideanSpace ℝ (Fin m)) →ₗ[ℝ]
      (Fin (T + 1) → EuclideanSpace ℝ (Fin m))).det =
      ∏ t : Fin (T + 1),
        (instBlockDeriv DF t : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).det := by
  rw [← det_flatFDeriv_causalFinMap_eq_prod hF hDF]
  exact (LinearMap.det_conj
    (DF : (Fin (T + 1) → EuclideanSpace ℝ (Fin m)) →ₗ[ℝ]
      (Fin (T + 1) → EuclideanSpace ℝ (Fin m)))
    (trajFlatEquiv T m).toLinearEquiv).symm

/-! ### Inverse-Lipschitz bounds and nonvanishing block determinants -/

/-- If `f` has Fréchet derivative `Df` at `x` and satisfies the `μ`-inverse Lipschitz lower bound
`μ * ‖y - x‖ ≤ ‖f y - f x‖` for all `y`, then `μ * ‖v‖ ≤ ‖Df v‖` for every tangent vector `v`. -/
theorem invLipschitz_fderiv_norm_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {Df : E →L[ℝ] F} {x : E} {μ : ℝ}
    (hf : HasFDerivAt f Df x)
    (hmu : ∀ y : E, μ * ‖y - x‖ ≤ ‖f y - f x‖) (v : E) :
    μ * ‖v‖ ≤ ‖Df v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have htendsto :
        Filter.Tendsto
          (fun r : ℝ ↦
            ‖v‖ * (‖(x + r • v) - x‖⁻¹ * ‖f (x + r • v) - f x - Df ((x + r • v) - x)‖))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hcont : Filter.Tendsto (fun r : ℝ ↦ x + r • v) (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
        have hc : Continuous (fun r : ℝ ↦ x + r • v) :=
          continuous_const.add ((continuous_id (X := ℝ)).smul continuous_const)
        have hat : ContinuousAt (fun r : ℝ ↦ x + r • v) 0 := hc.continuousAt
        have htend : Filter.Tendsto (fun r : ℝ ↦ x + r • v) (nhds 0) (nhds x) := by
          simpa using hat.tendsto
        exact htend.mono_left nhdsWithin_le_nhds
      simpa using ((hasFDerivAt_iff_tendsto.mp hf).comp hcont).const_mul ‖v‖
    have heventually :
        ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
          μ * ‖v‖ - ‖Df v‖ ≤
            ‖v‖ * (‖(x + r • v) - x‖⁻¹ * ‖f (x + r • v) - f x - Df ((x + r • v) - x)‖) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr_pos : 0 < r := hr
      have hnorm_sub : ‖(x + r • v) - x‖ = r * ‖v‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_pos.le]
      have hnorm_Df : ‖Df ((x + r • v) - x)‖ = r * ‖Df v‖ := by
        rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_of_nonneg hr_pos.le]
      have hsub : μ * (r * ‖v‖) ≤ ‖f (x + r • v) - f x‖ := by
        have h := hmu (x + r • v)
        rwa [hnorm_sub] at h
      have htri : ‖f (x + r • v) - f x‖ - r * ‖Df v‖ ≤
          ‖f (x + r • v) - f x - Df ((x + r • v) - x)‖ := by
        rw [← hnorm_Df]
        exact norm_sub_norm_le _ _
      rw [hnorm_sub]
      have hmul_cancel :
          ‖v‖ * ((r * ‖v‖)⁻¹ * ‖f (x + r • v) - f x - Df ((x + r • v) - x)‖) =
            r⁻¹ * ‖f (x + r • v) - f x - Df ((x + r • v) - x)‖ := by
        rw [mul_inv_rev, ← mul_assoc]
        congr 1
        rw [← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul]
      rw [hmul_cancel]
      calc
        μ * ‖v‖ - ‖Df v‖ = r⁻¹ * (μ * (r * ‖v‖) - r * ‖Df v‖) := by
          have hr_ne : r ≠ 0 := ne_of_gt hr_pos
          field_simp
        _ ≤ r⁻¹ * ‖f (x + r • v) - f x - Df ((x + r • v) - x)‖ :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hr_pos.le)
    have hle0 : μ * ‖v‖ - ‖Df v‖ ≤ 0 := ge_of_tendsto htendsto heventually
    linarith

/-- The Fréchet derivative of a `μ`-inverse Lipschitz map with `0 < μ` is injective. -/
theorem fderiv_injective_of_invLipschitz {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {Df : E →L[ℝ] F} {x : E} {μ : ℝ}
    (hf : HasFDerivAt f Df x) (hmu_pos : 0 < μ)
    (hmu : ∀ y : E, μ * ‖y - x‖ ≤ ‖f y - f x‖) :
    Function.Injective Df := by
  change Function.Injective (Df : E →ₗ[ℝ] F)
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hle := invLipschitz_fderiv_norm_le hf hmu v
  have h0 : ‖Df v‖ = 0 := by simpa using congr_arg norm hv
  rw [h0] at hle
  have hv_nonpos : ‖v‖ ≤ 0 := le_of_mul_le_mul_left (by simpa using hle) hmu_pos
  exact norm_eq_zero.mp (le_antisymm hv_nonpos (norm_nonneg v))

/-- On a finite-dimensional real normed space, the Fréchet derivative of a `μ`-inverse Lipschitz
endomorphism with `0 < μ` has nonzero determinant. -/
theorem det_fderiv_ne_zero_of_invLipschitz {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {Df : E →L[ℝ] E} {x : E} {μ : ℝ}
    (hf : HasFDerivAt f Df x) (hmu_pos : 0 < μ)
    (hmu : ∀ y : E, μ * ‖y - x‖ ≤ ‖f y - f x‖) :
    (Df : E →ₗ[ℝ] E).det ≠ 0 := by
  have hinj : Function.Injective (Df : E →ₗ[ℝ] E) :=
    fderiv_injective_of_invLipschitz hf hmu_pos hmu
  have hunit : IsUnit (Df : E →ₗ[ℝ] E) :=
    (LinearMap.isUnit_iff_ker_eq_bot _).mpr (LinearMap.ker_eq_bot_of_injective hinj)
  exact (LinearMap.isUnit_det _ hunit).ne_zero

/-- The flattened Fréchet derivative of a `μ`-inverse Lipschitz causal finite-horizon map with
`0 < μ` has nonzero determinant. -/
theorem det_flatFDeriv_causalFinMap_ne_zero {T m : ℕ}
    {F : (Fin (T + 1) → EuclideanSpace ℝ (Fin m)) →
      (Fin (T + 1) → EuclideanSpace ℝ (Fin m))}
    {DF : (Fin (T + 1) → EuclideanSpace ℝ (Fin m)) →L[ℝ]
      (Fin (T + 1) → EuclideanSpace ℝ (Fin m))}
    {y : Fin (T + 1) → EuclideanSpace ℝ (Fin m)} {μ : ℝ}
    (hF : IsCausalFinMap F) (hDF : HasFDerivAt F DF y) (hmu : 0 < μ)
    (hinv : ∀ y y', μ * ‖y' - y‖ ≤ ‖F y' - F y‖) :
    (((trajFlatEquiv T m).toContinuousLinearMap.comp
      (DF.comp (trajFlatEquiv T m).symm.toContinuousLinearMap) :
        (Fin ((T + 1) * m) → ℝ) →L[ℝ] (Fin ((T + 1) * m) → ℝ)) :
      (Fin ((T + 1) * m) → ℝ) →ₗ[ℝ] (Fin ((T + 1) * m) → ℝ)).det ≠ 0 := by
  rw [det_flatFDeriv_causalFinMap_eq_prod hF hDF, ← det_fderiv_causalFinMap_eq_prod hF hDF]
  exact det_fderiv_ne_zero_of_invLipschitz hDF hmu fun y' ↦ hinv y y'

/-- Every instantaneous block derivative `instBlockDeriv DF t` of a `μ`-inverse Lipschitz causal
finite-horizon map with `0 < μ` has nonzero determinant. -/
theorem det_instBlockDeriv_ne_zero {T m : ℕ}
    {F : (Fin (T + 1) → EuclideanSpace ℝ (Fin m)) →
      (Fin (T + 1) → EuclideanSpace ℝ (Fin m))}
    {DF : (Fin (T + 1) → EuclideanSpace ℝ (Fin m)) →L[ℝ]
      (Fin (T + 1) → EuclideanSpace ℝ (Fin m))}
    {y : Fin (T + 1) → EuclideanSpace ℝ (Fin m)} {μ : ℝ}
    (hF : IsCausalFinMap F) (hDF : HasFDerivAt F DF y) (hmu : 0 < μ)
    (hinv : ∀ y y', μ * ‖y' - y‖ ≤ ‖F y' - F y‖) (t : Fin (T + 1)) :
    (instBlockDeriv DF t : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).det ≠ 0 := by
  have hprod :
      (∏ s : Fin (T + 1),
        (instBlockDeriv DF s :
          EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).det) ≠ 0 := by
    rw [← det_fderiv_causalFinMap_eq_prod hF hDF]
    exact det_fderiv_ne_zero_of_invLipschitz hDF hmu fun y' ↦ hinv y y'
  exact Finset.prod_ne_zero_iff.mp hprod t (Finset.mem_univ t)

/-! ### Polyak–Łojasiewicz inequality for quadratic inverse-Lipschitz compositions -/

/-- Chain rule for the quadratic residual objective `x ↦ (1 / 2) * ‖g x‖ ^ 2 + c` on a real
inner product space. -/
theorem hasFDerivAt_half_norm_sq_comp {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g : E → H} {Dg : E →L[ℝ] H} {z : E} {c : ℝ}
    (hg : HasFDerivAt g Dg z) :
    HasFDerivAt (fun x : E ↦ (1 / 2 : ℝ) * ‖g x‖ ^ 2 + c)
      ((innerSL ℝ (g z)).comp Dg) z := by
  have hsq : HasFDerivAt (fun x : E ↦ (1 / 2 : ℝ) * ‖g x‖ ^ 2 + c)
      ((1 / 2 : ℝ) • ((2 : ℕ) • (innerSL ℝ (g z)).comp Dg)) z :=
    (hg.norm_sq.const_mul (1 / 2 : ℝ)).add_const c
  have hsmul : (1 / 2 : ℝ) • ((2 : ℕ) • (innerSL ℝ (g z)).comp Dg) =
      (innerSL ℝ (g z)).comp Dg := by
    rw [← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul]
    norm_num
  rwa [hsmul] at hsq

/-- Exact Polyak–Łojasiewicz inequality on a real inner product space when the Fréchet derivative
`Dg` is surjective and satisfies the coercivity bound `∀ v, μ * ‖v‖ ≤ ‖Dg v‖` with `0 < μ`. -/
theorem polyakLojasiewicz_half_norm_sq_of_surjective {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g : H → H} {Dg : H →L[ℝ] H} {z : H} {μ c : ℝ}
    (hmu : 0 < μ) (hsurj : Function.Surjective Dg)
    (hDg : ∀ v : H, μ * ‖v‖ ≤ ‖Dg v‖) :
    μ ^ 2 * (((1 / 2 : ℝ) * ‖g z‖ ^ 2 + c) - c) ≤
      (1 / 2 : ℝ) * ‖(innerSL ℝ (g z)).comp Dg‖ ^ 2 := by
  have hsub : ((1 / 2 : ℝ) * ‖g z‖ ^ 2 + c) - c = (1 / 2 : ℝ) * ‖g z‖ ^ 2 := by ring
  rw [hsub]
  by_cases hz : g z = 0
  · simp [hz]
  · have hz_pos : 0 < ‖g z‖ := norm_pos_iff.mpr hz
    obtain ⟨h, hh⟩ := hsurj (g z)
    have hnorm_h : μ * ‖h‖ ≤ ‖g z‖ := by
      simpa [hh] using hDg h
    have hinner : ‖g z‖ ^ 2 ≤ ‖(innerSL ℝ (g z)).comp Dg‖ * ‖h‖ := by
      calc
        ‖g z‖ ^ 2 = inner ℝ (g z) (g z) := (real_inner_self_eq_norm_sq (g z)).symm
        _ = inner ℝ (g z) (Dg h) := by rw [hh]
        _ = ((innerSL ℝ (g z)).comp Dg) h := rfl
        _ ≤ ‖(innerSL ℝ (g z)).comp Dg‖ * ‖h‖ :=
          (le_abs_self (((innerSL ℝ (g z)).comp Dg) h)).trans
            (ContinuousLinearMap.le_opNorm ((innerSL ℝ (g z)).comp Dg) h)
    have hmul : (μ * ‖g z‖) * ‖g z‖ ≤ ‖(innerSL ℝ (g z)).comp Dg‖ * ‖g z‖ := by
      calc
        (μ * ‖g z‖) * ‖g z‖ = μ * ‖g z‖ ^ 2 := by ring
        _ ≤ μ * (‖(innerSL ℝ (g z)).comp Dg‖ * ‖h‖) :=
          mul_le_mul_of_nonneg_left hinner hmu.le
        _ = ‖(innerSL ℝ (g z)).comp Dg‖ * (μ * ‖h‖) := by ring
        _ ≤ ‖(innerSL ℝ (g z)).comp Dg‖ * ‖g z‖ :=
          mul_le_mul_of_nonneg_left hnorm_h (norm_nonneg _)
    have hgrad : μ * ‖g z‖ ≤ ‖(innerSL ℝ (g z)).comp Dg‖ :=
      le_of_mul_le_mul_right hmul hz_pos
    have hsq : (μ * ‖g z‖) ^ 2 ≤ ‖(innerSL ℝ (g z)).comp Dg‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hmu.le (norm_nonneg (g z))) hgrad 2
    nlinarith

/-- Exact Polyak–Łojasiewicz inequality on a finite-dimensional real inner product space from the
derivative coercivity bound `∀ v, μ * ‖v‖ ≤ ‖Dg v‖` with `0 < μ`. -/
theorem polyakLojasiewicz_half_norm_sq_of_fderiv_norm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {g : H → H} {Dg : H →L[ℝ] H} {z : H} {μ c : ℝ}
    (hmu : 0 < μ) (hDg : ∀ v : H, μ * ‖v‖ ≤ ‖Dg v‖) :
    μ ^ 2 * (((1 / 2 : ℝ) * ‖g z‖ ^ 2 + c) - c) ≤
      (1 / 2 : ℝ) * ‖(innerSL ℝ (g z)).comp Dg‖ ^ 2 := by
  have hinj : Function.Injective (Dg : H →ₗ[ℝ] H) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hle := hDg v
    have h0 : ‖Dg v‖ = 0 := by simpa using congr_arg norm hv
    rw [h0] at hle
    have hv_nonpos : ‖v‖ ≤ 0 := le_of_mul_le_mul_left (by simpa using hle) hmu
    exact norm_eq_zero.mp (le_antisymm hv_nonpos (norm_nonneg v))
  have hsurj : Function.Surjective Dg :=
    LinearMap.surjective_of_injective hinj
  exact polyakLojasiewicz_half_norm_sq_of_surjective hmu hsurj hDg

/-- Exact Polyak–Łojasiewicz inequality on a finite-dimensional real inner product space for a
differentiable map `g` satisfying the `μ`-inverse Lipschitz bound `μ * ‖z' - z‖ ≤ ‖g z' - g z‖`
with `0 < μ`. -/
theorem polyakLojasiewicz_half_norm_sq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {g : H → H} {Dg : H →L[ℝ] H} {z : H} {μ c : ℝ}
    (hg : HasFDerivAt g Dg z) (hmu : 0 < μ)
    (hinv : ∀ z' : H, μ * ‖z' - z‖ ≤ ‖g z' - g z‖) :
    μ ^ 2 * (((1 / 2 : ℝ) * ‖g z‖ ^ 2 + c) - c) ≤
      (1 / 2 : ℝ) * ‖(innerSL ℝ (g z)).comp Dg‖ ^ 2 :=
  polyakLojasiewicz_half_norm_sq_of_fderiv_norm hmu (invLipschitz_fderiv_norm_le hg hinv)

/-- Continuous linear functional representing the Fréchet derivative of the finite-horizon
quadratic residual `u ↦ (1 / 2) * ∑ t, ‖G u t‖ ^ 2 + c`. -/
noncomputable def trajHalfNormSqDeriv {T m : ℕ}
    (g : Fin (T + 1) → EuclideanSpace ℝ (Fin m))
    (DG : (Fin (T + 1) → EuclideanSpace ℝ (Fin m)) →L[ℝ]
      (Fin (T + 1) → EuclideanSpace ℝ (Fin m))) :
    (Fin (T + 1) → EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ :=
  ∑ t : Fin (T + 1),
    (innerSL ℝ (g t)).comp
      ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (T + 1) ↦ EuclideanSpace ℝ (Fin m)) t).comp DG)

/-- Pointwise evaluation of `PaperLib.Optimization.trajHalfNormSqDeriv`. -/
@[simp, grind =]
theorem trajHalfNormSqDeriv_apply {T m : ℕ}
    (g : Fin (T + 1) → EuclideanSpace ℝ (Fin m))
    (DG : (Fin (T + 1) → EuclideanSpace ℝ (Fin m)) →L[ℝ]
      (Fin (T + 1) → EuclideanSpace ℝ (Fin m)))
    (v : Fin (T + 1) → EuclideanSpace ℝ (Fin m)) :
    trajHalfNormSqDeriv g DG v = ∑ t : Fin (T + 1), inner ℝ (g t) (DG v t) := by
  simp [trajHalfNormSqDeriv]

/-- Chain rule for the finite-horizon quadratic trajectory objective
`u ↦ (1 / 2) * ∑ t, ‖G u t‖ ^ 2 + c`. -/
theorem hasFDerivAt_trajHalfNormSq {T m : ℕ}
    {G : (Fin (T + 1) → EuclideanSpace ℝ (Fin m)) →
      (Fin (T + 1) → EuclideanSpace ℝ (Fin m))}
    {DG : (Fin (T + 1) → EuclideanSpace ℝ (Fin m)) →L[ℝ]
      (Fin (T + 1) → EuclideanSpace ℝ (Fin m))}
    {u : Fin (T + 1) → EuclideanSpace ℝ (Fin m)} {c : ℝ}
    (hG : HasFDerivAt G DG u) :
    HasFDerivAt
      (fun x : Fin (T + 1) → EuclideanSpace ℝ (Fin m) ↦
        (1 / 2 : ℝ) * (∑ t : Fin (T + 1), ‖G x t‖ ^ 2) + c)
      (trajHalfNormSqDeriv (G u) DG) u := by
  let E := Fin (T + 1) → EuclideanSpace ℝ (Fin m)
  have hterm : ∀ t ∈ (Finset.univ : Finset (Fin (T + 1))),
      HasFDerivAt (fun x : E ↦ ‖G x t‖ ^ 2)
        ((2 : ℕ) • (innerSL ℝ (G u t)).comp
          ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin (T + 1) ↦ EuclideanSpace ℝ (Fin m)) t).comp DG)) u := by
    intro t _
    let proj : E →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (T + 1) ↦ EuclideanSpace ℝ (Fin m)) t
    exact (proj.hasFDerivAt.comp u hG).norm_sq
  have hsum : HasFDerivAt (fun x : E ↦ ∑ t : Fin (T + 1), ‖G x t‖ ^ 2)
      (∑ t : Fin (T + 1), (2 : ℕ) • (innerSL ℝ (G u t)).comp
        ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (T + 1) ↦ EuclideanSpace ℝ (Fin m)) t).comp DG)) u := by
    convert HasFDerivAt.sum hterm using 1
    ext x
    simp
  have hscaled := (hsum.const_mul (1 / 2 : ℝ)).add_const c
  have hderiv_eq :
      (1 / 2 : ℝ) • (∑ t : Fin (T + 1), (2 : ℕ) • (innerSL ℝ (G u t)).comp
        ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (T + 1) ↦ EuclideanSpace ℝ (Fin m)) t).comp DG)) =
        trajHalfNormSqDeriv (G u) DG := by
    ext v
    simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
      smul_eq_mul, trajHalfNormSqDeriv_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  rwa [hderiv_eq] at hscaled

/-- Exact Polyak–Łojasiewicz inequality for the finite-horizon quadratic trajectory objective
`J_T u = (1 / 2) * ∑ t, ‖G u t‖ ^ 2 + c` when `G` is `μ`-inverse Lipschitz (`0 < μ`). -/
theorem polyakLojasiewicz_trajHalfNormSq {T m : ℕ}
    {G : (Fin (T + 1) → EuclideanSpace ℝ (Fin m)) →
      (Fin (T + 1) → EuclideanSpace ℝ (Fin m))}
    {DG : (Fin (T + 1) → EuclideanSpace ℝ (Fin m)) →L[ℝ]
      (Fin (T + 1) → EuclideanSpace ℝ (Fin m))}
    {u : Fin (T + 1) → EuclideanSpace ℝ (Fin m)} {μ c : ℝ}
    (hG : HasFDerivAt G DG u) (hmu : 0 < μ)
    (hinv : ∀ u', μ * ‖u' - u‖ ≤ ‖G u' - G u‖) :
    μ ^ 2 * (((1 / 2 : ℝ) * (∑ t : Fin (T + 1), ‖G u t‖ ^ 2) + c) - c) ≤
      (1 / 2 : ℝ) * ‖trajHalfNormSqDeriv (G u) DG‖ ^ 2 := by
  let E := Fin (T + 1) → EuclideanSpace ℝ (Fin m)
  let S : ℝ := ∑ t : Fin (T + 1), ‖G u t‖ ^ 2
  have hsub : ((1 / 2 : ℝ) * S + c) - c = (1 / 2 : ℝ) * S := by ring
  change μ ^ 2 * (((1 / 2 : ℝ) * S + c) - c) ≤ (1 / 2 : ℝ) * ‖trajHalfNormSqDeriv (G u) DG‖ ^ 2
  rw [hsub]
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hS0 : S = 0
  · simp [hS0]
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
    have hDG : ∀ v : E, μ * ‖v‖ ≤ ‖DG v‖ := invLipschitz_fderiv_norm_le hG hinv
    have hinj : Function.Injective (DG : E →ₗ[ℝ] E) :=
      fderiv_injective_of_invLipschitz hG hmu hinv
    have hsurj : Function.Surjective (DG : E →ₗ[ℝ] E) :=
      LinearMap.surjective_of_injective hinj
    obtain ⟨h, hh⟩ := hsurj (G u)
    have hh' : DG h = G u := hh
    have hnorm_h : μ * ‖h‖ ≤ ‖G u‖ := by
      rw [← hh']
      exact hDG h
    have hderiv_h : trajHalfNormSqDeriv (G u) DG h = S := by
      rw [trajHalfNormSqDeriv_apply]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hh']
      exact real_inner_self_eq_norm_sq (G u t)
    have hle_op : S ≤ ‖trajHalfNormSqDeriv (G u) DG‖ * ‖h‖ := by
      rw [← hderiv_h]
      exact (le_abs_self _).trans (ContinuousLinearMap.le_opNorm (trajHalfNormSqDeriv (G u) DG) h)
    have hnorm_Gu_le_sqrt : ‖G u‖ ≤ Real.sqrt S := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg S)).mpr fun t ↦ ?_
      refine Real.le_sqrt_of_sq_le ?_
      exact Finset.single_le_sum (fun s _ ↦ sq_nonneg ‖G u s‖) (Finset.mem_univ t)
    have hnorm_Gu_sq : ‖G u‖ ^ 2 ≤ S := by
      calc
        ‖G u‖ ^ 2 ≤ (Real.sqrt S) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg (G u)) hnorm_Gu_le_sqrt 2
        _ = S := Real.sq_sqrt hS_nonneg
    have hmul_S : μ * S ≤ ‖trajHalfNormSqDeriv (G u) DG‖ * ‖G u‖ := by
      calc
        μ * S ≤ μ * (‖trajHalfNormSqDeriv (G u) DG‖ * ‖h‖) :=
          mul_le_mul_of_nonneg_left hle_op hmu.le
        _ = ‖trajHalfNormSqDeriv (G u) DG‖ * (μ * ‖h‖) := by ring
        _ ≤ ‖trajHalfNormSqDeriv (G u) DG‖ * ‖G u‖ :=
          mul_le_mul_of_nonneg_left hnorm_h (norm_nonneg _)
    have hsq_S : (μ ^ 2 * S) * S ≤ ‖trajHalfNormSqDeriv (G u) DG‖ ^ 2 * S := by
      calc
        (μ ^ 2 * S) * S = (μ * S) ^ 2 := by ring
        _ ≤ (‖trajHalfNormSqDeriv (G u) DG‖ * ‖G u‖) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hmu.le hS_nonneg) hmul_S 2
        _ = ‖trajHalfNormSqDeriv (G u) DG‖ ^ 2 * ‖G u‖ ^ 2 := by ring
        _ ≤ ‖trajHalfNormSqDeriv (G u) DG‖ ^ 2 * S :=
          mul_le_mul_of_nonneg_left hnorm_Gu_sq (sq_nonneg _)
    have hPL_S : μ ^ 2 * S ≤ ‖trajHalfNormSqDeriv (G u) DG‖ ^ 2 :=
      le_of_mul_le_mul_right hsq_S hS_pos
    linarith

/-- Exact Polyak–Łojasiewicz inequality for the finite-horizon quadratic trajectory objective
`J_T u = (1 / 2) * ∑ t, ‖G u t‖ ^ 2 + c` under the `L²` trajectory inverse-Lipschitz bound
`μ ^ 2 * ∑ t, ‖u' t - u t‖ ^ 2 ≤ ∑ t, ‖G u' t - G u t‖ ^ 2` with `0 < μ`. -/
theorem polyakLojasiewicz_trajHalfNormSq_of_sq_sum_le {T m : ℕ}
    {G : (Fin (T + 1) → EuclideanSpace ℝ (Fin m)) →
      (Fin (T + 1) → EuclideanSpace ℝ (Fin m))}
    {DG : (Fin (T + 1) → EuclideanSpace ℝ (Fin m)) →L[ℝ]
      (Fin (T + 1) → EuclideanSpace ℝ (Fin m))}
    {u : Fin (T + 1) → EuclideanSpace ℝ (Fin m)} {μ c : ℝ}
    (hG : HasFDerivAt G DG u) (hmu : 0 < μ)
    (hinv : ∀ u', μ ^ 2 * (∑ t : Fin (T + 1), ‖u' t - u t‖ ^ 2) ≤
      ∑ t : Fin (T + 1), ‖G u' t - G u t‖ ^ 2) :
    μ ^ 2 * (((1 / 2 : ℝ) * (∑ t : Fin (T + 1), ‖G u t‖ ^ 2) + c) - c) ≤
      (1 / 2 : ℝ) * ‖trajHalfNormSqDeriv (G u) DG‖ ^ 2 := by
  let H := PiLp 2 (fun _ : Fin (T + 1) ↦ EuclideanSpace ℝ (Fin m))
  let e₂ := (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin (T + 1) ↦ EuclideanSpace ℝ (Fin m))).symm
  let G₂ : H → H := fun w ↦ e₂ (G (e₂.symm w))
  let DG₂ : H →L[ℝ] H := e₂.toContinuousLinearMap.comp (DG.comp e₂.symm.toContinuousLinearMap)
  have hG₂ : HasFDerivAt G₂ DG₂ (e₂ u) :=
    e₂.hasFDerivAt.comp (e₂ u) (hG.comp (e₂ u) e₂.symm.hasFDerivAt)
  have hinv₂ : ∀ w' : H, μ * ‖w' - e₂ u‖ ≤ ‖G₂ w' - G₂ (e₂ u)‖ := by
    intro w'
    have hsq : (μ * ‖w' - e₂ u‖) ^ 2 ≤ ‖G₂ w' - G₂ (e₂ u)‖ ^ 2 := by
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact hinv (e₂.symm w')
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
  have hPL₂ := polyakLojasiewicz_half_norm_sq (c := c) hG₂ hmu hinv₂
  have hnorm_G₂ : ‖G₂ (e₂ u)‖ ^ 2 = ∑ t : Fin (T + 1), ‖G u t‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rfl
  have hop_le : ‖(innerSL ℝ (G₂ (e₂ u))).comp DG₂‖ ≤ ‖trajHalfNormSqDeriv (G u) DG‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
    have heq : ((innerSL ℝ (G₂ (e₂ u))).comp DG₂) w = trajHalfNormSqDeriv (G u) DG (e₂.symm w) := by
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, PiLp.inner_apply,
        trajHalfNormSqDeriv_apply]
      rfl
    have hpi_le : ‖e₂.symm w‖ ≤ ‖w‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun t ↦ ?_
      exact PiLp.norm_apply_le w t
    rw [heq]
    calc
      ‖trajHalfNormSqDeriv (G u) DG (e₂.symm w)‖ ≤
          ‖trajHalfNormSqDeriv (G u) DG‖ * ‖e₂.symm w‖ :=
        ContinuousLinearMap.le_opNorm _ (e₂.symm w)
      _ ≤ ‖trajHalfNormSqDeriv (G u) DG‖ * ‖w‖ :=
        mul_le_mul_of_nonneg_left hpi_le (norm_nonneg _)
  have hop_sq :
      ‖(innerSL ℝ (G₂ (e₂ u))).comp DG₂‖ ^ 2 ≤ ‖trajHalfNormSqDeriv (G u) DG‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hop_le 2
  rw [hnorm_G₂] at hPL₂
  linarith

/-! ### Concrete witnesses and sharpness counterexamples -/

/-- Equality witness for the Polyak–Łojasiewicz inequality: for `g x = μ • x` on any real inner
product space, equality holds identically between `(1 / 2) * ‖grad J z‖ ^ 2` and
`μ ^ 2 * (J z - c)`. -/
private theorem pl_half_norm_sq_equality_witness {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (z : H) (μ c : ℝ) :
    HasFDerivAt (fun x : H ↦ μ • x) (μ • ContinuousLinearMap.id ℝ H) z ∧
      (∀ x y : H, |μ| * ‖y - x‖ = ‖μ • y - μ • x‖) ∧
      (1 / 2 : ℝ) * ‖(innerSL ℝ (μ • z)).comp (μ • ContinuousLinearMap.id ℝ H)‖ ^ 2 =
        μ ^ 2 * (((1 / 2 : ℝ) * ‖μ • z‖ ^ 2 + c) - c) := by
  refine ⟨(μ • ContinuousLinearMap.id ℝ H).hasFDerivAt, fun x y ↦ ?_, ?_⟩
  · rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  · have hgrad_eq :
        (innerSL ℝ (μ • z)).comp (μ • ContinuousLinearMap.id ℝ H) =
          innerSL ℝ ((μ ^ 2) • z) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        innerSL_apply_apply]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, sq, mul_assoc]
    rw [hgrad_eq, innerSL_apply_norm, norm_smul, Real.norm_of_nonneg (sq_nonneg μ),
      norm_smul, Real.norm_eq_abs]
    have habs : |μ| ^ 2 = μ ^ 2 := sq_abs μ
    ring_nf
    rw [habs]
    ring

/-- Sharpness counterexample showing that replacing `μ ^ 2` by `μ` in the Polyak–Łojasiewicz
inequality fails: for `g x = (1 / 2) * x` (`μ = 1 / 2`) at `z = 1`,
`(1 / 2) * ‖grad J 1‖ ^ 2 = 1 / 32 < 1 / 16 = (1 / 2) * (J 1 - J 0)`. -/
theorem pl_linear_mu_counterexample (c : ℝ) :
    let g : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
    let Dg : ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let J : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖g x‖ ^ 2 + c
    HasFDerivAt g Dg 1 ∧
      (∀ x y : ℝ, (1 / 2 : ℝ) * ‖y - x‖ ≤ ‖g y - g x‖) ∧
      (1 / 2 : ℝ) * ‖(innerSL ℝ (g 1)).comp Dg‖ ^ 2 = 1 / 32 ∧
      (1 / 2 : ℝ) * (J 1 - J 0) = 1 / 16 ∧
      (1 / 2 : ℝ) * ‖(innerSL ℝ (g 1)).comp Dg‖ ^ 2 < (1 / 2 : ℝ) * (J 1 - J 0) := by
  intro g Dg J
  have hw := pl_half_norm_sq_equality_witness (1 : ℝ) (1 / 2 : ℝ) c
  have hgrad_val : (1 / 2 : ℝ) * ‖(innerSL ℝ (g 1)).comp Dg‖ ^ 2 = 1 / 32 := by
    have heq := hw.2.2
    simp only [g, Dg, smul_eq_mul, mul_one, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      at heq ⊢
    linarith
  have hJ_val : (1 / 2 : ℝ) * (J 1 - J 0) = 1 / 16 := by
    simp [J, g]
    norm_num
  refine ⟨hw.1, fun x y ↦ ?_, hgrad_val, hJ_val, ?_⟩
  · have hnorm := (hw.2.1 x y).le
    simpa [g, smul_eq_mul] using hnorm
  · linarith

/-- Concrete 2-step non-diagonal causal trajectory witness demonstrating nontrivial off-diagonal
coupling, block lower-triangular Jacobian determinant factorization, nonvanishing instantaneous
block determinants, and the finite-horizon Polyak–Łojasiewicz inequality. -/
private theorem causalFinMap_nonDiag_witness :
    let E := Fin 2 → EuclideanSpace ℝ (Fin 1)
    let DF : E →L[ℝ] E :=
      { toFun := fun y t ↦ if t = 0 then y 0 else y 1 + (2 : ℝ) • y 0
        map_add' := fun y₁ y₂ ↦ by
          funext t
          fin_cases t
          · rfl
          · change (y₁ 1 + y₂ 1) + (2 : ℝ) • (y₁ 0 + y₂ 0) =
              (y₁ 1 + (2 : ℝ) • y₁ 0) + (y₂ 1 + (2 : ℝ) • y₂ 0)
            rw [smul_add]
            abel
        map_smul' := fun r y ↦ by
          funext t
          fin_cases t
          · rfl
          · change (r • y 1) + (2 : ℝ) • (r • y 0) = r • (y 1 + (2 : ℝ) • y 0)
            rw [smul_add, smul_comm r (2 : ℝ)]
        cont := by
          refine continuous_pi fun t ↦ ?_
          fin_cases t
          · exact continuous_apply 0
          · exact (continuous_apply 1).add
              ((continuous_const (y := (2 : ℝ))).smul (continuous_apply 0)) }
    IsCausalFinMap DF ∧
      HasFDerivAt DF DF 0 ∧
      DF (Function.update 0 0 (EuclideanSpace.single 0 1)) 1 ≠ 0 ∧
      (∀ y y' : E, (1 / 3 : ℝ) * ‖y' - y‖ ≤ ‖DF y' - DF y‖) ∧
      (DF : E →ₗ[ℝ] E).det = 1 ∧
      (∀ t : Fin 2,
        (instBlockDeriv DF t :
          EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)).det = 1) ∧
      (∀ u : E,
        (1 / 3 : ℝ) ^ 2 * (((1 / 2 : ℝ) * (∑ t : Fin 2, ‖DF u t‖ ^ 2) + 0) - 0) ≤
          (1 / 2 : ℝ) * ‖trajHalfNormSqDeriv (DF u) DF‖ ^ 2) := by
  intro E DF
  have hcausal : IsCausalFinMap DF := by
    intro y y' t hy s hs
    fin_cases t <;> fin_cases s
    · simp [DF, hy 0 le_rfl]
    · exact absurd hs (by decide)
    · simp [DF, hy 0 (by decide)]
    · simp [DF, hy 0 (by decide), hy 1 le_rfl]
  have hDF : HasFDerivAt DF DF 0 := DF.hasFDerivAt
  have hoff : DF (Function.update 0 0 (EuclideanSpace.single 0 1)) 1 ≠ 0 := by
    intro hzero
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) hzero
    simp [DF, EuclideanSpace.single] at h0
  have hinv : ∀ y y' : E, (1 / 3 : ℝ) * ‖y' - y‖ ≤ ‖DF y' - DF y‖ := by
    intro y y'
    have hdiff0 : (DF y' - DF y) 0 = (y' - y) 0 := rfl
    have h0 : ‖(y' - y) 0‖ ≤ ‖DF y' - DF y‖ := by
      rw [← hdiff0]
      exact norm_le_pi_norm (DF y' - DF y) 0
    have hdiff1 : (DF y' - DF y) 1 = (y' - y) 1 + (2 : ℝ) • (y' - y) 0 := by
      change (y' 1 + (2 : ℝ) • y' 0) - (y 1 + (2 : ℝ) • y 0) =
        (y' 1 - y 1) + (2 : ℝ) • (y' 0 - y 0)
      rw [smul_sub]
      abel
    have h1_bound : ‖(y' - y) 1 + (2 : ℝ) • (y' - y) 0‖ ≤ ‖DF y' - DF y‖ := by
      rw [← hdiff1]
      exact norm_le_pi_norm (DF y' - DF y) 1
    have htri : ‖(y' - y) 1‖ ≤
        ‖(y' - y) 1 + (2 : ℝ) • (y' - y) 0‖ + ‖(2 : ℝ) • (y' - y) 0‖ := by
      have h :=
        norm_add_le ((y' - y) 1 + (2 : ℝ) • (y' - y) 0) (-(2 : ℝ) • (y' - y) 0)
      simpa [norm_neg] using h
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
    have h1 : ‖(y' - y) 1‖ ≤ 3 * ‖DF y' - DF y‖ := by linarith
    have hpi : ‖y' - y‖ ≤ 3 * ‖DF y' - DF y‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun t ↦ ?_
      fin_cases t
      · exact h0.trans (by linarith [norm_nonneg (DF y' - DF y)])
      · exact h1
    linarith
  have hblock : ∀ t : Fin 2,
      (instBlockDeriv DF t : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)).det = 1 := by
    intro t
    have hid : instBlockDeriv DF t = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
      ext v i
      fin_cases t <;> simp [DF]
    rw [hid]
    simp
  have hdet : (DF : E →ₗ[ℝ] E).det = 1 := by
    rw [det_fderiv_causalFinMap_eq_prod hcausal hDF]
    simp [hblock]
  have hpl : ∀ u : E,
      (1 / 3 : ℝ) ^ 2 * (((1 / 2 : ℝ) * (∑ t : Fin 2, ‖DF u t‖ ^ 2) + 0) - 0) ≤
        (1 / 2 : ℝ) * ‖trajHalfNormSqDeriv (DF u) DF‖ ^ 2 := by
    intro u
    exact polyakLojasiewicz_trajHalfNormSq DF.hasFDerivAt (by norm_num) fun u' ↦ hinv u u'
  exact ⟨hcausal, hDF, hoff, hinv, hdet, hblock, hpl⟩

end PaperLib.Optimization
