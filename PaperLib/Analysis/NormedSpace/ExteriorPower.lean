module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.Analysis.Normed.Module.DoubleDual

import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.InnerProductSpace.Gram.Fischer

/-!
# Banach and Hilbert Exterior Powers

This module constructs exterior power infrastructure for general real normed spaces (without
finite-dimensionality, separability, or reflexivity) and for arbitrary-dimensional real inner
product and Hilbert spaces.

1. **Continuous alternating forms and `NormedSpace.ExteriorBanachPower`**:
   Mathlib's `ContinuousAlternatingMap.instCompleteSpace` already provides completeness of
   `(StrongDual ℝ X) [⋀^Fin k]→L[ℝ] ℝ` with zero typeclass diamonds. For any real normed space `X`
   we define `ContinuousAlternatingMap.wedgeDual (x : Fin k → X)` sending
   `f : Fin k → StrongDual ℝ X` to `(Matrix.of fun i j ↦ f i (x j)).det`, bundle its continuous
   alternating dependence on `x` as `ContinuousAlternatingMap.wedgeDualMap`, and define the Banach
   exterior power `NormedSpace.ExteriorBanachPower X k` as the topological closure of the linear
   span of `Set.range ContinuousAlternatingMap.wedgeDual`. We prove:
   * `ContinuousAlternatingMap.wedgeDual_eq_zero_iff_not_linearIndependent`: for any real normed
     space `X` (arbitrary dimension, no separability or reflexivity), `wedgeDual x = 0` iff
     `¬ LinearIndependent ℝ x`.
   * `ContinuousAlternatingMap.wedgeDualBasis`,
     `NormedSpace.exteriorBanachPower_eq_top_of_finiteDimensional`, and
     `NormedSpace.finrank_exteriorBanachPower`: when `X` is finite-dimensional with basis `b`, the
     forms `wedgeDual (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s)` form a basis of
     `(StrongDual ℝ X) [⋀^Fin k]→L[ℝ] ℝ`, so `ExteriorBanachPower X k = ⊤` with dimension
     `(Module.finrank ℝ X).choose k`.

2. **Arbitrary-dimension Hilbert exterior power (`InnerProductSpace.HilbertExteriorPower`)**:
   Mathlib equips `⋀[ℝ]^k H` with an inner product only under `[FiniteDimensional ℝ H]`.
   To cover arbitrary (including infinite-dimensional) real inner product spaces without any
   typeclass diamond, we wrap `⋀[ℝ]^k H` in `InnerProductSpace.PreHilbertExterior H k`, prove
   positivity and definiteness of the Gram inner product by finite-dimensional subspace reduction,
   and define `InnerProductSpace.HilbertExteriorPower H k` as `UniformSpace.Completion` of
   `PreHilbertExterior H k`. We define `InnerProductSpace.hilbertWedge`, establish its Gram
   inner product formula, linear-independence characterization, density, functoriality under
   linear isometries, the generalized Hadamard--Fischer inequalities
   (`Matrix.det_gram_sumElim_le`, `Matrix.det_gram_append_le`, `Matrix.det_gram_le_succAbove`,
   `InnerProductSpace.norm_hilbertWedge_le_split`,
   `InnerProductSpace.norm_hilbertWedge_le_succAbove`), and the exact norm coincidence
   `‖ContinuousAlternatingMap.wedgeDual x‖ = ‖InnerProductSpace.hilbertWedge x‖` on any real
   inner product space.

## Main declarations

* `ContinuousAlternatingMap.wedgeDual`, `ContinuousAlternatingMap.wedgeDual_apply`,
  `ContinuousAlternatingMap.wedgeDualMap`,
  `ContinuousAlternatingMap.wedgeDual_eq_zero_iff_not_linearIndependent`,
  `ContinuousAlternatingMap.wedgeDualBasis`
* `NormedSpace.ExteriorBanachPower`,
  `NormedSpace.exteriorBanachPower_eq_top_of_finiteDimensional`,
  `NormedSpace.finrank_exteriorBanachPower`, `NormedSpace.finrank_exteriorBanachPower_of_basis`
* `InnerProductSpace.PreHilbertExterior`, `InnerProductSpace.HilbertExteriorPower`,
  `InnerProductSpace.hilbertWedge`, `InnerProductSpace.hilbertWedgeAlternating`,
  `InnerProductSpace.hilbertWedgeContinuousAlternating`,
  `InnerProductSpace.inner_hilbertWedge_hilbertWedge`, `InnerProductSpace.norm_hilbertWedge_sq`,
  `InnerProductSpace.norm_hilbertWedge_eq_zero_iff`, `InnerProductSpace.hilbertExteriorPowerMap`
* `Matrix.det_gram_sumElim_le`, `Matrix.det_gram_append_le`, `Matrix.det_gram_le_succAbove`,
  `InnerProductSpace.norm_hilbertWedge_le_split`,
  `InnerProductSpace.norm_hilbertWedge_le_succAbove`,
  `InnerProductSpace.norm_hilbertWedge_le_prod_norm`,
  `InnerProductSpace.norm_wedgeDual_eq_norm_hilbertWedge`
-/

public section

open scoped RealInnerProductSpace

/-! ### Dual wedge alternating forms and `NormedSpace.ExteriorBanachPower` -/

namespace ContinuousAlternatingMap

section WedgeDual

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}

private lemma matrix_of_updateRow_eval [DecidableEq (Fin k)] (x : Fin k → X)
    (f : Fin k → StrongDual ℝ X) (r : Fin k) (g : StrongDual ℝ X) :
    Matrix.of (fun i j ↦ Function.update f r g i (x j)) =
      (Matrix.of fun i j ↦ f i (x j)).updateRow r (fun j ↦ g (x j)) := by
  ext i j
  by_cases hi : i = r
  · subst hi; simp
  · simp [hi]

private lemma matrix_of_updateCol_eval [DecidableEq (Fin k)] (x : Fin k → X)
    (f : Fin k → StrongDual ℝ X) (r : Fin k) (v : X) :
    Matrix.of (fun i j ↦ f i (Function.update x r v j)) =
      (Matrix.of fun i j ↦ f i (x j)).updateCol r (fun i ↦ f i v) := by
  ext i j
  by_cases hj : j = r
  · subst hj; simp
  · simp [hj]

private noncomputable def wedgeDualAlt (x : Fin k → X) : (StrongDual ℝ X) [⋀^Fin k]→ₗ[ℝ] ℝ where
  toFun f := (Matrix.of fun i j ↦ f i (x j)).det
  map_update_add' f r a b := by
    convert Matrix.det_updateRow_add (Matrix.of fun i j ↦ f i (x j)) r (fun j ↦ a (x j))
      (fun j ↦ b (x j)) using 1
    · congr 1
      exact matrix_of_updateRow_eval x f r (a + b)
    · congr 1 <;> congr 1
      · exact matrix_of_updateRow_eval x f r a
      · exact matrix_of_updateRow_eval x f r b
  map_update_smul' f r c a := by
    convert Matrix.det_updateRow_smul (Matrix.of fun i j ↦ f i (x j)) r c (fun j ↦ a (x j)) using 1
    · congr 1
      exact matrix_of_updateRow_eval x f r (c • a)
    · rw [smul_eq_mul]
      congr 2
      exact matrix_of_updateRow_eval x f r a
  map_eq_zero_of_eq' f i j hij hne :=
    Matrix.det_zero_of_row_eq hne (funext fun c ↦ by simp [hij])

private lemma norm_wedgeDualAlt_le (x : Fin k → X) (f : Fin k → StrongDual ℝ X) :
    ‖wedgeDualAlt x f‖ ≤ ((Nat.factorial k : ℝ) * ∏ i, ‖x i‖) * ∏ i, ‖f i‖ := by
  simp only [wedgeDualAlt, AlternatingMap.coe_mk, MultilinearMap.coe_mk, Real.norm_eq_abs,
    Matrix.det_apply]
  calc
    |∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i, f (σ i) (x i)|
      ≤ ∑ σ : Equiv.Perm (Fin k), |Equiv.Perm.sign σ • ∏ i, f (σ i) (x i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm (Fin k), ∏ i, |f (σ i) (x i)| := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Units.smul_def, zsmul_eq_mul, abs_mul, Finset.abs_prod]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    _ ≤ ∑ σ : Equiv.Perm (Fin k), ∏ i, ‖f (σ i)‖ * ‖x i‖ := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        gcongr with i
        simpa [Real.norm_eq_abs] using (f (σ i)).le_opNorm (x i)
    _ = ∑ _σ : Equiv.Perm (Fin k), (∏ i, ‖x i‖) * ∏ i, ‖f i‖ := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Finset.prod_mul_distrib, mul_comm (∏ i, ‖f (σ i)‖)]
        congr 1
        exact Equiv.prod_comp σ (fun i ↦ ‖f i‖)
    _ = ((Nat.factorial k : ℝ) * ∏ i, ‖x i‖) * ∏ i, ‖f i‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, mul_assoc]

/-- The continuous alternating `k`-form on `StrongDual ℝ X` induced by a `k`-tuple `x : Fin k → X`,
acting by `f ↦ det (f i (x j))`. -/
noncomputable def wedgeDual (x : Fin k → X) : (StrongDual ℝ X) [⋀^Fin k]→L[ℝ] ℝ :=
  (wedgeDualAlt x).mkContinuous ((Nat.factorial k : ℝ) * ∏ i, ‖x i‖) (norm_wedgeDualAlt_le x)

/-- Defining formula for `ContinuousAlternatingMap.wedgeDual`. -/
theorem wedgeDual_def (x : Fin k → X) (f : Fin k → StrongDual ℝ X) :
    wedgeDual x f = (Matrix.of fun i j ↦ f i (x j)).det := by
  rfl

/-- Evaluation of `ContinuousAlternatingMap.wedgeDual x` on a tuple of continuous linear
functionals `f`. -/
@[simp, grind =]
theorem wedgeDual_apply (x : Fin k → X) (f : Fin k → StrongDual ℝ X) :
    wedgeDual x f = (Matrix.of fun i j ↦ f i (x j)).det := by
  rfl

/-- Operator norm bound `‖wedgeDual x‖ ≤ k! * ∏ i, ‖x i‖`. -/
theorem norm_wedgeDual_le (x : Fin k → X) :
    ‖wedgeDual x‖ ≤ (Nat.factorial k : ℝ) * ∏ i, ‖x i‖ :=
  (wedgeDualAlt x).mkContinuous_norm_le (by positivity) (norm_wedgeDualAlt_le x)

variable (X k) in
private noncomputable def wedgeDualMapAlt :
    X [⋀^Fin k]→ₗ[ℝ] ((StrongDual ℝ X) [⋀^Fin k]→L[ℝ] ℝ) where
  toFun := wedgeDual
  map_update_add' x r a b := by
    ext f
    simp only [wedgeDual_apply, add_apply]
    convert Matrix.det_updateCol_add (Matrix.of fun i j ↦ f i (x j)) r (fun i ↦ f i a)
      (fun i ↦ f i b) using 1
    · congr 1
      rw [matrix_of_updateCol_eval]
      congr 1
      ext i
      exact map_add (f i) a b
    · congr 1 <;> congr 1
      · exact matrix_of_updateCol_eval x f r a
      · exact matrix_of_updateCol_eval x f r b
  map_update_smul' x r c a := by
    ext f
    simp only [wedgeDual_apply, smul_apply, smul_eq_mul]
    convert Matrix.det_updateCol_smul (Matrix.of fun i j ↦ f i (x j)) r c (fun i ↦ f i a) using 1
    · congr 1
      rw [matrix_of_updateCol_eval]
      congr 1
      ext i
      exact map_smul (f i) c a
    · congr 2
      exact matrix_of_updateCol_eval x f r a
  map_eq_zero_of_eq' x i j hij hne := by
    ext f
    simp only [wedgeDual_apply, coe_zero, Pi.zero_apply]
    exact Matrix.det_zero_of_column_eq hne fun r ↦ by simp [hij]

variable (X k) in
/-- The continuous alternating map sending `x : Fin k → X` to `ContinuousAlternatingMap.wedgeDual x`
in `(StrongDual ℝ X) [⋀^Fin k]→L[ℝ] ℝ`. -/
noncomputable def wedgeDualMap : X [⋀^Fin k]→L[ℝ] ((StrongDual ℝ X) [⋀^Fin k]→L[ℝ] ℝ) :=
  (wedgeDualMapAlt X k).mkContinuous (Nat.factorial k : ℝ) norm_wedgeDual_le

/-- Defining formula for `ContinuousAlternatingMap.wedgeDualMap`. -/
theorem wedgeDualMap_def (x : Fin k → X) : wedgeDualMap X k x = wedgeDual x := by
  rfl

/-- Evaluation of `ContinuousAlternatingMap.wedgeDualMap X k` at `x : Fin k → X`. -/
@[simp, grind =]
theorem wedgeDualMap_apply (x : Fin k → X) : wedgeDualMap X k x = wedgeDual x := by
  rfl

/-- Operator norm bound for `ContinuousAlternatingMap.wedgeDualMap X k`. -/
theorem norm_wedgeDualMap_le : ‖wedgeDualMap X k‖ ≤ (Nat.factorial k : ℝ) :=
  (wedgeDualMapAlt X k).mkContinuous_norm_le (by positivity) norm_wedgeDual_le

/-- Additivity of `ContinuousAlternatingMap.wedgeDual` in the `r`-th vector slot. -/
theorem wedgeDual_update_add (x : Fin k → X) (r : Fin k) (a b : X) :
    wedgeDual (Function.update x r (a + b)) =
      wedgeDual (Function.update x r a) + wedgeDual (Function.update x r b) :=
  (wedgeDualMap X k).map_update_add x r a b

/-- Scalar homogeneity of `ContinuousAlternatingMap.wedgeDual` in the `r`-th vector slot. -/
theorem wedgeDual_update_smul (x : Fin k → X) (r : Fin k) (c : ℝ) (a : X) :
    wedgeDual (Function.update x r (c • a)) = c • wedgeDual (Function.update x r a) :=
  (wedgeDualMap X k).map_update_smul x r c a

/-- Alternating vanishing of `ContinuousAlternatingMap.wedgeDual` when two input vectors
coincide. -/
theorem wedgeDual_eq_zero_of_eq (x : Fin k → X) {i j : Fin k} (hij : x i = x j) (hne : i ≠ j) :
    wedgeDual x = 0 :=
  (wedgeDualMap X k).map_eq_zero_of_eq x hij hne

/-- Permutation sign covariance of `ContinuousAlternatingMap.wedgeDual`. -/
theorem wedgeDual_perm (x : Fin k → X) (σ : Equiv.Perm (Fin k)) :
    wedgeDual (x ∘ σ) = Equiv.Perm.sign σ • wedgeDual x :=
  (wedgeDualMap X k).toAlternatingMap.map_perm x σ

/-- Pullback of `ContinuousAlternatingMap.wedgeDual` under a continuous linear map
`T : X →L[ℝ] Y`. -/
theorem wedgeDual_compContinuousLinearMap {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) (x : Fin k → X) (g : Fin k → StrongDual ℝ Y) :
    wedgeDual (T ∘ x) g = wedgeDual x (fun i ↦ (g i).comp T) := by
  simp [wedgeDual_apply]

end WedgeDual

section LinearIndependenceCriterion

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}

/-- **Linear independence criterion for dual wedge forms (arbitrary normed spaces)**:
for any real normed space `X` (without separability, reflexivity, or finite dimensionality),
`wedgeDual x = 0` if and only if `x : Fin k → X` is linearly dependent over `ℝ`. -/
theorem wedgeDual_eq_zero_iff_not_linearIndependent (x : Fin k → X) :
    wedgeDual x = 0 ↔ ¬ LinearIndependent ℝ x := by
  constructor
  · intro hzero hli
    let S : Submodule ℝ X := Submodule.span ℝ (Set.range x)
    let b : Module.Basis (Fin k) ℝ S := Module.Basis.span hli
    have hfin : FiniteDimensional ℝ S := Module.Finite.of_basis b
    let g₀ : Fin k → StrongDual ℝ S := fun i ↦ LinearMap.toContinuousLinearMap (b.coord i)
    have hex : ∀ i : Fin k, ∃ f : StrongDual ℝ X, ∀ y : S, f y = g₀ i y := fun i ↦ by
      obtain ⟨f, hf, _⟩ := exists_extension_norm_eq S (g₀ i)
      exact ⟨f, hf⟩
    choose f hf using hex
    have h1 : wedgeDual x f = 1 := by
      rw [wedgeDual_apply]
      have hmat : Matrix.of (fun i j ↦ f i (x j)) = 1 := by
        ext i j
        have hxj : (b j : X) = x j := congrArg Subtype.val (Module.Basis.span_apply hli j)
        rw [Matrix.of_apply, ← hxj, hf i (b j)]
        simp only [g₀, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply,
          Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
        by_cases hij : i = j <;> simp [hij, Ne.symm]
      rw [hmat, Matrix.det_one]
    rw [hzero, coe_zero, Pi.zero_apply] at h1
    exact zero_ne_one h1
  · intro hdep
    ext f
    rw [coe_zero, Pi.zero_apply]
    let L : X [⋀^Fin k]→ₗ[ℝ] ℝ :=
      (apply ℝ (StrongDual ℝ X) ℝ f).toLinearMap.compAlternatingMap
        (wedgeDualMap X k).toAlternatingMap
    exact L.map_linearDependent x hdep

/-- Positive form of `ContinuousAlternatingMap.wedgeDual_eq_zero_iff_not_linearIndependent`:
`wedgeDual x ≠ 0` if and only if `x` is linearly independent over `ℝ`. -/
theorem wedgeDual_ne_zero_iff_linearIndependent (x : Fin k → X) :
    wedgeDual x ≠ 0 ↔ LinearIndependent ℝ x :=
  (wedgeDual_eq_zero_iff_not_linearIndependent x).not.trans not_not

end LinearIndependenceCriterion

section FiniteDimensionalBasis

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private noncomputable def dualContBasis {ι : Type*} [Finite ι] (b : Module.Basis ι ℝ X) :
    Module.Basis ι ℝ (StrongDual ℝ X) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : FiniteDimensional ℝ X := b.finiteDimensional_of_finite
  exact b.dualBasis.map LinearMap.toContinuousLinearMap

private lemma dualContBasis_apply {ι : Type*} [Finite ι] (b : Module.Basis ι ℝ X) (i : ι)
    (x : X) : dualContBasis b i x = b.coord i x := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : FiniteDimensional ℝ X := b.finiteDimensional_of_finite
  simp [dualContBasis]

private lemma wedgeDual_basis_eval_ite {ι : Type*} [Finite ι] [LinearOrder ι]
    (b : Module.Basis ι ℝ X) (k : ℕ) (t s : Set.powersetCard ι k) :
    wedgeDual (b ∘ Set.powersetCard.ofFinEmbEquiv.symm t)
      (fun r ↦ dualContBasis b (Set.powersetCard.ofFinEmbEquiv.symm s r)) =
      if t = s then 1 else 0 := by
  rw [wedgeDual_apply]
  split_ifs with hts
  · subst hts
    have hm : Matrix.of (fun i j ↦
        dualContBasis b (Set.powersetCard.ofFinEmbEquiv.symm t i)
          ((b ∘ Set.powersetCard.ofFinEmbEquiv.symm t) j)) = 1 := by
      ext i j
      simp only [Matrix.of_apply, Function.comp_apply, dualContBasis_apply,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
      by_cases hij : i = j
      · simp [hij]
      · have hne : Set.powersetCard.ofFinEmbEquiv.symm t j ≠
            Set.powersetCard.ofFinEmbEquiv.symm t i :=
          (Set.powersetCard.ofFinEmbEquiv.symm t).injective.ne (Ne.symm hij)
        simp [hij, hne]
    rw [hm, Matrix.det_one]
  · obtain ⟨p, hpt, hps⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne t s).mp hts
    obtain ⟨j, rfl⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t p).mpr hpt
    refine Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ ?_
    simp only [Matrix.of_apply, Function.comp_apply, dualContBasis_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self]
    refine Finsupp.single_eq_of_ne ?_
    intro heq
    apply hps
    rw [← heq, Set.powersetCard.ofFinEmbEquiv_symm_apply]
    exact Finset.orderEmbOfFin_mem s.val s.prop i

/-- Linear independence of the dual wedge forms associated with `k`-element subsets of a finite
linearly ordered basis of `X`. -/
theorem linearIndependent_wedgeDual_powersetCard {ι : Type*} [Finite ι] [LinearOrder ι]
    (b : Module.Basis ι ℝ X) (k : ℕ) :
    LinearIndependent ℝ (fun s : Set.powersetCard ι k ↦
      wedgeDual (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  refine Fintype.linearIndependent_iff.mpr fun c hc s ↦ ?_
  let f : Fin k → StrongDual ℝ X :=
    fun r ↦ dualContBasis b (Set.powersetCard.ofFinEmbEquiv.symm s r)
  have heval := congrArg (fun ω : (StrongDual ℝ X) [⋀^Fin k]→L[ℝ] ℝ ↦ ω f) hc
  simp only [sum_apply, smul_apply, coe_zero, Pi.zero_apply, smul_eq_mul, f,
    wedgeDual_basis_eval_ite] at heval
  simpa using heval

/-- Spanning property of the dual wedge forms associated with `k`-element subsets of a finite
linearly ordered basis of `X`. -/
theorem span_wedgeDual_powersetCard_eq_top {ι : Type*} [Finite ι] [LinearOrder ι]
    (b : Module.Basis ι ℝ X) (k : ℕ) :
    Submodule.span ℝ (Set.range fun s : Set.powersetCard ι k ↦
      wedgeDual (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s)) = ⊤ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [eq_top_iff]
  intro Φ _
  let f : Set.powersetCard ι k → Fin k → StrongDual ℝ X :=
    fun s r ↦ dualContBasis b (Set.powersetCard.ofFinEmbEquiv.symm s r)
  let Ψ : (StrongDual ℝ X) [⋀^Fin k]→L[ℝ] ℝ :=
    ∑ s : Set.powersetCard ι k,
      Φ (f s) • wedgeDual (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s)
  have hdecomp : Φ = Ψ := by
    apply toAlternatingMap_injective
    refine (dualContBasis b).ext_alternating fun v hv ↦ ?_
    let S : Finset ι := Finset.image v Finset.univ
    have hS : S.card = k :=
      (Finset.card_image_of_injective Finset.univ hv).trans (Finset.card_fin k)
    let t : Set.powersetCard ι k := ⟨S, hS⟩
    let σ : Equiv.Perm (Fin k) :=
      (Finset.orderIsoOfFin S hS).toEquiv.trans
        ((Set.equivOfEq Fintype.coe_image_univ).trans (Equiv.ofInjective v hv).symm)
    have hcomp : v ∘ σ = Set.powersetCard.ofFinEmbEquiv.symm t := by
      ext i
      simp only [Function.comp_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply, σ,
        Equiv.trans_apply, Equiv.apply_ofInjective_symm]
      rfl
    have hv_eq : (fun i ↦ dualContBasis b (v i)) = f t ∘ σ.symm := by
      ext i x
      simp only [Function.comp_apply, f, ← hcomp]
      rw [Equiv.apply_symm_apply]
    have hΨt : Ψ (f t) = Φ (f t) := by
      simp only [Ψ, sum_apply, smul_apply, smul_eq_mul, f, wedgeDual_basis_eval_ite, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hv_eq, AlternatingMap.map_perm, AlternatingMap.map_perm, coe_toAlternatingMap,
      coe_toAlternatingMap, hΨt]
  rw [hdecomp]
  exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

/-- Given a finite linearly ordered basis `b : Module.Basis ι ℝ X`, the dual wedge forms
`wedgeDual (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s)` form a basis of
`(StrongDual ℝ X) [⋀^Fin k]→L[ℝ] ℝ`. -/
noncomputable def wedgeDualBasis {ι : Type*} [Finite ι] [LinearOrder ι]
    (b : Module.Basis ι ℝ X) (k : ℕ) :
    Module.Basis (Set.powersetCard ι k) ℝ ((StrongDual ℝ X) [⋀^Fin k]→L[ℝ] ℝ) :=
  Module.Basis.mk (linearIndependent_wedgeDual_powersetCard b k)
    (span_wedgeDual_powersetCard_eq_top b k).ge

/-- Basis evaluation formula for `ContinuousAlternatingMap.wedgeDualBasis`. -/
@[simp, grind =]
theorem wedgeDualBasis_apply {ι : Type*} [Finite ι] [LinearOrder ι]
    (b : Module.Basis ι ℝ X) (k : ℕ) (s : Set.powersetCard ι k) :
    wedgeDualBasis b k s = wedgeDual (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s) := by
  rw [wedgeDualBasis, Module.Basis.coe_mk]

/-- On a finite-dimensional real normed space `X`, the linear span of all `wedgeDual x` equals
the full space `(StrongDual ℝ X) [⋀^Fin k]→L[ℝ] ℝ`. -/
theorem span_wedgeDual_eq_top_of_finiteDimensional [FiniteDimensional ℝ X] (k : ℕ) :
    Submodule.span ℝ (Set.range (wedgeDual (X := X) (k := k))) = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← span_wedgeDual_powersetCard_eq_top (Module.finBasis ℝ X) k, Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  exact Submodule.subset_span ⟨_, rfl⟩

end FiniteDimensionalBasis

end ContinuousAlternatingMap

namespace NormedSpace

open ContinuousAlternatingMap

section ExteriorBanachPower

/-- The `k`-th Banach exterior power of a real normed space `X`, defined as the topological closure
of the linear span of `Set.range ContinuousAlternatingMap.wedgeDual` inside the Banach space
`(StrongDual ℝ X) [⋀^Fin k]→L[ℝ] ℝ`. -/
noncomputable def ExteriorBanachPower (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (k : ℕ) : Submodule ℝ ((StrongDual ℝ X) [⋀^Fin k]→L[ℝ] ℝ) :=
  let : ContinuousAdd ((StrongDual ℝ X) [⋀^Fin k]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.instIsTopologicalAddGroup.toContinuousAdd
  Submodule.topologicalClosure (Submodule.span ℝ (Set.range (wedgeDual (X := X) (k := k))))

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}

variable (X k) in
/-- Defining formula for `NormedSpace.ExteriorBanachPower`. -/
theorem exteriorBanachPower_def :
    ExteriorBanachPower X k =
      let : ContinuousAdd ((StrongDual ℝ X) [⋀^Fin k]→L[ℝ] ℝ) :=
        ContinuousAlternatingMap.instIsTopologicalAddGroup.toContinuousAdd
      Submodule.topologicalClosure
        (Submodule.span ℝ (Set.range (wedgeDual (X := X) (k := k)))) := by
  rfl

variable (X k) in
/-- Carrier equality expressing `ExteriorBanachPower X k` as the topological closure of the span
of `Set.range wedgeDual`. -/
theorem coe_exteriorBanachPower :
    (ExteriorBanachPower X k : Set ((StrongDual ℝ X) [⋀^Fin k]→L[ℝ] ℝ)) =
      closure (Submodule.span ℝ (Set.range (wedgeDual (X := X) (k := k))) :
        Set ((StrongDual ℝ X) [⋀^Fin k]→L[ℝ] ℝ)) := by
  let : ContinuousAdd ((StrongDual ℝ X) [⋀^Fin k]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.instIsTopologicalAddGroup.toContinuousAdd
  rw [exteriorBanachPower_def, Submodule.topologicalClosure_coe]

/-- Membership characterization for `NormedSpace.ExteriorBanachPower`. -/
@[simp, grind =]
theorem mem_exteriorBanachPower_iff {ω : (StrongDual ℝ X) [⋀^Fin k]→L[ℝ] ℝ} :
    ω ∈ ExteriorBanachPower X k ↔
      ω ∈ closure (Submodule.span ℝ (Set.range (wedgeDual (X := X) (k := k))) :
        Set ((StrongDual ℝ X) [⋀^Fin k]→L[ℝ] ℝ)) := by
  rw [← SetLike.mem_coe, coe_exteriorBanachPower]

variable (X k) in
/-- `ExteriorBanachPower X k` is a closed subspace of `(StrongDual ℝ X) [⋀^Fin k]→L[ℝ] ℝ`. -/
theorem isClosed_exteriorBanachPower :
    IsClosed (ExteriorBanachPower X k : Set ((StrongDual ℝ X) [⋀^Fin k]→L[ℝ] ℝ)) := by
  rw [coe_exteriorBanachPower]
  exact isClosed_closure

/-- Every dual wedge form `wedgeDual x` belongs to `ExteriorBanachPower X k`. -/
theorem wedgeDual_mem_exteriorBanachPower (x : Fin k → X) :
    wedgeDual x ∈ ExteriorBanachPower X k := by
  rw [mem_exteriorBanachPower_iff]
  exact subset_closure (SetLike.mem_coe.mpr (Submodule.subset_span ⟨x, rfl⟩))

/-- The linear span of `Set.range wedgeDual` is contained in `ExteriorBanachPower X k`. -/
theorem span_wedgeDual_le_exteriorBanachPower :
    Submodule.span ℝ (Set.range (wedgeDual (X := X) (k := k))) ≤ ExteriorBanachPower X k :=
  Submodule.span_le.mpr fun _ ⟨x, hx⟩ ↦ hx ▸ wedgeDual_mem_exteriorBanachPower x

/-- Minimality of `ExteriorBanachPower X k` among closed submodules containing
`Set.range wedgeDual`. -/
theorem exteriorBanachPower_le_of_isClosed
    {T : Submodule ℝ ((StrongDual ℝ X) [⋀^Fin k]→L[ℝ] ℝ)}
    (hT : Submodule.span ℝ (Set.range (wedgeDual (X := X) (k := k))) ≤ T)
    (hclosed : IsClosed (T : Set ((StrongDual ℝ X) [⋀^Fin k]→L[ℝ] ℝ))) :
    ExteriorBanachPower X k ≤ T := by
  intro ω hω
  rw [mem_exteriorBanachPower_iff] at hω
  exact hclosed.closure_subset_iff.mpr hT hω

variable (X k) in
/-- Normed abelian group structure on `ExteriorBanachPower X k` inherited from the ambient
Banach space `(StrongDual ℝ X) [⋀^Fin k]→L[ℝ] ℝ`. -/
noncomputable instance instNormedAddCommGroupExteriorBanachPower :
    NormedAddCommGroup (ExteriorBanachPower X k) :=
  @Submodule.normedAddCommGroup ℝ ((StrongDual ℝ X) [⋀^Fin k]→L[ℝ] ℝ) _ _ _
    (ExteriorBanachPower X k)

variable (X k) in
/-- Real normed space structure on `ExteriorBanachPower X k`. -/
noncomputable instance instNormedSpaceExteriorBanachPower :
    NormedSpace ℝ (ExteriorBanachPower X k) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (E := (StrongDual ℝ X) [⋀^Fin k]→L[ℝ] ℝ)
    (ExteriorBanachPower X k)

variable (X k) in
/-- Completeness of `ExteriorBanachPower X k` as a closed subspace of the complete space
`(StrongDual ℝ X) [⋀^Fin k]→L[ℝ] ℝ`. -/
noncomputable instance instCompleteSpaceExteriorBanachPower :
    CompleteSpace (ExteriorBanachPower X k) :=
  (isClosed_exteriorBanachPower X k).completeSpace_coe

variable (X) in
/-- In degree `0`, `ExteriorBanachPower X 0` equals `⊤` for every real normed space `X`. -/
theorem exteriorBanachPower_zero_eq_top :
    ExteriorBanachPower X 0 = ⊤ := by
  rw [eq_top_iff]
  intro Φ _
  have hmem : wedgeDual (Fin.elim0 : Fin 0 → X) ∈ ExteriorBanachPower X 0 :=
    wedgeDual_mem_exteriorBanachPower Fin.elim0
  have hΦ : Φ = Φ (Fin.elim0) • wedgeDual (Fin.elim0 : Fin 0 → X) := by
    ext f
    have hf0 : f = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    simp [hf0]
  rw [hΦ]
  exact Submodule.smul_mem _ _ hmem

variable (X k) in
/-- When `X` is finite-dimensional over `ℝ`, `ExteriorBanachPower X k = ⊤`. -/
theorem exteriorBanachPower_eq_top_of_finiteDimensional [FiniteDimensional ℝ X] :
    ExteriorBanachPower X k = ⊤ :=
  eq_top_iff.mpr <|
    (span_wedgeDual_eq_top_of_finiteDimensional (X := X) k).ge.trans
      span_wedgeDual_le_exteriorBanachPower

variable (X k) in
/-- On a finite-dimensional real normed space `X`, `ExteriorBanachPower X k` has dimension
`(Module.finrank ℝ X).choose k`. -/
theorem finrank_exteriorBanachPower [FiniteDimensional ℝ X] :
    Module.finrank ℝ (ExteriorBanachPower X k) = (Module.finrank ℝ X).choose k := by
  rw [exteriorBanachPower_eq_top_of_finiteDimensional X k, finrank_top]
  let B := wedgeDualBasis (Module.finBasis ℝ X) k
  rw [Module.finrank_eq_card_basis B, Fintype.card_eq_nat_card, Set.powersetCard.card,
    Nat.card_fin]

/-- Basis-indexed dimension formula: given `b : Module.Basis (Fin m) ℝ X`,
`Module.finrank ℝ (ExteriorBanachPower X k) = m.choose k`. -/
theorem finrank_exteriorBanachPower_of_basis {m : ℕ} (b : Module.Basis (Fin m) ℝ X) (k : ℕ) :
    Module.finrank ℝ (ExteriorBanachPower X k) = m.choose k := by
  have : FiniteDimensional ℝ X := b.finiteDimensional_of_finite
  rw [finrank_exteriorBanachPower, Module.finrank_eq_card_basis b, Fintype.card_fin]

end ExteriorBanachPower

end NormedSpace

/-! ### Gram Determinant Splitting and Single-Vector Deletion Bounds -/

namespace Matrix

section GramFischer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma det_gram_comp_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (w : κ → H) (e : ι ≃ κ) :
    (gram ℝ (w ∘ e)).det = (gram ℝ w).det :=
  det_submatrix_equiv_self e (gram ℝ w)

private lemma det_gram_sumElim_empty {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → H) :
    (gram ℝ (Sum.elim (Empty.elim : Empty → H) w)).det = (gram ℝ w).det := by
  have hc : Sum.elim (Empty.elim : Empty → H) w = w ∘ Equiv.emptySum Empty ι := by
    ext (x | x)
    · exact Empty.elim x
    · rfl
  rw [hc, det_gram_comp_equiv]

private noncomputable def succAboveSumEquiv (n : ℕ) (i : Fin (n + 1)) :
    Fin n ⊕ Fin 1 ≃ Fin (n + 1) :=
  Equiv.ofBijective
    (Sum.elim i.succAbove (fun _ ↦ i))
    ⟨by
      rintro (a | a) (b | b) h
      · exact congrArg Sum.inl (i.succAbove_right_injective h)
      · exact absurd h (i.succAbove_ne a)
      · exact absurd h.symm (i.succAbove_ne b)
      · exact congrArg Sum.inr (Subsingleton.elim a b),
    by
      intro m
      rcases eq_or_ne m i with rfl | hm
      · exact ⟨Sum.inr 0, rfl⟩
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hm
        exact ⟨Sum.inl j, hj⟩⟩

/-- **Hadamard--Fischer splitting inequality for Gram determinants**: for any two finite families
`u : ι → H` and `v : κ → H` in an arbitrary real inner product space `H`,
`(gram ℝ (Sum.elim u v)).det ≤ (gram ℝ u).det * (gram ℝ v).det`. -/
theorem det_gram_sumElim_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (u : ι → H) (v : κ → H) :
    (gram ℝ (Sum.elim u v)).det ≤ (gram ℝ u).det * (gram ℝ v).det := by
  have h := det_gram_mul_det_gram_sumElim_le (𝕜 := ℝ) (Empty.elim : Empty → H) u v
  simpa only [det_isEmpty, one_mul, det_gram_sumElim_empty] using h

/-- **Hadamard--Fischer splitting inequality for `Fin.append`**:
`(gram ℝ (Fin.append u v)).det ≤ (gram ℝ u).det * (gram ℝ v).det`. -/
theorem det_gram_append_le {p q : ℕ} (u : Fin p → H) (v : Fin q → H) :
    (gram ℝ (Fin.append u v)).det ≤ (gram ℝ u).det * (gram ℝ v).det := by
  have hc : Sum.elim u v = Fin.append u v ∘ finSumFinEquiv := by
    ext (i | j) <;> simp
  rw [← det_gram_comp_equiv (Fin.append u v) finSumFinEquiv, ← hc]
  exact det_gram_sumElim_le u v

/-- **Single-vector Gram determinant bound**: for any `x : Fin (n + 1) → H` and `i : Fin (n + 1)`,
`(gram ℝ x).det ≤ (gram ℝ (x ∘ i.succAbove)).det * ‖x i‖ ^ 2`. -/
theorem det_gram_le_succAbove {n : ℕ} (x : Fin (n + 1) → H) (i : Fin (n + 1)) :
    (gram ℝ x).det ≤ (gram ℝ (x ∘ i.succAbove)).det * ‖x i‖ ^ 2 := by
  let e := succAboveSumEquiv n i
  have hc : x ∘ e = Sum.elim (x ∘ i.succAbove) (fun _ : Fin 1 ↦ x i) := by
    ext (j | j) <;> rfl
  rw [← det_gram_comp_equiv x e, hc]
  refine (det_gram_sumElim_le (x ∘ i.succAbove) (fun _ : Fin 1 ↦ x i)).trans_eq ?_
  have h1 : (gram ℝ (fun _ : Fin 1 ↦ x i)).det = ‖x i‖ ^ 2 := by
    rw [det_unique, gram_apply, real_inner_self_eq_norm_sq]
  rw [h1]

end GramFischer

end Matrix

/-! ### Arbitrary-Dimension Hilbert Exterior Power and Generalized Hadamard Inequality -/

namespace InnerProductSpace

section PreHilbertExterior

/-- Type wrapper around the algebraic exterior power `⋀[ℝ]^k H` carrying the canonical Gram
inner product for *arbitrary* (possibly infinite-dimensional) real inner product spaces `H`,
avoiding any typeclass diamond with Mathlib's finite-dimensional instance on `⋀[ℝ]^k H`. -/
@[ext]
structure PreHilbertExterior (H : Type*) [AddCommGroup H] [Module ℝ H] (k : ℕ) where
  /-- The underlying algebraic `k`-vector in `⋀[ℝ]^k H`. -/
  toExterior : ⋀[ℝ]^k H

namespace PreHilbertExterior

section Algebraic

variable {H : Type*} [AddCommGroup H] [Module ℝ H] {k : ℕ}

instance instAddCommGroup : AddCommGroup (PreHilbertExterior H k) where
  add x y := ⟨x.toExterior + y.toExterior⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toExterior⟩
  sub x y := ⟨x.toExterior - y.toExterior⟩
  nsmul n x := ⟨n • x.toExterior⟩
  zsmul z x := ⟨z • x.toExterior⟩
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  nsmul_zero a := by ext; exact zero_nsmul _
  nsmul_succ n a := by ext; exact succ_nsmul _ _
  zsmul_zero' a := by ext; exact zero_zsmul _
  zsmul_succ' n a := by ext; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' n a := by ext; exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel a := by ext; exact neg_add_cancel _
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _
  add_comm a b := by ext; exact add_comm _ _

instance instModule : Module ℝ (PreHilbertExterior H k) where
  smul r x := ⟨r • x.toExterior⟩
  one_smul a := by ext; exact one_smul _ _
  mul_smul r s a := by ext; exact mul_smul _ _ _
  smul_zero r := by ext; exact smul_zero _
  smul_add r a b := by ext; exact smul_add _ _ _
  add_smul r s a := by ext; exact add_smul _ _ _
  zero_smul a := by ext; exact zero_smul _ _

@[simp]
theorem toExterior_zero : (0 : PreHilbertExterior H k).toExterior = 0 := by rfl

@[simp]
theorem toExterior_add (x y : PreHilbertExterior H k) :
    (x + y).toExterior = x.toExterior + y.toExterior := by rfl

@[simp]
theorem toExterior_neg (x : PreHilbertExterior H k) : (-x).toExterior = -x.toExterior := by rfl

@[simp]
theorem toExterior_sub (x y : PreHilbertExterior H k) :
    (x - y).toExterior = x.toExterior - y.toExterior := by rfl

@[simp]
theorem toExterior_smul (r : ℝ) (x : PreHilbertExterior H k) :
    (r • x).toExterior = r • x.toExterior := by rfl

variable (H k) in
/-- Linear equivalence identifying `PreHilbertExterior H k` with the algebraic exterior power
`⋀[ℝ]^k H`. -/
def toExteriorLinearEquiv : PreHilbertExterior H k ≃ₗ[ℝ] ⋀[ℝ]^k H where
  toFun := toExterior
  invFun := PreHilbertExterior.mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem toExteriorLinearEquiv_apply (x : PreHilbertExterior H k) :
    toExteriorLinearEquiv H k x = x.toExterior := by rfl

@[simp]
theorem toExteriorLinearEquiv_symm_apply (x : ⋀[ℝ]^k H) :
    (toExteriorLinearEquiv H k).symm x = ⟨x⟩ := by rfl

end Algebraic

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {k : ℕ}

variable (H k) in
private noncomputable def preInnerForm : ⋀[ℝ]^k H →ₗ[ℝ] ⋀[ℝ]^k H →ₗ[ℝ] ℝ :=
  exteriorPower.pairingDual ℝ H k ∘ₗ exteriorPower.map k (innerₗ H)

private lemma preInnerForm_ιMulti_ιMulti (x y : Fin k → H) :
    preInnerForm H k (exteriorPower.ιMulti ℝ k x) (exteriorPower.ιMulti ℝ k y) =
      (Matrix.of fun i j ↦ ⟪x j, y i⟫).det := by
  simp [preInnerForm]

private lemma flip_preInnerForm : (preInnerForm H k).flip = preInnerForm H k := by
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun x ↦
    exteriorPower.linearMap_ext (AlternatingMap.ext fun y ↦ ?_))
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.flip_apply,
    preInnerForm_ιMulti_ιMulti]
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  exact real_inner_comm _ _

private lemma preInnerForm_symm (x y : ⋀[ℝ]^k H) :
    preInnerForm H k y x = preInnerForm H k x y :=
  congrArg (fun f ↦ f x y) (flip_preInnerForm (H := H) (k := k))

private lemma exists_finiteDimensional_lift (x : ⋀[ℝ]^k H) :
    ∃ (F : Submodule ℝ H) (_ : FiniteDimensional ℝ F) (x₀ : ⋀[ℝ]^k F),
      exteriorPower.map k F.subtype x₀ = x := by
  have hx : x ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ k)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨v, rfl⟩ := hy
    let F : Submodule ℝ H := Submodule.span ℝ (Set.range v)
    have hfin : FiniteDimensional ℝ F := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
    let v₀ : Fin k → F := fun i ↦ ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
    refine ⟨F, hfin, exteriorPower.ιMulti ℝ k v₀, ?_⟩
    rw [exteriorPower.map_apply_ιMulti]
    rfl
  | zero => exact ⟨⊥, inferInstance, 0, by simp⟩
  | add _ _ _ _ hy hz =>
    obtain ⟨F₁, hF₁, y₀, hy₀⟩ := hy
    obtain ⟨F₂, hF₂, z₀, hz₀⟩ := hz
    let F : Submodule ℝ H := F₁ ⊔ F₂
    have hfin : FiniteDimensional ℝ F := inferInstance
    let i₁ : F₁ →ₗ[ℝ] F := Submodule.inclusion le_sup_left
    let i₂ : F₂ →ₗ[ℝ] F := Submodule.inclusion le_sup_right
    refine ⟨F, hfin, exteriorPower.map k i₁ y₀ + exteriorPower.map k i₂ z₀, ?_⟩
    rw [map_add, ← LinearMap.comp_apply, ← exteriorPower.map_comp,
      ← LinearMap.comp_apply, ← exteriorPower.map_comp]
    have hc₁ : F.subtype ∘ₗ i₁ = F₁.subtype := by ext; rfl
    have hc₂ : F.subtype ∘ₗ i₂ = F₂.subtype := by ext; rfl
    rw [hc₁, hc₂, hy₀, hz₀]
  | smul r _ _ hy =>
    obtain ⟨F, hF, y₀, hy₀⟩ := hy
    exact ⟨F, hF, r • y₀, by simp [hy₀]⟩

private lemma preInnerForm_map_subtype {F : Submodule ℝ H} [FiniteDimensional ℝ F]
    (x₀ y₀ : ⋀[ℝ]^k F) :
    preInnerForm H k (exteriorPower.map k F.subtype x₀) (exteriorPower.map k F.subtype y₀) =
      ⟪x₀, y₀⟫ := by
  let L₁ : ⋀[ℝ]^k F →ₗ[ℝ] ⋀[ℝ]^k F →ₗ[ℝ] ℝ :=
    ((preInnerForm H k).comp (exteriorPower.map k F.subtype)).compl₂
      (exteriorPower.map k F.subtype)
  have hL : L₁ = innerₗ (⋀[ℝ]^k F) := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun u ↦
      exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_))
    simp only [L₁, LinearMap.compAlternatingMap_apply, LinearMap.compl₂_apply,
      LinearMap.comp_apply, exteriorPower.map_apply_ιMulti, preInnerForm_ιMulti_ιMulti,
      innerₗ_apply_apply, exteriorPower.inner_ιMulti_ιMulti]
    rfl
  simpa [L₁] using LinearMap.congr_fun₂ hL x₀ y₀

/-- Pre-Hilbert inner product core on `PreHilbertExterior H k` for an arbitrary real inner product
space `H`. -/
@[no_expose] noncomputable instance instInnerProductSpaceCore :
    InnerProductSpace.Core ℝ (PreHilbertExterior H k) where
  inner x y := preInnerForm H k x.toExterior y.toExterior
  conj_inner_symm x y := preInnerForm_symm x.toExterior y.toExterior
  add_left x y z := by
    change preInnerForm H k (x.toExterior + y.toExterior) z.toExterior =
      preInnerForm H k x.toExterior z.toExterior + preInnerForm H k y.toExterior z.toExterior
    simp
  smul_left x y r := by
    change preInnerForm H k (r • x.toExterior) y.toExterior =
      r * preInnerForm H k x.toExterior y.toExterior
    simp
  re_inner_nonneg x := by
    obtain ⟨F, hF, x₀, hx₀⟩ := exists_finiteDimensional_lift x.toExterior
    change 0 ≤ preInnerForm H k x.toExterior x.toExterior
    rw [← hx₀, preInnerForm_map_subtype]
    exact real_inner_self_nonneg
  definite x hx := by
    obtain ⟨F, hF, x₀, hx₀⟩ := exists_finiteDimensional_lift x.toExterior
    change preInnerForm H k x.toExterior x.toExterior = 0 at hx
    rw [← hx₀, preInnerForm_map_subtype, inner_self_eq_zero] at hx
    ext
    rw [← hx₀, hx, map_zero, toExterior_zero]

/-- Normed abelian group structure on `PreHilbertExterior H k`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (PreHilbertExterior H k) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

/-- Real inner product space structure on `PreHilbertExterior H k` without `[FiniteDimensional]`. -/
noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (PreHilbertExterior H k) :=
  InnerProductSpace.ofCore _

/-- Inner product of two decomposable `k`-vectors in `PreHilbertExterior H k`. -/
theorem inner_mk_ιMulti (x y : Fin k → H) :
    ⟪(⟨exteriorPower.ιMulti ℝ k x⟩ : PreHilbertExterior H k),
      ⟨exteriorPower.ιMulti ℝ k y⟩⟫ = (Matrix.of fun i j ↦ ⟪x j, y i⟫).det :=
  preInnerForm_ιMulti_ιMulti x y

/-- Squared norm of a decomposable `k`-vector in `PreHilbertExterior H k`. -/
theorem norm_sq_mk_ιMulti (x : Fin k → H) :
    ‖(⟨exteriorPower.ιMulti ℝ k x⟩ : PreHilbertExterior H k)‖ ^ 2 = (Matrix.gram ℝ x).det := by
  rw [← real_inner_self_eq_norm_sq, inner_mk_ιMulti]
  congr 1
  ext i j
  exact real_inner_comm (x i) (x j)

/-- When `H` is finite-dimensional, `PreHilbertExterior H k` is linearly isometric to Mathlib's
`⋀[ℝ]^k H`. -/
noncomputable def toExteriorLinearIsometryEquiv [FiniteDimensional ℝ H] :
    PreHilbertExterior H k ≃ₗᵢ[ℝ] ⋀[ℝ]^k H where
  __ := toExteriorLinearEquiv H k
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have hL : innerₗ (⋀[ℝ]^k H) = preInnerForm H k := by
      refine exteriorPower.linearMap_ext (AlternatingMap.ext fun u ↦
        exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_))
      simp only [LinearMap.compAlternatingMap_apply, preInnerForm_ιMulti_ιMulti,
        innerₗ_apply_apply, exteriorPower.inner_ιMulti_ιMulti]
    have h1 := LinearMap.congr_fun₂ hL x.toExterior x.toExterior
    exact h1

/-- Linear isometry on `PreHilbertExterior` induced by a linear isometry `f : H₁ →ₗᵢ[ℝ] H₂`. -/
noncomputable def mapLinearIsometry {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (k : ℕ) (f : H₁ →ₗᵢ[ℝ] H₂) :
    PreHilbertExterior H₁ k →ₗᵢ[ℝ] PreHilbertExterior H₂ k where
  toFun x := ⟨exteriorPower.map k f.toLinearMap x.toExterior⟩
  map_add' x y := PreHilbertExterior.ext (map_add (exteriorPower.map k f.toLinearMap) _ _)
  map_smul' r x := PreHilbertExterior.ext (map_smul (exteriorPower.map k f.toLinearMap) r _)
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    let L₁ : ⋀[ℝ]^k H₁ →ₗ[ℝ] ⋀[ℝ]^k H₁ →ₗ[ℝ] ℝ :=
      ((preInnerForm H₂ k).comp (exteriorPower.map k f.toLinearMap)).compl₂
        (exteriorPower.map k f.toLinearMap)
    have hL : L₁ = preInnerForm H₁ k := by
      refine exteriorPower.linearMap_ext (AlternatingMap.ext fun u ↦
        exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_))
      simp only [L₁, LinearMap.compAlternatingMap_apply, LinearMap.compl₂_apply,
        LinearMap.comp_apply, exteriorPower.map_apply_ιMulti, preInnerForm_ιMulti_ιMulti,
        Function.comp_apply, LinearIsometry.coe_toLinearMap, f.inner_map_map]
    exact LinearMap.congr_fun₂ hL x.toExterior x.toExterior

end InnerProduct

end PreHilbertExterior

end PreHilbertExterior

section HilbertExteriorPower

/-- The `k`-th Hilbert-space exterior power of an arbitrary (finite- or infinite-dimensional)
real inner product space `H`, defined as the metric completion of `PreHilbertExterior H k`. It
automatically carries `NormedAddCommGroup`, `InnerProductSpace ℝ`, and `CompleteSpace`. -/
noncomputable abbrev HilbertExteriorPower (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (k : ℕ) :=
  UniformSpace.Completion (PreHilbertExterior H k)

section Basic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {k : ℕ}

/-- Canonical wedge product sending `x : Fin k → H` to the decomposable `k`-vector
`x₀ ∧ ⋯ ∧ x_{k-1}` in the Hilbert exterior power `HilbertExteriorPower H k`. -/
noncomputable def hilbertWedge (x : Fin k → H) : HilbertExteriorPower H k :=
  ((⟨exteriorPower.ιMulti ℝ k x⟩ : PreHilbertExterior H k) : HilbertExteriorPower H k)

/-- Defining formula for `InnerProductSpace.hilbertWedge`. -/
theorem hilbertWedge_def (x : Fin k → H) :
    hilbertWedge x =
      ((⟨exteriorPower.ιMulti ℝ k x⟩ : PreHilbertExterior H k) : HilbertExteriorPower H k) := by
  rfl

/-- **Gram inner product formula** in `HilbertExteriorPower H k` (for arbitrary `H`, without
`[FiniteDimensional]`): `⟪hilbertWedge x, hilbertWedge y⟫ = det (⟪x j, y i⟫)`. -/
@[simp]
theorem inner_hilbertWedge_hilbertWedge (x y : Fin k → H) :
    ⟪hilbertWedge x, hilbertWedge y⟫ = (Matrix.of fun i j ↦ ⟪x j, y i⟫).det := by
  rw [hilbertWedge_def, hilbertWedge_def, UniformSpace.Completion.inner_coe]
  exact PreHilbertExterior.inner_mk_ιMulti x y

/-- Self inner product of `hilbertWedge x` equals the Gram determinant `(Matrix.gram ℝ x).det`. -/
theorem inner_hilbertWedge_self (x : Fin k → H) :
    ⟪hilbertWedge x, hilbertWedge x⟫ = (Matrix.gram ℝ x).det := by
  rw [inner_hilbertWedge_hilbertWedge]
  congr 1
  ext i j
  exact real_inner_comm (x i) (x j)

/-- **Squared norm of a Hilbert wedge** equals the Gram determinant:
`‖hilbertWedge x‖ ^ 2 = (Matrix.gram ℝ x).det`. -/
theorem norm_hilbertWedge_sq (x : Fin k → H) :
    ‖hilbertWedge x‖ ^ 2 = (Matrix.gram ℝ x).det := by
  rw [← real_inner_self_eq_norm_sq, inner_hilbertWedge_self]

/-- Norm of a Hilbert wedge as the square root of the Gram determinant. -/
theorem norm_hilbertWedge_eq_sqrt_det_gram (x : Fin k → H) :
    ‖hilbertWedge x‖ = √(Matrix.gram ℝ x).det := by
  rw [← norm_hilbertWedge_sq, Real.sqrt_sq (norm_nonneg _)]

/-- **Linear independence characterization** in `HilbertExteriorPower H k`:
`hilbertWedge x = 0 ↔ ¬ LinearIndependent ℝ x` (for arbitrary `H`). -/
theorem norm_hilbertWedge_eq_zero_iff (x : Fin k → H) :
    hilbertWedge x = 0 ↔ ¬ LinearIndependent ℝ x := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_hilbertWedge_sq,
    ← Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ), not_not]

/-- Positive form of `InnerProductSpace.norm_hilbertWedge_eq_zero_iff`:
`hilbertWedge x ≠ 0 ↔ LinearIndependent ℝ x`. -/
theorem hilbertWedge_ne_zero_iff_linearIndependent (x : Fin k → H) :
    hilbertWedge x ≠ 0 ↔ LinearIndependent ℝ x :=
  (norm_hilbertWedge_eq_zero_iff x).not.trans not_not

/-- Additivity of `InnerProductSpace.hilbertWedge` in the `r`-th slot. -/
theorem hilbertWedge_update_add [DecidableEq (Fin k)] (x : Fin k → H) (r : Fin k) (a b : H) :
    hilbertWedge (Function.update x r (a + b)) =
      hilbertWedge (Function.update x r a) + hilbertWedge (Function.update x r b) := by
  rw [hilbertWedge_def, hilbertWedge_def, hilbertWedge_def, ← UniformSpace.Completion.coe_add]
  congr 1
  exact PreHilbertExterior.ext ((exteriorPower.ιMulti ℝ k).map_update_add x r a b)

/-- Scalar homogeneity of `InnerProductSpace.hilbertWedge` in the `r`-th slot. -/
theorem hilbertWedge_update_smul [DecidableEq (Fin k)] (x : Fin k → H) (r : Fin k) (c : ℝ)
    (a : H) :
    hilbertWedge (Function.update x r (c • a)) = c • hilbertWedge (Function.update x r a) := by
  rw [hilbertWedge_def, hilbertWedge_def, ← UniformSpace.Completion.coe_smul]
  congr 1
  exact PreHilbertExterior.ext ((exteriorPower.ιMulti ℝ k).map_update_smul x r c a)

/-- Alternating vanishing of `InnerProductSpace.hilbertWedge` when two inputs agree. -/
theorem hilbertWedge_eq_zero_of_eq (x : Fin k → H) {i j : Fin k} (hij : x i = x j)
    (hne : i ≠ j) :
    hilbertWedge x = 0 := by
  rw [hilbertWedge_def]
  have hz : (⟨exteriorPower.ιMulti ℝ k x⟩ : PreHilbertExterior H k) = 0 :=
    PreHilbertExterior.ext ((exteriorPower.ιMulti ℝ k).map_eq_zero_of_eq x hij hne)
  rw [hz]
  rfl

variable (H k) in
/-- `InnerProductSpace.hilbertWedge` packaged as an
`AlternatingMap ℝ H (HilbertExteriorPower H k) (Fin k)`. -/
noncomputable def hilbertWedgeAlternating : H [⋀^Fin k]→ₗ[ℝ] HilbertExteriorPower H k where
  toFun := hilbertWedge
  map_update_add' := hilbertWedge_update_add
  map_update_smul' := hilbertWedge_update_smul
  map_eq_zero_of_eq' x _ _ hij hne := hilbertWedge_eq_zero_of_eq x hij hne

/-- Evaluation formula for `InnerProductSpace.hilbertWedgeAlternating`. -/
@[simp, grind =]
theorem hilbertWedgeAlternating_apply (x : Fin k → H) :
    hilbertWedgeAlternating H k x = hilbertWedge x := by
  rfl

/-- Permutation sign covariance of `InnerProductSpace.hilbertWedge`. -/
theorem hilbertWedge_perm (x : Fin k → H) (σ : Equiv.Perm (Fin k)) :
    hilbertWedge (x ∘ σ) = Equiv.Perm.sign σ • hilbertWedge x :=
  (hilbertWedgeAlternating H k).map_perm x σ

/-! #### Generalized Hadamard--Fischer Inequalities -/

/-- **Generalized Hadamard--Fischer splitting inequality**: for any `u : Fin p → H` and
`v : Fin q → H` in an arbitrary real inner product space `H`,
`‖hilbertWedge (Fin.append u v)‖ ≤ ‖hilbertWedge u‖ * ‖hilbertWedge v‖`. -/
theorem norm_hilbertWedge_le_split {p q : ℕ} (u : Fin p → H) (v : Fin q → H) :
    ‖hilbertWedge (Fin.append u v)‖ ≤ ‖hilbertWedge u‖ * ‖hilbertWedge v‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, norm_hilbertWedge_sq, norm_hilbertWedge_sq, norm_hilbertWedge_sq]
  exact Matrix.det_gram_append_le u v

/-- **Generalized Hadamard--Fischer splitting inequality at index `j ≤ k`**: for any `j ≤ k`
and `x : Fin k → H`, splitting `x` into its first `j` and remaining `k - j` components bounds
`‖hilbertWedge x‖` by the product of the two factor norms. -/
theorem norm_hilbertWedge_le_split_of_le {j k : ℕ} (hjk : j ≤ k) (x : Fin k → H) :
    ‖hilbertWedge x‖ ≤
      ‖hilbertWedge (fun i : Fin j ↦ x (Fin.castLE hjk i))‖ *
        ‖hilbertWedge (fun i : Fin (k - j) ↦ x ⟨j + i.1, by omega⟩)‖ := by
  let u : Fin j → H := fun i ↦ x (Fin.castLE hjk i)
  let v : Fin (k - j) → H := fun i ↦ x ⟨j + i.1, by omega⟩
  let e : Fin (j + (k - j)) ≃ Fin k := finCongr (Nat.add_sub_of_le hjk)
  have heq : x ∘ e = Fin.append u v := by
    ext i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simp only [Function.comp_apply, Fin.append_left, e, u, finCongr_apply]
      congr 1
    · simp only [Function.comp_apply, Fin.append_right, e, v, finCongr_apply]
      congr 1
  have hnorm : ‖hilbertWedge (x ∘ e)‖ = ‖hilbertWedge x‖ := by
    rw [norm_hilbertWedge_eq_sqrt_det_gram, norm_hilbertWedge_eq_sqrt_det_gram]
    congr 1
    exact Matrix.det_submatrix_equiv_self e (Matrix.gram ℝ x)
  rw [← hnorm, heq]
  exact norm_hilbertWedge_le_split u v

/-- **Single-vector deletion bound** for arbitrary real inner product spaces `H`: for any
`x : Fin (n + 1) → H` and `i : Fin (n + 1)`,
`‖hilbertWedge x‖ ≤ ‖hilbertWedge (x ∘ i.succAbove)‖ * ‖x i‖`. -/
theorem norm_hilbertWedge_le_succAbove {n : ℕ} (x : Fin (n + 1) → H) (i : Fin (n + 1)) :
    ‖hilbertWedge x‖ ≤ ‖hilbertWedge (x ∘ i.succAbove)‖ * ‖x i‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, norm_hilbertWedge_sq, norm_hilbertWedge_sq]
  exact Matrix.det_gram_le_succAbove x i

/-- Unit-ball specialization of `InnerProductSpace.norm_hilbertWedge_le_succAbove`: if `‖x i‖ ≤ 1`,
then `‖hilbertWedge x‖ ≤ ‖hilbertWedge (x ∘ i.succAbove)‖`. -/
theorem norm_hilbertWedge_le_succAbove_of_norm_le_one {n : ℕ} {x : Fin (n + 1) → H}
    (i : Fin (n + 1)) (hx : ‖x i‖ ≤ 1) :
    ‖hilbertWedge x‖ ≤ ‖hilbertWedge (x ∘ i.succAbove)‖ :=
  (norm_hilbertWedge_le_succAbove x i).trans
    (mul_le_of_le_one_right (norm_nonneg _) hx)

/-- **Hadamard's inequality** in `HilbertExteriorPower H k` for arbitrary real inner product
spaces `H`: `‖hilbertWedge x‖ ≤ ∏ i, ‖x i‖`. -/
theorem norm_hilbertWedge_le_prod_norm (x : Fin k → H) :
    ‖hilbertWedge x‖ ≤ ∏ i, ‖x i‖ := by
  induction k with
  | zero =>
    simp [norm_hilbertWedge_eq_sqrt_det_gram]
  | succ n ih =>
    calc
      ‖hilbertWedge x‖ ≤ ‖hilbertWedge (x ∘ Fin.succAbove 0)‖ * ‖x 0‖ :=
        norm_hilbertWedge_le_succAbove x 0
      _ ≤ (∏ j : Fin n, ‖x (Fin.succ j)‖) * ‖x 0‖ := by
        gcongr
        simpa [Fin.succAbove_zero] using ih (x ∘ Fin.succ)
      _ = ∏ i : Fin (n + 1), ‖x i‖ := by
        rw [Fin.prod_univ_succ, mul_comm]

variable (H k) in
/-- `InnerProductSpace.hilbertWedge` packaged as a continuous alternating map
`H [⋀^Fin k]→L[ℝ] HilbertExteriorPower H k` of operator norm at most `1`. -/
noncomputable def hilbertWedgeContinuousAlternating :
    H [⋀^Fin k]→L[ℝ] HilbertExteriorPower H k :=
  (hilbertWedgeAlternating H k).mkContinuous 1 fun x ↦ by
    simpa using norm_hilbertWedge_le_prod_norm x

/-- Evaluation formula for `InnerProductSpace.hilbertWedgeContinuousAlternating`. -/
@[simp, grind =]
theorem hilbertWedgeContinuousAlternating_apply (x : Fin k → H) :
    hilbertWedgeContinuousAlternating H k x = hilbertWedge x := by
  rfl

/-- Operator norm bound `‖hilbertWedgeContinuousAlternating H k‖ ≤ 1`. -/
theorem norm_hilbertWedgeContinuousAlternating_le :
    ‖hilbertWedgeContinuousAlternating H k‖ ≤ 1 :=
  (hilbertWedgeAlternating H k).mkContinuous_norm_le zero_le_one fun x ↦ by
    simpa using norm_hilbertWedge_le_prod_norm x

/-! #### Density, Extensionality, Functoriality, and Dual-Norm Coincidence -/

/-- The linear span of `Set.range hilbertWedge` is dense in `HilbertExteriorPower H k`. -/
theorem topologicalClosure_span_hilbertWedge :
    (Submodule.span ℝ (Set.range (hilbertWedge (H := H) (k := k)))).topologicalClosure = ⊤ := by
  rw [← Submodule.dense_iff_topologicalClosure_eq_top, dense_iff_closure_eq]
  refine Set.eq_univ_iff_forall.mpr fun ξ ↦ ?_
  have hsub : Set.range ((↑) : PreHilbertExterior H k → HilbertExteriorPower H k) ⊆
      (Submodule.span ℝ (Set.range (hilbertWedge (H := H) (k := k))) :
        Set (HilbertExteriorPower H k)) := by
    rintro _ ⟨⟨a⟩, rfl⟩
    have ha : a ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ k)) := by
      rw [exteriorPower.ιMulti_span]
      trivial
    induction ha using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨v, rfl⟩ := hy
      exact Submodule.subset_span ⟨v, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add y z _ _ hy hz =>
      have hadd : ((⟨y + z⟩ : PreHilbertExterior H k) : HilbertExteriorPower H k) =
          ((⟨y⟩ : PreHilbertExterior H k) : HilbertExteriorPower H k) +
            ((⟨z⟩ : PreHilbertExterior H k) : HilbertExteriorPower H k) := by
        rw [← UniformSpace.Completion.coe_add]
        rfl
      rw [SetLike.mem_coe, hadd]
      exact Submodule.add_mem _ hy hz
    | smul r y _ hy =>
      have hsmul : ((⟨r • y⟩ : PreHilbertExterior H k) : HilbertExteriorPower H k) =
          r • ((⟨y⟩ : PreHilbertExterior H k) : HilbertExteriorPower H k) := by
        rw [← UniformSpace.Completion.coe_smul]
        rfl
      rw [SetLike.mem_coe, hsmul]
      exact Submodule.smul_mem _ r hy
  exact closure_mono hsub (UniformSpace.Completion.denseRange_coe ξ)

/-- Two elements of `HilbertExteriorPower H k` with the same inner product against every
decomposable wedge `hilbertWedge v` are equal. -/
theorem ext_inner_hilbertWedge {ξ η : HilbertExteriorPower H k}
    (h : ∀ v : Fin k → H, ⟪ξ, hilbertWedge v⟫ = ⟪η, hilbertWedge v⟫) :
    ξ = η := by
  have hdense : Dense (Submodule.span ℝ (Set.range (hilbertWedge (H := H) (k := k))) :
      Set (HilbertExteriorPower H k)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr topologicalClosure_span_hilbertWedge
  exact hdense.eq_of_inner_left ℝ fun ζ hζ ↦ by
    induction hζ using Submodule.span_induction with
    | mem _ hy => obtain ⟨v, rfl⟩ := hy; exact h v
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_right, inner_add_right, ha, hb]
    | smul r a _ ha => rw [real_inner_smul_right, real_inner_smul_right, ha]

/-- Linear isometry on Hilbert exterior powers induced by a linear isometry `f : H₁ →ₗᵢ[ℝ] H₂`. -/
noncomputable def hilbertExteriorPowerMap {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (k : ℕ) (f : H₁ →ₗᵢ[ℝ] H₂) :
    HilbertExteriorPower H₁ k →ₗᵢ[ℝ] HilbertExteriorPower H₂ k :=
  (PreHilbertExterior.mapLinearIsometry k f).completion

/-- Action of `InnerProductSpace.hilbertExteriorPowerMap` on decomposable wedges. -/
@[simp]
theorem hilbertExteriorPowerMap_hilbertWedge {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (k : ℕ) (f : H₁ →ₗᵢ[ℝ] H₂) (v : Fin k → H₁) :
    hilbertExteriorPowerMap k f (hilbertWedge v) = hilbertWedge (f ∘ v) := by
  rw [hilbertExteriorPowerMap, hilbertWedge_def, hilbertWedge_def,
    LinearIsometry.completion_apply_coe]
  congr 1
  exact PreHilbertExterior.ext (exteriorPower.map_apply_ιMulti f.toLinearMap v)

/-- Exact norm coincidence for decomposable `k`-vectors: on any real inner product space `H`,
the operator norm of `ContinuousAlternatingMap.wedgeDual x` equals `‖hilbertWedge x‖`. -/
theorem norm_wedgeDual_eq_norm_hilbertWedge (x : Fin k → H) :
    ‖ContinuousAlternatingMap.wedgeDual x‖ = ‖hilbertWedge x‖ := by
  by_cases hli : LinearIndependent ℝ x
  swap
  · have hw : ContinuousAlternatingMap.wedgeDual x = 0 :=
      (ContinuousAlternatingMap.wedgeDual_eq_zero_iff_not_linearIndependent x).mpr hli
    have hh : hilbertWedge x = 0 := (norm_hilbertWedge_eq_zero_iff x).mpr hli
    rw [hw, hh, norm_zero, norm_zero]
  let W : Submodule ℝ H := Submodule.span ℝ (Set.range x)
  have hfin : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  let xW : Fin k → W := fun i ↦ ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩
  have hgramW : Matrix.gram ℝ xW = Matrix.gram ℝ x := by ext i j; rfl
  have hnormW : ‖exteriorPower.ιMulti ℝ k xW‖ = ‖hilbertWedge x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_hilbertWedge_sq, ← real_inner_self_eq_norm_sq, exteriorPower.inner_ιMulti_self,
      hgramW]
  refine le_antisymm ?_ ?_
  · refine ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
    let fW : Fin k → StrongDual ℝ W := fun i ↦ (f i).comp W.subtypeL
    let uW : Fin k → W := fun i ↦ (InnerProductSpace.toDual ℝ W).symm (fW i)
    let u : Fin k → H := fun i ↦ (uW i : H)
    have hu_norm (i : Fin k) : ‖u i‖ ≤ ‖f i‖ := by
      change ‖(uW i : H)‖ ≤ ‖f i‖
      rw [Submodule.norm_coe, show ‖uW i‖ = ‖fW i‖ from LinearIsometryEquiv.norm_map _ _]
      exact ((f i).opNorm_comp_le W.subtypeL).trans
        (mul_le_of_le_one_right (norm_nonneg _) W.norm_subtypeL_le)
    have hval : ContinuousAlternatingMap.wedgeDual x f = ⟪hilbertWedge x, hilbertWedge u⟫ := by
      rw [ContinuousAlternatingMap.wedgeDual_apply, inner_hilbertWedge_hilbertWedge]
      congr 1
      ext i j
      change (f i) (x j) = ⟪x j, (uW i : H)⟫
      rw [real_inner_comm]
      exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := W) (x := xW j) (y := fW i)).symm
    rw [Real.norm_eq_abs, hval]
    calc
      |⟪hilbertWedge x, hilbertWedge u⟫|
        ≤ ‖hilbertWedge x‖ * ‖hilbertWedge u‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖hilbertWedge x‖ * ∏ i, ‖u i‖ := by
        gcongr
        exact norm_hilbertWedge_le_prod_norm u
      _ ≤ ‖hilbertWedge x‖ * ∏ i, ‖f i‖ := by
        gcongr with i
        exact hu_norm i
  · have hdim : Module.finrank ℝ W = k := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    let e : OrthonormalBasis (Fin k) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hdim)
    let g₀ : Fin k → StrongDual ℝ W := fun i ↦ InnerProductSpace.toDual ℝ W (e i)
    have hex : ∀ i : Fin k, ∃ f : StrongDual ℝ H, (∀ y : W, f y = g₀ i y) ∧ ‖f‖ = ‖g₀ i‖ :=
      fun i ↦ exists_extension_norm_eq W (g₀ i)
    choose f hf_eq hf_norm using hex
    have hf_one (i : Fin k) : ‖f i‖ = 1 := by
      rw [hf_norm i]
      simp [g₀]
    have he_norm : ‖exteriorPower.ιMulti ℝ k e‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [← real_inner_self_eq_norm_sq, exteriorPower.inner_ιMulti_self,
        Matrix.gram_eq_one_iff_orthonormal.mpr e.orthonormal, Matrix.det_one, one_pow]
    have hdet_eq : |ContinuousAlternatingMap.wedgeDual x f| = ‖hilbertWedge x‖ := by
      have hval : ContinuousAlternatingMap.wedgeDual x f =
          ⟪exteriorPower.ιMulti ℝ k xW, exteriorPower.ιMulti ℝ k e⟫ := by
        rw [ContinuousAlternatingMap.wedgeDual_apply, exteriorPower.inner_ιMulti_ιMulti]
        congr 1
        ext i j
        rw [Matrix.of_apply, Matrix.of_apply, show x j = (xW j : H) from rfl, hf_eq i (xW j),
          real_inner_comm]
        rfl
      rw [hval, ← hnormW]
      have hspan_top :
          Submodule.span ℝ {exteriorPower.ιMulti ℝ k e} = (⊤ : Submodule ℝ (⋀[ℝ]^k W)) := by
        have hfin_ext : Module.finrank ℝ (⋀[ℝ]^k W) = 1 := by
          rw [exteriorPower.finrank_eq, hdim, Nat.choose_self]
        refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
        rw [hfin_ext]
        refine Nat.pos_of_ne_zero fun h0 ↦ ?_
        rw [Submodule.finrank_eq_zero, Submodule.span_singleton_eq_bot] at h0
        rw [h0, norm_zero] at he_norm
        exact zero_ne_one he_norm
      have hmem : exteriorPower.ιMulti ℝ k xW ∈ Submodule.span ℝ {exteriorPower.ιMulti ℝ k e} := by
        rw [hspan_top]
        trivial
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      rw [← hc, real_inner_smul_left, real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one,
        norm_smul, he_norm, Real.norm_eq_abs, mul_one]
    calc
      ‖hilbertWedge x‖ = ‖ContinuousAlternatingMap.wedgeDual x f‖ := by
        rw [Real.norm_eq_abs, hdet_eq]
      _ ≤ ‖ContinuousAlternatingMap.wedgeDual x‖ * ∏ i, ‖f i‖ :=
        (ContinuousAlternatingMap.wedgeDual x).le_opNorm f
      _ = ‖ContinuousAlternatingMap.wedgeDual x‖ := by
        simp [hf_one]

end Basic

end HilbertExteriorPower

/-! ### Concrete Euclidean and `ℓ²` Witnesses and Sharpness -/

section Witnesses

open ContinuousAlternatingMap

/-- Positive non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` for `wedgeDual`, `hilbertWedge`,
and the finite-dimensional `ExteriorBanachPower` dimension formula. -/
theorem exteriorPower_euclidean_fin_three_witness :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 3)) (f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 3))),
      wedgeDual x f = 1 ∧
      ‖wedgeDual x‖ = 1 ∧
      ‖hilbertWedge x‖ = 1 ∧
      wedgeDual x ≠ 0 ∧
      hilbertWedge x ≠ 0 ∧
      Module.finrank ℝ (NormedSpace.ExteriorBanachPower (EuclideanSpace ℝ (Fin 3)) 2) = 3 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hb (i j : Fin 3) : ⟪b i, b j⟫ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal i j
  let x : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![b 0, b 1]
  let f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
    ![innerSL ℝ (b 0), innerSL ℝ (b 1)]
  have hval : wedgeDual x f = 1 := by
    rw [wedgeDual_apply]
    have hmat : Matrix.of (fun i j ↦ f i (x j)) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [f, x, hb]
    rw [hmat, Matrix.det_one]
  have hgram : Matrix.gram ℝ x = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [x, hb]
  have hnorm_h : ‖hilbertWedge x‖ = 1 := by
    rw [norm_hilbertWedge_eq_sqrt_det_gram, hgram, Matrix.det_one, Real.sqrt_one]
  have hnorm_w : ‖wedgeDual x‖ = 1 := by
    rw [norm_wedgeDual_eq_norm_hilbertWedge, hnorm_h]
  have hfin : Module.finrank ℝ
      (NormedSpace.ExteriorBanachPower (EuclideanSpace ℝ (Fin 3)) 2) = 3 := by
    rw [NormedSpace.finrank_exteriorBanachPower_of_basis b.toBasis 2]
    norm_num
  refine ⟨x, f, hval, hnorm_w, hnorm_h, ?_, ?_, hfin⟩
  · intro hz; rw [hz, norm_zero] at hnorm_w; exact zero_ne_one hnorm_w
  · intro hz; rw [hz, norm_zero] at hnorm_h; exact zero_ne_one hnorm_h

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 2)`: a linearly dependent pair produces
`wedgeDual = 0` and `hilbertWedge = 0`, whereas a linearly independent pair has nonzero norm,
and the single-vector deletion inequality `norm_hilbertWedge_le_succAbove` can be strict. -/
theorem exteriorPower_sharpness_witness :
    ∃ (v_dep v_ind v_skew : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      ¬ LinearIndependent ℝ v_dep ∧
      wedgeDual v_dep = 0 ∧
      hilbertWedge v_dep = 0 ∧
      LinearIndependent ℝ v_ind ∧
      wedgeDual v_ind ≠ 0 ∧
      hilbertWedge v_ind ≠ 0 ∧
      ‖hilbertWedge v_ind‖ = 1 ∧
      ‖hilbertWedge v_skew‖ < ‖hilbertWedge (v_skew ∘ Fin.succAbove 1)‖ * ‖v_skew 1‖ := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hb (i j : Fin 2) : ⟪b i, b j⟫ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal i j
  let v_dep : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![b 0, (2 : ℝ) • b 0]
  let v_ind : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![b 0, b 1]
  let v_skew : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![b 0, b 0 + b 1]
  have hdep : ¬ LinearIndependent ℝ v_dep := by
    intro hli
    have hc := Fintype.linearIndependent_iff.mp hli ![(2 : ℝ), (-1 : ℝ)]
    have hsum : ∑ i : Fin 2, (![(2 : ℝ), (-1 : ℝ)] i) • v_dep i = 0 := by
      rw [Fin.sum_univ_two]
      simp [v_dep, smul_smul]
    have h0 := hc hsum 0
    norm_num at h0
  have hind : LinearIndependent ℝ v_ind := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    have hsum : c 0 • b 0 + c 1 • b 1 = 0 := by
      simpa [v_ind, Fin.sum_univ_two] using hc
    have hcomp := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ b.repr z i) hsum
    fin_cases i <;> simpa [b] using hcomp
  have hind_norm : ‖hilbertWedge v_ind‖ = 1 := by
    rw [norm_hilbertWedge_eq_sqrt_det_gram]
    have hgram : Matrix.gram ℝ v_ind = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [v_ind, hb]
    rw [hgram, Matrix.det_one, Real.sqrt_one]
  have hsq_skew : ‖b 0 + b 1‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      hb 0 0, hb 0 1, hb 1 0, hb 1 1]
    norm_num
  have hskew_norm : ‖hilbertWedge v_skew‖ = 1 := by
    rw [norm_hilbertWedge_eq_sqrt_det_gram]
    have hgram : (Matrix.gram ℝ v_skew).det = 1 := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.gram_apply, v_skew, Matrix.cons_val_zero, Matrix.cons_val_one,
        inner_add_left, inner_add_right, hb]
      norm_num
    rw [hgram, Real.sqrt_one]
  have hskew_sub : ‖hilbertWedge (v_skew ∘ Fin.succAbove 1)‖ = 1 := by
    rw [norm_hilbertWedge_eq_sqrt_det_gram, Matrix.det_unique]
    simp [v_skew]
  have hv1_norm : ‖v_skew 1‖ = √2 := by
    rw [show v_skew 1 = b 0 + b 1 from rfl, ← Real.sqrt_sq (norm_nonneg _), hsq_skew]
  refine ⟨v_dep, v_ind, v_skew, hdep,
    (wedgeDual_eq_zero_iff_not_linearIndependent v_dep).mpr hdep,
    (norm_hilbertWedge_eq_zero_iff v_dep).mpr hdep,
    hind,
    (wedgeDual_ne_zero_iff_linearIndependent v_ind).mpr hind,
    (hilbertWedge_ne_zero_iff_linearIndependent v_ind).mpr hind,
    hind_norm, ?_⟩
  rw [hskew_norm, hskew_sub, hv1_norm, one_mul]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- Infinite-dimensional Hilbert-space witness on `ℓ²(ℕ; ℝ)`: `lp (fun _ : ℕ ↦ ℝ) 2` admits
orthonormal pairs with unit `hilbertWedge` and `wedgeDual` norms without finite dimensionality. -/
theorem exteriorPower_ell2_witness :
    ∃ x : Fin 2 → lp (fun _ : ℕ ↦ ℝ) 2,
      LinearIndependent ℝ x ∧
      ‖hilbertWedge x‖ = 1 ∧
      ‖wedgeDual x‖ = 1 ∧
      hilbertWedge x ≠ 0 ∧
      wedgeDual x ≠ 0 := by
  let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  let e1 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 (1 : ℝ)
  let x : Fin 2 → lp (fun _ : ℕ ↦ ℝ) 2 := ![e0, e1]
  have hinner00 : ⟪e0, e0⟫ = 1 := by simp [e0]
  have hinner11 : ⟪e1, e1⟫ = 1 := by simp [e1]
  have hinner01 : ⟪e0, e1⟫ = 0 := by simp [e0, e1, lp.inner_single_left]
  have hinner10 : ⟪e1, e0⟫ = 0 := by rw [real_inner_comm, hinner01]
  have hgram : Matrix.gram ℝ x = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [x] using hinner00
    · simpa [x] using hinner01
    · simpa [x] using hinner10
    · simpa [x] using hinner11
  have hnorm_h : ‖hilbertWedge x‖ = 1 := by
    rw [norm_hilbertWedge_eq_sqrt_det_gram, hgram, Matrix.det_one, Real.sqrt_one]
  have hnorm_w : ‖wedgeDual x‖ = 1 := by
    rw [norm_wedgeDual_eq_norm_hilbertWedge, hnorm_h]
  have hne : hilbertWedge x ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hnorm_h
    exact zero_ne_one hnorm_h
  have hli : LinearIndependent ℝ x :=
    (hilbertWedge_ne_zero_iff_linearIndependent x).mp hne
  exact ⟨x, hli, hnorm_h, hnorm_w, hne,
    (wedgeDual_ne_zero_iff_linearIndependent x).mpr hli⟩

end Witnesses

end InnerProductSpace
