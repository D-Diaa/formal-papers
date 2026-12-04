module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
public import PaperLib.Analysis.Fourier.PeriodicSobolev.GibbsWeighted
public import PaperLib.Analysis.Fourier.PeriodicSobolev.Gradient
public import PaperLib.Analysis.Matrix.LoewnerElliptic

import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Periodic $H$-Convergence on the Unit Flat Torus

This module develops the foundational framework for periodic $H$-convergence and
homogenization of uniformly elliptic symmetric matrix fields on the unit flat torus
$\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$.

## Main definitions

- `EllipticHomogenization.periodicConstOne`: the constant function $\mathbf{1}$ in
  $H^1(\mathbb{T}^d)$.
- `EllipticHomogenization.IsPeriodicDualZeroMean`: the compatibility condition
  $\langle f, \mathbf{1} \rangle = 0$ for $f \in H^{-1}(\mathbb{T}^d)$.
- `EllipticHomogenization.PeriodicEllipticField`: the set
  $L^\infty(\mathbb{T}^d, \mathcal{M}_{a,b})$ of measurable matrix fields taking values
  almost everywhere in the uniformly elliptic Loewner class $\mathcal{M}_{a,b}$.
- `EllipticHomogenization.periodicEllipticForm`,
  `EllipticHomogenization.periodicFluxField`,
  `EllipticHomogenization.IsPeriodicEllipticSol`: the elliptic Dirichlet bilinear form
  $a_A(u, v) = \int_{\mathbb{T}^d} \nabla u^\top A \nabla v$, flux $A \nabla u$, and
  weak solution predicate for $-\mathrm{div}(A \nabla u) = f$ with zero mean.
- `EllipticHomogenization.TendstoWeakH1`, `EllipticHomogenization.TendstoWeakFluxL2`,
  `EllipticHomogenization.PeriodicHConverges`: weak $H^1$/$L^2$-flux convergence and
  periodic $H$-convergence.
- `EllipticHomogenization.IsPeriodicCellCorrector`,
  `EllipticHomogenization.homogenizedMatrixEntry`,
  `EllipticHomogenization.homogenizedMatrix`: the periodic cell problem and effective
  homogenized matrix $\overline{A}$.
- `EllipticHomogenization.IsPeriodicWeightedEigenpair`: weak eigenpairs for the weighted
  periodic elliptic problem $-\mathrm{div}(A \nabla u) = \lambda \rho u$.

## Implementation notes

All proofs use standard Lean axioms only. Definitions are exposed via explicit `_def`,
`_apply`, and `_iff` API lemmas inside a plain `public section`.
-/

open MeasureTheory Filter Topology UnitAddTorus
open scoped InnerProductSpace Matrix

namespace EllipticHomogenization

public section

/-! ### Section 1: Constant function $\mathbf{1}$ and dual zero-mean functionals -/

/-- The constant function $\mathbf{1}$ in the periodic Sobolev space $H^1(\mathbb{T}^d)$,
realized via its real Fourier coefficients $c_0 = 1$ and $c_k = s_k = 0$ for $k \ne 0$. -/
noncomputable def periodicConstOne (d : ℕ) : PeriodicSobolev d 1 1 :=
  PeriodicSobolev.ofRealFourierCoeffs
    (fun k ↦ if k = 0 then 1 else 0) (fun _ ↦ 0)
    (fun k ↦ by simp [neg_eq_zero]) (fun _ ↦ by simp)
    (summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      have hk0 : k ≠ 0 := by simpa using hk
      simp [hk0])

@[simp]
theorem torusCosCoeff_periodicConstOne (d : ℕ) (k : Fin d → ℤ) :
    torusCosCoeff (periodicConstOne d).val k = if k = 0 then 1 else 0 :=
  PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k

@[simp]
theorem torusSinCoeff_periodicConstOne (d : ℕ) (k : Fin d → ℤ) :
    torusSinCoeff (periodicConstOne d).val k = 0 :=
  PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k

@[simp]
theorem periodicGradL2_periodicConstOne_eq_zero (d : ℕ) :
    periodicGradL2 d 1 (periodicConstOne d) = 0 := by
  have hE : periodicGradEnergy d 1 (periodicConstOne d) = 0 := by
    rw [periodicGradEnergy_def]
    have hzero : (fun k : Fin d → ℤ ↦ (1 : ℝ) ^ d * periodicFreqSq 1 k *
        (torusCosCoeff (periodicConstOne d).val k ^ 2 +
          torusSinCoeff (periodicConstOne d).val k ^ 2)) = fun _ ↦ 0 := by
      ext k
      by_cases hk : k = 0
      · subst hk; simp [periodicFreqSq_zero]
      · simp [hk]
    rw [hzero, tsum_zero]
  have hnorm : ‖periodicGradL2 d 1 (periodicConstOne d)‖ ^ 2 = 0 := by
    rw [norm_sq_periodicGradL2_eq_periodicGradEnergy, hE]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

theorem periodicConstOne_ne_zero (d : ℕ) : periodicConstOne d ≠ 0 := by
  intro h
  have h0 := congrArg (fun u : PeriodicSobolev d 1 1 ↦ torusCosCoeff u.val 0) h
  rw [torusCosCoeff_periodicConstOne, PeriodicSobolev.val_zero,
    torusCosCoeff_zero_periodic (by norm_num : (0 : ℝ) < 1)] at h0
  simp at h0

/-- A continuous linear functional $f \in H^{-1}(\mathbb{T}^d)$ has zero mean when it annihilates
the constant function $\mathbf{1} \in H^1(\mathbb{T}^d)$. -/
def IsPeriodicDualZeroMean {d : ℕ} (f : PeriodicSobolev d 1 1 →L[ℝ] ℝ) : Prop :=
  f (periodicConstOne d) = 0

@[simp]
theorem isPeriodicDualZeroMean_iff {d : ℕ} (f : PeriodicSobolev d 1 1 →L[ℝ] ℝ) :
    IsPeriodicDualZeroMean f ↔ f (periodicConstOne d) = 0 := Iff.rfl

/-! ### Section 2: Uniformly elliptic periodic matrix fields -/

/-- The set $L^\infty(\mathbb{T}^d, \mathcal{M}_{a,b})$ of measurable periodic matrix fields taking
values almost everywhere in the Loewner elliptic class $\mathcal{M}_{a,b}$. -/
def PeriodicEllipticField (d : ℕ) (a b : ℝ) :
    Set (UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ) :=
  { A | AEStronglyMeasurable A volume ∧
      ∀ᵐ q ∂(volume : Measure (UnitAddTorus (Fin d))),
        A q ∈ Matrix.EllipticMatrixSet (Fin d) a b }

theorem periodicEllipticField_def (d : ℕ) (a b : ℝ) :
    PeriodicEllipticField d a b =
      { A | AEStronglyMeasurable A volume ∧
          ∀ᵐ q ∂(volume : Measure (UnitAddTorus (Fin d))),
            A q ∈ Matrix.EllipticMatrixSet (Fin d) a b } := by rfl

@[simp]
theorem mem_periodicEllipticField_iff {d : ℕ} {a b : ℝ}
    {A : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ} :
    A ∈ PeriodicEllipticField d a b ↔
      AEStronglyMeasurable A volume ∧
        ∀ᵐ q ∂(volume : Measure (UnitAddTorus (Fin d))),
          A q ∈ Matrix.EllipticMatrixSet (Fin d) a b := Iff.rfl

theorem PeriodicEllipticField.mono {d : ℕ} {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    PeriodicEllipticField d a₂ b₂ ⊆ PeriodicEllipticField d a₁ b₁ := fun _ hA ↦
  ⟨hA.1, hA.2.mono fun _ hq ↦ Matrix.EllipticMatrixSet.mono ha hb hq⟩

theorem PeriodicEllipticField.const_mem_iff {d : ℕ} {a b : ℝ} {M : Matrix (Fin d) (Fin d) ℝ} :
    (fun _ : UnitAddTorus (Fin d) ↦ M) ∈ PeriodicEllipticField d a b ↔
      M ∈ Matrix.EllipticMatrixSet (Fin d) a b := by
  rw [mem_periodicEllipticField_iff]
  have : (ae (volume : Measure (UnitAddTorus (Fin d)))).NeBot :=
    ae_neBot.mpr (IsProbabilityMeasure.ne_zero volume)
  simp [aestronglyMeasurable_const, Filter.eventually_const]

/-! ### Section 3: Elliptic bilinear form, flux, and weak solutions -/

/-- The periodic elliptic Dirichlet bilinear form
$a_A(u, v) = \int_{\mathbb{T}^d} \nabla u(q)^\top A(q) \nabla v(q) \, dq$. -/
noncomputable def periodicEllipticForm {d : ℕ}
    (A : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u v : PeriodicSobolev d 1 1) : ℝ :=
  ∫ q, (periodicGradL2 d 1 u q).ofLp ⬝ᵥ (A q *ᵥ (periodicGradL2 d 1 v q).ofLp)

theorem periodicEllipticForm_def {d : ℕ}
    (A : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    periodicEllipticForm A = fun u v ↦
      ∫ q, (periodicGradL2 d 1 u q).ofLp ⬝ᵥ (A q *ᵥ (periodicGradL2 d 1 v q).ofLp) := by rfl

@[simp]
theorem periodicEllipticForm_apply {d : ℕ}
    (A : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u v : PeriodicSobolev d 1 1) :
    periodicEllipticForm A u v =
      ∫ q, (periodicGradL2 d 1 u q).ofLp ⬝ᵥ (A q *ᵥ (periodicGradL2 d 1 v q).ofLp) := by rfl

/-- The periodic flux vector field $q \mapsto A(q) \nabla u(q)$ taking values in
$\mathbb{R}^d$ with its Euclidean norm. -/
noncomputable def periodicFluxField {d : ℕ}
    (A : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : PeriodicSobolev d 1 1) (q : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (A q *ᵥ (periodicGradL2 d 1 u q).ofLp)

theorem periodicFluxField_def {d : ℕ}
    (A : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : PeriodicSobolev d 1 1) :
    periodicFluxField A u = fun q ↦
      WithLp.toLp 2 (A q *ᵥ (periodicGradL2 d 1 u q).ofLp) := by rfl

@[simp]
theorem periodicFluxField_apply {d : ℕ}
    (A : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : PeriodicSobolev d 1 1) (q : UnitAddTorus (Fin d)) :
    periodicFluxField A u q =
      WithLp.toLp 2 (A q *ᵥ (periodicGradL2 d 1 u q).ofLp) := by rfl

/-- Weak solution predicate for the periodic elliptic problem $-\mathrm{div}(A \nabla u) = f$
with zero mean on $\mathbb{T}^d$. -/
def IsPeriodicEllipticSol {d : ℕ}
    (A : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (f : PeriodicSobolev d 1 1 →L[ℝ] ℝ) (u : PeriodicSobolev d 1 1) : Prop :=
  u ∈ periodicZeroMeanSubspace d 1 1 ∧
    ∀ v : PeriodicSobolev d 1 1, periodicEllipticForm A u v = f v

@[simp]
theorem isPeriodicEllipticSol_iff {d : ℕ}
    (A : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (f : PeriodicSobolev d 1 1 →L[ℝ] ℝ) (u : PeriodicSobolev d 1 1) :
    IsPeriodicEllipticSol A f u ↔
      u ∈ periodicZeroMeanSubspace d 1 1 ∧
        ∀ v : PeriodicSobolev d 1 1, periodicEllipticForm A u v = f v := Iff.rfl

private theorem dotProduct_mulVec_symm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (ξ η : Fin d → ℝ) :
    ξ ⬝ᵥ (M *ᵥ η) = η ⬝ᵥ (M *ᵥ ξ) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]

private theorem abs_dotProduct_mulVec_le_of_mem_elliptic {d : ℕ} {a b : ℝ} (hb : 0 < b)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ Matrix.EllipticMatrixSet (Fin d) a b)
    (ξ η : EuclideanSpace ℝ (Fin d)) :
    |ξ.ofLp ⬝ᵥ (M *ᵥ η.ofLp)| ≤ (b⁻¹ / 2) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) := by
  obtain ⟨hpsd, hbound⟩ := (Matrix.mem_ellipticMatrixSet_pos_right_iff hb).mp hM
  have hsymm : M.IsSymm := hpsd.isHermitian
  have hQξ := (hbound ξ).2
  have hQη := (hbound η).2
  have hsub : 0 ≤ (ξ.ofLp - η.ofLp) ⬝ᵥ (M *ᵥ (ξ.ofLp - η.ofLp)) := by
    simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg (ξ.ofLp - η.ofLp)
  have hadd : 0 ≤ (ξ.ofLp + η.ofLp) ⬝ᵥ (M *ᵥ (ξ.ofLp + η.ofLp)) := by
    simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg (ξ.ofLp + η.ofLp)
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_mulVec_symm hsymm η.ofLp ξ.ofLp] at hsub
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_mulVec_symm hsymm η.ofLp ξ.ofLp] at hadd
  rw [abs_le]
  constructor <;> linarith

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr
      fun x ↦ by simp [Finset.sum_insert ha]

private theorem aestronglyMeasurable_quad {d : ℕ}
    {A : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA : AEStronglyMeasurable A volume)
    {g₁ g₂ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg₁ : AEStronglyMeasurable g₁ volume) (hg₂ : AEStronglyMeasurable g₂ volume) :
    AEStronglyMeasurable (fun q ↦ (g₁ q).ofLp ⬝ᵥ (A q *ᵥ (g₂ q).ofLp)) volume := by
  have hF : Continuous (fun p : Matrix (Fin d) (Fin d) ℝ ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p.2.1.ofLp ⬝ᵥ (p.1 *ᵥ p.2.2.ofLp)) := by
    have hcont : Continuous (fun p : Matrix (Fin d) (Fin d) ℝ ×
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ∑ i : Fin d, p.2.1.ofLp i * ∑ j : Fin d, p.1 i j * p.2.2.ofLp j) := by
      refine continuous_finset_sum_real Finset.univ fun i _ ↦ Continuous.mul ?_ ?_
      · exact (EuclideanSpace.proj i).continuous.comp (continuous_fst.comp continuous_snd)
      · refine continuous_finset_sum_real Finset.univ fun j _ ↦ Continuous.mul ?_ ?_
        · exact ((continuous_apply j).comp
            (continuous_apply i : Continuous fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i)).comp
            continuous_fst
        · exact (EuclideanSpace.proj j).continuous.comp (continuous_snd.comp continuous_snd)
    convert hcont using 1
    ext ⟨M, ξ, η⟩; simp [dotProduct, Matrix.mulVec]
  exact hF.comp_aestronglyMeasurable (hA.prodMk (hg₁.prodMk hg₂))

private theorem integrable_quad_of_mem_periodicEllipticField {d : ℕ} {a b : ℝ} (hb : 0 < b)
    {A : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA : A ∈ PeriodicEllipticField d a b)
    {g₁ g₂ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg₁ : MemLp g₁ 2 volume) (hg₂ : MemLp g₂ 2 volume) :
    Integrable (fun q ↦ (g₁ q).ofLp ⬝ᵥ (A q *ᵥ (g₂ q).ofLp)) volume := by
  rw [mem_periodicEllipticField_iff] at hA
  refine (((hg₁.norm.integrable_sq).add (hg₂.norm.integrable_sq)).const_mul (b⁻¹ / 2)).mono'
    (aestronglyMeasurable_quad hA.1 hg₁.aestronglyMeasurable hg₂.aestronglyMeasurable) ?_
  filter_upwards [hA.2] with q hq
  rw [Real.norm_eq_abs]
  exact abs_dotProduct_mulVec_le_of_mem_elliptic hb hq (g₁ q) (g₂ q)

private theorem memLp_periodicGradL2_vol {d : ℕ} (u : PeriodicSobolev d 1 1) :
    MemLp (fun q ↦ periodicGradL2 d 1 u q) 2 (volume : Measure (UnitAddTorus (Fin d))) := by
  simpa [periodicBoxMeasure_one] using Lp.memLp (periodicGradL2 d 1 u)

theorem periodicEllipticForm_symm {d : ℕ}
    {A : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ᵐ q ∂(volume : Measure (UnitAddTorus (Fin d))), (A q).IsSymm)
    (u v : PeriodicSobolev d 1 1) :
    periodicEllipticForm A u v = periodicEllipticForm A v u := by
  simp only [periodicEllipticForm_apply]
  refine integral_congr_ae (hA.mono fun _ hq ↦ dotProduct_mulVec_symm hq _ _)

theorem periodicEllipticForm_add_left {d : ℕ} {a b : ℝ} (hb : 0 < b)
    {A : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA : A ∈ PeriodicEllipticField d a b)
    (u₁ u₂ v : PeriodicSobolev d 1 1) :
    periodicEllipticForm A (u₁ + u₂) v =
      periodicEllipticForm A u₁ v + periodicEllipticForm A u₂ v := by
  simp only [periodicEllipticForm_apply]
  have hadd : ∀ᵐ q ∂(volume : Measure (UnitAddTorus (Fin d))),
      periodicGradL2 d 1 (u₁ + u₂) q = periodicGradL2 d 1 u₁ q + periodicGradL2 d 1 u₂ q := by
    rw [map_add, ← ae_periodicBoxMeasure_one_iff]
    exact Lp.coeFn_add (periodicGradL2 d 1 u₁) (periodicGradL2 d 1 u₂)
  rw [← integral_add
    (integrable_quad_of_mem_periodicEllipticField hb hA
      (memLp_periodicGradL2_vol u₁) (memLp_periodicGradL2_vol v))
    (integrable_quad_of_mem_periodicEllipticField hb hA
      (memLp_periodicGradL2_vol u₂) (memLp_periodicGradL2_vol v))]
  refine integral_congr_ae (hadd.mono fun q hq ↦ ?_)
  dsimp only
  rw [hq, WithLp.ofLp_add, add_dotProduct]

theorem periodicEllipticForm_smul_left {d : ℕ}
    (A : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ) (u v : PeriodicSobolev d 1 1) :
    periodicEllipticForm A (c • u) v = c * periodicEllipticForm A u v := by
  simp only [periodicEllipticForm_apply]
  have hsmul : ∀ᵐ q ∂(volume : Measure (UnitAddTorus (Fin d))),
      periodicGradL2 d 1 (c • u) q = c • periodicGradL2 d 1 u q := by
    rw [map_smul, ← ae_periodicBoxMeasure_one_iff]
    exact Lp.coeFn_smul c (periodicGradL2 d 1 u)
  rw [← integral_const_mul]
  refine integral_congr_ae (hsmul.mono fun q hq ↦ ?_)
  dsimp only
  rw [hq, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]

theorem periodicEllipticForm_sub_left {d : ℕ} {a b : ℝ} (hb : 0 < b)
    {A : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA : A ∈ PeriodicEllipticField d a b)
    (u₁ u₂ v : PeriodicSobolev d 1 1) :
    periodicEllipticForm A (u₁ - u₂) v =
      periodicEllipticForm A u₁ v - periodicEllipticForm A u₂ v := by
  rw [sub_eq_add_neg, periodicEllipticForm_add_left hb hA, ← neg_one_smul ℝ u₂,
    periodicEllipticForm_smul_left]
  ring

private theorem integral_norm_sq_periodicGradL2 {d : ℕ} (u : PeriodicSobolev d 1 1) :
    ∫ q, ‖periodicGradL2 d 1 u q‖ ^ 2 = ‖periodicGradL2 d 1 u‖ ^ 2 := by
  have h1 := integral_inner_periodicGradL2_eq_periodicGradInner (d := d) (L := 1) u u
  rw [integral_periodicBoxMeasure_one] at h1
  have h2 := inner_periodicGradL2_eq_periodicGradInner (d := d) (L := 1) u u
  have h3 : (∫ q, ‖periodicGradL2 d 1 u q‖ ^ 2) =
      ∫ q, ⟪periodicGradL2 d 1 u q, periodicGradL2 d 1 u q⟫_ℝ := by
    congr 1; ext q; exact (real_inner_self_eq_norm_sq _).symm
  rw [h3, h1, ← h2, real_inner_self_eq_norm_sq]

theorem periodicEllipticForm_coercive {d : ℕ} {a b : ℝ} (hb : 0 < b)
    {A : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA : A ∈ PeriodicEllipticField d a b) (u : PeriodicSobolev d 1 1) :
    a * ‖periodicGradL2 d 1 u‖ ^ 2 ≤ periodicEllipticForm A u u := by
  rw [← integral_norm_sq_periodicGradL2 u, ← integral_const_mul, periodicEllipticForm_apply]
  refine integral_mono_ae
    ((memLp_periodicGradL2_vol u).norm.integrable_sq.const_mul a)
    (integrable_quad_of_mem_periodicEllipticField hb hA
      (memLp_periodicGradL2_vol u) (memLp_periodicGradL2_vol u)) ?_
  filter_upwards [(mem_periodicEllipticField_iff.mp hA).2] with q hq
  exact ((Matrix.mem_ellipticMatrixSet_iff.mp hq).2 (periodicGradL2 d 1 u q)).1

theorem periodicEllipticForm_coercive_H1 {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {A : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA : A ∈ PeriodicEllipticField d a b)
    {u : PeriodicSobolev d 1 1} (hu : u ∈ periodicZeroMeanSubspace d 1 1) :
    (a * (2 * Real.pi) ^ 2 / (1 + (2 * Real.pi) ^ 2)) * ‖u‖ ^ 2 ≤
      periodicEllipticForm A u u := by
  have hpoinc := periodicPoincare_zeroMeanSubspace (d := d) (L := 1) ⟨u, hu⟩
  rw [← Submodule.norm_coe, coe_periodicZeroMeanToL2, div_one] at hpoinc
  have hnorm := norm_sq_one_eq_L2_add_norm_sq_periodicGradL2 (d := d) (L := 1) u
  have hden : 0 < 1 + (2 * Real.pi) ^ 2 := by positivity
  have hgrad : ((2 * Real.pi) ^ 2 / (1 + (2 * Real.pi) ^ 2)) * ‖u‖ ^ 2 ≤
      ‖periodicGradL2 d 1 u‖ ^ 2 := by
    rw [hnorm, div_mul_eq_mul_div, div_le_iff₀ hden]; nlinarith
  calc
    (a * (2 * Real.pi) ^ 2 / (1 + (2 * Real.pi) ^ 2)) * ‖u‖ ^ 2
      = a * (((2 * Real.pi) ^ 2 / (1 + (2 * Real.pi) ^ 2)) * ‖u‖ ^ 2) := by ring
    _ ≤ a * ‖periodicGradL2 d 1 u‖ ^ 2 := mul_le_mul_of_nonneg_left hgrad ha.le
    _ ≤ periodicEllipticForm A u u := periodicEllipticForm_coercive hb hA u

private theorem eq_of_zeroMean_sub_form_eq_zero {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {A : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA : A ∈ PeriodicEllipticField d a b) {u₁ u₂ : PeriodicSobolev d 1 1}
    (hsub : u₁ - u₂ ∈ periodicZeroMeanSubspace d 1 1)
    (hform : periodicEllipticForm A (u₁ - u₂) (u₁ - u₂) = 0) : u₁ = u₂ := by
  have hcoerc := periodicEllipticForm_coercive_H1 ha hb hA hsub
  rw [hform] at hcoerc
  have hc : 0 < a * (2 * Real.pi) ^ 2 / (1 + (2 * Real.pi) ^ 2) := by positivity
  have hnorm : ‖u₁ - u₂‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hcoerc hc) (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

theorem IsPeriodicEllipticSol.unique {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {A : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA : A ∈ PeriodicEllipticField d a b)
    {f : PeriodicSobolev d 1 1 →L[ℝ] ℝ} {u₁ u₂ : PeriodicSobolev d 1 1}
    (hu₁ : IsPeriodicEllipticSol A f u₁) (hu₂ : IsPeriodicEllipticSol A f u₂) :
    u₁ = u₂ :=
  eq_of_zeroMean_sub_form_eq_zero ha hb hA (Submodule.sub_mem _ hu₁.1 hu₂.1) <| by
    rw [periodicEllipticForm_sub_left hb hA, hu₁.2 (u₁ - u₂), hu₂.2 (u₁ - u₂), sub_self]

/-! ### Section 4: Weak convergence and periodic $H$-convergence -/

/-- Weak convergence in the Hilbert space $H^1(\mathbb{T}^d)$. -/
def TendstoWeakH1 {d : ℕ}
    (u : ℕ → PeriodicSobolev d 1 1) (u₀ : PeriodicSobolev d 1 1) : Prop :=
  ∀ w : PeriodicSobolev d 1 1, Tendsto (fun k ↦ ⟪u k, w⟫_ℝ) atTop (𝓝 ⟪u₀, w⟫_ℝ)

@[simp]
theorem tendstoWeakH1_iff {d : ℕ}
    (u : ℕ → PeriodicSobolev d 1 1) (u₀ : PeriodicSobolev d 1 1) :
    TendstoWeakH1 u u₀ ↔
      ∀ w : PeriodicSobolev d 1 1, Tendsto (fun k ↦ ⟪u k, w⟫_ℝ) atTop (𝓝 ⟪u₀, w⟫_ℝ) := Iff.rfl

/-- Weak $L^2(\mathbb{T}^d; \mathbb{R}^d)$ convergence of the elliptic flux fields
$A_k \nabla u_k \rightharpoonup A_0 \nabla u_0$. -/
def TendstoWeakFluxL2 {d : ℕ}
    (A : ℕ → UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : ℕ → PeriodicSobolev d 1 1)
    (A₀ : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u₀ : PeriodicSobolev d 1 1) : Prop :=
  ∀ g : Lp (EuclideanSpace ℝ (Fin d)) 2 (periodicBoxMeasure d 1),
    Tendsto (fun k ↦ ∫ q, ⟪periodicFluxField (A k) (u k) q, g q⟫_ℝ)
      atTop (𝓝 (∫ q, ⟪periodicFluxField A₀ u₀ q, g q⟫_ℝ))

@[simp]
theorem tendstoWeakFluxL2_iff {d : ℕ}
    (A : ℕ → UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : ℕ → PeriodicSobolev d 1 1)
    (A₀ : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u₀ : PeriodicSobolev d 1 1) :
    TendstoWeakFluxL2 A u A₀ u₀ ↔
      ∀ g : Lp (EuclideanSpace ℝ (Fin d)) 2 (periodicBoxMeasure d 1),
        Tendsto (fun k ↦ ∫ q, ⟪periodicFluxField (A k) (u k) q, g q⟫_ℝ)
          atTop (𝓝 (∫ q, ⟪periodicFluxField A₀ u₀ q, g q⟫_ℝ)) := Iff.rfl

/-- Periodic $H$-convergence of a sequence of uniformly elliptic matrix fields
$A_k \in L^\infty(\mathbb{T}^d, \mathcal{M}_{a,b})$ to a homogenized limit $\overline{A}$. -/
def PeriodicHConverges {d : ℕ} (a b : ℝ)
    (A : ℕ → UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Abar : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ k, A k ∈ PeriodicEllipticField d a b) ∧
    Abar ∈ PeriodicEllipticField d a b ∧
    ∀ f : PeriodicSobolev d 1 1 →L[ℝ] ℝ, IsPeriodicDualZeroMean f →
      ∀ (u : ℕ → PeriodicSobolev d 1 1) (u₀ : PeriodicSobolev d 1 1),
        (∀ k, IsPeriodicEllipticSol (A k) f (u k)) →
        IsPeriodicEllipticSol Abar f u₀ →
        TendstoWeakH1 u u₀ ∧ TendstoWeakFluxL2 A u Abar u₀

@[simp]
theorem periodicHConverges_iff {d : ℕ} (a b : ℝ)
    (A : ℕ → UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Abar : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    PeriodicHConverges a b A Abar ↔
      (∀ k, A k ∈ PeriodicEllipticField d a b) ∧
        Abar ∈ PeriodicEllipticField d a b ∧
        ∀ f : PeriodicSobolev d 1 1 →L[ℝ] ℝ, IsPeriodicDualZeroMean f →
          ∀ (u : ℕ → PeriodicSobolev d 1 1) (u₀ : PeriodicSobolev d 1 1),
            (∀ k, IsPeriodicEllipticSol (A k) f (u k)) →
            IsPeriodicEllipticSol Abar f u₀ →
            TendstoWeakH1 u u₀ ∧ TendstoWeakFluxL2 A u Abar u₀ := Iff.rfl

theorem periodicHConverges_const {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {A₀ : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA₀ : A₀ ∈ PeriodicEllipticField d a b) :
    PeriodicHConverges a b (fun _ ↦ A₀) A₀ := by
  rw [periodicHConverges_iff]
  refine ⟨fun _ ↦ hA₀, hA₀, fun f _ u u₀ hu hu₀ ↦ ?_⟩
  have heq : ∀ k, u k = u₀ := fun k ↦ (hu k).unique ha hb hA₀ hu₀
  rw [tendstoWeakH1_iff, tendstoWeakFluxL2_iff]
  exact ⟨fun w ↦ by simp [heq], fun g ↦ by simp [heq]⟩

/-! ### Section 5: Periodic cell problem, homogenized matrix, and weighted eigenpairs -/

/-- Weak formulation of the periodic cell problem $-\mathrm{div}(A (e_i + \nabla w_i)) = 0$
with zero mean on $\mathbb{T}^d$. -/
def IsPeriodicCellCorrector {d : ℕ}
    (A : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (i : Fin d) (w : PeriodicSobolev d 1 1) : Prop :=
  w ∈ periodicZeroMeanSubspace d 1 1 ∧
    ∀ v : PeriodicSobolev d 1 1,
      ∫ q, (periodicGradL2 d 1 v q).ofLp ⬝ᵥ
        (A q *ᵥ (EuclideanSpace.basisFun (Fin d) ℝ i + periodicGradL2 d 1 w q).ofLp) = 0

@[simp]
theorem isPeriodicCellCorrector_iff {d : ℕ}
    (A : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (i : Fin d) (w : PeriodicSobolev d 1 1) :
    IsPeriodicCellCorrector A i w ↔
      w ∈ periodicZeroMeanSubspace d 1 1 ∧
        ∀ v : PeriodicSobolev d 1 1,
          ∫ q, (periodicGradL2 d 1 v q).ofLp ⬝ᵥ
            (A q *ᵥ (EuclideanSpace.basisFun (Fin d) ℝ i +
              periodicGradL2 d 1 w q).ofLp) = 0 := Iff.rfl

/-- The $(i, j)$ entry of the homogenized matrix associated to a matrix field $A$ and a family
of cell correctors $w : \mathrm{Fin}\,d \to H^1(\mathbb{T}^d)$. -/
noncomputable def homogenizedMatrixEntry {d : ℕ}
    (A : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (w : Fin d → PeriodicSobolev d 1 1) (i j : Fin d) : ℝ :=
  ∫ q, (EuclideanSpace.basisFun (Fin d) ℝ i + periodicGradL2 d 1 (w i) q).ofLp ⬝ᵥ
    (A q *ᵥ (EuclideanSpace.basisFun (Fin d) ℝ j + periodicGradL2 d 1 (w j) q).ofLp)

theorem homogenizedMatrixEntry_def {d : ℕ}
    (A : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (w : Fin d → PeriodicSobolev d 1 1) :
    homogenizedMatrixEntry A w = fun i j ↦
      ∫ q, (EuclideanSpace.basisFun (Fin d) ℝ i + periodicGradL2 d 1 (w i) q).ofLp ⬝ᵥ
        (A q *ᵥ (EuclideanSpace.basisFun (Fin d) ℝ j +
          periodicGradL2 d 1 (w j) q).ofLp) := by rfl

@[simp]
theorem homogenizedMatrixEntry_apply {d : ℕ}
    (A : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (w : Fin d → PeriodicSobolev d 1 1) (i j : Fin d) :
    homogenizedMatrixEntry A w i j =
      ∫ q, (EuclideanSpace.basisFun (Fin d) ℝ i + periodicGradL2 d 1 (w i) q).ofLp ⬝ᵥ
        (A q *ᵥ (EuclideanSpace.basisFun (Fin d) ℝ j +
          periodicGradL2 d 1 (w j) q).ofLp) := by rfl

/-- The effective homogenized matrix $\overline{A}$ associated to $A$ and cell correctors $w$. -/
noncomputable def homogenizedMatrix {d : ℕ}
    (A : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (w : Fin d → PeriodicSobolev d 1 1) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of (homogenizedMatrixEntry A w)

theorem homogenizedMatrix_def {d : ℕ}
    (A : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (w : Fin d → PeriodicSobolev d 1 1) :
    homogenizedMatrix A w = Matrix.of (homogenizedMatrixEntry A w) := by rfl

@[simp]
theorem homogenizedMatrix_apply {d : ℕ}
    (A : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (w : Fin d → PeriodicSobolev d 1 1) (i j : Fin d) :
    homogenizedMatrix A w i j = homogenizedMatrixEntry A w i j := by rfl

/-- Weak eigenpair predicate for the weighted periodic elliptic problem
$-\mathrm{div}(A \nabla u) = \lambda \rho u$ normalized by $\|u\|_{L^2(\mathbb{T}^d)}^2 = 1$. -/
def IsPeriodicWeightedEigenpair {d : ℕ}
    (A : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ρ : UnitAddTorus (Fin d) → ℝ) (lam : ℝ) (u : PeriodicSobolev d 1 1) : Prop :=
  (∫ q, (PeriodicSobolev.toL2 u q) ^ 2 = 1) ∧
    ∀ v : PeriodicSobolev d 1 1,
      periodicEllipticForm A u v =
        lam * ∫ q, ρ q * PeriodicSobolev.toL2 u q * PeriodicSobolev.toL2 v q

@[simp]
theorem isPeriodicWeightedEigenpair_iff {d : ℕ}
    (A : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ρ : UnitAddTorus (Fin d) → ℝ) (lam : ℝ) (u : PeriodicSobolev d 1 1) :
    IsPeriodicWeightedEigenpair A ρ lam u ↔
      (∫ q, (PeriodicSobolev.toL2 u q) ^ 2 = 1) ∧
        ∀ v : PeriodicSobolev d 1 1,
          periodicEllipticForm A u v =
            lam * ∫ q, ρ q * PeriodicSobolev.toL2 u q * PeriodicSobolev.toL2 v q := Iff.rfl

private theorem integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr
      (Eventually.of_forall fun x ↦ by simp [Finset.sum_insert ha])

private theorem integral_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem integral_periodicPartialDerivL2_eq_zero {d : ℕ} (j : Fin d)
    (v : PeriodicSobolev d 1 1) :
    ∫ q, periodicPartialDerivL2 d 1 j v q = 0 := by
  have hzm : IsPeriodicZeroMean (periodicPartialDerivL2 d 1 j v) := by
    rw [periodicPartialDerivL2_apply]
    exact isPeriodicZeroMean_periodicPartialDeriv j v
  rw [isPeriodicZeroMean_def,
    periodicMean_eq_inv_mul_integral (by norm_num : (0 : ℝ) < 1),
    integral_periodicBoxMeasure_one] at hzm
  simpa using hzm

private theorem ae_periodicGradL2_zero {d : ℕ} :
    ∀ᵐ q ∂(volume : Measure (UnitAddTorus (Fin d))),
      periodicGradL2 d 1 (0 : PeriodicSobolev d 1 1) q = 0 := by
  rw [map_zero, ← ae_periodicBoxMeasure_one_iff]
  exact Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2 (periodicBoxMeasure d 1)

theorem isPeriodicCellCorrector_const_zero {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    IsPeriodicCellCorrector (fun _ ↦ M) i 0 := by
  rw [isPeriodicCellCorrector_iff]
  refine ⟨Submodule.zero_mem _, fun v ↦ ?_⟩
  let c : Fin d → ℝ := M *ᵥ (EuclideanSpace.basisFun (Fin d) ℝ i).ofLp
  have hgrad : ∀ᵐ q ∂(volume : Measure (UnitAddTorus (Fin d))),
      ∀ j : Fin d, periodicGradL2 d 1 v q j = periodicPartialDerivL2 d 1 j v q := by
    rw [← ae_periodicBoxMeasure_one_iff]; exact periodicGradL2_apply_ae v
  have hint : ∀ j : Fin d, Integrable (fun q ↦ periodicPartialDerivL2 d 1 j v q * c j) volume := by
    intro j
    have hmem : MemLp (fun q ↦ periodicPartialDerivL2 d 1 j v q) 2 volume := by
      simpa [periodicBoxMeasure_one] using Lp.memLp (periodicPartialDerivL2 d 1 j v)
    exact (hmem.integrable one_le_two).mul_const (c j)
  calc
    ∫ q, (periodicGradL2 d 1 v q).ofLp ⬝ᵥ
        (M *ᵥ (EuclideanSpace.basisFun (Fin d) ℝ i +
          periodicGradL2 d 1 (0 : PeriodicSobolev d 1 1) q).ofLp)
      = ∫ q, ∑ j : Fin d, periodicPartialDerivL2 d 1 j v q * c j := by
          refine integral_congr_ae ?_
          filter_upwards [ae_periodicGradL2_zero, hgrad] with q hq0 hqg
          rw [hq0, add_zero]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [← hqg j]
    _ = ∑ j : Fin d, (∫ q, periodicPartialDerivL2 d 1 j v q) * c j := by
          rw [integral_finset_sum_real Finset.univ fun j _ ↦ hint j]
          exact Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _
    _ = 0 := by
          simp only [integral_periodicPartialDerivL2_eq_zero, zero_mul, Finset.sum_const_zero]

theorem homogenizedMatrix_const_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    homogenizedMatrix (fun _ ↦ M) (fun _ ↦ 0) = M := by
  ext i j
  rw [homogenizedMatrix_apply, homogenizedMatrixEntry_apply]
  have hconst : (fun q : UnitAddTorus (Fin d) ↦
      (EuclideanSpace.basisFun (Fin d) ℝ i +
        periodicGradL2 d 1 (0 : PeriodicSobolev d 1 1) q).ofLp ⬝ᵥ
      (M *ᵥ (EuclideanSpace.basisFun (Fin d) ℝ j +
        periodicGradL2 d 1 (0 : PeriodicSobolev d 1 1) q).ofLp)) =ᵐ[volume]
      fun _ ↦ M i j := by
    filter_upwards [ae_periodicGradL2_zero] with q hq
    rw [hq, add_zero, add_zero]
    simp [EuclideanSpace.basisFun_apply, dotProduct, Matrix.mulVec]
  rw [integral_congr_ae hconst, integral_const]; simp

theorem IsPeriodicCellCorrector.unique {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {A : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA : A ∈ PeriodicEllipticField d a b)
    {i : Fin d} {w₁ w₂ : PeriodicSobolev d 1 1}
    (hw₁ : IsPeriodicCellCorrector A i w₁) (hw₂ : IsPeriodicCellCorrector A i w₂) :
    w₁ = w₂ := by
  let v := w₁ - w₂
  have hint_e : Integrable (fun q ↦ (periodicGradL2 d 1 v q).ofLp ⬝ᵥ
      (A q *ᵥ (EuclideanSpace.basisFun (Fin d) ℝ i).ofLp)) volume :=
    integrable_quad_of_mem_periodicEllipticField hb hA
      (memLp_periodicGradL2_vol v) (memLp_const _)
  have hsplit : ∀ w : PeriodicSobolev d 1 1,
      ∫ q, (periodicGradL2 d 1 v q).ofLp ⬝ᵥ
        (A q *ᵥ (EuclideanSpace.basisFun (Fin d) ℝ i + periodicGradL2 d 1 w q).ofLp) =
      (∫ q, (periodicGradL2 d 1 v q).ofLp ⬝ᵥ
        (A q *ᵥ (EuclideanSpace.basisFun (Fin d) ℝ i).ofLp)) + periodicEllipticForm A v w := by
    intro w
    have hfun : (fun q ↦ (periodicGradL2 d 1 v q).ofLp ⬝ᵥ
        (A q *ᵥ (EuclideanSpace.basisFun (Fin d) ℝ i + periodicGradL2 d 1 w q).ofLp)) =
      fun q ↦ (periodicGradL2 d 1 v q).ofLp ⬝ᵥ
        (A q *ᵥ (EuclideanSpace.basisFun (Fin d) ℝ i).ofLp) +
        (periodicGradL2 d 1 v q).ofLp ⬝ᵥ (A q *ᵥ (periodicGradL2 d 1 w q).ofLp) := by
      ext q; rw [WithLp.ofLp_add, Matrix.mulVec_add, dotProduct_add]
    rw [hfun, integral_add hint_e (integrable_quad_of_mem_periodicEllipticField hb hA
      (memLp_periodicGradL2_vol v) (memLp_periodicGradL2_vol w)), periodicEllipticForm_apply]
  have h1 := hw₁.2 v; rw [hsplit w₁] at h1
  have h2 := hw₂.2 v; rw [hsplit w₂] at h2
  have hsymm : ∀ᵐ q ∂(volume : Measure (UnitAddTorus (Fin d))), (A q).IsSymm :=
    (mem_periodicEllipticField_iff.mp hA).2.mono fun _ hq ↦
      (Matrix.mem_ellipticMatrixSet_iff.mp hq).1.isHermitian
  refine eq_of_zeroMean_sub_form_eq_zero ha hb hA (Submodule.sub_mem _ hw₁.1 hw₂.1) ?_
  rw [periodicEllipticForm_sub_left hb hA,
    periodicEllipticForm_symm hsymm w₁ (w₁ - w₂),
    periodicEllipticForm_symm hsymm w₂ (w₁ - w₂)]
  linarith

/-! ### Section 6: Positive and negative carrier witnesses -/

/-- Positive witness: the constant matrix field $2 I_1$ belongs to
$L^\infty(\mathbb{T}^1, \mathcal{M}_{1, 1/2})$, its constant sequence $H$-converges to itself,
and its homogenized matrix equals $2 I_1$. -/
theorem periodicHConverges_const_two_witness :
    PeriodicHConverges 1 (1 / 2)
      (fun _ _ ↦ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
    homogenizedMatrix
      (fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ ↦ 0) = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hmem : (fun _ : UnitAddTorus (Fin 1) ↦ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∈
      PeriodicEllipticField 1 1 (1 / 2) := by
    rw [PeriodicEllipticField.const_mem_iff, Matrix.mem_ellipticMatrixSet_smul_one_iff]
    norm_num
  exact ⟨periodicHConverges_const (by norm_num) (by norm_num) hmem,
    homogenizedMatrix_const_zero _⟩

private theorem periodicEllipticForm_one_eq_inner {d : ℕ} (u v : PeriodicSobolev d 1 1) :
    periodicEllipticForm (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) u v =
      ⟪periodicGradL2 d 1 u, periodicGradL2 d 1 v⟫_ℝ := by
  rw [periodicEllipticForm_apply, inner_periodicGradL2_eq_periodicGradInner,
    ← integral_inner_periodicGradL2_eq_periodicGradInner, integral_periodicBoxMeasure_one]
  congr 1; ext q
  simp [Matrix.one_mulVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- Negative witness: the constant sequence $A_k \equiv I_1$ does not $H$-converge to
$2 I_1$ in $L^\infty(\mathbb{T}^1, \mathcal{M}_{1, 1/4})$. -/
theorem not_periodicHConverges_one_to_two_witness :
    ¬ PeriodicHConverges 1 (1 / 4)
      (fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  intro hH
  rw [periodicHConverges_iff] at hH
  let c : (Fin 1 → ℤ) → ℝ := fun k ↦
    if k = (fun _ ↦ (1 : ℤ)) ∨ k = (fun _ ↦ (-1 : ℤ)) then 1 else 0
  have hc : ∀ k, c (-k) = c k := fun k ↦ by
    have h1 : (-k = fun _ ↦ (1 : ℤ)) ↔ (k = fun _ ↦ (-1 : ℤ)) :=
      ⟨fun h ↦ funext fun i ↦ by have := congrFun h i; dsimp at this ⊢; omega,
       fun h ↦ funext fun i ↦ by have := congrFun h i; dsimp at this ⊢; omega⟩
    have h2 : (-k = fun _ ↦ (-1 : ℤ)) ↔ (k = fun _ ↦ (1 : ℤ)) :=
      ⟨fun h ↦ funext fun i ↦ by have := congrFun h i; dsimp at this ⊢; omega,
       fun h ↦ funext fun i ↦ by have := congrFun h i; dsimp at this ⊢; omega⟩
    simp only [c, h1, h2, or_comm]
  have hsum : Summable fun k : Fin 1 → ℤ ↦ (1 + periodicFreqSq 1 k) ^ 1 * (c k ^ 2 + 0 ^ 2) :=
    summable_of_ne_finset_zero (s := {fun _ ↦ 1, fun _ ↦ -1}) fun k hk ↦ by
      have hk' : k ≠ (fun _ ↦ (1 : ℤ)) ∧ k ≠ (fun _ ↦ (-1 : ℤ)) := by
        simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hk
      simp [c, hk'.1, hk'.2]
  let u : PeriodicSobolev 1 1 1 :=
    PeriodicSobolev.ofRealFourierCoeffs c (fun _ ↦ 0) hc (fun _ ↦ by simp) hsum
  have hu_zm : u ∈ periodicZeroMeanSubspace 1 1 1 := by
    rw [mem_periodicZeroMeanSubspace_iff, isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply,
      PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]
    have h01 : (0 : Fin 1 → ℤ) ≠ fun _ ↦ 1 := fun h ↦ by have := congrFun h 0; norm_num at this
    have h0m1 : (0 : Fin 1 → ℤ) ≠ fun _ ↦ -1 := fun h ↦ by have := congrFun h 0; norm_num at this
    simp [c, h01, h0m1]
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have hcos := congrArg (fun x : PeriodicSobolev 1 1 1 ↦ torusCosCoeff x.val (fun _ ↦ 1)) hu0
    rw [PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs, PeriodicSobolev.val_zero,
      torusCosCoeff_zero_periodic (by norm_num : (0 : ℝ) < 1)] at hcos
    simp [c] at hcos
  let f : PeriodicSobolev 1 1 1 →L[ℝ] ℝ :=
    (innerSL ℝ (periodicGradL2 1 1 u)).comp (periodicGradL2 1 1)
  have hf_zm : IsPeriodicDualZeroMean f := by rw [isPeriodicDualZeroMean_iff]; simp [f]
  have hsol₁ : IsPeriodicEllipticSol (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) f u := by
    rw [isPeriodicEllipticSol_iff]
    exact ⟨hu_zm, fun v ↦ by rw [periodicEllipticForm_one_eq_inner]; simp [f]⟩
  have hsol₂ : IsPeriodicEllipticSol
      (fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) f ((1 / 2 : ℝ) • u) := by
    rw [isPeriodicEllipticSol_iff]
    refine ⟨Submodule.smul_mem _ _ hu_zm, fun v ↦ ?_⟩
    rw [periodicEllipticForm_smul_left]
    have h2 : periodicEllipticForm (fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) u v =
        2 * periodicEllipticForm (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) u v := by
      simp only [periodicEllipticForm_apply]; rw [← integral_const_mul]
      congr 1; ext q; rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [h2, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul,
      periodicEllipticForm_one_eq_inner]
    simp [f]
  have hweak := (hH.2.2 f hf_zm (fun _ ↦ u) ((1 / 2 : ℝ) • u) (fun _ ↦ hsol₁) hsol₂).1
  rw [tendstoWeakH1_iff] at hweak
  have heq : ⟪u, u⟫_ℝ = ⟪(1 / 2 : ℝ) • u, u⟫_ℝ :=
    tendsto_nhds_unique tendsto_const_nhds (hweak u)
  rw [real_inner_smul_left] at heq
  have h0 : ⟪u, u⟫_ℝ = 0 := by linarith
  exact hu_ne (inner_self_eq_zero.mp h0)

end

end EllipticHomogenization
