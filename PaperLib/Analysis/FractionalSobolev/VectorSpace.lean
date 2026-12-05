module

public import PaperLib.Analysis.FractionalSobolev.WeightedSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.FractionalSobolev.Truncation
import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Normed.Operator.Compact.Adjoint
import TauCeti.MeasureTheory.Function.Lp.Subtype
import TauCeti.MeasureTheory.Measure.Subtype
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Vector-Valued Fractional Sobolev Spaces, Gelfand Triples, and Global Rellich--Poincaré Theory

For a finite-dimensional real inner product space `E`, target multiplicity `m : ℕ`, and fractional
order `s : ℝ`, `FractionalSobolev.VecFracSobolev E m s` models `H^s(E; ℝ^m)` as an `ℓ²`-product of
scalar `PaperLib.RealFracSobolev E s` components, equipped with its canonical `L²(E; ℝ^m)`
embedding, homogeneous fractional Dirichlet form, zero-exterior subspace
`zeroOutsideSubmodule E m s Ω`, Gelfand triple operators, global Rellich compactness, and
unconditional fractional Poincaré inequalities for **all** `0 < s` on bounded domains.

## Main declarations

* `FractionalSobolev.lpEuclideanEquivLpPi`, `FractionalSobolev.restrictL2CLM`,
  `FractionalSobolev.extendZeroL2CLM`, `FractionalSobolev.VecFracSobolev`,
  `FractionalSobolev.VecFracSobolev.coordₗᵢ`, `FractionalSobolev.VecFracSobolev.toLp`,
  `FractionalSobolev.VecFracSobolev.toLpCLM`, `FractionalSobolev.VecFracSobolev.fracDirichletForm`,
  `FractionalSobolev.VecFracSobolev.fracDirichletFormCLM`,
  `FractionalSobolev.VecFracSobolev.fracSeminormSq`,
  `FractionalSobolev.VecFracSobolev.fracSeminorm`, `FractionalSobolev.VecFracSobolev.inner_eq`,
  `FractionalSobolev.VecFracSobolev.norm_sq_eq`,
  `FractionalSobolev.VecFracSobolev.fracSeminormSq_eq_integral`,
  `FractionalSobolev.VecFracSobolev.fracSeminormSq_eq_zero_iff`,
  `FractionalSobolev.VecFracSobolev.ofCompactSupport`.
* `FractionalSobolev.VecFracSobolev.zeroOutsideSubmodule`,
  `FractionalSobolev.VecFracSobolev.zeroOutsideInclusionCLM`,
  `FractionalSobolev.VecFracSobolev.toL2DomainCLM`,
  `FractionalSobolev.VecFracSobolev.denseRange_toL2DomainCLM`,
  `FractionalSobolev.VecFracSobolev.l2ToDualCLM`,
  `FractionalSobolev.VecFracSobolev.injective_l2ToDualCLM`,
  `FractionalSobolev.VecFracSobolev.isCompactOperator_toL2DomainCLM`,
  `FractionalSobolev.VecFracSobolev.isCompactOperator_l2ToDualCLM`,
  `FractionalSobolev.VecFracSobolev.exists_toLp_norm_sq_le_fracSeminormSq_on_zeroOutside`,
  `FractionalSobolev.VecFracSobolev.exists_norm_sq_le_fracSeminormSq_on_zeroOutside`,
  `FractionalSobolev.VecFracSobolev.exists_nonzero_mem_zeroOutsideSubmodule`,
  `FractionalSobolev.VecFracSobolev.exists_not_mem_zeroOutsideSubmodule_ball`,
  `FractionalSobolev.VecFracSobolev.not_exists_poincare_on_univ`.
-/

public section
noncomputable section
namespace FractionalSobolev
open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped Distributions ENNReal InnerProductSpace NNReal Real Topology

section LpEuclidean
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {m : ℕ}
private abbrev euclProjCLM (i : Fin m) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) i

private abbrev euclSingleCLM (i : Fin m) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))

private theorem lp_norm_sq_eq_integral {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : Lp F 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun x ↦ real_inner_self_eq_norm_sq (f x))

private theorem lp_coeFn_finset_sum {F : Type*} [NormedAddCommGroup F] {ι : Type*}
    (s : Finset ι) (g : ι → Lp F 2 μ) :
    ((∑ i ∈ s, g i : Lp F 2 μ) : E → F) =ᵐ[μ] fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]; filter_upwards [Lp.coeFn_zero F 2 μ] with x hx
    simpa only [Finset.sum_empty, Pi.zero_apply] using hx
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with x hadd hsum
    rw [Finset.sum_insert ha, hadd, Pi.add_apply, hsum, Finset.sum_insert ha]

private def lpEuclideanAssemble (g : PiLp 2 (fun _ : Fin m ↦ Lp ℝ 2 μ)) :
    Lp (EuclideanSpace ℝ (Fin m)) 2 μ := ∑ i : Fin m, (euclSingleCLM i).compLpL 2 μ (g i)

private theorem lpEuclideanAssemble_ae (g : PiLp 2 (fun _ : Fin m ↦ Lp ℝ 2 μ)) :
    (lpEuclideanAssemble g : E → EuclideanSpace ℝ (Fin m)) =ᵐ[μ]
      fun x ↦ WithLp.toLp 2 (fun i : Fin m ↦ g i x) := by
  have hall : ∀ᵐ x ∂μ, ∀ i : Fin m,
      ((euclSingleCLM i).compLpL 2 μ (g i) : E → EuclideanSpace ℝ (Fin m)) x =
        g i x • EuclideanSpace.single i (1 : ℝ) :=
    ae_all_iff.mpr fun i ↦ (euclSingleCLM i).coeFn_compLpL (g i)
  filter_upwards [lp_coeFn_finset_sum Finset.univ (fun i : Fin m ↦
    (euclSingleCLM i).compLpL 2 μ (g i)), hall] with x hsum hi
  rw [lpEuclideanAssemble, hsum]; refine PiLp.ext fun j ↦ ?_
  have hcoord : ∀ s : Finset (Fin m), (∑ i ∈ s, ((euclSingleCLM i).compLpL 2 μ (g i)) x) j =
      ∑ i ∈ s, if i = j then g i x else 0 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, PiLp.add_apply, ih, hi a, PiLp.smul_apply,
        PiLp.single_apply, smul_eq_mul, Finset.sum_insert ha]
      if haj : a = j then subst haj; simp else simp [haj, Ne.symm haj]
  rw [hcoord Finset.univ, Finset.sum_ite_eq' Finset.univ j]; simp

variable (E μ m) in
/-- Canonical linear isometric equivalence between vector-valued `Lp (EuclideanSpace ℝ (Fin m)) 2 μ`
and `PiLp 2 (fun _ : Fin m ↦ Lp ℝ 2 μ)`. -/
def lpEuclideanEquivLpPi :
    Lp (EuclideanSpace ℝ (Fin m)) 2 μ ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin m ↦ Lp ℝ 2 μ) where
  toFun f := WithLp.toLp 2 (fun i : Fin m ↦ (euclProjCLM i).compLp f)
  invFun := lpEuclideanAssemble
  map_add' f₁ f₂ := PiLp.ext fun i ↦ map_add ((euclProjCLM i).compLpL 2 μ) f₁ f₂
  map_smul' c f := PiLp.ext fun i ↦ map_smul ((euclProjCLM i).compLpL 2 μ) c f
  left_inv f := Lp.ext <| by
    filter_upwards [lpEuclideanAssemble_ae
      (WithLp.toLp 2 (fun i : Fin m ↦ (euclProjCLM i).compLp f)),
      ae_all_iff.mpr fun i : Fin m ↦ (euclProjCLM i).coeFn_compLp f] with x ha hx
    exact ha.trans (PiLp.ext fun i ↦ hx i)
  right_inv g := PiLp.ext fun i ↦ Lp.ext <| by
    filter_upwards [(euclProjCLM i).coeFn_compLp (lpEuclideanAssemble g),
      lpEuclideanAssemble_ae g] with x hp ha
    rw [PiLp.toLp_apply, hp, ha, EuclideanSpace.coe_proj, PiLp.toLp_apply]
  norm_map' f := by
    have hsq : ‖WithLp.toLp 2 (fun i : Fin m ↦ (euclProjCLM i).compLp f)‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, lp_norm_sq_eq_integral]
      have hterm : ∀ i : Fin m, ‖(euclProjCLM i).compLp f‖ ^ 2 = ∫ x, (f x i) ^ 2 ∂μ := fun i ↦ by
        rw [lp_norm_sq_eq_integral]; refine integral_congr_ae ?_
        filter_upwards [(euclProjCLM i).coeFn_compLp f] with x hx
        rw [hx, EuclideanSpace.coe_proj, Real.norm_eq_abs, sq_abs]
      have hint : ∀ i : Fin m, Integrable (fun x ↦ (f x i) ^ 2) μ := fun i ↦ by
        refine ((Lp.memLp ((euclProjCLM i).compLp f)).integrable_sq).congr ?_
        filter_upwards [(euclProjCLM i).coeFn_compLp f] with x hx; rw [hx, EuclideanSpace.coe_proj]
      simp_rw [hterm]; rw [← integral_finsetSum Finset.univ fun i _ ↦ hint i]
      exact integral_congr_ae (.of_forall fun x ↦ (EuclideanSpace.real_norm_sq_eq (f x)).symm)
    exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg f))
      (le_of_sq_le_sq hsq.ge (norm_nonneg _))

@[simp, grind =] theorem lpEuclideanEquivLpPi_apply
    (f : Lp (EuclideanSpace ℝ (Fin m)) 2 μ) (i : Fin m) :
    lpEuclideanEquivLpPi E μ m f i = (EuclideanSpace.proj (𝕜 := ℝ) i).compLp f := by rfl

/-- Almost-everywhere coordinate evaluation `(f x) i =ᵐ[μ] (lpEuclideanEquivLpPi E μ m f i) x`. -/
theorem lpEuclideanEquivLpPi_ae (f : Lp (EuclideanSpace ℝ (Fin m)) 2 μ) (i : Fin m) :
    (fun x ↦ (f x) i) =ᵐ[μ] fun x ↦ (lpEuclideanEquivLpPi E μ m f i) x := by
  exact ((euclProjCLM i).coeFn_compLp' f).symm

/-- Almost-everywhere coordinate evaluation of `(lpEuclideanEquivLpPi E μ m).symm`. -/
theorem lpEuclideanEquivLpPi_symm_ae (g : PiLp 2 (fun _ : Fin m ↦ Lp ℝ 2 μ)) (i : Fin m) :
    (fun x ↦ ((lpEuclideanEquivLpPi E μ m).symm g x) i) =ᵐ[μ] fun x ↦ g i x := by
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    lpEuclideanEquivLpPi_ae ((lpEuclideanEquivLpPi E μ m).symm g) i
end LpEuclidean

section DomainL2Helpers
variable {E : Type*} [MeasureSpace E] {m : ℕ}

variable (E m) in
/-- Contractive continuous linear restriction of `L²(Ω₂; ℝ^m)` to `L²(Ω₁; ℝ^m)` when `Ω₁ ⊆ Ω₂`. -/
def restrictL2CLM {Ω₁ Ω₂ : Set E} (hsub : Ω₁ ⊆ Ω₂) :
    Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω₂) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω₁) :=
  (castLpₗᵢ (𝕜 := ℝ)
    (Measure.restrict_restrict_of_subset hsub)).toLinearIsometry.toContinuousLinearMap.comp
      (LpToLpRestrictCLM E (EuclideanSpace ℝ (Fin m)) ℝ (volume.restrict Ω₂) 2 Ω₁)

/-- Almost-everywhere evaluation of `restrictL2CLM` on `volume.restrict Ω₁`. -/
theorem restrictL2CLM_ae {Ω₁ Ω₂ : Set E} (hsub : Ω₁ ⊆ Ω₂)
    (f : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω₂)) :
    (restrictL2CLM E m hsub f : E → EuclideanSpace ℝ (Fin m)) =ᵐ[volume.restrict Ω₁] f := by
  let g := LpToLpRestrictCLM E (EuclideanSpace ℝ (Fin m)) ℝ (volume.restrict Ω₂) 2 Ω₁ f
  let S : Set E := {x | ¬ (g : E → EuclideanSpace ℝ (Fin m)) x = f x}
  have hsub_eq := Measure.restrict_restrict_of_subset (μ := (volume : Measure E)) hsub
  have h1 : (volume.restrict Ω₁) S = 0 := (congrFun (congrArg DFunLike.coe hsub_eq.symm) S).trans
    (ae_iff.mp (LpToLpRestrictCLM_coeFn ℝ Ω₁ f))
  refine ae_iff.mpr (Eq.trans ?_ h1)
  congr 1; ext x; exact not_congr (Eq.congr_left (coeFn_castLpₗᵢ hsub_eq g x))

/-- Norm contraction `‖restrictL2CLM E m hsub f‖ ≤ ‖f‖`. -/
theorem norm_restrictL2CLM_le {Ω₁ Ω₂ : Set E} (hsub : Ω₁ ⊆ Ω₂)
    (f : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω₂)) :
    ‖restrictL2CLM E m hsub f‖ ≤ ‖f‖ := by
  change ‖castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_restrict_of_subset hsub)
    (LpToLpRestrictCLM E (EuclideanSpace ℝ (Fin m)) ℝ (volume.restrict Ω₂) 2 Ω₁ f)‖ ≤ ‖f‖
  rw [LinearIsometryEquiv.norm_map]; exact norm_Lp_toLp_restrict_le Ω₁ f

variable (E m) in
/-- Isometric continuous linear extension by zero from `L²(Ω₁; ℝ^m)` to `L²(Ω₂; ℝ^m)` when
`MeasurableSet Ω₁` and `Ω₁ ⊆ Ω₂`. -/
def extendZeroL2CLM {Ω₁ Ω₂ : Set E} (hΩ₁ : MeasurableSet Ω₁) (hsub : Ω₁ ⊆ Ω₂) :
    Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω₁) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω₂) :=
  (extendByZeroLpₗᵢ ℝ (volume : Measure E) hΩ₁.nullMeasurableSet hsub).toContinuousLinearMap

/-- Almost-everywhere indicator formula for `extendZeroL2CLM` on `volume.restrict Ω₂`. -/
theorem extendZeroL2CLM_ae {Ω₁ Ω₂ : Set E} (hΩ₁ : MeasurableSet Ω₁) (hsub : Ω₁ ⊆ Ω₂)
    (f : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω₁)) :
    (extendZeroL2CLM E m hΩ₁ hsub f : E → EuclideanSpace ℝ (Fin m)) =ᵐ[volume.restrict Ω₂]
      Ω₁.indicator f := coeFn_extendByZeroLpₗᵢ ℝ hΩ₁.nullMeasurableSet hsub f

/-- `extendZeroL2CLM` preserves the `L²` norm identically. -/
@[simp, grind =] theorem norm_extendZeroL2CLM {Ω₁ Ω₂ : Set E} (hΩ₁ : MeasurableSet Ω₁)
    (hsub : Ω₁ ⊆ Ω₂) (f : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω₁)) :
    ‖extendZeroL2CLM E m hΩ₁ hsub f‖ = ‖f‖ :=
  (extendByZeroLpₗᵢ ℝ (volume : Measure E) hΩ₁.nullMeasurableSet hsub).norm_map f

/-- `extendZeroL2CLM` preserves `L²` inner products identically. -/
@[simp, grind =] theorem inner_extendZeroL2CLM {Ω₁ Ω₂ : Set E} (hΩ₁ : MeasurableSet Ω₁)
    (hsub : Ω₁ ⊆ Ω₂) (f g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω₁)) :
    ⟪extendZeroL2CLM E m hΩ₁ hsub f, extendZeroL2CLM E m hΩ₁ hsub g⟫_ℝ = ⟪f, g⟫_ℝ :=
  (extendByZeroLpₗᵢ ℝ (volume : Measure E) hΩ₁.nullMeasurableSet hsub).inner_map_map f g

/-- Restricting a zero-extended `L²(Ω₁; ℝ^m)` element back to `Ω₁` recovers it. -/
@[simp, grind =] theorem restrictL2CLM_extendZeroL2CLM {Ω₁ Ω₂ : Set E} (hΩ₁ : MeasurableSet Ω₁)
    (hsub : Ω₁ ⊆ Ω₂) (f : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω₁)) :
    restrictL2CLM E m hsub (extendZeroL2CLM E m hΩ₁ hsub f) = f :=
  Lp.ext <| (restrictL2CLM_ae hsub _).trans
    (coeFn_extendByZeroLpₗᵢ_restrict ℝ hΩ₁.nullMeasurableSet hsub f)
end DomainL2Helpers

/-- The vector-valued real fractional Sobolev Hilbert space `H^s(E; ℝ^m)` of order `s : ℝ` and
target dimension `m : ℕ`, consisting of `ℓ²`-tuples of scalar `RealFracSobolev E s` components. -/
@[ext] structure VecFracSobolev (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (m : ℕ) (s : ℝ) where
  /-- The `ℓ²`-tuple of scalar fractional Sobolev coordinate functions. -/
  coord : PiLp 2 (fun _ : Fin m ↦ RealFracSobolev E s)

namespace VecFracSobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section AlgebraicAndHilbert
variable {m : ℕ} {s : ℝ}

/-- The coordinate map `coord` is injective. -/
theorem coord_injective : Function.Injective (coord (E := E) (m := m) (s := s)) :=
  fun _ _ h ↦ VecFracSobolev.ext h

/-- Zero element of `VecFracSobolev E m s`. -/
instance instZero : Zero (VecFracSobolev E m s) where zero := ⟨0⟩

/-- Addition on `VecFracSobolev E m s`. -/
instance instAdd : Add (VecFracSobolev E m s) where add u v := ⟨u.coord + v.coord⟩

/-- Negation on `VecFracSobolev E m s`. -/
instance instNeg : Neg (VecFracSobolev E m s) where neg u := ⟨-u.coord⟩

/-- Subtraction on `VecFracSobolev E m s`. -/
instance instSub : Sub (VecFracSobolev E m s) where sub u v := ⟨u.coord - v.coord⟩

/-- Real scalar multiplication on `VecFracSobolev E m s`. -/
instance instSMulReal : SMul ℝ (VecFracSobolev E m s) where smul c u := ⟨c • u.coord⟩

/-- Natural scalar multiplication on `VecFracSobolev E m s`. -/
instance instSMulNat : SMul ℕ (VecFracSobolev E m s) where smul n u := ⟨n • u.coord⟩

/-- Integer scalar multiplication on `VecFracSobolev E m s`. -/
instance instSMulInt : SMul ℤ (VecFracSobolev E m s) where smul n u := ⟨n • u.coord⟩

@[simp, grind =] theorem coord_zero : (0 : VecFracSobolev E m s).coord = 0 := by rfl

@[simp, grind =] theorem coord_add (u v : VecFracSobolev E m s) :
    (u + v).coord = u.coord + v.coord := by rfl

@[simp, grind =] theorem coord_neg (u : VecFracSobolev E m s) : (-u).coord = -u.coord := by rfl

@[simp, grind =] theorem coord_sub (u v : VecFracSobolev E m s) :
    (u - v).coord = u.coord - v.coord := by rfl

@[simp, grind =] theorem coord_smul (c : ℝ) (u : VecFracSobolev E m s) :
    (c • u).coord = c • u.coord := by rfl

/-- Additive commutative group structure on `VecFracSobolev E m s`. -/
instance instAddCommGroup : AddCommGroup (VecFracSobolev E m s) :=
  fast_instance% coord_injective.addCommGroup _ coord_zero coord_add coord_neg coord_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `VecFracSobolev E m s`. -/
instance instModuleReal : Module ℝ (VecFracSobolev E m s) :=
  fast_instance% coord_injective.module ℝ
    { toFun := coord, map_zero' := coord_zero, map_add' := coord_add } coord_smul

/-- Real inner product space core on `VecFracSobolev E m s` induced by `coord`. -/
abbrev innerCore : InnerProductSpace.Core ℝ (VecFracSobolev E m s) where
  inner u v := ⟪u.coord, v.coord⟫_ℝ
  conj_inner_symm u v := by simp only [conj_trivial, real_inner_comm]
  re_inner_nonneg _ := by simp only [RCLike.re_to_real]; exact real_inner_self_nonneg
  definite _ hu := coord_injective (inner_self_eq_zero.mp hu)
  add_left u v w := inner_add_left u.coord v.coord w.coord
  smul_left u v r := inner_smul_left u.coord v.coord r

/-- Normed additive commutative group structure on `VecFracSobolev E m s`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (VecFracSobolev E m s) :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore)

/-- Real Hilbert inner product space structure on `VecFracSobolev E m s`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (VecFracSobolev E m s) :=
  fast_instance% InnerProductSpace.ofCore innerCore.toCore

/-- Canonical linear isometric equivalence with `PiLp 2 (fun _ : Fin m ↦ RealFracSobolev E s)`. -/
def coordₗᵢ : VecFracSobolev E m s ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin m ↦ RealFracSobolev E s) where
  toFun := coord; invFun c := ⟨c⟩; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' _ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]; rfl

@[simp, grind =] theorem coordₗᵢ_apply (u : VecFracSobolev E m s) : coordₗᵢ u = u.coord := by rfl

@[simp, grind =] theorem coordₗᵢ_symm_apply (c : PiLp 2 (fun _ : Fin m ↦ RealFracSobolev E s)) :
    (coordₗᵢ.symm c).coord = c := by rfl

private theorem norm_sq_coord (u : VecFracSobolev E m s) : ‖u‖ ^ 2 = ∑ i : Fin m, ‖u.coord i‖ ^ 2 :=
  by rw [← coordₗᵢ.norm_map u, PiLp.norm_sq_eq_of_L2, coordₗᵢ_apply]

/-- `VecFracSobolev E m s` is a complete real Hilbert space for every `m : ℕ` and `s : ℝ`. -/
instance instCompleteSpace : CompleteSpace (VecFracSobolev E m s) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete
    ((coordₗᵢ (E := E) (m := m) (s := s)).isometry.uniformContinuous.comp_cauchySeq hu)
  exact ⟨coordₗᵢ.symm c,
    ((coordₗᵢ.symm.continuous.tendsto c).comp hc).congr fun n ↦ coordₗᵢ.symm_apply_apply (u n)⟩

/-- The underlying vector-valued `L²` function in `Lp (EuclideanSpace ℝ (Fin m)) 2 volume`. -/
def toLp (u : VecFracSobolev E m s) : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure E) :=
  (lpEuclideanEquivLpPi E (volume : Measure E) m).symm
    (WithLp.toLp 2 (fun i : Fin m ↦ (u.coord i).toLp))

/-- Definitional formula for `VecFracSobolev.toLp`. -/
theorem toLp_def (u : VecFracSobolev E m s) :
    u.toLp = (lpEuclideanEquivLpPi E (volume : Measure E) m).symm
      (WithLp.toLp 2 (fun i : Fin m ↦ (u.coord i).toLp)) := by rfl

@[simp, grind =] theorem toLp_zero : (0 : VecFracSobolev E m s).toLp = 0 := by
  rw [toLp_def, show WithLp.toLp 2 (fun i : Fin m ↦ ((0 : VecFracSobolev E m s).coord i).toLp) = 0
    from PiLp.ext fun _ ↦ by simp, map_zero]

@[simp, grind =] theorem toLp_add (u v : VecFracSobolev E m s) :
    (u + v).toLp = u.toLp + v.toLp := by
  rw [toLp_def, toLp_def, toLp_def, ← map_add]; exact congrArg _ (PiLp.ext fun _ ↦ by simp)

@[simp, grind =] theorem toLp_neg (u : VecFracSobolev E m s) : (-u).toLp = -u.toLp := by
  rw [toLp_def, toLp_def, ← map_neg]; exact congrArg _ (PiLp.ext fun _ ↦ by simp)

@[simp, grind =] theorem toLp_sub (u v : VecFracSobolev E m s) :
    (u - v).toLp = u.toLp - v.toLp := by
  rw [toLp_def, toLp_def, toLp_def, ← map_sub]; exact congrArg _ (PiLp.ext fun _ ↦ by simp)

@[simp, grind =] theorem toLp_smul (c : ℝ) (u : VecFracSobolev E m s) :
    (c • u).toLp = c • u.toLp := by
  rw [toLp_def, toLp_def, ← map_smul]; exact congrArg _ (PiLp.ext fun _ ↦ by simp)

/-- `VecFracSobolev.toLp` is injective. -/
theorem toLp_injective : Function.Injective (toLp (E := E) (m := m) (s := s)) := fun _ _ h ↦
  VecFracSobolev.ext <| PiLp.ext fun i ↦ RealFracSobolev.toLp_injective <| by
    simpa only [toLp_def, LinearIsometryEquiv.apply_symm_apply, PiLp.toLp_apply] using
      congrArg (fun f ↦ lpEuclideanEquivLpPi E (volume : Measure E) m f i) h

/-- Almost-everywhere coordinate evaluation `(u.toLp x) i =ᵐ[volume] (u.coord i).toLp x`. -/
theorem toLp_coord_ae (u : VecFracSobolev E m s) (i : Fin m) :
    (fun x : E ↦ (u.toLp x) i) =ᵐ[volume] fun x : E ↦ (u.coord i).toLp x := by
  rw [toLp_def]; exact lpEuclideanEquivLpPi_symm_ae _ i

/-- Squared `L²` norm identity `‖u.toLp‖ ^ 2 = ∑ i : Fin m, ‖(u.coord i).toLp‖ ^ 2`. -/
theorem norm_toLp_sq (u : VecFracSobolev E m s) :
    ‖u.toLp‖ ^ 2 = ∑ i : Fin m, ‖(u.coord i).toLp‖ ^ 2 := by
  rw [toLp_def, LinearIsometryEquiv.norm_map, PiLp.norm_sq_eq_of_L2]

/-- `L²` inner product identity `⟪u.toLp, v.toLp⟫_ℝ = ∑ i : Fin m, ⟪(u.coord i).toLp, ...⟫_ℝ`. -/
theorem inner_toLp (u v : VecFracSobolev E m s) :
    ⟪u.toLp, v.toLp⟫_ℝ = ∑ i : Fin m, ⟪(u.coord i).toLp, (v.coord i).toLp⟫_ℝ := by
  rw [toLp_def, toLp_def, LinearIsometryEquiv.inner_map_map, PiLp.inner_apply]

/-- The `L²` norm of `u.toLp` is bounded by the `H^s` norm `‖u‖`. -/
theorem norm_toLp_le (u : VecFracSobolev E m s) : ‖u.toLp‖ ≤ ‖u‖ := le_of_sq_le_sq (by
  rw [norm_toLp_sq, norm_sq_coord]; exact Finset.sum_le_sum fun i _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (RealFracSobolev.norm_toLp_le (u.coord i)) 2) (norm_nonneg u)

/-- Continuous real-linear embedding into `Lp (EuclideanSpace ℝ (Fin m)) 2 volume`. -/
def toLpCLM : VecFracSobolev E m s →L[ℝ] Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun := toLp (E := E) (m := m) (s := s), map_add' := toLp_add, map_smul' := toLp_smul }
    1 (fun u ↦ by simpa using norm_toLp_le u)

@[simp, grind =] theorem toLpCLM_apply (u : VecFracSobolev E m s) : toLpCLM u = u.toLp := by rfl

/-- Contractive norm bound `‖toLpCLM u‖ ≤ ‖u‖`. -/
theorem norm_toLpCLM_apply_le (u : VecFracSobolev E m s) : ‖toLpCLM u‖ ≤ ‖u‖ := norm_toLp_le u

/-- `VecFracSobolev.toLpCLM` is injective. -/
theorem toLpCLM_injective : Function.Injective (toLpCLM (E := E) (m := m) (s := s)) :=
  toLp_injective

/-- The homogeneous vector-valued fractional Dirichlet bilinear form. -/
def fracDirichletForm (u v : VecFracSobolev E m s) : ℝ :=
  ∑ i : Fin m, (u.coord i).fracDirichletForm (v.coord i)

/-- Definitional formula for `VecFracSobolev.fracDirichletForm`. -/
theorem fracDirichletForm_def (u v : VecFracSobolev E m s) :
    u.fracDirichletForm v = ∑ i : Fin m, (u.coord i).fracDirichletForm (v.coord i) := by rfl

/-- The squared homogeneous vector-valued fractional seminorm. -/
def fracSeminormSq (u : VecFracSobolev E m s) : ℝ := ∑ i : Fin m, (u.coord i).fracSeminormSq

/-- Definitional formula for `VecFracSobolev.fracSeminormSq`. -/
theorem fracSeminormSq_def (u : VecFracSobolev E m s) :
    u.fracSeminormSq = ∑ i : Fin m, (u.coord i).fracSeminormSq := by rfl

/-- The homogeneous vector-valued fractional seminorm `√(u.fracSeminormSq)`. -/
def fracSeminorm (u : VecFracSobolev E m s) : ℝ := Real.sqrt u.fracSeminormSq

/-- Definitional formula for `VecFracSobolev.fracSeminorm`. -/
theorem fracSeminorm_def (u : VecFracSobolev E m s) :
    u.fracSeminorm = Real.sqrt u.fracSeminormSq := by rfl

/-- Symmetry of `VecFracSobolev.fracDirichletForm`. -/
theorem fracDirichletForm_symm (u v : VecFracSobolev E m s) :
    u.fracDirichletForm v = v.fracDirichletForm u := by
  rw [fracDirichletForm_def, fracDirichletForm_def]
  exact Finset.sum_congr rfl fun _ _ ↦ RealFracSobolev.fracDirichletForm_symm _ _

@[simp, grind =] theorem fracDirichletForm_zero_left (v : VecFracSobolev E m s) :
    fracDirichletForm 0 v = 0 := by simp [fracDirichletForm_def]

@[simp, grind =] theorem fracDirichletForm_zero_right (u : VecFracSobolev E m s) :
    fracDirichletForm u 0 = 0 := by simp [fracDirichletForm_def]

/-- Left additivity of `VecFracSobolev.fracDirichletForm`. -/
theorem fracDirichletForm_add_left (u v w : VecFracSobolev E m s) :
    (u + v).fracDirichletForm w = u.fracDirichletForm w + v.fracDirichletForm w := by
  simp only [fracDirichletForm_def, coord_add, PiLp.add_apply,
    RealFracSobolev.fracDirichletForm_add_left, Finset.sum_add_distrib]

/-- Right additivity of `VecFracSobolev.fracDirichletForm`. -/
theorem fracDirichletForm_add_right (u v w : VecFracSobolev E m s) :
    u.fracDirichletForm (v + w) = u.fracDirichletForm v + u.fracDirichletForm w := by
  simp only [fracDirichletForm_def, coord_add, PiLp.add_apply,
    RealFracSobolev.fracDirichletForm_add_right, Finset.sum_add_distrib]

/-- Left scalar linearity of `VecFracSobolev.fracDirichletForm`. -/
theorem fracDirichletForm_smul_left (c : ℝ) (u v : VecFracSobolev E m s) :
    (c • u).fracDirichletForm v = c * u.fracDirichletForm v := by
  simp only [fracDirichletForm_def, coord_smul, PiLp.smul_apply,
    RealFracSobolev.fracDirichletForm_smul_left, ← Finset.mul_sum]

/-- Right scalar linearity of `VecFracSobolev.fracDirichletForm`. -/
theorem fracDirichletForm_smul_right (c : ℝ) (u v : VecFracSobolev E m s) :
    u.fracDirichletForm (c • v) = c * u.fracDirichletForm v := by
  simp only [fracDirichletForm_def, coord_smul, PiLp.smul_apply,
    RealFracSobolev.fracDirichletForm_smul_right, ← Finset.mul_sum]

/-- Diagonal identity `u.fracSeminormSq = u.fracDirichletForm u`. -/
theorem fracSeminormSq_eq_fracDirichletForm (u : VecFracSobolev E m s) :
    u.fracSeminormSq = u.fracDirichletForm u := by
  rw [fracSeminormSq_def, fracDirichletForm_def]
  exact Finset.sum_congr rfl fun i _ ↦ RealFracSobolev.fracSeminormSq_def (u.coord i)

/-- Nonnegativity of `u.fracSeminormSq`. -/
theorem fracSeminormSq_nonneg (u : VecFracSobolev E m s) : 0 ≤ u.fracSeminormSq :=
  Finset.sum_nonneg fun i _ ↦ RealFracSobolev.fracSeminormSq_nonneg (u.coord i)

@[simp, grind =] theorem fracSeminormSq_zero :
    (0 : VecFracSobolev E m s).fracSeminormSq = 0 := by simp [fracSeminormSq_def]

@[simp, grind =] theorem fracSeminormSq_neg (u : VecFracSobolev E m s) :
    (-u).fracSeminormSq = u.fracSeminormSq := by simp [fracSeminormSq_def]

/-- Quadratic scaling of `fracSeminormSq`. -/
theorem fracSeminormSq_smul (c : ℝ) (u : VecFracSobolev E m s) :
    (c • u).fracSeminormSq = c ^ 2 * u.fracSeminormSq := by
  simp only [fracSeminormSq_def, coord_smul, PiLp.smul_apply,
    RealFracSobolev.fracSeminormSq_smul, ← Finset.mul_sum]

/-- Nonnegativity of `u.fracSeminorm`. -/
theorem fracSeminorm_nonneg (u : VecFracSobolev E m s) : 0 ≤ u.fracSeminorm := Real.sqrt_nonneg _

@[simp, grind =] theorem sq_fracSeminorm (u : VecFracSobolev E m s) :
    u.fracSeminorm ^ 2 = u.fracSeminormSq := Real.sq_sqrt (fracSeminormSq_nonneg u)

@[simp, grind =] theorem fracSeminorm_zero : (0 : VecFracSobolev E m s).fracSeminorm = 0 := by
  simp [fracSeminorm_def]

@[simp, grind =] theorem fracSeminorm_neg (u : VecFracSobolev E m s) :
    (-u).fracSeminorm = u.fracSeminorm := by simp [fracSeminorm_def]

/-- Absolute-homogeneity scaling `fracSeminorm (c • u) = |c| * u.fracSeminorm`. -/
theorem fracSeminorm_smul (c : ℝ) (u : VecFracSobolev E m s) :
    (c • u).fracSeminorm = |c| * u.fracSeminorm := by
  rw [fracSeminorm_def, fracSeminormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ← fracSeminorm_def]

/-- Cauchy--Schwarz inequality `|u.fracDirichletForm v| ≤ u.fracSeminorm * v.fracSeminorm`. -/
theorem abs_fracDirichletForm_le (u v : VecFracSobolev E m s) :
    |u.fracDirichletForm v| ≤ u.fracSeminorm * v.fracSeminorm := by
  rw [fracDirichletForm_def, fracSeminorm_def, fracSeminorm_def]
  calc |∑ i : Fin m, (u.coord i).fracDirichletForm (v.coord i)|
      ≤ ∑ i : Fin m, |(u.coord i).fracDirichletForm (v.coord i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin m, Real.sqrt (u.coord i).fracSeminormSq * Real.sqrt (v.coord i).fracSeminormSq :=
        Finset.sum_le_sum fun _ _ ↦ RealFracSobolev.abs_fracDirichletForm_le _ _
    _ ≤ Real.sqrt (∑ i : Fin m, Real.sqrt (u.coord i).fracSeminormSq ^ 2) *
          Real.sqrt (∑ i : Fin m, Real.sqrt (v.coord i).fracSeminormSq ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
    _ = Real.sqrt u.fracSeminormSq * Real.sqrt v.fracSeminormSq := by
        rw [fracSeminormSq_def, fracSeminormSq_def]
        congr 2 <;> refine Finset.sum_congr rfl fun _ _ ↦
          Real.sq_sqrt (RealFracSobolev.fracSeminormSq_nonneg _)

/-- Triangle inequality `(u + v).fracSeminorm ≤ u.fracSeminorm + v.fracSeminorm`. -/
theorem fracSeminorm_add_le (u v : VecFracSobolev E m s) :
    (u + v).fracSeminorm ≤ u.fracSeminorm + v.fracSeminorm := by
  refine le_of_sq_le_sq ?_ (add_nonneg (fracSeminorm_nonneg u) (fracSeminorm_nonneg v))
  rw [sq_fracSeminorm, fracSeminormSq_eq_fracDirichletForm, fracDirichletForm_add_left,
    fracDirichletForm_add_right, fracDirichletForm_add_right, fracDirichletForm_symm v u,
    ← fracSeminormSq_eq_fracDirichletForm, ← fracSeminormSq_eq_fracDirichletForm,
    ← sq_fracSeminorm u, ← sq_fracSeminorm v]
  linarith [(le_abs_self (u.fracDirichletForm v)).trans (abs_fracDirichletForm_le u v)]

/-- Hilbert inner product decomposition `⟪u, v⟫_ℝ = u.fracDirichletForm v + ⟪u.toLp, v.toLp⟫_ℝ`. -/
theorem inner_eq (u v : VecFracSobolev E m s) :
    ⟪u, v⟫_ℝ = u.fracDirichletForm v + ⟪u.toLp, v.toLp⟫_ℝ := by
  change ∑ i : Fin m, ⟪u.coord i, v.coord i⟫_ℝ = _
  rw [fracDirichletForm_def, inner_toLp, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ RealFracSobolev.inner_def (u.coord i) (v.coord i)

/-- Squared Hilbert norm decomposition `‖u‖ ^ 2 = u.fracSeminormSq + ‖u.toLp‖ ^ 2`. -/
theorem norm_sq_eq (u : VecFracSobolev E m s) : ‖u‖ ^ 2 = u.fracSeminormSq + ‖u.toLp‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq, ← fracSeminormSq_eq_fracDirichletForm,
    real_inner_self_eq_norm_sq]

private theorem fracSeminorm_le_norm (u : VecFracSobolev E m s) : u.fracSeminorm ≤ ‖u‖ :=
  le_of_sq_le_sq (by rw [sq_fracSeminorm, norm_sq_eq]; linarith [sq_nonneg ‖u.toLp‖])
    (norm_nonneg u)

/-- Continuous bilinear form bundling `VecFracSobolev.fracDirichletForm`. -/
def fracDirichletFormCLM : VecFracSobolev E m s →L[ℝ] VecFracSobolev E m s →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun u := { toFun v := u.fracDirichletForm v
                   map_add' v₁ v₂ := fracDirichletForm_add_right u v₁ v₂
                   map_smul' c v := by simp [fracDirichletForm_smul_right] }
      map_add' u₁ u₂ := by ext v; exact fracDirichletForm_add_left u₁ u₂ v
      map_smul' c u := by ext v; simp [fracDirichletForm_smul_left] } 1 fun u v ↦ by
    rw [Real.norm_eq_abs, one_mul]; exact (abs_fracDirichletForm_le u v).trans
      (mul_le_mul (fracSeminorm_le_norm u) (fracSeminorm_le_norm v)
        (fracSeminorm_nonneg v) (norm_nonneg u))

@[simp, grind =] theorem fracDirichletFormCLM_apply (u v : VecFracSobolev E m s) :
    fracDirichletFormCLM u v = u.fracDirichletForm v := by rfl

/-- Symmetry of `VecFracSobolev.fracDirichletFormCLM`. -/
theorem fracDirichletFormCLM_symm (u v : VecFracSobolev E m s) :
    fracDirichletFormCLM u v = fracDirichletFormCLM v u := fracDirichletForm_symm u v
end AlgebraicAndHilbert

section FourierAndCompactSupport
variable {m : ℕ}
/-- Componentwise Fourier-integral formula for `u.fracSeminormSq` when `0 ≤ s`. -/
theorem fracSeminormSq_eq_integral {s : ℝ} (hs : 0 ≤ s) (u : VecFracSobolev E m s) :
    u.fracSeminormSq =
      ∑ i : Fin m, ∫ ξ : E, (2 * Real.pi * ‖ξ‖) ^ (2 * s) * ‖(u.coord i).fourierLp ξ‖ ^ 2 := by
  rw [fracSeminormSq_def]
  exact Finset.sum_congr rfl fun i _ ↦ RealFracSobolev.fracSeminormSq_eq_integral hs (u.coord i)

/-- Strict positive definiteness `u.fracSeminormSq = 0 ↔ u = 0` on nontrivial `E` for `0 ≤ s`. -/
theorem fracSeminormSq_eq_zero_iff [Nontrivial E] {s : ℝ} (hs : 0 ≤ s)
    (u : VecFracSobolev E m s) : u.fracSeminormSq = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hu ↦ hu ▸ fracSeminormSq_zero⟩
  rw [fracSeminormSq_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ RealFracSobolev.fracSeminormSq_nonneg (u.coord i))] at h0
  exact VecFracSobolev.ext (PiLp.ext fun i ↦
    (RealFracSobolev.fracSeminormSq_eq_zero_iff hs (u.coord i)).mp (h0 i (Finset.mem_univ i)))

/-- Embed a smooth compactly supported vector field `f : E → EuclideanSpace ℝ (Fin m)` into
`VecFracSobolev E m s`. -/
def ofCompactSupport {s : ℝ} {f : E → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) : VecFracSobolev E m s where
  coord := WithLp.toLp 2 fun i : Fin m ↦
    RealFracSobolev.ofCompactSupport ((euclProjCLM i).contDiff.comp hf)
      (hc.comp_left (map_zero (euclProjCLM i)))

/-- The `L²` representative of `ofCompactSupport hf hc` agrees almost everywhere with `f`. -/
theorem ofCompactSupport_toLp_ae {s : ℝ} {f : E → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    (ofCompactSupport (s := s) hf hc).toLp =ᵐ[volume] f := by
  have hall : ∀ᵐ x : E ∂volume, ∀ i : Fin m, (ofCompactSupport (s := s) hf hc).toLp x i = f x i :=
    ae_all_iff.mpr fun i ↦ (toLp_coord_ae (ofCompactSupport (s := s) hf hc) i).trans
      (RealFracSobolev.ofCompactSupport_toLp_ae ((euclProjCLM i).contDiff.comp hf)
        (hc.comp_left (map_zero (euclProjCLM i))))
  exact hall.mono fun _ hx ↦ PiLp.ext fun i ↦ hx i
end FourierAndCompactSupport

section ZeroOutsideAndGelfand
variable (E) in
/-- The real linear subspace `{u : VecFracSobolev E m s | ∀ᵐ x ∂volume, x ∉ Ω → u.toLp x = 0}`
of vector-valued fractional Sobolev fields vanishing almost everywhere outside `Ω : Set E`. -/
def zeroOutsideSubmodule (m : ℕ) (s : ℝ) (Ω : Set E) : Submodule ℝ (VecFracSobolev E m s) where
  carrier := {u : VecFracSobolev E m s | ∀ᵐ x ∂volume, x ∉ Ω → u.toLp x = 0}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure E)] with x hx _
    rw [toLp_zero, hx, Pi.zero_apply]
  add_mem' {u v} hu hv := by
    filter_upwards [hu, hv, Lp.coeFn_add u.toLp v.toLp] with x hux hvx hadd hxΩ
    rw [toLp_add, hadd, Pi.add_apply, hux hxΩ, hvx hxΩ, add_zero]
  smul_mem' c {u} hu := by
    filter_upwards [hu, Lp.coeFn_smul c u.toLp] with x hux hsmul hxΩ
    rw [toLp_smul, hsmul, Pi.smul_apply, hux hxΩ, smul_zero]

@[simp, grind =] theorem mem_zeroOutsideSubmodule_iff {m : ℕ} {s : ℝ} {Ω : Set E}
    {u : VecFracSobolev E m s} :
    u ∈ zeroOutsideSubmodule E m s Ω ↔ ∀ᵐ x ∂volume, x ∉ Ω → u.toLp x = 0 := by rfl

/-- Coordinatewise characterization of `zeroOutsideSubmodule E m s Ω`. -/
theorem mem_zeroOutsideSubmodule_iff_coord {m : ℕ} {s : ℝ} {Ω : Set E}
    {u : VecFracSobolev E m s} : u ∈ zeroOutsideSubmodule E m s Ω ↔
      ∀ i : Fin m, u.coord i ∈ RealFracSobolev.zeroOutsideSubmodule E s Ω := by
  rw [mem_zeroOutsideSubmodule_iff]; refine ⟨fun hu i ↦ ?_, fun hc ↦ ?_⟩
  · rw [RealFracSobolev.mem_zeroOutsideSubmodule_iff]
    filter_upwards [hu, toLp_coord_ae u i] with x hx hxi hxΩ; rw [← hxi, hx hxΩ, PiLp.zero_apply]
  · filter_upwards [ae_all_iff.mpr (toLp_coord_ae u), ae_all_iff.mpr fun i ↦
      RealFracSobolev.mem_zeroOutsideSubmodule_iff.mp (hc i)] with x hxi h0 hxΩ
    exact PiLp.ext fun i ↦ (hxi i).trans (h0 i hxΩ)

/-- `zeroOutsideSubmodule E m s Ω` is a closed subspace of `VecFracSobolev E m s`. -/
theorem isClosed_zeroOutsideSubmodule (m : ℕ) (s : ℝ) (Ω : Set E) :
    IsClosed (zeroOutsideSubmodule E m s Ω : Set (VecFracSobolev E m s)) := by
  have heq : (zeroOutsideSubmodule E m s Ω : Set (VecFracSobolev E m s)) =
      ⋂ i : Fin m, (fun u : VecFracSobolev E m s ↦ u.coord i) ⁻¹'
        (RealFracSobolev.zeroOutsideSubmodule E s Ω : Set (RealFracSobolev E s)) := by
    ext u; simp only [SetLike.mem_coe, mem_zeroOutsideSubmodule_iff_coord, mem_iInter, mem_preimage]
  rw [heq]
  exact isClosed_iInter fun i ↦ (RealFracSobolev.isClosed_zeroOutsideSubmodule s Ω).preimage
    ((PiLp.continuous_apply 2 _ i).comp (coordₗᵢ (E := E) (m := m) (s := s)).continuous)

/-- As a closed subspace of `VecFracSobolev E m s`, `zeroOutsideSubmodule E m s Ω` is complete. -/
instance instCompleteSpace_zeroOutsideSubmodule (m : ℕ) (s : ℝ) (Ω : Set E) :
    CompleteSpace (zeroOutsideSubmodule E m s Ω) :=
  (isClosed_zeroOutsideSubmodule m s Ω).completeSpace_coe

/-- Monotonicity of `zeroOutsideSubmodule` with respect to domain inclusion `Ω₁ ⊆ Ω₂`. -/
theorem zeroOutsideSubmodule_mono {m : ℕ} {s : ℝ} {Ω₁ Ω₂ : Set E} (hsub : Ω₁ ⊆ Ω₂) :
    zeroOutsideSubmodule E m s Ω₁ ≤ zeroOutsideSubmodule E m s Ω₂ := fun _ hu ↦
  mem_zeroOutsideSubmodule_iff.mpr <|
    (mem_zeroOutsideSubmodule_iff.mp hu).mono fun _ hx hx₂ ↦ hx fun hx₁ ↦ hx₂ (hsub hx₁)

/-- Isometric continuous linear inclusion between zero-exterior subspaces induced by `Ω₁ ⊆ Ω₂`. -/
def zeroOutsideInclusionCLM {m : ℕ} {s : ℝ} {Ω₁ Ω₂ : Set E} (hsub : Ω₁ ⊆ Ω₂) :
    zeroOutsideSubmodule E m s Ω₁ →L[ℝ] zeroOutsideSubmodule E m s Ω₂ :=
  LinearMap.mkContinuous (Submodule.inclusion (zeroOutsideSubmodule_mono hsub)) 1
    (fun _ ↦ by rw [one_mul]; rfl)

@[simp, grind =] theorem zeroOutsideInclusionCLM_apply_coe {m : ℕ} {s : ℝ} {Ω₁ Ω₂ : Set E}
    (hsub : Ω₁ ⊆ Ω₂) (u : zeroOutsideSubmodule E m s Ω₁) :
    (zeroOutsideInclusionCLM hsub u : VecFracSobolev E m s) = u.1 := by rfl

/-- `zeroOutsideInclusionCLM` is a linear isometry: `‖zeroOutsideInclusionCLM hsub u‖ = ‖u‖`. -/
@[grind =] theorem norm_zeroOutsideInclusionCLM_apply {m : ℕ} {s : ℝ} {Ω : Set E} {Ω₂ : Set E}
    (hsub : Ω ⊆ Ω₂) (u : zeroOutsideSubmodule E m s Ω) :
    ‖zeroOutsideInclusionCLM hsub u‖ = ‖u‖ := by rfl

private theorem ofCompactSupport_mem_zeroOutsideSubmodule {m : ℕ} {s : ℝ} {Ω : Set E}
    {f : E → EuclideanSpace ℝ (Fin m)} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (hsupp : tsupport f ⊆ Ω) : ofCompactSupport hf hc ∈ zeroOutsideSubmodule E m s Ω := by
  rw [mem_zeroOutsideSubmodule_iff]
  filter_upwards [ofCompactSupport_toLp_ae (s := s) hf hc] with x hx hxΩ
  rw [hx]; exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hxΩ (hsupp hmem)

variable (E) in
/-- The Gelfand pivot embedding `H̃^s(Ω; ℝ^m) →L[ℝ] L²(Ω; ℝ^m)` restricting `u.1.toLp` to `Ω`. -/
def toL2DomainCLM (m : ℕ) (s : ℝ) (Ω : Set E) :
    zeroOutsideSubmodule E m s Ω →L[ℝ] Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω) :=
  (LpToLpRestrictCLM E (EuclideanSpace ℝ (Fin m)) ℝ (volume : Measure E) 2 Ω).comp
    (toLpCLM.comp (zeroOutsideSubmodule E m s Ω).subtypeL)

/-- Almost-everywhere evaluation of `toL2DomainCLM E m s Ω u` on `volume.restrict Ω`. -/
theorem toL2DomainCLM_ae {m : ℕ} {s : ℝ} {Ω : Set E} (u : zeroOutsideSubmodule E m s Ω) :
    (toL2DomainCLM E m s Ω u : E → EuclideanSpace ℝ (Fin m)) =ᵐ[volume.restrict Ω] u.1.toLp :=
  LpToLpRestrictCLM_coeFn ℝ Ω u.1.toLp

private theorem toL2DomainCLM_coord_ae {m : ℕ} {s : ℝ} {Ω : Set E}
    (u : zeroOutsideSubmodule E m s Ω) (i : Fin m) :
    (fun x : E ↦ (toL2DomainCLM E m s Ω u x) i) =ᵐ[volume.restrict Ω]
      fun x : E ↦ (u.1.coord i).toLp x := by
  filter_upwards [toL2DomainCLM_ae u, ae_restrict_of_ae (toLp_coord_ae u.1 i)] with _ h1 h2
  exact (congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) h1).trans h2

/-- `L²` norm bound `‖toL2DomainCLM E m s Ω u‖ ≤ ‖u.1.toLp‖`. -/
theorem norm_toL2DomainCLM_le {m : ℕ} {s : ℝ} {Ω : Set E} (u : zeroOutsideSubmodule E m s Ω) :
    ‖toL2DomainCLM E m s Ω u‖ ≤ ‖u.1.toLp‖ := norm_Lp_toLp_restrict_le Ω u.1.toLp

/-- When `MeasurableSet Ω`, `‖toL2DomainCLM E m s Ω u‖ = ‖u.1.toLp‖`. -/
theorem norm_toL2DomainCLM_eq {m : ℕ} {s : ℝ} {Ω : Set E} (hΩ : MeasurableSet Ω)
    (u : zeroOutsideSubmodule E m s Ω) : ‖toL2DomainCLM E m s Ω u‖ = ‖u.1.toLp‖ := by
  have hind : Ω.indicator (u.1.toLp : E → EuclideanSpace ℝ (Fin m)) =ᵐ[volume] u.1.toLp := by
    filter_upwards [mem_zeroOutsideSubmodule_iff.mp u.2] with x hx
    by_cases hxΩ : x ∈ Ω
    · exact indicator_of_mem hxΩ _
    · rw [indicator_of_notMem hxΩ, hx hxΩ]
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (toL2DomainCLM_ae u),
    ← eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet, eLpNorm_congr_ae hind]

/-- `toL2DomainCLM E m s Ω` is injective whenever `MeasurableSet Ω` (in particular for open `Ω`). -/
theorem injective_toL2DomainCLM {m : ℕ} {s : ℝ} {Ω : Set E} (hΩ : MeasurableSet Ω) :
    Function.Injective (toL2DomainCLM E m s Ω) := by
  rw [injective_iff_map_eq_zero]; intro u hu
  have hnorm : ‖u.1.toLp‖ = 0 := by rw [← norm_toL2DomainCLM_eq hΩ u, hu, norm_zero]
  exact Subtype.ext (toLp_injective ((norm_eq_zero.mp hnorm).trans toLp_zero.symm))

/-- On any open set `Ω ⊆ E`, `toL2DomainCLM E m s Ω` has dense range in `L²(Ω; ℝ^m)`. -/
theorem denseRange_toL2DomainCLM {m : ℕ} {s : ℝ} {Ω : Set E} (hΩ : IsOpen Ω) :
    DenseRange (toL2DomainCLM E m s Ω) := by
  let U : Opens E := ⟨Ω, hΩ⟩; have : LocallyCompactSpace U := hΩ.locallyCompactSpace
  let e := Lp.comapSubtypeEquivₗᵢ ℝ (volume : Measure E) hΩ.measurableSet
    (E := EuclideanSpace ℝ (Fin m)) (p := 2)
  let T : 𝓓(U, EuclideanSpace ℝ (Fin m)) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.comap ((↑) : U → E)) :=
    TestFunction.toLp (n := (⊤ : ℕ∞)) 2 (volume.comap ((↑) : U → E))
  have hT_dense : DenseRange T := TestFunction.denseRange_toLp ENNReal.ofNat_ne_top
  refine (e.symm.surjective.denseRange.comp hT_dense e.symm.continuous).mono ?_
  rintro _ ⟨φ, rfl⟩
  let u : VecFracSobolev E m s := ofCompactSupport φ.contDiff φ.hasCompactSupport
  have hu := ofCompactSupport_mem_zeroOutsideSubmodule (s := s) φ.contDiff φ.hasCompactSupport
    φ.tsupport_subset
  refine ⟨⟨u, hu⟩, Lp.ext ?_⟩
  have hsub_ae : (e.symm (T φ) : E → EuclideanSpace ℝ (Fin m)) =ᵐ[volume.restrict Ω] φ := by
    refine (Lp.coeFn_comapSubtypeEquivₗᵢ_symm (𝕜 := ℝ) (μ := (volume : Measure E))
      hΩ.measurableSet (T φ)).trans ?_
    rw [Filter.EventuallyEq, ae_restrict_iff_subtype hΩ.measurableSet]
    filter_upwards [TestFunction.coeFn_toLp (n := (⊤ : ℕ∞)) (p := 2)
      (μ := volume.comap ((↑) : U → E)) φ] with x hx
    exact (Subtype.coe_injective.extend_apply (⇑(T φ)) 0 x).trans hx
  filter_upwards [toL2DomainCLM_ae ⟨u, hu⟩,
    ae_restrict_of_ae (ofCompactSupport_toLp_ae (s := s) φ.contDiff φ.hasCompactSupport),
    hsub_ae] with _ h1 h2 h3; exact (h1.trans h2).trans h3.symm

variable (E) in
/-- The dual Gelfand embedding `L²(Ω; ℝ^m) →L[ℝ] StrongDual ℝ (zeroOutsideSubmodule E m s Ω)`
sending `f` to `u ↦ ⟪f, toL2DomainCLM E m s Ω u⟫_ℝ`. -/
def l2ToDualCLM (m : ℕ) (s : ℝ) (Ω : Set E) :
    Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω) →L[ℝ]
      StrongDual ℝ (zeroOutsideSubmodule E m s Ω) :=
  (ContinuousLinearMap.precomp ℝ (toL2DomainCLM E m s Ω)).comp (innerSL ℝ)

@[simp, grind =] theorem l2ToDualCLM_apply {m : ℕ} {s : ℝ} {Ω : Set E}
    (f : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) (u : zeroOutsideSubmodule E m s Ω) :
    (l2ToDualCLM E m s Ω f) u = ⟪f, toL2DomainCLM E m s Ω u⟫_ℝ := by rfl

/-- Contractive dual-norm bound `‖l2ToDualCLM E m s Ω f‖ ≤ ‖f‖`. -/
theorem norm_l2ToDualCLM_le {m : ℕ} {s : ℝ} {Ω : Set E}
    (f : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) : ‖l2ToDualCLM E m s Ω f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun u ↦ by
    rw [Real.norm_eq_abs, l2ToDualCLM_apply]; exact (abs_real_inner_le_norm f _).trans
      (mul_le_mul_of_nonneg_left ((norm_toL2DomainCLM_le u).trans (norm_toLp_le u.1))
        (norm_nonneg f))

/-- On any open set `Ω ⊆ E`, `l2ToDualCLM E m s Ω` is injective. -/
theorem injective_l2ToDualCLM {m : ℕ} {s : ℝ} {Ω : Set E} (hΩ : IsOpen Ω) :
    Function.Injective (l2ToDualCLM E m s Ω) := by
  rw [injective_iff_map_eq_zero]; intro f hf
  have hzero := (denseRange_toL2DomainCLM (E := E) (m := m) (s := s) hΩ).equalizer
    (innerSL ℝ f).continuous continuous_const (funext fun u ↦ DFunLike.congr_fun hf u)
  exact inner_self_eq_zero.mp (congrFun hzero f)
end ZeroOutsideAndGelfand

section RellichAndPoincare
private theorem exists_weak_subseq_closedBall {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {r : ℝ} {u : ℕ → H}
    (hu : ∀ n, u n ∈ closedBall (0 : H) r) : ∃ (u₀ : H) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (u (φ n))) atTop (𝓝 (toWeakSpace ℝ H u₀)) := by
  obtain ⟨_, ⟨u₀, _, rfl⟩, φ, hφ, hlim⟩ := isSeqCompact_toWeakSpace_of_isCompact
    (isCompact_toWeakSpace_closedBall surjective_inclusionInDoubleDual_of_innerProductSpace 0 r)
    (x := fun n ↦ toWeakSpace ℝ H (u n)) (fun n ↦ ⟨u n, hu n, rfl⟩); exact ⟨u₀, φ, hφ, hlim⟩

private theorem isCompactOperator_of_weak_to_strong {H F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {J : H →L[ℝ] F} (hJ : ∀ {u : ℕ → H} {u₀ : H},
      Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H u₀)) →
      Tendsto (fun n ↦ J (u n)) atTop (𝓝 (J u₀))) : IsCompactOperator J := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall J.toLinearMap zero_lt_one).mpr ?_
  have hw_closed : IsClosed (toWeakSpace ℝ H '' closedBall (0 : H) 1) := by
    have hc := (convex_closedBall (0 : H) 1).toWeakSpace_closure ℝ
    rw [isClosed_closedBall.closure_eq] at hc; rw [hc]; exact isClosed_closure
  have hclosed : IsClosed ((J : _ → _) '' closedBall 0 1) := IsSeqClosed.isClosed fun y y₀ hy hl ↦
    by
      choose u hu_ball huy using hy
      obtain ⟨u₀, φ, hφ, hu_weak⟩ := exists_weak_subseq_closedBall hu_ball
      have heq := tendsto_nhds_unique (hJ hu_weak)
        ((hl.comp hφ.tendsto_atTop).congr fun k ↦ (huy (φ k)).symm)
      obtain ⟨_, hw_mem, hw_eq⟩ := hw_closed.mem_of_tendsto hu_weak
        (.of_forall fun k ↦ mem_image_of_mem _ (hu_ball (φ k)))
      exact ⟨u₀, ((toWeakSpace ℝ _).injective hw_eq) ▸ hw_mem, heq⟩
  change IsCompact (closure ((J : _ → _) '' closedBall 0 1))
  rw [hclosed.closure_eq]; refine IsSeqCompact.isCompact fun y hy ↦ ?_
  have hy' := hy; choose u hu_ball huy using hy'
  obtain ⟨u₀, φ, hφ, hu_weak⟩ := exists_weak_subseq_closedBall hu_ball
  have hJu : Tendsto (fun k ↦ y (φ k)) atTop (𝓝 (J u₀)) := (hJ hu_weak).congr fun k ↦ huy (φ k)
  exact ⟨J u₀, hclosed.mem_of_tendsto hJu (.of_forall fun k ↦ hy (φ k)), φ, hφ, hJu⟩

private theorem tendsto_coord_weak_of_zeroOutside {m : ℕ} {s : ℝ} {Ω : Set E}
    {u : ℕ → zeroOutsideSubmodule E m s Ω} {u₀ : zeroOutsideSubmodule E m s Ω}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (zeroOutsideSubmodule E m s Ω) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (zeroOutsideSubmodule E m s Ω) u₀))) (i : Fin m) :
    Tendsto (fun n ↦ toWeakSpace ℝ (RealFracSobolev E s) ((u n).1.coord i)) atTop
      (𝓝 (toWeakSpace ℝ (RealFracSobolev E s) (u₀.1.coord i))) := by
  let πi := (PiLp.proj 2 (fun _ : Fin m ↦ RealFracSobolev E s) i).comp
    ((coordₗᵢ (E := E) (m := m) (s := s)).toLinearIsometry.toContinuousLinearMap.comp
      (zeroOutsideSubmodule E m s Ω).subtypeL)
  rw [tendsto_toWeakSpace_iff_forall_eval_tendsto] at hw ⊢
  exact fun f ↦ (hw (f.comp πi)).congr fun _ ↦ rfl

private theorem tendsto_toL2DomainCLM_of_weak {m : ℕ} {s : ℝ} (hs : 0 < s)
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {u : ℕ → zeroOutsideSubmodule E m s Ω} {u₀ : zeroOutsideSubmodule E m s Ω}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (zeroOutsideSubmodule E m s Ω) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (zeroOutsideSubmodule E m s Ω) u₀))) :
    Tendsto (fun n ↦ toL2DomainCLM E m s Ω (u n)) atTop (𝓝 (toL2DomainCLM E m s Ω u₀)) := by
  obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : E)
  have hsum_lim : Tendsto (fun n ↦ ∑ i : Fin m, ∫ x in ball (0 : E) R,
      (((u n).1.coord i).toLp x - (u₀.1.coord i).toLp x) ^ 2) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun i _ ↦
      RealFracSobolev.tendsto_setIntegral_sq_sub_zero_of_weak hs R
        (tendsto_coord_weak_of_zeroOutside hw i)
  have hsq_le : ∀ n : ℕ, ‖toL2DomainCLM E m s Ω (u n - u₀)‖ ^ 2 ≤
      ∑ i : Fin m, ∫ x in ball (0 : E) R,
        (((u n).1.coord i).toLp x - (u₀.1.coord i).toLp x) ^ 2 := fun n ↦ by
    set w := u n - u₀
    rw [← (lpEuclideanEquivLpPi E (volume.restrict Ω) m).norm_map (toL2DomainCLM E m s Ω w),
      PiLp.norm_sq_eq_of_L2]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [lp_norm_sq_eq_integral, integral_congr_ae (show (fun x : E ↦
        ‖lpEuclideanEquivLpPi E (volume.restrict Ω) m (toL2DomainCLM E m s Ω w) i x‖ ^ 2) =ᵐ[
          volume.restrict Ω] fun x : E ↦ (((u n).1.coord i).toLp x - (u₀.1.coord i).toLp x) ^ 2 by
      filter_upwards [(lpEuclideanEquivLpPi_ae (toL2DomainCLM E m s Ω w) i).symm,
        toL2DomainCLM_coord_ae w i,
        ae_restrict_of_ae (Lp.coeFn_sub ((u n).1.coord i).toLp (u₀.1.coord i).toLp)]
        with x h1 h2 h3
      have hw_sub : (w.1.coord i).toLp = ((u n).1.coord i).toLp - (u₀.1.coord i).toLp := by
        change (((u n).1 - u₀.1).coord i).toLp = _
        rw [coord_sub, PiLp.sub_apply, RealFracSobolev.toLp_sub]
      rw [h1, h2, hw_sub, h3, Pi.sub_apply, Real.norm_eq_abs, sq_abs])]
    have hint : Integrable (fun x : E ↦ (((u n).1.coord i).toLp x - (u₀.1.coord i).toLp x) ^ 2)
        volume := by simpa only [Pi.sub_apply] using
      (((Lp.memLp ((u n).1.coord i).toLp).sub (Lp.memLp (u₀.1.coord i).toLp)).integrable_sq)
    exact setIntegral_mono_set hint.integrableOn (.of_forall fun _ ↦ sq_nonneg _)
      (.of_forall fun _ hx ↦ hR hx)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt : Tendsto (fun n ↦ Real.sqrt (‖toL2DomainCLM E m s Ω (u n - u₀)‖ ^ 2)) atTop (𝓝 0) :=
    by simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp (squeeze_zero (fun _ ↦ sq_nonneg _) hsq_le hsum_lim)
  exact hsqrt.congr fun _ ↦ by rw [← map_sub, Real.sqrt_sq (norm_nonneg _)]

/-- **Global Rellich compactness of `toL2DomainCLM`** for **all** `0 < s` and bounded `Ω ⊆ E`. -/
theorem isCompactOperator_toL2DomainCLM {m : ℕ} {s : ℝ} (hs : 0 < s) {Ω : Set E}
    (hΩ : Bornology.IsBounded Ω) : IsCompactOperator (toL2DomainCLM E m s Ω) :=
  isCompactOperator_of_weak_to_strong fun hw ↦ tendsto_toL2DomainCLM_of_weak hs hΩ hw

/-- **Global Rellich compactness of `l2ToDualCLM`** for **all** `0 < s` and bounded `Ω ⊆ E`. -/
theorem isCompactOperator_l2ToDualCLM {m : ℕ} {s : ℝ} (hs : 0 < s) {Ω : Set E}
    (hΩ : Bornology.IsBounded Ω) : IsCompactOperator (l2ToDualCLM E m s Ω) :=
  (isCompactOperator_toL2DomainCLM (E := E) (m := m) hs hΩ).precomp.comp_clm (innerSL ℝ)

/-- **Unconditional vector-valued `L²` fractional Poincaré inequality on bounded sets** for **all**
`0 < s` (including `s ≥ 1` and `2 * s ≥ dim E`), bounded `Ω ⊆ E`, and `m : ℕ`. -/
theorem exists_toLp_norm_sq_le_fracSeminormSq_on_zeroOutside [Nontrivial E] {s : ℝ} (hs : 0 < s)
    {Ω : Set E} (hΩ_bdd : Bornology.IsBounded Ω) (m : ℕ) :
    ∃ C > 0, ∀ u ∈ zeroOutsideSubmodule E m s Ω, ‖u.toLp‖ ^ 2 ≤ C * u.fracSeminormSq := by
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_ball (0 : E); set B : Set E := ball (0 : E) R
  suffices hB : ∃ C > 0, ∀ v : zeroOutsideSubmodule E m s B,
      ‖v.1.toLp‖ ^ 2 ≤ C * v.1.fracSeminormSq by
    obtain ⟨C, hC_pos, hC⟩ := hB
    exact ⟨C, hC_pos, fun u hu ↦ hC ⟨u, zeroOutsideSubmodule_mono hR hu⟩⟩
  by_contra hnot
  have hseq : ∀ n : ℕ, ∃ v : zeroOutsideSubmodule E m s B,
      ((n : ℝ) + 1) * v.1.fracSeminormSq < ‖v.1.toLp‖ ^ 2 := fun n ↦ by
    by_contra hn; push Not at hn; exact hnot ⟨(n : ℝ) + 1, by positivity, hn⟩
  choose v hv using hseq
  have hv_pos : ∀ n : ℕ, 0 < ‖(v n).1.toLp‖ := fun n ↦ by
    have hsq := lt_of_le_of_lt (mul_nonneg (by positivity) (fracSeminormSq_nonneg _)) (hv n)
    nlinarith [norm_nonneg (v n).1.toLp]
  let w : ℕ → zeroOutsideSubmodule E m s B := fun n ↦ (‖(v n).1.toLp‖⁻¹ : ℝ) • v n
  have hw_L2 : ∀ n : ℕ, ‖(w n).1.toLp‖ = 1 := fun n ↦ by
    have hcoe : (w n).1 = ‖(v n).1.toLp‖⁻¹ • (v n).1 := rfl
    rw [hcoe, toLp_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (hv_pos n).ne']
  have hw_sem_lt : ∀ n : ℕ, (w n).1.fracSeminormSq < ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    have hcoe : (w n).1 = ‖(v n).1.toLp‖⁻¹ • (v n).1 := rfl
    rw [hcoe, fracSeminormSq_smul, inv_pow, inv_mul_lt_iff₀ (sq_pos_of_pos (hv_pos n))]
    exact (lt_mul_inv_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (by linarith [hv n])
  have hw_ball : ∀ n : ℕ, w n ∈ closedBall (0 : zeroOutsideSubmodule E m s B) 2 := fun n ↦ by
    rw [mem_closedBall_zero_iff]
    have h1 : (w n).1.fracSeminormSq < 1 :=
      (hw_sem_lt n).trans_le (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg' (α := ℝ) n]))
    exact le_of_sq_le_sq (by change ‖(w n).1‖ ^ 2 ≤ 2 ^ 2; rw [norm_sq_eq, hw_L2 n]; linarith)
      zero_le_two
  obtain ⟨w₀, φ, hφ, hw_weak⟩ := exists_weak_subseq_closedBall hw_ball
  have hnorm_lim : Tendsto (fun k ↦ ‖toL2DomainCLM E m s B (w (φ k))‖) atTop
      (𝓝 ‖toL2DomainCLM E m s B w₀‖) :=
    (continuous_norm.tendsto _).comp (tendsto_toL2DomainCLM_of_weak hs isBounded_ball hw_weak)
  have hw₀_L2 : ‖w₀.1.toLp‖ = 1 := by
    rw [← norm_toL2DomainCLM_eq isOpen_ball.measurableSet w₀]
    exact tendsto_nhds_unique hnorm_lim (tendsto_const_nhds.congr fun k ↦
      ((norm_toL2DomainCLM_eq isOpen_ball.measurableSet (w (φ k))).trans (hw_L2 (φ k))).symm)
  have hsem_zero_seq : Tendsto (fun k ↦ (w (φ k)).1.fracSeminormSq) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ fracSeminormSq_nonneg _) (fun k ↦ (hw_sem_lt (φ k)).le)
      ((tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hφ.tendsto_atTop)
  have hw₀_sem0 : w₀.1.fracSeminormSq = 0 := by
    rw [fracSeminormSq_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hdir_lim : Tendsto (fun k ↦ ((w (φ k)).1.coord i).fracDirichletForm (w₀.1.coord i)) atTop
        (𝓝 ((w₀.1.coord i).fracSeminormSq)) := by
      rw [RealFracSobolev.fracSeminormSq_def]
      exact RealFracSobolev.tendsto_fracDirichletForm_of_weak
        (tendsto_coord_weak_of_zeroOutside hw_weak i) (w₀.1.coord i)
    have hcoord_zero : Tendsto (fun k ↦ Real.sqrt (((w (φ k)).1.coord i).fracSeminormSq))
        atTop (𝓝 0) := by
      have hsq0 := squeeze_zero (fun _ ↦ RealFracSobolev.fracSeminormSq_nonneg _) (fun _ ↦ by
        rw [fracSeminormSq_def]; exact Finset.single_le_sum
          (fun _ _ ↦ RealFracSobolev.fracSeminormSq_nonneg _) (Finset.mem_univ i)) hsem_zero_seq
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq0
    have hbd : ∀ k : ℕ, ‖((w (φ k)).1.coord i).fracDirichletForm (w₀.1.coord i)‖ ≤
        Real.sqrt ((w (φ k)).1.coord i).fracSeminormSq *
          Real.sqrt (w₀.1.coord i).fracSeminormSq := fun _ ↦ by
      rw [Real.norm_eq_abs]; exact RealFracSobolev.abs_fracDirichletForm_le _ _
    have hmul0 : Tendsto (fun k ↦ Real.sqrt ((w (φ k)).1.coord i).fracSeminormSq *
        Real.sqrt (w₀.1.coord i).fracSeminormSq) atTop (𝓝 0) := by
      simpa only [zero_mul] using hcoord_zero.mul_const (Real.sqrt (w₀.1.coord i).fracSeminormSq)
    exact tendsto_nhds_unique hdir_lim <| tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) hbd hmul0
  have hw₀_zero : w₀.1 = 0 := (fracSeminormSq_eq_zero_iff hs.le w₀.1).mp hw₀_sem0
  rw [hw₀_zero, toLp_zero, norm_zero] at hw₀_L2; norm_num at hw₀_L2

/-- **Unconditional full `H^s`-norm fractional Poincaré inequality on bounded sets** for **all**
`0 < s`, bounded `Ω ⊆ E`, and `m : ℕ`. -/
theorem exists_norm_sq_le_fracSeminormSq_on_zeroOutside [Nontrivial E] {s : ℝ} (hs : 0 < s)
    {Ω : Set E} (hΩ_bdd : Bornology.IsBounded Ω) (m : ℕ) :
    ∃ C > 0, ∀ u ∈ zeroOutsideSubmodule E m s Ω, ‖u‖ ^ 2 ≤ C * u.fracSeminormSq := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_toLp_norm_sq_le_fracSeminormSq_on_zeroOutside hs hΩ_bdd m
  refine ⟨1 + C₀, by linarith, fun u hu ↦ ?_⟩; rw [norm_sq_eq]; linarith [hC₀ u hu]
end RellichAndPoincare

section Witnesses
private def singleCoord {m : ℕ} {s : ℝ} (i : Fin m) (w : RealFracSobolev E s) :
    VecFracSobolev E m s := ⟨PiLp.single 2 i w⟩

private theorem singleCoord_ne_zero {m : ℕ} {s : ℝ} (i : Fin m) {w : RealFracSobolev E s}
    (hw : w ≠ 0) : singleCoord i w ≠ 0 := fun h ↦
  hw (by simpa [singleCoord] using congrArg (fun v : VecFracSobolev E m s ↦ v.coord i) h)

private theorem singleCoord_mem_zeroOutsideSubmodule_iff {m : ℕ} {s : ℝ} {Ω : Set E} (i : Fin m)
    {w : RealFracSobolev E s} : singleCoord i w ∈ zeroOutsideSubmodule E m s Ω ↔
      w ∈ RealFracSobolev.zeroOutsideSubmodule E s Ω := by
  classical rw [mem_zeroOutsideSubmodule_iff_coord]
  refine ⟨fun h ↦ by simpa [singleCoord] using h i, fun hw j ↦ ?_⟩
  simp only [singleCoord, PiLp.single_apply]; split_ifs
  · exact hw
  · exact (RealFracSobolev.zeroOutsideSubmodule E s Ω).zero_mem

private theorem sum_singleCoord_apply {m : ℕ} {s : ℝ} (i : Fin m) (w : RealFracSobolev E s)
    (F : RealFracSobolev E s → ℝ) (hF0 : F 0 = 0) :
    ∑ j : Fin m, F ((singleCoord i w).coord j) = F w := by
  classical
  rw [show (∑ j : Fin m, F ((singleCoord i w).coord j)) = ∑ j : Fin m, if j = i then F w else 0 from
    Finset.sum_congr rfl fun j _ ↦ by
      simp only [singleCoord, PiLp.single_apply]; split_ifs <;> simp [hF0],
    Finset.sum_ite_eq' Finset.univ i]; simp

/-- **Positive localization witness**: for `1 ≤ m`, every nonempty open set `Ω ⊆ E` supports a
nonzero element `u ∈ zeroOutsideSubmodule E m s Ω`. -/
theorem exists_nonzero_mem_zeroOutsideSubmodule {m : ℕ} (hm : 1 ≤ m) {s : ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) : ∃ u ∈ zeroOutsideSubmodule E m s Ω, u ≠ 0 := by
  obtain ⟨w, hw_mem, hw_ne⟩ :=
    RealFracSobolev.exists_nonzero_mem_zeroOutsideSubmodule (E := E) (s := s) hΩ hne
  exact ⟨singleCoord ⟨0, hm⟩ w, (singleCoord_mem_zeroOutsideSubmodule_iff ⟨0, hm⟩).mpr hw_mem,
    singleCoord_ne_zero ⟨0, hm⟩ hw_ne⟩

/-- **Negative localization witness**: on nontrivial `E` with `1 ≤ m`, there exists a nonzero
`u : VecFracSobolev E m s` outside `zeroOutsideSubmodule E m s (Metric.ball 0 1)`. -/
theorem exists_not_mem_zeroOutsideSubmodule_ball [Nontrivial E] {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    ∃ u : VecFracSobolev E m s, u ≠ 0 ∧ u ∉ zeroOutsideSubmodule E m s (Metric.ball 0 1) := by
  obtain ⟨w, hw_ne, hw_not⟩ := RealFracSobolev.exists_not_mem_zeroOutsideSubmodule_ball (E := E) s
  exact ⟨singleCoord ⟨0, hm⟩ w, singleCoord_ne_zero ⟨0, hm⟩ hw_ne,
    (singleCoord_mem_zeroOutsideSubmodule_iff ⟨0, hm⟩).not.mpr hw_not⟩

/-- **Sharpness of domain boundedness in Poincaré**: on nontrivial `E` with `1 ≤ m` and `0 < s`,
no global Poincaré inequality `‖u.toLp‖ ^ 2 ≤ C * u.fracSeminormSq` holds on `VecFracSobolev E m s`
(proved by spatial rescaling `x ↦ w(r • x)` as `r → 0⁺` in Fourier space). -/
theorem not_exists_poincare_on_univ [Nontrivial E] {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 0 < s) :
    ¬ ∃ C > 0, ∀ u : VecFracSobolev E m s, ‖u.toLp‖ ^ 2 ≤ C * u.fracSeminormSq := by
  rintro ⟨C, hC_pos, hC⟩
  obtain ⟨w, hw_ne, -, -, -⟩ :=
    RealFracSobolev.exists_nonzero_supported_in_open (E := E) (s := s) isOpen_univ ⟨0, trivial⟩
  have hw_L2_pos : 0 < ‖w.toLp‖ ^ 2 := sq_pos_of_pos <| norm_pos_iff.mpr fun h0 ↦
    hw_ne (RealFracSobolev.toLp_injective (h0.trans RealFracSobolev.toLp_zero.symm))
  have hw_sem_pos := (RealFracSobolev.fracSeminormSq_pos_iff hs.le w).mpr hw_ne
  set N : ℝ := (Module.finrank ℝ E : ℝ); set A : ℝ := C * w.fracSeminormSq
  have hA_pos : 0 < A := mul_pos hC_pos hw_sem_pos
  set r : ℝ := (‖w.toLp‖ ^ 2 / (2 * A)) ^ (1 / (2 * s))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  let u₀ := singleCoord (⟨0, hm⟩ : Fin m) (w.dilate hs.le hr_pos)
  have hu_L2 : ‖u₀.toLp‖ ^ 2 = r ^ (-N) * ‖w.toLp‖ ^ 2 := by
    rw [norm_toLp_sq, sum_singleCoord_apply _ _ (fun z ↦ ‖z.toLp‖ ^ 2) (by simp),
      RealFracSobolev.norm_toLp_dilate_sq hs.le hr_pos w]
  have hu_sem : u₀.fracSeminormSq = r ^ (2 * s - N) * w.fracSeminormSq := by
    rw [fracSeminormSq_def, sum_singleCoord_apply _ _ RealFracSobolev.fracSeminormSq (by simp),
      RealFracSobolev.fracSeminormSq_dilate hs.le hr_pos w]
  have hmul := mul_le_mul_of_nonneg_left (hu_L2 ▸ hu_sem ▸ hC u₀)
    (Real.rpow_pos_of_pos hr_pos N).le
  have hlhs : r ^ N * (r ^ (-N) * ‖w.toLp‖ ^ 2) = ‖w.toLp‖ ^ 2 := by
    rw [← mul_assoc, ← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero, one_mul]
  have hrhs : r ^ N * (C * (r ^ (2 * s - N) * w.fracSeminormSq)) = A * r ^ (2 * s) := by
    calc r ^ N * (C * (r ^ (2 * s - N) * w.fracSeminormSq))
        = A * (r ^ N * r ^ (2 * s - N)) := by ring
      _ = A * r ^ (2 * s) := by rw [← Real.rpow_add hr_pos, add_sub_cancel]
  have hr_pow : r ^ (2 * s) = ‖w.toLp‖ ^ 2 / (2 * A) := by
    rw [← Real.rpow_mul (by positivity : 0 ≤ ‖w.toLp‖ ^ 2 / (2 * A)),
      one_div_mul_cancel (by positivity : (2 : ℝ) * s ≠ 0), Real.rpow_one]
  rw [hlhs, hrhs, hr_pow] at hmul
  have hhalf : A * (‖w.toLp‖ ^ 2 / (2 * A)) = ‖w.toLp‖ ^ 2 / 2 := by field_simp [hA_pos.ne']
  linarith
end Witnesses
end VecFracSobolev
end FractionalSobolev
