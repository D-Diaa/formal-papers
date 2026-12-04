module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.GrisvardBoundaryChart
public import PaperLib.Analysis.LipschitzMaxwellRegularity.GrisvardConvexExhaustion
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Sobolev.Trace.OddReflection
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.Analysis.Sobolev.Wkp.SmoothDensity
import TauCeti.Analysis.Sobolev.Wkp.SmoothMultiplication
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Smooth Boundary-Vanishing $W^{2,2}$ Density and Grisvard's Inequality on Smooth Convex Domains

For any `SmoothConvexDomain Ω₀ ψ` and any weak homogeneous Dirichlet solution `u ∈ H¹₀(Ω₀)` of
`-Δu = f ∈ L²(Ω₀)`, this module:
1. Establishes smooth boundary-vanishing density in `W^{2,2}(Ω₀) ∩ H¹₀(Ω₀)` via a finite boundary
   partition of unity, boundary-flattening charts, odd reflection across `{y₀ = 0}`, and
   antisymmetrized whole-space mollification.
2. Passes Grisvard's smooth Bochner--Reilly inequality `‖D² w‖_{L²(Ω₀)}² ≤ ‖Δ w‖_{L²(Ω₀)}²`
   (`MeasureTheory.setIntegral_sq_hilbertSchmidtNorm_le_sq_laplacian_of_smoothConvexDomain`) to the
   weak `W^{2,2}(Ω₀)` solution `W` of `-Δu = f`.

## Main declarations

* `MeasureTheory.grisvard_hessian_le_on_smoothConvexDomain`: every weak Dirichlet solution
  `u ∈ H¹₀(Ω₀)` of `-Δu = f ∈ L²(Ω₀)` on a `SmoothConvexDomain Ω₀ ψ` lifts to `W ∈ W^{2,2}(Ω₀)`
  satisfying `∑ i j, ∫_{Ω₀} (D²W)_{ij}² ≤ ∫_{Ω₀} f²`.
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Bornology Filter InnerProductSpace Laplacian Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### Part 1: Linear Isometries and Reflection on `ℝ³` -/

section LinearIsometries

/-- Linear isometry splitting `Euclid3` into `ℝ × EuclideanSpace ℝ (Fin 2)` along coordinate `0`. -/
private def splitEuclid3 : Euclid3 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) where
  toFun y := WithLp.toLp 2 (y 0, WithLp.toLp 2 ![y 1, y 2])
  invFun p := WithLp.toLp 2 ![p.fst, p.snd 0, p.snd 1]
  map_add' x y := by
    apply WithLp.ofLp_injective
    refine Prod.ext rfl ?_
    ext i
    fin_cases i <;> rfl
  map_smul' c x := by
    apply WithLp.ofLp_injective
    refine Prod.ext rfl ?_
    ext i
    fin_cases i <;> rfl
  left_inv y := by
    ext i
    fin_cases i <;> rfl
  right_inv p := by
    apply WithLp.ofLp_injective
    refine Prod.ext rfl ?_
    ext i
    fin_cases i <;> rfl
  norm_map' y := by
    have hsq : ‖WithLp.toLp 2 (y 0, WithLp.toLp 2 ![y 1, y 2])‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
        Fin.sum_univ_two, Fin.sum_univ_three]
      simp [add_assoc]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma coe_euclidHalfSpace_eq_preimage_normalHalfSpace :
    (euclidHalfSpace : Set Euclid3) =
      splitEuclid3 ⁻¹' (normalHalfSpace (E := EuclideanSpace ℝ (Fin 2)) (0 : ℝ) :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) := by
  ext y
  simp only [Set.mem_preimage, SetLike.mem_coe, mem_normalHalfSpace]
  rfl

/-- Linear reflection `y ↦ (-y₀, y₁, y₂)` of `Euclid3` across `{y₀ = 0}`. -/
private def reflectFirst : Euclid3 ≃ₗᵢ[ℝ] Euclid3 where
  toFun y := WithLp.toLp 2 ![-y 0, y 1, y 2]
  invFun y := WithLp.toLp 2 ![-y 0, y 1, y 2]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' c x := by
    ext i
    fin_cases i <;> simp
  left_inv y := by
    ext i
    fin_cases i <;> simp
  right_inv y := by
    ext i
    fin_cases i <;> simp
  norm_map' y := by
    have hsq : ‖(WithLp.toLp 2 ![-y 0, y 1, y 2] : Euclid3)‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_three]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma reflectFirst_apply_zero (y : Euclid3) : reflectFirst y 0 = -y 0 := rfl

private lemma reflectFirst_reflectFirst (y : Euclid3) : reflectFirst (reflectFirst y) = y :=
  reflectFirst.left_inv y

private lemma reflectFirst_eq_self_of_zero {y : Euclid3} (hy : y 0 = 0) :
    reflectFirst y = y := by
  ext i
  fin_cases i
  · simp [reflectFirst, hy]
  · rfl
  · rfl

private lemma splitEuclid3_reflectFirst (y : Euclid3) :
    splitEuclid3 (reflectFirst y) =
      normalReflection (EuclideanSpace ℝ (Fin 2)) 0 (splitEuclid3 y) := by
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · simp [splitEuclid3, reflectFirst]
  · ext i
    fin_cases i <;> simp [splitEuclid3, reflectFirst]

private lemma isChangeOfVariables_reflectFirst :
    Wkp.IsChangeOfVariables 2 (⊤ : Opens Euclid3) (⊤ : Opens Euclid3) reflectFirst 1 1 where
  contDiffOn := reflectFirst.toContinuousLinearEquiv.contDiff.contDiffOn
  differentiableOn := reflectFirst.toContinuousLinearEquiv.differentiable.differentiableOn
  injOn := reflectFirst.injective.injOn
  mapsTo := fun _ _ ↦ trivial
  norm_iteratedFDeriv_le := by
    intro i hi hik x _
    have hfd : ∀ z, fderiv ℝ (reflectFirst : Euclid3 → Euclid3) z =
        reflectFirst.toContinuousLinearMap :=
      fun z ↦ reflectFirst.toContinuousLinearMap.hasFDerivAt.fderiv
    have hcases : i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl
    · rw [norm_iteratedFDeriv_one, hfd]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        simp [one_mul]
    · have h2 : iteratedFDeriv ℝ 2 (reflectFirst : Euclid3 → Euclid3) x = 0 := by
        have h1 : iteratedFDeriv ℝ 1 (reflectFirst : Euclid3 → Euclid3) =
            fun _ ↦ (continuousMultilinearCurryFin1 ℝ Euclid3 Euclid3).symm
              reflectFirst.toContinuousLinearMap := by
          ext y m
          simp [iteratedFDeriv_one_apply, hfd]
        rw [iteratedFDeriv_succ_eq_comp_left]
        change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 ↦ Euclid3) Euclid3).symm
          (fderiv ℝ (iteratedFDeriv ℝ 1 (reflectFirst : Euclid3 → Euclid3)) x) = 0
        rw [h1, fderiv_fun_const]
        simp
      rw [h2, norm_zero]
      exact zero_le_one
  pos := one_pos
  le_abs_det := by
    intro x _
    have hfd : fderiv ℝ (reflectFirst : Euclid3 → Euclid3) x =
        reflectFirst.toContinuousLinearMap :=
      reflectFirst.toContinuousLinearMap.hasFDerivAt.fderiv
    rw [hfd]
    have hcomp : reflectFirst.toLinearMap.comp reflectFirst.toLinearMap = LinearMap.id :=
      LinearMap.ext fun y ↦ reflectFirst.left_inv y
    have hsq : LinearMap.det reflectFirst.toLinearMap *
        LinearMap.det reflectFirst.toLinearMap = 1 := by
      rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
    have habs : |LinearMap.det reflectFirst.toLinearMap| = 1 := by
      rcases mul_self_eq_one_iff.mp hsq with h1 | h1 <;> simp [h1]
    exact le_of_eq habs.symm

/-- Transfer of `W^{2,2}` functions (and zero boundary values) along a linear isometry equivalence
between finite-dimensional real inner product spaces. -/
private lemma exists_wkp_two_comp_linearIsometryEquiv
    {F F' : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [BorelSpace F]
    [MeasurableSpace F'] [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
    [FiniteDimensional ℝ F'] [BorelSpace F']
    (e : F ≃ₗᵢ[ℝ] F') {U : Opens F} {V : Opens F'}
    (hUV : (U : Set F) = e ⁻¹' (V : Set F')) (u : Wkp volume V 2 2) :
    ∃ w : Wkp volume U 2 2,
      Wkp.value 2 w =ᵐ[volume.restrict (U : Set F)] (fun x ↦ Wkp.value 2 u (e x)) ∧
      (Wkp.firstOrder 1 u ∈ w1p0Submodule volume V 2 →
        Wkp.firstOrder 1 w ∈ w1p0Submodule volume U 2) := by
  let g : F ≃ᵃⁱ[ℝ] F' := e.toAffineIsometryEquiv
  let T : W1p volume V 2 →L[ℝ] W1p volume U 2 := W1p.compAffineIsometryEquivL g hUV
  have hmaps : MapsTo (e : F → F') (U : Set F) (V : Set F') := fun x hx ↦ by
    rw [hUV] at hx
    exact hx
  have hmp : MeasurePreserving (e : F → F') (volume.restrict (U : Set F))
      (volume.restrict (V : Set F')) := by
    have hmp0 : MeasurePreserving (e : F → F') volume volume := e.measurePreserving
    refine ⟨e.continuous.measurable, ?_⟩
    have h1 := hmp0.restrict_preimage (s := (V : Set F')) V.isOpen.measurableSet
    rw [← hUV] at h1
    exact h1.map_eq
  let u₁ : W1p volume V 2 := Wkp.firstOrder 1 u
  have hgrad : W1p.gradient u₁ = Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) :=
    Wkp.gradient_firstOrder_one u
  have hval : W1p.value u₁ = Wkp.value 2 u := Wkp.value_firstOrder 1 u
  have hex_d : ∀ c : F', ∃ d : W1p volume V 2,
      W1p.value d =ᵐ[volume.restrict (V : Set F')]
        (fun y ↦ ⟪Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) y, c⟫_ℝ) := fun c ↦ by
    obtain ⟨d, hd⟩ := Wkp.exists_hasWeakLineDerivOn_value 1 u c
    have h1 : HasWeakLineDerivOn volume V (Wkp.value 2 u)
        (fun y ↦ ⟪Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) y, c⟫_ℝ) c := by
      have h := (W1p.hasWeakFDerivOn u₁).hasWeakLineDerivOn c
      rw [hval, hgrad] at h
      simpa only [innerSL_apply_apply] using h
    refine ⟨d, ?_⟩
    rw [← Wkp.value_one]
    exact hd.ae_eq h1
  choose d hdv using hex_d
  let w₁ : W1p volume U 2 := T u₁
  have hw₁ (c : F) : (fun x ↦ ⟪W1p.gradient w₁ x, c⟫_ℝ) =ᵐ[volume.restrict (U : Set F)]
      W1p.value (T (d (e c))) := by
    filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae g hUV u₁,
      W1p.value_compAffineIsometryEquivL_ae g hUV (d (e c)),
      hmp.quasiMeasurePreserving.ae (hdv (e c))] with x h1 h2 h3
    have hge : g x = e x := rfl
    have hsymm : g.linearIsometryEquiv.symm = e.symm := rfl
    rw [h1, hge, hsymm, ← e.inner_map_map, e.apply_symm_apply, h2, hge, h3, hgrad]
  have hD (c v : F) : HasWeakLineDerivOn volume U (fun x ↦ ⟪W1p.gradient w₁ x, c⟫_ℝ)
      (fun x ↦ ⟪W1p.gradient (T (d (e c))) x, v⟫_ℝ) v := by
    simpa only [innerSL_apply_apply] using
      ((W1p.hasWeakFDerivOn (T (d (e c)))).hasWeakLineDerivOn v).congr_ae (hw₁ c).symm
  let b := stdOrthonormalBasis ℝ F
  obtain ⟨w, hw⟩ := W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn w₁ b fun i j ↦
    ⟨(innerSL ℝ (b i)).compLp (W1p.gradient (T (d (e (b j))))),
      (hD (b j) (b i)).congr_ae_deriv (by
        filter_upwards [(innerSL ℝ (b i)).coeFn_compLp (W1p.gradient (T (d (e (b j)))))]
          with x hx
        rw [hx, innerSL_apply_apply, real_inner_comm])⟩
  refine ⟨w, ?_, fun hu ↦ ?_⟩
  · have h1 := Wkp.value_one (mu := volume) (Omega := U) (p := 2) w₁
    rw [Wkp.value_succ, hw, h1]
    filter_upwards [W1p.value_compAffineIsometryEquivL_ae g hUV u₁] with x hx
    rw [hx, hval]
    rfl
  · rw [Wkp.firstOrder_one, hw]
    exact W1p.compAffineIsometryEquivL_mem_w1p0Submodule g hUV hu

end LinearIsometries

/-! ### Part 2: Support-Localized Convergence and Partition of Unity -/

section SupportAndPartition

/-- Pointwise a.e. equality for a finite sum of `Lp` functions. -/
private lemma lp_coeFn_sum {α E ι : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞}
    (s : Finset ι) (f : ι → Lp E p μ) :
    (↑(∑ i ∈ s, f i) : α → E) =ᵐ[μ] ∑ i ∈ s, (f i : α → E) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using Lp.coeFn_zero E p μ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Pi.add_apply]

/-- If `g ∈ L²(Ω₀)` and `g' ∈ L²(Ω₀ ∩ U)` agree a.e. on `Ω₀ ∩ U`, and `g` vanishes a.e. on `Ω₀ \ U`,
then `‖g‖² = ‖g'‖²`. -/
private lemma norm_sq_eq_of_ae_zero_compl {E : Type*} [NormedAddCommGroup E]
    {Ω₀ U : Opens Euclid3} {g : Lp E 2 (volume.restrict (Ω₀ : Set Euclid3))}
    {g' : Lp E 2 (volume.restrict ((Ω₀ ⊓ U : Opens Euclid3) : Set Euclid3))}
    (hagree : (g' : Euclid3 → E) =ᵐ[volume.restrict ((Ω₀ ⊓ U : Opens Euclid3) : Set Euclid3)] g)
    (hzero : ∀ᵐ x ∂volume.restrict (Ω₀ : Set Euclid3), x ∉ (U : Set Euclid3) → g x = 0) :
    ‖g‖ ^ 2 = ‖g'‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq g, ← Lp.integral_norm_sq_eq_norm_sq g']
  have h1 : (fun x ↦ ‖g x‖ ^ 2) =ᵐ[volume.restrict (Ω₀ : Set Euclid3)]
      (U : Set Euclid3).indicator (fun x ↦ ‖g x‖ ^ 2) := by
    filter_upwards [hzero] with x hx
    by_cases hxU : x ∈ (U : Set Euclid3)
    · rw [indicator_of_mem hxU]
    · rw [indicator_of_notMem hxU, hx hxU, norm_zero, sq, mul_zero]
  rw [integral_congr_ae h1, setIntegral_indicator U.isOpen.measurableSet]
  exact integral_congr_ae (hagree.symm.mono fun x hx ↦ by dsimp only; rw [hx])

/-- If a sequence `vₙ` and a limit `v` in `W^{2,2}(Ω₀)` all vanish a.e. off a closed set `K ⊆ U`,
and their restrictions to `Ω₀ ⊓ U` converge in `W^{2,2}(Ω₀ ⊓ U)`, then `vₙ → v` in
`W^{2,2}(Ω₀)`. -/
private lemma tendsto_wkp_two_of_restrictL_of_ae_zero_compl
    {Ω₀ U : Opens Euclid3} {K : Set Euclid3} (hK : IsClosed K) (hKU : K ⊆ (U : Set Euclid3))
    {v : ℕ → Wkp volume Ω₀ 2 2} {w : Wkp volume Ω₀ 2 2}
    (hv0 : ∀ n, ∀ᵐ x ∂volume.restrict (Ω₀ : Set Euclid3), x ∉ K → Wkp.value 2 (v n) x = 0)
    (hw0 : ∀ᵐ x ∂volume.restrict (Ω₀ : Set Euclid3), x ∉ K → Wkp.value 2 w x = 0)
    (hlim : Tendsto (fun n ↦ Wkp.restrictL (inf_le_left : Ω₀ ⊓ U ≤ Ω₀) 2 (v n)) atTop
      (𝓝 (Wkp.restrictL (inf_le_left : Ω₀ ⊓ U ≤ Ω₀) 2 w))) :
    Tendsto v atTop (𝓝 w) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hlim ⊢
  refine hlim.congr fun n ↦ ?_
  let d : Wkp volume Ω₀ 2 2 := v n - w
  let d' : Wkp volume (Ω₀ ⊓ U) 2 2 := Wkp.restrictL (inf_le_left : Ω₀ ⊓ U ≤ Ω₀) 2 d
  have hd'_eq : Wkp.restrictL (inf_le_left : Ω₀ ⊓ U ≤ Ω₀) 2 (v n) -
      Wkp.restrictL (inf_le_left : Ω₀ ⊓ U ≤ Ω₀) 2 w = d' := (map_sub _ _ _).symm
  rw [hd'_eq]
  have hd0 : ∀ᵐ x ∂volume.restrict (Ω₀ : Set Euclid3), x ∉ K → Wkp.value 2 d x = 0 := by
    have hval_sub : Wkp.value 2 d = Wkp.value 2 (v n) - Wkp.value 2 w := by
      dsimp only [d]
      rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
    filter_upwards [hv0 n, hw0, Lp.coeFn_sub (Wkp.value 2 (v n)) (Wkp.value 2 w)]
      with x h1 h2 h3 hK'
    rw [hval_sub, h3, Pi.sub_apply, h1 hK', h2 hK', sub_self]
  have hd0_U : ∀ᵐ x ∂volume.restrict (Ω₀ : Set Euclid3),
      x ∉ (U : Set Euclid3) → Wkp.value 2 d x = 0 :=
    hd0.mono fun x hx hxU ↦ hx fun hxK ↦ hxU (hKU hxK)
  have hg0_K : ∀ᵐ x ∂volume.restrict (Ω₀ : Set Euclid3),
      x ∉ K → Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 d) x = 0 :=
    Wkp.iteratedGradient_ae_eq_zero_of_value_ae_eq_zero_of_isOpen 0 (Wkp.lowerOrder 1 d)
      hK.isOpen_compl (hd0.mono fun x hx hxK ↦ by rw [← Wkp.value_succ]; exact hx hxK)
  have hg0_U : ∀ᵐ x ∂volume.restrict (Ω₀ : Set Euclid3),
      x ∉ (U : Set Euclid3) → Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 d) x = 0 :=
    hg0_K.mono fun x hx hxU ↦ hx fun hxK ↦ hxU (hKU hxK)
  have hH0_K : ∀ᵐ x ∂volume.restrict (Ω₀ : Set Euclid3),
      x ∉ K → Wkp.iteratedGradient 1 d x = 0 :=
    Wkp.iteratedGradient_ae_eq_zero_of_value_ae_eq_zero_of_isOpen 1 d hK.isOpen_compl hd0
  have hH0_U : ∀ᵐ x ∂volume.restrict (Ω₀ : Set Euclid3),
      x ∉ (U : Set Euclid3) → Wkp.iteratedGradient 1 d x = 0 :=
    hH0_K.mono fun x hx hxU ↦ hx fun hxK ↦ hxU (hKU hxK)
  have hnorm_val : ‖Wkp.value 2 d‖ ^ 2 = ‖Wkp.value 2 d'‖ ^ 2 :=
    norm_sq_eq_of_ae_zero_compl (Wkp.value_restrictL_ae inf_le_left 2 d) hd0_U
  have hnorm_grad : ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 d)‖ ^ 2 =
      ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 d')‖ ^ 2 := by
    have hlow : Wkp.lowerOrder 1 d' =
        Wkp.restrictL (inf_le_left : Ω₀ ⊓ U ≤ Ω₀) 1 (Wkp.lowerOrder 1 d) :=
      Wkp.lowerOrder_restrictL inf_le_left 1 d
    rw [hlow]
    exact norm_sq_eq_of_ae_zero_compl
      (Wkp.iteratedGradient_restrictL_ae inf_le_left 0 (Wkp.lowerOrder 1 d)) hg0_U
  have hnorm_hess : ‖Wkp.iteratedGradient 1 d‖ ^ 2 = ‖Wkp.iteratedGradient 1 d'‖ ^ 2 :=
    norm_sq_eq_of_ae_zero_compl (Wkp.iteratedGradient_restrictL_ae inf_le_left 1 d) hH0_U
  have hsq : ‖d'‖ ^ 2 = ‖d‖ ^ 2 := by
    rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 d',
      Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 (Wkp.lowerOrder 1 d'),
      Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 d,
      Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 (Wkp.lowerOrder 1 d),
      Wkp.lowerOrder_zero, Wkp.lowerOrder_zero, ← Wkp.value_one, ← Wkp.value_one,
      ← Wkp.value_succ, ← Wkp.value_succ, hnorm_val, hnorm_grad, hnorm_hess]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Smooth multiplication by a globally smooth function preserves `w1p0Submodule` on a bounded
domain `Ω₀`. -/
private lemma firstOrder_contDiffOnSMulL_mem_w1p0Submodule
    {Ω₀ : Opens Euclid3} (hΩ : IsCompact (closure (Ω₀ : Set Euclid3)))
    {θ : Euclid3 → ℝ} (hθ : ContDiff ℝ ∞ θ)
    {W : Wkp volume Ω₀ 2 2} (hW : Wkp.firstOrder 1 W ∈ w1p0Submodule volume Ω₀ 2) :
    Wkp.firstOrder 1
      (Wkp.contDiffOnSMulL uniqueDiffOn_univ hΩ (subset_univ _) 2 hθ.contDiffOn W) ∈
        w1p0Submodule volume Ω₀ 2 := by
  have hθg_cont : Continuous (∇ θ) :=
    (toDual ℝ Euclid3).symm.continuous.comp (hθ.continuous_fderiv (by simp))
  obtain ⟨M₁, hM₁⟩ := hΩ.exists_bound_of_continuousOn hθ.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := hΩ.exists_bound_of_continuousOn hθg_cont.continuousOn
  let M : ℝ := max 0 (max M₁ M₂)
  have hM : 0 ≤ M := le_max_left _ _
  have hθM : ∀ x ∈ (Ω₀ : Set Euclid3), |θ x| ≤ M := fun x hx ↦
    (hM₁ x (subset_closure hx)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hgM : ∀ x ∈ (Ω₀ : Set Euclid3), ‖∇ θ x‖ ≤ M := fun x hx ↦
    (hM₂ x (subset_closure hx)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hmem := W1p.localizeL_restrictL_mem_w1p0Submodule (V := Ω₀) hθ hM hθM hgM
    (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.1) hW
  convert hmem using 1
  refine W1p.ext_value (Lp.ext ?_)
  have hself : (Ω₀ ⊓ Ω₀ : Opens Euclid3) = Ω₀ := inf_idem Ω₀
  filter_upwards [Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hΩ (subset_univ _) 2
      hθ.contDiffOn W,
    W1p.value_localizeL_ae (μ := volume) (p := 2) (inf_le_right : Ω₀ ⊓ Ω₀ ≤ Ω₀) hθ hM
      (fun x hx ↦ hθM x hx.1) (fun x hx ↦ hgM x hx.1) (fun _ hx ↦ ⟨hx.1, hx.1⟩)
      (W1p.restrictL (inf_le_left : Ω₀ ⊓ Ω₀ ≤ Ω₀) (Wkp.firstOrder 1 W)),
    ae_restrict_of_ae ((ae_restrict_iff' (Ω₀ ⊓ Ω₀).isOpen.measurableSet).1
      (W1p.value_restrictL_ae (inf_le_left : Ω₀ ⊓ Ω₀ ≤ Ω₀) (Wkp.firstOrder 1 W))),
    ae_restrict_mem Ω₀.isOpen.measurableSet] with x h1 h2 h3 hx
  rw [Wkp.value_firstOrder, h1, h2, indicator_of_mem (⟨hx, hx⟩ : x ∈ ((Ω₀ ⊓ Ω₀ : Opens Euclid3) :
    Set Euclid3)), h3 ⟨hx, hx⟩, Wkp.value_firstOrder, smul_eq_mul]

/-- Finite cover of `frontier Ω₀` by balls compactly inside boundary flattening charts. -/
private lemma exists_finite_boundary_chart_cover
    {Ω₀ : Opens Euclid3} {ψ : Euclid3 → ℝ} (hΩ : SmoothConvexDomain Ω₀ ψ) :
    ∃ (m : ℕ) (x : Fin m → Euclid3) (C : ∀ i : Fin m, SmoothBoundaryChart Ω₀ ψ (x i))
      (r : Fin m → ℝ),
      (∀ i, 0 < r i) ∧
      (∀ i, closedBall (x i) (r i) ⊆ ((C i).U : Set Euclid3)) ∧
      frontier (Ω₀ : Set Euclid3) ⊆ ⋃ i : Fin m, ball (x i) (r i) := by
  classical
  have hfr_cpt : IsCompact (frontier (Ω₀ : Set Euclid3)) :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hex : ∀ p : Euclid3, p ∈ frontier (Ω₀ : Set Euclid3) →
      ∃ r : ℝ, 0 < r ∧ ∃ C : SmoothBoundaryChart Ω₀ ψ p,
        closedBall p r ⊆ (C.U : Set Euclid3) := fun p hp ↦ by
    obtain ⟨C⟩ := exists_smoothBoundaryChart hΩ hp
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp C.U.isOpen p C.x₀_mem_U
    exact ⟨δ / 2, half_pos hδ, C, (closedBall_subset_ball (half_lt_self hδ)).trans hball⟩
  let r_of : Euclid3 → ℝ := fun p ↦
    if hp : p ∈ frontier (Ω₀ : Set Euclid3) then (hex p hp).choose else 1
  have hr_pos : ∀ p ∈ frontier (Ω₀ : Set Euclid3), 0 < r_of p := fun p hp ↦ by
    simp only [r_of, hp, ↓reduceDIte]
    exact (hex p hp).choose_spec.1
  have hC_ex : ∀ p ∈ frontier (Ω₀ : Set Euclid3),
      ∃ C : SmoothBoundaryChart Ω₀ ψ p, closedBall p (r_of p) ⊆ (C.U : Set Euclid3) := fun p hp ↦ by
    simp only [r_of, hp, ↓reduceDIte]
    exact (hex p hp).choose_spec.2
  have hcov : frontier (Ω₀ : Set Euclid3) ⊆
      ⋃ p ∈ frontier (Ω₀ : Set Euclid3), ball p (r_of p) := fun z hz ↦
    mem_iUnion₂.mpr ⟨z, hz, mem_ball_self (hr_pos z hz)⟩
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hfr_cpt.elim_finite_subcover_image
    (fun p _ ↦ isOpen_ball (x := p) (ε := r_of p)) hcov
  let l : List Euclid3 := ht_fin.toFinset.toList
  have hl_mem : ∀ i : Fin l.length, l[i] ∈ frontier (Ω₀ : Set Euclid3) := fun i ↦
    ht_sub (ht_fin.mem_toFinset.mp (Finset.mem_toList.mp (List.getElem_mem i.isLt)))
  have hC_fin : ∀ i : Fin l.length,
      ∃ C : SmoothBoundaryChart Ω₀ ψ l[i],
        closedBall l[i] (r_of l[i]) ⊆ (C.U : Set Euclid3) :=
    fun i ↦ hC_ex l[i] (hl_mem i)
  choose C hC_sub using hC_fin
  refine ⟨l.length, fun i ↦ l[i], C, fun i ↦ r_of l[i],
    fun i ↦ hr_pos l[i] (hl_mem i), hC_sub, fun z hz ↦ ?_⟩
  obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp (ht_cov hz)
  obtain ⟨k, hk, rfl⟩ :=
    List.mem_iff_getElem.mp (Finset.mem_toList.mpr (ht_fin.mem_toFinset.mpr hp))
  exact mem_iUnion.mpr ⟨⟨k, hk⟩, hzp⟩

/-- Smooth partition of unity on `closure Ω₀` subordinated to `Ω₀` and finitely many boundary
flattening charts covering `frontier Ω₀`. -/
private lemma exists_partition_of_unity_smoothConvexDomain
    {Ω₀ : Opens Euclid3} {ψ : Euclid3 → ℝ} (hΩ : SmoothConvexDomain Ω₀ ψ) :
    ∃ (m : ℕ) (x : Fin m → Euclid3) (C : ∀ i : Fin m, SmoothBoundaryChart Ω₀ ψ (x i))
      (θ₀ : Euclid3 → ℝ) (θ : Fin m → Euclid3 → ℝ),
      ContDiff ℝ ∞ θ₀ ∧ HasCompactSupport θ₀ ∧ tsupport θ₀ ⊆ (Ω₀ : Set Euclid3) ∧
      (∀ i, ContDiff ℝ ∞ (θ i) ∧ HasCompactSupport (θ i) ∧
        tsupport (θ i) ⊆ ((C i).U : Set Euclid3)) ∧
      (∀ z ∈ closure (Ω₀ : Set Euclid3), θ₀ z + ∑ i : Fin m, θ i z = 1) := by
  obtain ⟨m, x, C, r, -, hcl_sub, hfr_cov⟩ := exists_finite_boundary_chart_cover hΩ
  have hex_η : ∀ i : Fin m, ∃ η : Euclid3 → ℝ,
      ContDiff ℝ ∞ η ∧ range η ⊆ Icc 0 1 ∧
      closedBall (x i) (r i) ⊆ interior (η ⁻¹' {1}) ∧
      HasCompactSupport η ∧ tsupport η ⊆ ((C i).U : Set Euclid3) := fun i ↦
    (isCompact_closedBall (x i) (r i)).exists_contDiff_cutoff (C i).U.isOpen (hcl_sub i)
  choose η hη_cd hη_rng hη_one hη_cpt hη_supp using hex_η
  let V_cov : Set Euclid3 := ⋃ i : Fin m, ball (x i) (r i)
  have hV_open : IsOpen V_cov := isOpen_iUnion fun _ ↦ isOpen_ball
  let K₀ : Set Euclid3 := closure (Ω₀ : Set Euclid3) \ V_cov
  have hK₀_cpt : IsCompact K₀ := hΩ.isBounded.isCompact_closure.diff hV_open
  have hK₀_sub : K₀ ⊆ (Ω₀ : Set Euclid3) := fun z hz ↦ by
    by_contra hzΩ
    have hzfr : z ∈ frontier (Ω₀ : Set Euclid3) := by
      rw [Ω₀.isOpen.frontier_eq]
      exact ⟨hz.1, hzΩ⟩
    exact hz.2 (hfr_cov hzfr)
  obtain ⟨η₀, hη₀_cd, hη₀_rng, hη₀_one, hη₀_cpt, hη₀_supp⟩ :=
    hK₀_cpt.exists_contDiff_cutoff Ω₀.isOpen hK₀_sub
  let S : Euclid3 → ℝ := fun z ↦ η₀ z + ∑ i : Fin m, η i z
  have hS_cd : ContDiff ℝ ∞ S :=
    hη₀_cd.add (ContDiff.sum fun i _ ↦ hη_cd i)
  have hη₀_nn : ∀ z, 0 ≤ η₀ z := fun z ↦ (hη₀_rng ⟨z, rfl⟩).1
  have hη_nn : ∀ i z, 0 ≤ η i z := fun i z ↦ (hη_rng i ⟨z, rfl⟩).1
  have hS_ge_one : ∀ z ∈ closure (Ω₀ : Set Euclid3), 1 ≤ S z := fun z hz ↦ by
    by_cases hzV : z ∈ V_cov
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hzV
      have h1 : η i z = 1 := interior_subset (hη_one i (ball_subset_closedBall hi))
      have hsum : η i z ≤ ∑ j : Fin m, η j z :=
        Finset.single_le_sum (fun j _ ↦ hη_nn j z) (Finset.mem_univ i)
      dsimp only [S]
      linarith [hη₀_nn z]
    · have h1 : η₀ z = 1 := interior_subset (hη₀_one ⟨hz, hzV⟩)
      have hsum : 0 ≤ ∑ j : Fin m, η j z := Finset.sum_nonneg fun j _ ↦ hη_nn j z
      dsimp only [S]
      linarith
  let W_pos : Set Euclid3 := {z : Euclid3 | 0 < S z}
  have hW_open : IsOpen W_pos := isOpen_lt continuous_const hS_cd.continuous
  have hcl_W : closure (Ω₀ : Set Euclid3) ⊆ W_pos := fun z hz ↦
    lt_of_lt_of_le zero_lt_one (hS_ge_one z hz)
  obtain ⟨α, hα_cd, -, hα_one, -, hα_supp⟩ :=
    hΩ.isBounded.isCompact_closure.exists_contDiff_cutoff hW_open hcl_W
  have hinv_cdOn : ContDiffOn ℝ ∞ (fun z ↦ (S z)⁻¹) W_pos :=
    hS_cd.contDiffOn.inv fun z hz ↦ ne_of_gt hz
  have hq_cd : ContDiff ℝ ∞ (fun z ↦ α z * (S z)⁻¹) := by
    simpa only [smul_eq_mul] using
      hinv_cdOn.contDiff_smul_of_tsupport_subset hW_open hα_cd.contDiffOn hα_supp
  let θ₀ : Euclid3 → ℝ := fun z ↦ (α z * (S z)⁻¹) * η₀ z
  let θ : Fin m → Euclid3 → ℝ := fun i z ↦ (α z * (S z)⁻¹) * η i z
  refine ⟨m, x, C, θ₀, θ, hq_cd.mul hη₀_cd, hη₀_cpt.mul_left,
    tsupport_mul_subset_right.trans hη₀_supp,
    fun i ↦ ⟨hq_cd.mul (hη_cd i), (hη_cpt i).mul_left,
      tsupport_mul_subset_right.trans (hη_supp i)⟩,
    fun z hz ↦ ?_⟩
  have hαz : α z = 1 := interior_subset (hα_one hz)
  have hSz : S z ≠ 0 := ne_of_gt (hcl_W hz)
  dsimp only [θ₀, θ]
  rw [hαz, one_mul, ← Finset.mul_sum, ← mul_add]
  exact inv_mul_cancel₀ hSz

end SupportAndPartition

/-! ### Part 3: Smooth Boundary-Vanishing Density in `W^{2,2}(Ω₀) ∩ H¹₀(Ω₀)` -/

section SmoothDensity

/-- Interior piece approximation: a compactly supported `θ₀ • W` with `tsupport θ₀ ⊆ Ω₀` is
approximated in `W^{2,2}(Ω₀)` by globally smooth functions vanishing on `frontier Ω₀`. -/
private lemma exists_smooth_approx_interior_piece
    {Ω₀ : Opens Euclid3} {ψ : Euclid3 → ℝ} (hΩ : SmoothConvexDomain Ω₀ ψ)
    (W : Wkp volume Ω₀ 2 2) {θ₀ : Euclid3 → ℝ}
    (hθ₀_cd : ContDiff ℝ ∞ θ₀) (hθ₀_cpt : HasCompactSupport θ₀)
    (hθ₀_supp : tsupport θ₀ ⊆ (Ω₀ : Set Euclid3)) :
    let W₀ := Wkp.contDiffOnSMulL uniqueDiffOn_univ hΩ.isBounded.isCompact_closure (subset_univ _)
      2 hθ₀_cd.contDiffOn W
    ∃ (w : ℕ → Euclid3 → ℝ) (W_seq : ℕ → Wkp volume Ω₀ 2 2),
      (∀ n, ContDiff ℝ ∞ (w n)) ∧
      (∀ n, ∀ x ∈ frontier (Ω₀ : Set Euclid3), w n x = 0) ∧
      (∀ n, (Wkp.value 2 (W_seq n) : Euclid3 → ℝ) =ᵐ[volume.restrict (Ω₀ : Set Euclid3)] w n) ∧
      Tendsto W_seq atTop (𝓝 W₀) := by
  intro W₀
  let K₀ : Set Euclid3 := tsupport θ₀
  obtain ⟨ζ₀, hζ₀_cd, -, hζ₀_one, -, hζ₀_supp⟩ :=
    hθ₀_cpt.isCompact.exists_contDiff_cutoff Ω₀.isOpen hθ₀_supp
  have hW₀_zero : ∀ᵐ x ∂volume.restrict (Ω₀ : Set Euclid3), x ∉ K₀ → Wkp.value 2 W₀ x = 0 := by
    filter_upwards [Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hΩ.isBounded.isCompact_closure
      (subset_univ _) 2 hθ₀_cd.contDiffOn W] with x hx hxK
    rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul]
  obtain ⟨Wt₀, hWt₀⟩ := Wkp.exists_value_ae_eq_indicator_of_isClosed (V := (⊤ : Opens Euclid3))
    (isClosed_tsupport θ₀) (fun x hx ↦ hθ₀_supp hx.2) 2 W₀ hW₀_zero
  obtain ⟨G, g, hg_cd, hg_ae, hG_lim⟩ :=
    Wkp.exists_contDiff_approximation (mu := volume) (p := 2) ENNReal.ofNat_ne_top 2 Wt₀
  let Mζ := Wkp.contDiffOnSMulL (mu := volume) (Omega := Ω₀) (p := 2)
    uniqueDiffOn_univ hΩ.isBounded.isCompact_closure (subset_univ _) 2 hζ₀_cd.contDiffOn
  let W_seq : ℕ → Wkp volume Ω₀ 2 2 := fun n ↦ Mζ (Wkp.restrictL (le_top : Ω₀ ≤ ⊤) 2 (G n))
  let w : ℕ → Euclid3 → ℝ := fun n x ↦ ζ₀ x * g n x
  refine ⟨w, W_seq, fun n ↦ hζ₀_cd.mul (hg_cd n), fun n x hx ↦ ?_, fun n ↦ ?_, ?_⟩
  · have hxΩ : x ∉ (Ω₀ : Set Euclid3) := by
      rw [Ω₀.isOpen.frontier_eq] at hx
      exact hx.2
    have hxζ : x ∉ tsupport ζ₀ := fun h ↦ hxΩ (hζ₀_supp h)
    rw [show w n x = ζ₀ x * g n x from rfl, image_eq_zero_of_notMem_tsupport hxζ, zero_mul]
  · filter_upwards [Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hΩ.isBounded.isCompact_closure
        (subset_univ _) 2 hζ₀_cd.contDiffOn (Wkp.restrictL (le_top : Ω₀ ≤ ⊤) 2 (G n)),
      Wkp.value_restrictL_ae (le_top : Ω₀ ≤ ⊤) 2 (G n),
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (le_top : Ω₀ ≤ ⊤))
        (hg_ae n)] with x h1 h2 h3
    rw [h1, h2, h3]
  · have hres_Wt₀ : Wkp.restrictL (le_top : Ω₀ ≤ ⊤) 2 Wt₀ = W₀ := by
      refine Wkp.ext 2 (Lp.ext ?_)
      filter_upwards [Wkp.value_restrictL_ae (le_top : Ω₀ ≤ ⊤) 2 Wt₀,
        ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (le_top : Ω₀ ≤ ⊤)) hWt₀,
        ae_restrict_mem Ω₀.isOpen.measurableSet] with x h1 h2 hx
      rw [h1, h2, indicator_of_mem hx]
    have hMζ_W₀ : Mζ W₀ = W₀ := by
      refine Wkp.ext 2 (Lp.ext ?_)
      filter_upwards [Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hΩ.isBounded.isCompact_closure
          (subset_univ _) 2 hζ₀_cd.contDiffOn W₀,
        Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hΩ.isBounded.isCompact_closure
          (subset_univ _) 2 hθ₀_cd.contDiffOn W] with x h1 h2
      rw [h1, h2]
      by_cases hxK : x ∈ K₀
      · rw [interior_subset (hζ₀_one hxK), one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hxK, zero_mul, mul_zero]
    have hlim := ((Mζ.comp (Wkp.restrictL (le_top : Ω₀ ≤ ⊤) 2)).continuous.tendsto Wt₀).comp hG_lim
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, hres_Wt₀, hMζ_W₀] using hlim

/-- Odd `W^{2,2}(ℝ³)` extension of a compactly supported half-space piece `Vi` in `C.V ∩ {y₀ > 0}`
with zero boundary values on `{y₀ = 0}`. -/
private lemma exists_odd_extension_boundary_piece
    {V : Opens Euclid3} {K' : Set Euclid3} (hK'_cpt : IsCompact K')
    (hK'_sub_V : K' ⊆ (V : Set Euclid3))
    {Vi : Wkp volume (V ⊓ euclidHalfSpace) 2 2}
    (hVi_w1p0 : Wkp.firstOrder 1 Vi ∈ w1p0Submodule volume (V ⊓ euclidHalfSpace) 2)
    (hVi_zero_K' : ∀ᵐ y ∂volume.restrict ((V ⊓ euclidHalfSpace : Opens Euclid3) : Set Euclid3),
      y ∉ K' → Wkp.value 2 Vi y = 0) :
    ∃ Yi : Wkp volume (⊤ : Opens Euclid3) 2 2,
      Wkp.compL isChangeOfVariables_reflectFirst ENNReal.ofNat_ne_top Yi = -Yi ∧
      Wkp.restrictL (le_top : V ⊓ euclidHalfSpace ≤ ⊤) 2 Yi = Vi := by
  obtain ⟨Zi, hZi⟩ := Wkp.exists_value_ae_eq_indicator_of_isClosed (V := euclidHalfSpace)
    hK'_cpt.isClosed
    (fun y (hy : y ∈ (euclidHalfSpace : Set Euclid3) ∩ K') ↦
      (⟨hK'_sub_V hy.2, hy.1⟩ : y ∈ ((V ⊓ euclidHalfSpace : Opens Euclid3) : Set Euclid3)))
    2 Vi hVi_zero_K'
  have hZi_w1p0 : Wkp.firstOrder 1 Zi ∈ w1p0Submodule volume euclidHalfSpace 2 := by
    refine W1p.mem_w1p0Submodule_of_inter_eq_of_isCompact (U := V) ?_ hK'_cpt hK'_sub_V hVi_w1p0
      (by simpa only [Wkp.value_firstOrder] using hVi_zero_K') ?_
    · ext y
      simp only [Opens.coe_inf, mem_inter_iff]
      tauto
    · simpa only [Wkp.value_firstOrder] using hZi
  have hpre_symm : (normalHalfSpace (E := EuclideanSpace ℝ (Fin 2)) (0 : ℝ) :
      Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) =
      splitEuclid3.symm ⁻¹' (euclidHalfSpace : Set Euclid3) := by
    ext p
    simp [coe_euclidHalfSpace_eq_preimage_normalHalfSpace]
  obtain ⟨Zi_sp, hZi_sp_val, hZi_sp_0⟩ :=
    exists_wkp_two_comp_linearIsometryEquiv splitEuclid3.symm hpre_symm Zi
  obtain ⟨Yi_sp, hYi_sp_val, -⟩ :=
    Wkp.exists_value_ae_eq_sub_comp_normalReflection Zi_sp (hZi_sp_0 hZi_w1p0)
  have htop_pre : ((⊤ : Opens Euclid3) : Set Euclid3) =
      splitEuclid3 ⁻¹' ((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) := rfl
  obtain ⟨Yi, hYi_val, -⟩ :=
    exists_wkp_two_comp_linearIsometryEquiv splitEuclid3 htop_pre Yi_sp
  have hmp_sp : MeasurePreserving (splitEuclid3 : Euclid3 → _) volume volume :=
    splitEuclid3.measurePreserving
  have htop_eq : volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3) = (volume : Measure Euclid3) :=
    by rw [Opens.coe_top, Measure.restrict_univ]
  have hYi_formula : (Wkp.value 2 Yi : Euclid3 → ℝ) =ᵐ[volume]
      fun y ↦ (euclidHalfSpace : Set Euclid3).indicator (Wkp.value 2 Zi) y -
        (euclidHalfSpace : Set Euclid3).indicator (Wkp.value 2 Zi) (reflectFirst y) := by
    have hYi_v : (Wkp.value 2 Yi : Euclid3 → ℝ) =ᵐ[volume]
        fun y ↦ Wkp.value 2 Yi_sp (splitEuclid3 y) := by
      simpa only [htop_eq] using hYi_val
    have hZi_sp_ind : ∀ᵐ p ∂volume,
        (normalHalfSpace (E := EuclideanSpace ℝ (Fin 2)) (0 : ℝ) :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))).indicator (Wkp.value 2 Zi_sp) p =
        (normalHalfSpace (E := EuclideanSpace ℝ (Fin 2)) (0 : ℝ) :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))).indicator
          (fun q ↦ Wkp.value 2 Zi (splitEuclid3.symm q)) p := by
      have h1 := (ae_restrict_iff' (normalHalfSpace (E := EuclideanSpace ℝ (Fin 2))
        (0 : ℝ)).isOpen.measurableSet).mp hZi_sp_val
      filter_upwards [h1] with p hp
      by_cases hpH : p ∈ (normalHalfSpace (E := EuclideanSpace ℝ (Fin 2)) (0 : ℝ) :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))))
      · rw [indicator_of_mem hpH, indicator_of_mem hpH, hp hpH]
      · rw [indicator_of_notMem hpH, indicator_of_notMem hpH]
    have hmp_refl : MeasurePreserving
        (normalReflection (EuclideanSpace ℝ (Fin 2)) 0) volume volume :=
      measurePreserving_normalReflection (E := EuclideanSpace ℝ (Fin 2)) 0
    have h1 := hmp_sp.quasiMeasurePreserving.ae hYi_sp_val
    have h2 := hmp_sp.quasiMeasurePreserving.ae hZi_sp_ind
    have h3 := hmp_sp.quasiMeasurePreserving.ae (hmp_refl.quasiMeasurePreserving.ae hZi_sp_ind)
    filter_upwards [hYi_v, h1, h2, h3] with y hv hy1 hy2 hy3
    rw [hv, hy1, hy2, hy3]
    have hmem_iff : ∀ z : Euclid3,
        splitEuclid3 z ∈ (normalHalfSpace (E := EuclideanSpace ℝ (Fin 2)) (0 : ℝ) :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) ↔
        z ∈ (euclidHalfSpace : Set Euclid3) := fun z ↦ by
      rw [SetLike.mem_coe, mem_normalHalfSpace]
      rfl
    have hterm1 : (normalHalfSpace (E := EuclideanSpace ℝ (Fin 2)) (0 : ℝ) :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))).indicator
        (fun q ↦ Wkp.value 2 Zi (splitEuclid3.symm q)) (splitEuclid3 y) =
        (euclidHalfSpace : Set Euclid3).indicator (Wkp.value 2 Zi) y := by
      by_cases hyH : y ∈ (euclidHalfSpace : Set Euclid3)
      · rw [indicator_of_mem ((hmem_iff y).mpr hyH), indicator_of_mem hyH,
          splitEuclid3.symm_apply_apply]
      · rw [indicator_of_notMem (mt (hmem_iff y).mp hyH), indicator_of_notMem hyH]
    have hterm2 : (normalHalfSpace (E := EuclideanSpace ℝ (Fin 2)) (0 : ℝ) :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))).indicator
        (fun q ↦ Wkp.value 2 Zi (splitEuclid3.symm q))
        (normalReflection (EuclideanSpace ℝ (Fin 2)) 0 (splitEuclid3 y)) =
        (euclidHalfSpace : Set Euclid3).indicator (Wkp.value 2 Zi) (reflectFirst y) := by
      rw [← splitEuclid3_reflectFirst y]
      by_cases hyH : reflectFirst y ∈ (euclidHalfSpace : Set Euclid3)
      · rw [indicator_of_mem ((hmem_iff _).mpr hyH), indicator_of_mem hyH,
          splitEuclid3.symm_apply_apply]
      · rw [indicator_of_notMem (mt (hmem_iff _).mp hyH), indicator_of_notMem hyH]
    rw [hterm1, hterm2]
  refine ⟨Yi, ?_, ?_⟩
  · refine Wkp.ext 2 (Lp.ext ?_)
    have hmp_r : MeasurePreserving (reflectFirst : Euclid3 → Euclid3) volume volume :=
      reflectFirst.measurePreserving
    have hneg : (Wkp.value 2 (-Yi) : Euclid3 → ℝ)
        =ᵐ[volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)] fun y ↦ -Wkp.value 2 Yi y := by
      have h1 : Wkp.value 2 (-Yi) = -Wkp.value 2 Yi := by
        rw [← Wkp.valueL_apply, map_neg, Wkp.valueL_apply]
      rw [h1]
      exact Lp.coeFn_neg (Wkp.value 2 Yi)
    have hcomp := Wkp.value_compL_ae isChangeOfVariables_reflectFirst ENNReal.ofNat_ne_top Yi
    filter_upwards [hcomp, hneg, ae_restrict_of_ae hYi_formula,
      ae_restrict_of_ae (hmp_r.quasiMeasurePreserving.ae hYi_formula)] with y h1 h2 h3 h4
    rw [h1, h2, h3, h4, reflectFirst_reflectFirst y]
    ring
  · refine Wkp.ext 2 (Lp.ext ?_)
    filter_upwards [Wkp.value_restrictL_ae (le_top : V ⊓ euclidHalfSpace ≤ ⊤) 2 Yi,
      ae_restrict_of_ae hYi_formula,
      ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr (inf_le_right : V ⊓ euclidHalfSpace ≤ euclidHalfSpace)) hZi,
      ae_restrict_mem (V ⊓ euclidHalfSpace).isOpen.measurableSet] with y h1 h2 h3 hy
    have hyH : y ∈ (euclidHalfSpace : Set Euclid3) := hy.2
    have hnot : reflectFirst y ∉ (euclidHalfSpace : Set Euclid3) := by
      change ¬ (0 < reflectFirst y 0)
      rw [reflectFirst_apply_zero]
      have : 0 < y 0 := hyH
      linarith
    rw [h1, h2, indicator_of_mem hyH, indicator_of_notMem hnot, sub_zero, h3, indicator_of_mem hy]

/-- Boundary piece approximation: for a boundary chart `C` and smooth cutoff `θ` supported in
`C.U`, `θ • W` is approximated in `W^{2,2}(Ω₀)` by globally smooth functions vanishing on all of
`frontier Ω₀`. -/
private lemma exists_smooth_approx_boundary_piece
    {Ω₀ : Opens Euclid3} {ψ : Euclid3 → ℝ} (hΩ : SmoothConvexDomain Ω₀ ψ)
    {x₀ : Euclid3} (C : SmoothBoundaryChart Ω₀ ψ x₀)
    {W : Wkp volume Ω₀ 2 2} (hW0 : Wkp.firstOrder 1 W ∈ w1p0Submodule volume Ω₀ 2)
    {θ : Euclid3 → ℝ} (hθ_cd : ContDiff ℝ ∞ θ) (hθ_cpt : HasCompactSupport θ)
    (hθ_supp : tsupport θ ⊆ (C.U : Set Euclid3)) :
    let Wi := Wkp.contDiffOnSMulL uniqueDiffOn_univ hΩ.isBounded.isCompact_closure (subset_univ _)
      2 hθ_cd.contDiffOn W
    ∃ (w : ℕ → Euclid3 → ℝ) (W_seq : ℕ → Wkp volume Ω₀ 2 2),
      (∀ n, ContDiff ℝ ∞ (w n)) ∧
      (∀ n, ∀ x ∈ frontier (Ω₀ : Set Euclid3), w n x = 0) ∧
      (∀ n, (Wkp.value 2 (W_seq n) : Euclid3 → ℝ) =ᵐ[volume.restrict (Ω₀ : Set Euclid3)] w n) ∧
      Tendsto W_seq atTop (𝓝 Wi) := by
  intro Wi
  let K : Set Euclid3 := tsupport θ
  have hK_cpt : IsCompact K := hθ_cpt.isCompact
  obtain ⟨ζ, hζ_cd, -, hζ_one, -, hζ_supp⟩ :=
    hK_cpt.exists_contDiff_cutoff C.U.isOpen hθ_supp
  -- Step 1: Wi vanishes off K and has zero boundary values on Ω₀.
  have hWi_zero_K : ∀ᵐ x ∂volume.restrict (Ω₀ : Set Euclid3), x ∉ K → Wkp.value 2 Wi x = 0 := by
    filter_upwards [Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hΩ.isBounded.isCompact_closure
      (subset_univ _) 2 hθ_cd.contDiffOn W] with x hx hxK
    rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul]
  have hWi_w1p0 : Wkp.firstOrder 1 Wi ∈ w1p0Submodule volume Ω₀ 2 :=
    firstOrder_contDiffOnSMulL_mem_w1p0Submodule hΩ.isBounded.isCompact_closure hθ_cd hW0
  -- Step 2: Restrict to Ω₀ ⊓ C.U and pull back to C.V ⊓ euclidHalfSpace.
  let Wi_loc : Wkp volume (Ω₀ ⊓ C.U) 2 2 := Wkp.restrictL (inf_le_left : Ω₀ ⊓ C.U ≤ Ω₀) 2 Wi
  let Vi : Wkp volume (C.V ⊓ euclidHalfSpace) 2 2 :=
    Wkp.compL C.isCh_Φ_inter ENNReal.ofNat_ne_top Wi_loc
  let K' : Set Euclid3 := C.Ψ '' K
  have hK'_cpt : IsCompact K' := hK_cpt.image C.Ψ_contDiff.continuous
  have hK'_sub_V : K' ⊆ (C.V : Set Euclid3) := by
    rintro y ⟨x, hxK, rfl⟩
    exact C.isCh_Ψ.mapsTo (hθ_supp hxK)
  have hVi_zero_K' : ∀ᵐ y ∂volume.restrict ((C.V ⊓ euclidHalfSpace : Opens Euclid3) : Set Euclid3),
      y ∉ K' → Wkp.value 2 Vi y = 0 := by
    filter_upwards [Wkp.value_compL_ae C.isCh_Φ_inter ENNReal.ofNat_ne_top Wi_loc,
      C.isCh_Φ_inter.ae_comp (Wkp.value_restrictL_ae (inf_le_left : Ω₀ ⊓ C.U ≤ Ω₀) 2 Wi),
      C.isCh_Φ_inter.ae_comp (ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr (inf_le_left : Ω₀ ⊓ C.U ≤ Ω₀)) hWi_zero_K),
      ae_restrict_mem (C.V ⊓ euclidHalfSpace).isOpen.measurableSet] with y h1 h2 h3 hy hyK'
    rw [h1, h2]
    refine h3 fun hΦK ↦ hyK' ⟨C.Φ y, hΦK, C.leftInvOn hy.1⟩
  have hWi_loc_w1p0 : Wkp.firstOrder 1 Wi_loc ∈ w1p0Submodule volume (Ω₀ ⊓ C.U) 2 := by
    have hfo : Wkp.firstOrder 1 Wi_loc =
        W1p.restrictL (inf_le_left : Ω₀ ⊓ C.U ≤ Ω₀) (Wkp.firstOrder 1 Wi) := by
      rw [Wkp.firstOrder_one, Wkp.lowerOrder_restrictL, Wkp.restrictL_one, Wkp.firstOrder_one]
      rfl
    rw [hfo]
    exact W1p.restrictL_mem_w1p0Submodule_of_isCompact hK_cpt hθ_supp hWi_w1p0
      (by simpa only [Wkp.value_firstOrder] using hWi_zero_K)
  have hVi_w1p0 : Wkp.firstOrder 1 Vi ∈ w1p0Submodule volume (C.V ⊓ euclidHalfSpace) 2 := by
    rw [Wkp.firstOrder_compL]
    exact W1p.compL_mem_w1p0Submodule_of_leftInvOn C.Φ ENNReal.ofNat_ne_top
      C.isCh_Φ_inter.differentiableOn C.isCh_Φ_inter.injOn C.isCh_Φ_inter.mapsTo
      (fun x hx ↦ by
        rw [← norm_iteratedFDeriv_one]
        exact C.isCh_Φ_inter.norm_iteratedFDeriv_le 1 le_rfl (by omega) x hx)
      C.isCh_Φ_inter.pos C.isCh_Φ_inter.le_abs_det
      C.Ψ_contDiff.continuous.continuousOn C.mapsTo_Ψ_inter
      (C.leftInvOn.mono inter_subset_left) hWi_loc_w1p0
  -- Step 3: Odd reflection extension Yi ∈ W^{2,2}(ℝ³).
  obtain ⟨Yi, hYi_odd, hYi_res⟩ :=
    exists_odd_extension_boundary_piece hK'_cpt hK'_sub_V hVi_w1p0 hVi_zero_K'
  let T_refl : Wkp volume (⊤ : Opens Euclid3) 2 2 →L[ℝ] Wkp volume (⊤ : Opens Euclid3) 2 2 :=
    Wkp.compL isChangeOfVariables_reflectFirst ENNReal.ofNat_ne_top
  have htop_eq : volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3) = (volume : Measure Euclid3) :=
    by rw [Opens.coe_top, Measure.restrict_univ]
  -- Step 4: Mollify Yi and antisymmetrize.
  obtain ⟨G, g, hg_cd, hg_ae, hG_lim⟩ :=
    Wkp.exists_contDiff_approximation (mu := volume) (p := 2) ENNReal.ofNat_ne_top 2 Yi
  let H_seq : ℕ → Wkp volume (⊤ : Opens Euclid3) 2 2 :=
    fun n ↦ (1 / 2 : ℝ) • (G n - T_refl (G n))
  let h_seq : ℕ → Euclid3 → ℝ := fun n y ↦ (1 / 2 : ℝ) * (g n y - g n (reflectFirst y))
  have hH_lim : Tendsto H_seq atTop (𝓝 Yi) := by
    have hT_lim : Tendsto (fun n ↦ T_refl (G n)) atTop (𝓝 (T_refl Yi)) :=
      (T_refl.continuous.tendsto Yi).comp hG_lim
    have hsub := hG_lim.sub hT_lim
    have hsmul := hsub.const_smul (1 / 2 : ℝ)
    have htarget : (1 / 2 : ℝ) • (Yi - T_refl Yi) = Yi := by
      change (1 / 2 : ℝ) • (Yi - Wkp.compL isChangeOfVariables_reflectFirst ENNReal.ofNat_ne_top Yi)
        = Yi
      rw [hYi_odd, sub_neg_eq_add, ← two_smul ℝ Yi, smul_smul]
      norm_num
    simpa only [H_seq, htarget] using hsmul
  have hH_ae : ∀ n, (Wkp.value 2 (H_seq n) : Euclid3 → ℝ) =ᵐ[volume] h_seq n := fun n ↦ by
    have hmp_r : MeasurePreserving (reflectFirst : Euclid3 → Euclid3) volume volume :=
      reflectFirst.measurePreserving
    have hga : (Wkp.value 2 (G n) : Euclid3 → ℝ) =ᵐ[volume] g n := by
      simpa only [htop_eq] using hg_ae n
    have hTa : (Wkp.value 2 (T_refl (G n)) : Euclid3 → ℝ)
        =ᵐ[volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)]
        fun y ↦ g n (reflectFirst y) :=
      (Wkp.value_compL_ae isChangeOfVariables_reflectFirst ENNReal.ofNat_ne_top (G n)).trans
        (ae_restrict_of_ae (hmp_r.quasiMeasurePreserving.ae hga))
    have hval_H : Wkp.value 2 (H_seq n) =
        (1 / 2 : ℝ) • (Wkp.value 2 (G n) - Wkp.value 2 (T_refl (G n))) := by
      dsimp only [H_seq]
      rw [← Wkp.valueL_apply, map_smul, map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
    have hres : (Wkp.value 2 (H_seq n) : Euclid3 → ℝ)
        =ᵐ[volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)] h_seq n := by
      rw [hval_H]
      filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (Wkp.value 2 (G n) - Wkp.value 2 (T_refl (G n))),
        Lp.coeFn_sub (Wkp.value 2 (G n)) (Wkp.value 2 (T_refl (G n))),
        hg_ae n, hTa] with y h1 h2 h3 h4
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply, h3, h4]
    simpa only [htop_eq] using hres
  have hh_cd : ∀ n, ContDiff ℝ ∞ (h_seq n) := fun n ↦
    contDiff_const.mul ((hg_cd n).sub
      ((hg_cd n).comp reflectFirst.toContinuousLinearEquiv.contDiff))
  have hh_zero : ∀ n, ∀ y : Euclid3, y 0 = 0 → h_seq n y = 0 := fun n y hy ↦ by
    dsimp only [h_seq]
    rw [reflectFirst_eq_self_of_zero hy, sub_self, mul_zero]
  -- Step 5: Pull back to Ω₀ ⊓ C.U, cut off by ζ, and lift to Ω₀.
  have hcl_loc : IsCompact (closure ((Ω₀ ⊓ C.U : Opens Euclid3) : Set Euclid3)) :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_closure
      (closure_mono (SetLike.coe_subset_coe.mpr inf_le_left))
  let Mζ_loc := Wkp.contDiffOnSMulL (mu := volume) (Omega := Ω₀ ⊓ C.U) (p := 2)
    uniqueDiffOn_univ hcl_loc (subset_univ _) 2 hζ_cd.contDiffOn
  let compΨ_loc : Wkp volume (C.V ⊓ euclidHalfSpace) 2 2 →L[ℝ] Wkp volume (Ω₀ ⊓ C.U) 2 2 :=
    Wkp.compL C.isCh_Ψ_inter ENNReal.ofNat_ne_top
  let res_top : Wkp volume (⊤ : Opens Euclid3) 2 2 →L[ℝ] Wkp volume (C.V ⊓ euclidHalfSpace) 2 2 :=
    Wkp.restrictL (le_top : C.V ⊓ euclidHalfSpace ≤ ⊤) 2
  let pullL : Wkp volume (⊤ : Opens Euclid3) 2 2 →L[ℝ] Wkp volume (Ω₀ ⊓ C.U) 2 2 :=
    Mζ_loc.comp (compΨ_loc.comp res_top)
  have hpull_Yi : pullL Yi = Wi_loc := by
    dsimp only [pullL, compΨ_loc, res_top]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hYi_res]
    have hcomp_eq : Wkp.compL C.isCh_Ψ_inter ENNReal.ofNat_ne_top Vi = Wi_loc :=
      Wkp.compL_compL_of_rightInvOn C.isCh_Φ_inter C.isCh_Ψ_inter
        (C.rightInvOn.mono inter_subset_right) ENNReal.ofNat_ne_top Wi_loc
    rw [hcomp_eq]
    refine Wkp.ext 2 (Lp.ext ?_)
    filter_upwards [Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hcl_loc (subset_univ _) 2
        hζ_cd.contDiffOn Wi_loc,
      Wkp.value_restrictL_ae (inf_le_left : Ω₀ ⊓ C.U ≤ Ω₀) 2 Wi,
      ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr (inf_le_left : Ω₀ ⊓ C.U ≤ Ω₀)) hWi_zero_K] with x h1 h2 h3
    rw [h1, h2]
    by_cases hxK : x ∈ K
    · rw [interior_subset (hζ_one hxK), one_mul]
    · rw [h3 hxK, mul_zero]
  let w : ℕ → Euclid3 → ℝ := fun n x ↦ ζ x * h_seq n (C.Ψ x)
  have hw_cd : ∀ n, ContDiff ℝ ∞ (w n) := fun n ↦
    hζ_cd.mul ((hh_cd n).comp C.Ψ_contDiff)
  have hex_W : ∀ n, ∃ Wn : Wkp volume Ω₀ 2 2,
      (Wkp.value 2 Wn : Euclid3 → ℝ) =ᵐ[volume.restrict (Ω₀ : Set Euclid3)] w n := fun n ↦
    Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Ω₀) (p := 2) 2
      isOpen_univ ((hw_cd n).of_le (by simp)).contDiffOn hΩ.isBounded.isCompact_closure
      subset_closure (subset_univ _)
  choose W_seq hW_seq_ae using hex_W
  have hres_eq : ∀ n, Wkp.restrictL (inf_le_left : Ω₀ ⊓ C.U ≤ Ω₀) 2 (W_seq n) =
      pullL (H_seq n) := fun n ↦ by
    refine Wkp.ext 2 (Lp.ext ?_)
    have hH_ae' : (Wkp.value 2 (Wkp.restrictL (le_top : C.V ⊓ euclidHalfSpace ≤ ⊤) 2 (H_seq n)) :
        Euclid3 → ℝ) =ᵐ[volume.restrict ((C.V ⊓ euclidHalfSpace : Opens Euclid3) : Set Euclid3)]
        h_seq n :=
      (Wkp.value_restrictL_ae (le_top : C.V ⊓ euclidHalfSpace ≤ ⊤) 2 (H_seq n)).trans
        (ae_restrict_of_ae (hH_ae n))
    filter_upwards [Wkp.value_restrictL_ae (inf_le_left : Ω₀ ⊓ C.U ≤ Ω₀) 2 (W_seq n),
      ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr (inf_le_left : Ω₀ ⊓ C.U ≤ Ω₀)) (hW_seq_ae n),
      Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hcl_loc (subset_univ _) 2 hζ_cd.contDiffOn
        (Wkp.compL C.isCh_Ψ_inter ENNReal.ofNat_ne_top
          (Wkp.restrictL (le_top : C.V ⊓ euclidHalfSpace ≤ ⊤) 2 (H_seq n))),
      Wkp.value_compL_ae C.isCh_Ψ_inter ENNReal.ofNat_ne_top
        (Wkp.restrictL (le_top : C.V ⊓ euclidHalfSpace ≤ ⊤) 2 (H_seq n)),
      C.isCh_Ψ_inter.ae_comp hH_ae'] with x h1 h2 h3 h4 h5
    change Wkp.value 2 (Wkp.restrictL inf_le_left 2 (W_seq n)) x =
      Wkp.value 2 (Mζ_loc (Wkp.compL C.isCh_Ψ_inter ENNReal.ofNat_ne_top
        (Wkp.restrictL le_top 2 (H_seq n)))) x
    rw [h1, h2, h3, h4, h5]
  have hK_sub_ζ : K ⊆ tsupport ζ := fun x hx ↦ subset_tsupport ζ (by
    change ζ x ≠ 0
    rw [interior_subset (hζ_one hx)]
    exact one_ne_zero)
  refine ⟨w, W_seq, hw_cd, fun n x hx ↦ ?_, hW_seq_ae, ?_⟩
  · have hψx : ψ x = 0 := by rwa [hΩ.frontier_eq] at hx
    have hΨ0 : C.Ψ x 0 = 0 := by rw [C.Ψ_zero_eq, hψx, neg_zero]
    dsimp only [w]
    rw [hh_zero n (C.Ψ x) hΨ0, mul_zero]
  · refine tendsto_wkp_two_of_restrictL_of_ae_zero_compl (U := C.U)
      (isClosed_tsupport ζ) hζ_supp (fun n ↦ ?_) ?_ ?_
    · filter_upwards [hW_seq_ae n] with x hx hxζ
      rw [hx]
      dsimp only [w]
      rw [image_eq_zero_of_notMem_tsupport hxζ, zero_mul]
    · exact hWi_zero_K.mono fun x hx hxζ ↦ hx fun hxK ↦ hxζ (hK_sub_ζ hxK)
    · have hlim := (pullL.continuous.tendsto Yi).comp hH_lim
      rw [hpull_Yi] at hlim
      exact hlim.congr fun n ↦ (hres_eq n).symm

/-- **Smooth boundary-vanishing density in `W^{2,2}(Ω₀) ∩ H¹₀(Ω₀)`** on a `SmoothConvexDomain`. -/
private lemma exists_contDiff_zero_on_frontier_tendsto_w22
    {Ω₀ : Opens Euclid3} {ψ : Euclid3 → ℝ} (hΩ : SmoothConvexDomain Ω₀ ψ)
    {W : Wkp volume Ω₀ 2 2} (hW0 : Wkp.firstOrder 1 W ∈ w1p0Submodule volume Ω₀ 2) :
    ∃ (w : ℕ → Euclid3 → ℝ) (W_seq : ℕ → Wkp volume Ω₀ 2 2),
      (∀ n, ContDiff ℝ ∞ (w n)) ∧
      (∀ n, ∀ x ∈ frontier (Ω₀ : Set Euclid3), w n x = 0) ∧
      (∀ n, (Wkp.value 2 (W_seq n) : Euclid3 → ℝ) =ᵐ[volume.restrict (Ω₀ : Set Euclid3)] w n) ∧
      Tendsto W_seq atTop (𝓝 W) := by
  obtain ⟨m, x, C, θ₀, θ, hθ₀_cd, hθ₀_cpt, hθ₀_supp, hθ, hsum⟩ :=
    exists_partition_of_unity_smoothConvexDomain hΩ
  obtain ⟨w₀, W₀_seq, hw₀_cd, hw₀_fr, hW₀_ae, hW₀_lim⟩ :=
    exists_smooth_approx_interior_piece hΩ W hθ₀_cd hθ₀_cpt hθ₀_supp
  have hex_i : ∀ i : Fin m, ∃ (wi : ℕ → Euclid3 → ℝ) (Wi_seq : ℕ → Wkp volume Ω₀ 2 2),
      (∀ n, ContDiff ℝ ∞ (wi n)) ∧
      (∀ n, ∀ z ∈ frontier (Ω₀ : Set Euclid3), wi n z = 0) ∧
      (∀ n, (Wkp.value 2 (Wi_seq n) : Euclid3 → ℝ) =ᵐ[volume.restrict (Ω₀ : Set Euclid3)] wi n) ∧
      Tendsto Wi_seq atTop (𝓝 (Wkp.contDiffOnSMulL uniqueDiffOn_univ hΩ.isBounded.isCompact_closure
        (subset_univ _) 2 (hθ i).1.contDiffOn W)) := fun i ↦
    exists_smooth_approx_boundary_piece hΩ (C i) hW0 (hθ i).1 (hθ i).2.1 (hθ i).2.2
  choose wi Wi_seq hwi_cd hwi_fr hWi_ae hWi_lim using hex_i
  let w : ℕ → Euclid3 → ℝ := fun n z ↦ w₀ n z + ∑ i : Fin m, wi i n z
  let W_seq : ℕ → Wkp volume Ω₀ 2 2 := fun n ↦ W₀_seq n + ∑ i : Fin m, Wi_seq i n
  have hsum_W : Wkp.contDiffOnSMulL uniqueDiffOn_univ hΩ.isBounded.isCompact_closure
      (subset_univ _) 2 hθ₀_cd.contDiffOn W +
      ∑ i : Fin m, Wkp.contDiffOnSMulL uniqueDiffOn_univ hΩ.isBounded.isCompact_closure
        (subset_univ _) 2 (hθ i).1.contDiffOn W = W := by
    refine Wkp.ext 2 (Lp.ext ?_)
    have hval_sum : Wkp.value 2 (Wkp.contDiffOnSMulL uniqueDiffOn_univ
        hΩ.isBounded.isCompact_closure (subset_univ _) 2 hθ₀_cd.contDiffOn W +
        ∑ i : Fin m, Wkp.contDiffOnSMulL uniqueDiffOn_univ hΩ.isBounded.isCompact_closure
          (subset_univ _) 2 (hθ i).1.contDiffOn W) =
        Wkp.value 2 (Wkp.contDiffOnSMulL uniqueDiffOn_univ hΩ.isBounded.isCompact_closure
          (subset_univ _) 2 hθ₀_cd.contDiffOn W) +
        ∑ i : Fin m, Wkp.value 2 (Wkp.contDiffOnSMulL uniqueDiffOn_univ
          hΩ.isBounded.isCompact_closure (subset_univ _) 2 (hθ i).1.contDiffOn W) := by
      simp only [← Wkp.valueL_apply, map_add, map_sum]
    rw [hval_sum]
    have hae_finset : (↑(∑ i : Fin m, Wkp.value 2 (Wkp.contDiffOnSMulL uniqueDiffOn_univ
        hΩ.isBounded.isCompact_closure (subset_univ _) 2 (hθ i).1.contDiffOn W)) : Euclid3 → ℝ)
        =ᵐ[volume.restrict (Ω₀ : Set Euclid3)]
        fun z ↦ ∑ i : Fin m, θ i z * Wkp.value 2 W z := by
      refine (lp_coeFn_sum _ _).trans ?_
      have hall : ∀ᵐ z ∂volume.restrict (Ω₀ : Set Euclid3), ∀ i : Fin m,
          Wkp.value 2 (Wkp.contDiffOnSMulL uniqueDiffOn_univ hΩ.isBounded.isCompact_closure
            (subset_univ _) 2 (hθ i).1.contDiffOn W) z = θ i z * Wkp.value 2 W z :=
        ae_all_iff.mpr fun i ↦ Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ
          hΩ.isBounded.isCompact_closure (subset_univ _) 2 (hθ i).1.contDiffOn W
      filter_upwards [hall] with z hz
      simp only [Finset.sum_apply, hz]
    filter_upwards [Lp.coeFn_add
        (Wkp.value 2 (Wkp.contDiffOnSMulL uniqueDiffOn_univ hΩ.isBounded.isCompact_closure
          (subset_univ _) 2 hθ₀_cd.contDiffOn W))
        (∑ i : Fin m, Wkp.value 2 (Wkp.contDiffOnSMulL uniqueDiffOn_univ
          hΩ.isBounded.isCompact_closure (subset_univ _) 2 (hθ i).1.contDiffOn W)),
      Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ hΩ.isBounded.isCompact_closure
        (subset_univ _) 2 hθ₀_cd.contDiffOn W,
      hae_finset, ae_restrict_mem Ω₀.isOpen.measurableSet] with z h1 h2 h3 hz
    rw [h1, Pi.add_apply, h2, h3, ← Finset.sum_mul, ← add_mul, hsum z (subset_closure hz), one_mul]
  refine ⟨w, W_seq,
    fun n ↦ (hw₀_cd n).add (ContDiff.sum fun i _ ↦ hwi_cd i n),
    fun n z hz ↦ by simp [w, hw₀_fr n z hz, hwi_fr _ n z hz],
    fun n ↦ ?_, ?_⟩
  · have hval_n : Wkp.value 2 (W_seq n) =
        Wkp.value 2 (W₀_seq n) + ∑ i : Fin m, Wkp.value 2 (Wi_seq i n) := by
      simp only [W_seq, ← Wkp.valueL_apply, map_add, map_sum]
    rw [hval_n]
    have hae_finset : (↑(∑ i : Fin m, Wkp.value 2 (Wi_seq i n)) : Euclid3 → ℝ)
        =ᵐ[volume.restrict (Ω₀ : Set Euclid3)] fun z ↦ ∑ i : Fin m, wi i n z := by
      refine (lp_coeFn_sum _ _).trans ?_
      filter_upwards [ae_all_iff.mpr fun i ↦ hWi_ae i n] with z hz
      simp only [Finset.sum_apply, hz]
    filter_upwards [Lp.coeFn_add (Wkp.value 2 (W₀_seq n)) (∑ i : Fin m, Wkp.value 2 (Wi_seq i n)),
      hW₀_ae n, hae_finset] with z h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
  · rw [← hsum_W]
    exact hW₀_lim.add (tendsto_finsetSum Finset.univ fun i _ ↦ hWi_lim i)

end SmoothDensity

/-! ### Part 4: Passing Grisvard's Inequality to Weak `W^{2,2}(Ω₀)` Solutions -/

section SmoothConvexEstimate

/-- The trace of the weak Hessian of a `W^{2,2}(Ω₀)` lift of a weak Dirichlet solution of
`-Δu = f` equals `-f` almost everywhere on `Ω₀`. -/
private lemma trace_iteratedGradient_ae_eq_neg_of_isWeakSolutionDirichlet
    {Ω₀ : Opens Euclid3} {f : Lp ℝ 2 (volume.restrict (Ω₀ : Set Euclid3))}
    {u : W1p0 volume Ω₀ 2}
    (hu : PDE.IsWeakSolutionDirichlet (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 f u)
    {W : Wkp volume Ω₀ 2 2} (hW : Wkp.lowerOrder 1 W = (u : W1p volume Ω₀ 2)) :
    (fun x ↦ LinearMap.trace ℝ Euclid3 (Wkp.iteratedGradient 1 W x))
      =ᵐ[volume.restrict (Ω₀ : Set Euclid3)] fun x ↦ -f x := by
  have hf_loc : LocallyIntegrableOn (fun x ↦ -f x) (Ω₀ : Set Euclid3) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp f).neg.locallyIntegrable
      (by norm_num))
  refine (Wkp.forall_integral_laplacian_smul_value_eq_iff W hf_loc).mp fun φ ↦ ?_
  have hval_eq : Wkp.value 2 W = W1p.value (u : W1p volume Ω₀ 2) := by
    have h1 := Wkp.value_one (mu := volume) (Omega := Ω₀) (p := 2) (u : W1p volume Ω₀ 2)
    rw [Wkp.value_succ, hW, h1]
  rw [hval_eq,
    (W1p.hasWeakFDerivOn (u : W1p volume Ω₀ 2)).integral_laplacian_smul_eq_neg_integral_inner φ]
  let v : W1p0 volume Ω₀ 2 :=
    ⟨W1p.ofTestFunctionₗ volume Ω₀ 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have hv := (PDE.isWeakSolutionDirichlet_one_zero_zero_iff f u).mp hu v
  have hgrad_v : (W1p.gradient (v : W1p volume Ω₀ 2) : Euclid3 → Euclid3)
      =ᵐ[volume.restrict (Ω₀ : Set Euclid3)] ∇ (φ : Euclid3 → ℝ) := by
    change (W1p.gradient (W1p.ofTestFunctionₗ volume Ω₀ 2 φ) : Euclid3 → Euclid3) =ᵐ[_] _
    rw [W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae (mu := volume) 2 φ
  have hval_v : (W1p.value (v : W1p volume Ω₀ 2) : Euclid3 → ℝ)
      =ᵐ[volume.restrict (Ω₀ : Set Euclid3)] (φ : Euclid3 → ℝ) :=
    W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ
  have hlhs_set : (∫ x, ⟪∇ (φ : Euclid3 → ℝ) x, W1p.gradient (u : W1p volume Ω₀ 2) x⟫_ℝ) =
      ∫ x in (Ω₀ : Set Euclid3),
        ⟪∇ (φ : Euclid3 → ℝ) x, W1p.gradient (u : W1p volume Ω₀ 2) x⟫_ℝ := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    have hgx : ∇ (φ : Euclid3 → ℝ) x = 0 := by
      have h0 : fderiv ℝ (φ : Euclid3 → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset (tsupport_fderiv_subset ℝ h))
      simp [gradient, h0]
    rw [hgx, inner_zero_left]
  have hrhs_set : (∫ x, (φ : Euclid3 → ℝ) x • (-f x)) =
      -(∫ x in (Ω₀ : Set Euclid3), f x * (φ : Euclid3 → ℝ) x) := by
    rw [← integral_neg]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm.trans
      (integral_congr_ae (ae_of_all _ fun x ↦ by simp [smul_eq_mul, mul_comm]))
    have hφx : (φ : Euclid3 → ℝ) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)
    simp [hφx]
  rw [hlhs_set, hrhs_set]
  congr 1
  have h1 : (∫ x in (Ω₀ : Set Euclid3),
      ⟪∇ (φ : Euclid3 → ℝ) x, W1p.gradient (u : W1p volume Ω₀ 2) x⟫_ℝ) =
      ∫ x in (Ω₀ : Set Euclid3),
        W1p.gradient (v : W1p volume Ω₀ 2) x ⬝ᵥ W1p.gradient (u : W1p volume Ω₀ 2) x := by
    refine integral_congr_ae (hgrad_v.symm.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have h2 : (∫ x in (Ω₀ : Set Euclid3), f x * W1p.value (v : W1p volume Ω₀ 2) x) =
      ∫ x in (Ω₀ : Set Euclid3), f x * (φ : Euclid3 → ℝ) x :=
    integral_congr_ae (hval_v.mono fun x hx ↦ by dsimp only; rw [hx])
  exact h1.trans (hv.trans h2)

/-- Express the squared Hilbert--Schmidt norm of `T : Euclid3 →L[ℝ] Euclid3` as the sum of
squared matrix entries in the standard basis. -/
private lemma sq_hilbertSchmidtNorm_eq_sum_inner_sq (T : Euclid3 →L[ℝ] Euclid3) :
    T.hilbertSchmidtNorm ^ 2 =
      ∑ i : Fin 3, ∑ j : Fin 3,
        ⟪EuclideanSpace.single j (1 : ℝ), T (EuclideanSpace.single i (1 : ℝ))⟫_ℝ ^ 2 := by
  let e : OrthonormalBasis (Fin 3) ℝ Euclid3 := EuclideanSpace.basisFun (Fin 3) ℝ
  have he : ∀ k : Fin 3, e k = EuclideanSpace.single k (1 : ℝ) := fun k ↦ by
    simp [e, EuclideanSpace.basisFun_apply]
  rw [T.sq_hilbertSchmidtNorm e.toHilbertBasis, ContinuousLinearMap.hilbertSchmidtEnergy_def,
    tsum_fintype, ENNReal.toReal_sum (fun i _ ↦ ENNReal.pow_ne_top eNorm_ne_top)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_pow, toReal_eNorm, e.coe_toHilbertBasis, he i, ← e.sum_sq_norm_inner_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [he j, Real.norm_eq_abs, sq_abs]

/-- **Grisvard's $L^2$ Hessian inequality for weak Dirichlet solutions on a smooth convex domain.**
Every weak homogeneous Dirichlet solution `u ∈ H¹₀(Ω₀)` of `-Δu = f ∈ L²(Ω₀)` on a
`SmoothConvexDomain Ω₀ ψ` lifts to `W ∈ W^{2,2}(Ω₀)` whose weak Hessian satisfies
`∑_{i,j} ∫_{Ω₀} (D²W)_{ij}² ≤ ∫_{Ω₀} f²`. -/
theorem grisvard_hessian_le_on_smoothConvexDomain
    {Ω₀ : Opens Euclid3} {ψ : Euclid3 → ℝ} (hΩ : SmoothConvexDomain Ω₀ ψ)
    {f : Lp ℝ 2 (volume.restrict (Ω₀ : Set Euclid3))} {u : W1p0 volume Ω₀ 2}
    (hu : PDE.IsWeakSolutionDirichlet (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 f u) :
    ∃ W : Wkp volume Ω₀ 2 2,
      Wkp.lowerOrder 1 W = (u : W1p volume Ω₀ 2) ∧
      ∑ i : Fin 3, ∑ j : Fin 3,
        ∫ x in (Ω₀ : Set Euclid3),
          ⟪EuclideanSpace.single j (1 : ℝ),
            Wkp.iteratedGradient 1 W x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ ^ 2 ≤
        ∫ x in (Ω₀ : Set Euclid3), (f x) ^ 2 := by
  obtain ⟨W, hW⟩ := exists_w22_of_isWeakSolutionDirichlet_smoothConvexDomain hΩ hu
  have hW0 : Wkp.firstOrder 1 W ∈ w1p0Submodule volume Ω₀ 2 := by
    rw [Wkp.firstOrder_one, hW]
    exact u.2
  obtain ⟨w, W_seq, hw_cd, hw_fr, hW_ae, hW_lim⟩ :=
    exists_contDiff_zero_on_frontier_tendsto_w22 hΩ hW0
  let μ : Measure Euclid3 := volume.restrict (Ω₀ : Set Euclid3)
  let entryL (i j : Fin 3) : (Euclid3 →L[ℝ] Euclid3) →L[ℝ] ℝ :=
    (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).comp
      (ContinuousLinearMap.apply ℝ Euclid3 (EuclideanSpace.single i (1 : ℝ)))
  have hhess_lim : Tendsto (fun n ↦ Wkp.iteratedGradient 1 (W_seq n)) atTop
      (𝓝 (Wkp.iteratedGradient 1 W)) :=
    ((Wkp.tendsto_iff_lowerOrder_iteratedGradient 1).mp hW_lim).2
  -- Define L² norm squared expressions for entries and trace.
  have hLHS_lim : Tendsto (fun n ↦
      ∑ i : Fin 3, ∑ j : Fin 3, ‖(entryL i j).compLpL 2 μ (Wkp.iteratedGradient 1 (W_seq n))‖ ^ 2)
      atTop
      (𝓝 (∑ i : Fin 3, ∑ j : Fin 3,
        ‖(entryL i j).compLpL 2 μ (Wkp.iteratedGradient 1 W)‖ ^ 2)) :=
    tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum Finset.univ fun j _ ↦
        ((((entryL i j).compLpL 2 μ).continuous.tendsto _).comp hhess_lim).norm.pow 2
  have hRHS_lim : Tendsto (fun n ↦
      ‖(traceCLM ℝ Euclid3).compLpL 2 μ (Wkp.iteratedGradient 1 (W_seq n))‖ ^ 2)
      atTop
      (𝓝 (‖(traceCLM ℝ Euclid3).compLpL 2 μ (Wkp.iteratedGradient 1 W)‖ ^ 2)) :=
    ((((traceCLM ℝ Euclid3).compLpL 2 μ).continuous.tendsto _).comp hhess_lim).norm.pow 2
  -- For each n, the smooth Bochner-Reilly inequality gives LHS_n ≤ RHS_n.
  have hstep : ∀ n : ℕ,
      ∑ i : Fin 3, ∑ j : Fin 3,
        ‖(entryL i j).compLpL 2 μ (Wkp.iteratedGradient 1 (W_seq n))‖ ^ 2 ≤
      ‖(traceCLM ℝ Euclid3).compLpL 2 μ (Wkp.iteratedGradient 1 (W_seq n))‖ ^ 2 := fun n ↦ by
    have hD2_ae : (Wkp.iteratedGradient 1 (W_seq n) : Euclid3 → Euclid3 →L[ℝ] Euclid3) =ᵐ[μ]
        TauCeti.iteratedGradientChain (w n) 1 :=
      Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 (W_seq n)
        ((hw_cd n).of_le (by simp)).contDiffOn (hW_ae n)
    have hboch := setIntegral_sq_hilbertSchmidtNorm_le_sq_laplacian_of_smoothConvexDomain hΩ
      ((hw_cd n).of_le (by simp)) (hw_fr n)
    have hLHS_n : ∑ i : Fin 3, ∑ j : Fin 3,
        ‖(entryL i j).compLpL 2 μ (Wkp.iteratedGradient 1 (W_seq n))‖ ^ 2 =
        ∫ x in (Ω₀ : Set Euclid3),
          (TauCeti.iteratedGradientChain (w n) 1 x).hilbertSchmidtNorm ^ 2 := by
      have hterm (i j : Fin 3) :
          ‖(entryL i j).compLpL 2 μ (Wkp.iteratedGradient 1 (W_seq n))‖ ^ 2 =
          ∫ x in (Ω₀ : Set Euclid3),
            ⟪EuclideanSpace.single j (1 : ℝ),
              TauCeti.iteratedGradientChain (w n) 1 x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        refine integral_congr_ae ?_
        filter_upwards [(entryL i j).coeFn_compLpL (Wkp.iteratedGradient 1 (W_seq n)), hD2_ae]
          with x h1 h2
        rw [h1, h2, Real.norm_eq_abs, sq_abs]
        rfl
      simp_rw [hterm]
      have hint (i j : Fin 3) : IntegrableOn (fun x ↦
          ⟪EuclideanSpace.single j (1 : ℝ),
            TauCeti.iteratedGradientChain (w n) 1 x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ ^ 2)
          (Ω₀ : Set Euclid3) volume := by
        have hcont : Continuous (TauCeti.iteratedGradientChain (w n) 1) := by
          have hg_cd : ContDiff ℝ 2 (∇ (w n)) :=
            (toDual ℝ Euclid3).symm.contDiff.comp ((hw_cd n).fderiv_right (by simp))
          have h1 : TauCeti.iteratedGradientChain (w n) 1 = fderiv ℝ (∇ (w n)) := by
            ext x v
            simp [TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero]
          rw [h1]
          exact hg_cd.continuous_fderiv (by simp)
        have hsq_cont : Continuous (fun x ↦
            ⟪EuclideanSpace.single j (1 : ℝ),
              TauCeti.iteratedGradientChain (w n) 1 x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ ^ 2) :=
          by fun_prop
        exact (hsq_cont.continuousOn.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set
          subset_closure
      have hsum_int : ∀ i : Fin 3,
          ∑ j : Fin 3, ∫ x in (Ω₀ : Set Euclid3),
            ⟪EuclideanSpace.single j (1 : ℝ),
              TauCeti.iteratedGradientChain (w n) 1 x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ ^ 2 =
          ∫ x in (Ω₀ : Set Euclid3), ∑ j : Fin 3,
            ⟪EuclideanSpace.single j (1 : ℝ),
              TauCeti.iteratedGradientChain (w n) 1 x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ ^ 2 :=
        fun i ↦ (integral_finsetSum Finset.univ fun j _ ↦ hint i j).symm
      simp_rw [hsum_int]
      rw [← integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
      exact integral_congr_ae (ae_of_all _ fun x ↦ (sq_hilbertSchmidtNorm_eq_sum_inner_sq _).symm)
    have hRHS_n :
        ‖(traceCLM ℝ Euclid3).compLpL 2 μ (Wkp.iteratedGradient 1 (W_seq n))‖ ^ 2 =
        ∫ x in (Ω₀ : Set Euclid3), (Δ (w n) x) ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [(traceCLM ℝ Euclid3).coeFn_compLpL (Wkp.iteratedGradient 1 (W_seq n)),
        hD2_ae] with x h1 h2
      rw [h1, h2, traceCLM_apply, Real.norm_eq_abs, sq_abs,
        TauCeti.laplacian_eq_trace_iteratedGradientChain_one]
    rw [hLHS_n, hRHS_n]
    exact hboch
  have hlim_le := le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Eventually.of_forall hstep)
  refine ⟨W, hW, ?_⟩
  have hLHS_W : ∑ i : Fin 3, ∑ j : Fin 3,
      ‖(entryL i j).compLpL 2 μ (Wkp.iteratedGradient 1 W)‖ ^ 2 =
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ x in (Ω₀ : Set Euclid3),
        ⟪EuclideanSpace.single j (1 : ℝ),
          Wkp.iteratedGradient 1 W x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [(entryL i j).coeFn_compLpL (Wkp.iteratedGradient 1 W)] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
    rfl
  have hRHS_W : ‖(traceCLM ℝ Euclid3).compLpL 2 μ (Wkp.iteratedGradient 1 W)‖ ^ 2 =
      ∫ x in (Ω₀ : Set Euclid3), (f x) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [(traceCLM ℝ Euclid3).coeFn_compLpL (Wkp.iteratedGradient 1 W),
      trace_iteratedGradient_ae_eq_neg_of_isWeakSolutionDirichlet hu hW] with x h1 h2
    rw [h1, traceCLM_apply, h2, norm_neg, Real.norm_eq_abs, sq_abs]
  rwa [hLHS_W, hRHS_W] at hlim_le

end SmoothConvexEstimate

end MeasureTheory
