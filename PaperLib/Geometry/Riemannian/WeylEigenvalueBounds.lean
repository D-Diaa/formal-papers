module

public import PaperLib.Geometry.Riemannian.LaplaceBeltramiSpectrum

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import PaperLib.Geometry.Riemannian.WeylRayleighUpper
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.PDE.Spectrum.Box
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Geometry.Manifold.PartitionOfUnity.Square
import TauCeti.Geometry.Manifold.Riemannian.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Two-Sided Weyl Eigenvalue Bounds on Compact Riemannian Manifolds

This module proves unconditionally under standard Lean axioms the two-sided Weyl eigenvalue law
$c_1 k^{2/d} \le \lambda_k \le c_2 k^{2/d}$ ($k \ge 1$) for any Laplace--Beltrami spectral
resolution on a connected compact smooth boundaryless Riemannian manifold of dimension $d \ge 1$.

The upper bound and Rayleigh inequalities are proved in
`PaperLib.Geometry.Riemannian.WeylRayleighUpper`. This module establishes the Dirichlet box sine
Hilbert basis, the box Dirichlet spectral inequality, mode counting, the pointwise IMS localization
identity, the lower Weyl bound, and the combined two-sided Weyl theorem.

## Main results

* `PaperLib.Riemannian.weyl_eigenvalue_bounds`: two-sided Weyl bounds
  $c_1 k^{2/d} \le \lambda_k \le c_2 k^{2/d}$ ($k \ge 1$) for any
  `LaplaceBeltramiSpectralResolution I M` on a connected compact smooth boundaryless Riemannian
  manifold of positive dimension $d$.

## References

* I. Chavel, *Eigenvalues in Riemannian Geometry*, Pure and Applied Mathematics, Vol. 115, Academic
  Press, Orlando, FL, 1984, Chapter I, §I.3, and Chapter VI, Theorem 1,
  ISBN 978-0-12-170640-3.
* R. Courant and D. Hilbert, *Methods of Mathematical Physics*, Vol. I, Interscience, New York,
  1953, Chapter VI, §4.
-/

public section

noncomputable section

open Bundle Filter Laplacian MeasureTheory Metric Set TauCeti TauCeti.Manifold TauCeti.PDE
  TopologicalSpace
open scoped ComplexConjugate ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal Real
  Topology

namespace PaperLib.Riemannian

private abbrev WeylModelEuclid (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private def weylBasisAlign (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] WeylModelEuclid E :=
  ((Module.finBasis ℝ E).equiv (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis
    (Equiv.refl _)).toContinuousLinearEquiv

private lemma map_weylBasisAlign_addHaar {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measure.map (weylBasisAlign E) (Module.finBasis ℝ E).addHaar =
      (volume : Measure (WeylModelEuclid E)) := by
  have hmap : (Module.finBasis ℝ E).map (weylBasisAlign E).toLinearEquiv =
      (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis := by
    ext k
    simp [weylBasisAlign]
  rw [Module.Basis.map_addHaar, hmap, OrthonormalBasis.addHaar_eq_volume]

section WeylLower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [CompactSpace M] [Nonempty M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-! ### 1. Box Dirichlet sine Hilbert basis, spectral inequality, and mode counting -/

private lemma integral_cos_int_mul_pi_div (L : ℝ) (hL : 0 < L) (n : ℤ) (hn : n ≠ 0) :
    ∫ t in (0 : ℝ)..L, Real.cos ((n * Real.pi / L) * t) = 0 := by
  set α : ℝ := (n : ℝ) * Real.pi / L
  have hα_ne : α ≠ 0 := div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hn) Real.pi_ne_zero) hL.ne'
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) L,
      HasDerivAt (fun x ↦ α⁻¹ * Real.sin (α * x)) (Real.cos (α * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x ↦ α * x) α t := by simpa using (hasDerivAt_id t).const_mul α
    have h2 : HasDerivAt (fun x ↦ Real.sin (α * x)) (Real.cos (α * t) * α) t :=
      (Real.hasDerivAt_sin (α * t)).comp t h1
    have h3 : HasDerivAt (fun x ↦ α⁻¹ * Real.sin (α * x)) (α⁻¹ * (Real.cos (α * t) * α)) t :=
      h2.const_mul α⁻¹
    have heq : α⁻¹ * (Real.cos (α * t) * α) = Real.cos (α * t) := by field_simp [hα_ne]
    rwa [heq] at h3
  have hint : IntervalIntegrable (fun t ↦ Real.cos (α * t)) volume 0 L :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hαL : α * L = (n : ℝ) * Real.pi := div_mul_cancel₀ _ hL.ne'
  rw [hαL, Real.sin_int_mul_pi, mul_zero, mul_zero, Real.sin_zero, mul_zero, sub_self]

private lemma integral_Ioo_sin_mul_sin {a b : ℝ} (hab : a < b) (m n : ℕ+) :
    ∫ x in Ioo a b,
        Real.sin (((m : ℕ) * Real.pi / (b - a)) * (x - a)) *
          Real.sin (((n : ℕ) * Real.pi / (b - a)) * (x - a)) ∂volume =
      if m = n then (b - a) / 2 else 0 := by
  have hL : 0 < b - a := sub_pos.mpr hab
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  have hsub := intervalIntegral.integral_comp_sub_right
    (f := fun t ↦ Real.sin (((m : ℕ) * Real.pi / (b - a)) * t) *
      Real.sin (((n : ℕ) * Real.pi / (b - a)) * t)) a (a := a) (b := b)
  rw [sub_self] at hsub
  rw [hsub]
  have hpt : (fun t ↦ Real.sin (((m : ℕ) * Real.pi / (b - a)) * t) *
      Real.sin (((n : ℕ) * Real.pi / (b - a)) * t)) = fun t ↦
      (1 / 2 : ℝ) * (Real.cos ((((m : ℤ) - (n : ℤ)) * Real.pi / (b - a)) * t) -
        Real.cos ((((m : ℤ) + (n : ℤ)) * Real.pi / (b - a)) * t)) := by
    ext t
    have htrig := Real.two_mul_sin_mul_sin (((m : ℕ) * Real.pi / (b - a)) * t)
      (((n : ℕ) * Real.pi / (b - a)) * t)
    have harg1 : ((m : ℕ) * Real.pi / (b - a)) * t - ((n : ℕ) * Real.pi / (b - a)) * t =
        (((m : ℤ) - (n : ℤ)) * Real.pi / (b - a)) * t := by push_cast; ring
    have harg2 : ((m : ℕ) * Real.pi / (b - a)) * t + ((n : ℕ) * Real.pi / (b - a)) * t =
        (((m : ℤ) + (n : ℤ)) * Real.pi / (b - a)) * t := by push_cast; ring
    rw [harg1, harg2] at htrig
    linarith
  have hint1 : IntervalIntegrable
      (fun t ↦ Real.cos ((((m : ℤ) - (n : ℤ)) * Real.pi / (b - a)) * t)) volume 0 (b - a) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun t ↦ Real.cos ((((m : ℤ) + (n : ℤ)) * Real.pi / (b - a)) * t)) volume 0 (b - a) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [hpt, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint1 hint2]
  have hm_pos : 0 < (m : ℕ) := m.2
  have hn_pos : 0 < (n : ℕ) := n.2
  have hsum_ne : ((m : ℤ) + (n : ℤ)) ≠ 0 := by omega
  have h2 := integral_cos_int_mul_pi_div (b - a) hL ((m : ℤ) + (n : ℤ)) hsum_ne
  rw [Int.cast_add] at h2
  rw [h2, sub_zero]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte, sub_self, zero_mul, zero_div, Real.cos_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    ring
  · simp only [hmn, ↓reduceIte]
    have hdiff_ne : ((m : ℤ) - (n : ℤ)) ≠ 0 := fun h ↦ hmn (PNat.eq (by omega))
    have h1 := integral_cos_int_mul_pi_div (b - a) hL ((m : ℤ) - (n : ℤ)) hdiff_ne
    rw [Int.cast_sub] at h1
    rw [h1, mul_zero]

private lemma setIntegral_boxSineMode_mul {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (m n : Fin d → ℕ+) :
    ∫ x in (boxDomain a b : Set (EuclideanSpace ℝ (Fin d))),
        boxSineMode a b (fun i ↦ (m i : ℕ)) x *
          boxSineMode a b (fun i ↦ (n i : ℕ)) x ∂volume =
      if m = n then ∏ i : Fin d, (b i - a i) / 2 else 0 := by
  let T := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hT : MeasurePreserving T volume volume := PiLp.volume_preserving_toLp (Fin d)
  have hpre : T ⁻¹' (boxDomain a b : Set (EuclideanSpace ℝ (Fin d))) =
      univ.pi fun i ↦ Ioo (a i) (b i) := by
    ext y; simp [T]
  have hTΩ : MeasurePreserving T (volume.restrict (univ.pi fun i ↦ Ioo (a i) (b i)))
      (volume.restrict (boxDomain a b : Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [← hpre]
    exact hT.restrict_preimage (boxDomain a b).isOpen.measurableSet
  rw [← hTΩ.integral_comp']
  have hpi : (volume : Measure (Fin d → ℝ)).restrict (univ.pi fun i ↦ Ioo (a i) (b i)) =
      Measure.pi (fun i : Fin d ↦ (volume : Measure ℝ).restrict (Ioo (a i) (b i))) :=
    Measure.restrict_pi_pi (μ := fun _ : Fin d ↦ (volume : Measure ℝ))
      (s := fun i ↦ Ioo (a i) (b i))
  rw [hpi]
  let g_coord : (i : Fin d) → ℝ → ℝ := fun i t ↦
    Real.sin (((m i : ℕ) * Real.pi / (b i - a i)) * (t - a i)) *
      Real.sin (((n i : ℕ) * Real.pi / (b i - a i)) * (t - a i))
  have hprod : (fun y : Fin d → ℝ ↦
      boxSineMode a b (fun i ↦ (m i : ℕ)) (T y) * boxSineMode a b (fun i ↦ (n i : ℕ)) (T y)) =
      fun y : Fin d → ℝ ↦ ∏ i : Fin d, g_coord i (y i) := by
    ext y
    simp only [boxSineMode_def, T, MeasurableEquiv.coe_toLp, Finset.prod_mul_distrib, g_coord]
  rw [hprod, integral_fintype_prod_eq_prod g_coord]
  simp only [g_coord]
  simp_rw [integral_Ioo_sin_mul_sin (hab _)]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp only [hmn, ↓reduceIte]
    have hex : ∃ i : Fin d, m i ≠ n i := by
      by_contra hall; push Not at hall; exact hmn (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- **Box Dirichlet spectral inequality**: if $w \in C^2(\mathbb{R}^d)$ is supported in
`boxDomain a b` and is $L^2$-orthogonal to every separated sine mode with eigenvalue $< T$, then
$T \int_Q w^2 \le \int_Q \|Dw\|^2$. -/
private lemma box_dirichlet_spectral_ineq {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContDiff ℝ 2 w)
    (hwt : tsupport w ⊆ (boxDomain a b : Set (EuclideanSpace ℝ (Fin d))))
    {T : ℝ}
    (horth : ∀ m : Fin d → ℕ+,
      (∑ i : Fin d, ((m i : ℕ) * Real.pi / (b i - a i)) ^ 2) < T →
      ∫ x in (boxDomain a b : Set (EuclideanSpace ℝ (Fin d))),
        w x * boxSineMode a b (fun i ↦ (m i : ℕ)) x ∂volume = 0) :
    T * ∫ x in (boxDomain a b : Set (EuclideanSpace ℝ (Fin d))), w x ^ 2 ∂volume ≤
      ∫ x in (boxDomain a b : Set (EuclideanSpace ℝ (Fin d))), ‖fderiv ℝ w x‖ ^ 2 ∂volume := by
  set Q := boxDomain a b
  set ν : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))
  have hQb : Bornology.IsBounded (Q : Set (EuclideanSpace ℝ (Fin d))) := isBounded_boxDomain a b
  have _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hQb.measure_lt_top.ne
  set volBox : ℝ := ∏ i : Fin d, (b i - a i) / 2
  have hvolBox_pos : 0 < volBox := Finset.prod_pos fun i _ ↦ half_pos (sub_pos.mpr (hab i))
  set c_norm : ℝ := (Real.sqrt volBox)⁻¹
  have hc_pos : 0 < c_norm := inv_pos.mpr (Real.sqrt_pos.mpr hvolBox_pos)
  have hmode_mem : ∀ m : Fin d → ℕ+,
      MemLp (fun x ↦ c_norm * boxSineMode a b (fun i ↦ (m i : ℕ)) x) 2 ν := by
    intro m
    have hcont : Continuous fun x ↦ c_norm * boxSineMode a b (fun i ↦ (m i : ℕ)) x :=
      continuous_const.mul (contDiff_boxSineMode a b _).continuous
    obtain ⟨C, hC⟩ := hQb.isCompact_closure.exists_bound_of_continuousOn hcont.continuousOn
    refine MemLp.of_bound hcont.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem Q.isOpen.measurableSet] with x hx
    exact hC x (subset_closure hx)
  let e_vec : (Fin d → ℕ+) → Lp ℝ 2 ν := fun m ↦ (hmode_mem m).toLp _
  have he_orth : Orthonormal ℝ e_vec := by
    rw [orthonormal_iff_ite]
    intro m n
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪e_vec m x, e_vec n x⟫_ℝ) =ᵐ[ν]
        fun x ↦ c_norm ^ 2 * (boxSineMode a b (fun i ↦ (m i : ℕ)) x *
          boxSineMode a b (fun i ↦ (n i : ℕ)) x) := by
      filter_upwards [(hmode_mem m).coeFn_toLp, (hmode_mem n).coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial]; ring
    rw [integral_congr_ae hae, integral_const_mul, setIntegral_boxSineMode_mul hab m n]
    split_ifs with hmn
    · dsimp only [c_norm]
      rw [inv_pow, Real.sq_sqrt hvolBox_pos.le, inv_mul_cancel₀ hvolBox_pos.ne']
    · simp
  have he_bot : (Submodule.span ℝ (Set.range e_vec))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    have h0 : ∀ m : Fin d → ℕ+, ⟪e_vec m, f⟫_ℝ = 0 := fun m ↦
      (Submodule.mem_orthogonal _ f).mp hf (e_vec m) (Submodule.subset_span ⟨m, rfl⟩)
    have hint_f : IntegrableOn (f : EuclideanSpace ℝ (Fin d) → ℝ) Q volume :=
      (Lp.memLp f).integrable one_le_two
    have hae0 := ae_eq_zero_of_forall_setIntegral_mul_boxSineMode_eq_zero (mu := volume) hint_f
      fun k hk ↦ by
        let m : Fin d → ℕ+ := fun i ↦ ⟨k i, hk i⟩
        have hm := h0 m
        rw [L2.inner_def] at hm
        have hae : (fun x ↦ ⟪e_vec m x, f x⟫_ℝ) =ᵐ[ν]
            fun x ↦ c_norm * (f x * boxSineMode a b k x) := by
          filter_upwards [(hmode_mem m).coeFn_toLp] with x hx
          rw [hx, RCLike.inner_apply, conj_trivial]
          change f x * (c_norm * boxSineMode a b k x) = c_norm * (f x * boxSineMode a b k x)
          ring
        rw [integral_congr_ae hae, integral_const_mul] at hm
        exact (mul_eq_zero.mp hm).resolve_left hc_pos.ne'
    exact Lp.ext (hae0.trans (Lp.coeFn_zero ℝ 2 ν).symm)
  let B_box : HilbertBasis (Fin d → ℕ+) ℝ (Lp ℝ 2 ν) :=
    HilbertBasis.mkOfOrthogonalEqBot he_orth he_bot
  have hB_eq : ∀ m, B_box m = e_vec m := fun m ↦
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot he_orth he_bot) m
  have hw_mem : MemLp w 2 ν := by
    obtain ⟨C, hC⟩ := hQb.isCompact_closure.exists_bound_of_continuousOn hw.continuous.continuousOn
    refine MemLp.of_bound hw.continuous.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem Q.isOpen.measurableSet] with x hx
    exact hC x (subset_closure hx)
  have hgrad_cont : Continuous (∇ w) := by
    have h1 : Continuous (fderiv ℝ w) := (hw.of_le one_le_two).continuous_fderiv one_ne_zero
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp h1
  have hgrad_mem : MemLp (∇ w) 2 ν := by
    obtain ⟨C, hC⟩ := hQb.isCompact_closure.exists_bound_of_continuousOn hgrad_cont.continuousOn
    refine MemLp.of_bound hgrad_cont.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem Q.isOpen.measurableSet] with x hx
    exact hC x (subset_closure hx)
  have hΔ_cont : Continuous (Δ w) := hw.continuous_laplacian
  have hΔ_mem : MemLp (Δ w) 2 ν := by
    obtain ⟨C, hC⟩ := hQb.isCompact_closure.exists_bound_of_continuousOn hΔ_cont.continuousOn
    refine MemLp.of_bound hΔ_cont.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem Q.isOpen.measurableSet] with x hx
    exact hC x (subset_closure hx)
  obtain ⟨U, hUv, hUg⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn (mu := volume) (p := 2)
    (hw.of_le one_le_two).contDiffOn hw_mem hgrad_mem
  have hw_front : ∀ x ∈ frontier (Q : Set (EuclideanSpace ℝ (Fin d))), w x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦
      (Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr Q.isOpen) hx) (hwt hmem)
  let u₀ : W1p0 volume Q 2 :=
    ⟨U, W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top hQb
      hw.continuous.continuousOn hw_front hUv⟩
  let negΔLp : Lp ℝ 2 ν := hΔ_mem.neg.toLp (-Δ w)
  have hcoeff_Δ : ∀ m : Fin d → ℕ+,
      ⟪negΔLp, B_box m⟫_ℝ =
        (∑ i : Fin d, ((m i : ℕ) * Real.pi / (b i - a i)) ^ 2) * ⟪W1p.value U, B_box m⟫_ℝ := by
    intro m
    obtain ⟨u_m, hum_val, hum_eig⟩ :=
      exists_value_ae_eq_boxSineMode_and_energyFormH1_eq (mu := volume) hab (fun i ↦ (m i : ℕ))
    have hBm_eq : B_box m = c_norm • W1p.value (u_m : W1p volume Q 2) := by
      rw [hB_eq m]
      apply Lp.ext
      filter_upwards [(hmode_mem m).coeFn_toLp,
        Lp.coeFn_smul c_norm (W1p.value (u_m : W1p volume Q 2)), hum_val] with x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
    have hinner_Δ : ⟪negΔLp, W1p.value (u_m : W1p volume Q 2)⟫_ℝ =
        energyFormH1 (fun _ ↦ 1) 0 0 U (u_m : W1p volume Q 2) := by
      rw [energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul hw.contDiffOn hUv hΔ_mem u_m,
        L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hΔ_mem.neg.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, Pi.neg_apply, mul_comm]
    have hsymm : ∀ᵐ _x ∂ν, (1 : Matrix (Fin d) (Fin d) ℝ).IsSymm := ae_of_all _ fun _ ↦
      Matrix.isSymm_one
    rw [hBm_eq, real_inner_smul_right, real_inner_smul_right, hinner_Δ,
      energyFormH1_comm_of_isSymm_ae hsymm U (u_m : W1p volume Q 2), hum_eig u₀,
      real_inner_comm (W1p.value (u_m : W1p volume Q 2)) (W1p.value U)]
    ring
  have hinner_grad : ⟪negΔLp, W1p.value U⟫_ℝ =
      ∫ x in (Q : Set (EuclideanSpace ℝ (Fin d))), ‖fderiv ℝ w x‖ ^ 2 ∂volume := by
    have h1 : ⟪negΔLp, W1p.value U⟫_ℝ = energyFormH1 (fun _ ↦ 1) 0 0 U U := by
      have h := energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul
        hw.contDiffOn hUv hΔ_mem u₀
      rw [L2.inner_def, h]
      refine integral_congr_ae ?_
      filter_upwards [hΔ_mem.neg.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, Pi.neg_apply, mul_comm]
    rw [h1, energyFormH1_one_zero_zero_eq_inner, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hUg] with x hx
    rw [hx, real_inner_self_eq_norm_sq, norm_gradient_eq_norm_fderiv]
  have hinner_val : ⟪W1p.value U, W1p.value U⟫_ℝ =
      ∫ x in (Q : Set (EuclideanSpace ℝ (Fin d))), w x ^ 2 ∂volume := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hUv] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  have hsum_grad : HasSum
      (fun m : Fin d → ℕ+ ↦
        (∑ i : Fin d, ((m i : ℕ) * Real.pi / (b i - a i)) ^ 2) * ⟪W1p.value U, B_box m⟫_ℝ ^ 2)
      (∫ x in (Q : Set (EuclideanSpace ℝ (Fin d))), ‖fderiv ℝ w x‖ ^ 2 ∂volume) := by
    have h := B_box.hasSum_inner_mul_inner negΔLp (W1p.value U)
    rw [hinner_grad] at h
    have hfun : (fun m : Fin d → ℕ+ ↦ ⟪negΔLp, B_box m⟫_ℝ * ⟪B_box m, W1p.value U⟫_ℝ) =
        fun m : Fin d → ℕ+ ↦
          (∑ i : Fin d, ((m i : ℕ) * Real.pi / (b i - a i)) ^ 2) *
            ⟪W1p.value U, B_box m⟫_ℝ ^ 2 := by
      ext m
      rw [hcoeff_Δ m, real_inner_comm (B_box m) (W1p.value U)]
      ring
    rwa [hfun] at h
  have hsum_val : HasSum (fun m : Fin d → ℕ+ ↦ ⟪W1p.value U, B_box m⟫_ℝ ^ 2)
      (∫ x in (Q : Set (EuclideanSpace ℝ (Fin d))), w x ^ 2 ∂volume) := by
    have h := B_box.hasSum_inner_mul_inner (W1p.value U) (W1p.value U)
    rw [hinner_val] at h
    have hfun : (fun m : Fin d → ℕ+ ↦ ⟪W1p.value U, B_box m⟫_ℝ * ⟪B_box m, W1p.value U⟫_ℝ) =
        fun m : Fin d → ℕ+ ↦ ⟪W1p.value U, B_box m⟫_ℝ ^ 2 := by
      ext m
      rw [real_inner_comm (B_box m) (W1p.value U), sq]
    rwa [hfun] at h
  refine hasSum_le (fun m ↦ ?_) (hsum_val.mul_left T) hsum_grad
  by_cases hmT : (∑ i : Fin d, ((m i : ℕ) * Real.pi / (b i - a i)) ^ 2) < T
  · have h0 : ⟪W1p.value U, B_box m⟫_ℝ = 0 := by
      rw [hB_eq m, L2.inner_def]
      have hae : (fun x ↦ ⟪W1p.value U x, e_vec m x⟫_ℝ) =ᵐ[ν]
          fun x ↦ c_norm * (w x * boxSineMode a b (fun i ↦ (m i : ℕ)) x) := by
        filter_upwards [hUv, (hmode_mem m).coeFn_toLp] with x h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial]; ring
      rw [integral_congr_ae hae, integral_const_mul, horth m hmT, mul_zero]
    simp [h0]
  · exact mul_le_mul_of_nonneg_right (not_lt.mp hmT) (sq_nonneg _)

/-- Cardinality bound for Dirichlet cube modes with eigenvalue `< T` on a cube of side `2 δ`. -/
private lemma finite_and_card_low_cube_modes_le {d : ℕ} {δ T : ℝ} (hδ : 0 < δ) (hT : 0 ≤ T) :
    let S : Set (Fin d → ℕ+) :=
      {m | (∑ i : Fin d, ((m i : ℕ) * Real.pi / (2 * δ)) ^ 2) < T}
    ∃ hfin : S.Finite,
      (hfin.toFinset.card : ℝ) ≤ (2 * δ / Real.pi) ^ d * T ^ ((d : ℝ) / 2) := by
  set K : ℕ := Nat.floor ((2 * δ / Real.pi) * Real.sqrt T)
  let S : Set (Fin d → ℕ+) := {m | (∑ i : Fin d, ((m i : ℕ) * Real.pi / (2 * δ)) ^ 2) < T}
  have hm_le : ∀ m ∈ S, ∀ i : Fin d, (m i : ℕ) ≤ K := by
    intro m hm i
    change (∑ j : Fin d, ((m j : ℕ) * Real.pi / (2 * δ)) ^ 2) < T at hm
    have hterm : ((m i : ℕ) * Real.pi / (2 * δ)) ^ 2 ≤ T :=
      (Finset.single_le_sum (f := fun j : Fin d ↦ ((m j : ℕ) * Real.pi / (2 * δ)) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hm.le
    have hsqrt : ((m i : ℕ) * Real.pi / (2 * δ)) ≤ Real.sqrt T :=
      Real.le_sqrt_of_sq_le hterm
    have hbound : ((m i : ℕ) : ℝ) ≤ (2 * δ / Real.pi) * Real.sqrt T := by
      have hmul := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ 2 * δ / Real.pi by positivity)
      have heq : (2 * δ / Real.pi) * ((m i : ℕ) * Real.pi / (2 * δ)) = ((m i : ℕ) : ℝ) := by
        field_simp [hδ.ne', Real.pi_ne_zero]
      linarith
    exact Nat.le_floor hbound
  let emb : (Fin d → Fin K) → (Fin d → ℕ+) := fun f i ↦ ⟨(f i : ℕ) + 1, Nat.succ_pos _⟩
  have hsub : S ⊆ Set.range emb := by
    intro m hm
    refine ⟨fun i ↦ ⟨(m i : ℕ) - 1, ?_⟩, ?_⟩
    · have h1 : (m i : ℕ) ≤ K := hm_le m hm i
      have hpos : 0 < (m i : ℕ) := (m i).2
      omega
    · ext i
      apply PNat.eq
      have hpos : 0 < (m i : ℕ) := (m i).2
      change (m i : ℕ) - 1 + 1 = (m i : ℕ)
      omega
  have hfin : S.Finite := (Set.finite_range emb).subset hsub
  refine ⟨hfin, ?_⟩
  have hcard_le : hfin.toFinset.card ≤ K ^ d := by
    have hsub_fs : hfin.toFinset ⊆ Finset.univ.image emb := by
      intro m hm
      obtain ⟨f, rfl⟩ := hsub (hfin.mem_toFinset.mp hm)
      exact Finset.mem_image_of_mem emb (Finset.mem_univ f)
    calc hfin.toFinset.card ≤ (Finset.univ.image emb).card := Finset.card_le_card hsub_fs
      _ ≤ (Finset.univ : Finset (Fin d → Fin K)).card := Finset.card_image_le
      _ = K ^ d := by simp [Fintype.card_pi]
  have hK_le : (K : ℝ) ≤ (2 * δ / Real.pi) * Real.sqrt T := Nat.floor_le (by positivity)
  calc (hfin.toFinset.card : ℝ) ≤ (K : ℝ) ^ d := by exact_mod_cast hcard_le
    _ ≤ ((2 * δ / Real.pi) * Real.sqrt T) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le d
    _ = (2 * δ / Real.pi) ^ d * (Real.sqrt T) ^ d := mul_pow _ _ d
    _ = (2 * δ / Real.pi) ^ d * T ^ ((d : ℝ) / 2) := by
        congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hT]
        congr 1; ring

/-! ### 2. IMS localization identity and lower Weyl bound -/

omit [I.Boundaryless] [T2Space M] [ConnectedSpace M] [CompactSpace M]
  [Nonempty M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **IMS pointwise identity**: if $\sum_{r} \chi_r^2 = 1$, then for every $C^1$ function $g$,
$\sum_r \|\nabla(\chi_r g)\|^2 = \|\nabla g\|^2 + (\sum_r \|\nabla \chi_r\|^2) g^2$. -/
private lemma ims_sum_norm_sq_mgradient {R : ℕ} (χ : Fin R → C^∞⟮I, M; ℝ⟯)
    (hsum1 : ∀ x : M, ∑ r : Fin R, (χ r x) ^ 2 = 1) {g : M → ℝ} (hg : MDifferentiable I 𝓘(ℝ) g)
    (x : M) :
    ∑ r : Fin R, ‖mgradient I (fun y ↦ χ r y * g y) x‖ ^ 2 =
      ‖mgradient I g x‖ ^ 2 + (∑ r : Fin R, ‖mgradient I (χ r) x‖ ^ 2) * g x ^ 2 := by
  have hχ_md : ∀ r : Fin R, MDifferentiable I 𝓘(ℝ) (χ r : M → ℝ) := fun r ↦
    ((χ r).contMDiff.of_le (by simp)).mdifferentiable one_ne_zero
  have hsum_grad_zero : ∑ r : Fin R, (2 * χ r x) • mgradient I (χ r) x = 0 := by
    have hgrad_sum : ∀ s : Finset (Fin R),
        mgradient I (fun y ↦ ∑ r ∈ s, (χ r y) ^ 2) x =
          ∑ r ∈ s, (2 * χ r x) • mgradient I (χ r) x := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have ha_md : MDifferentiable I 𝓘(ℝ) (fun y ↦ (χ a y) ^ 2) := by
          have : (fun y ↦ (χ a y) ^ 2) = (χ a : M → ℝ) * (χ a : M → ℝ) := by ext y; simp [sq]
          rw [this]; exact (hχ_md a).mul (hχ_md a)
        have hs_md : MDifferentiable I 𝓘(ℝ) (fun y ↦ ∑ r ∈ s, (χ r y) ^ 2) := by
          clear ih ha
          induction s using Finset.induction_on with
          | empty => simpa using mdifferentiable_const
          | @insert b t hb iht =>
            have hpt : (fun y ↦ ∑ r ∈ insert b t, (χ r y) ^ 2) =
                (fun y ↦ (χ b y) ^ 2) + (fun y ↦ ∑ r ∈ t, (χ r y) ^ 2) := by
              ext y; simp [Finset.sum_insert hb]
            rw [hpt]
            have hb_md : MDifferentiable I 𝓘(ℝ) (fun y ↦ (χ b y) ^ 2) := by
              have : (fun y ↦ (χ b y) ^ 2) = (χ b : M → ℝ) * (χ b : M → ℝ) := by ext y; simp [sq]
              rw [this]; exact (hχ_md b).mul (hχ_md b)
            exact hb_md.add iht
        have hpt : (fun y ↦ ∑ r ∈ insert a s, (χ r y) ^ 2) =
            (fun y ↦ (χ a y) ^ 2) + (fun y ↦ ∑ r ∈ s, (χ r y) ^ 2) := by
          ext y; simp [Finset.sum_insert ha]
        rw [hpt, mgradient_add ha_md hs_md, Pi.add_apply, ih, Finset.sum_insert ha]
        have hsq : (fun y ↦ (χ a y) ^ 2) = (χ a : M → ℝ) * (χ a : M → ℝ) := by ext y; simp [sq]
        rw [hsq, mgradient_mul (hχ_md a) (hχ_md a), two_mul, add_smul]
    have hfun1 : (fun y : M ↦ ∑ r : Fin R, (χ r y) ^ 2) = fun _ : M ↦ (1 : ℝ) := funext hsum1
    have h0 := hgrad_sum Finset.univ
    rw [hfun1, mgradient_const, Pi.zero_apply] at h0
    exact h0.symm
  have hexp : ∀ r : Fin R, ‖mgradient I (fun y ↦ χ r y * g y) x‖ ^ 2 =
      (χ r x) ^ 2 * ‖mgradient I g x‖ ^ 2 +
        g x * ⟪(2 * χ r x) • mgradient I (χ r) x, mgradient I g x⟫_ℝ +
        ‖mgradient I (χ r) x‖ ^ 2 * g x ^ 2 := by
    intro r
    have hm := congrFun (mgradient_mul (hχ_md r) hg) x
    change ‖mgradient I ((χ r : M → ℝ) * g) x‖ ^ 2 = _
    rw [hm, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_comm (mgradient I g x) (mgradient I (χ r) x)]
    ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← sum_inner]
  rw [hsum1 x, hsum_grad_zero, inner_zero_left, mul_zero, add_zero, one_mul]

omit [I.Boundaryless] [T2Space M] [ConnectedSpace M] [Nonempty M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Single-chart Dirichlet spectral inequality: if a smooth cutoff `χ` is supported in the aligned
chart cube `U` around `pr` and `χ * g` is orthogonal to all separated sine modes with eigenvalue
`< T`, then `T * ∫ (χ g)^2 ≤ 4 * ‖L⁻¹‖^2 * C_pt^2 * ∫ ‖∇(χ g)‖^2`. -/
private lemma chart_box_dirichlet_step
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (pr : M) {δ C_pt : ℝ} (hδ : 0 < δ)
    (hQ_sub : (weylBasisAlign E).symm ''
      (boxDomain (fun i ↦ weylBasisAlign E (extChartAt I pr pr) i - δ)
        (fun i ↦ weylBasisAlign E (extChartAt I pr pr) i + δ) : Set (WeylModelEuclid E)) ⊆
      (extChartAt I pr).target)
    (hQ_cmp : ∀ y ∈ (boxDomain (fun i ↦ weylBasisAlign E (extChartAt I pr pr) i - δ)
        (fun i ↦ weylBasisAlign E (extChartAt I pr pr) i + δ) : Set (WeylModelEuclid E)),
      (∀ f : M → ℝ,
        ‖fderiv ℝ (f ∘ (extChartAt I pr).symm) ((weylBasisAlign E).symm y)‖ ≤
          C_pt * ‖mgradient I f ((extChartAt I pr).symm ((weylBasisAlign E).symm y))‖) ∧
      chartVolumeDensity (I := I) pr ((extChartAt I pr).symm ((weylBasisAlign E).symm y)) ∈
        Ioo (chartVolumeDensity (I := I) pr pr / 2) (2 * chartVolumeDensity (I := I) pr pr))
    (χ : C^∞⟮I, M; ℝ⟯)
    (hχ_tsupp : tsupport (χ : M → ℝ) ⊆
      (extChartAt I pr).source ∩ (extChartAt I pr) ⁻¹'
        ((weylBasisAlign E).symm ''
          (boxDomain (fun i ↦ weylBasisAlign E (extChartAt I pr pr) i - δ)
            (fun i ↦ weylBasisAlign E (extChartAt I pr pr) i + δ) : Set (WeylModelEuclid E))))
    {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) 2 g) {T : ℝ} (hT : 0 ≤ T)
    (horth : ∀ m : Fin (Module.finrank ℝ E) → ℕ+,
      (∑ i : Fin (Module.finrank ℝ E),
        ((m i : ℕ) * Real.pi / ((weylBasisAlign E (extChartAt I pr pr) i + δ) -
          (weylBasisAlign E (extChartAt I pr pr) i - δ))) ^ 2) < T →
      ∫ y in (boxDomain (fun i ↦ weylBasisAlign E (extChartAt I pr pr) i - δ)
          (fun i ↦ weylBasisAlign E (extChartAt I pr pr) i + δ) : Set (WeylModelEuclid E)),
        (χ ((extChartAt I pr).symm ((weylBasisAlign E).symm y)) *
          g ((extChartAt I pr).symm ((weylBasisAlign E).symm y))) *
          boxSineMode (fun i ↦ weylBasisAlign E (extChartAt I pr pr) i - δ)
            (fun i ↦ weylBasisAlign E (extChartAt I pr pr) i + δ)
            (fun i ↦ (m i : ℕ)) y ∂volume = 0) :
    T * ∫ x, (χ x * g x) ^ 2 ∂riemannianVolume I M ≤
      (4 * (‖(weylBasisAlign E).symm.toContinuousLinearMap‖ * C_pt) ^ 2) *
        ∫ x, ‖mgradient I (fun y ↦ χ y * g y) x‖ ^ 2 ∂riemannianVolume I M := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have _ : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
  have _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  set dV := riemannianVolume I M
  set L := weylBasisAlign E
  set φr := extChartAt I pr
  set ρr := chartVolumeDensity (I := I) pr
  let a_r : Fin (Module.finrank ℝ E) → ℝ := fun i ↦ L (φr pr) i - δ
  let b_r : Fin (Module.finrank ℝ E) → ℝ := fun i ↦ L (φr pr) i + δ
  let Q_r : Opens (WeylModelEuclid E) := boxDomain a_r b_r
  let U_r : Set M := φr.source ∩ φr ⁻¹' (L.symm '' (Q_r : Set (WeylModelEuclid E)))
  have hUr_open : IsOpen U_r :=
    isOpen_extChartAt_preimage' pr (L.symm.toHomeomorph.isOpenMap _ Q_r.isOpen)
  have hmp_L : MeasurePreserving L (Module.finBasis ℝ E).addHaar
      (volume : Measure (WeylModelEuclid E)) :=
    ⟨L.continuous.measurable, map_weylBasisAlign_addHaar⟩
  have hρr_pos : 0 < ρr pr := chartVolumeDensity_pos pr
    (FiberBundle.mem_baseSet_trivializationAt' pr)
  let w_r : WeylModelEuclid E → ℝ := (Q_r : Set (WeylModelEuclid E)).indicator
    fun y ↦ χ (φr.symm (L.symm y)) * g (φr.symm (L.symm y))
  let K_M : Set M := tsupport (χ : M → ℝ)
  have hKM_comp : IsCompact K_M := isClosed_closure.isCompact
  have hKM_sub : K_M ⊆ U_r := hχ_tsupp
  let K_Q : Set (WeylModelEuclid E) := (fun x ↦ L (φr x)) '' K_M
  have hKQ_comp : IsCompact K_Q := hKM_comp.image_of_continuousOn
    (L.continuous.comp_continuousOn
      ((continuousOn_extChartAt pr).mono (hKM_sub.trans inter_subset_left)))
  have hKQ_sub : K_Q ⊆ (Q_r : Set (WeylModelEuclid E)) := by
    rintro _ ⟨x, hx, rfl⟩
    rcases (hKM_sub hx).2 with ⟨y, hy, hzy⟩
    have hyeq : L (φr x) = y := by rw [← hzy, L.apply_symm_apply]
    dsimp only
    rwa [hyeq]
  have hwr_zero_off_KQ : ∀ y ∉ K_Q, w_r y = 0 := by
    intro y hy
    dsimp only [w_r]
    by_cases hyQ : y ∈ (Q_r : Set (WeylModelEuclid E))
    · rw [indicator_of_mem hyQ]
      have hx_not : φr.symm (L.symm y) ∉ K_M := fun hmem ↦ hy <| by
        refine ⟨φr.symm (L.symm y), hmem, ?_⟩
        have hzt : L.symm y ∈ φr.target := hQ_sub ⟨y, hyQ, rfl⟩
        dsimp only
        rw [φr.right_inv hzt, L.apply_symm_apply]
      simp [image_eq_zero_of_notMem_tsupport hx_not]
    · exact indicator_of_notMem hyQ _
  have hwr_tsupp : tsupport w_r ⊆ (Q_r : Set (WeylModelEuclid E)) :=
    (closure_minimal (fun y hy ↦ by_contra fun hnot ↦
      Function.mem_support.mp hy (hwr_zero_off_KQ y hnot)) hKQ_comp.isClosed).trans hKQ_sub
  have hwr_diff : ContDiff ℝ 2 w_r := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyQ : y ∈ (Q_r : Set (WeylModelEuclid E))
    · have hev : w_r =ᶠ[𝓝 y] fun z ↦ χ (φr.symm (L.symm z)) * g (φr.symm (L.symm z)) :=
        Filter.eventually_of_mem (Q_r.isOpen.mem_nhds hyQ) fun z hz ↦ indicator_of_mem hz _
      have hsymm : ContMDiffOn 𝓘(ℝ, WeylModelEuclid E) I 2 (fun z ↦ φr.symm (L.symm z)) Q_r :=
        ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) pr).of_le (by simp)).comp
          L.symm.contDiff.contMDiff.contMDiffOn (fun z hz ↦ hQ_sub ⟨z, hz, rfl⟩)
      have hprod : ContMDiffOn 𝓘(ℝ, WeylModelEuclid E) 𝓘(ℝ) 2
          (fun z ↦ χ (φr.symm (L.symm z)) * g (φr.symm (L.symm z))) Q_r :=
        (((χ.contMDiff.of_le (by simp)).mul hg).comp_contMDiffOn hsymm)
      have hcd : ContDiffOn ℝ 2
          (fun z ↦ χ (φr.symm (L.symm z)) * g (φr.symm (L.symm z))) Q_r :=
        contMDiffOn_iff_contDiffOn.mp hprod
      exact (hcd.contDiffAt (Q_r.isOpen.mem_nhds hyQ)).congr_of_eventuallyEq hev
    · have hy_not : y ∉ K_Q := fun hmem ↦ hyQ (hKQ_sub hmem)
      have hev : w_r =ᶠ[𝓝 y] 0 :=
        Filter.eventually_of_mem (hKQ_comp.isClosed.isOpen_compl.mem_nhds hy_not)
          fun z hz ↦ hwr_zero_off_KQ z hz
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hab_r : ∀ i, a_r i < b_r i := fun i ↦ by dsimp only [a_r, b_r]; linarith
  have hbox_ineq := box_dirichlet_spectral_ineq hab_r hwr_diff hwr_tsupp fun m hm ↦ by
    have hcongr : ∫ y in (Q_r : Set (WeylModelEuclid E)),
          w_r y * boxSineMode a_r b_r (fun i ↦ (m i : ℕ)) y ∂volume =
        ∫ y in (Q_r : Set (WeylModelEuclid E)),
          (χ (φr.symm (L.symm y)) * g (φr.symm (L.symm y))) *
            boxSineMode a_r b_r (fun i ↦ (m i : ℕ)) y ∂volume :=
      setIntegral_congr_fun Q_r.isOpen.measurableSet fun y hy ↦ by
        simp [w_r, indicator_of_mem hy]
    rw [hcongr]
    exact horth m hm
  have hUr_sub_src : U_r ⊆ (chartAt H pr).source := by
    rw [← extChartAt_source (I := I)]; exact inter_subset_left
  have hUr_img : φr '' U_r = L.symm '' (Q_r : Set (WeylModelEuclid E)) := by
    rw [PartialEquiv.image_source_inter_eq', PartialEquiv.target_inter_inv_preimage_preimage,
      inter_eq_right.mpr hQ_sub]
  have hpre_Q : L ⁻¹' (Q_r : Set (WeylModelEuclid E)) =
      L.symm '' (Q_r : Set (WeylModelEuclid E)) := by
    ext z; constructor
    · intro hz; exact ⟨L z, hz, L.symm_apply_apply z⟩
    · rintro ⟨y, hy, rfl⟩; simpa [L.apply_symm_apply] using hy
  have hmp_Q : MeasurePreserving L
      ((Module.finBasis ℝ E).addHaar.restrict (L ⁻¹' (Q_r : Set (WeylModelEuclid E))))
      ((volume : Measure (WeylModelEuclid E)).restrict (Q_r : Set (WeylModelEuclid E))) :=
    hmp_L.restrict_preimage Q_r.isOpen.measurableSet
  have hval_ub : ∫ x, (χ x * g x) ^ 2 ∂dV ≤
      (2 * ρr pr) * ∫ y in (Q_r : Set (WeylModelEuclid E)), w_r y ^ 2 ∂volume := by
    have hcompl : ∀ x ∉ U_r, (χ x * g x) ^ 2 = 0 := fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport (fun hmem ↦ hx (hχ_tsupp hmem))]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
      setIntegral_riemannianVolume_of_subset hUr_sub_src hUr_open.measurableSet, hUr_img, ← hpre_Q]
    have hchg := hmp_Q.integral_comp L.toHomeomorph.measurableEmbedding
      (fun y : WeylModelEuclid E ↦ ρr (φr.symm (L.symm y)) *
        (χ (φr.symm (L.symm y)) * g (φr.symm (L.symm y))) ^ 2)
    have hchg' : ∫ z in L ⁻¹' (Q_r : Set (WeylModelEuclid E)),
          ρr (φr.symm z) • (χ (φr.symm z) * g (φr.symm z)) ^ 2 ∂(Module.finBasis ℝ E).addHaar =
        ∫ y in (Q_r : Set (WeylModelEuclid E)),
          ρr (φr.symm (L.symm y)) * w_r y ^ 2 ∂volume := by
      have h1 : ∫ z in L ⁻¹' (Q_r : Set (WeylModelEuclid E)),
            ρr (φr.symm z) • (χ (φr.symm z) * g (φr.symm z)) ^ 2 ∂(Module.finBasis ℝ E).addHaar =
          ∫ y in (Q_r : Set (WeylModelEuclid E)),
            ρr (φr.symm (L.symm y)) *
              (χ (φr.symm (L.symm y)) * g (φr.symm (L.symm y))) ^ 2 ∂volume := by
        simpa [L.symm_apply_apply, smul_eq_mul] using hchg
      rw [h1]
      exact setIntegral_congr_fun Q_r.isOpen.measurableSet fun y hy ↦ by
        simp [w_r, indicator_of_mem hy]
    rw [hchg', ← integral_const_mul]
    have hint_w2 : IntegrableOn (fun y ↦ w_r y ^ 2) Q_r volume :=
      ((hwr_diff.continuous.pow 2).continuousOn.integrableOn_compact
        (isBounded_boxDomain _ _).isCompact_closure).mono_set subset_closure
    have hintL : IntegrableOn (fun y ↦ ρr (φr.symm (L.symm y)) * w_r y ^ 2) Q_r volume := by
      have hcont : ContinuousOn (fun y ↦ ρr (φr.symm (L.symm y)) * w_r y ^ 2) Q_r := by
        have hsymm : ContinuousOn (fun y ↦ φr.symm (L.symm y)) Q_r :=
          (continuousOn_extChartAt_symm pr).comp L.symm.continuous.continuousOn
            (fun y hy ↦ hQ_sub ⟨y, hy, rfl⟩)
        have hmaps : MapsTo (fun y ↦ φr.symm (L.symm y)) Q_r
            (trivializationAt E (TangentSpace I) pr).baseSet := fun y hy ↦ by
          have hsrc : φr.symm (L.symm y) ∈ φr.source := φr.map_target (hQ_sub ⟨y, hy, rfl⟩)
          simpa [φr, extChartAt_source] using hsrc
        exact (((contMDiffOn_chartVolumeDensity (I := I) (n := 0) pr).continuousOn).comp hsymm
          hmaps).mul (hwr_diff.continuous.pow 2).continuousOn
      refine Integrable.mono' (hint_w2.const_mul (2 * ρr pr))
        (hcont.aestronglyMeasurable Q_r.isOpen.measurableSet) ?_
      filter_upwards [ae_restrict_mem Q_r.isOpen.measurableSet] with y hy
      have hρy := (hQ_cmp y hy).2
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith [hρy.1]) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right hρy.2.le (sq_nonneg _)
    refine setIntegral_mono_on hintL (hint_w2.const_mul _) Q_r.isOpen.measurableSet
      fun y hy ↦ mul_le_mul_of_nonneg_right (hQ_cmp y hy).2.2.le (sq_nonneg _)
  have hgrad_ub : (ρr pr / 2) * ∫ y in (Q_r : Set (WeylModelEuclid E)),
        ‖fderiv ℝ w_r y‖ ^ 2 ∂volume ≤
      (‖L.symm.toContinuousLinearMap‖ * C_pt) ^ 2 *
        ∫ x, ‖mgradient I (fun y ↦ χ y * g y) x‖ ^ 2 ∂dV := by
    have hcompl : ∀ x ∉ U_r, ‖mgradient I (fun y ↦ χ y * g y) x‖ ^ 2 = 0 := fun x hx ↦ by
      have hnot : x ∉ tsupport (fun y ↦ χ y * g y) := fun hmem ↦
        hx (hχ_tsupp (tsupport_mul_subset_left hmem))
      have hg0 : mgradient I (fun y ↦ χ y * g y) x = 0 :=
        mgradient_eq_zero_iff.mpr ((notMem_tsupport_iff_eventuallyEq.mp hnot).mvfderiv_eq.trans
          mvfderiv_zero)
      simp [hg0]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
      setIntegral_riemannianVolume_of_subset hUr_sub_src hUr_open.measurableSet, hUr_img, ← hpre_Q]
    have hchg := hmp_Q.integral_comp L.toHomeomorph.measurableEmbedding
      (fun y : WeylModelEuclid E ↦ ρr (φr.symm (L.symm y)) *
        ‖mgradient I (fun z ↦ χ z * g z) (φr.symm (L.symm y))‖ ^ 2)
    have hchg' : ∫ z in L ⁻¹' (Q_r : Set (WeylModelEuclid E)),
          ρr (φr.symm z) • ‖mgradient I (fun z ↦ χ z * g z) (φr.symm z)‖ ^ 2
            ∂(Module.finBasis ℝ E).addHaar =
        ∫ y in (Q_r : Set (WeylModelEuclid E)),
          ρr (φr.symm (L.symm y)) *
            ‖mgradient I (fun z ↦ χ z * g z) (φr.symm (L.symm y))‖ ^ 2 ∂volume := by
      rw [← hchg]
      refine setIntegral_congr_fun (Q_r.isOpen.preimage L.continuous).measurableSet fun z _ ↦ ?_
      have hz : L.symm (L z) = z := L.symm_apply_apply z
      rw [hz, smul_eq_mul]
    rw [hchg', ← integral_const_mul, ← integral_const_mul]
    have hint_dw : IntegrableOn (fun y ↦ ‖fderiv ℝ w_r y‖ ^ 2) Q_r volume := by
      have hcont : Continuous fun y ↦ ‖fderiv ℝ w_r y‖ ^ 2 :=
        ((hwr_diff.of_le one_le_two).continuous_fderiv one_ne_zero).norm.pow 2
      exact (hcont.continuousOn.integrableOn_compact
        (isBounded_boxDomain _ _).isCompact_closure).mono_set subset_closure
    have hintR : IntegrableOn
        (fun y ↦ ρr (φr.symm (L.symm y)) *
          ‖mgradient I (fun z ↦ χ z * g z) (φr.symm (L.symm y))‖ ^ 2) Q_r volume := by
      have hsymm : ContinuousOn (fun y ↦ φr.symm (L.symm y)) Q_r :=
        (continuousOn_extChartAt_symm pr).comp L.symm.continuous.continuousOn
          (fun y hy ↦ hQ_sub ⟨y, hy, rfl⟩)
      have hmaps : MapsTo (fun y ↦ φr.symm (L.symm y)) Q_r
          (trivializationAt E (TangentSpace I) pr).baseSet := fun y hy ↦ by
        have hsrc : φr.symm (L.symm y) ∈ φr.source := φr.map_target (hQ_sub ⟨y, hy, rfl⟩)
        simpa [φr, extChartAt_source] using hsrc
      have hgc : Continuous fun x ↦ ‖mgradient I (fun z ↦ χ z * g z) x‖ ^ 2 :=
        (continuous_inner_mgradient ((χ.contMDiff.of_le (by simp)).mul (hg.of_le (by simp)))
          ((χ.contMDiff.of_le (by simp)).mul (hg.of_le (by simp)))).congr
            fun x ↦ real_inner_self_eq_norm_sq _
      obtain ⟨Cg, hCg⟩ := isCompact_univ.exists_bound_of_continuousOn hgc.continuousOn
      have hcont : ContinuousOn (fun y ↦ ρr (φr.symm (L.symm y)) *
          ‖mgradient I (fun z ↦ χ z * g z) (φr.symm (L.symm y))‖ ^ 2) Q_r :=
        (((contMDiffOn_chartVolumeDensity (I := I) (n := 0) pr).continuousOn).comp hsymm
          hmaps).mul (hgc.comp_continuousOn hsymm)
      refine Integrable.mono'
        (integrableOn_const (C := (2 * ρr pr) * max Cg 0)
          (isBounded_boxDomain _ _).measure_lt_top.ne)
        (hcont.aestronglyMeasurable Q_r.isOpen.measurableSet) ?_
      filter_upwards [ae_restrict_mem Q_r.isOpen.measurableSet] with y hy
      have hρy := (hQ_cmp y hy).2
      have hgy := hCg (φr.symm (L.symm y)) (mem_univ _)
      rw [Real.norm_of_nonneg (sq_nonneg _)] at hgy
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith [hρy.1]) (sq_nonneg _))]
      exact mul_le_mul hρy.2.le (hgy.trans (le_max_left _ _)) (sq_nonneg _) (by positivity)
    refine setIntegral_mono_on (hint_dw.const_mul _) (hintR.const_mul _)
      Q_r.isOpen.measurableSet fun y hy ↦ ?_
    have hρy := (hQ_cmp y hy).2.1.le
    have hfd_cmp : ‖fderiv ℝ w_r y‖ ≤
        (‖L.symm.toContinuousLinearMap‖ * C_pt) *
          ‖mgradient I (fun z ↦ χ z * g z) (φr.symm (L.symm y))‖ := by
      have hev : w_r =ᶠ[𝓝 y] ((fun z ↦ χ z * g z) ∘ φr.symm) ∘ L.symm :=
        Filter.eventually_of_mem (Q_r.isOpen.mem_nhds hy) fun z hz ↦ indicator_of_mem hz _
      rw [hev.fderiv_eq, L.symm.comp_right_fderiv]
      have h1 := ContinuousLinearMap.opNorm_comp_le
        (fderiv ℝ ((fun z ↦ χ z * g z) ∘ φr.symm) (L.symm y))
        L.symm.toContinuousLinearMap
      have h2 := (hQ_cmp y hy).1 (fun z ↦ χ z * g z)
      calc ‖(fderiv ℝ ((fun z ↦ χ z * g z) ∘ φr.symm) (L.symm y)).comp
              L.symm.toContinuousLinearMap‖
          ≤ ‖fderiv ℝ ((fun z ↦ χ z * g z) ∘ φr.symm) (L.symm y)‖ *
              ‖L.symm.toContinuousLinearMap‖ := h1
        _ ≤ (C_pt * ‖mgradient I (fun z ↦ χ z * g z) (φr.symm (L.symm y))‖) *
              ‖L.symm.toContinuousLinearMap‖ :=
            mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ = (‖L.symm.toContinuousLinearMap‖ * C_pt) *
              ‖mgradient I (fun z ↦ χ z * g z) (φr.symm (L.symm y))‖ := by ring
    calc (ρr pr / 2) * ‖fderiv ℝ w_r y‖ ^ 2
        ≤ ρr (φr.symm (L.symm y)) *
            ((‖L.symm.toContinuousLinearMap‖ * C_pt) *
              ‖mgradient I (fun z ↦ χ z * g z) (φr.symm (L.symm y))‖) ^ 2 :=
          mul_le_mul hρy (pow_le_pow_left₀ (norm_nonneg _) hfd_cmp 2) (sq_nonneg _)
            (by linarith [hρy, hρr_pos])
      _ = (‖L.symm.toContinuousLinearMap‖ * C_pt) ^ 2 *
            (ρr (φr.symm (L.symm y)) *
              ‖mgradient I (fun z ↦ χ z * g z) (φr.symm (L.symm y))‖ ^ 2) := by ring
  have hstep1 : T * ∫ x, (χ x * g x) ^ 2 ∂dV ≤
      (2 * ρr pr) * ∫ y in (Q_r : Set (WeylModelEuclid E)), ‖fderiv ℝ w_r y‖ ^ 2 ∂volume := by
    calc T * ∫ x, (χ x * g x) ^ 2 ∂dV
        ≤ T * ((2 * ρr pr) * ∫ y in (Q_r : Set (WeylModelEuclid E)), w_r y ^ 2 ∂volume) :=
          mul_le_mul_of_nonneg_left hval_ub hT
      _ = (2 * ρr pr) * (T * ∫ y in (Q_r : Set (WeylModelEuclid E)), w_r y ^ 2 ∂volume) := by ring
      _ ≤ (2 * ρr pr) * ∫ y in (Q_r : Set (WeylModelEuclid E)), ‖fderiv ℝ w_r y‖ ^ 2 ∂volume :=
          mul_le_mul_of_nonneg_left hbox_ineq (by positivity)
  have hstep2 : (2 * ρr pr) * ∫ y in (Q_r : Set (WeylModelEuclid E)),
        ‖fderiv ℝ w_r y‖ ^ 2 ∂volume =
      4 * ((ρr pr / 2) * ∫ y in (Q_r : Set (WeylModelEuclid E)),
        ‖fderiv ℝ w_r y‖ ^ 2 ∂volume) := by ring
  rw [hstep2] at hstep1
  exact hstep1.trans ((mul_le_mul_of_nonneg_left hgrad_ub (by norm_num)).trans (by
    rw [← mul_assoc]))

/-- Pure real-number step upgrading a shifted lower bound `α₀ * k^(2/d) - C_IMS ≤ lam k` plus
positivity of `lam 1` and monotonicity of `lam` to a homogeneous lower bound `c₁ * k^(2/d) ≤ lam k`
for all `k ≥ 1`. -/
private lemma exists_pos_const_of_shifted_lower_bound {d : ℕ} {lam : ℕ → ℝ}
    (hmono : Monotone lam) (hlam1_pos : 0 < lam 1)
    {α₀ C_IMS : ℝ} (hα₀_pos : 0 < α₀) (hC_IMS_nonneg : 0 ≤ C_IMS)
    (hshift_lb : ∀ k : ℕ, 1 ≤ k → α₀ * (k : ℝ) ^ ((2 : ℝ) / (d : ℝ)) - C_IMS ≤ lam k) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ k : ℕ, 1 ≤ k → c₁ * (k : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ lam k := by
  set c₁ : ℝ := min (α₀ / 2) (lam 1 * α₀ / (2 * C_IMS + 1))
  have hc₁_pos : 0 < c₁ := lt_min (half_pos hα₀_pos) (by positivity)
  refine ⟨c₁, hc₁_pos, fun k hk ↦ ?_⟩
  by_cases hbig : 2 * C_IMS ≤ α₀ * (k : ℝ) ^ ((2 : ℝ) / (d : ℝ))
  · have h1 := hshift_lb k hk
    have hc₁_le : c₁ ≤ α₀ / 2 := min_le_left _ _
    have hpow_nn : 0 ≤ (k : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by positivity
    nlinarith
  · push Not at hbig
    have hden_pos : 0 < 2 * C_IMS + 1 := by positivity
    have hpow_lt : α₀ * (k : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ 2 * C_IMS + 1 := by linarith
    have hc₁_le : c₁ ≤ lam 1 * α₀ / (2 * C_IMS + 1) := min_le_right _ _
    have hmul : (lam 1 * α₀ / (2 * C_IMS + 1)) * (k : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ lam 1 := by
      have h1 := mul_le_mul_of_nonneg_left hpow_lt hlam1_pos.le
      have h2 := (div_le_iff₀ hden_pos).mpr h1
      have heq : lam 1 * (α₀ * (k : ℝ) ^ ((2 : ℝ) / (d : ℝ))) / (2 * C_IMS + 1) =
          (lam 1 * α₀ / (2 * C_IMS + 1)) * (k : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by ring
      linarith
    have hle1 : c₁ * (k : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ lam 1 :=
      (mul_le_mul_of_nonneg_right hc₁_le (by positivity)).trans hmul
    exact hle1.trans (hmono hk)

private lemma lower_weyl_bound (hd : 0 < Module.finrank ℝ E)
    (S : LaplaceBeltramiSpectralResolution I M) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ k : ℕ, 1 ≤ k → c₁ * (k : ℝ) ^ ((2 : ℝ) / (Module.finrank ℝ E : ℝ)) ≤ S.eigenval k := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have _ : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
  have _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  set d := Module.finrank ℝ E
  set dV := riemannianVolume I M
  set V := riemannianTotalVolume I M
  set L := weylBasisAlign E
  have hV_pos : 0 < V := riemannianTotalVolume_pos (I := I) (M := M)
  have hd_pos_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  -- Step 1: Around every `p : M`, build a coordinate cube `Q p` inside the density/derivative ball.
  have hbox_at : ∀ p : M,
      ∃ (C₁ δ : ℝ), 0 < C₁ ∧ 0 < δ ∧
        let a : Fin d → ℝ := fun i ↦ L (extChartAt I p p) i - δ
        let b : Fin d → ℝ := fun i ↦ L (extChartAt I p p) i + δ
        let Q := boxDomain a b
        L.symm '' (Q : Set (WeylModelEuclid E)) ⊆ (extChartAt I p).target ∧
        (∀ y ∈ (Q : Set (WeylModelEuclid E)),
          (∀ f : M → ℝ,
            ‖fderiv ℝ (f ∘ (extChartAt I p).symm) (L.symm y)‖ ≤
              C₁ * ‖mgradient I f ((extChartAt I p).symm (L.symm y))‖) ∧
          chartVolumeDensity (I := I) p ((extChartAt I p).symm (L.symm y)) ∈
            Ioo (chartVolumeDensity (I := I) p p / 2) (2 * chartVolumeDensity (I := I) p p)) := by
    intro p
    obtain ⟨C₁, hC₁, r₁, hr₁, hr₁t, hr₁_ball⟩ :=
      exists_ball_norm_fderiv_le_and_chartVolumeDensity_mem_Ioo (I := I) (M := M) p
    have hnhds : L.symm ⁻¹' ball (extChartAt I p p) r₁ ∈ 𝓝 (L (extChartAt I p p)) := by
      refine (isOpen_ball.preimage L.symm.continuous).mem_nhds ?_
      rw [mem_preimage, L.symm_apply_apply]
      exact mem_ball_self hr₁
    obtain ⟨R_p, hRp_pos, hRp_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    set δ : ℝ := R_p / (2 * Real.sqrt d)
    have hδ_pos : 0 < δ := by positivity
    let a : Fin d → ℝ := fun i ↦ L (extChartAt I p p) i - δ
    let b : Fin d → ℝ := fun i ↦ L (extChartAt I p p) i + δ
    have hQ_ball : (boxDomain a b : Set (WeylModelEuclid E)) ⊆ ball (L (extChartAt I p p)) R_p := by
      intro y hy
      rw [mem_ball, dist_eq_norm]
      have hsq : ‖y - L (extChartAt I p p)‖ ^ 2 ≤ (R_p / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin d, ‖(y - L (extChartAt I p p)) i‖ ^ 2
            ≤ ∑ _i : Fin d, δ ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hyi := mem_boxDomain.mp hy i
              have habs : |y i - L (extChartAt I p p) i| ≤ δ := by
                rw [abs_le]; constructor <;> linarith [hyi.1, hyi.2]
              simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = (d : ℝ) * δ ^ 2 := by simp
          _ = (R_p / 2) ^ 2 := by
              dsimp only [δ]
              rw [div_pow, mul_pow, Real.sq_sqrt hd_pos_real.le]
              field_simp [hd_pos_real.ne']
      have hle : ‖y - L (extChartAt I p p)‖ ≤ R_p / 2 := le_of_sq_le_sq hsq (by positivity)
      linarith
    refine ⟨C₁, δ, hC₁, hδ_pos, ?_, fun y hy ↦ hr₁_ball (L.symm y) (hRp_sub (hQ_ball hy))⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hr₁t (hRp_sub (hQ_ball hy))
  choose C_pt δ_pt hC_pt_pos hδ_pt_pos hQ_pt_sub hQ_pt_cmp using hbox_at
  let a_pt : M → Fin d → ℝ := fun p i ↦ L (extChartAt I p p) i - δ_pt p
  let b_pt : M → Fin d → ℝ := fun p i ↦ L (extChartAt I p p) i + δ_pt p
  let U_pt : M → Set M := fun p ↦
    (extChartAt I p).source ∩
      (extChartAt I p) ⁻¹' (L.symm '' (boxDomain (a_pt p) (b_pt p) : Set (WeylModelEuclid E)))
  have hU_pt_open : ∀ p, IsOpen (U_pt p) := fun p ↦
    isOpen_extChartAt_preimage' p (L.symm.toHomeomorph.isOpenMap _ (boxDomain _ _).isOpen)
  have hp_mem_U : ∀ p, p ∈ U_pt p := fun p ↦ by
    refine ⟨mem_extChartAt_source p, ⟨L (extChartAt I p p), ?_, L.symm_apply_apply _⟩⟩
    change L (extChartAt I p p) ∈ boxDomain (a_pt p) (b_pt p)
    rw [mem_boxDomain]
    intro i; dsimp only [a_pt, b_pt]
    exact ⟨by linarith [hδ_pt_pos p], by linarith [hδ_pt_pos p]⟩
  obtain ⟨t, ht_cover⟩ := isCompact_univ.elim_finite_subcover U_pt hU_pt_open
    fun x _ ↦ mem_iUnion.mpr ⟨x, hp_mem_U x⟩
  let e_cov : Fin t.card ≃ t := t.equivFin.symm
  set R : ℕ := t.card
  let pts : Fin R → M := fun r ↦ (e_cov r).1
  let a_box : Fin R → Fin d → ℝ := fun r ↦ a_pt (pts r)
  let b_box : Fin R → Fin d → ℝ := fun r ↦ b_pt (pts r)
  let Q_box : Fin R → Opens (WeylModelEuclid E) := fun r ↦ boxDomain (a_box r) (b_box r)
  let U_cov : Fin R → Set M := fun r ↦ U_pt (pts r)
  have hcover_fin : (univ : Set M) ⊆ ⋃ r : Fin R, U_cov r := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (ht_cover hx)
    exact mem_iUnion.mpr ⟨e_cov.symm ⟨p, hp⟩, by simpa [U_cov, pts] using hxp⟩
  -- Step 2: Squared smooth partition of unity `∑ r, (χ r)² = 1` subordinate to `U_cov`.
  obtain ⟨f_pu, hf_sub, χ, hχ_prop⟩ := SmoothPartitionOfUnity.exists_isSubordinate_sq (I := I)
    isClosed_univ U_cov (fun r ↦ hU_pt_open (pts r)) hcover_fin
  have hχ_sum1 : ∀ x : M, ∑ r : Fin R, (χ r x) ^ 2 = 1 := fun x ↦ by
    have h1 := f_pu.sum_eq_one (mem_univ x)
    rw [finsum_eq_sum_of_fintype] at h1
    simpa [fun r ↦ (hχ_prop r x).2] using h1
  have hχ_tsupp : ∀ r : Fin R, tsupport (χ r : M → ℝ) ⊆ U_cov r := by
    intro r
    have hsupp_eq : Function.support (χ r : M → ℝ) = Function.support (f_pu r : M → ℝ) := by
      ext x
      simp only [Function.mem_support, ne_eq, (hχ_prop r x).2, sq_eq_zero_iff]
    rw [tsupport, hsupp_eq]
    exact hf_sub r
  have hIMS_cont : Continuous fun x : M ↦ ∑ r : Fin R, ‖mgradient I (χ r) x‖ ^ 2 := by
    have : ∀ r : Fin R, Continuous fun x : M ↦ ‖mgradient I (χ r) x‖ ^ 2 := fun r ↦
      (continuous_inner_mgradient (((χ r).contMDiff.of_le (by simp)))
        (((χ r).contMDiff.of_le (by simp)))).congr fun x ↦ real_inner_self_eq_norm_sq _
    fun_prop
  obtain ⟨C_IMS0, hC_IMS0⟩ := isCompact_univ.exists_bound_of_continuousOn hIMS_cont.continuousOn
  set C_IMS : ℝ := max C_IMS0 0
  have hC_IMS_nonneg : 0 ≤ C_IMS := le_max_right _ _
  have hIMS_le : ∀ x : M, ∑ r : Fin R, ‖mgradient I (χ r) x‖ ^ 2 ≤ C_IMS := fun x ↦ by
    have h1 := hC_IMS0 x (mem_univ x)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  -- Step 3: Local chart pullback + spectral inequality helper for each chart `r : Fin R`.
  set A_max : ℝ := 4 * ‖L.symm.toContinuousLinearMap‖ ^ 2 *
    (∑ r : Fin R, C_pt (pts r) ^ 2) + 1
  have hA_max_pos : 0 < A_max := by positivity
  have hchart_step : ∀ (r : Fin R) {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) 2 g) {T : ℝ} (hT : 0 ≤ T),
      (∀ m : Fin d → ℕ+,
        (∑ i : Fin d, ((m i : ℕ) * Real.pi / (b_box r i - a_box r i)) ^ 2) < T →
        ∫ y in (Q_box r : Set (WeylModelEuclid E)),
          (χ r ((extChartAt I (pts r)).symm (L.symm y)) *
            g ((extChartAt I (pts r)).symm (L.symm y))) *
            boxSineMode (a_box r) (b_box r) (fun i ↦ (m i : ℕ)) y ∂volume = 0) →
      T * ∫ x, (χ r x * g x) ^ 2 ∂dV ≤
        A_max * ∫ x, ‖mgradient I (fun y ↦ χ r y * g y) x‖ ^ 2 ∂dV := by
    intro r g hg T hT horth_r
    have hstep := chart_box_dirichlet_step (I := I) (M := M) (pts r) (hδ_pt_pos (pts r))
      (hQ_pt_sub (pts r)) (hQ_pt_cmp (pts r)) (χ r) (hχ_tsupp r) hg hT horth_r
    have h4_le : 4 * (‖L.symm.toContinuousLinearMap‖ * C_pt (pts r)) ^ 2 ≤ A_max := by
      have hsingle : C_pt (pts r) ^ 2 ≤ ∑ r' : Fin R, C_pt (pts r') ^ 2 :=
        Finset.single_le_sum (f := fun r' : Fin R ↦ C_pt (pts r') ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ r)
      dsimp only [A_max]
      rw [mul_pow]
      nlinarith [sq_nonneg ‖L.symm.toContinuousLinearMap‖]
    exact hstep.trans (mul_le_mul_of_nonneg_right h4_le (integral_nonneg fun _ ↦ sq_nonneg _))
  -- Step 4: Mode-counting dimension bound for every `k ≥ 1`.
  set M_box : ℝ := ∑ r : Fin R, (2 * δ_pt (pts r) / Real.pi) ^ d
  have hM_box_nonneg : 0 ≤ M_box := Finset.sum_nonneg fun r _ ↦ by
    have := hδ_pt_pos (pts r); positivity
  set α₀ : ℝ := A_max⁻¹ * (M_box + 1) ^ (-((2 : ℝ) / (d : ℝ)))
  have hα₀_pos : 0 < α₀ := by positivity
  have hlam1_pos : 0 < S.eigenval 1 := eigenval_one_pos S
  have hshift_lb : ∀ k : ℕ, 1 ≤ k →
      α₀ * (k : ℝ) ^ ((2 : ℝ) / (d : ℝ)) - C_IMS ≤ S.eigenval k := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    set T : ℝ := ((k : ℝ) / (M_box + 1)) ^ ((2 : ℝ) / (d : ℝ))
    have hT_pos : 0 < T := by positivity
    have hlow_r : ∀ r : Fin R,
        let S_r : Set (Fin d → ℕ+) :=
          {m | (∑ i : Fin d, ((m i : ℕ) * Real.pi / (2 * δ_pt (pts r))) ^ 2) < T}
        ∃ hfin : S_r.Finite,
          (hfin.toFinset.card : ℝ) ≤
            (2 * δ_pt (pts r) / Real.pi) ^ d * T ^ ((d : ℝ) / 2) := fun r ↦
      finite_and_card_low_cube_modes_le (hδ_pt_pos (pts r)) hT_pos.le
    choose hfin_r hcard_r using hlow_r
    let LowIdx := Σ r : Fin R, (hfin_r r).toFinset
    have hcard_lt : Fintype.card LowIdx < k + 1 := by
      have hcard_real : (Fintype.card LowIdx : ℝ) < (k : ℝ) := by
        rw [Fintype.card_sigma, Nat.cast_sum]
        simp only [Fintype.card_coe]
        calc ∑ r : Fin R, ((hfin_r r).toFinset.card : ℝ)
            ≤ ∑ r : Fin R, (2 * δ_pt (pts r) / Real.pi) ^ d * T ^ ((d : ℝ) / 2) :=
              Finset.sum_le_sum fun r _ ↦ hcard_r r
          _ = M_box * T ^ ((d : ℝ) / 2) := (Finset.sum_mul _ _ _).symm
          _ = M_box * ((k : ℝ) / (M_box + 1)) := by
              congr 1
              dsimp only [T]
              rw [← Real.rpow_mul (by positivity)]
              have hexp : ((2 : ℝ) / (d : ℝ)) * ((d : ℝ) / 2) = 1 := by
                field_simp [hd_pos_real.ne']
              rw [hexp, Real.rpow_one]
          _ < (M_box + 1) * ((k : ℝ) / (M_box + 1)) :=
              mul_lt_mul_of_pos_right (by linarith) (by positivity)
          _ = (k : ℝ) := mul_div_cancel₀ _ (by linarith)
      have hlt_nat : Fintype.card LowIdx < k := by exact_mod_cast hcard_real
      omega
    let Φ : (Fin (k + 1) → ℂ) →ₗ[ℂ] (LowIdx → ℂ) :=
      { toFun := fun c idx ↦
          ∑ j : Fin (k + 1), c j *
            ∫ y in (Q_box idx.1 : Set (WeylModelEuclid E)),
              ((χ idx.1 ((extChartAt I (pts idx.1)).symm (L.symm y)) : ℂ) *
                S.eigenfun j.1 ((extChartAt I (pts idx.1)).symm (L.symm y))) *
                (boxSineMode (a_box idx.1) (b_box idx.1) (fun i ↦ (idx.2.1 i : ℕ)) y : ℂ) ∂volume
        map_add' := fun c₁ c₂ ↦ by ext idx; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun a c ↦ by ext idx; simp [mul_assoc, Finset.mul_sum] }
    have hdim_lt : Module.finrank ℂ (LowIdx → ℂ) < Module.finrank ℂ (Fin (k + 1) → ℂ) := by
      simpa [Module.finrank_pi] using hcard_lt
    have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker Φ) := by
      have hrank := LinearMap.finrank_range_add_finrank_ker Φ
      have hle : Module.finrank ℂ (LinearMap.range Φ) ≤ Module.finrank ℂ (LowIdx → ℂ) :=
        Submodule.finrank_le _
      omega
    have _ : Nontrivial (LinearMap.ker Φ) := Module.nontrivial_of_finrank_pos hker_pos
    obtain ⟨⟨c, hc_ker⟩, hc_ne⟩ := exists_ne (0 : LinearMap.ker Φ)
    have hc_ne0 : c ≠ 0 := fun h0 ↦ hc_ne (Subtype.ext h0)
    let f : M → ℂ := fun x ↦ ∑ j : Fin (k + 1), c j * S.eigenfun j.1 x
    let fre : M → ℝ := fun x ↦ (f x).re
    let fim : M → ℝ := fun x ↦ (f x).im
    obtain ⟨hfre_diff, hfim_diff, hL2_eq, hray_low⟩ :=
      integral_norm_sq_mgradient_le_eigenval_mul_integral_sq S k c
    have horth_re_im : ∀ (r : Fin R) (m : Fin d → ℕ+),
        (∑ i : Fin d, ((m i : ℕ) * Real.pi / (b_box r i - a_box r i)) ^ 2) < T →
        (∫ y in (Q_box r : Set (WeylModelEuclid E)),
          (χ r ((extChartAt I (pts r)).symm (L.symm y)) *
            fre ((extChartAt I (pts r)).symm (L.symm y))) *
            boxSineMode (a_box r) (b_box r) (fun i ↦ (m i : ℕ)) y ∂volume = 0) ∧
        (∫ y in (Q_box r : Set (WeylModelEuclid E)),
          (χ r ((extChartAt I (pts r)).symm (L.symm y)) *
            fim ((extChartAt I (pts r)).symm (L.symm y))) *
            boxSineMode (a_box r) (b_box r) (fun i ↦ (m i : ℕ)) y ∂volume = 0) := by
      intro r m hm
      have hba : ∀ i, b_box r i - a_box r i = 2 * δ_pt (pts r) := fun i ↦ by
        dsimp only [a_box, b_box, a_pt, b_pt]; ring
      have hm_mem : m ∈ (hfin_r r).toFinset := by
        rw [(hfin_r r).mem_toFinset]
        simpa [hba] using hm
      have hΦ0 : Φ c ⟨r, ⟨m, hm_mem⟩⟩ = 0 := congrFun hc_ker ⟨r, ⟨m, hm_mem⟩⟩
      have hint_j : ∀ j : Fin (k + 1), IntegrableOn
          (fun y ↦ c j * (((χ r ((extChartAt I (pts r)).symm (L.symm y)) : ℂ) *
            S.eigenfun j.1 ((extChartAt I (pts r)).symm (L.symm y))) *
            (boxSineMode (a_box r) (b_box r) (fun i ↦ (m i : ℕ)) y : ℂ)))
          (Q_box r) volume := by
        intro j
        have hsymm : ContinuousOn (fun y ↦ (extChartAt I (pts r)).symm (L.symm y)) (Q_box r) :=
          (continuousOn_extChartAt_symm (pts r)).comp L.symm.continuous.continuousOn
            (fun y hy ↦ hQ_pt_sub (pts r) ⟨y, hy, rfl⟩)
        have hcont : ContinuousOn
            (fun y ↦ c j * (((χ r ((extChartAt I (pts r)).symm (L.symm y)) : ℂ) *
              S.eigenfun j.1 ((extChartAt I (pts r)).symm (L.symm y))) *
              (boxSineMode (a_box r) (b_box r) (fun i ↦ (m i : ℕ)) y : ℂ))) (Q_box r) :=
          continuousOn_const.mul
            (((Complex.continuous_ofReal.comp (map_continuous (χ r))).comp_continuousOn hsymm).mul
              ((S.continuous_eigenfun j.1).comp_continuousOn hsymm) |>.mul
              (Complex.continuous_ofReal.comp
                (contDiff_boxSineMode _ _ _).continuous).continuousOn)
        obtain ⟨Cχ, hCχ⟩ := isCompact_univ.exists_bound_of_continuousOn
          (map_continuous (χ r)).continuousOn
        obtain ⟨Cφ, hCφ⟩ := isCompact_univ.exists_bound_of_continuousOn
          (S.continuous_eigenfun j.1).continuousOn
        refine Integrable.mono'
          (integrableOn_const (C := ‖c j‖ * (max Cχ 0 * max Cφ 0))
            (isBounded_boxDomain _ _).measure_lt_top.ne)
          (hcont.aestronglyMeasurable (Q_box r).isOpen.measurableSet) ?_
        filter_upwards [ae_restrict_mem (Q_box r).isOpen.measurableSet] with y _
        have hb1 : ‖boxSineMode (a_box r) (b_box r) (fun i ↦ (m i : ℕ)) y‖ ≤ 1 := by
          rw [boxSineMode_def, norm_prod]
          exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
            (fun i _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)
        simp only [norm_mul, Complex.norm_real]
        have hχb : ‖χ r ((extChartAt I (pts r)).symm (L.symm y))‖ ≤ max Cχ 0 :=
          (hCχ _ (mem_univ _)).trans (le_max_left _ _)
        have hφb : ‖S.eigenfun j.1 ((extChartAt I (pts r)).symm (L.symm y))‖ ≤ max Cφ 0 :=
          (hCφ _ (mem_univ _)).trans (le_max_left _ _)
        have hmid : ‖χ r ((extChartAt I (pts r)).symm (L.symm y))‖ *
            ‖S.eigenfun j.1 ((extChartAt I (pts r)).symm (L.symm y))‖ *
            ‖boxSineMode (a_box r) (b_box r) (fun i ↦ (m i : ℕ)) y‖ ≤ max Cχ 0 * max Cφ 0 := by
          calc ‖χ r ((extChartAt I (pts r)).symm (L.symm y))‖ *
                ‖S.eigenfun j.1 ((extChartAt I (pts r)).symm (L.symm y))‖ *
                ‖boxSineMode (a_box r) (b_box r) (fun i ↦ (m i : ℕ)) y‖
              ≤ (max Cχ 0 * max Cφ 0) * 1 :=
                mul_le_mul (mul_le_mul hχb hφb (norm_nonneg _) (le_max_right _ _)) hb1
                  (norm_nonneg _) (by positivity)
            _ = max Cχ 0 * max Cφ 0 := mul_one _
        exact mul_le_mul_of_nonneg_left hmid (norm_nonneg _)
      have hcomb : ∫ y in (Q_box r : Set (WeylModelEuclid E)),
            ((χ r ((extChartAt I (pts r)).symm (L.symm y)) : ℂ) *
              f ((extChartAt I (pts r)).symm (L.symm y))) *
              (boxSineMode (a_box r) (b_box r) (fun i ↦ (m i : ℕ)) y : ℂ) ∂volume = 0 := by
        have hpt : (fun y ↦ ((χ r ((extChartAt I (pts r)).symm (L.symm y)) : ℂ) *
              f ((extChartAt I (pts r)).symm (L.symm y))) *
              (boxSineMode (a_box r) (b_box r) (fun i ↦ (m i : ℕ)) y : ℂ)) =
            fun y ↦ ∑ j : Fin (k + 1), c j *
              (((χ r ((extChartAt I (pts r)).symm (L.symm y)) : ℂ) *
                S.eigenfun j.1 ((extChartAt I (pts r)).symm (L.symm y))) *
                (boxSineMode (a_box r) (b_box r) (fun i ↦ (m i : ℕ)) y : ℂ)) := by
          ext y
          simp only [f, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hpt, integral_finsetSum _ fun j _ ↦ hint_j j]
        have heq : (∑ j : Fin (k + 1), ∫ y in (Q_box r : Set (WeylModelEuclid E)),
            c j * (((χ r ((extChartAt I (pts r)).symm (L.symm y)) : ℂ) *
              S.eigenfun j.1 ((extChartAt I (pts r)).symm (L.symm y))) *
              (boxSineMode (a_box r) (b_box r) (fun i ↦ (m i : ℕ)) y : ℂ)) ∂volume) =
            Φ c ⟨r, ⟨m, hm_mem⟩⟩ :=
          Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
        rw [heq, hΦ0]
      have hint_all : IntegrableOn
          (fun y ↦ ((χ r ((extChartAt I (pts r)).symm (L.symm y)) : ℂ) *
            f ((extChartAt I (pts r)).symm (L.symm y))) *
            (boxSineMode (a_box r) (b_box r) (fun i ↦ (m i : ℕ)) y : ℂ))
          (Q_box r) volume := by
        have hpt : (fun y ↦ ((χ r ((extChartAt I (pts r)).symm (L.symm y)) : ℂ) *
              f ((extChartAt I (pts r)).symm (L.symm y))) *
              (boxSineMode (a_box r) (b_box r) (fun i ↦ (m i : ℕ)) y : ℂ)) =
            fun y ↦ ∑ j : Fin (k + 1), c j *
              (((χ r ((extChartAt I (pts r)).symm (L.symm y)) : ℂ) *
                S.eigenfun j.1 ((extChartAt I (pts r)).symm (L.symm y))) *
                (boxSineMode (a_box r) (b_box r) (fun i ↦ (m i : ℕ)) y : ℂ)) := by
          ext y; simp only [f, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hpt]; exact integrable_finsetSum _ fun j _ ↦ hint_j j
      constructor
      · have hre := congrArg Complex.re hcomb
        rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_all] at hre
        simpa [fre] using hre
      · have him := congrArg Complex.im hcomb
        rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_all] at him
        simpa [fim] using him
    have hsum_re_im : ∀ {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) 2 g),
        (∀ (r : Fin R) (m : Fin d → ℕ+),
          (∑ i : Fin d, ((m i : ℕ) * Real.pi / (b_box r i - a_box r i)) ^ 2) < T →
          ∫ y in (Q_box r : Set (WeylModelEuclid E)),
            (χ r ((extChartAt I (pts r)).symm (L.symm y)) *
              g ((extChartAt I (pts r)).symm (L.symm y))) *
              boxSineMode (a_box r) (b_box r) (fun i ↦ (m i : ℕ)) y ∂volume = 0) →
        T * ∫ x, g x ^ 2 ∂dV ≤
          A_max * (∫ x, ‖mgradient I g x‖ ^ 2 ∂dV + C_IMS * ∫ x, g x ^ 2 ∂dV) := by
      intro g hg horth_g
      have h1 : ∫ x, g x ^ 2 ∂dV = ∑ r : Fin R, ∫ x, (χ r x * g x) ^ 2 ∂dV := by
        rw [← integral_finsetSum (f := fun r x ↦ (χ r x * g x) ^ 2) _ fun r _ ↦
          (((map_continuous (χ r)).mul hg.continuous).pow 2).integrable_of_compactSpace]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp_rw [mul_pow, ← Finset.sum_mul, hχ_sum1 x, one_mul]
      have h2 : ∑ r : Fin R, ∫ x, ‖mgradient I (fun y ↦ χ r y * g y) x‖ ^ 2 ∂dV ≤
          ∫ x, ‖mgradient I g x‖ ^ 2 ∂dV + C_IMS * ∫ x, g x ^ 2 ∂dV := by
        have hgc_r : ∀ r : Fin R, Continuous fun x ↦ ‖mgradient I (fun y ↦ χ r y * g y) x‖ ^ 2 :=
          fun r ↦ (continuous_inner_mgradient
            (((χ r).contMDiff.of_le (by simp)).mul (hg.of_le (by simp)))
            (((χ r).contMDiff.of_le (by simp)).mul (hg.of_le (by simp)))).congr fun x ↦
              real_inner_self_eq_norm_sq _
        have hint_gg : Integrable (fun x ↦ ‖mgradient I g x‖ ^ 2) dV :=
          ((continuous_inner_mgradient (hg.of_le (by simp)) (hg.of_le (by simp))).congr fun x ↦
            real_inner_self_eq_norm_sq _).integrable_of_compactSpace
        have hint_cgg : Integrable (fun x ↦ C_IMS * g x ^ 2) dV :=
          (continuous_const.mul (hg.continuous.pow 2)).integrable_of_compactSpace
        rw [← integral_finsetSum (f := fun r x ↦ ‖mgradient I (fun y ↦ χ r y * g y) x‖ ^ 2) _
            fun r _ ↦ (hgc_r r).integrable_of_compactSpace,
          ← integral_const_mul, ← integral_add hint_gg hint_cgg]
        refine integral_mono
          ((show Continuous fun x ↦ ∑ r : Fin R, ‖mgradient I (fun y ↦ χ r y * g y) x‖ ^ 2 by
            fun_prop).integrable_of_compactSpace)
          (hint_gg.add hint_cgg) fun x ↦ ?_
        rw [ims_sum_norm_sq_mgradient χ hχ_sum1
          ((hg.of_le (by simp)).mdifferentiable one_ne_zero) x]
        gcongr
        exact hIMS_le x
      calc T * ∫ x, g x ^ 2 ∂dV
          = ∑ r : Fin R, T * ∫ x, (χ r x * g x) ^ 2 ∂dV := by rw [h1, Finset.mul_sum]
        _ ≤ ∑ r : Fin R, A_max * ∫ x, ‖mgradient I (fun y ↦ χ r y * g y) x‖ ^ 2 ∂dV :=
            Finset.sum_le_sum fun r _ ↦ hchart_step r hg hT_pos.le (horth_g r)
        _ = A_max * ∑ r : Fin R, ∫ x, ‖mgradient I (fun y ↦ χ r y * g y) x‖ ^ 2 ∂dV :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ A_max * (∫ x, ‖mgradient I g x‖ ^ 2 ∂dV + C_IMS * ∫ x, g x ^ 2 ∂dV) :=
            mul_le_mul_of_nonneg_left h2 hA_max_pos.le
    have hre_ineq := hsum_re_im hfre_diff fun r m hm ↦ (horth_re_im r m hm).1
    have him_ineq := hsum_re_im hfim_diff fun r m hm ↦ (horth_re_im r m hm).2
    have hcomb_ineq : T * ∫ x, (fre x ^ 2 + fim x ^ 2) ∂dV ≤
        A_max * (S.eigenval k + C_IMS) * ∫ x, (fre x ^ 2 + fim x ^ 2) ∂dV := by
      have hint_f1 : Integrable (fun x ↦ fre x ^ 2) dV :=
        (hfre_diff.continuous.pow 2).integrable_of_compactSpace
      have hint_f2 : Integrable (fun x ↦ fim x ^ 2) dV :=
        (hfim_diff.continuous.pow 2).integrable_of_compactSpace
      have hint_g1 : Integrable (fun x ↦ ‖mgradient I fre x‖ ^ 2) dV :=
        ((continuous_inner_mgradient (hfre_diff.of_le (by simp))
          (hfre_diff.of_le (by simp))).congr fun x ↦
            real_inner_self_eq_norm_sq _).integrable_of_compactSpace
      have hint_g2 : Integrable (fun x ↦ ‖mgradient I fim x‖ ^ 2) dV :=
        ((continuous_inner_mgradient (hfim_diff.of_le (by simp))
          (hfim_diff.of_le (by simp))).congr fun x ↦
            real_inner_self_eq_norm_sq _).integrable_of_compactSpace
      rw [integral_add hint_f1 hint_f2, mul_add]
      have hadd := add_le_add hre_ineq him_ineq
      have hgrad_add : ∫ x, ‖mgradient I fre x‖ ^ 2 ∂dV + ∫ x, ‖mgradient I fim x‖ ^ 2 ∂dV ≤
          S.eigenval k * (∫ x, fre x ^ 2 ∂dV + ∫ x, fim x ^ 2 ∂dV) := by
        rw [← integral_add hint_g1 hint_g2, ← integral_add hint_f1 hint_f2]
        exact hray_low
      nlinarith [hA_max_pos]
    have hc_sum_pos : 0 < ∑ j : Fin (k + 1), ‖c j‖ ^ 2 := by
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc_ne0
      exact lt_of_lt_of_le (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hj₀))
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖c j‖) (Finset.mem_univ j₀))
    have hL2_pos : 0 < ∫ x, (fre x ^ 2 + fim x ^ 2) ∂dV := by
      rw [hL2_eq]; positivity
    have hT_le : T ≤ A_max * (S.eigenval k + C_IMS) :=
      le_of_mul_le_mul_right hcomb_ineq hL2_pos
    have hT_eq : A_max⁻¹ * T = α₀ * (k : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
      dsimp only [T, α₀]
      rw [Real.div_rpow hk_pos.le (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
      ring
    have hdiv := mul_le_mul_of_nonneg_left hT_le (inv_pos.mpr hA_max_pos).le
    rw [← mul_assoc, inv_mul_cancel₀ hA_max_pos.ne', one_mul, hT_eq] at hdiv
    linarith
  -- Step 5: Combine `α₀ * k^(2/d) - C_IMS ≤ S.eigenval k` with `0 < S.eigenval 1 ≤ S.eigenval k`.
  exact exists_pos_const_of_shifted_lower_bound S.eigenval_mono hlam1_pos hα₀_pos hC_IMS_nonneg
    hshift_lb

/-! ### 3. Main two-sided Weyl eigenvalue theorem -/

/-- **Two-sided Weyl eigenvalue bounds on compact Riemannian manifolds** (under standard Lean
axioms): on any connected compact smooth boundaryless Riemannian manifold `M` of positive
dimension `d = Module.finrank ℝ E ≥ 1`, every Laplace--Beltrami spectral resolution `S` satisfies
$c_1 k^{2/d} \le \lambda_k \le c_2 k^{2/d}$ for all $k \ge 1$ and constants $0 < c_1 \le c_2$. -/
theorem weyl_eigenvalue_bounds (hd : 0 < Module.finrank ℝ E)
    (S : LaplaceBeltramiSpectralResolution I M) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ k : ℕ, 1 ≤ k →
        c₁ * (k : ℝ) ^ ((2 : ℝ) / (Module.finrank ℝ E : ℝ)) ≤ S.eigenval k ∧
          S.eigenval k ≤ c₂ * (k : ℝ) ^ ((2 : ℝ) / (Module.finrank ℝ E : ℝ)) := by
  obtain ⟨c₁, hc₁_pos, hlow⟩ := lower_weyl_bound hd S
  obtain ⟨c₂, hc₂_pos, hhigh⟩ := weyl_eigenvalue_upper_bound hd S
  have hc₁₂ : c₁ ≤ c₂ := by
    have h1 := hlow 1 le_rfl
    have h2 := hhigh 1 le_rfl
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at h1 h2
    linarith
  exact ⟨c₁, c₂, hc₁_pos, hc₁₂, fun k hk ↦ ⟨hlow k hk, hhigh k hk⟩⟩

end WeylLower

end PaperLib.Riemannian
