module

public import PaperLib.Geometry.SubRiemannian.SharpHLS.SphericalRieszPairing

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import PaperLib.Analysis.MetricMeasure.RieszPotential
import PaperLib.Geometry.SubRiemannian.SharpHLS.Defs
import PaperLib.Geometry.SubRiemannian.SharpHLS.HedbergMorrey
import PaperLib.Geometry.SubRiemannian.SharpHLS.WeakCompactness
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Existence of Maximizers for the Sharp Spherical Riesz / Heisenberg HLS Inequality

This module proves the existence of a nonnegative maximizing function in
$L^{p_{n, d}}(S^{2n + 1}; \mathbb{R})$ for the spherical Riesz quadratic form
`PaperLib.SharpHLS.sphericalRieszPairing n d F F` ($0 < d < Q_n = 2n + 2$,
$p_{n, d} = \frac{2 Q_n}{2 Q_n - d} \in (1, 2)$), corresponding to Proposition 3.1 of Frank–Lieb
(2012) via the dualizing-sequence and Brezis–Lieb missing-mass method of Lieb (1983).

The proof combines:

1. **Spherical Riesz operator and compactness $L^p \to L^1$**: we define the spherical Riesz
   potential operator `sphericalRieszOp n d F` on $S^{2n + 1}$, prove its $L^p \to L^{p'}$
   boundedness by CR Cayley transfer to `MeasureTheory.metricRieszBochner`, establish its
   almost-everywhere positivity on nontrivial nonnegative functions, and prove that weakly
   convergent bounded sequences in $L^p(S^{2n + 1})$ are mapped to strongly convergent sequences
   in $L^1(S^{2n + 1})$ by splitting the kernel into a unitary-invariant small-ball part and a
   bounded exterior part.
2. **Dualizing sequence and Brezis–Lieb missing-mass argument**: using the conformal
   non-vanishing rescaling from `PaperLib.Geometry.SubRiemannian.SharpHLS.HedbergMorrey` and
   weak sequential compactness from `PaperLib.Geometry.SubRiemannian.SharpHLS.WeakCompactness`,
   we extract a nonnegative maximizing sequence $F_k \rightharpoonup F \not\equiv 0$ with
   $u_k = T_{n, d} F_k \to u = T_{n, d} F$ almost everywhere. The normalized dualizing sequence
   $G_k = (u_k / \|u_k\|_{L^{p'}})^{p' - 1}$ is simultaneously a maximizing sequence and converges
   almost everywhere to a strictly positive limit $G \in L^p(S^{2n + 1})$. Applying the
   Brezis–Lieb missing-mass lemma and strict convexity of $t \mapsto t^{2 / p}$ ($p < 2$) forces
   $\|G\|_{L^p} = 1$ and $I_{n, d}(G, G) = S_{n, d}^*$.

All results are proved solely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.SharpHLS.sphericalRieszOp`: the spherical Riesz integral operator
  $(T_{n, d} F)(\zeta) = \int_{S^{2n + 1}} K_{\gamma}(\zeta, \zeta')\,F(\zeta')\,d\sigma(\zeta')$.

## Main results

* `PaperLib.SharpHLS.integral_mul_sphericalRieszOp_eq`: pairing identity
  $\int G\,(T_{n, d} F)\,d\sigma = I_{n, d}(G, F)$.
* `PaperLib.SharpHLS.memLp_sphericalRieszOp`: $L^p \to L^{p'}$ mapping property of
  `sphericalRieszOp`.
* `PaperLib.SharpHLS.ae_sphericalRieszOp_pos`: almost-everywhere positivity of
  `sphericalRieszOp` on nontrivial nonnegative $L^p$ functions.
* `PaperLib.SharpHLS.tendsto_integral_abs_sphericalRieszOp_sub`: weak-$L^p$ to strong-$L^1$
  compactness of `sphericalRieszOp`.
* `PaperLib.SharpHLS.exists_sphericalRiesz_maximizer`: existence of a nonnegative unit-norm
  maximizer $F \in L^{p_{n, d}}(S^{2n + 1}; \mathbb{R})$ of `sphericalRieszPairing n d`.

## References

* R. L. Frank and E. H. Lieb, *Sharp constants in several inequalities on the Heisenberg group*,
  Ann. of Math. (2) **176** (2012), no. 1, 349–381.
* E. H. Lieb, *Sharp constants in the Hardy–Littlewood–Sobolev and related inequalities*,
  Ann. of Math. (2) **118** (1983), no. 2, 349–374.
* H. Brézis and E. Lieb, *A relation between pointwise convergence of functions and convergence of
  functionals*, Proc. Amer. Math. Soc. **88** (1983), no. 3, 486–490.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace PaperLib.SharpHLS

private lemma homogDim_cast_ex (n : ℕ) : (CRHeisenberg.homogDim n : ℝ) = 2 * ((n : ℝ) + 1) := by
  rw [CRHeisenberg.homogDim_def]; push_cast; ring

private lemma hlsExp_params_ex {n : ℕ} {d : ℝ} (hd0 : 0 < d)
    (hdQ : d < (CRHeisenberg.homogDim n : ℝ)) :
    let Q : ℝ := (CRHeisenberg.homogDim n : ℝ)
    let p : ℝ := CRHeisenberg.hlsExp n d
    let q : ℝ := 2 * Q / d
    0 < Q ∧ 0 < Q - d ∧ 1 < p ∧ p < 2 ∧ 2 < q ∧
    p.HolderConjugate q ∧ (Q - d) * p < Q ∧ 1 / q = 1 / p - (Q - d) / Q := by
  intro Q p q
  have hQ : 0 < Q := by dsimp [Q]; rw [homogDim_cast_ex]; positivity
  have hα : 0 < Q - d := sub_pos.mpr hdQ
  have h2Qd : 0 < 2 * Q - d := by linarith
  have hp_eq : p = 2 * Q / (2 * Q - d) := CRHeisenberg.hlsExp_def n d
  have hp1 : 1 < p := CRHeisenberg.one_lt_hlsExp hd0 hdQ
  have hp2 : p < 2 := by rw [hp_eq, div_lt_iff₀ h2Qd]; linarith
  have hq2 : 2 < q := by dsimp [q]; rw [lt_div_iff₀ hd0]; linarith
  have hconj : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp1, by
    rw [hp_eq]; dsimp [q]; field_simp [hQ.ne', hd0.ne', h2Qd.ne']; ring⟩
  have hαp : (Q - d) * p < Q := by rw [hp_eq, mul_div_assoc', div_lt_iff₀ h2Qd]; nlinarith
  have hpq : 1 / q = 1 / p - (Q - d) / Q := by
    rw [hp_eq]; dsimp [q]; field_simp [hQ.ne', hd0.ne', h2Qd.ne']; ring
  exact ⟨hQ, hα, hp1, hp2, hq2, hconj, hαp, hpq⟩

private lemma cvol_univ_pos (n : ℕ) :
    0 < (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere univ := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℂ (Fin (n + 1))) = 2 * (n + 1) := by
    have hm := Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin (n + 1)))
    rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin] at hm; exact hm.symm
  rw [TauCeti.toSphere_volume_apply_univ, hfin]
  exact ENNReal.ofReal_pos.mpr (div_pos (mul_pos two_pos (Real.rpow_pos_of_pos Real.pi_pos _))
    (Real.Gamma_pos_of_pos (by positivity)))

private lemma cvol_ne_zero (n : ℕ) :
    (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere ≠ 0 :=
  Measure.measure_univ_eq_zero.not.mp (cvol_univ_pos n).ne'

private lemma toSphere_singleton_eq_zero_ex {n : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere {x} = 0 := by
  rw [Measure.toSphere_apply' _ (measurableSet_singleton x)]
  let S := Submodule.span ℝ ({x.1} : Set (EuclideanSpace ℂ (Fin (n + 1))))
  have hne_top : S ≠ ⊤ := fun htop ↦ by
    have hfr := congrArg (fun M : Submodule ℝ (EuclideanSpace ℂ (Fin (n + 1))) ↦
      Module.finrank ℝ M) htop
    have hle : Module.finrank ℝ S ≤ 1 := finrank_span_le_card _ |>.trans (by simp)
    have hfin : Module.finrank ℝ (EuclideanSpace ℂ (Fin (n + 1))) = 2 * (n + 1) := by
      have hm := Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin (n + 1)))
      rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin] at hm; exact hm.symm
    rw [finrank_top, hfin] at hfr; omega
  have hsub : Ioo (0 : ℝ) 1 •
      ((Subtype.val : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → _) '' {x}) ⊆
        (S : Set _) := by
    rintro _ ⟨r, _, _, ⟨y, hy, rfl⟩, rfl⟩
    rw [Set.mem_singleton_iff.mp hy]; exact Submodule.smul_mem S r (Submodule.subset_span rfl)
  rw [measure_mono_null hsub (Measure.addHaar_submodule volume S hne_top), mul_zero]

private lemma measurable_sphericalRieszKernel_ex (n : ℕ) (γ : ℝ) :
    Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ×
        Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦
      MvPolynomial.sphericalRieszKernel n γ p.1 p.2) := by
  have heq : (fun p : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ×
        Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦
      MvPolynomial.sphericalRieszKernel n γ p.1 p.2) =
      fun p ↦ ‖(1 : ℂ) - inner ℂ p.1.1 p.2.1‖ ^ (γ - ((n : ℝ) + 1)) :=
    funext fun p ↦ MvPolynomial.sphericalRieszKernel_def n γ p.1 p.2
  rw [heq]
  exact ((continuous_const.sub ((continuous_subtype_val.comp continuous_fst).inner
    (continuous_subtype_val.comp continuous_snd))).norm.measurable).pow_const _

private lemma integrable_mul_le_of_conj_ex {X : Type*} [MeasurableSpace X] {σ : Measure X}
    {p q : ℝ} (hconj : p.HolderConjugate q) {f g : X → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) σ) (hg : MemLp g (ENNReal.ofReal q) σ) :
    Integrable (fun x ↦ f x * g x) σ ∧
      |∫ x, f x * g x ∂σ| ≤
        (eLpNorm f (ENNReal.ofReal p) σ).toReal * (eLpNorm g (ENNReal.ofReal q) σ).toReal := by
  have hlin : ∫⁻ x, ‖f x * g x‖ₑ ∂σ ≤
      eLpNorm f (ENNReal.ofReal p) σ * eLpNorm g (ENNReal.ofReal q) σ := by
    have hmul := ENNReal.lintegral_mul_le_Lp_mul_Lq σ hconj
      hf.aestronglyMeasurable.eNorm hg.aestronglyMeasurable.eNorm
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hconj.pos).ne'
        ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hconj.pos.le,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hconj.symm.pos).ne'
        ENNReal.ofReal_ne_top hg.aestronglyMeasurable, ENNReal.toReal_ofReal hconj.symm.pos.le]
    simpa only [eNorm_mul, Pi.mul_apply] using hmul
  have hint : Integrable (fun x ↦ f x * g x) σ :=
    ⟨hf.aestronglyMeasurable.mul hg.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr
      (hlin.trans_lt (ENNReal.mul_lt_top hf.eLpNorm_lt_top hg.eLpNorm_lt_top))⟩
  refine ⟨hint, ?_⟩
  calc |∫ x, f x * g x ∂σ| ≤ ∫ x, ‖f x * g x‖ ∂σ := abs_integral_le_integral_abs
    _ = (∫⁻ x, ‖f x * g x‖ₑ ∂σ).toReal := by
        rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
          hint.norm.aestronglyMeasurable]
        congr 1; exact lintegral_congr fun x ↦ by rw [ofReal_norm]
    _ ≤ (eLpNorm f (ENNReal.ofReal p) σ * eLpNorm g (ENNReal.ofReal q) σ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne) hlin
    _ = _ := ENNReal.toReal_mul

private noncomputable def unitaryToRealLieEx {m : ℕ}
    (U : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m)) :
    EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin m) :=
  { U.toLinearEquiv.restrictScalars ℝ with norm_map' := U.norm_map }

private noncomputable def unitarySphereHomeomorphEx {m : ℕ}
    (U : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m)) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 :=
  (unitaryToRealLieEx U).unitSphereIsometryEquiv.toHomeomorph

private lemma coe_unitarySphereHomeomorphEx {m : ℕ}
    (U : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m))
    (ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1) :
    (unitarySphereHomeomorphEx U ζ : EuclideanSpace ℂ (Fin m)) = U ζ.1 :=
  (unitaryToRealLieEx U).coe_unitSphereIsometryEquiv_apply ζ

private lemma measurePreserving_unitarySphereHomeomorphEx {m : ℕ}
    (U : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m)) :
    MeasurePreserving (unitarySphereHomeomorphEx U)
      (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere
      (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere := by
  let UR := unitaryToRealLieEx U
  refine ⟨(unitarySphereHomeomorphEx U).continuous.measurable, ?_⟩
  have hfn : ⇑(unitarySphereHomeomorphEx U) = Subtype.map UR (fun x hx ↦ by
      rw [mem_sphere_zero_iff_norm] at hx ⊢; rw [UR.norm_map, hx]) := by
    ext ζ r; simp [unitarySphereHomeomorphEx, UR]
  rw [hfn, UR.map_toSphere, UR.measurePreserving.map_eq]

private lemma exists_unitary_map_northPole_ex (n : ℕ)
    (ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    ∃ U : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1)),
      U (EuclideanSpace.single (Fin.last n) (1 : ℂ)) = ζ.1 := by
  have horth : Orthonormal ℂ (({Fin.last n} : Set (Fin (n + 1))).domRestrict (fun _ ↦ ζ.1)) := by
    rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [show (⟨i, hi⟩ : ({Fin.last n} : Set (Fin (n + 1)))) = ⟨j, hj⟩ from
      Subtype.ext ((Set.mem_singleton_iff.mp hi).trans (Set.mem_singleton_iff.mp hj).symm)]
    simp [inner_self_eq_norm_sq_to_K, norm_eq_of_mem_sphere ζ]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  refine ⟨(EuclideanSpace.basisFun (Fin (n + 1)) ℂ).equiv b (Equiv.refl (Fin (n + 1))), ?_⟩
  rw [show EuclideanSpace.single (Fin.last n) (1 : ℂ) =
      EuclideanSpace.basisFun (Fin (n + 1)) ℂ (Fin.last n) by
    ext r; simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single],
    OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply, hb (Fin.last n) rfl]

/-! ### Section 1: Spherical Riesz Operator and Compactness $L^p \to L^1$ -/

section SphericalRieszOperator

/-- The spherical Riesz integral operator on $S^{2n + 1}$:
$(T_{n, d} F)(\zeta) = \int_{S^{2n + 1}} K_{\gamma}(\zeta, \zeta')\,F(\zeta')\,d\sigma(\zeta')$
with $\gamma = (Q_n - d) / 2$. -/
noncomputable def sphericalRieszOp (n : ℕ) (d : ℝ)
    (F : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ℝ)
    (ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) : ℝ :=
  ∫ ζ', MvPolynomial.sphericalRieszKernel n (((CRHeisenberg.homogDim n : ℝ) - d) / 2) ζ ζ' *
    F ζ' ∂(volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere

/-- Definitional unfolding of `sphericalRieszOp`. -/
theorem sphericalRieszOp_def (n : ℕ) (d : ℝ)
    (F : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ℝ)
    (ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    sphericalRieszOp n d F ζ =
      ∫ ζ', MvPolynomial.sphericalRieszKernel n (((CRHeisenberg.homogDim n : ℝ) - d) / 2) ζ ζ' *
        F ζ' ∂(volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere := by
  unfold sphericalRieszOp; rfl

/-- Nonnegativity of `sphericalRieszOp` on nonnegative functions. -/
theorem sphericalRieszOp_nonneg {n : ℕ} {d : ℝ}
    {F : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ℝ}
    (hF : ∀ ζ, 0 ≤ F ζ) (ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    0 ≤ sphericalRieszOp n d F ζ := by
  rw [sphericalRieszOp_def]
  exact integral_nonneg fun ζ' ↦
    mul_nonneg (MvPolynomial.sphericalRieszKernel_nonneg _ _ _ _) (hF ζ')

private lemma ae_integrable_sphericalRieszKernel_mul {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ))
    {F : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ℝ}
    (hF : MemLp F (ENNReal.ofReal (CRHeisenberg.hlsExp n d))
      (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere) :
    ∀ᵐ ζ ∂(volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere, Integrable
      (fun ζ' ↦ MvPolynomial.sphericalRieszKernel n
        (((CRHeisenberg.homogDim n : ℝ) - d) / 2) ζ ζ' * F ζ')
      (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere := by
  have h1 : MemLp (fun _ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦ (1 : ℝ))
      (ENNReal.ofReal (CRHeisenberg.hlsExp n d))
      (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere := memLp_const 1
  have hprod := integrable_sphericalRieszPairing_prod hd0 hdQ h1 hF
  filter_upwards [hprod.prod_right_ae] with ζ hζ
  exact hζ.congr (.of_forall fun ζ' ↦ by simp only [mul_one])

/-- **Pairing identity**: for $0 < d < Q_n$ and $F, G \in L^{p_{n, d}}(S^{2n + 1})$,
$\int G \, (T_{n, d} F) \, d\sigma = I_{n, d}(G, F)$. -/
theorem integral_mul_sphericalRieszOp_eq {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ))
    {G F : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ℝ} :
    ∫ ζ, G ζ * sphericalRieszOp n d F ζ
        ∂(volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere =
      sphericalRieszPairing n d G F := by
  have _ := hd0; have _ := hdQ
  rw [sphericalRieszPairing_def]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  dsimp only []
  rw [sphericalRieszOp_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ζ' ↦ ?_); ring

private lemma cayleyJacobian_rpow_mul_sphericalRieszKernel_ex {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ)) (η ξ : CRHeisenberg n) :
    CRHeisenberg.cayleyJacobian η * CRHeisenberg.cayleyJacobian ξ *
        MvPolynomial.sphericalRieszKernel n (((CRHeisenberg.homogDim n : ℝ) - d) / 2)
          (CRHeisenberg.cayleyTransform η) (CRHeisenberg.cayleyTransform ξ) =
      sphericalCayleyScale n d *
        (CRHeisenberg.cayleyJacobian η ^ (1 / CRHeisenberg.hlsExp n d) *
          CRHeisenberg.cayleyJacobian ξ ^ (1 / CRHeisenberg.hlsExp n d) /
          CRHeisenberg.koranyiNorm (η⁻¹ * ξ) ^ d) := by
  set γ : ℝ := ((CRHeisenberg.homogDim n : ℝ) - d) / 2
  set p : ℝ := CRHeisenberg.hlsExp n d
  have hQ_eq := homogDim_cast_ex n
  have hγ_sub : γ - ((n : ℝ) + 1) = -d / 2 := by dsimp [γ]; rw [hQ_eq]; ring
  have h1p : 1 / p = 1 - d / (4 * ((n : ℝ) + 1)) := by
    dsimp [p]; rw [CRHeisenberg.hlsExp_def, hQ_eq]
    have hne : 2 * (2 * ((n : ℝ) + 1)) - d ≠ 0 := by linarith
    field_simp [hne]; ring
  by_cases hηξ : η = ξ
  · subst hηξ
    have hin : inner ℂ (CRHeisenberg.cayleyAmbient η) (CRHeisenberg.cayleyAmbient η) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, CRHeisenberg.norm_cayleyAmbient]; simp
    rw [MvPolynomial.sphericalRieszKernel_def, CRHeisenberg.coe_cayleyTransform, hin, sub_self,
      norm_zero, hγ_sub, Real.zero_rpow (by linarith), inv_mul_cancel, CRHeisenberg.koranyiNorm_one,
      Real.zero_rpow hd0.ne', div_zero, mul_zero, mul_zero]
  · have hk_pos : 0 < CRHeisenberg.koranyiNorm (η⁻¹ * ξ) :=
      lt_of_le_of_ne (CRHeisenberg.koranyiNorm_nonneg _)
        (Ne.symm (CRHeisenberg.koranyiNorm_eq_zero_iff.not.mpr fun h ↦ hηξ (inv_mul_eq_one.mp h)))
    have hρη := CRHeisenberg.cayleyRho_pos η; have hρξ := CRHeisenberg.cayleyRho_pos ξ
    have hker : MvPolynomial.sphericalRieszKernel n γ
          (CRHeisenberg.cayleyTransform η) (CRHeisenberg.cayleyTransform ξ) =
        (2 : ℝ) ^ (-d / 2) * (CRHeisenberg.koranyiNorm (η⁻¹ * ξ) ^ d)⁻¹ *
          CRHeisenberg.cayleyRho η ^ (d / 4) * CRHeisenberg.cayleyRho ξ ^ (d / 4) := by
      rw [MvPolynomial.sphericalRieszKernel_def, CRHeisenberg.coe_cayleyTransform,
        CRHeisenberg.coe_cayleyTransform, CRHeisenberg.norm_one_sub_inner_cayleyAmbient ξ η,
        hγ_sub, Real.div_rpow (by positivity) (Real.sqrt_nonneg _),
        Real.mul_rpow zero_le_two (sq_nonneg _), ← Real.rpow_natCast (CRHeisenberg.koranyiNorm _),
        ← Real.rpow_mul hk_pos.le, show ((2 : ℕ) : ℝ) * (-d / 2) = -d by push_cast; ring,
        Real.rpow_neg hk_pos.le, Real.sqrt_mul hρξ.le,
        Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        Real.sqrt_eq_rpow, ← Real.rpow_mul hρξ.le, ← Real.rpow_mul hρη.le,
        show (1 / 2 : ℝ) * (-d / 2) = -(d / 4) by ring, Real.rpow_neg hρξ.le, Real.rpow_neg hρη.le]
      field_simp [(Real.rpow_pos_of_pos hρη (d / 4)).ne', (Real.rpow_pos_of_pos hρξ (d / 4)).ne']
    have hJr (q : CRHeisenberg n) : CRHeisenberg.cayleyJacobian q ^ (1 / p) =
        (2 : ℝ) ^ (((2 * n + 1 : ℕ) : ℝ) * (1 / p)) *
          CRHeisenberg.cayleyRho q ^ (-(((n + 1 : ℕ) : ℝ) * (1 / p))) := by
      have hρ := CRHeisenberg.cayleyRho_pos q
      rw [CRHeisenberg.cayleyJacobian_def, Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast (CRHeisenberg.cayleyRho q), ← Real.rpow_mul hρ.le,
        div_eq_mul_inv, ← Real.rpow_neg hρ.le]
    have hρ_eq (q : CRHeisenberg n) :
        (CRHeisenberg.cayleyRho q ^ (n + 1))⁻¹ * CRHeisenberg.cayleyRho q ^ (d / 4) =
          CRHeisenberg.cayleyRho q ^ (-(((n + 1 : ℕ) : ℝ) * (1 / p))) := by
      have hρ := CRHeisenberg.cayleyRho_pos q
      rw [← Real.rpow_natCast (CRHeisenberg.cayleyRho q), ← Real.rpow_neg hρ.le, ← Real.rpow_add hρ]
      congr 1; rw [h1p]; push_cast; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]; ring
    have h2_eq : (2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ (-d / 2) =
        sphericalCayleyScale n d * ((2 : ℝ) ^ (((2 * n + 1 : ℕ) : ℝ) * (1 / p)) *
          (2 : ℝ) ^ (((2 * n + 1 : ℕ) : ℝ) * (1 / p))) := by
      rw [sphericalCayleyScale_def, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_add zero_lt_two,
        ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
      congr 1; rw [h1p]; push_cast; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]; ring
    rw [hker, hJr η, hJr ξ, CRHeisenberg.cayleyJacobian_def, CRHeisenberg.cayleyJacobian_def]
    calc (2 : ℝ) ^ (2 * n + 1) / CRHeisenberg.cayleyRho η ^ (n + 1) *
            ((2 : ℝ) ^ (2 * n + 1) / CRHeisenberg.cayleyRho ξ ^ (n + 1)) *
            ((2 : ℝ) ^ (-d / 2) * (CRHeisenberg.koranyiNorm (η⁻¹ * ξ) ^ d)⁻¹ *
              CRHeisenberg.cayleyRho η ^ (d / 4) * CRHeisenberg.cayleyRho ξ ^ (d / 4))
        = ((2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ (-d / 2)) *
            (((CRHeisenberg.cayleyRho η ^ (n + 1))⁻¹ * CRHeisenberg.cayleyRho η ^ (d / 4)) *
              ((CRHeisenberg.cayleyRho ξ ^ (n + 1))⁻¹ * CRHeisenberg.cayleyRho ξ ^ (d / 4)) *
              (CRHeisenberg.koranyiNorm (η⁻¹ * ξ) ^ d)⁻¹) := by ring
      _ = _ := by rw [h2_eq, hρ_eq η, hρ_eq ξ, div_eq_mul_inv]; ring

/-- **$L^p \to L^{p'}$ mapping property of `sphericalRieszOp`**: for $0 < d < Q_n$ and
$F \in L^{p_{n, d}}(S^{2n + 1})$, `sphericalRieszOp n d F` belongs to $L^{2 Q_n / d}(S^{2n + 1})$.
-/
theorem memLp_sphericalRieszOp {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ))
    {F : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ℝ}
    (hF : MemLp F (ENNReal.ofReal (CRHeisenberg.hlsExp n d))
      (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere) :
    MemLp (sphericalRieszOp n d F)
      (ENNReal.ofReal (2 * (CRHeisenberg.homogDim n : ℝ) / d))
      (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let σ : Measure (Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :=
    (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere
  have : SecondCountableTopology (CRHeisenberg n) :=
    HomogeneousGroup.secondCountableTopology (CRHeisenberg n)
  obtain ⟨hQ, hα, hp1, _, _, hconj, hαp, hpq⟩ := hlsExp_params_ex hd0 hdQ
  let Q : ℝ := (CRHeisenberg.homogDim n : ℝ)
  let p : ℝ := CRHeisenberg.hlsExp n d
  let q : ℝ := 2 * Q / d
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := hconj.symm.pos
  let f : CRHeisenberg n → ℝ := sphereToCayley n d F
  have hf_mem : MemLp f (ENNReal.ofReal p) μ := (memLp_sphereToCayley_iff hdQ).mpr hF
  have hBoch_mem : MemLp (MeasureTheory.metricRieszBochner μ Q (Q - d) f) (ENNReal.ofReal q) μ :=
    MeasureTheory.memLp_metricRieszBochner
      (MeasureTheory.isAhlforsRegularWith_constants Q μ) hα hp1 hαp hpq hf_mem
  have hpull (η : CRHeisenberg n) :
      CRHeisenberg.cayleyJacobian η ^ (1 / q) *
          sphericalRieszOp n d F (CRHeisenberg.cayleyTransform η) =
        sphericalCayleyScale n d * MeasureTheory.metricRieszBochner μ Q (Q - d) f η := by
    rw [sphericalRieszOp_def, CRHeisenberg.integral_sphere_eq_integral_cayley, ← integral_const_mul,
      MeasureTheory.metricRieszBochner_apply, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    have hK := cayleyJacobian_rpow_mul_sphericalRieszKernel_ex hd0 hdQ η ξ
    have h1q : 1 - 1 / p = 1 / q := by
      have := hconj.inv_add_inv_eq_one; rw [one_div, one_div]; linarith
    have hJη : CRHeisenberg.cayleyJacobian η ^ (1 / q) *
        CRHeisenberg.cayleyJacobian η ^ (1 / p) = CRHeisenberg.cayleyJacobian η := by
      rw [← Real.rpow_add (CRHeisenberg.cayleyJacobian_pos η), ← h1q, sub_add_cancel,
        Real.rpow_one]
    have hK' : CRHeisenberg.cayleyJacobian η ^ (1 / q) *
        (CRHeisenberg.cayleyJacobian ξ *
          MvPolynomial.sphericalRieszKernel n (((CRHeisenberg.homogDim n : ℝ) - d) / 2)
            (CRHeisenberg.cayleyTransform η) (CRHeisenberg.cayleyTransform ξ)) =
        sphericalCayleyScale n d *
          (CRHeisenberg.cayleyJacobian ξ ^ (1 / p) / CRHeisenberg.koranyiNorm (η⁻¹ * ξ) ^ d) := by
      have hpos : 0 < CRHeisenberg.cayleyJacobian η ^ (1 / p) :=
        Real.rpow_pos_of_pos (CRHeisenberg.cayleyJacobian_pos η) _
      apply mul_left_cancel₀ hpos.ne'
      calc CRHeisenberg.cayleyJacobian η ^ (1 / p) *
              (CRHeisenberg.cayleyJacobian η ^ (1 / q) *
                (CRHeisenberg.cayleyJacobian ξ *
                  MvPolynomial.sphericalRieszKernel n (((CRHeisenberg.homogDim n : ℝ) - d) / 2)
                    (CRHeisenberg.cayleyTransform η) (CRHeisenberg.cayleyTransform ξ)))
          = CRHeisenberg.cayleyJacobian η * CRHeisenberg.cayleyJacobian ξ *
              MvPolynomial.sphericalRieszKernel n (((CRHeisenberg.homogDim n : ℝ) - d) / 2)
                (CRHeisenberg.cayleyTransform η) (CRHeisenberg.cayleyTransform ξ) := by
            rw [← mul_assoc, mul_comm (CRHeisenberg.cayleyJacobian η ^ (1 / p)), hJη, mul_assoc]
        _ = sphericalCayleyScale n d *
              (CRHeisenberg.cayleyJacobian η ^ (1 / p) *
                CRHeisenberg.cayleyJacobian ξ ^ (1 / p) /
                CRHeisenberg.koranyiNorm (η⁻¹ * ξ) ^ d) := hK
        _ = _ := by ring
    dsimp only [f]; rw [sphereToCayley_def, smul_eq_mul, CRHeisenberg.dist_def η ξ,
      show Q - d - Q = -d by ring, Real.rpow_neg (CRHeisenberg.koranyiNorm_nonneg _),
      ← div_eq_inv_mul]
    calc CRHeisenberg.cayleyJacobian η ^ (1 / q) *
            (CRHeisenberg.cayleyJacobian ξ *
              (MvPolynomial.sphericalRieszKernel n (((CRHeisenberg.homogDim n : ℝ) - d) / 2)
                (CRHeisenberg.cayleyTransform η) (CRHeisenberg.cayleyTransform ξ) *
                F (CRHeisenberg.cayleyTransform ξ)))
        = (CRHeisenberg.cayleyJacobian η ^ (1 / q) *
            (CRHeisenberg.cayleyJacobian ξ *
              MvPolynomial.sphericalRieszKernel n (((CRHeisenberg.homogDim n : ℝ) - d) / 2)
                (CRHeisenberg.cayleyTransform η) (CRHeisenberg.cayleyTransform ξ))) *
            F (CRHeisenberg.cayleyTransform ξ) := by ring
      _ = _ := by rw [hK']; ring
  have h1 : MemLp (fun _ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦ (1 : ℝ))
      (ENNReal.ofReal p) σ := memLp_const 1
  have hprod := integrable_sphericalRieszPairing_prod hd0 hdQ h1 hF
  have haesm : AEStronglyMeasurable (sphericalRieszOp n d F) σ := by
    have h := hprod.integral_prod_left.aestronglyMeasurable
    exact h.congr (.of_forall fun ζ ↦ by
      rw [sphericalRieszOp_def]; exact integral_congr_ae (.of_forall fun ζ' ↦ by simp))
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
    ENNReal.ofReal_ne_top haesm, ENNReal.toReal_ofReal hq0.le]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  rw [CRHeisenberg.lintegral_sphere_eq_lintegral_cayley]
  have hlin_eq :
      ∫⁻ η, ENNReal.ofReal (CRHeisenberg.cayleyJacobian η) *
          ‖sphericalRieszOp n d F (CRHeisenberg.cayleyTransform η)‖ₑ ^ q ∂μ =
        ENNReal.ofReal (sphericalCayleyScale n d ^ q) *
          ∫⁻ η, ‖MeasureTheory.metricRieszBochner μ Q (Q - d) f η‖ₑ ^ q ∂μ := by
    have hsc : 0 < sphericalCayleyScale n d := by
      rw [sphericalCayleyScale_def]; exact Real.rpow_pos_of_pos zero_lt_two _
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun η ↦ ?_
    have hJ : ENNReal.ofReal (CRHeisenberg.cayleyJacobian η) =
        ENNReal.ofReal (CRHeisenberg.cayleyJacobian η ^ (1 / q)) ^ q := by
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (CRHeisenberg.cayleyJacobian_pos η) _),
        ← Real.rpow_mul (CRHeisenberg.cayleyJacobian_pos η).le, one_div_mul_cancel hq0.ne',
        Real.rpow_one]
    rw [hJ, ← ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
      ← Real.eNorm_of_nonneg (Real.rpow_nonneg (CRHeisenberg.cayleyJacobian_pos η).le _),
      ← eNorm_mul, hpull η, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
      Real.eNorm_of_nonneg hsc.le, ENNReal.ofReal_rpow_of_pos hsc]
  rw [hlin_eq]
  have hBoch_lin : ∫⁻ η, ‖MeasureTheory.metricRieszBochner μ Q (Q - d) f η‖ₑ ^ q ∂μ < ⊤ := by
    have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top hBoch_mem.aestronglyMeasurable).mp hBoch_mem.eLpNorm_lt_top
    rwa [ENNReal.toReal_ofReal hq0.le] at hlt
  exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBoch_lin).ne

/-- **Almost-everywhere positivity of `sphericalRieszOp`**: if $F \ge 0$, $F \in L^{p_{n, d}}$,
and $\int_{S^{2n + 1}} F \, d\sigma > 0$, then $(T_{n, d} F)(\zeta) > 0$ for $\sigma$-a.e.
$\zeta \in S^{2n + 1}$. -/
theorem ae_sphericalRieszOp_pos {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ))
    {F : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ℝ}
    (hF_nn : ∀ ζ, 0 ≤ F ζ)
    (hF_mem : MemLp F (ENNReal.ofReal (CRHeisenberg.hlsExp n d))
      (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere)
    (hF_int_pos : 0 < ∫ ζ, F ζ ∂(volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere) :
    ∀ᵐ ζ ∂(volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere,
      0 < sphericalRieszOp n d F ζ := by
  let σ : Measure (Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :=
    (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere
  obtain ⟨_, _, hp1, _, _, _, _, _⟩ := hlsExp_params_ex hd0 hdQ
  have hF_int : Integrable F σ :=
    hF_mem.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le)
  have hK_low : ∀ ζ ζ' : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1, ζ ≠ ζ' →
      (2 : ℝ) ^ (-(d / 2)) ≤
        MvPolynomial.sphericalRieszKernel n (((CRHeisenberg.homogDim n : ℝ) - d) / 2) ζ ζ' := by
    intro ζ ζ' hne
    rw [MvPolynomial.sphericalRieszKernel_def]
    have hnorm_pos : 0 < ‖(1 : ℂ) - inner ℂ ζ.1 ζ'.1‖ := by
      refine norm_pos_iff.mpr fun h0 ↦ hne ?_
      have heq : inner ℂ ζ.1 ζ'.1 = (1 : ℂ) := (sub_eq_zero.mp h0).symm
      have hsq : ‖ζ.1 - ζ'.1‖ ^ 2 = 0 := by
        rw [norm_sub_sq (𝕜 := ℂ), norm_eq_of_mem_sphere ζ, norm_eq_of_mem_sphere ζ',
          heq, RCLike.re_to_complex, Complex.one_re]; norm_num
      exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))
    have hnorm_le2 : ‖(1 : ℂ) - inner ℂ ζ.1 ζ'.1‖ ≤ 2 := by
      calc ‖(1 : ℂ) - inner ℂ ζ.1 ζ'.1‖ ≤ ‖(1 : ℂ)‖ + ‖inner ℂ ζ.1 ζ'.1‖ := norm_sub_le _ _
        _ ≤ 1 + ‖ζ.1‖ * ‖ζ'.1‖ := by rw [norm_one]; exact add_le_add le_rfl (norm_inner_le_norm _ _)
        _ = 2 := by rw [norm_eq_of_mem_sphere ζ, norm_eq_of_mem_sphere ζ']; norm_num
    have hexp : (((CRHeisenberg.homogDim n : ℝ) - d) / 2) - ((n : ℝ) + 1) = -(d / 2) := by
      rw [homogDim_cast_ex]; ring
    rw [hexp]
    exact Real.rpow_le_rpow_of_nonpos hnorm_pos hnorm_le2 (by linarith)
  filter_upwards [ae_integrable_sphericalRieszKernel_mul hd0 hdQ hF_mem] with ζ hζ
  rw [sphericalRieszOp_def]
  have hge : (2 : ℝ) ^ (-(d / 2)) * ∫ ζ', F ζ' ∂σ ≤
      ∫ ζ', MvPolynomial.sphericalRieszKernel n
        (((CRHeisenberg.homogDim n : ℝ) - d) / 2) ζ ζ' * F ζ' ∂σ := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hF_int.const_mul _) hζ ?_
    have hne : ∀ᵐ ζ' ∂σ, ζ' ≠ ζ := by rw [ae_iff]; simpa using toSphere_singleton_eq_zero_ex ζ
    filter_upwards [hne] with ζ' hne'
    exact mul_le_mul_of_nonneg_right (hK_low ζ ζ' hne'.symm) (hF_nn ζ')
  exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hF_int_pos) hge

private noncomputable def sphericalRieszNear (n : ℕ) (γ δ : ℝ)
    (ζ ζ' : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) : ℝ :=
  if ‖(1 : ℂ) - inner ℂ ζ.1 ζ'.1‖ < δ
  then MvPolynomial.sphericalRieszKernel n γ ζ ζ' else 0

private lemma measurable_sphericalRieszNear (n : ℕ) (γ δ : ℝ) :
    Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ×
        Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦
      sphericalRieszNear n γ δ p.1 p.2) :=
  Measurable.ite (measurableSet_Iio.preimage
    ((continuous_const.sub ((continuous_subtype_val.comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd))).norm.measurable))
    (measurable_sphericalRieszKernel_ex n γ) measurable_const

private noncomputable def northPoleEx (n : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
  ⟨EuclideanSpace.single (Fin.last n) (1 : ℂ), by simp⟩

private lemma tendsto_integral_sphericalRieszNear {n : ℕ} {γ : ℝ}
    (hγ_pos : 0 < γ) (hγ_lt : γ < (n : ℝ) + 1) :
    Tendsto (fun m : ℕ ↦ ∫ ζ, sphericalRieszNear n γ (1 / ((m : ℝ) + 1)) (northPoleEx n) ζ
        ∂(volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere)
      atTop (𝓝 0) := by
  let σ := (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere
  have hK_int_np : Integrable (fun ζ ↦ MvPolynomial.sphericalRieszKernel n γ (northPoleEx n) ζ) σ :=
    MvPolynomial.integrable_sphericalRieszKernel hγ_pos hγ_lt (northPoleEx n)
  rw [← integral_zero (Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) ℝ (μ := σ)]
  refine tendsto_integral_of_dominated_convergence
    (fun ζ ↦ MvPolynomial.sphericalRieszKernel n γ (northPoleEx n) ζ)
    (fun m ↦ ((measurable_sphericalRieszNear n γ (1 / ((m : ℝ) + 1))).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    hK_int_np (fun m ↦ .of_forall fun ζ ↦ ?_) ?_
  · dsimp only [sphericalRieszNear]; split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (MvPolynomial.sphericalRieszKernel_nonneg _ _ _ _)]
    · rw [norm_zero]; exact MvPolynomial.sphericalRieszKernel_nonneg _ _ _ _
  · have hne : ∀ᵐ ζ ∂σ, ζ ≠ northPoleEx n := by
      rw [ae_iff]; simpa using toSphere_singleton_eq_zero_ex (northPoleEx n)
    filter_upwards [hne] with ζ hζ
    have hpos : 0 < ‖(1 : ℂ) - inner ℂ (northPoleEx n).1 ζ.1‖ := by
      refine norm_pos_iff.mpr fun h0 ↦ hζ ?_
      have heq : inner ℂ (northPoleEx n).1 ζ.1 = (1 : ℂ) := (sub_eq_zero.mp h0).symm
      have hsq : ‖(northPoleEx n).1 - ζ.1‖ ^ 2 = 0 := by
        rw [norm_sub_sq (𝕜 := ℂ), norm_eq_of_mem_sphere (northPoleEx n), norm_eq_of_mem_sphere ζ,
          heq, RCLike.re_to_complex, Complex.one_re]; norm_num
      exact (Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))).symm
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ‖(1 : ℂ) - inner ℂ (northPoleEx n).1 ζ.1‖)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun m hm ↦ ?_
    dsimp only [sphericalRieszNear]
    have h1 : 1 / ‖(1 : ℂ) - inner ℂ (northPoleEx n).1 ζ.1‖ < (m : ℝ) + 1 := by
      have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      linarith
    have hle : 1 / ((m : ℝ) + 1) ≤ ‖(1 : ℂ) - inner ℂ (northPoleEx n).1 ζ.1‖ :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith [(div_lt_iff₀ hpos).mp h1])
    split_ifs with hlt
    · exact absurd hlt (not_lt.mpr hle)
    · rfl

private lemma sphericalRieszNear_nonneg (n : ℕ) (γ δ : ℝ)
    (ζ ζ' : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    0 ≤ sphericalRieszNear n γ δ ζ ζ' := by
  dsimp only [sphericalRieszNear]; split_ifs
  · exact MvPolynomial.sphericalRieszKernel_nonneg _ _ _ _
  · exact le_rfl

private lemma sphericalRieszNear_le_kernel (n : ℕ) (γ δ : ℝ)
    (ζ ζ' : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    sphericalRieszNear n γ δ ζ ζ' ≤ MvPolynomial.sphericalRieszKernel n γ ζ ζ' := by
  dsimp only [sphericalRieszNear]; split_ifs
  · exact le_rfl
  · exact MvPolynomial.sphericalRieszKernel_nonneg _ _ _ _

private lemma integral_sphericalRieszNear_rot {n : ℕ} (γ δ : ℝ)
    (ζ' : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    ∫ ζ, sphericalRieszNear n γ δ ζ ζ'
        ∂(volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere =
      ∫ ζ, sphericalRieszNear n γ δ (northPoleEx n) ζ
        ∂(volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere := by
  let σ := (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere
  obtain ⟨U, hU⟩ := exists_unitary_map_northPole_ex n ζ'
  let e := unitarySphereHomeomorphEx U
  have hmp : MeasurePreserving e σ σ := measurePreserving_unitarySphereHomeomorphEx U
  have hsym : ∀ ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1,
      sphericalRieszNear n γ δ (e ζ) ζ' = sphericalRieszNear n γ δ (northPoleEx n) ζ := by
    intro ζ
    have hinner : inner ℂ (e ζ).1 ζ'.1 = starRingEnd ℂ (inner ℂ (northPoleEx n).1 ζ.1) := by
      rw [coe_unitarySphereHomeomorphEx, ← hU, U.inner_map_map, inner_conj_symm]; rfl
    have hnorm_eq :
        ‖(1 : ℂ) - inner ℂ (e ζ).1 ζ'.1‖ = ‖(1 : ℂ) - inner ℂ (northPoleEx n).1 ζ.1‖ := by
      rw [hinner]; nth_rw 1 [← map_one (starRingEnd ℂ)]; rw [← map_sub, RCLike.norm_conj]
    dsimp only [sphericalRieszNear]
    simp only [hnorm_eq, MvPolynomial.sphericalRieszKernel_def]
  calc ∫ ζ, sphericalRieszNear n γ δ ζ ζ' ∂σ
      = ∫ ζ, sphericalRieszNear n γ δ (e ζ) ζ' ∂σ :=
        (hmp.integral_comp e.toMeasurableEquiv.measurableEmbedding
          (fun ζ ↦ sphericalRieszNear n γ δ ζ ζ')).symm
    _ = ∫ ζ, sphericalRieszNear n γ δ (northPoleEx n) ζ ∂σ :=
        integral_congr_ae (.of_forall hsym)

private noncomputable def sphericalRieszFar (n : ℕ) (γ δ : ℝ)
    (ζ ζ' : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) : ℝ :=
  if δ ≤ ‖(1 : ℂ) - inner ℂ ζ.1 ζ'.1‖
  then MvPolynomial.sphericalRieszKernel n γ ζ ζ' else 0

private lemma measurable_sphericalRieszFar (n : ℕ) (γ δ : ℝ) :
    Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ×
        Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦
      sphericalRieszFar n γ δ p.1 p.2) :=
  Measurable.ite (measurableSet_Ici.preimage
    ((continuous_const.sub ((continuous_subtype_val.comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd))).norm.measurable))
    (measurable_sphericalRieszKernel_ex n γ) measurable_const

private lemma abs_sphericalRieszFar_le {n : ℕ} {d δ : ℝ} (hd0 : 0 < d) (hδ : 0 < δ)
    (ζ ζ' : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    |sphericalRieszFar n (((CRHeisenberg.homogDim n : ℝ) - d) / 2) δ ζ ζ'| ≤ δ ^ (-(d / 2)) := by
  dsimp only [sphericalRieszFar]; split_ifs with hle
  · rw [abs_of_nonneg (MvPolynomial.sphericalRieszKernel_nonneg _ _ _ _),
      MvPolynomial.sphericalRieszKernel_def,
      show (((CRHeisenberg.homogDim n : ℝ) - d) / 2) - ((n : ℝ) + 1) = -(d / 2) by
        rw [homogDim_cast_ex]; ring]
    exact Real.rpow_le_rpow_of_nonpos hδ hle (by linarith)
  · rw [abs_zero]; exact Real.rpow_nonneg hδ.le _

private lemma integrable_sphericalRieszNear_mul_abs_prod {n : ℕ} {d δ : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ))
    {H : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ℝ}
    (hH_mem : MemLp H (ENNReal.ofReal (CRHeisenberg.hlsExp n d))
      (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere) :
    Integrable (fun p : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ×
        Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦
      sphericalRieszNear n (((CRHeisenberg.homogDim n : ℝ) - d) / 2) δ p.1 p.2 * |H p.2|)
      ((volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere.prod
        (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere) := by
  let γ : ℝ := ((CRHeisenberg.homogDim n : ℝ) - d) / 2
  let σ := (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere
  have h1 : MemLp (fun _ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦ (1 : ℝ))
      (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) σ := memLp_const 1
  have hH_abs : MemLp (fun ζ ↦ |H ζ|) (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) σ := hH_mem.norm
  have hprod := integrable_sphericalRieszPairing_prod hd0 hdQ h1 hH_abs
  refine hprod.norm.mono' ((measurable_sphericalRieszNear n γ δ).aestronglyMeasurable.mul
      hH_abs.aestronglyMeasurable.comp_snd) (.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_one, abs_mul, abs_abs,
    abs_of_nonneg (sphericalRieszNear_nonneg n γ δ p.1 p.2),
    abs_of_nonneg (mul_nonneg (MvPolynomial.sphericalRieszKernel_nonneg _ _ _ _) (abs_nonneg _))]
  exact mul_le_mul_of_nonneg_right (sphericalRieszNear_le_kernel n γ δ p.1 p.2) (abs_nonneg _)

private lemma integral_sphericalRieszNear_mul_abs_eq {n : ℕ} {d δ : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ))
    {H : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ℝ}
    (hH_mem : MemLp H (ENNReal.ofReal (CRHeisenberg.hlsExp n d))
      (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere) :
    ∫ ζ, (∫ ζ', sphericalRieszNear n (((CRHeisenberg.homogDim n : ℝ) - d) / 2) δ ζ ζ' * |H ζ'|
        ∂(volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere)
        ∂(volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere =
      (∫ ζ, sphericalRieszNear n (((CRHeisenberg.homogDim n : ℝ) - d) / 2) δ (northPoleEx n) ζ
          ∂(volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere) *
        ∫ ζ', |H ζ'| ∂(volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere := by
  have hnear_prod_int := integrable_sphericalRieszNear_mul_abs_prod (δ := δ) hd0 hdQ hH_mem
  rw [← integral_prod _ hnear_prod_int, integral_prod_symm _ hnear_prod_int]
  simp_rw [integral_mul_const, integral_sphericalRieszNear_rot _ δ, integral_const_mul]

/-- **Compactness of `sphericalRieszOp` from weak $L^p$ to strong $L^1$**: if
$F_k \rightharpoonup G$ weakly in $L^{p_{n, d}}(S^{2n + 1})$ with uniformly bounded $L^{p_{n, d}}$
norms, then $T_{n, d} F_k \to T_{n, d} G$ in $L^1(S^{2n + 1})$. -/
theorem tendsto_integral_abs_sphericalRieszOp_sub {n : ℕ} {d M : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ))
    {F : ℕ → Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ℝ}
    {G : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ℝ}
    (hF_mem : ∀ k, MemLp (F k) (ENNReal.ofReal (CRHeisenberg.hlsExp n d))
      (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere)
    (hF_bd : ∀ k, (eLpNorm (F k) (ENNReal.ofReal (CRHeisenberg.hlsExp n d))
      (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere).toReal ≤ M)
    (hG_mem : MemLp G (ENNReal.ofReal (CRHeisenberg.hlsExp n d))
      (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere)
    (hweak : ∀ h : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ℝ,
      MemLp h (ENNReal.ofReal (2 * (CRHeisenberg.homogDim n : ℝ) / d))
        (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere →
      Tendsto (fun k ↦ ∫ ζ, h ζ * F k ζ
          ∂(volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere) atTop
        (𝓝 (∫ ζ, h ζ * G ζ
          ∂(volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere))) :
    Tendsto (fun k ↦ ∫ ζ, |sphericalRieszOp n d (F k) ζ - sphericalRieszOp n d G ζ|
        ∂(volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere)
      atTop (𝓝 0) := by
  let σ : Measure (Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :=
    (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere
  obtain ⟨hQ, _, hp1, _, _, hconj, _, _⟩ := hlsExp_params_ex hd0 hdQ
  let Q : ℝ := (CRHeisenberg.homogDim n : ℝ)
  let p : ℝ := CRHeisenberg.hlsExp n d
  let q : ℝ := 2 * Q / d
  let γ : ℝ := (Q - d) / 2
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := hconj.symm.pos
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
  have hγ_lt : γ < (n : ℝ) + 1 := by dsimp only [γ, Q]; rw [homogDim_cast_ex]; linarith
  let H : ℕ → Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ℝ := fun k ζ ↦ F k ζ - G ζ
  have hH_mem : ∀ k, MemLp (H k) (ENNReal.ofReal p) σ := fun k ↦ (hF_mem k).sub hG_mem
  have hH_L1_bd : ∃ B > 0, ∀ k, ∫ ζ, |H k ζ| ∂σ ≤ B := by
    let B : ℝ := (σ univ).toReal ^ (1 / q) * (max M 0 + (eLpNorm G (ENNReal.ofReal p) σ).toReal) + 1
    refine ⟨B, by positivity, fun k ↦ ?_⟩
    have h1_mem : MemLp (fun _ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦ (1 : ℝ))
        (ENNReal.ofReal q) σ := memLp_const 1
    have hH_abs : MemLp (fun ζ ↦ |H k ζ|) (ENNReal.ofReal p) σ := (hH_mem k).norm
    have hpair := (integrable_mul_le_of_conj_ex hconj hH_abs h1_mem).2
    have h1_eLp : (eLpNorm (fun _ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦ (1 : ℝ))
        (ENNReal.ofReal q) σ).toReal = (σ univ).toReal ^ (1 / q) := by
      rw [eLpNorm_const (1 : ℝ) (ENNReal.ofReal_pos.mpr hq0).ne' (cvol_ne_zero n),
        eNorm_one, one_mul, ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_rpow]
    have hH_eLp : (eLpNorm (fun ζ ↦ |H k ζ|) (ENNReal.ofReal p) σ).toReal ≤
        max M 0 + (eLpNorm G (ENNReal.ofReal p) σ).toReal := by
      have hp1_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
      have htri : eLpNorm (fun ζ ↦ |H k ζ|) (ENNReal.ofReal p) σ ≤
          eLpNorm (F k) (ENNReal.ofReal p) σ + eLpNorm G (ENNReal.ofReal p) σ := by
        have hnorm_eq : eLpNorm (fun ζ ↦ |H k ζ|) (ENNReal.ofReal p) σ =
            eLpNorm (F k - G) (ENNReal.ofReal p) σ :=
          eLpNorm_congr_norm_ae hH_abs.aestronglyMeasurable (hH_mem k).aestronglyMeasurable
            (.of_forall fun ζ ↦ by simp [H])
        rw [hnorm_eq]
        simpa [sub_eq_add_neg, eLpNorm_neg] using
          eLpNorm_add_le (f := F k) (g := -G) (p := ENNReal.ofReal p) (μ := σ) hp1_enn
      have htr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨(hF_mem k).eLpNorm_lt_top.ne, hG_mem.eLpNorm_lt_top.ne⟩) htri
      rw [ENNReal.toReal_add (hF_mem k).eLpNorm_lt_top.ne hG_mem.eLpNorm_lt_top.ne] at htr
      exact htr.trans (by gcongr; exact (hF_bd k).trans (le_max_left _ _))
    simp only [mul_one, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hpair
    rw [h1_eLp] at hpair
    have hstep := hpair.trans
      (mul_le_mul_of_nonneg_right hH_eLp (Real.rpow_nonneg ENNReal.toReal_nonneg _))
    dsimp only [B]; linarith
  obtain ⟨B, hB_pos, hB⟩ := hH_L1_bd
  have hnear_lim : Tendsto (fun m : ℕ ↦
      ∫ ζ, sphericalRieszNear n γ (1 / ((m : ℝ) + 1)) (northPoleEx n) ζ ∂σ) atTop (𝓝 0) :=
    tendsto_integral_sphericalRieszNear hγ_pos hγ_lt
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp hnear_lim) (ε / (2 * B)) (div_pos hε (by positivity))
  let δ : ℝ := 1 / ((m : ℝ) + 1)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hnear_val :
      ∫ ζ, sphericalRieszNear n γ δ (northPoleEx n) ζ ∂σ < ε / (2 * B) := by
    have hm' := hm m le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg
      (integral_nonneg fun ζ ↦ sphericalRieszNear_nonneg n γ δ (northPoleEx n) ζ)] at hm'
  let farTerm (k : ℕ) (ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) : ℝ :=
    |∫ ζ', sphericalRieszFar n γ δ ζ ζ' * H k ζ' ∂σ|
  have hfar_prod_int : ∀ k, Integrable (fun p :
      Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ×
        Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦
      sphericalRieszFar n γ δ p.1 p.2 * H k p.2) (σ.prod σ) := fun k ↦ by
    have hH_int : Integrable (H k) σ := (hH_mem k).integrable
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le)
    have hprod_H : Integrable (fun p :
        Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ×
          Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦ H k p.2) (σ.prod σ) :=
      ((integrable_const (1 : ℝ)).mul_prod hH_int).congr (.of_forall fun _ ↦ one_mul _)
    exact (hprod_H.norm.const_mul (δ ^ (-(d / 2)))).mono'
      ((measurable_sphericalRieszFar n γ δ).aestronglyMeasurable.mul
        (hH_mem k).aestronglyMeasurable.comp_snd)
      (.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_sphericalRieszFar_le hd0 hδ_pos p.1 p.2)
          (abs_nonneg _))
  have hfar_lim : Tendsto (fun k ↦ ∫ ζ, farTerm k ζ ∂σ) atTop (𝓝 0) := by
    rw [← integral_zero (Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) ℝ (μ := σ)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ δ ^ (-(d / 2)) * B)
      (fun k ↦ continuous_abs.comp_aestronglyMeasurable
        (hfar_prod_int k).integral_prod_left.aestronglyMeasurable)
      (integrable_const _) (fun k ↦ .of_forall fun ζ ↦ ?_) (.of_forall fun ζ ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      have hH_int : Integrable (fun ζ' ↦ |H k ζ'|) σ :=
        ((hH_mem k).integrable
          (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le)).abs
      calc |∫ ζ', sphericalRieszFar n γ δ ζ ζ' * H k ζ' ∂σ|
          ≤ ∫ ζ', |sphericalRieszFar n γ δ ζ ζ' * H k ζ'| ∂σ := abs_integral_le_integral_abs
        _ ≤ ∫ ζ', δ ^ (-(d / 2)) * |H k ζ'| ∂σ :=
            integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
              (hH_int.const_mul _) (.of_forall fun ζ' ↦ by
                dsimp only []; rw [abs_mul]
                exact mul_le_mul_of_nonneg_right (abs_sphericalRieszFar_le hd0 hδ_pos ζ ζ')
                  (abs_nonneg _))
        _ = δ ^ (-(d / 2)) * ∫ ζ', |H k ζ'| ∂σ := integral_const_mul _ _
        _ ≤ δ ^ (-(d / 2)) * B := mul_le_mul_of_nonneg_left (hB k) (Real.rpow_nonneg hδ_pos.le _)
    · have hh_mem : MemLp (fun ζ' ↦ sphericalRieszFar n γ δ ζ ζ') (ENNReal.ofReal q) σ :=
        MemLp.of_bound (((measurable_sphericalRieszFar n γ δ).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable) (δ ^ (-(d / 2)))
          (.of_forall fun ζ' ↦ by
            rw [Real.norm_eq_abs]; exact abs_sphericalRieszFar_le hd0 hδ_pos ζ ζ')
      have hsub : (fun k ↦ ∫ ζ', sphericalRieszFar n γ δ ζ ζ' * H k ζ' ∂σ) =
          fun k ↦ (∫ ζ', sphericalRieszFar n γ δ ζ ζ' * F k ζ' ∂σ) -
            ∫ ζ', sphericalRieszFar n γ δ ζ ζ' * G ζ' ∂σ :=
        funext fun k ↦ by
          rw [← integral_sub (integrable_mul_le_of_conj_ex hconj.symm hh_mem (hF_mem k)).1
            (integrable_mul_le_of_conj_ex hconj.symm hh_mem hG_mem).1]
          exact integral_congr_ae (.of_forall fun ζ' ↦ by dsimp only [H]; ring)
      have hlim : Tendsto (fun k ↦ (∫ ζ', sphericalRieszFar n γ δ ζ ζ' * F k ζ' ∂σ) -
          ∫ ζ', sphericalRieszFar n γ δ ζ ζ' * G ζ' ∂σ) atTop (𝓝 0) := by
        have h := (hweak (fun ζ' ↦ sphericalRieszFar n γ δ ζ ζ') hh_mem).sub_const
          (∫ ζ', sphericalRieszFar n γ δ ζ ζ' * G ζ' ∂σ)
        rwa [sub_self] at h
      have hfar_eq : (fun k ↦ farTerm k ζ) = fun k ↦
          |(∫ ζ', sphericalRieszFar n γ δ ζ ζ' * F k ζ' ∂σ) -
            ∫ ζ', sphericalRieszFar n γ δ ζ ζ' * G ζ' ∂σ| :=
        funext fun k ↦ congrArg abs (congrFun hsub k)
      rw [hfar_eq]
      simpa only [abs_zero] using hlim.abs
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hfar_lim) (ε / 2) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  have hOp_int : Integrable (fun ζ ↦ |sphericalRieszOp n d (F k) ζ - sphericalRieszOp n d G ζ|) σ :=
    (((memLp_sphericalRieszOp hd0 hdQ (hF_mem k)).sub
      (memLp_sphericalRieszOp hd0 hdQ hG_mem)).integrable (by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith [hconj.symm.lt]))).abs
  have hsplit_ae : ∀ᵐ ζ ∂σ,
      |sphericalRieszOp n d (F k) ζ - sphericalRieszOp n d G ζ| ≤
        (∫ ζ', sphericalRieszNear n γ δ ζ ζ' * |H k ζ'| ∂σ) + farTerm k ζ := by
    filter_upwards [ae_integrable_sphericalRieszKernel_mul hd0 hdQ (hF_mem k),
      ae_integrable_sphericalRieszKernel_mul hd0 hdQ hG_mem] with ζ hFkζ hGζ
    have hHζ : Integrable (fun ζ' ↦ MvPolynomial.sphericalRieszKernel n γ ζ ζ' * H k ζ') σ :=
      (hFkζ.sub hGζ).congr (.of_forall fun ζ' ↦ by dsimp only [Pi.sub_apply, H, γ, Q]; ring)
    have hnear_ζ : Integrable (fun ζ' ↦ sphericalRieszNear n γ δ ζ ζ' * H k ζ') σ :=
      hHζ.norm.mono' (((measurable_sphericalRieszNear n γ δ).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
        (hH_mem k).aestronglyMeasurable) (.of_forall fun ζ' ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sphericalRieszNear_nonneg n γ δ ζ ζ'),
            Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (MvPolynomial.sphericalRieszKernel_nonneg _ _ _ _)]
          exact mul_le_mul_of_nonneg_right (sphericalRieszNear_le_kernel n γ δ ζ ζ') (abs_nonneg _))
    have hfar_ζ : Integrable (fun ζ' ↦ sphericalRieszFar n γ δ ζ ζ' * H k ζ') σ :=
      hHζ.norm.mono' (((measurable_sphericalRieszFar n γ δ).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
        (hH_mem k).aestronglyMeasurable) (.of_forall fun ζ' ↦ by
          dsimp only [sphericalRieszFar]; split_ifs
          · rfl
          · rw [zero_mul, norm_zero]; exact norm_nonneg _)
    have hK_add (ζ' : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
        MvPolynomial.sphericalRieszKernel n γ ζ ζ' * H k ζ' =
          sphericalRieszNear n γ δ ζ ζ' * H k ζ' + sphericalRieszFar n γ δ ζ ζ' * H k ζ' := by
      dsimp only [sphericalRieszNear, sphericalRieszFar]
      split_ifs with hlt hle hle
      · exact absurd hle (not_le.mpr hlt)
      · rw [zero_mul, add_zero]
      · rw [zero_mul, zero_add]
      · exact absurd (not_lt.mp hlt) hle
    have hdiff : sphericalRieszOp n d (F k) ζ - sphericalRieszOp n d G ζ =
        (∫ ζ', sphericalRieszNear n γ δ ζ ζ' * H k ζ' ∂σ) +
          ∫ ζ', sphericalRieszFar n γ δ ζ ζ' * H k ζ' ∂σ := by
      rw [sphericalRieszOp_def, sphericalRieszOp_def, ← integral_sub hFkζ hGζ,
        integral_congr_ae (.of_forall fun ζ' ↦ by
          have : MvPolynomial.sphericalRieszKernel n γ ζ ζ' * F k ζ' -
              MvPolynomial.sphericalRieszKernel n γ ζ ζ' * G ζ' =
              MvPolynomial.sphericalRieszKernel n γ ζ ζ' * H k ζ' := by dsimp only [H]; ring
          rw [this, hK_add ζ']), integral_add hnear_ζ hfar_ζ]
    rw [hdiff]
    calc |(∫ ζ', sphericalRieszNear n γ δ ζ ζ' * H k ζ' ∂σ) +
            ∫ ζ', sphericalRieszFar n γ δ ζ ζ' * H k ζ' ∂σ|
        ≤ |∫ ζ', sphericalRieszNear n γ δ ζ ζ' * H k ζ' ∂σ| + farTerm k ζ := abs_add_le _ _
      _ ≤ (∫ ζ', |sphericalRieszNear n γ δ ζ ζ' * H k ζ'| ∂σ) + farTerm k ζ :=
          add_le_add abs_integral_le_integral_abs le_rfl
      _ = (∫ ζ', sphericalRieszNear n γ δ ζ ζ' * |H k ζ'| ∂σ) + farTerm k ζ := by
          congr 1; refine integral_congr_ae (.of_forall fun ζ' ↦ ?_)
          dsimp only []
          rw [abs_mul, abs_of_nonneg (sphericalRieszNear_nonneg n γ δ ζ ζ')]
  have hnear_prod_int := integrable_sphericalRieszNear_mul_abs_prod (δ := δ) hd0 hdQ (hH_mem k)
  have hton := integral_sphericalRieszNear_mul_abs_eq (δ := δ) hd0 hdQ (hH_mem k)
  have hnear_bound : ∫ ζ, (∫ ζ', sphericalRieszNear n γ δ ζ ζ' * |H k ζ'| ∂σ) ∂σ < ε / 2 := by
    rw [hton]
    calc (∫ ζ, sphericalRieszNear n γ δ (northPoleEx n) ζ ∂σ) * ∫ ζ', |H k ζ'| ∂σ
        ≤ (∫ ζ, sphericalRieszNear n γ δ (northPoleEx n) ζ ∂σ) * B :=
          mul_le_mul_of_nonneg_left (hB k)
            (integral_nonneg fun ζ ↦ sphericalRieszNear_nonneg n γ δ (northPoleEx n) ζ)
      _ < (ε / (2 * B)) * B := mul_lt_mul_of_pos_right hnear_val hB_pos
      _ = ε / 2 := by field_simp [hB_pos.ne']
  have hfar_bd : ∫ ζ, farTerm k ζ ∂σ < ε / 2 := by
    have := hN k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at this
  have hfar_int : Integrable (farTerm k) σ := (hfar_prod_int k).integral_prod_left.abs
  calc ∫ ζ, |sphericalRieszOp n d (F k) ζ - sphericalRieszOp n d G ζ| ∂σ
      ≤ ∫ ζ, ((∫ ζ', sphericalRieszNear n γ δ ζ ζ' * |H k ζ'| ∂σ) + farTerm k ζ) ∂σ :=
        integral_mono_ae hOp_int (hnear_prod_int.integral_prod_left.add hfar_int) hsplit_ae
    _ = (∫ ζ, (∫ ζ', sphericalRieszNear n γ δ ζ ζ' * |H k ζ'| ∂σ) ∂σ) + ∫ ζ, farTerm k ζ ∂σ :=
        integral_add hnear_prod_int.integral_prod_left hfar_int
    _ < ε / 2 + ε / 2 := add_lt_add hnear_bound hfar_bd
    _ = ε := add_halves ε

end SphericalRieszOperator

/-! ### Section 2: Dualizing Sequence and Existence of a Spherical Riesz Maximizer -/

section MaximizerExistence

/-- **Existence of a nonnegative spherical Riesz maximizer** (Frank–Lieb 2012, Proposition 3.1;
Lieb 1983): for every $n \in \mathbb{N}$ and $0 < d < Q_n = 2n + 2$, there exists a nonnegative
unit-norm function $F \in L^{p_{n, d}}(S^{2n + 1}; \mathbb{R})$ with $I_{n, d}(F, F) > 0$ that
maximizes the spherical Riesz quadratic form over $L^{p_{n, d}}(S^{2n + 1}; \mathbb{R})$. -/
theorem exists_sphericalRiesz_maximizer {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ)) :
    ∃ F : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ℝ,
      (∀ ζ, 0 ≤ F ζ) ∧
      MemLp F (ENNReal.ofReal (CRHeisenberg.hlsExp n d))
        (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere ∧
      (eLpNorm F (ENNReal.ofReal (CRHeisenberg.hlsExp n d))
        (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere).toReal = 1 ∧
      0 < sphericalRieszPairing n d F F ∧
      ∀ G : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ℝ,
        MemLp G (ENNReal.ofReal (CRHeisenberg.hlsExp n d))
          (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere →
        sphericalRieszPairing n d G G ≤
          sphericalRieszPairing n d F F *
            (eLpNorm G (ENNReal.ofReal (CRHeisenberg.hlsExp n d))
              (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere).toReal ^ 2 := by
  let σ : Measure (Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :=
    (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere
  obtain ⟨hQ, _, hp1, hp2, hq2, hconj, _, _⟩ := hlsExp_params_ex hd0 hdQ
  let Q : ℝ := (CRHeisenberg.homogDim n : ℝ)
  let p : ℝ := CRHeisenberg.hlsExp n d
  let q : ℝ := 2 * Q / d
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := hconj.symm.pos
  have hq1 : 1 < q := hconj.symm.lt
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq1
  -- Step 1: Supremum `S_star` with `0 < S_star < ∞` and homogeneity bound
  let vals : Set ℝ := {v | ∃ F : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ℝ,
    MemLp F (ENNReal.ofReal p) σ ∧ (eLpNorm F (ENNReal.ofReal p) σ).toReal = 1 ∧
    v = sphericalRieszPairing n d F F}
  have hbdd : BddAbove vals := by
    obtain ⟨C, _, hC⟩ := exists_abs_sphericalRieszPairing_le (n := n) hd0 hdQ
    refine ⟨C, ?_⟩
    rintro v ⟨F, hF, hFn, rfl⟩
    calc sphericalRieszPairing n d F F ≤ |sphericalRieszPairing n d F F| := le_abs_self _
      _ ≤ C * (eLpNorm F (ENNReal.ofReal p) σ).toReal * (eLpNorm F (ENNReal.ofReal p) σ).toReal :=
          hC F F hF hF
      _ = C := by rw [hFn, mul_one, mul_one]
  have hvol_pos : 0 < (σ univ).toReal :=
    ENNReal.toReal_pos (cvol_univ_pos n).ne' (measure_ne_top σ univ)
  let c0 : ℝ := (σ univ).toReal ^ (-(1 / p))
  have hc0_pos : 0 < c0 := Real.rpow_pos_of_pos hvol_pos _
  have hconst_mem :
      MemLp (fun _ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦ c0)
        (ENNReal.ofReal p) σ := memLp_const c0
  have hconst_norm :
      (eLpNorm (fun _ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦ c0)
        (ENNReal.ofReal p) σ).toReal = 1 := by
    rw [eLpNorm_const c0 (ENNReal.ofReal_pos.mpr hp0).ne' (cvol_ne_zero n),
      Real.eNorm_of_nonneg hc0_pos.le, ENNReal.toReal_ofReal hp0.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0_pos.le, ← ENNReal.toReal_rpow]
    dsimp only [c0]
    rw [← Real.rpow_add hvol_pos, neg_add_cancel, Real.rpow_zero]
  have hconst_pair_pos : 0 < sphericalRieszPairing n d (fun _ ↦ c0) (fun _ ↦ c0) := by
    refine lt_of_le_of_ne (sphericalRieszPairing_nonneg hd0 hdQ hconst_mem) ?_
    intro h0
    have hae := (sphericalRieszPairing_eq_zero_iff hd0 hdQ hconst_mem).mp h0.symm
    have hzero : ∫ _ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1, c0 ∂σ = 0 := by
      rw [integral_congr_ae hae]; simp only [Pi.zero_apply, integral_zero]
    rw [integral_const, smul_eq_mul, measureReal_def] at hzero
    exact (mul_pos hvol_pos hc0_pos).ne' hzero
  have hne_vals : vals.Nonempty := ⟨_, fun _ ↦ c0, hconst_mem, hconst_norm, rfl⟩
  let S_star : ℝ := sSup vals
  have hS_pos : 0 < S_star :=
    hconst_pair_pos.trans_le (le_csSup hbdd ⟨_, hconst_mem, hconst_norm, rfl⟩)
  have hS_le : ∀ {F : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ℝ},
      MemLp F (ENNReal.ofReal p) σ →
      sphericalRieszPairing n d F F ≤ S_star * (eLpNorm F (ENNReal.ofReal p) σ).toReal ^ 2 := by
    intro F hF
    rcases (ENNReal.toReal_nonneg (a := eLpNorm F (ENNReal.ofReal p) σ)).eq_or_lt with h0 | hpos
    · have hF0 : F =ᵐ[σ] 0 := by
        have he0 : eLpNorm F (ENNReal.ofReal p) σ = 0 :=
          (ENNReal.toReal_eq_zero_iff _).mp h0.symm |>.resolve_right hF.eLpNorm_lt_top.ne
        exact (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp0).ne').mp he0
      have hpair0 : sphericalRieszPairing n d F F = 0 :=
        (sphericalRieszPairing_eq_zero_iff hd0 hdQ hF).mpr hF0
      rw [hpair0, ← h0]; norm_num
    · set a : ℝ := (eLpNorm F (ENNReal.ofReal p) σ).toReal
      let F0 : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ℝ := fun ζ ↦ a⁻¹ * F ζ
      have hF0_mem : MemLp F0 (ENNReal.ofReal p) σ := hF.const_mul a⁻¹
      have hF0_norm : (eLpNorm F0 (ENNReal.ofReal p) σ).toReal = 1 := by
        change (eLpNorm (a⁻¹ • F) (ENNReal.ofReal p) σ).toReal = 1
        rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.mpr hpos.le),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']
      have hle_S : sphericalRieszPairing n d F0 F0 ≤ S_star :=
        le_csSup hbdd ⟨F0, hF0_mem, hF0_norm, rfl⟩
      have hscale : sphericalRieszPairing n d F0 F0 = a⁻¹ ^ 2 * sphericalRieszPairing n d F F := by
        rw [sphericalRieszPairing_def, sphericalRieszPairing_def]
        have hinner (ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
            ∫ ζ', MvPolynomial.sphericalRieszKernel n (((CRHeisenberg.homogDim n : ℝ) - d) / 2)
                ζ ζ' * F0 ζ * F0 ζ' ∂σ =
              a⁻¹ ^ 2 * ∫ ζ', MvPolynomial.sphericalRieszKernel n
                (((CRHeisenberg.homogDim n : ℝ) - d) / 2) ζ ζ' * F ζ * F ζ' ∂σ := by
          rw [← integral_const_mul]
          refine integral_congr_ae (.of_forall fun ζ' ↦ ?_); dsimp only [F0]; ring
        change ∫ ζ, (∫ ζ', MvPolynomial.sphericalRieszKernel n
            (((CRHeisenberg.homogDim n : ℝ) - d) / 2) ζ ζ' * F0 ζ * F0 ζ' ∂σ) ∂σ =
          a⁻¹ ^ 2 * ∫ ζ, (∫ ζ', MvPolynomial.sphericalRieszKernel n
            (((CRHeisenberg.homogDim n : ℝ) - d) / 2) ζ ζ' * F ζ * F ζ' ∂σ) ∂σ
        simp_rw [hinner, integral_const_mul]
      rw [hscale] at hle_S
      have hmul := mul_le_mul_of_nonneg_left hle_S (sq_nonneg a)
      rwa [← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_pos hpos 2).ne', one_mul, mul_comm] at hmul
  -- Step 2: Nonnegative non-vanishing maximizing sequence
  have hex_seq : ∀ k : ℕ, ∃ F : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ℝ,
      (∀ ζ, 0 ≤ F ζ) ∧ MemLp F (ENNReal.ofReal p) σ ∧
      (eLpNorm F (ENNReal.ofReal p) σ).toReal = 1 ∧
      max (S_star / 2) (S_star - 1 / ((k : ℝ) + 1)) ≤ sphericalRieszPairing n d F F := by
    intro k
    have hlt : max (S_star / 2) (S_star - 1 / ((k : ℝ) + 1)) < S_star :=
      max_lt (by linarith) (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
    obtain ⟨v, ⟨F0, hF0_mem, hF0_norm, rfl⟩, hv⟩ := exists_lt_of_lt_csSup hne_vals hlt
    have hF0_abs : MemLp (fun ζ ↦ |F0 ζ|) (ENNReal.ofReal p) σ := hF0_mem.norm
    refine ⟨fun ζ ↦ |F0 ζ|, fun _ ↦ abs_nonneg _, hF0_abs, ?_, ?_⟩
    · have heq : eLpNorm (fun ζ ↦ |F0 ζ|) (ENNReal.ofReal p) σ = eLpNorm F0 (ENNReal.ofReal p) σ :=
        eLpNorm_congr_norm_ae hF0_abs.aestronglyMeasurable hF0_mem.aestronglyMeasurable
          (.of_forall fun ζ ↦ by rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs])
      rw [heq, hF0_norm]
    · refine hv.le.trans ?_
      rw [sphericalRieszPairing_def, sphericalRieszPairing_def,
        ← integral_prod _ (integrable_sphericalRieszPairing_prod hd0 hdQ hF0_mem hF0_mem),
        ← integral_prod _ (integrable_sphericalRieszPairing_prod hd0 hdQ hF0_abs hF0_abs)]
      refine integral_mono (integrable_sphericalRieszPairing_prod hd0 hdQ hF0_mem hF0_mem)
        (integrable_sphericalRieszPairing_prod hd0 hdQ hF0_abs hF0_abs) fun z ↦ ?_
      have hK := MvPolynomial.sphericalRieszKernel_nonneg n
        (((CRHeisenberg.homogDim n : ℝ) - d) / 2) z.1 z.2
      calc MvPolynomial.sphericalRieszKernel n
              (((CRHeisenberg.homogDim n : ℝ) - d) / 2) z.1 z.2 * F0 z.1 * F0 z.2
          ≤ |MvPolynomial.sphericalRieszKernel n
              (((CRHeisenberg.homogDim n : ℝ) - d) / 2) z.1 z.2 * F0 z.1 * F0 z.2| :=
            le_abs_self _
        _ = MvPolynomial.sphericalRieszKernel n
              (((CRHeisenberg.homogDim n : ℝ) - d) / 2) z.1 z.2 * |F0 z.1| * |F0 z.2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hK]
  choose F_raw hFraw_nn hFraw_mem hFraw_norm hFraw_pair using hex_seq
  obtain ⟨ε1, hε1_pos, hrescale⟩ := exists_nonvanishing_rescale_sphere (n := n) hd0 hdQ
    (show 0 < S_star / 2 by linarith)
  have hex_nv : ∀ k : ℕ, ∃ F : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ℝ,
      (∀ ζ, 0 ≤ F ζ) ∧ MemLp F (ENNReal.ofReal p) σ ∧
      (eLpNorm F (ENNReal.ofReal p) σ).toReal = 1 ∧
      sphericalRieszPairing n d F F = sphericalRieszPairing n d (F_raw k) (F_raw k) ∧
      ε1 ≤ ∫ ζ, F ζ ∂σ := fun k ↦
    hrescale (F_raw k) (hFraw_nn k) (hFraw_mem k) (hFraw_norm k)
      ((le_max_left _ _).trans (hFraw_pair k))
  choose F1 hF1_nn hF1_mem hF1_norm hF1_pair_eq hF1_int using hex_nv
  -- Step 3: Weakly convergent subsequence `F1 (φ1 k) ⇀ F_lim` with `∫ F_lim ≥ ε1 > 0`
  obtain ⟨φ1, F_lim, hφ1_mono, hFlim_nn, hFlim_mem, -, hF1_weak⟩ :=
    exists_subseq_weak_tendsto_of_nonneg_eLpNorm_le
      (X := Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (σ := σ) hconj zero_le_one
      hF1_nn hF1_mem (fun k ↦ (hF1_norm k).le)
  have hFlim_int_pos : 0 < ∫ ζ, F_lim ζ ∂σ := by
    have h1_mem : MemLp (fun _ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦ (1 : ℝ))
        (ENNReal.ofReal q) σ := memLp_const 1
    have hlim := hF1_weak (fun _ ↦ 1) h1_mem
    simp only [one_mul] at hlim
    exact hε1_pos.trans_le (ge_of_tendsto hlim (.of_forall fun k ↦ hF1_int (φ1 k)))
  -- Step 4: Compactness of `sphericalRieszOp`: `u_k → u_lim` a.e.
  have hL1_lim : Tendsto (fun k ↦ ∫ ζ, |sphericalRieszOp n d (F1 (φ1 k)) ζ -
      sphericalRieszOp n d F_lim ζ| ∂σ) atTop (𝓝 0) :=
    tendsto_integral_abs_sphericalRieszOp_sub hd0 hdQ (fun k ↦ hF1_mem (φ1 k))
      (fun k ↦ (hF1_norm (φ1 k)).le) hFlim_mem hF1_weak
  have heLp1_lim : Tendsto (fun k ↦ eLpNorm (sphericalRieszOp n d (F1 (φ1 k)) -
      sphericalRieszOp n d F_lim) 1 σ) atTop (𝓝 0) := by
    have heq : (fun k ↦ eLpNorm (sphericalRieszOp n d (F1 (φ1 k)) -
        sphericalRieszOp n d F_lim) 1 σ) =
        fun k ↦ ENNReal.ofReal (∫ ζ, |sphericalRieszOp n d (F1 (φ1 k)) ζ -
          sphericalRieszOp n d F_lim ζ| ∂σ) := funext fun k ↦ by
      have hm := (memLp_sphericalRieszOp hd0 hdQ (hF1_mem (φ1 k))).sub
        (memLp_sphericalRieszOp hd0 hdQ hFlim_mem)
      have hint : Integrable (fun ζ ↦ |sphericalRieszOp n d (F1 (φ1 k)) ζ -
          sphericalRieszOp n d F_lim ζ|) σ :=
        (hm.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1.le)).abs
      rw [eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable,
        ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ abs_nonneg _)]
      exact lintegral_congr fun ζ ↦ by rw [Pi.sub_apply, Real.eNorm_eq_ofReal_abs]
    rw [heq]
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hL1_lim
  obtain ⟨φ2, hφ2_mono, hu_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero heLp1_lim).exists_seq_tendsto_ae
  let Fseq : ℕ → Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ℝ :=
    fun k ↦ F1 (φ1 (φ2 k))
  let u : ℕ → Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ℝ :=
    fun k ↦ sphericalRieszOp n d (Fseq k)
  let u_lim : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ℝ :=
    sphericalRieszOp n d F_lim
  have hFseq_nn : ∀ k ζ, 0 ≤ Fseq k ζ := fun k ζ ↦ hF1_nn _ ζ
  have hFseq_mem : ∀ k, MemLp (Fseq k) (ENNReal.ofReal p) σ := fun k ↦ hF1_mem _
  have hFseq_norm : ∀ k, (eLpNorm (Fseq k) (ENNReal.ofReal p) σ).toReal = 1 := fun k ↦ hF1_norm _
  have hFseq_pair_lim : Tendsto (fun k ↦ sphericalRieszPairing n d (Fseq k) (Fseq k))
      atTop (𝓝 S_star) := by
    have hlow : Tendsto (fun k : ℕ ↦ S_star - 1 / (((φ1 (φ2 k) : ℕ) : ℝ) + 1))
        atTop (𝓝 S_star) := by
      have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (((φ1 (φ2 k) : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp (hφ1_mono.comp hφ2_mono).tendsto_atTop).atTop_add
            tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun k ↦ ?_) (fun k ↦ ?_)
    · dsimp only [Fseq]; rw [hF1_pair_eq]; exact (le_max_right _ _).trans (hFraw_pair _)
    · have := hS_le (hFseq_mem k); rwa [hFseq_norm k, one_pow, mul_one] at this
  have hFseq_pair_ge : ∀ k, S_star / 2 ≤ sphericalRieszPairing n d (Fseq k) (Fseq k) := fun k ↦ by
    dsimp only [Fseq]; rw [hF1_pair_eq]; exact (le_max_left _ _).trans (hFraw_pair _)
  -- Step 5: Dualizing sequence `Gseq k := (u k / N k) ^ (q - 1)`
  let N : ℕ → ℝ := fun k ↦ (eLpNorm (u k) (ENNReal.ofReal q) σ).toReal
  have hu_mem : ∀ k, MemLp (u k) (ENNReal.ofReal q) σ := fun k ↦
    memLp_sphericalRieszOp hd0 hdQ (hFseq_mem k)
  have hu_nn : ∀ k ζ, 0 ≤ u k ζ := fun k ζ ↦ sphericalRieszOp_nonneg (hFseq_nn k) ζ
  have hN_ge_pair : ∀ k, sphericalRieszPairing n d (Fseq k) (Fseq k) ≤ N k := fun k ↦ by
    rw [← integral_mul_sphericalRieszOp_eq hd0 hdQ]
    have hbd := (integrable_mul_le_of_conj_ex hconj (hFseq_mem k) (hu_mem k)).2
    rw [hFseq_norm k, one_mul] at hbd
    exact (le_abs_self _).trans hbd
  have hN_pos : ∀ k, 0 < N k := fun k ↦ (by linarith : 0 < S_star / 2).trans_le
    ((hFseq_pair_ge k).trans (hN_ge_pair k))
  let Gseq : ℕ → Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ℝ :=
    fun k ζ ↦ (u k ζ / N k) ^ (q - 1)
  have hGseq_nn : ∀ k ζ, 0 ≤ Gseq k ζ := fun k ζ ↦
    Real.rpow_nonneg (div_nonneg (hu_nn k ζ) (hN_pos k).le) _
  have hGseq_eLp : ∀ k, MemLp (Gseq k) (ENNReal.ofReal p) σ ∧
      (eLpNorm (Gseq k) (ENNReal.ofReal p) σ).toReal = 1 := by
    intro k
    have hmeas : AEStronglyMeasurable (Gseq k) σ := by
      have hdiv : AEStronglyMeasurable (fun ζ ↦ u k ζ / N k) σ := by
        simpa only [div_eq_mul_inv] using (hu_mem k).aestronglyMeasurable.mul_const (N k)⁻¹
      exact (Real.continuous_rpow_const hq1_pos.le).comp_aestronglyMeasurable hdiv
    have hlin : ∫⁻ ζ, ‖Gseq k ζ‖ₑ ^ p ∂σ = 1 := by
      have hpt (ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
          ‖Gseq k ζ‖ₑ ^ p = ENNReal.ofReal ((N k) ^ (-q)) * ‖u k ζ‖ₑ ^ q := by
        rw [Real.eNorm_of_nonneg (hGseq_nn k ζ), Real.eNorm_of_nonneg (hu_nn k ζ),
          ENNReal.ofReal_rpow_of_nonneg (hGseq_nn k ζ) hp0.le,
          ENNReal.ofReal_rpow_of_nonneg (hu_nn k ζ) hq0.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (hN_pos k).le _)]
        congr 1; dsimp only [Gseq]
        rw [← Real.rpow_mul (div_nonneg (hu_nn k ζ) (hN_pos k).le),
          hconj.symm.sub_one_mul_conj, Real.div_rpow (hu_nn k ζ) (hN_pos k).le,
          Real.rpow_neg (hN_pos k).le, div_eq_inv_mul]
      simp_rw [hpt]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hu_lin : ∫⁻ ζ, ‖u k ζ‖ₑ ^ q ∂σ = ENNReal.ofReal ((N k) ^ q) := by
        have h := integral_abs_rpow_eq_eLpNorm_rpow hq0 (hu_mem k)
        have hu_int : Integrable (fun ζ ↦ |u k ζ| ^ q) σ :=
          ((hu_mem k).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne'
            ENNReal.ofReal_ne_top).congr (.of_forall fun ζ ↦ by
              simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le])
        rw [← h, ofReal_integral_eq_lintegral_ofReal hu_int
          (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)]
        exact lintegral_congr fun ζ ↦ by
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
      rw [hu_lin, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hN_pos k).le _),
        ← Real.rpow_add (hN_pos k), neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    have heLp : eLpNorm (Gseq k) (ENNReal.ofReal p) σ = 1 := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hp0.le, hlin, ENNReal.one_rpow]
    exact ⟨memLp_iff.mpr (by rw [heLp]; exact ENNReal.one_lt_top), by rw [heLp]; simp⟩
  have hGseq_mem : ∀ k, MemLp (Gseq k) (ENNReal.ofReal p) σ := fun k ↦ (hGseq_eLp k).1
  have hGseq_norm : ∀ k, (eLpNorm (Gseq k) (ENNReal.ofReal p) σ).toReal = 1 := fun k ↦
    (hGseq_eLp k).2
  have hpair_GF : ∀ k, sphericalRieszPairing n d (Gseq k) (Fseq k) = N k := by
    intro k
    rw [← integral_mul_sphericalRieszOp_eq hd0 hdQ]
    have hpt (ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
        Gseq k ζ * u k ζ = (N k) ^ (-(q - 1)) * |u k ζ| ^ q := by
      dsimp only [Gseq]
      rw [Real.div_rpow (hu_nn k ζ) (hN_pos k).le, abs_of_nonneg (hu_nn k ζ),
        div_eq_inv_mul, mul_assoc, ← Real.rpow_neg (hN_pos k).le]
      congr 1
      rcases (hu_nn k ζ).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow hq0.ne', mul_zero]
      · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
    have hrew : ∫ ζ, Gseq k ζ * u k ζ ∂σ = (N k) ^ (-(q - 1)) * ∫ ζ, |u k ζ| ^ q ∂σ := by
      simp_rw [hpt]; exact integral_const_mul _ _
    rw [hrew, integral_abs_rpow_eq_eLpNorm_rpow hq0 (hu_mem k), ← Real.rpow_add (hN_pos k),
      show -(q - 1) + q = 1 by ring, Real.rpow_one]
  have hN_le_S : ∀ k, N k ≤ S_star := fun k ↦ by
    rw [← hpair_GF k]
    have hcs := sphericalRieszPairing_cauchySchwarz hd0 hdQ (hGseq_mem k) (hFseq_mem k)
    have h1 : sphericalRieszPairing n d (Gseq k) (Gseq k) ≤ S_star := by
      have := hS_le (hGseq_mem k); rwa [hGseq_norm k, one_pow, mul_one] at this
    have h2 : sphericalRieszPairing n d (Fseq k) (Fseq k) ≤ S_star := by
      have := hS_le (hFseq_mem k); rwa [hFseq_norm k, one_pow, mul_one] at this
    calc sphericalRieszPairing n d (Gseq k) (Fseq k)
        ≤ |sphericalRieszPairing n d (Gseq k) (Fseq k)| := le_abs_self _
      _ ≤ √(sphericalRieszPairing n d (Gseq k) (Gseq k)) *
            √(sphericalRieszPairing n d (Fseq k) (Fseq k)) := hcs
      _ ≤ √S_star * √S_star := mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = S_star := Real.mul_self_sqrt hS_pos.le
  have hN_lim : Tendsto N atTop (𝓝 S_star) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hFseq_pair_lim tendsto_const_nhds hN_ge_pair hN_le_S
  have hGseq_pair_lim : Tendsto (fun k ↦ sphericalRieszPairing n d (Gseq k) (Gseq k))
      atTop (𝓝 S_star) := by
    have hlow : ∀ k, (N k) ^ 2 / S_star ≤ sphericalRieszPairing n d (Gseq k) (Gseq k) := by
      intro k
      have hcs := sphericalRieszPairing_cauchySchwarz hd0 hdQ (hGseq_mem k) (hFseq_mem k)
      rw [hpair_GF k, abs_of_pos (hN_pos k)] at hcs
      have h2 : sphericalRieszPairing n d (Fseq k) (Fseq k) ≤ S_star := by
        have := hS_le (hFseq_mem k); rwa [hFseq_norm k, one_pow, mul_one] at this
      have h3 : N k ≤ √(sphericalRieszPairing n d (Gseq k) (Gseq k)) * √S_star :=
        hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _))
      have hsq : (N k) ^ 2 ≤ sphericalRieszPairing n d (Gseq k) (Gseq k) * S_star := by
        have hnn := sphericalRieszPairing_nonneg hd0 hdQ (hGseq_mem k)
        calc (N k) ^ 2 ≤ (√(sphericalRieszPairing n d (Gseq k) (Gseq k)) * √S_star) ^ 2 :=
              pow_le_pow_left₀ (hN_pos k).le h3 2
          _ = sphericalRieszPairing n d (Gseq k) (Gseq k) * S_star := by
              rw [mul_pow, Real.sq_sqrt hnn, Real.sq_sqrt hS_pos.le]
      exact (div_le_iff₀ hS_pos).mpr hsq
    have hlow_lim : Tendsto (fun k ↦ (N k) ^ 2 / S_star) atTop (𝓝 S_star) := by
      have h := (hN_lim.pow 2).div_const S_star
      rwa [sq, mul_div_cancel_right₀ _ hS_pos.ne'] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds hlow (fun k ↦ ?_)
    have := hS_le (hGseq_mem k); rwa [hGseq_norm k, one_pow, mul_one] at this
  -- Step 6: Pointwise a.e. limit `G := (u_lim / S_star) ^ (q - 1)` and weak limit identification
  let G : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ℝ :=
    fun ζ ↦ (u_lim ζ / S_star) ^ (q - 1)
  have hG_nn : ∀ ζ, 0 ≤ G ζ := fun ζ ↦
    Real.rpow_nonneg (div_nonneg (sphericalRieszOp_nonneg hFlim_nn ζ) hS_pos.le) _
  have hG_ae : ∀ᵐ ζ ∂σ, Tendsto (fun k ↦ Gseq k ζ) atTop (𝓝 (G ζ)) := by
    filter_upwards [hu_ae] with ζ hζ
    have hdiv : Tendsto (fun k ↦ u k ζ / N k) atTop (𝓝 (u_lim ζ / S_star)) :=
      hζ.div hN_lim hS_pos.ne'
    exact ((Real.continuous_rpow_const hq1_pos.le).continuousAt.tendsto).comp hdiv
  have hG_pos_ae : ∀ᵐ ζ ∂σ, 0 < G ζ := by
    filter_upwards [ae_sphericalRieszOp_pos hd0 hdQ hFlim_nn hFlim_mem hFlim_int_pos] with ζ hζ
    exact Real.rpow_pos_of_pos (div_pos hζ hS_pos) _
  obtain ⟨φ3, G', hφ3_mono, -, hG'_mem, hG'_bd, hG_weak'⟩ :=
    exists_subseq_weak_tendsto_of_nonneg_eLpNorm_le
      (X := Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (σ := σ) hconj zero_le_one
      hGseq_nn hGseq_mem (fun k ↦ (hGseq_norm k).le)
  have hG_mem : MemLp G (ENNReal.ofReal p) σ := by
    have hmeas : AEStronglyMeasurable G σ :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hGseq_mem k).aestronglyMeasurable) hG_ae
    have hlin : ∫⁻ ζ, ‖G ζ‖ₑ ^ p ∂σ ≤ 1 := by
      have hfatou := lintegral_liminf_le' (u := atTop) (f := fun k ζ ↦ ‖Gseq k ζ‖ₑ ^ p)
        (fun k ↦ ((hGseq_mem k).aestronglyMeasurable.eNorm.pow_const p))
      have hpt : (fun ζ ↦ ‖G ζ‖ₑ ^ p) =ᵐ[σ]
          fun ζ ↦ liminf (fun k ↦ ‖Gseq k ζ‖ₑ ^ p) atTop := by
        filter_upwards [hG_ae] with ζ hζ
        have ht : Tendsto (fun k ↦ ‖Gseq k ζ‖ₑ ^ p) atTop (𝓝 (‖G ζ‖ₑ ^ p)) :=
          ((ENNReal.continuous_rpow_const.tendsto _).comp
            (continuous_eNorm.tendsto _)).comp hζ
        exact ht.liminf_eq.symm
      rw [lintegral_congr_ae hpt]
      refine hfatou.trans ?_
      have hconst1 : ∀ k, ∫⁻ ζ, ‖Gseq k ζ‖ₑ ^ p ∂σ = 1 := fun k ↦ by
        have h := integral_abs_rpow_eq_eLpNorm_rpow hp0 (hGseq_mem k)
        rw [hGseq_norm k, Real.one_rpow] at h
        have hint : Integrable (fun ζ ↦ |Gseq k ζ| ^ p) σ :=
          ((hGseq_mem k).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
            ENNReal.ofReal_ne_top).congr (.of_forall fun ζ ↦ by
              simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le])
        have hof := ofReal_integral_eq_lintegral_ofReal hint
          (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
        rw [h, ENNReal.ofReal_one] at hof
        rw [hof]; exact lintegral_congr fun ζ ↦ by
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
      simp [hconst1]
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hp0.le]
    exact (ENNReal.rpow_le_rpow hlin (by positivity)).trans_lt (by simp)
  have hG'_eq_G : G' =ᵐ[σ] G :=
    ae_eq_of_weak_tendsto_of_ae_tendsto hconj (fun k ↦ hGseq_mem (φ3 k)) hG_mem hG'_mem hG_weak'
      (by filter_upwards [hG_ae] with ζ hζ using hζ.comp hφ3_mono.tendsto_atTop)
  have hG_bd : (eLpNorm G (ENNReal.ofReal p) σ).toReal ≤ 1 := by
    rw [← eLpNorm_congr_ae hG'_eq_G]; exact hG'_bd
  have hG_weak : ∀ h : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ℝ,
      MemLp h (ENNReal.ofReal q) σ →
      Tendsto (fun k ↦ ∫ ζ, h ζ * Gseq (φ3 k) ζ ∂σ) atTop (𝓝 (∫ ζ, h ζ * G ζ ∂σ)) := by
    intro h hh
    have heq : ∫ ζ, h ζ * G' ζ ∂σ = ∫ ζ, h ζ * G ζ ∂σ :=
      integral_congr_ae (by filter_upwards [hG'_eq_G] with ζ hζ; rw [hζ])
    rw [← heq]; exact hG_weak' h hh
  -- Step 7: Brezis–Lieb missing-mass lemma + strict convexity of `t ↦ t^(2/p)` (`p < 2`)
  let t : ℝ := ∫ ζ, |G ζ| ^ p ∂σ
  have ht_eq : t = (eLpNorm G (ENNReal.ofReal p) σ).toReal ^ p :=
    integral_abs_rpow_eq_eLpNorm_rpow hp0 hG_mem
  have ht_pos : 0 < t := by
    refine lt_of_le_of_ne (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) ?_
    intro h0
    have hint : Integrable (fun ζ ↦ |G ζ| ^ p) σ :=
      (hG_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top).congr (.of_forall fun ζ ↦ by
          simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le])
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
      hint).mp h0.symm
    have hfalse : ∀ᵐ ζ ∂σ, False := by
      filter_upwards [hG_pos_ae, hae0] with ζ hpos hzero
      simp only [Pi.zero_apply] at hzero
      exact (Real.rpow_pos_of_pos (abs_pos.mpr hpos.ne') p).ne' hzero
    have huniv0 : σ univ = 0 := by
      have hset : {ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 | ¬False} = univ := by
        ext; simp
      rwa [ae_iff, hset] at hfalse
    exact (cvol_univ_pos n).ne' huniv0
  have ht_le1 : t ≤ 1 := by
    rw [ht_eq]
    calc (eLpNorm G (ENNReal.ofReal p) σ).toReal ^ p ≤ (1 : ℝ) ^ p :=
          Real.rpow_le_rpow ENNReal.toReal_nonneg hG_bd hp0.le
      _ = 1 := Real.one_rpow p
  have hBL := tendsto_integral_rpow_sub_of_ae_tendsto hp1 hp2.le (fun k ↦ hGseq_mem (φ3 k))
    (fun k ↦ (hGseq_norm (φ3 k)).le) hG_mem
    (by filter_upwards [hG_ae] with ζ hζ using hζ.comp hφ3_mono.tendsto_atTop)
  have hdiff_pow_lim :
      Tendsto (fun k ↦ (eLpNorm (Gseq (φ3 k) - G) (ENNReal.ofReal p) σ).toReal ^ 2)
        atTop (𝓝 ((1 - t) ^ (2 / p))) := by
    have hdiff_int_lim : Tendsto (fun k ↦ ∫ ζ, |Gseq (φ3 k) ζ - G ζ| ^ p ∂σ) atTop (𝓝 (1 - t)) := by
      have h1 : ∀ k, ∫ ζ, |Gseq (φ3 k) ζ| ^ p ∂σ = 1 := fun k ↦ by
        rw [integral_abs_rpow_eq_eLpNorm_rpow hp0 (hGseq_mem (φ3 k)), hGseq_norm (φ3 k),
          Real.one_rpow]
      have hBL' : Tendsto (fun k ↦ (∫ ζ, |Gseq (φ3 k) ζ| ^ p ∂σ) -
          ∫ ζ, |Gseq (φ3 k) ζ - G ζ| ^ p ∂σ) atTop (𝓝 t) := hBL
      simp_rw [h1] at hBL'
      have hsub := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hBL'
      simpa only [sub_sub_cancel] using hsub
    have heq : (fun k ↦ (eLpNorm (Gseq (φ3 k) - G) (ENNReal.ofReal p) σ).toReal ^ 2) =
        fun k ↦ (∫ ζ, |Gseq (φ3 k) ζ - G ζ| ^ p ∂σ) ^ (2 / p) := funext fun k ↦ by
      change _ = (∫ ζ, |(Gseq (φ3 k) - G) ζ| ^ p ∂σ) ^ (2 / p)
      rw [integral_abs_rpow_eq_eLpNorm_rpow hp0 ((hGseq_mem (φ3 k)).sub hG_mem),
        ← Real.rpow_mul ENNReal.toReal_nonneg, mul_div_cancel₀ _ hp0.ne', Real.rpow_two]
    rw [heq]
    exact ((Real.continuous_rpow_const (by positivity)).continuousAt.tendsto).comp hdiff_int_lim
  have hcross_lim : Tendsto (fun k ↦ sphericalRieszPairing n d (Gseq (φ3 k)) G)
      atTop (𝓝 (sphericalRieszPairing n d G G)) := by
    have h1 : ∀ k, sphericalRieszPairing n d (Gseq (φ3 k)) G =
        ∫ ζ, sphericalRieszOp n d G ζ * Gseq (φ3 k) ζ ∂σ := fun k ↦ by
      rw [← integral_mul_sphericalRieszOp_eq hd0 hdQ]
      exact integral_congr_ae (.of_forall fun ζ ↦ mul_comm _ _)
    have h2 : sphericalRieszPairing n d G G = ∫ ζ, sphericalRieszOp n d G ζ * G ζ ∂σ := by
      rw [← integral_mul_sphericalRieszOp_eq hd0 hdQ]
      exact integral_congr_ae (.of_forall fun ζ ↦ mul_comm _ _)
    simp_rw [h1]; rw [h2]
    exact hG_weak (sphericalRieszOp n d G) (memLp_sphericalRieszOp hd0 hdQ hG_mem)
  have hmain_le : S_star ≤ sphericalRieszPairing n d G G + S_star * (1 - t) ^ (2 / p) := by
    have hstep : ∀ k, sphericalRieszPairing n d (Gseq (φ3 k)) (Gseq (φ3 k)) ≤
        S_star * (eLpNorm (Gseq (φ3 k) - G) (ENNReal.ofReal p) σ).toReal ^ 2 +
          2 * sphericalRieszPairing n d (Gseq (φ3 k)) G - sphericalRieszPairing n d G G := by
      intro k
      have hexp := sphericalRieszPairing_sub_smul_expand hd0 hdQ (hGseq_mem (φ3 k)) hG_mem 1
      simp only [one_mul, one_pow] at hexp
      have hdiff_le : sphericalRieszPairing n d (Gseq (φ3 k) - G) (Gseq (φ3 k) - G) ≤
          S_star * (eLpNorm (Gseq (φ3 k) - G) (ENNReal.ofReal p) σ).toReal ^ 2 :=
        hS_le ((hGseq_mem (φ3 k)).sub hG_mem)
      change sphericalRieszPairing n d (Gseq (φ3 k) - G) (Gseq (φ3 k) - G) = _ at hexp
      linarith
    have hrhs_lim : Tendsto (fun k ↦
        S_star * (eLpNorm (Gseq (φ3 k) - G) (ENNReal.ofReal p) σ).toReal ^ 2 +
          2 * sphericalRieszPairing n d (Gseq (φ3 k)) G - sphericalRieszPairing n d G G)
        atTop (𝓝 (sphericalRieszPairing n d G G + S_star * (1 - t) ^ (2 / p))) := by
      have h := ((hdiff_pow_lim.const_mul S_star).add (hcross_lim.const_mul 2)).sub_const
        (sphericalRieszPairing n d G G)
      convert h using 2; ring
    exact le_of_tendsto_of_tendsto (hGseq_pair_lim.comp hφ3_mono.tendsto_atTop) hrhs_lim
      (.of_forall hstep)
  have ht_eq1 : t = 1 := by
    by_contra hne
    have ht_lt1 : t < 1 := lt_of_le_of_ne ht_le1 hne
    have h2p : 1 < 2 / p := (one_lt_div hp0).mpr hp2
    have hG_pair_le : sphericalRieszPairing n d G G ≤ S_star * t ^ (2 / p) := by
      have h := hS_le hG_mem
      rwa [show (eLpNorm G (ENNReal.ofReal p) σ).toReal ^ 2 = t ^ (2 / p) by
        rw [ht_eq, ← Real.rpow_mul ENNReal.toReal_nonneg, mul_div_cancel₀ _ hp0.ne',
          Real.rpow_two]] at h
    have hsum_ge : 1 ≤ t ^ (2 / p) + (1 - t) ^ (2 / p) := by
      have h1 : S_star * 1 ≤ S_star * (t ^ (2 / p) + (1 - t) ^ (2 / p)) := by linarith
      exact le_of_mul_le_mul_left h1 hS_pos
    have hlt1 : t ^ (2 / p) < t := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt ht_pos ht_lt1 h2p
    have hlt2 : (1 - t) ^ (2 / p) < 1 - t := by
      simpa only [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_gt (sub_pos.mpr ht_lt1) (by linarith) h2p
    linarith
  have hG_norm : (eLpNorm G (ENNReal.ofReal p) σ).toReal = 1 := by
    have hpow : (eLpNorm G (ENNReal.ofReal p) σ).toReal ^ p = 1 := by rw [← ht_eq, ht_eq1]
    calc (eLpNorm G (ENNReal.ofReal p) σ).toReal
        = ((eLpNorm G (ENNReal.ofReal p) σ).toReal ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ = 1 := by rw [hpow, Real.one_rpow]
  have hG_pair_eq : sphericalRieszPairing n d G G = S_star := by
    have hge : S_star ≤ sphericalRieszPairing n d G G := by
      rw [ht_eq1, sub_self, Real.zero_rpow (by positivity), mul_zero, add_zero] at hmain_le
      exact hmain_le
    have hle : sphericalRieszPairing n d G G ≤ S_star := by
      have := hS_le hG_mem; rwa [hG_norm, one_pow, mul_one] at this
    exact le_antisymm hle hge
  refine ⟨G, hG_nn, hG_mem, hG_norm, hG_pair_eq ▸ hS_pos, fun H hH ↦ ?_⟩
  rw [hG_pair_eq]; exact hS_le hH

end MaximizerExistence

end PaperLib.SharpHLS
