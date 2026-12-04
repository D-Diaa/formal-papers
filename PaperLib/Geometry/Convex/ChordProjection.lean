module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Restricted Chord Projections and Determinant Volume Bounds

Coordinate-free theory of Zhang's restricted chord projection inequality and its iterated
$d$-chord determinant volume bound on finite-dimensional real inner product spaces and Euclidean
spaces.

Given a compact convex set $K$ in a finite-dimensional real inner product space $E$ of dimension
$d \ge 1$ and any chord $y = z_2 - z_1$ with $z_1, z_2 \in K$, Zhang's restricted chord
projection inequality bounds the $d$-dimensional Lebesgue volume of $K$ from below by
$\frac{1}{d} \lVert y \rVert \, \mathrm{vol}_{d-1}(P_y(K))$, where $P_y$ is the orthogonal
projection onto the hyperplane $\Pi_y = (\mathbb{R} y)^\perp$. Iterating this bound along $d$
chords yields the affine-invariant lower bound
$\mathrm{vol}_d(K) \ge
  \lvert \det_o(z_2^{(1)} - z_1^{(1)}, \dots, z_2^{(d)} - z_1^{(d)}) \rvert / d!$
for any orthonormal basis $o$ of $E$, and in particular the determinant bound in $\mathbb{R}^d$
and $\mathbb{R}^3$.

## Main declarations

- **Zhang's restricted chord projection inequality**:
  `Convex.zhang_chord_projection`, `Convex.zhang_chord_projection_of_nontrivial`,
  `Convex.zhang_chord_projection_starProjection`.
- **Iterated $d$-chord determinant volume bounds**:
  `Convex.chord_determinant_volume_of_finrank_eq`, `Convex.chord_determinant_volume`,
  `Convex.chord_determinant_volume_euclideanSpace`,
  `Convex.chord_determinant_volume_euclideanSpace_three`,
  `Convex.chord_determinant_volume_pi`, `Convex.chord_determinant_volume_pi_three`.
- **Positive and negative witnesses**:
  `Convex.zhang_chord_projection_unitInterval_eq`,
  `Convex.chord_determinant_volume_zero_dim_eq`,
  `Convex.chord_determinant_volume_unitCube_two`,
  `Convex.chord_determinant_volume_unitCube_three`,
  `Convex.not_zhang_chord_projection_two_point`,
  `Convex.not_chord_determinant_volume_two_point`,
  `Convex.not_zhang_chord_projection_unbounded_strip`.
-/

@[expose] public section

open Filter MeasureTheory Module Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Convex

/-! ### 1. Orthogonal line fibers and Zhang's restricted chord projection inequality -/

section ZhangChordProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma isCompact_lineSection {K : Set E} (hKc : IsCompact K) {e : E} (he : ‖e‖ = 1)
    (w : (ℝ ∙ e)ᗮ) : IsCompact {t : ℝ | (w : E) + t • e ∈ K} := by
  have hiso : Isometry (fun t : ℝ ↦ (w : E) + t • e) :=
    Isometry.of_dist_eq fun s t ↦ by
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, he, mul_one,
        Real.norm_eq_abs, Real.dist_eq]
  exact hiso.isClosedEmbedding.isCompact_preimage hKc

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma coe_orthogonalProjectionOnto_add_inner_smul {e : E} (he : ‖e‖ = 1) (x : E) :
    ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto x : E) + ⟪e, x⟫ • e = x := by
  have hmem : x - ⟪e, x⟫ • e ∈ (ℝ ∙ e)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one, sub_self]
  have horth : x - (x - ⟪e, x⟫ • e) ∈ (ℝ ∙ e)ᗮᗮ := by
    rw [sub_sub_cancel, Submodule.orthogonal_orthogonal]
    exact Submodule.mem_span_singleton.mpr ⟨⟪e, x⟫, rfl⟩
  have hstar := Submodule.eq_starProjection_of_mem_orthogonal hmem horth
  rw [Submodule.coe_orthogonalProjectionOnto_apply, hstar, sub_add_cancel]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma starProjection_congr {U V : Submodule ℝ E} [U.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] (h : U = V) (x : E) :
    U.starProjection x = V.starProjection x := by
  subst h; rfl

private lemma volume_real_orthogonalProjectionOnto_congr_span {K : Set E} {u v : E}
    (hspan : (ℝ ∙ u) = (ℝ ∙ v)) :
    volume.real (((ℝ ∙ u)ᗮ).orthogonalProjectionOnto '' K) =
      volume.real (((ℝ ∙ v)ᗮ).orthogonalProjectionOnto '' K) := by
  have horth : (ℝ ∙ u)ᗮ = (ℝ ∙ v)ᗮ := congrArg Submodule.orthogonal hspan
  let e : (ℝ ∙ u)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ := LinearIsometryEquiv.ofEq _ _ horth
  have hpre : e.symm.toMeasurableEquiv ⁻¹' (((ℝ ∙ u)ᗮ).orthogonalProjectionOnto '' K) =
      ((ℝ ∙ v)ᗮ).orthogonalProjectionOnto '' K := by
    ext y
    simp only [mem_preimage, mem_image, LinearIsometryEquiv.coe_toMeasurableEquiv]
    refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
    rw [Subtype.ext_iff, Subtype.ext_iff]
    simp only [e, LinearIsometryEquiv.ofEq_symm, LinearIsometryEquiv.coe_ofEq_apply,
      Submodule.coe_orthogonalProjectionOnto_apply, starProjection_congr horth x]
  rw [← hpre, measureReal_def, measureReal_def,
    e.symm.measurePreserving.measure_preimage_equiv (f := e.symm.toMeasurableEquiv)]

private lemma integral_one_sub_div_pow (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ t in (0 : ℝ)..r, (1 - t / r) ^ m = r / ((m : ℝ) + 1) := by
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  let F : ℝ → ℝ := fun t ↦ -(r / ((m : ℝ) + 1)) * (1 - t / r) ^ (m + 1)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) r, HasDerivAt F ((1 - t / r) ^ m) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - r⁻¹ * x) (-r⁻¹) t := by
      simpa using HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_const_mul r⁻¹)
    have h1' : HasDerivAt (fun x : ℝ ↦ 1 - x / r) (-r⁻¹) t := by
      simpa [div_eq_mul_inv, mul_comm] using h1
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x / r) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (1 - t / r) ^ m * (-r⁻¹)) t := HasDerivAt.pow h1' (m + 1)
    convert HasDerivAt.const_mul (-(r / ((m : ℝ) + 1))) h2 using 1
    push_cast
    field_simp [hr.ne', hm1]
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 - t / r) ^ m) volume 0 r :=
    (by fun_prop : Continuous fun t : ℝ ↦ (1 - t / r) ^ m).intervalIntegrable 0 r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F, div_self hr.ne']

/-- **Zhang's Restricted Chord Projection Inequality**: for a compact convex set `K` in a
finite-dimensional real inner product space `E` of positive dimension `d = Module.finrank ℝ E` and
any two points `z₁, z₂ ∈ K`, the volume of `K` satisfies
`(1 / d) * ‖z₂ - z₁‖ * volume.real (P '' K) ≤ volume.real K`, where `P` is the orthogonal
projection onto `(ℝ ∙ (z₂ - z₁))ᗮ`. -/
theorem zhang_chord_projection (hd : 0 < Module.finrank ℝ E) {K : Set E}
    (hKc : IsCompact K) (hKv : Convex ℝ K) {z₁ z₂ : E} (hz₁ : z₁ ∈ K) (hz₂ : z₂ ∈ K) :
    (1 / (Module.finrank ℝ E : ℝ)) * ‖z₂ - z₁‖ *
      volume.real (((ℝ ∙ (z₂ - z₁))ᗮ).orthogonalProjectionOnto '' K) ≤ volume.real K := by
  set y : E := z₂ - z₁
  by_cases hy : y = 0
  · simp [hy, measureReal_nonneg]
  have hr_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set r : ℝ := ‖y‖
  set e : E := r⁻¹ • y
  have he : ‖e‖ = 1 := norm_smul_inv_norm hy
  have hy_eq : y = r • e := by
    dsimp [e, r]
    rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
  have hspan : (ℝ ∙ e) = (ℝ ∙ y) :=
    Submodule.span_singleton_smul_eq (IsUnit.mk0 r⁻¹ (inv_ne_zero hr_pos.ne')) y
  rw [← volume_real_orthogonalProjectionOnto_congr_span hspan]
  let orth : Submodule ℝ E := (ℝ ∙ e)ᗮ
  let P : E →L[ℝ] orth := orth.orthogonalProjectionOnto
  let S : Set orth := P '' K
  have hS_cpt : IsCompact S := hKc.image P.continuous
  have hfin_orth : Module.finrank ℝ orth = Module.finrank ℝ E - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
    have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero)
    rw [finrank_span_singleton he0] at hsum
    change 1 + Module.finrank ℝ orth = Module.finrank ℝ E at hsum
    omega
  -- Base fiber through `w₀ = P z₁` contains the closed interval `[t₁, t₁ + r]`.
  let w₀ : orth := P z₁
  let t₁ : ℝ := ⟪e, z₁⟫
  have hz₁_eq : (w₀ : E) + t₁ • e = z₁ := coe_orthogonalProjectionOnto_add_inner_smul he z₁
  have hz₂' : z₂ = z₁ + r • e := by
    rw [← hy_eq]
    dsimp [y]
    abel
  have hbase_mem : ∀ s ∈ Set.Icc t₁ (t₁ + r), (w₀ : E) + s • e ∈ K := by
    intro s hs
    let θ : ℝ := (s - t₁) / r
    have hθ₀ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hs.1) hr_pos.le
    have hθ₁ : θ ≤ 1 := (div_le_one hr_pos).mpr (by linarith [hs.2])
    have hrθ : θ • (r • e) = (θ * r) • e := smul_smul θ r e
    have hcomb : (w₀ : E) + s • e = (1 - θ) • z₁ + θ • z₂ := by
      rw [hz₂', smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, ← hz₁_eq,
        add_assoc, hrθ, ← add_smul]
      congr 2
      dsimp [θ]
      field_simp [hr_pos.ne']
      ring
    rw [hcomb]
    exact hKv hz₁ hz₂ (sub_nonneg.mpr hθ₁) hθ₀ (sub_add_cancel 1 θ)
  -- Homothetic lower bound on fiber lengths over `(1 - u) • w₀ + u • S`.
  let f : orth → ℝ := fun w ↦ volume.real {t : ℝ | (w : E) + t • e ∈ K}
  have hf_hom : ∀ {u : ℝ}, 0 < u → u < 1 → ∀ w ∈ S,
      (1 - u) * r ≤ f ((1 - u) • w₀ + u • w) := by
    rintro u hu₀ hu₁ w ⟨x, hxK, rfl⟩
    let tx : ℝ := ⟪e, x⟫
    have hx_eq : ((P x : orth) : E) + tx • e = x := coe_orthogonalProjectionOnto_add_inner_smul he x
    have hu1_pos : 0 < 1 - u := sub_pos.mpr hu₁
    let a : ℝ := (1 - u) * t₁ + u * tx
    let b : ℝ := (1 - u) * (t₁ + r) + u * tx
    have hab : a ≤ b := by nlinarith
    have hsub : Set.Icc a b ⊆ {t : ℝ | (((1 - u) • w₀ + u • P x : orth) : E) + t • e ∈ K} := by
      intro t ht
      let s : ℝ := (t - u * tx) / (1 - u)
      have hs : s ∈ Set.Icc t₁ (t₁ + r) := by
        refine ⟨(le_div_iff₀ hu1_pos).mpr ?_, (div_le_iff₀ hu1_pos).mpr ?_⟩
        · linarith [ht.1]
        · linarith [ht.2]
      have ht_eq : (1 - u) * s + u * tx = t := by
        dsimp [s]
        field_simp [hu1_pos.ne']
        ring
      have hpt : (((1 - u) • w₀ + u • P x : orth) : E) + t • e =
          (1 - u) • ((w₀ : E) + s • e) + u • (((P x : orth) : E) + tx • e) := by
        simp only [Submodule.coe_add, Submodule.coe_smul, smul_add, smul_smul]
        rw [← ht_eq, add_smul]
        abel
      change (((1 - u) • w₀ + u • P x : orth) : E) + t • e ∈ K
      rw [hpt, hx_eq]
      exact hKv (hbase_mem s hs) hxK hu1_pos.le hu₀.le (sub_add_cancel 1 u)
    have hmeas_le : volume (Set.Icc a b) ≤
        volume {t : ℝ | (((1 - u) • w₀ + u • P x : orth) : E) + t • e ∈ K} := measure_mono hsub
    have hfin_sec : volume {t : ℝ | (((1 - u) • w₀ + u • P x : orth) : E) + t • e ∈ K} ≠ ∞ :=
      (isCompact_lineSection hKc he _).measure_lt_top.ne
    have hreal := ENNReal.toReal_mono hfin_sec hmeas_le
    rw [← measureReal_def, Real.volume_real_Icc_of_le hab] at hreal
    have hba : b - a = (1 - u) * r := by dsimp [a, b]; ring
    rwa [hba] at hreal
  -- Cavalieri + layer-cake lower bound.
  have hK_null : NullMeasurableSet K volume := hKc.isClosed.measurableSet.nullMeasurableSet
  have hf_aem : AEMeasurable f volume :=
    (TauCeti.aemeasurable_volume_lineSection e he hK_null).ennreal_toReal
  have hvol_eq : volume K = ∫⁻ t in Set.Ioi (0 : ℝ), volume {w : orth | t ≤ f w} := by
    rw [TauCeti.volume_eq_lintegral_volume_lineSection e he hK_null,
      ← lintegral_eq_lintegral_meas_le volume (Eventually.of_forall fun _ ↦ measureReal_nonneg)
        hf_aem]
    refine lintegral_congr fun w ↦ ?_
    exact (ENNReal.ofReal_toReal (isCompact_lineSection hKc he w).measure_lt_top.ne).symm
  have hslice_le : ∀ t ∈ Set.Ioo (0 : ℝ) r,
      ENNReal.ofReal ((1 - t / r) ^ (Module.finrank ℝ E - 1)) * volume S ≤
        volume {w : orth | t ≤ f w} := by
    rintro t ⟨ht₀, htr⟩
    let u : ℝ := 1 - t / r
    have hu₀ : 0 < u := sub_pos.mpr ((div_lt_one hr_pos).mpr htr)
    have hu₁ : u < 1 := sub_lt_self 1 (div_pos ht₀ hr_pos)
    have h1u : (1 - u) * r = t := by
      dsimp [u]
      field_simp [hr_pos.ne']
      ring
    have himg_sub : ((1 - u) • w₀) +ᵥ (u • S) ⊆ {w : orth | t ≤ f w} := by
      rintro z ⟨w', ⟨w, hwS, rfl⟩, rfl⟩
      change t ≤ f ((1 - u) • w₀ + u • w)
      rw [← h1u]
      exact hf_hom hu₀ hu₁ w hwS
    have hvol_hom : volume (((1 - u) • w₀) +ᵥ (u • S)) =
        ENNReal.ofReal ((1 - t / r) ^ (Module.finrank ℝ E - 1)) * volume S := by
      have hvadd : ((1 - u) • w₀) +ᵥ (u • S) =
          (fun z : orth ↦ -((1 - u) • w₀) + z) ⁻¹' (u • S) := by
        ext z
        simp [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      rw [hvadd, measure_preimage_add, Measure.addHaar_smul_of_nonneg volume hu₀.le S, hfin_orth]
    exact hvol_hom ▸ measure_mono himg_sub
  have hint_bound : ENNReal.ofReal ((1 / (Module.finrank ℝ E : ℝ)) * r) * volume S ≤ volume K := by
    have hIoo_sub : Set.Ioo (0 : ℝ) r ⊆ Set.Ioi (0 : ℝ) := fun _ hx ↦ hx.1
    have h1 : ∫⁻ t in Set.Ioo (0 : ℝ) r,
        ENNReal.ofReal ((1 - t / r) ^ (Module.finrank ℝ E - 1)) * volume S ≤
          ∫⁻ t in Set.Ioo (0 : ℝ) r, volume {w : orth | t ≤ f w} :=
      setLIntegral_mono' measurableSet_Ioo hslice_le
    have h2 : ∫⁻ t in Set.Ioo (0 : ℝ) r, volume {w : orth | t ≤ f w} ≤ volume K := by
      rw [hvol_eq]
      exact lintegral_mono_set hIoo_sub
    have h3 : (∫⁻ t in Set.Ioo (0 : ℝ) r,
        ENNReal.ofReal ((1 - t / r) ^ (Module.finrank ℝ E - 1)) * volume S) =
          ENNReal.ofReal ((1 / (Module.finrank ℝ E : ℝ)) * r) * volume S := by
      rw [lintegral_mul_const' _ _ hS_cpt.measure_lt_top.ne]
      congr 1
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hcont : Continuous (fun t : ℝ ↦ (1 - t / r) ^ (Module.finrank ℝ E - 1)) := by fun_prop
      have h_int : IntegrableOn (fun t : ℝ ↦ (1 - t / r) ^ (Module.finrank ℝ E - 1))
          (Set.Ioc 0 r) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hr_pos.le).mp
          (hcont.intervalIntegrable 0 r)
      have h_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) r)]
          (fun t : ℝ ↦ (1 - t / r) ^ (Module.finrank ℝ E - 1)) := by
        refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
        exact pow_nonneg (sub_nonneg.mpr ((div_le_one hr_pos).mpr ht.2)) _
      rw [← ofReal_integral_eq_lintegral_ofReal h_int h_nn,
        ← intervalIntegral.integral_of_le hr_pos.le,
        integral_one_sub_div_pow (Module.finrank ℝ E - 1) hr_pos]
      have hdim_eq : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1 = (Module.finrank ℝ E : ℝ) := by
        have hnat : Module.finrank ℝ E - 1 + 1 = Module.finrank ℝ E := Nat.sub_add_cancel hd
        exact_mod_cast hnat
      rw [hdim_eq, one_div_mul_eq_div]
    exact h3 ▸ h1.trans h2
  have hreal_bound := ENNReal.toReal_mono hKc.measure_lt_top.ne hint_bound
  have hcoeff_nn : 0 ≤ (1 / (Module.finrank ℝ E : ℝ)) * r := by positivity
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcoeff_nn, ← measureReal_def,
    ← measureReal_def] at hreal_bound
  exact hreal_bound

/-- **Zhang's Restricted Chord Projection Inequality** in any nontrivial finite-dimensional real
inner product space `E`. -/
theorem zhang_chord_projection_of_nontrivial
    [Nontrivial E] {K : Set E} (hKc : IsCompact K) (hKv : Convex ℝ K)
    {z₁ z₂ : E} (hz₁ : z₁ ∈ K) (hz₂ : z₂ ∈ K) :
    (1 / (Module.finrank ℝ E : ℝ)) * ‖z₂ - z₁‖ *
      volume.real (((ℝ ∙ (z₂ - z₁))ᗮ).orthogonalProjectionOnto '' K) ≤ volume.real K :=
  zhang_chord_projection Module.finrank_pos hKc hKv hz₁ hz₂

/-- **Zhang's Restricted Chord Projection Inequality** expressed via `Submodule.starProjection`
and preimage onto the orthogonal hyperplane subtype `(ℝ ∙ (z₂ - z₁))ᗮ`. -/
theorem zhang_chord_projection_starProjection (hd : 0 < Module.finrank ℝ E) {K : Set E}
    (hKc : IsCompact K) (hKv : Convex ℝ K) {z₁ z₂ : E} (hz₁ : z₁ ∈ K) (hz₂ : z₂ ∈ K) :
    (1 / (Module.finrank ℝ E : ℝ)) * ‖z₂ - z₁‖ *
      volume.real (Subtype.val ⁻¹' (((ℝ ∙ (z₂ - z₁))ᗮ).starProjection '' K) :
        Set (ℝ ∙ (z₂ - z₁))ᗮ) ≤ volume.real K := by
  have heq : (Subtype.val ⁻¹' (((ℝ ∙ (z₂ - z₁))ᗮ).starProjection '' K) : Set (ℝ ∙ (z₂ - z₁))ᗮ) =
      ((ℝ ∙ (z₂ - z₁))ᗮ).orthogonalProjectionOnto '' K := by
    ext w
    simp only [mem_preimage, mem_image]
    refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
    rw [Subtype.ext_iff, Submodule.coe_orthogonalProjectionOnto_apply]
  rw [heq]
  exact zhang_chord_projection hd hKc hKv hz₁ hz₂

end ZhangChordProjection

/-! ### 2. Iterated $d$-chord determinant volume bounds -/

section ChordDeterminantVolume

private lemma abs_orthonormalBasis_det_eq {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (o o₁ : OrthonormalBasis ι ℝ E) (v : ι → E) :
    |o.toBasis.det v| = |o₁.toBasis.det v| := by
  have hdet : o.toBasis.det v = o₁.toBasis.det v * o.toBasis.det o₁ :=
    DFunLike.congr_fun (AlternatingMap.eq_basis_det_smulRight o₁.toBasis o.toBasis.det) v
  have hunit : |o.toBasis.det o₁| = 1 := by
    rw [← Real.norm_eq_abs]
    exact o.det_to_matrix_orthonormalBasis o₁
  rw [hdet, abs_mul, hunit, mul_one]

private noncomputable def extendOrthonormalBasisLast {m : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} (he : ‖e‖ = 1) (o' : OrthonormalBasis (Fin m) ℝ (ℝ ∙ e)ᗮ) :
    OrthonormalBasis (Fin (m + 1)) ℝ E :=
  OrthonormalBasis.mk (v := Fin.snoc (fun i : Fin m ↦ (o' i : E)) e)
    (by
      rw [orthonormal_iff_ite]
      intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp [he]
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        split_ifs with h
        · exact absurd h.symm (Fin.castSucc_ne_last j')
        · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (o' j').2
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]
        split_ifs with h
        · exact absurd h (Fin.castSucc_ne_last i')
        · exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (o' i').2
      · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
        change ⟪o' i', o' j'⟫ = if i' = j' then 1 else 0
        exact orthonormal_iff_ite.mp o'.orthonormal i' j')
    (by
      intro x _
      let P := (ℝ ∙ e)ᗮ.orthogonalProjectionOnto
      have hx : x = (∑ i : Fin m, o'.repr (P x) i • (o' i : E)) + ⟪e, x⟫ • e := by
        have hdecomp := coe_orthogonalProjectionOnto_add_inner_smul he x
        have hrepr : (P x : E) = ∑ i : Fin m, o'.repr (P x) i • (o' i : E) := by
          have hs := congrArg Subtype.val (o'.sum_repr (P x))
          simpa using hs.symm
        rw [← hrepr]
        exact hdecomp.symm
      rw [hx]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦ ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.castSucc, Fin.snoc_castSucc _ _ _⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last m, Fin.snoc_last _ _⟩))

private lemma extendOrthonormalBasisLast_apply_castSucc {m : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} (he : ‖e‖ = 1) (o' : OrthonormalBasis (Fin m) ℝ (ℝ ∙ e)ᗮ) (i : Fin m) :
    extendOrthonormalBasisLast he o' i.castSucc = (o' i : E) := by
  dsimp [extendOrthonormalBasisLast]
  rw [OrthonormalBasis.coe_mk]
  exact Fin.snoc_castSucc _ _ _

private lemma extendOrthonormalBasisLast_apply_last {m : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} (he : ‖e‖ = 1) (o' : OrthonormalBasis (Fin m) ℝ (ℝ ∙ e)ᗮ) :
    extendOrthonormalBasisLast he o' (Fin.last m) = e := by
  dsimp [extendOrthonormalBasisLast]
  rw [OrthonormalBasis.coe_mk]
  exact Fin.snoc_last _ _

private lemma extendOrthonormalBasisLast_det {m : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : E} (he : ‖e‖ = 1) (o' : OrthonormalBasis (Fin m) ℝ (ℝ ∙ e)ᗮ)
    (v : Fin (m + 1) → E) {r : ℝ} (hv_last : v (Fin.last m) = r • e) :
    (extendOrthonormalBasisLast he o').toBasis.det v =
      r * o'.toBasis.det (fun j : Fin m ↦ (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (v j.castSucc)) := by
  let o₁ := extendOrthonormalBasisLast he o'
  let P := (ℝ ∙ e)ᗮ.orthogonalProjectionOnto
  rw [Basis.det_apply, Basis.det_apply]
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := o₁.toBasis.toMatrix v
  change M.det = r * (o'.toBasis.toMatrix (fun j : Fin m ↦ P (v j.castSucc))).det
  rw [Matrix.det_succ_column M (Fin.last m), Fin.sum_univ_castSucc]
  have hzero : ∀ i : Fin m,
      (-1 : ℝ) ^ ((i.castSucc : Fin (m + 1)) + Fin.last m : ℕ) * M i.castSucc (Fin.last m) *
        (M.submatrix i.castSucc.succAbove (Fin.last m).succAbove).det = 0 := by
    intro i
    have hM : M i.castSucc (Fin.last m) = 0 := by
      simp only [M, Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, o₁, extendOrthonormalBasisLast_apply_castSucc,
        hv_last, inner_smul_right]
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left.mp (o' i).2, mul_zero]
    rw [hM, mul_zero, zero_mul]
  rw [Finset.sum_eq_zero (fun i _ ↦ hzero i), zero_add]
  have hsign : (-1 : ℝ) ^ ((Fin.last m : Fin (m + 1)) + Fin.last m : ℕ) = 1 := by
    have heven : Even ((Fin.last m : Fin (m + 1)) + Fin.last m : ℕ) :=
      ⟨(Fin.last m : ℕ), by ring⟩
    exact heven.neg_one_pow
  have hdiag : M (Fin.last m) (Fin.last m) = r := by
    simp only [M, Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, o₁, extendOrthonormalBasisLast_apply_last,
      hv_last, inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  have hsub : M.submatrix (Fin.last m).succAbove (Fin.last m).succAbove =
      o'.toBasis.toMatrix (fun j : Fin m ↦ P (v j.castSucc)) := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_last, M, Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
      o₁, extendOrthonormalBasisLast_apply_castSucc]
    have hdecomp := coe_orthogonalProjectionOnto_add_inner_smul he (v j.castSucc)
    conv_lhs => rw [← hdecomp]
    rw [inner_add_right, inner_smul_right,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (o' i).2, mul_zero, add_zero]
    rfl
  rw [hsign, one_mul, hdiag, hsub]

/-- **Determinant Volume Bound from `d` Chords** (parametrized by explicit dimension `d`): for a
nonempty compact convex set `K` in a `d`-dimensional real inner product space `E`, any `d` chords
`z₂ i - z₁ i` with `z₁ i, z₂ i ∈ K`, and any orthonormal basis `o` of `E`,
`|o.toBasis.det (fun i ↦ z₂ i - z₁ i)| / d! ≤ volume.real K`. -/
theorem chord_determinant_volume_of_finrank_eq {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hd : Module.finrank ℝ E = d)
    {K : Set E} (hKne : K.Nonempty) (hKc : IsCompact K) (hKv : Convex ℝ K)
    (z₁ z₂ : Fin d → E) (hz₁ : ∀ i, z₁ i ∈ K) (hz₂ : ∀ i, z₂ i ∈ K)
    (o : OrthonormalBasis (Fin d) ℝ E) :
    |o.toBasis.det (fun i ↦ z₂ i - z₁ i)| / (d.factorial : ℝ) ≤ volume.real K := by
  induction d generalizing E with
  | zero =>
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp hd
    have hK_univ : K = Set.univ := Subsingleton.eq_univ_of_nonempty hKne
    rw [hK_univ, measureReal_def, TauCeti.volume_eq_one_of_subsingleton Set.univ_nonempty,
      ENNReal.toReal_one, Basis.det_apply, Matrix.det_fin_zero, abs_one, Nat.factorial_zero,
      Nat.cast_one, div_one]
  | succ m ih =>
    let y : E := z₂ (Fin.last m) - z₁ (Fin.last m)
    by_cases hy : y = 0
    · have hdet0 : o.toBasis.det (fun i ↦ z₂ i - z₁ i) = 0 :=
        o.toBasis.det.map_coord_zero (Fin.last m) hy
      rw [hdet0, abs_zero, zero_div]
      exact measureReal_nonneg
    · have hr_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      let r : ℝ := ‖y‖
      let e : E := r⁻¹ • y
      have he : ‖e‖ = 1 := norm_smul_inv_norm hy
      have hy_eq : y = r • e := by
        dsimp [e, r]
        rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
      let orth : Submodule ℝ E := (ℝ ∙ e)ᗮ
      let P : E →L[ℝ] orth := orth.orthogonalProjectionOnto
      have hfin_orth : Module.finrank ℝ orth = m := by
        have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
        have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero)
        rw [finrank_span_singleton he0, hd] at hsum
        change 1 + Module.finrank ℝ orth = m + 1 at hsum
        omega
      let o' : OrthonormalBasis (Fin m) ℝ orth :=
        (stdOrthonormalBasis ℝ orth).reindex (finCongr hfin_orth)
      let o₁ : OrthonormalBasis (Fin (m + 1)) ℝ E := extendOrthonormalBasisLast he o'
      have hdet_eq : |o.toBasis.det (fun i ↦ z₂ i - z₁ i)| =
          r * |o'.toBasis.det (fun j : Fin m ↦ P (z₂ j.castSucc) - P (z₁ j.castSucc))| := by
        rw [abs_orthonormalBasis_det_eq o o₁,
          extendOrthonormalBasisLast_det he o' (fun i ↦ z₂ i - z₁ i) hy_eq,
          abs_mul, abs_of_nonneg hr_pos.le]
        exact congrArg (fun f : Fin m → orth ↦ r * |o'.toBasis.det f|)
          (funext fun j ↦ map_sub P (z₂ j.castSucc) (z₁ j.castSucc))
      have hih := ih hfin_orth (hKne.image P) (hKc.image P.continuous)
        (hKv.linear_image P.toLinearMap)
        (fun j : Fin m ↦ P (z₁ j.castSucc)) (fun j : Fin m ↦ P (z₂ j.castSucc))
        (fun j ↦ ⟨z₁ j.castSucc, hz₁ j.castSucc, rfl⟩)
        (fun j ↦ ⟨z₂ j.castSucc, hz₂ j.castSucc, rfl⟩) o'
      have hzhang := zhang_chord_projection (by omega : 0 < Module.finrank ℝ E) hKc hKv
        (hz₁ (Fin.last m)) (hz₂ (Fin.last m))
      have hspan : (ℝ ∙ e) = (ℝ ∙ y) :=
        Submodule.span_singleton_smul_eq (IsUnit.mk0 r⁻¹ (inv_ne_zero hr_pos.ne')) y
      have hproj_vol : volume.real (P '' K) =
          volume.real (((ℝ ∙ y)ᗮ).orthogonalProjectionOnto '' K) :=
        volume_real_orthogonalProjectionOnto_congr_span hspan
      rw [hdet_eq, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      calc (r * |o'.toBasis.det (fun j : Fin m ↦ P (z₂ j.castSucc) - P (z₁ j.castSucc))|) /
            (((m : ℝ) + 1) * (m.factorial : ℝ))
          = (1 / ((m : ℝ) + 1)) * r *
              (|o'.toBasis.det (fun j : Fin m ↦ P (z₂ j.castSucc) - P (z₁ j.castSucc))| /
                (m.factorial : ℝ)) := by
            field_simp [hfact_pos.ne', hm1_pos.ne']
        _ ≤ (1 / ((m : ℝ) + 1)) * r * volume.real (P '' K) :=
            mul_le_mul_of_nonneg_left hih (by positivity)
        _ = (1 / (Module.finrank ℝ E : ℝ)) * ‖z₂ (Fin.last m) - z₁ (Fin.last m)‖ *
              volume.real (((ℝ ∙ y)ᗮ).orthogonalProjectionOnto '' K) := by
            rw [hd, Nat.cast_add, Nat.cast_one, hproj_vol]
        _ ≤ volume.real K := hzhang

/-- **Determinant Volume Bound from `d` Chords**: for a nonempty compact convex set `K` in a
finite-dimensional real inner product space `E`, any `d = Module.finrank ℝ E` chords
`z₂ i - z₁ i` with `z₁ i, z₂ i ∈ K`, and any orthonormal basis `o` of `E`,
`|o.toBasis.det (fun i ↦ z₂ i - z₁ i)| / ((Module.finrank ℝ E).factorial : ℝ) ≤ volume.real K`. -/
theorem chord_determinant_volume
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hKne : K.Nonempty) (hKc : IsCompact K) (hKv : Convex ℝ K)
    (z₁ z₂ : Fin (Module.finrank ℝ E) → E) (hz₁ : ∀ i, z₁ i ∈ K) (hz₂ : ∀ i, z₂ i ∈ K)
    (o : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) :
    |o.toBasis.det (fun i ↦ z₂ i - z₁ i)| / ((Module.finrank ℝ E).factorial : ℝ) ≤
      volume.real K :=
  chord_determinant_volume_of_finrank_eq rfl hKne hKc hKv z₁ z₂ hz₁ hz₂ o

/-- **Matrix Determinant Volume Bound in `EuclideanSpace ℝ (Fin d)`**: for a nonempty compact
convex set `K ⊆ EuclideanSpace ℝ (Fin d)` and `d` chords `z₂ j - z₁ j` with `z₁ j, z₂ j ∈ K`,
`|Matrix.det (Matrix.of (fun i j ↦ (z₂ j - z₁ j) i))| / d! ≤ volume.real K`. -/
theorem chord_determinant_volume_euclideanSpace {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hKv : Convex ℝ K)
    (z₁ z₂ : Fin d → EuclideanSpace ℝ (Fin d))
    (hz₁ : ∀ j, z₁ j ∈ K) (hz₂ : ∀ j, z₂ j ∈ K) :
    |Matrix.det (Matrix.of (fun i j ↦ (z₂ j - z₁ j) i))| / (d.factorial : ℝ) ≤ volume.real K := by
  have h := chord_determinant_volume_of_finrank_eq finrank_euclideanSpace_fin
    hKne hKc hKv z₁ z₂ hz₁ hz₂ (EuclideanSpace.basisFun (Fin d) ℝ)
  have hmat : (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.det (fun j ↦ z₂ j - z₁ j) =
      Matrix.det (Matrix.of (fun i j ↦ (z₂ j - z₁ j) i)) := by
    rw [Basis.det_apply]
    congr 1
  rwa [← hmat]

/-- **Three-Dimensional Determinant Volume Bound in `EuclideanSpace ℝ (Fin 3)`**:
`|Matrix.det (Matrix.of (fun i j ↦ (z₂ j - z₁ j) i))| / 6 ≤ volume.real K`. -/
theorem chord_determinant_volume_euclideanSpace_three
    {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hKv : Convex ℝ K)
    (z₁ z₂ : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (hz₁ : ∀ j, z₁ j ∈ K) (hz₂ : ∀ j, z₂ j ∈ K) :
    |Matrix.det (Matrix.of (fun i j ↦ (z₂ j - z₁ j) i))| / 6 ≤ volume.real K := by
  have h := chord_determinant_volume_euclideanSpace hKne hKc hKv z₁ z₂ hz₁ hz₂
  have hfact : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  rwa [hfact] at h

/-- **Matrix Determinant Volume Bound in `Fin d → ℝ`**: for a nonempty compact convex set
`K ⊆ Fin d → ℝ` and `d` chords `z₂ j - z₁ j` with `z₁ j, z₂ j ∈ K`,
`|Matrix.det (Matrix.of (fun i j ↦ (z₂ j - z₁ j) i))| / d! ≤ volume.real K`. -/
theorem chord_determinant_volume_pi {d : ℕ}
    {K : Set (Fin d → ℝ)}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hKv : Convex ℝ K)
    (z₁ z₂ : Fin d → (Fin d → ℝ))
    (hz₁ : ∀ j, z₁ j ∈ K) (hz₂ : ∀ j, z₂ j ∈ K) :
    |Matrix.det (Matrix.of (fun i j ↦ (z₂ j - z₁ j) i))| / (d.factorial : ℝ) ≤ volume.real K := by
  let K' : Set (EuclideanSpace ℝ (Fin d)) := WithLp.toLp 2 '' K
  have hK'ne : K'.Nonempty := hKne.image (WithLp.toLp 2)
  have hK'c : IsCompact K' := hKc.image (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))
  have hK'v : Convex ℝ K' :=
    hKv.linear_image (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap
  have hvol : volume.real K' = volume.real K := by
    have hpre : WithLp.ofLp ⁻¹' K = K' := by
      ext x
      simp only [mem_preimage, K', mem_image]
      exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx]; exact hy⟩
    rw [measureReal_def, measureReal_def, ← hpre,
      (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
        hKc.isClosed.measurableSet.nullMeasurableSet]
  have h := chord_determinant_volume_euclideanSpace hK'ne hK'c hK'v
    (fun j ↦ WithLp.toLp 2 (z₁ j)) (fun j ↦ WithLp.toLp 2 (z₂ j))
    (fun j ↦ ⟨z₁ j, hz₁ j, rfl⟩) (fun j ↦ ⟨z₂ j, hz₂ j, rfl⟩)
  rwa [hvol] at h

/-- **Three-Dimensional Determinant Volume Bound in `Fin 3 → ℝ`**:
`|Matrix.det (Matrix.of (fun i j ↦ (z₂ j - z₁ j) i))| / 6 ≤ volume.real K`. -/
theorem chord_determinant_volume_pi_three
    {K : Set (Fin 3 → ℝ)}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hKv : Convex ℝ K)
    (z₁ z₂ : Fin 3 → (Fin 3 → ℝ))
    (hz₁ : ∀ j, z₁ j ∈ K) (hz₂ : ∀ j, z₂ j ∈ K) :
    |Matrix.det (Matrix.of (fun i j ↦ (z₂ j - z₁ j) i))| / 6 ≤ volume.real K := by
  have h := chord_determinant_volume_pi hKne hKc hKv z₁ z₂ hz₁ hz₂
  have hfact : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  rwa [hfact] at h

end ChordDeterminantVolume

/-! ### 3. Positive and negative witnesses -/

section Witnesses

/-- **One-dimensional equality witness**: on `[0, 1] ⊆ ℝ` with chord endpoints `0` and `1`,
Zhang's restricted chord projection inequality attains exact equality (`1 = 1`). -/
theorem zhang_chord_projection_unitInterval_eq :
    (1 / (Module.finrank ℝ ℝ : ℝ)) * ‖(1 : ℝ) - 0‖ *
      volume.real (((ℝ ∙ ((1 : ℝ) - 0))ᗮ).orthogonalProjectionOnto '' Set.Icc (0 : ℝ) 1) =
        volume.real (Set.Icc (0 : ℝ) 1) := by
  rw [sub_zero, Module.finrank_self, Nat.cast_one, div_one, norm_one, one_mul, one_mul]
  have hfin : Module.finrank ℝ (ℝ ∙ (1 : ℝ))ᗮ = 0 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (1 : ℝ))
    rw [finrank_span_singleton one_ne_zero, Module.finrank_self] at hsum
    omega
  have hsub : Subsingleton (ℝ ∙ (1 : ℝ))ᗮ := Module.finrank_zero_iff.mp hfin
  have hne : (((ℝ ∙ (1 : ℝ))ᗮ).orthogonalProjectionOnto '' Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨((ℝ ∙ (1 : ℝ))ᗮ).orthogonalProjectionOnto 0, ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩⟩
  rw [measureReal_def, TauCeti.volume_eq_one_of_subsingleton hne, ENNReal.toReal_one,
    Real.volume_real_Icc_of_le zero_le_one, sub_zero]

/-- **Zero-dimensional equality witness**: on `Set.univ ⊆ EuclideanSpace ℝ (Fin 0)`, the
determinant volume bound attains exact equality (`1 = 1`). -/
theorem chord_determinant_volume_zero_dim_eq
    (z₁ z₂ : Fin 0 → EuclideanSpace ℝ (Fin 0)) :
    |Matrix.det (Matrix.of (fun i j ↦ (z₂ j - z₁ j) i))| / ((0 : ℕ).factorial : ℝ) =
      volume.real (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) := by
  have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
    Module.finrank_zero_iff.mp finrank_euclideanSpace_fin
  rw [Matrix.det_fin_zero, abs_one, Nat.factorial_zero, Nat.cast_one, div_one, measureReal_def,
    TauCeti.volume_eq_one_of_subsingleton Set.univ_nonempty, ENNReal.toReal_one]

/-- **Two-dimensional unit cube witness**: on the unit square `Q₂ = [0, 1]²` in
`EuclideanSpace ℝ (Fin 2)` with standard basis chords `z₁ j = 0` and
`z₂ j = EuclideanSpace.single j 1`, the determinant volume bound evaluates to `1 / 2 ≤ 1`. -/
theorem chord_determinant_volume_unitCube_two :
    let Q₂ : Set (EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 '' Set.Icc (0 : Fin 2 → ℝ) 1
    let z₁ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let z₂ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun j ↦ EuclideanSpace.single j 1
    Q₂.Nonempty ∧ IsCompact Q₂ ∧ Convex ℝ Q₂ ∧ (∀ j, z₁ j ∈ Q₂) ∧ (∀ j, z₂ j ∈ Q₂) ∧
      |Matrix.det (Matrix.of (fun i j ↦ (z₂ j - z₁ j) i))| / ((2 : ℕ).factorial : ℝ) = 1 / 2 ∧
      volume.real Q₂ = 1 := by
  intro Q₂ z₁ z₂
  have hbox_vol : volume.real (Set.Icc (0 : Fin 2 → ℝ) 1) = 1 := by
    rw [← Set.pi_univ_Icc, measureReal_def, volume_pi_pi]
    simp [Real.volume_Icc]
  have hQ₂_vol : volume.real Q₂ = 1 := by
    have hpre : WithLp.ofLp ⁻¹' Set.Icc (0 : Fin 2 → ℝ) 1 = Q₂ := by
      ext x
      simp only [mem_preimage, Q₂, mem_image]
      exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx]; exact hy⟩
    rw [measureReal_def, ← hpre,
      (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
        isCompact_Icc.isClosed.measurableSet.nullMeasurableSet,
      ← measureReal_def, hbox_vol]
  have hz₁ : ∀ j, z₁ j ∈ Q₂ := fun _ ↦ ⟨0, left_mem_Icc.mpr (by intro i; simp), rfl⟩
  have hz₂ : ∀ j, z₂ j ∈ Q₂ := by
    intro j
    refine ⟨Pi.single j 1, ⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · by_cases hij : i = j <;> simp [hij]
    · by_cases hij : i = j <;> simp [hij]
    · ext i
      simp [z₂, PiLp.single_apply, Pi.single_apply]
  have hmat : Matrix.of (fun i j : Fin 2 ↦ (z₂ j - z₁ j) i) = 1 := by
    ext i j
    simp only [Matrix.of_apply, z₁, z₂, sub_zero, PiLp.single_apply, Matrix.one_apply]
  refine ⟨⟨0, hz₁ 0⟩, isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)),
    (convex_Icc _ _).linear_image (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap,
    hz₁, hz₂, ?_, hQ₂_vol⟩
  rw [hmat, Matrix.det_one, abs_one]
  norm_num

/-- **Three-dimensional unit cube witness**: on the unit cube `Q₃ = [0, 1]³` in
`EuclideanSpace ℝ (Fin 3)` with standard basis chords, the three-dimensional determinant volume
bound evaluates to `1 / 6 ≤ 1`. -/
theorem chord_determinant_volume_unitCube_three :
    let Q₃ : Set (EuclideanSpace ℝ (Fin 3)) := WithLp.toLp 2 '' Set.Icc (0 : Fin 3 → ℝ) 1
    let z₁ : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
    let z₂ : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun j ↦ EuclideanSpace.single j 1
    Q₃.Nonempty ∧ IsCompact Q₃ ∧ Convex ℝ Q₃ ∧ (∀ j, z₁ j ∈ Q₃) ∧ (∀ j, z₂ j ∈ Q₃) ∧
      |Matrix.det (Matrix.of (fun i j ↦ (z₂ j - z₁ j) i))| / 6 = 1 / 6 ∧
      volume.real Q₃ = 1 := by
  intro Q₃ z₁ z₂
  have hbox_vol : volume.real (Set.Icc (0 : Fin 3 → ℝ) 1) = 1 := by
    rw [← Set.pi_univ_Icc, measureReal_def, volume_pi_pi]
    simp [Real.volume_Icc]
  have hQ₃_vol : volume.real Q₃ = 1 := by
    have hpre : WithLp.ofLp ⁻¹' Set.Icc (0 : Fin 3 → ℝ) 1 = Q₃ := by
      ext x
      simp only [mem_preimage, Q₃, mem_image]
      exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx]; exact hy⟩
    rw [measureReal_def, ← hpre,
      (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
        isCompact_Icc.isClosed.measurableSet.nullMeasurableSet,
      ← measureReal_def, hbox_vol]
  have hz₁ : ∀ j, z₁ j ∈ Q₃ := fun _ ↦ ⟨0, left_mem_Icc.mpr (by intro i; simp), rfl⟩
  have hz₂ : ∀ j, z₂ j ∈ Q₃ := by
    intro j
    refine ⟨Pi.single j 1, ⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · by_cases hij : i = j <;> simp [hij]
    · by_cases hij : i = j <;> simp [hij]
    · ext i
      simp [z₂, PiLp.single_apply, Pi.single_apply]
  have hmat : Matrix.of (fun i j : Fin 3 ↦ (z₂ j - z₁ j) i) = 1 := by
    ext i j
    simp only [Matrix.of_apply, z₁, z₂, sub_zero, PiLp.single_apply, Matrix.one_apply]
  refine ⟨⟨0, hz₁ 0⟩, isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)),
    (convex_Icc _ _).linear_image (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap,
    hz₁, hz₂, ?_, hQ₃_vol⟩
  rw [hmat, Matrix.det_one, abs_one]

/-- **Convexity is essential for Zhang's inequality**: for the compact two-point set
`S = {0, e₀} ⊆ EuclideanSpace ℝ (Fin 1)`, `volume.real S = 0` while the chord projection lower
bound evaluates to `1 > 0`. -/
theorem not_zhang_chord_projection_two_point :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let S : Set (EuclideanSpace ℝ (Fin 1)) := {0, e₀}
    IsCompact S ∧ ¬ Convex ℝ S ∧ volume.real S = 0 ∧
      ¬ ((1 / (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ)) * ‖e₀ - 0‖ *
        volume.real (((ℝ ∙ (e₀ - 0))ᗮ).orthogonalProjectionOnto '' S) ≤ volume.real S) := by
  intro e₀ S
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hnot_conv : ¬ Convex ℝ S := by
    intro hconv
    have hmid : (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 1)) + (1 / 2 : ℝ) • e₀ ∈ S :=
      hconv (Set.mem_insert 0 {e₀}) (Set.mem_insert_of_mem 0 (Set.mem_singleton e₀))
        (by norm_num) (by norm_num) (by norm_num)
    simp only [S, mem_insert_iff, mem_singleton_iff, smul_zero, zero_add] at hmid
    rcases hmid with h0 | h1
    · have := congrArg norm h0
      simp [norm_smul, he₀_norm] at this
    · have := congrArg norm h1
      simp [norm_smul, he₀_norm] at this
  have hvol_zero : volume.real S = 0 := by
    have hcnt : S.Countable := (Set.countable_singleton e₀).insert 0
    rw [measureReal_def, hcnt.measure_zero, ENNReal.toReal_zero]
  have hfin_orth : Module.finrank ℝ (ℝ ∙ e₀)ᗮ = 0 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e₀)
    have hne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₀_norm]; exact one_ne_zero)
    rw [finrank_span_singleton hne, finrank_euclideanSpace_fin] at hsum
    omega
  have hsub : Subsingleton (ℝ ∙ e₀)ᗮ := Module.finrank_zero_iff.mp hfin_orth
  have hne_proj : (((ℝ ∙ e₀)ᗮ).orthogonalProjectionOnto '' S).Nonempty :=
    ⟨((ℝ ∙ e₀)ᗮ).orthogonalProjectionOnto 0, ⟨0, Set.mem_insert 0 {e₀}, rfl⟩⟩
  refine ⟨isCompact_singleton.insert 0, hnot_conv, hvol_zero, ?_⟩
  rw [sub_zero, finrank_euclideanSpace_fin, Nat.cast_one, div_one, he₀_norm, one_mul, one_mul,
    measureReal_def, TauCeti.volume_eq_one_of_subsingleton hne_proj, ENNReal.toReal_one, hvol_zero]
  norm_num

/-- **Convexity is essential for the determinant volume bound**: for the compact two-point set
`S = {0, e₀} ⊆ EuclideanSpace ℝ (Fin 1)`, `volume.real S = 0` while `|det(e₀ - 0)| / 1! = 1 > 0`. -/
theorem not_chord_determinant_volume_two_point :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let S : Set (EuclideanSpace ℝ (Fin 1)) := {0, e₀}
    let z₁ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let z₂ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₀
    IsCompact S ∧ ¬ Convex ℝ S ∧ (∀ j, z₁ j ∈ S) ∧ (∀ j, z₂ j ∈ S) ∧ volume.real S = 0 ∧
      ¬ (|Matrix.det (Matrix.of (fun i j ↦ (z₂ j - z₁ j) i))| / ((1 : ℕ).factorial : ℝ) ≤
        volume.real S) := by
  intro e₀ S z₁ z₂
  obtain ⟨hcpt, hnot_conv, hvol_zero, _⟩ := not_zhang_chord_projection_two_point
  have hmat : Matrix.of (fun i j : Fin 1 ↦ (z₂ j - z₁ j) i) = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [z₁, z₂, e₀]
  refine ⟨hcpt, hnot_conv, fun _ ↦ Set.mem_insert 0 {e₀},
    fun _ ↦ Set.mem_insert_of_mem 0 (Set.mem_singleton e₀), hvol_zero, ?_⟩
  rw [hmat, Matrix.det_one, abs_one, hvol_zero]
  norm_num

/-- **Compactness is essential for the `volume.real` inequality**: on the unbounded convex strip
`S = [0, 1] × ℝ ⊆ EuclideanSpace ℝ (Fin 2)` with vertical chord `e₁ - 0`, the projected width is
`1` while totalized `volume.real S = 0`. -/
theorem not_zhang_chord_projection_unbounded_strip :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
    let z₁ : EuclideanSpace ℝ (Fin 2) := 0
    let z₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    Convex ℝ S ∧ ¬ IsCompact S ∧ z₁ ∈ S ∧ z₂ ∈ S ∧ volume S = ⊤ ∧
      ¬ ((1 / (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)) * ‖z₂ - z₁‖ *
        volume.real (((ℝ ∙ (z₂ - z₁))ᗮ).orthogonalProjectionOnto '' S) ≤ volume.real S) := by
  intro S z₁ z₂
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    change a * x 0 + b * y 0 ∈ Set.Icc (0 : ℝ) 1
    exact convex_Icc 0 1 hx hy ha hb hab
  have hnot_cpt : ¬ IsCompact S := by
    intro hcpt
    obtain ⟨C, hC⟩ := hcpt.isBounded.subset_closedBall 0
    have hmem : (|C| + 1) • z₂ ∈ S := by
      change (|C| + 1) * z₂ 0 ∈ Set.Icc (0 : ℝ) 1
      simp [z₂]
    have hnorm := mem_closedBall_zero_iff.mp (hC hmem)
    have hz₂_norm : ‖z₂‖ = 1 := by simp [z₂]
    rw [norm_smul, hz₂_norm, mul_one, Real.norm_of_nonneg (by positivity)] at hnorm
    linarith [le_abs_self C]
  have hz₁ : z₁ ∈ S := by
    change z₁ 0 ∈ Set.Icc (0 : ℝ) 1
    simp [z₁]
  have hz₂ : z₂ ∈ S := by
    change z₂ 0 ∈ Set.Icc (0 : ℝ) 1
    simp [z₂]
  have hvol_top : volume S = ⊤ := by
    let F : Fin 2 → Set ℝ := ![Set.Icc 0 1, Set.univ]
    have hpre : WithLp.ofLp ⁻¹' (Set.univ.pi F) = S := by
      ext x
      simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, S, mem_ofPred_eq]
      exact ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i <;> simp [F, h]⟩
    have hmeas : NullMeasurableSet (Set.univ.pi F) volume := by
      refine (MeasurableSet.univ_pi fun i ↦ ?_).nullMeasurableSet
      fin_cases i
      · exact isCompact_Icc.isClosed.measurableSet
      · exact MeasurableSet.univ
    rw [← hpre, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hmeas,
      volume_pi_pi, Fin.prod_univ_two]
    simp [F, Real.volume_Icc]
  have hvol_real : volume.real S = 0 := by rw [measureReal_def, hvol_top, ENNReal.toReal_top]
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hz_sub : z₂ - z₁ = EuclideanSpace.single 1 1 := sub_zero z₂
  have hz_norm : ‖z₂ - z₁‖ = 1 := by rw [hz_sub]; simp
  let orth := (ℝ ∙ (z₂ - z₁))ᗮ
  let P := orth.orthogonalProjectionOnto
  have he₀_mem : e₀ ∈ orth := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hz_sub]
    simp [e₀, EuclideanSpace.inner_single_left]
  have hfin_orth : Module.finrank ℝ ↥orth = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (z₂ - z₁))
    have hne : z₂ - z₁ ≠ 0 := by
      rw [hz_sub]
      exact norm_ne_zero_iff.mp (by simp)
    rw [finrank_span_singleton hne, finrank_euclideanSpace_fin] at hsum
    change 1 + Module.finrank ℝ ↥orth = 2 at hsum
    omega
  let φ : ℝ →ₗᵢ[ℝ] orth :=
    { toLinearMap :=
        { toFun := fun t ↦ ⟨t • e₀, Submodule.smul_mem orth t he₀_mem⟩
          map_add' := fun s t ↦ Subtype.ext (add_smul s t e₀)
          map_smul' := fun s t ↦ Subtype.ext (mul_smul s t e₀) }
      norm_map' := fun t ↦ by
        change ‖t • e₀‖ = ‖t‖
        rw [norm_smul, he₀_norm, mul_one] }
  let ψ : ℝ ≃ₗᵢ[ℝ] orth := φ.toLinearIsometryEquiv (by simp [hfin_orth])
  have hφ_proj : ∀ x : EuclideanSpace ℝ (Fin 2), φ (x.ofLp 0) = P x := by
    intro x
    apply Subtype.ext
    ext i
    fin_cases i
    · have hdecomp := coe_orthogonalProjectionOnto_add_inner_smul hz_norm x
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hdecomp
      have hz0 : (z₂ - z₁).ofLp 0 = 0 := by simp [hz_sub]
      simp only [PiLp.add_apply, PiLp.smul_apply, hz0, smul_eq_mul, mul_zero, add_zero] at h0
      change (x.ofLp 0 • e₀).ofLp 0 = ((P x : orth) : EuclideanSpace ℝ (Fin 2)).ofLp 0
      rw [h0]
      simp [e₀]
    · have hw1 : ((P x : orth) : EuclideanSpace ℝ (Fin 2)).ofLp 1 = 0 := by
        have hw := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (P x).2
        rw [hz_sub] at hw
        simpa [EuclideanSpace.inner_single_right] using hw
      change (x.ofLp 0 • e₀).ofLp 1 = ((P x : orth) : EuclideanSpace ℝ (Fin 2)).ofLp 1
      rw [hw1]
      simp [e₀]
  have hpre_proj : ψ.symm.toMeasurableEquiv ⁻¹' Set.Icc (0 : ℝ) 1 = P '' S := by
    ext w
    simp only [mem_preimage, LinearIsometryEquiv.coe_toMeasurableEquiv, mem_image]
    constructor
    · intro hw
      refine ⟨(ψ.symm w) • e₀, ?_, ?_⟩
      · change ((ψ.symm w) • e₀).ofLp 0 ∈ Set.Icc (0 : ℝ) 1
        simpa [e₀, PiLp.single_apply] using hw
      · have hφw : P ((ψ.symm w) • e₀) = φ (ψ.symm w) :=
          Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (φ (ψ.symm w))
        rw [hφw, ← LinearIsometry.toLinearIsometryEquiv_apply φ (by simp [hfin_orth]),
          LinearIsometryEquiv.apply_symm_apply]
    · rintro ⟨x, hxS, rfl⟩
      have hψx : ψ (x.ofLp 0) = P x := by
        rw [LinearIsometry.toLinearIsometryEquiv_apply, hφ_proj]
      rw [← hψx, LinearIsometryEquiv.symm_apply_apply]
      exact hxS
  have hproj_vol : volume.real (((ℝ ∙ (z₂ - z₁))ᗮ).orthogonalProjectionOnto '' S) = 1 := by
    change volume.real (P '' S) = 1
    rw [← hpre_proj, measureReal_def,
      ψ.symm.measurePreserving.measure_preimage_equiv (f := ψ.symm.toMeasurableEquiv),
      ← measureReal_def, Real.volume_real_Icc_of_le zero_le_one, sub_zero]
  refine ⟨hconv, hnot_cpt, hz₁, hz₂, hvol_top, ?_⟩
  rw [finrank_euclideanSpace_fin, hz_norm, mul_one, hproj_vol, mul_one, hvol_real]
  norm_num

end Witnesses

end Convex
