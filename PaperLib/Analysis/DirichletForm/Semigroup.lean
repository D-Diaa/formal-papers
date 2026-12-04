/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DirichletForm.Form
public import PaperLib.Analysis.Semigroups.SectorialForm.FractionalPower
public import TauCeti.MeasureTheory.Function.Lp.Order

/-!
# Complexification, Contraction Semigroup, and Second Beurling–Deny Criterion

Complexification of closed symmetric nonnegative densely defined real forms on `Lp ℝ 2 μ` to
`PaperLib.SectorialForm.ClosedAccretiveForm (Lp ℂ 2 μ)`, extraction of the real resolvent and real
contraction semigroup, the Second Beurling–Deny Criterion (`[RS78, Thm XIII.51]`), positivity and
sub-Markovianity for `DirichletForm μ`, and concrete `Bool` semigroup/resolvent witnesses.

## Main declarations

* `Analysis.reLpCLM`, `Analysis.imLpCLM`, `Analysis.ofRealLpCLM`, `Analysis.inner_ofRealLpCLM`,
  `Analysis.inner_re_im`: real/imaginary projections and isometric real embedding
  `Lp ℝ 2 μ →L[ℝ] Lp ℂ 2 μ`.
* `Analysis.complexifyDomain`, `Analysis.complexifyForm`, `Analysis.complexifyForm_adjoint`,
  `Analysis.resolventOfForm`, `Analysis.semigroupOfForm`: complexification, adjoint symmetry, and
  real resolvent/semigroup extraction for closed symmetric nonnegative densely defined real forms.
* `Analysis.DirichletForm.complexify`, `Analysis.DirichletForm.complexify_adjoint`,
  `Analysis.DirichletForm.isSelfAdjoint_complexify_operator`,
  `Analysis.DirichletForm.resolvent`, `Analysis.DirichletForm.semigroup`,
  `Analysis.DirichletForm.form_resolvent_add_smul_inner`,
  `Analysis.DirichletForm.inner_resolvent_comm`, `Analysis.DirichletForm.inner_semigroup_comm`,
  `Analysis.DirichletForm.norm_smul_resolvent_le`, `Analysis.DirichletForm.resolvent_sub_resolvent`:
  complexification, self-adjoint associated operator, real resolvent, and real contraction
  semigroup for `DirichletForm μ`.
* `Analysis.unitCutoffLp`, `Analysis.lpUnitIntervalSet`,
  `Analysis.ofRealLpCLM_unitCutoffLp_eq_convexProj`,
  `Analysis.markov_iff_semigroup_mapsTo_unitInterval`,
  `Analysis.DirichletForm.semigroup_nonneg_and_le_one`,
  `Analysis.DirichletForm.semigroup_subMarkov`, `Analysis.DirichletForm.semigroup_nonneg`,
  `Analysis.DirichletForm.resolvent_subMarkov`, `Analysis.DirichletForm.resolvent_nonneg`:
  Second Beurling–Deny Criterion, positivity, and sub-Markovianity.
* `Analysis.boolTwoPoint_semigroup_nonneg`, `Analysis.boolTwoPoint_semigroup_subMarkov`,
  `Analysis.boolPureKilling_resolvent_nonneg`: concrete `[Nontrivial]` witnesses on
  `Lp ℝ 2 (Measure.count : Measure Bool)`.

## Source correspondence

* Reed–Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators* (1978),
  Theorem XIII.51 (Second Beurling–Deny Criterion).
* Fukushima–Oshima–Takeda, *Dirichlet Forms and Symmetric Markov Processes* (2011), Chapter 1.
* Ouhabaz, *Analysis of Heat Equations on Domains* (2005), Chapter 2.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Analysis

section ComplexificationLp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Pointwise real-part continuous linear map `Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ`. -/
@[expose] def reLpCLM : Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ := Complex.reCLM.compLpL 2 μ

/-- Pointwise imaginary-part continuous linear map `Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ`. -/
@[expose] def imLpCLM : Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ := Complex.imCLM.compLpL 2 μ

/-- Isometric real embedding `Lp ℝ 2 μ →L[ℝ] Lp ℂ 2 μ`. -/
@[expose] def ofRealLpCLM : Lp ℝ 2 μ →L[ℝ] Lp ℂ 2 μ := Complex.ofRealCLM.compLpL 2 μ

lemma reLpCLM_coeFn (u : Lp ℂ 2 μ) : (reLpCLM u : X → ℝ) =ᵐ[μ] fun x ↦ (u x).re :=
  Complex.reCLM.coeFn_compLpL u

lemma imLpCLM_coeFn (u : Lp ℂ 2 μ) : (imLpCLM u : X → ℝ) =ᵐ[μ] fun x ↦ (u x).im :=
  Complex.imCLM.coeFn_compLpL u

lemma ofRealLpCLM_coeFn (u : Lp ℝ 2 μ) : (ofRealLpCLM u : X → ℂ) =ᵐ[μ] fun x ↦ (u x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL u

@[simp, grind =]
theorem reLpCLM_ofRealLpCLM (u : Lp ℝ 2 μ) : reLpCLM (ofRealLpCLM u) = u := by
  apply Lp.ext
  filter_upwards [reLpCLM_coeFn (ofRealLpCLM u), ofRealLpCLM_coeFn u] with x h1 h2
  rw [h1, h2, Complex.ofReal_re]

@[simp, grind =]
theorem imLpCLM_ofRealLpCLM (u : Lp ℝ 2 μ) : imLpCLM (ofRealLpCLM u) = 0 := by
  apply Lp.ext
  filter_upwards [imLpCLM_coeFn (ofRealLpCLM u), ofRealLpCLM_coeFn u,
    Lp.coeFn_zero ℝ 2 μ] with x h1 h2 hz
  rw [h1, h2, Complex.ofReal_im, hz, Pi.zero_apply]

theorem eq_ofRealLpCLM_re_add_I_smul_im (u : Lp ℂ 2 μ) :
    u = ofRealLpCLM (reLpCLM u) + Complex.I • ofRealLpCLM (imLpCLM u) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (ofRealLpCLM (reLpCLM u)) (Complex.I • ofRealLpCLM (imLpCLM u)),
    Lp.coeFn_smul Complex.I (ofRealLpCLM (imLpCLM u)),
    ofRealLpCLM_coeFn (reLpCLM u), ofRealLpCLM_coeFn (imLpCLM u),
    reLpCLM_coeFn u, imLpCLM_coeFn u] with x hadd hsm hr hi hur hui
  rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, hr, hi, hur, hui, smul_eq_mul,
    mul_comm Complex.I, Complex.re_add_im]

@[simp]
theorem reLpCLM_smul_complex (c : ℂ) (u : Lp ℂ 2 μ) :
    reLpCLM (c • u) = c.re • reLpCLM u - c.im • imLpCLM u := by
  apply Lp.ext
  filter_upwards [reLpCLM_coeFn (c • u), Lp.coeFn_smul c u,
    Lp.coeFn_sub (c.re • reLpCLM u) (c.im • imLpCLM u),
    Lp.coeFn_smul c.re (reLpCLM u), Lp.coeFn_smul c.im (imLpCLM u),
    reLpCLM_coeFn u, imLpCLM_coeFn u] with x h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, Complex.mul_re, h3, Pi.sub_apply, h4, h5, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, h6, h7]

@[simp]
theorem imLpCLM_smul_complex (c : ℂ) (u : Lp ℂ 2 μ) :
    imLpCLM (c • u) = c.re • imLpCLM u + c.im • reLpCLM u := by
  apply Lp.ext
  filter_upwards [imLpCLM_coeFn (c • u), Lp.coeFn_smul c u,
    Lp.coeFn_add (c.re • imLpCLM u) (c.im • reLpCLM u),
    Lp.coeFn_smul c.re (imLpCLM u), Lp.coeFn_smul c.im (reLpCLM u),
    reLpCLM_coeFn u, imLpCLM_coeFn u] with x h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, Complex.mul_im, h3, Pi.add_apply, h4, h5, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, h6, h7]

lemma ofRealLpCLM_smul_ofReal (r : ℝ) (u : Lp ℝ 2 μ) :
    ofRealLpCLM (r • u) = (r : ℂ) • ofRealLpCLM u := by
  apply Lp.ext
  filter_upwards [ofRealLpCLM_coeFn (r • u), Lp.coeFn_smul r u,
    Lp.coeFn_smul (r : ℂ) (ofRealLpCLM u), ofRealLpCLM_coeFn u] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, h4, smul_eq_mul, Complex.ofReal_mul]

@[simp]
theorem inner_ofRealLpCLM (u v : Lp ℝ 2 μ) :
    ⟪ofRealLpCLM u, ofRealLpCLM v⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) := by
  rw [L2.inner_def, L2.inner_def]
  have hc := (Complex.ofRealCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℝ) u v)).symm
  simp only [Complex.ofRealCLM_apply] at hc
  rw [hc]
  refine integral_congr_ae ?_
  filter_upwards [ofRealLpCLM_coeFn u, ofRealLpCLM_coeFn v] with x hu hv
  rw [hu, hv, RCLike.inner_apply, RCLike.inner_apply]
  simp [mul_comm]

@[simp]
theorem norm_ofRealLpCLM (u : Lp ℝ 2 μ) : ‖ofRealLpCLM u‖ = ‖u‖ := by
  have hsq : ‖ofRealLpCLM u‖ ^ 2 = ‖u‖ ^ 2 := by
    conv_lhs => rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    rw [inner_ofRealLpCLM, RCLike.re_to_complex, Complex.ofReal_re, real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (ofRealLpCLM u), norm_nonneg u]

theorem isometry_ofRealLpCLM : Isometry (ofRealLpCLM (μ := μ)) :=
  AddMonoidHomClass.isometry_of_norm ofRealLpCLM norm_ofRealLpCLM

theorem norm_sq_eq_norm_reLpCLM_sq_add_norm_imLpCLM_sq (u : Lp ℂ 2 μ) :
    ‖u‖ ^ 2 = ‖reLpCLM u‖ ^ 2 + ‖imLpCLM u‖ ^ 2 := by
  conv_lhs => rw [norm_sq_eq_re_inner (𝕜 := ℂ) u]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def,
    L2.inner_def]
  have hint : Integrable (fun x ↦ ⟪u x, u x⟫_ℂ) μ := L2.integrable_inner u u
  rw [RCLike.re_to_complex, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint,
    ← integral_add (L2.integrable_inner (reLpCLM u) (reLpCLM u))
      (L2.integrable_inner (imLpCLM u) (imLpCLM u))]
  refine integral_congr_ae ?_
  filter_upwards [reLpCLM_coeFn u, imLpCLM_coeFn u] with x hr hi
  rw [hr, hi, Complex.reCLM_apply, RCLike.inner_apply, RCLike.inner_apply, RCLike.inner_apply,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, starRingEnd_apply, star_trivial,
    starRingEnd_apply, star_trivial]
  ring

private lemma norm_reLpCLM_le (u : Lp ℂ 2 μ) : ‖reLpCLM u‖ ≤ ‖u‖ := by
  have hsq := norm_sq_eq_norm_reLpCLM_sq_add_norm_imLpCLM_sq u
  nlinarith [norm_nonneg (reLpCLM u), norm_nonneg u, sq_nonneg ‖imLpCLM u‖]

theorem inner_re_im (u v : Lp ℂ 2 μ) :
    ⟪u, v⟫_ℂ = ((⟪reLpCLM u, reLpCLM v⟫_ℝ + ⟪imLpCLM u, imLpCLM v⟫_ℝ : ℝ) : ℂ) +
      Complex.I * ((⟪reLpCLM u, imLpCLM v⟫_ℝ - ⟪imLpCLM u, reLpCLM v⟫_ℝ : ℝ) : ℂ) := by
  conv_lhs => rw [eq_ofRealLpCLM_re_add_I_smul_im u, eq_ofRealLpCLM_re_add_I_smul_im v]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_I,
    inner_ofRealLpCLM]
  apply Complex.ext
  · simp
  · simp; ring

end ComplexificationLp

section ComplexifyAndSecondBeurlingDeny

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The complexified domain `{h | reLpCLM h ∈ D ∧ imLpCLM h ∈ D}` as a complex submodule. -/
@[expose] def complexifyDomain (D : Submodule ℝ (Lp ℝ 2 μ)) : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {h : Lp ℂ 2 μ | reLpCLM h ∈ D ∧ imLpCLM h ∈ D}
  zero_mem' := by simp [D.zero_mem]
  add_mem' hx hy := by simp [D.add_mem hx.1 hy.1, D.add_mem hx.2 hy.2]
  smul_mem' c _ hz := by
    simp only [Set.mem_ofPred_eq, reLpCLM_smul_complex, imLpCLM_smul_complex]
    exact ⟨D.sub_mem (D.smul_mem c.re hz.1) (D.smul_mem c.im hz.2),
      D.add_mem (D.smul_mem c.re hz.2) (D.smul_mem c.im hz.1)⟩

@[simp, grind =]
lemma mem_complexifyDomain {D : Submodule ℝ (Lp ℝ 2 μ)} {h : Lp ℂ 2 μ} :
    h ∈ complexifyDomain D ↔ reLpCLM h ∈ D ∧ imLpCLM h ∈ D := Iff.rfl

private lemma reLpCLM_ofReal_add_I_smul (u v : Lp ℝ 2 μ) :
    reLpCLM (ofRealLpCLM u + Complex.I • ofRealLpCLM v) = u := by
  rw [map_add, reLpCLM_smul_complex, Complex.I_re, Complex.I_im, zero_smul, one_smul,
    reLpCLM_ofRealLpCLM, imLpCLM_ofRealLpCLM, sub_zero, add_zero]

private lemma imLpCLM_ofReal_add_I_smul (u v : Lp ℝ 2 μ) :
    imLpCLM (ofRealLpCLM u + Complex.I • ofRealLpCLM v) = v := by
  rw [map_add, imLpCLM_smul_complex, Complex.I_re, Complex.I_im, zero_smul, one_smul,
    imLpCLM_ofRealLpCLM, reLpCLM_ofRealLpCLM, zero_add, zero_add]

lemma dense_complexifyDomain {D : Submodule ℝ (Lp ℝ 2 μ)}
    (hdense : Dense (D : Set (Lp ℝ 2 μ))) : Dense (complexifyDomain D : Set (Lp ℂ 2 μ)) := by
  intro h
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨u, huD, hu⟩ := Metric.mem_closure_iff.mp (hdense (reLpCLM h)) (ε / 2) (half_pos hε)
  obtain ⟨v, hvD, hv⟩ := Metric.mem_closure_iff.mp (hdense (imLpCLM h)) (ε / 2) (half_pos hε)
  let w : Lp ℂ 2 μ := ofRealLpCLM u + Complex.I • ofRealLpCLM v
  refine ⟨w, by
    rw [SetLike.mem_coe, mem_complexifyDomain, reLpCLM_ofReal_add_I_smul,
      imLpCLM_ofReal_add_I_smul]; exact ⟨huD, hvD⟩, ?_⟩
  rw [dist_eq_norm]
  calc ‖h - w‖ = ‖ofRealLpCLM (reLpCLM h - u) + Complex.I • ofRealLpCLM (imLpCLM h - v)‖ := by
        congr 1
        conv_lhs => rw [eq_ofRealLpCLM_re_add_I_smul_im h]
        simp only [w, map_sub, smul_sub]
        abel
    _ ≤ ‖ofRealLpCLM (reLpCLM h - u)‖ + ‖Complex.I • ofRealLpCLM (imLpCLM h - v)‖ :=
        norm_add_le _ _
    _ = ‖reLpCLM h - u‖ + ‖imLpCLM h - v‖ := by
        rw [norm_smul, Complex.norm_I, one_mul, norm_ofRealLpCLM, norm_ofRealLpCLM]
    _ = dist (reLpCLM h) u + dist (imLpCLM h) v := by rw [dist_eq_norm, dist_eq_norm]
    _ < ε / 2 + ε / 2 := add_lt_add hu hv
    _ = ε := add_halves ε

/-- Sesquilinear form on `complexifyDomain D` induced by a real bilinear form `E` on `D`. -/
@[expose] def complexifySesq {D : Submodule ℝ (Lp ℝ 2 μ)} (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) :
    complexifyDomain D →ₗ[ℂ] complexifyDomain D →ₗ⋆[ℂ] ℂ where
  toFun u :=
    { toFun := fun v ↦
        ((E ⟨reLpCLM u.1, u.2.1⟩ ⟨reLpCLM v.1, v.2.1⟩ +
            E ⟨imLpCLM u.1, u.2.2⟩ ⟨imLpCLM v.1, v.2.2⟩ : ℝ) : ℂ) +
          Complex.I * ((E ⟨imLpCLM u.1, u.2.2⟩ ⟨reLpCLM v.1, v.2.1⟩ -
            E ⟨reLpCLM u.1, u.2.1⟩ ⟨imLpCLM v.1, v.2.2⟩ : ℝ) : ℂ)
      map_add' := fun v₁ v₂ ↦ by
        have hr : (⟨reLpCLM (v₁ + v₂).1, (v₁ + v₂).2.1⟩ : D) =
            ⟨reLpCLM v₁.1, v₁.2.1⟩ + ⟨reLpCLM v₂.1, v₂.2.1⟩ := Subtype.ext (map_add _ _ _)
        have hi : (⟨imLpCLM (v₁ + v₂).1, (v₁ + v₂).2.2⟩ : D) =
            ⟨imLpCLM v₁.1, v₁.2.2⟩ + ⟨imLpCLM v₂.1, v₂.2.2⟩ := Subtype.ext (map_add _ _ _)
        rw [hr, hi]
        simp only [map_add, Complex.ofReal_add, Complex.ofReal_sub]
        ring
      map_smul' := fun c v ↦ by
        have hr : (⟨reLpCLM (c • v).1, (c • v).2.1⟩ : D) =
            c.re • ⟨reLpCLM v.1, v.2.1⟩ - c.im • ⟨imLpCLM v.1, v.2.2⟩ :=
          Subtype.ext (reLpCLM_smul_complex c v.1)
        have hi : (⟨imLpCLM (c • v).1, (c • v).2.2⟩ : D) =
            c.re • ⟨imLpCLM v.1, v.2.2⟩ + c.im • ⟨reLpCLM v.1, v.2.1⟩ :=
          Subtype.ext (imLpCLM_smul_complex c v.1)
        rw [hr, hi]
        simp only [map_sub, map_add, map_smul, smul_eq_mul]
        apply Complex.ext
        · simp [Complex.mul_re]; ring
        · simp [Complex.mul_im]; ring }
  map_add' u₁ u₂ := by
    have hr : (⟨reLpCLM (u₁ + u₂).1, (u₁ + u₂).2.1⟩ : D) =
        ⟨reLpCLM u₁.1, u₁.2.1⟩ + ⟨reLpCLM u₂.1, u₂.2.1⟩ := Subtype.ext (map_add _ _ _)
    have hi : (⟨imLpCLM (u₁ + u₂).1, (u₁ + u₂).2.2⟩ : D) =
        ⟨imLpCLM u₁.1, u₁.2.2⟩ + ⟨imLpCLM u₂.1, u₂.2.2⟩ := Subtype.ext (map_add _ _ _)
    ext v
    change ((E ⟨reLpCLM (u₁ + u₂).1, _⟩ ⟨reLpCLM v.1, v.2.1⟩ +
        E ⟨imLpCLM (u₁ + u₂).1, _⟩ ⟨imLpCLM v.1, v.2.2⟩ : ℝ) : ℂ) +
      Complex.I * ((E ⟨imLpCLM (u₁ + u₂).1, _⟩ ⟨reLpCLM v.1, v.2.1⟩ -
        E ⟨reLpCLM (u₁ + u₂).1, _⟩ ⟨imLpCLM v.1, v.2.2⟩ : ℝ) : ℂ) = _
    rw [hr, hi]
    simp only [map_add, LinearMap.add_apply, Complex.ofReal_add, Complex.ofReal_sub]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    ring
  map_smul' c u := by
    have hr : (⟨reLpCLM (c • u).1, (c • u).2.1⟩ : D) =
        c.re • ⟨reLpCLM u.1, u.2.1⟩ - c.im • ⟨imLpCLM u.1, u.2.2⟩ :=
      Subtype.ext (reLpCLM_smul_complex c u.1)
    have hi : (⟨imLpCLM (c • u).1, (c • u).2.2⟩ : D) =
        c.re • ⟨imLpCLM u.1, u.2.2⟩ + c.im • ⟨reLpCLM u.1, u.2.1⟩ :=
      Subtype.ext (imLpCLM_smul_complex c u.1)
    ext v
    change ((E ⟨reLpCLM (c • u).1, _⟩ ⟨reLpCLM v.1, v.2.1⟩ +
        E ⟨imLpCLM (c • u).1, _⟩ ⟨imLpCLM v.1, v.2.2⟩ : ℝ) : ℂ) +
      Complex.I * ((E ⟨imLpCLM (c • u).1, _⟩ ⟨reLpCLM v.1, v.2.1⟩ -
        E ⟨reLpCLM (c • u).1, _⟩ ⟨imLpCLM v.1, v.2.2⟩ : ℝ) : ℂ) = _
    rw [hr, hi]
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    apply Complex.ext
    · simp [Complex.mul_re]; ring
    · simp [Complex.mul_im]; ring

lemma complexifySesq_apply {D : Submodule ℝ (Lp ℝ 2 μ)} (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ)
    (u v : complexifyDomain D) :
    complexifySesq E u v =
      ((E ⟨reLpCLM u.1, u.2.1⟩ ⟨reLpCLM v.1, v.2.1⟩ +
          E ⟨imLpCLM u.1, u.2.2⟩ ⟨imLpCLM v.1, v.2.2⟩ : ℝ) : ℂ) +
        Complex.I * ((E ⟨imLpCLM u.1, u.2.2⟩ ⟨reLpCLM v.1, v.2.1⟩ -
          E ⟨reLpCLM u.1, u.2.1⟩ ⟨imLpCLM v.1, v.2.2⟩ : ℝ) : ℂ) := rfl

lemma complexifySesq_re_self {D : Submodule ℝ (Lp ℝ 2 μ)} (E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ)
    (u : complexifyDomain D) :
    (complexifySesq E u u).re =
      E ⟨reLpCLM u.1, u.2.1⟩ ⟨reLpCLM u.1, u.2.1⟩ +
        E ⟨imLpCLM u.1, u.2.2⟩ ⟨imLpCLM u.1, u.2.2⟩ := by
  rw [complexifySesq_apply]
  simp

lemma complexifyForm_bound {D : Submodule ℝ (Lp ℝ 2 μ)} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hsymm : ∀ u v : D, E u v = E v u) (hnonneg : ∀ u : D, 0 ≤ E u u)
    (u v : complexifyDomain D) :
    ‖complexifySesq E u v‖ ≤
      1 * Real.sqrt ((complexifySesq E u u).re + ‖(u : Lp ℂ 2 μ)‖ ^ 2) *
        Real.sqrt ((complexifySesq E v v).re + ‖(v : Lp ℂ 2 μ)‖ ^ 2) := by
  rw [one_mul]
  by_cases huv : complexifySesq E u v = 0
  · rw [huv, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · set z := complexifySesq E u v
    set ζ : ℂ := star z / (‖z‖ : ℂ)
    have hζ_norm : ‖ζ‖ = 1 := by
      rw [norm_div, norm_star, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr huv)]
    have hre_norm : ‖z‖ = (complexifySesq E (ζ • u) v).re := by
      have h1 : complexifySesq E (ζ • u) v = ζ * z := by
        rw [DFunLike.congr_fun (map_smul (complexifySesq E) ζ u) v, LinearMap.smul_apply,
          smul_eq_mul]
      have hmul : ζ * z = (‖z‖ : ℂ) := by
        calc ζ * z = (star z * z) / (‖z‖ : ℂ) := by dsimp only [ζ]; ring
          _ = ((‖z‖ : ℂ) * (‖z‖ : ℂ)) / (‖z‖ : ℂ) := by
              rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, sq, Complex.ofReal_mul]
          _ = (‖z‖ : ℂ) :=
              mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr huv))
      rw [h1, hmul, Complex.ofReal_re]
    have hζ_diag : (complexifySesq E (ζ • u) (ζ • u)).re = (complexifySesq E u u).re := by
      have h1 : complexifySesq E (ζ • u) (ζ • u) =
          ζ * (starRingEnd ℂ ζ * complexifySesq E u u) := by
        rw [DFunLike.congr_fun (map_smul (complexifySesq E) ζ u) (ζ • u), LinearMap.smul_apply,
          map_smulₛₗ, smul_eq_mul, smul_eq_mul]
      rw [h1, ← mul_assoc, mul_comm ζ (starRingEnd ℂ ζ), Complex.conj_mul',
        ← Complex.ofReal_pow, hζ_norm, one_pow, Complex.ofReal_one, one_mul]
    have hre_bound : ((complexifySesq E (ζ • u) v).re) ^ 2 ≤
        (complexifySesq E (ζ • u) (ζ • u)).re * (complexifySesq E v v).re := by
      rw [complexifySesq_apply, complexifySesq_re_self, complexifySesq_re_self]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, one_mul, sub_zero]
      set a₁ := E ⟨reLpCLM (ζ • u).1, (ζ • u).2.1⟩ ⟨reLpCLM v.1, v.2.1⟩
      set a₂ := E ⟨imLpCLM (ζ • u).1, (ζ • u).2.2⟩ ⟨imLpCLM v.1, v.2.2⟩
      set p₁ := E ⟨reLpCLM (ζ • u).1, (ζ • u).2.1⟩ ⟨reLpCLM (ζ • u).1, (ζ • u).2.1⟩
      set p₂ := E ⟨imLpCLM (ζ • u).1, (ζ • u).2.2⟩ ⟨imLpCLM (ζ • u).1, (ζ • u).2.2⟩
      set q₁ := E ⟨reLpCLM v.1, v.2.1⟩ ⟨reLpCLM v.1, v.2.1⟩
      set q₂ := E ⟨imLpCLM v.1, v.2.2⟩ ⟨imLpCLM v.1, v.2.2⟩
      have hcs1 : a₁ ^ 2 ≤ p₁ * q₁ := form_sq_le_mul hsymm hnonneg _ _
      have hcs2 : a₂ ^ 2 ≤ p₂ * q₂ := form_sq_le_mul hsymm hnonneg _ _
      have hp₁ : 0 ≤ p₁ := hnonneg _
      have hp₂ : 0 ≤ p₂ := hnonneg _
      have hq₁ : 0 ≤ q₁ := hnonneg _
      have hq₂ : 0 ≤ q₂ := hnonneg _
      have hcross : 2 * (a₁ * a₂) ≤ p₁ * q₂ + p₂ * q₁ := by
        have h12 : (2 * a₁ * a₂) ^ 2 ≤ (p₁ * q₂ + p₂ * q₁) ^ 2 := by
          calc (2 * a₁ * a₂) ^ 2 = 4 * a₁ ^ 2 * a₂ ^ 2 := by ring
            _ ≤ 4 * (p₁ * q₁) * (p₂ * q₂) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hcs1 (by norm_num)) hcs2 (sq_nonneg _)
                  (mul_nonneg (by norm_num) (mul_nonneg hp₁ hq₁))
            _ = 4 * (p₁ * q₂) * (p₂ * q₁) := by ring
            _ ≤ (p₁ * q₂ + p₂ * q₁) ^ 2 := by nlinarith [sq_nonneg (p₁ * q₂ - p₂ * q₁)]
        nlinarith [mul_nonneg hp₁ hq₂, mul_nonneg hp₂ hq₁]
      nlinarith
    rw [hζ_diag] at hre_bound
    have hu_nn : 0 ≤ (complexifySesq E u u).re := by
      rw [complexifySesq_re_self]; exact add_nonneg (hnonneg _) (hnonneg _)
    have hv_nn : 0 ≤ (complexifySesq E v v).re := by
      rw [complexifySesq_re_self]; exact add_nonneg (hnonneg _) (hnonneg _)
    have hsq : ‖z‖ ^ 2 ≤
        ((complexifySesq E u u).re + ‖(u : Lp ℂ 2 μ)‖ ^ 2) *
        ((complexifySesq E v v).re + ‖(v : Lp ℂ 2 μ)‖ ^ 2) := by
      rw [hre_norm]
      exact hre_bound.trans (mul_le_mul (le_add_of_nonneg_right (sq_nonneg _))
        (le_add_of_nonneg_right (sq_nonneg _)) hv_nn (add_nonneg hu_nn (sq_nonneg _)))
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg z), Real.sqrt_mul (add_nonneg hu_nn (sq_nonneg _))] at hsqrt
    exact hsqrt

lemma complexifyForm_isClosed {D : Submodule ℝ (Lp ℝ 2 μ)} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hnonneg : ∀ u : D, 0 ≤ E u u) (hcomplete : IsFormComplete E)
    (u : ℕ → complexifyDomain D)
    (hu : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      (complexifySesq E (u m - u n) (u m - u n)).re +
        ‖((u m - u n : complexifyDomain D) : Lp ℂ 2 μ)‖ ^ 2 < ε) :
    ∃ v : complexifyDomain D, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      (complexifySesq E (u n - v) (u n - v)).re +
        ‖((u n - v : complexifyDomain D) : Lp ℂ 2 μ)‖ ^ 2 < ε := by
  have hsplit : ∀ w : complexifyDomain D,
      (complexifySesq E w w).re + ‖(w : Lp ℂ 2 μ)‖ ^ 2 =
        (‖reLpCLM w.1‖ ^ 2 + E ⟨reLpCLM w.1, w.2.1⟩ ⟨reLpCLM w.1, w.2.1⟩) +
        (‖imLpCLM w.1‖ ^ 2 + E ⟨imLpCLM w.1, w.2.2⟩ ⟨imLpCLM w.1, w.2.2⟩) := fun w ↦ by
    rw [complexifySesq_re_self, norm_sq_eq_norm_reLpCLM_sq_add_norm_imLpCLM_sq]; ring
  let sr : ℕ → D := fun n ↦ ⟨reLpCLM (u n).1, (u n).2.1⟩
  let si : ℕ → D := fun n ↦ ⟨imLpCLM (u n).1, (u n).2.2⟩
  have hdiff : ∀ m n : ℕ,
      (complexifySesq E (u m - u n) (u m - u n)).re +
        ‖((u m - u n : complexifyDomain D) : Lp ℂ 2 μ)‖ ^ 2 =
        (‖(sr m : Lp ℝ 2 μ) - (sr n : Lp ℝ 2 μ)‖ ^ 2 + E (sr m - sr n) (sr m - sr n)) +
        (‖(si m : Lp ℝ 2 μ) - (si n : Lp ℝ 2 μ)‖ ^ 2 + E (si m - si n) (si m - si n)) := by
    intro m n
    rw [hsplit]
    have hr : (⟨reLpCLM (u m - u n).1, (u m - u n).2.1⟩ : D) = sr m - sr n :=
      Subtype.ext (map_sub reLpCLM _ _)
    have hi : (⟨imLpCLM (u m - u n).1, (u m - u n).2.2⟩ : D) = si m - si n :=
      Subtype.ext (map_sub imLpCLM _ _)
    have hre_v : reLpCLM (u m - u n).1 = (sr m : Lp ℝ 2 μ) - (sr n : Lp ℝ 2 μ) :=
      congrArg Subtype.val hr
    have him_v : imLpCLM (u m - u n).1 = (si m : Lp ℝ 2 μ) - (si n : Lp ℝ 2 μ) :=
      congrArg Subtype.val hi
    rw [hr, hi, hre_v, him_v]
  have hcr : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ‖(sr m : Lp ℝ 2 μ) - (sr n : Lp ℝ 2 μ)‖ ^ 2 + E (sr m - sr n) (sr m - sr n) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h := hN m hm n hn
    rw [hdiff] at h
    exact lt_of_le_of_lt (le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (hnonneg _))) h
  have hci : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ‖(si m : Lp ℝ 2 μ) - (si n : Lp ℝ 2 μ)‖ ^ 2 + E (si m - si n) (si m - si n) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h := hN m hm n hn
    rw [hdiff] at h
    exact lt_of_le_of_lt (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (hnonneg _))) h
  obtain ⟨vr, hvr⟩ := hcomplete sr hcr
  obtain ⟨vi, hvi⟩ := hcomplete si hci
  let vLp : Lp ℂ 2 μ := ofRealLpCLM vr.1 + Complex.I • ofRealLpCLM vi.1
  let v : complexifyDomain D := ⟨vLp, by
    rw [mem_complexifyDomain, reLpCLM_ofReal_add_I_smul, imLpCLM_ofReal_add_I_smul]
    exact ⟨vr.2, vi.2⟩⟩
  refine ⟨v, fun ε hε ↦ ?_⟩
  rw [Metric.tendsto_atTop] at hvr hvi
  obtain ⟨Nr, hNr⟩ := hvr (ε / 2) (half_pos hε)
  obtain ⟨Ni, hNi⟩ := hvi (ε / 2) (half_pos hε)
  refine ⟨max Nr Ni, fun n hn ↦ ?_⟩
  rw [hsplit (u n - v)]
  have hre_sub : (⟨reLpCLM (u n - v).1, (u n - v).2.1⟩ : D) = sr n - vr :=
    Subtype.ext (by
      change reLpCLM ((u n).1 - vLp) = sr n - vr.1
      rw [map_sub, reLpCLM_ofReal_add_I_smul])
  have him_sub : (⟨imLpCLM (u n - v).1, (u n - v).2.2⟩ : D) = si n - vi :=
    Subtype.ext (by
      change imLpCLM ((u n).1 - vLp) = si n - vi.1
      rw [map_sub, imLpCLM_ofReal_add_I_smul])
  have hre_v : reLpCLM (u n - v).1 = (sr n : Lp ℝ 2 μ) - (vr : Lp ℝ 2 μ) :=
    congrArg Subtype.val hre_sub
  have him_v : imLpCLM (u n - v).1 = (si n : Lp ℝ 2 μ) - (vi : Lp ℝ 2 μ) :=
    congrArg Subtype.val him_sub
  rw [hre_sub, him_sub, hre_v, him_v]
  have h1 := hNr n (le_trans (le_max_left _ _) hn)
  have h2 := hNi n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (sq_nonneg _) (hnonneg _))] at h1 h2
  linarith

/-- Complexification of any closed symmetric nonnegative densely defined real form `(D, E)`
to a `PaperLib.SectorialForm.ClosedAccretiveForm (Lp ℂ 2 μ)` with `continuityConst = 1`. -/
@[expose] def complexifyForm {D : Submodule ℝ (Lp ℝ 2 μ)} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hdense : Dense (D : Set (Lp ℝ 2 μ))) (hsymm : ∀ u v : D, E u v = E v u)
    (hnonneg : ∀ u : D, 0 ≤ E u u) (hcomplete : IsFormComplete E) :
    PaperLib.SectorialForm.ClosedAccretiveForm (Lp ℂ 2 μ) where
  domain := complexifyDomain D
  dense_domain := dense_complexifyDomain hdense
  form := complexifySesq E
  accretive u := by rw [complexifySesq_re_self]; exact add_nonneg (hnonneg _) (hnonneg _)
  continuityConst := 1
  continuityConst_pos := one_pos
  continuous_bound := complexifyForm_bound hsymm hnonneg
  isClosed_form := complexifyForm_isClosed hnonneg hcomplete

@[simp, grind =]
theorem complexifyForm_domain {D : Submodule ℝ (Lp ℝ 2 μ)} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hdense : Dense (D : Set (Lp ℝ 2 μ))) (hsymm : ∀ u v : D, E u v = E v u)
    (hnonneg : ∀ u : D, 0 ≤ E u u) (hcomplete : IsFormComplete E) :
    (complexifyForm hdense hsymm hnonneg hcomplete).domain = complexifyDomain D := rfl

@[grind =]
theorem complexifyForm_apply {D : Submodule ℝ (Lp ℝ 2 μ)} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hdense : Dense (D : Set (Lp ℝ 2 μ))) (hsymm : ∀ u v : D, E u v = E v u)
    (hnonneg : ∀ u : D, 0 ≤ E u u) (hcomplete : IsFormComplete E)
    (u v : (complexifyForm hdense hsymm hnonneg hcomplete).domain) :
    (complexifyForm hdense hsymm hnonneg hcomplete).form u v =
      ((E ⟨reLpCLM u.1, u.2.1⟩ ⟨reLpCLM v.1, v.2.1⟩ +
          E ⟨imLpCLM u.1, u.2.2⟩ ⟨imLpCLM v.1, v.2.2⟩ : ℝ) : ℂ) +
        Complex.I * ((E ⟨imLpCLM u.1, u.2.2⟩ ⟨reLpCLM v.1, v.2.1⟩ -
          E ⟨reLpCLM u.1, u.2.1⟩ ⟨imLpCLM v.1, v.2.2⟩ : ℝ) : ℂ) := by
  exact complexifySesq_apply E ⟨u.1, u.2⟩ ⟨v.1, v.2⟩

private lemma closedAccretiveForm_ext {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {a b : PaperLib.SectorialForm.ClosedAccretiveForm H}
    (hdom : a.domain = b.domain) (hform : HEq a.form b.form)
    (hc : a.continuityConst = b.continuityConst) : a = b := by
  cases a; cases b; cases hdom; cases hform; cases hc; rfl

theorem complexifyForm_adjoint {D : Submodule ℝ (Lp ℝ 2 μ)} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hdense : Dense (D : Set (Lp ℝ 2 μ))) (hsymm : ∀ u v : D, E u v = E v u)
    (hnonneg : ∀ u : D, 0 ≤ E u u) (hcomplete : IsFormComplete E) :
    (complexifyForm hdense hsymm hnonneg hcomplete).adjoint =
      complexifyForm hdense hsymm hnonneg hcomplete := by
  set a := complexifyForm hdense hsymm hnonneg hcomplete
  refine closedAccretiveForm_ext a.adjoint_domain ?_ a.adjoint_continuityConst
  refine heq_of_eq (LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_)
  rw [a.adjoint_form_apply]
  let u' : complexifyDomain D := ⟨u.1, u.2⟩
  let v' : complexifyDomain D := ⟨v.1, v.2⟩
  change star (complexifySesq E v' u') = complexifySesq E u' v'
  rw [complexifySesq_apply, complexifySesq_apply]
  have h1 := hsymm ⟨reLpCLM v'.1, v'.2.1⟩ ⟨reLpCLM u'.1, u'.2.1⟩
  have h2 := hsymm ⟨imLpCLM v'.1, v'.2.2⟩ ⟨imLpCLM u'.1, u'.2.2⟩
  have h3 := hsymm ⟨imLpCLM v'.1, v'.2.2⟩ ⟨reLpCLM u'.1, u'.2.1⟩
  have h4 := hsymm ⟨reLpCLM v'.1, v'.2.1⟩ ⟨imLpCLM u'.1, u'.2.2⟩
  apply Complex.ext
  · simp only [Complex.star_def, Complex.conj_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero,
      add_zero, h1, h2]
  · simp only [Complex.star_def, Complex.conj_im, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add,
      h3, h4]
    ring

private lemma imLpCLM_complexifyForm_resolvent {D : Submodule ℝ (Lp ℝ 2 μ)}
    {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} (hdense : Dense (D : Set (Lp ℝ 2 μ)))
    (hsymm : ∀ u v : D, E u v = E v u) (hnonneg : ∀ u : D, 0 ≤ E u u)
    (hcomplete : IsFormComplete E) {β : ℝ} (hβ : 0 < β) (f : Lp ℝ 2 μ) :
    imLpCLM ((complexifyForm hdense hsymm hnonneg hcomplete).resolvent hβ (ofRealLpCLM f)) = 0 := by
  set a := complexifyForm hdense hsymm hnonneg hcomplete
  set w := a.resolvent hβ (ofRealLpCLM f)
  have hw_dom : w ∈ a.domain := a.resolvent_mem_domain hβ (ofRealLpCLM f)
  have hwi_mem : ofRealLpCLM (imLpCLM w) ∈ a.domain := by
    rw [complexifyForm_domain, mem_complexifyDomain, reLpCLM_ofRealLpCLM, imLpCLM_ofRealLpCLM]
    exact ⟨hw_dom.2, D.zero_mem⟩
  have hvar := congrArg Complex.im
    (a.form_resolvent_add_smul_inner hβ (ofRealLpCLM f) ⟨ofRealLpCLM (imLpCLM w), hwi_mem⟩)
  rw [Complex.add_im, complexifyForm_apply] at hvar
  have hre_psi : (⟨reLpCLM (ofRealLpCLM (imLpCLM w)), hwi_mem.1⟩ : D) =
      ⟨imLpCLM w, hw_dom.2⟩ := Subtype.ext (reLpCLM_ofRealLpCLM _)
  have him_psi : (⟨imLpCLM (ofRealLpCLM (imLpCLM w)), hwi_mem.2⟩ : D) = 0 :=
    Subtype.ext (imLpCLM_ofRealLpCLM _)
  have hform_im : (((E ⟨reLpCLM w, hw_dom.1⟩ ⟨reLpCLM (ofRealLpCLM (imLpCLM w)), hwi_mem.1⟩ +
        E ⟨imLpCLM w, hw_dom.2⟩ ⟨imLpCLM (ofRealLpCLM (imLpCLM w)), hwi_mem.2⟩ : ℝ) : ℂ) +
      Complex.I * ((E ⟨imLpCLM w, hw_dom.2⟩ ⟨reLpCLM (ofRealLpCLM (imLpCLM w)), hwi_mem.1⟩ -
        E ⟨reLpCLM w, hw_dom.1⟩ ⟨imLpCLM (ofRealLpCLM (imLpCLM w)), hwi_mem.2⟩ : ℝ) : ℂ)).im =
      E ⟨imLpCLM w, hw_dom.2⟩ ⟨imLpCLM w, hw_dom.2⟩ := by
    rw [hre_psi, him_psi, map_zero, map_zero]
    simp
  have hin_w : (⟪ofRealLpCLM (imLpCLM w), w⟫_ℂ).im = ‖imLpCLM w‖ ^ 2 := by
    rw [inner_re_im, reLpCLM_ofRealLpCLM, imLpCLM_ofRealLpCLM, real_inner_self_eq_norm_sq]
    simp only [inner_zero_left, add_zero, sub_zero, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_add, Complex.ofReal_re]
  have hin_f : (⟪ofRealLpCLM (imLpCLM w), ofRealLpCLM f⟫_ℂ).im = 0 := by
    rw [inner_ofRealLpCLM, Complex.ofReal_im]
  rw [hform_im, Complex.im_ofReal_mul, hin_w, hin_f] at hvar
  have hsq : ‖imLpCLM w‖ ^ 2 ≤ 0 := by nlinarith [hnonneg ⟨imLpCLM w, hw_dom.2⟩]
  have hnorm0 : ‖imLpCLM w‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (imLpCLM w)]) (norm_nonneg _)
  exact norm_eq_zero.mp hnorm0

private lemma imLpCLM_complexifyForm_semigroup {D : Submodule ℝ (Lp ℝ 2 μ)}
    {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} (hdense : Dense (D : Set (Lp ℝ 2 μ)))
    (hsymm : ∀ u v : D, E u v = E v u) (hnonneg : ∀ u : D, 0 ≤ E u u)
    (hcomplete : IsFormComplete E) (t : ℝ≥0) (f : Lp ℝ 2 μ) :
    imLpCLM ((complexifyForm hdense hsymm hnonneg hcomplete).semigroup t (ofRealLpCLM f)) = 0 := by
  set a := complexifyForm hdense hsymm hnonneg hcomplete
  let C : Set (Lp ℂ 2 μ) := {h | imLpCLM h = 0}
  have hCc : IsClosed C := isClosed_eq imLpCLM.continuous continuous_const
  have hCconv : Convex ℝ C := fun x hx y hy a b _ _ _ ↦ by
    have h1 : a • x = (a : ℂ) • x := (RCLike.real_smul_eq_coe_smul (K := ℂ) a x).symm
    have h2 : b • y = (b : ℂ) • y := (RCLike.real_smul_eq_coe_smul (K := ℂ) b y).symm
    change imLpCLM (a • x + b • y) = 0
    rw [h1, h2, map_add, imLpCLM_smul_complex, imLpCLM_smul_complex, hx, hy]
    simp
  have hmaps : ∀ t : ℝ≥0, MapsTo (a.semigroup t) C C :=
    (a.mapsTo_semigroup_iff_mapsTo_smul_resolvent hCc hCconv).mpr fun β hβ h hh ↦ by
      change imLpCLM ((β : ℂ) • a.resolvent hβ h) = 0
      have h_eq : h = ofRealLpCLM (reLpCLM h) := by
        conv_lhs => rw [eq_ofRealLpCLM_re_add_I_smul_im h, hh, map_zero, smul_zero, add_zero]
      rw [h_eq, imLpCLM_smul_complex, imLpCLM_complexifyForm_resolvent]
      simp
  exact hmaps t (imLpCLM_ofRealLpCLM f)

/-- The real resolvent `Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ` extracted from `complexifyForm`. -/
def resolventOfForm {D : Submodule ℝ (Lp ℝ 2 μ)} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hdense : Dense (D : Set (Lp ℝ 2 μ))) (hsymm : ∀ u v : D, E u v = E v u)
    (hnonneg : ∀ u : D, 0 ≤ E u u) (hcomplete : IsFormComplete E)
    {β : ℝ} (hβ : 0 < β) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        reLpCLM ((complexifyForm hdense hsymm hnonneg hcomplete).resolvent hβ (ofRealLpCLM f))
      map_add' := fun f g ↦ by simp only [map_add]
      map_smul' := fun c f ↦ by
        rw [ofRealLpCLM_smul_ofReal, map_smul, reLpCLM_smul_complex, Complex.ofReal_re,
          Complex.ofReal_im, zero_smul, sub_zero, RingHom.id_apply] }
    β⁻¹ fun f ↦ by
      have hnorm := ((complexifyForm hdense hsymm hnonneg hcomplete).resolvent hβ).le_opNorm
        (ofRealLpCLM f)
      have hbd := (complexifyForm hdense hsymm hnonneg hcomplete).norm_resolvent_le hβ
      calc ‖reLpCLM ((complexifyForm hdense hsymm hnonneg hcomplete).resolvent hβ
            (ofRealLpCLM f))‖
          ≤ ‖(complexifyForm hdense hsymm hnonneg hcomplete).resolvent hβ (ofRealLpCLM f)‖ :=
            norm_reLpCLM_le _
        _ ≤ ‖(complexifyForm hdense hsymm hnonneg hcomplete).resolvent hβ‖ * ‖ofRealLpCLM f‖ :=
            hnorm
        _ ≤ β⁻¹ * ‖f‖ := by
            rw [norm_ofRealLpCLM]; exact mul_le_mul_of_nonneg_right hbd (norm_nonneg f)

@[simp]
theorem ofRealLpCLM_resolventOfForm {D : Submodule ℝ (Lp ℝ 2 μ)} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hdense : Dense (D : Set (Lp ℝ 2 μ))) (hsymm : ∀ u v : D, E u v = E v u)
    (hnonneg : ∀ u : D, 0 ≤ E u u) (hcomplete : IsFormComplete E)
    {β : ℝ} (hβ : 0 < β) (f : Lp ℝ 2 μ) :
    ofRealLpCLM (resolventOfForm hdense hsymm hnonneg hcomplete hβ f) =
      (complexifyForm hdense hsymm hnonneg hcomplete).resolvent hβ (ofRealLpCLM f) := by
  change ofRealLpCLM (reLpCLM _) = _
  conv_rhs =>
    rw [eq_ofRealLpCLM_re_add_I_smul_im
      ((complexifyForm hdense hsymm hnonneg hcomplete).resolvent hβ (ofRealLpCLM f)),
      imLpCLM_complexifyForm_resolvent, map_zero, smul_zero, add_zero]

/-- The real contraction semigroup on `Lp ℝ 2 μ` extracted from `complexifyForm`. -/
def semigroupOfForm {D : Submodule ℝ (Lp ℝ 2 μ)} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hdense : Dense (D : Set (Lp ℝ 2 μ))) (hsymm : ∀ u v : D, E u v = E v u)
    (hnonneg : ∀ u : D, 0 ≤ E u u) (hcomplete : IsFormComplete E) :
    TauCeti.Semigroups.ContractionSemigroup (Lp ℝ 2 μ) where
  toFun t := LinearMap.mkContinuous
    { toFun := fun f ↦
        reLpCLM ((complexifyForm hdense hsymm hnonneg hcomplete).semigroup t (ofRealLpCLM f))
      map_add' := fun f g ↦ by simp only [map_add]
      map_smul' := fun c f ↦ by
        let a := complexifyForm hdense hsymm hnonneg hcomplete
        let St := a.semigroup.toStronglyContinuousSemigroup.complexLinearOperator
          a.isComplexLinear_semigroup t
        have hSt (x : Lp ℂ 2 μ) : a.semigroup t x = St x := by
          rw [← TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
            ← a.semigroup.toStronglyContinuousSemigroup.complexLinearOperator_apply
              a.isComplexLinear_semigroup t]
        change reLpCLM (a.semigroup t (ofRealLpCLM (c • f))) =
          c • reLpCLM (a.semigroup t (ofRealLpCLM f))
        rw [hSt, hSt, ofRealLpCLM_smul_ofReal, St.map_smul, reLpCLM_smul_complex,
          Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero] }
    1 fun f ↦ by
      rw [one_mul]
      have hc := ((complexifyForm hdense hsymm hnonneg hcomplete).semigroup t).le_opNorm
        (ofRealLpCLM f)
      have hb := (complexifyForm hdense hsymm hnonneg hcomplete).semigroup.contracting t
      have hmul := mul_le_mul_of_nonneg_right hb (norm_nonneg (ofRealLpCLM f))
      rw [one_mul] at hmul
      exact ((norm_reLpCLM_le _).trans (hc.trans hmul)).trans_eq (norm_ofRealLpCLM f)
  map_zero' := by
    ext1 f
    change reLpCLM ((complexifyForm hdense hsymm hnonneg hcomplete).semigroup 0 (ofRealLpCLM f)) = f
    rw [← TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply]
    simp only [TauCeti.Semigroups.StronglyContinuousSemigroup.map_zero,
      ContinuousLinearMap.id_apply, reLpCLM_ofRealLpCLM]
  map_add' s t := by
    ext1 f
    change reLpCLM ((complexifyForm hdense hsymm hnonneg hcomplete).semigroup (s + t)
        (ofRealLpCLM f)) =
      reLpCLM ((complexifyForm hdense hsymm hnonneg hcomplete).semigroup s
        (ofRealLpCLM (reLpCLM ((complexifyForm hdense hsymm hnonneg hcomplete).semigroup t
          (ofRealLpCLM f)))))
    have heq : ofRealLpCLM (reLpCLM ((complexifyForm hdense hsymm hnonneg hcomplete).semigroup t
        (ofRealLpCLM f))) =
        (complexifyForm hdense hsymm hnonneg hcomplete).semigroup t (ofRealLpCLM f) := by
      conv_rhs =>
        rw [eq_ofRealLpCLM_re_add_I_smul_im
          ((complexifyForm hdense hsymm hnonneg hcomplete).semigroup t (ofRealLpCLM f)),
          imLpCLM_complexifyForm_semigroup, map_zero, smul_zero, add_zero]
    rw [heq]
    have hadd := ((complexifyForm hdense hsymm hnonneg
      hcomplete).semigroup.toStronglyContinuousSemigroup).map_add s t
    have hcomp := DFunLike.congr_fun hadd (ofRealLpCLM f)
    simp only [ContinuousLinearMap.comp_apply,
      TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply] at hcomp
    rw [hcomp]
  continuousAt_zero' f := by
    have hc := (complexifyForm hdense hsymm hnonneg
      hcomplete).semigroup.toStronglyContinuousSemigroup.continuousAt_zero (ofRealLpCLM f)
    convert reLpCLM.continuous.continuousAt.comp hc using 1
    simp only [Function.comp_def]
    rfl
  contracting t := LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp]
theorem ofRealLpCLM_semigroupOfForm {D : Submodule ℝ (Lp ℝ 2 μ)} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}
    (hdense : Dense (D : Set (Lp ℝ 2 μ))) (hsymm : ∀ u v : D, E u v = E v u)
    (hnonneg : ∀ u : D, 0 ≤ E u u) (hcomplete : IsFormComplete E)
    (t : ℝ≥0) (f : Lp ℝ 2 μ) :
    ofRealLpCLM (semigroupOfForm hdense hsymm hnonneg hcomplete t f) =
      (complexifyForm hdense hsymm hnonneg hcomplete).semigroup t (ofRealLpCLM f) := by
  change ofRealLpCLM (reLpCLM _) = _
  conv_rhs =>
    rw [eq_ofRealLpCLM_re_add_I_smul_im
      ((complexifyForm hdense hsymm hnonneg hcomplete).semigroup t (ofRealLpCLM f)),
      imLpCLM_complexifyForm_semigroup, map_zero, smul_zero, add_zero]

/-! ### Dirichlet form complexification, resolvent, and semigroup API -/

namespace DirichletForm

/-- The complexification of a `DirichletForm μ` as a
`PaperLib.SectorialForm.ClosedAccretiveForm`. -/
@[expose] def complexify (Q : DirichletForm μ) :
    PaperLib.SectorialForm.ClosedAccretiveForm (Lp ℂ 2 μ) :=
  complexifyForm Q.dense_domain Q.symm Q.nonneg Q.complete

@[simp, grind =]
lemma complexify_domain (Q : DirichletForm μ) :
    Q.complexify.domain = complexifyDomain Q.domain := rfl

lemma mem_complexify_domain (Q : DirichletForm μ) (h : Lp ℂ 2 μ) :
    h ∈ Q.complexify.domain ↔ reLpCLM h ∈ Q.domain ∧ imLpCLM h ∈ Q.domain := Iff.rfl

@[grind =]
lemma complexify_form_apply (Q : DirichletForm μ) (u v : Q.complexify.domain) :
    Q.complexify.form u v =
      ((Q.form ⟨reLpCLM u.1, u.2.1⟩ ⟨reLpCLM v.1, v.2.1⟩ +
          Q.form ⟨imLpCLM u.1, u.2.2⟩ ⟨imLpCLM v.1, v.2.2⟩ : ℝ) : ℂ) +
        Complex.I * ((Q.form ⟨imLpCLM u.1, u.2.2⟩ ⟨reLpCLM v.1, v.2.1⟩ -
          Q.form ⟨reLpCLM u.1, u.2.1⟩ ⟨imLpCLM v.1, v.2.2⟩ : ℝ) : ℂ) := rfl

@[simp, grind =]
lemma complexify_continuityConst (Q : DirichletForm μ) : Q.complexify.continuityConst = 1 := rfl

@[simp]
theorem complexify_adjoint (Q : DirichletForm μ) : Q.complexify.adjoint = Q.complexify :=
  complexifyForm_adjoint Q.dense_domain Q.symm Q.nonneg Q.complete

theorem isSelfAdjoint_complexify_operator (Q : DirichletForm μ) :
    IsSelfAdjoint Q.complexify.operator :=
  Q.complexify.isSelfAdjoint_operator Q.complexify_adjoint

/-- The real resolvent `(L + β I)⁻¹ : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ` for `β > 0`. -/
def resolvent (Q : DirichletForm μ) {β : ℝ} (hβ : 0 < β) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  resolventOfForm Q.dense_domain Q.symm Q.nonneg Q.complete hβ

/-- The real contraction semigroup `e^{-t L}` on `Lp ℝ 2 μ`. -/
def semigroup (Q : DirichletForm μ) : TauCeti.Semigroups.ContractionSemigroup (Lp ℝ 2 μ) :=
  semigroupOfForm Q.dense_domain Q.symm Q.nonneg Q.complete

@[simp]
theorem ofRealLpCLM_resolvent (Q : DirichletForm μ) {β : ℝ} (hβ : 0 < β) (f : Lp ℝ 2 μ) :
    ofRealLpCLM (Q.resolvent hβ f) = Q.complexify.resolvent hβ (ofRealLpCLM f) :=
  ofRealLpCLM_resolventOfForm Q.dense_domain Q.symm Q.nonneg Q.complete hβ f

@[simp]
theorem ofRealLpCLM_semigroup (Q : DirichletForm μ) (t : ℝ≥0) (f : Lp ℝ 2 μ) :
    ofRealLpCLM (Q.semigroup t f) = Q.complexify.semigroup t (ofRealLpCLM f) :=
  ofRealLpCLM_semigroupOfForm Q.dense_domain Q.symm Q.nonneg Q.complete t f

theorem resolvent_mem_domain (Q : DirichletForm μ) {β : ℝ} (hβ : 0 < β) (f : Lp ℝ 2 μ) :
    Q.resolvent hβ f ∈ Q.domain := by
  have hm := Q.complexify.resolvent_mem_domain hβ (ofRealLpCLM f)
  rw [← Q.ofRealLpCLM_resolvent hβ f, Q.mem_complexify_domain, reLpCLM_ofRealLpCLM] at hm
  exact hm.1

/-- Variational characterization of `Q.resolvent`:
`Q.form (Q.resolvent hβ f) v + β * ⟪Q.resolvent hβ f, v⟫_ℝ = ⟪f, v⟫_ℝ` for all `v ∈ Q.domain`. -/
theorem form_resolvent_add_smul_inner (Q : DirichletForm μ) {β : ℝ} (hβ : 0 < β)
    (f : Lp ℝ 2 μ) (v : Q.domain) :
    Q.form ⟨Q.resolvent hβ f, Q.resolvent_mem_domain hβ f⟩ v +
        β * inner ℝ (Q.resolvent hβ f) (v : Lp ℝ 2 μ) =
      inner ℝ f (v : Lp ℝ 2 μ) := by
  have hv : ofRealLpCLM v.1 ∈ Q.complexify.domain := by
    rw [Q.mem_complexify_domain, reLpCLM_ofRealLpCLM, imLpCLM_ofRealLpCLM]
    exact ⟨v.2, Q.domain.zero_mem⟩
  have hvar := congrArg Complex.re
    (Q.complexify.form_resolvent_add_smul_inner hβ (ofRealLpCLM f) ⟨ofRealLpCLM v.1, hv⟩)
  have hcoe : (⟨Q.complexify.resolvent hβ (ofRealLpCLM f),
      Q.complexify.resolvent_mem_domain hβ (ofRealLpCLM f)⟩ : Q.complexify.domain) =
      ⟨ofRealLpCLM (Q.resolvent hβ f), by
        rw [Q.ofRealLpCLM_resolvent]; exact Q.complexify.resolvent_mem_domain hβ _⟩ :=
    Subtype.ext (Q.ofRealLpCLM_resolvent hβ f).symm
  rw [hcoe, Q.complexify_form_apply] at hvar
  have hr1 : (⟨reLpCLM (ofRealLpCLM (Q.resolvent hβ f)),
      (by rw [reLpCLM_ofRealLpCLM]; exact Q.resolvent_mem_domain hβ f)⟩ : Q.domain) =
      ⟨Q.resolvent hβ f, Q.resolvent_mem_domain hβ f⟩ := Subtype.ext (reLpCLM_ofRealLpCLM _)
  have hi1 : (⟨imLpCLM (ofRealLpCLM (Q.resolvent hβ f)),
      (by rw [imLpCLM_ofRealLpCLM]; exact Q.domain.zero_mem)⟩ : Q.domain) = 0 :=
    Subtype.ext (imLpCLM_ofRealLpCLM _)
  have hr2 : (⟨reLpCLM (ofRealLpCLM v.1),
      (by rw [reLpCLM_ofRealLpCLM]; exact v.2)⟩ : Q.domain) = v :=
    Subtype.ext (reLpCLM_ofRealLpCLM _)
  have hi2 : (⟨imLpCLM (ofRealLpCLM v.1),
      (by rw [imLpCLM_ofRealLpCLM]; exact Q.domain.zero_mem)⟩ : Q.domain) = 0 :=
    Subtype.ext (imLpCLM_ofRealLpCLM _)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, one_mul, sub_zero, hr1, hi1, hr2, hi2, map_zero,
    LinearMap.zero_apply, add_zero, ← Q.ofRealLpCLM_resolvent hβ f, inner_ofRealLpCLM] at hvar
  rw [real_inner_comm (v : Lp ℝ 2 μ) (Q.resolvent hβ f), real_inner_comm (v : Lp ℝ 2 μ) f]
  exact hvar

/-- Self-adjointness of `Q.resolvent hβ` in `Lp ℝ 2 μ`. -/
theorem inner_resolvent_comm (Q : DirichletForm μ) {β : ℝ} (hβ : 0 < β) (f g : Lp ℝ 2 μ) :
    inner ℝ (Q.resolvent hβ f) g = inner ℝ f (Q.resolvent hβ g) := by
  let uf : Q.domain := ⟨Q.resolvent hβ f, Q.resolvent_mem_domain hβ f⟩
  let ug : Q.domain := ⟨Q.resolvent hβ g, Q.resolvent_mem_domain hβ g⟩
  have h1 := Q.form_resolvent_add_smul_inner hβ f ug
  have h2 := Q.form_resolvent_add_smul_inner hβ g uf
  rw [Q.symm uf ug, show inner ℝ (uf : Lp ℝ 2 μ) (ug : Lp ℝ 2 μ) =
      inner ℝ (ug : Lp ℝ 2 μ) (uf : Lp ℝ 2 μ) from real_inner_comm _ _] at h1
  rw [show inner ℝ g (uf : Lp ℝ 2 μ) = inner ℝ (uf : Lp ℝ 2 μ) g from real_inner_comm _ _] at h2
  linarith

/-- Self-adjointness of `Q.semigroup t` in `Lp ℝ 2 μ`. -/
theorem inner_semigroup_comm (Q : DirichletForm μ) (t : ℝ≥0) (f g : Lp ℝ 2 μ) :
    inner ℝ (Q.semigroup t f) g = inner ℝ f (Q.semigroup t g) := by
  have hadj := ContinuousLinearMap.adjoint_inner_left
    (Q.complexify.semigroup.toStronglyContinuousSemigroup.complexLinearOperator
      Q.complexify.isComplexLinear_semigroup t)
    (ofRealLpCLM f) (ofRealLpCLM g)
  rw [Q.complexify.adjoint_semigroup_apply t, Q.complexify_adjoint] at hadj
  simp only [TauCeti.Semigroups.StronglyContinuousSemigroup.complexLinearOperator_apply,
    TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    ← Q.ofRealLpCLM_semigroup t, inner_ofRealLpCLM, Complex.ofReal_inj] at hadj
  rw [show inner ℝ (Q.semigroup t f) g = inner ℝ g (Q.semigroup t f) from real_inner_comm _ _,
    show inner ℝ f (Q.semigroup t g) = inner ℝ (Q.semigroup t g) f from real_inner_comm _ _]
  exact hadj.symm

theorem norm_resolvent_le (Q : DirichletForm μ) {β : ℝ} (hβ : 0 < β) :
    ‖Q.resolvent hβ‖ ≤ β⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hβ.le) fun f ↦ ?_
  rw [← norm_ofRealLpCLM, Q.ofRealLpCLM_resolvent hβ f, ← norm_ofRealLpCLM f]
  exact ((Q.complexify.resolvent hβ).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (Q.complexify.norm_resolvent_le hβ) (norm_nonneg _))

theorem norm_smul_resolvent_le (Q : DirichletForm μ) {β : ℝ} (hβ : 0 < β) :
    ‖β • Q.resolvent hβ‖ ≤ 1 := by
  calc ‖β • Q.resolvent hβ‖ ≤ ‖β‖ * ‖Q.resolvent hβ‖ := ContinuousLinearMap.opNorm_smul_le _ _
    _ = β * ‖Q.resolvent hβ‖ := by rw [Real.norm_of_nonneg hβ.le]
    _ ≤ β * β⁻¹ := mul_le_mul_of_nonneg_left (Q.norm_resolvent_le hβ) hβ.le
    _ = 1 := mul_inv_cancel₀ hβ.ne'

theorem norm_semigroup_le (Q : DirichletForm μ) (t : ℝ≥0) : ‖Q.semigroup t‖ ≤ 1 :=
  Q.semigroup.contracting t

/-- Resolvent identity `R_β - R_γ = (γ - β) • R_β ∘ R_γ` for `Q.resolvent`. -/
theorem resolvent_sub_resolvent (Q : DirichletForm μ) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    Q.resolvent hβ - Q.resolvent hγ = (γ - β) • (Q.resolvent hβ).comp (Q.resolvent hγ) := by
  ext1 f
  let u : Q.domain := ⟨Q.resolvent hβ f, Q.resolvent_mem_domain hβ f⟩
  let v : Q.domain := ⟨Q.resolvent hγ f, Q.resolvent_mem_domain hγ f⟩
  let w : Q.domain := ⟨Q.resolvent hβ (Q.resolvent hγ f), Q.resolvent_mem_domain hβ _⟩
  let d : Q.domain := u - v - (γ - β) • w
  have hd : Q.form d d + β * ‖(d : Lp ℝ 2 μ)‖ ^ 2 = 0 := by
    have hu := Q.form_resolvent_add_smul_inner hβ f d
    have hv := Q.form_resolvent_add_smul_inner hγ f d
    have hw := Q.form_resolvent_add_smul_inner hβ (Q.resolvent hγ f) d
    have hform : Q.form d d = Q.form u d - Q.form v d - (γ - β) * Q.form w d := by
      calc Q.form d d = Q.form (u - v - (γ - β) • w) d := rfl
        _ = Q.form u d - Q.form v d - (γ - β) * Q.form w d := by
            simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    have hinner : inner ℝ (d : Lp ℝ 2 μ) (d : Lp ℝ 2 μ) =
        inner ℝ (u : Lp ℝ 2 μ) (d : Lp ℝ 2 μ) - inner ℝ (v : Lp ℝ 2 μ) (d : Lp ℝ 2 μ) -
          (γ - β) * inner ℝ (w : Lp ℝ 2 μ) (d : Lp ℝ 2 μ) := by
      calc inner ℝ (d : Lp ℝ 2 μ) (d : Lp ℝ 2 μ) =
            inner ℝ ((u : Lp ℝ 2 μ) - v - (γ - β) • w) (d : Lp ℝ 2 μ) := rfl
        _ = inner ℝ (u : Lp ℝ 2 μ) (d : Lp ℝ 2 μ) - inner ℝ (v : Lp ℝ 2 μ) (d : Lp ℝ 2 μ) -
              (γ - β) * inner ℝ (w : Lp ℝ 2 μ) (d : Lp ℝ 2 μ) := by
            simp only [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial]
    rw [← real_inner_self_eq_norm_sq, hform, hinner]
    linear_combination hu - hv - (γ - β) * hw
  have hsq : ‖(d : Lp ℝ 2 μ)‖ ^ 2 ≤ 0 := by nlinarith [Q.nonneg d]
  have hnorm0 : ‖(d : Lp ℝ 2 μ)‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (d : Lp ℝ 2 μ)]) (norm_nonneg _)
  change Q.resolvent hβ f - Q.resolvent hγ f = (γ - β) • Q.resolvent hβ (Q.resolvent hγ f)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

end DirichletForm

/-! ### Second Beurling–Deny Criterion, positivity, and sub-Markovianity -/

lemma memLp_unitCutoff (u : Lp ℝ 2 μ) :
    MemLp (fun x ↦ unitCutoff (u x)) 2 μ := by
  refine MemLp.of_le_mul (c := 1) (Lp.memLp u)
    (continuous_unitCutoff.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
    (Eventually.of_forall fun x ↦ ?_)
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  simpa only [unitCutoff_zero, sub_zero] using abs_unitCutoff_sub_le (u x) 0

/-- Pointwise unit-interval clamping lifted to `Lp ℝ 2 μ`. -/
@[expose] def unitCutoffLp (u : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (memLp_unitCutoff u).toLp (fun x ↦ unitCutoff (u x))

lemma unitCutoffLp_coeFn (u : Lp ℝ 2 μ) :
    (unitCutoffLp u : X → ℝ) =ᵐ[μ] fun x ↦ unitCutoff (u x) :=
  (memLp_unitCutoff u).coeFn_toLp

lemma unitCutoffLp_nonneg (u : Lp ℝ 2 μ) : 0 ≤ unitCutoffLp u := by
  rw [← Lp.coeFn_nonneg]
  exact (unitCutoffLp_coeFn u).mono fun _ hx ↦ by rw [Pi.zero_apply, hx]; exact unitCutoff_nonneg _

lemma unitCutoffLp_le_one (u : Lp ℝ 2 μ) : unitCutoffLp u ≤ᵐ[μ] (1 : X → ℝ) :=
  (unitCutoffLp_coeFn u).mono fun _ hx ↦ by rw [Pi.one_apply, hx]; exact unitCutoff_le_one _

/-- The closed convex set `{h ∈ Lp ℂ 2 μ | imLpCLM h = 0 ∧ 0 ≤ reLpCLM h ∧ reLpCLM h ≤ᵐ[μ] 1}`
of `[0, 1]`-valued real functions in `Lp ℂ 2 μ`. -/
@[expose] def lpUnitIntervalSet (μ : Measure X) : Set (Lp ℂ 2 μ) :=
  {h : Lp ℂ 2 μ | imLpCLM h = 0 ∧ 0 ≤ reLpCLM h ∧ reLpCLM h ≤ᵐ[μ] (1 : X → ℝ)}

lemma mem_lpUnitIntervalSet_iff {h : Lp ℂ 2 μ} :
    h ∈ lpUnitIntervalSet μ ↔ imLpCLM h = 0 ∧ 0 ≤ reLpCLM h ∧ reLpCLM h ≤ᵐ[μ] (1 : X → ℝ) :=
  Iff.rfl

lemma lpUnitIntervalSet_nonempty : (lpUnitIntervalSet μ).Nonempty :=
  ⟨0, by
    refine ⟨map_zero _, le_rfl, ?_⟩
    rw [map_zero]
    exact (Lp.coeFn_zero ℝ 2 μ).mono fun _ h ↦ by rw [h, Pi.zero_apply, Pi.one_apply]; norm_num⟩

lemma convex_lpUnitIntervalSet_complexToReal :
    @Convex ℝ (Lp ℂ 2 μ) _ _ _ NormedSpace.complexToReal.toModule.toSMul
      (lpUnitIntervalSet μ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_lpUnitIntervalSet_iff] at hx hy ⊢
  change imLpCLM ((a : ℂ) • x + (b : ℂ) • y) = 0 ∧
    0 ≤ reLpCLM ((a : ℂ) • x + (b : ℂ) • y) ∧
    (reLpCLM ((a : ℂ) • x + (b : ℂ) • y) : X → ℝ) ≤ᵐ[μ] (1 : X → ℝ)
  have him : imLpCLM ((a : ℂ) • x + (b : ℂ) • y) = 0 := by
    rw [map_add, imLpCLM_smul_complex, imLpCLM_smul_complex, hx.1, hy.1]; simp
  have hre : reLpCLM ((a : ℂ) • x + (b : ℂ) • y) = a • reLpCLM x + b • reLpCLM y := by
    rw [map_add, reLpCLM_smul_complex, reLpCLM_smul_complex, hx.1, hy.1]; simp
  refine ⟨him, hre ▸ add_nonneg (smul_nonneg ha hx.2.1) (smul_nonneg hb hy.2.1), ?_⟩
  rw [hre]
  filter_upwards [hx.2.2, hy.2.2, Lp.coeFn_add (a • reLpCLM x) (b • reLpCLM y),
    Lp.coeFn_smul a (reLpCLM x), Lp.coeFn_smul b (reLpCLM y)] with ω h1 h2 h3 h4 h5
  rw [Pi.one_apply] at h1 h2 ⊢
  rw [h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  calc a * reLpCLM x ω + b * reLpCLM y ω ≤ a * 1 + b * 1 := by gcongr
    _ = 1 := by linarith

lemma convex_lpUnitIntervalSet : Convex ℝ (lpUnitIntervalSet μ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_lpUnitIntervalSet_iff] at hx hy ⊢
  have him : imLpCLM (a • x + b • y) = 0 := by
    rw [map_add, map_smul, map_smul, hx.1, hy.1, smul_zero, smul_zero, add_zero]
  have hre : reLpCLM (a • x + b • y) = a • reLpCLM x + b • reLpCLM y := by
    rw [map_add, map_smul, map_smul]
  refine ⟨him, hre ▸ add_nonneg (smul_nonneg ha hx.2.1) (smul_nonneg hb hy.2.1), ?_⟩
  rw [hre]
  filter_upwards [hx.2.2, hy.2.2, Lp.coeFn_add (a • reLpCLM x) (b • reLpCLM y),
    Lp.coeFn_smul a (reLpCLM x), Lp.coeFn_smul b (reLpCLM y)] with ω h1 h2 h3 h4 h5
  rw [Pi.one_apply] at h1 h2 ⊢
  rw [h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  calc a * reLpCLM x ω + b * reLpCLM y ω ≤ a * 1 + b * 1 := by gcongr
    _ = 1 := by linarith

lemma isClosed_lpUnitIntervalSet : IsClosed (lpUnitIntervalSet μ) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u p hu hlim
  have him : imLpCLM p = 0 :=
    tendsto_nhds_unique (imLpCLM.continuous.continuousAt.tendsto.comp hlim)
      (tendsto_const_nhds.congr fun n ↦ (hu n).1.symm)
  have hre_tend : Tendsto (fun n ↦ reLpCLM (u n)) atTop (𝓝 (reLpCLM p)) :=
    reLpCLM.continuous.continuousAt.tendsto.comp hlim
  have hnn : 0 ≤ reLpCLM p :=
    (isClosed_le (continuous_const : Continuous fun _ : Lp ℝ 2 μ ↦ (0 : Lp ℝ 2 μ))
      continuous_id).mem_of_tendsto hre_tend (Eventually.of_forall fun n ↦ (hu n).2.1)
  obtain ⟨φ, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hre_tend).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂μ, ∀ n : ℕ, reLpCLM (u (φ n)) x ≤ 1 := ae_all_iff.mpr fun n ↦ (hu (φ n)).2.2
  have hle : reLpCLM p ≤ᵐ[μ] (1 : X → ℝ) := by
    filter_upwards [hae, hall] with x hlimx hlex
    exact le_of_tendsto hlimx (Eventually.of_forall hlex)
  exact ⟨him, hnn, hle⟩

/-- `ofRealLpCLM (unitCutoffLp (reLpCLM u))` is the Hilbert metric projection of `u` onto
`lpUnitIntervalSet μ`. -/
theorem ofRealLpCLM_unitCutoffLp_eq_convexProj (u : Lp ℂ 2 μ) :
    ofRealLpCLM (unitCutoffLp (reLpCLM u)) =
      PaperLib.SectorialForm.convexProj (lpUnitIntervalSet_nonempty (μ := μ))
        (isClosed_lpUnitIntervalSet (μ := μ)) (convex_lpUnitIntervalSet_complexToReal (μ := μ))
        u := by
  refine (PaperLib.SectorialForm.eq_convexProj_iff _ _ _).mpr ⟨?_, fun w hw ↦ ?_⟩
  · rw [mem_lpUnitIntervalSet_iff, imLpCLM_ofRealLpCLM, reLpCLM_ofRealLpCLM]
    exact ⟨rfl, unitCutoffLp_nonneg _, unitCutoffLp_le_one _⟩
  · set p := unitCutoffLp (reLpCLM u)
    rw [mem_lpUnitIntervalSet_iff] at hw
    have hid : (⟪u - ofRealLpCLM p, w - ofRealLpCLM p⟫_ℂ).re =
        ⟪reLpCLM u - p, reLpCLM w - p⟫_ℝ := by
      rw [inner_re_im, map_sub, map_sub, map_sub, map_sub, reLpCLM_ofRealLpCLM,
        imLpCLM_ofRealLpCLM, hw.1]
      simp
    rw [hid, L2.inner_def]
    refine integral_nonpos_of_ae ?_
    filter_upwards [Lp.coeFn_sub (reLpCLM u) p, Lp.coeFn_sub (reLpCLM w) p,
      unitCutoffLp_coeFn (reLpCLM u), (Lp.coeFn_nonneg (reLpCLM w)).mpr hw.2.1, hw.2.2]
      with x h1 h2 h3 hw0 hw1
    rw [Pi.zero_apply] at hw0; rw [Pi.one_apply] at hw1
    rw [RCLike.inner_apply, h1, h2, Pi.sub_apply, Pi.sub_apply, h3, starRingEnd_apply,
      star_trivial, mul_comm]
    rcases le_total (reLpCLM u x) 0 with hx | hx
    · rw [unitCutoff_of_nonpos hx, sub_zero, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hx hw0
    · rcases le_total (reLpCLM u x) 1 with hx1 | hx1
      · rw [unitCutoff_of_mem_Icc ⟨hx, hx1⟩, sub_self, zero_mul]
        exact le_rfl
      · rw [unitCutoff_of_one_le hx1]
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx1) (sub_nonpos.mpr hw1)

private lemma unitCutoff_add_mul_sub (x ε : ℝ) (hε : 0 < ε) :
    unitCutoff (unitCutoff x + ε * (x - unitCutoff x)) = unitCutoff x := by
  rcases le_total x 0 with hx0 | hx0
  · rw [unitCutoff_of_nonpos hx0, zero_add, sub_zero,
      unitCutoff_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hε.le hx0)]
  · rcases le_total x 1 with hx1 | hx1
    · rw [unitCutoff_of_mem_Icc ⟨hx0, hx1⟩, sub_self, mul_zero, add_zero]
      exact unitCutoff_of_mem_Icc ⟨hx0, hx1⟩
    · rw [unitCutoff_of_one_le hx1, unitCutoff_of_one_le (by nlinarith [sub_nonneg.mpr hx1])]

/-- **Second Beurling–Deny Criterion** (`[RS78, Thm XIII.51]`): a closed symmetric nonnegative
densely defined bilinear form `(D, E)` satisfies the Markov contraction property if and only if its
associated semigroup leaves `[0, 1]` invariant. -/
theorem markov_iff_semigroup_mapsTo_unitInterval {D : Submodule ℝ (Lp ℝ 2 μ)}
    {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ} (hdense : Dense (D : Set (Lp ℝ 2 μ)))
    (hsymm : ∀ u v : D, E u v = E v u) (hnonneg : ∀ u : D, 0 ≤ E u u)
    (hcomplete : IsFormComplete E) :
    (∀ u : D, ∃ u_star : D,
        (u_star : Lp ℝ 2 μ) =ᵐ[μ] (fun x ↦ unitCutoff ((u : Lp ℝ 2 μ) x)) ∧
        E u_star u_star ≤ E u u) ↔
      ∀ (t : ℝ≥0) (f : Lp ℝ 2 μ), 0 ≤ f → f ≤ᵐ[μ] (1 : X → ℝ) →
        0 ≤ semigroupOfForm hdense hsymm hnonneg hcomplete t f ∧
          semigroupOfForm hdense hsymm hnonneg hcomplete t f ≤ᵐ[μ] (1 : X → ℝ) := by
  set a := complexifyForm hdense hsymm hnonneg hcomplete
  set S := semigroupOfForm hdense hsymm hnonneg hcomplete
  have hmaps_iff : (∀ t : ℝ≥0, MapsTo (a.semigroup t) (lpUnitIntervalSet μ)
      (lpUnitIntervalSet μ)) ↔
      ∀ (t : ℝ≥0) (f : Lp ℝ 2 μ), 0 ≤ f → f ≤ᵐ[μ] (1 : X → ℝ) →
        0 ≤ S t f ∧ S t f ≤ᵐ[μ] (1 : X → ℝ) := by
    constructor
    · intro hmaps t f hf0 hf1
      have hmem : ofRealLpCLM f ∈ lpUnitIntervalSet μ := by
        rw [mem_lpUnitIntervalSet_iff, imLpCLM_ofRealLpCLM, reLpCLM_ofRealLpCLM]
        exact ⟨rfl, hf0, hf1⟩
      have hres := hmaps t hmem
      rw [← ofRealLpCLM_semigroupOfForm hdense hsymm hnonneg hcomplete t f,
        mem_lpUnitIntervalSet_iff, imLpCLM_ofRealLpCLM, reLpCLM_ofRealLpCLM] at hres
      exact hres.2
    · intro hS t h hh
      rw [mem_lpUnitIntervalSet_iff] at hh
      have h_eq : h = ofRealLpCLM (reLpCLM h) := by
        conv_lhs => rw [eq_ofRealLpCLM_re_add_I_smul_im h, hh.1, map_zero, smul_zero, add_zero]
      rw [h_eq, ← ofRealLpCLM_semigroupOfForm hdense hsymm hnonneg hcomplete t (reLpCLM h),
        mem_lpUnitIntervalSet_iff, imLpCLM_ofRealLpCLM, reLpCLM_ofRealLpCLM]
      exact ⟨rfl, hS t (reLpCLM h) hh.2.1 hh.2.2⟩
  rw [← hmaps_iff, a.mapsTo_semigroup_iff_re_form_nonneg (lpUnitIntervalSet_nonempty (μ := μ))
    (isClosed_lpUnitIntervalSet (μ := μ)) (convex_lpUnitIntervalSet_complexToReal (μ := μ))]
  have hproj_iff :
      (∀ u : a.domain, ∃ hP :
          PaperLib.SectorialForm.convexProj (lpUnitIntervalSet_nonempty (μ := μ))
            (isClosed_lpUnitIntervalSet (μ := μ))
            (convex_lpUnitIntervalSet_complexToReal (μ := μ)) u ∈ a.domain,
          0 ≤ (a.form ⟨_, hP⟩ (u - ⟨_, hP⟩)).re) ↔
      (∀ v : D, ∃ hP : unitCutoffLp v.1 ∈ D, 0 ≤ E ⟨unitCutoffLp v.1, hP⟩ (v - ⟨_, hP⟩)) := by
    have hre_sub : ∀ (u : complexifyDomain D) (w : D) (hw : ofRealLpCLM w.1 ∈ complexifyDomain D),
        (complexifySesq E ⟨ofRealLpCLM w.1, hw⟩ (u - ⟨ofRealLpCLM w.1, hw⟩)).re =
          E w (⟨reLpCLM u.1, u.2.1⟩ - w) := by
      intro u w hw
      rw [complexifySesq_apply]
      have hr1 : (⟨reLpCLM (ofRealLpCLM w.1), hw.1⟩ : D) = w := Subtype.ext (reLpCLM_ofRealLpCLM _)
      have hi1 : (⟨imLpCLM (ofRealLpCLM w.1), hw.2⟩ : D) = 0 := Subtype.ext (imLpCLM_ofRealLpCLM _)
      have hr2 : (⟨reLpCLM (u - ⟨ofRealLpCLM w.1, hw⟩).1,
          (u - ⟨ofRealLpCLM w.1, hw⟩).2.1⟩ : D) = ⟨reLpCLM u.1, u.2.1⟩ - w := Subtype.ext (by
        change reLpCLM (u.1 - ofRealLpCLM w.1) = reLpCLM u.1 - w.1
        rw [map_sub, reLpCLM_ofRealLpCLM])
      rw [hr1, hi1, hr2, map_zero, LinearMap.zero_apply]
      simp
    constructor
    · intro h v
      have hv : ofRealLpCLM v.1 ∈ complexifyDomain D := by
        rw [mem_complexifyDomain, reLpCLM_ofRealLpCLM, imLpCLM_ofRealLpCLM]
        exact ⟨v.2, D.zero_mem⟩
      obtain ⟨hP, hre⟩ := h ⟨ofRealLpCLM v.1, hv⟩
      have hpeq := ofRealLpCLM_unitCutoffLp_eq_convexProj (ofRealLpCLM v.1)
      rw [reLpCLM_ofRealLpCLM] at hpeq
      have hP0 : ofRealLpCLM (unitCutoffLp v.1) ∈ complexifyDomain D := hpeq ▸ hP
      have hP' : unitCutoffLp v.1 ∈ D := by
        have hm := hP0
        rw [mem_complexifyDomain, reLpCLM_ofRealLpCLM] at hm
        exact hm.1
      refine ⟨hP', ?_⟩
      have hsub : (⟨PaperLib.SectorialForm.convexProj _ _ _ (ofRealLpCLM v.1), hP⟩ : a.domain) =
          ⟨ofRealLpCLM (unitCutoffLp v.1), hP0⟩ := Subtype.ext hpeq.symm
      rw [hsub] at hre
      have hre' := hre_sub ⟨ofRealLpCLM v.1, hv⟩ ⟨unitCutoffLp v.1, hP'⟩ hP0
      have hrv : (⟨reLpCLM (ofRealLpCLM v.1), hv.1⟩ : D) = v := Subtype.ext (reLpCLM_ofRealLpCLM _)
      rw [hrv] at hre'
      exact hre' ▸ hre
    · intro h u
      obtain ⟨hP', hre⟩ := h ⟨reLpCLM u.1, u.2.1⟩
      have hpeq := ofRealLpCLM_unitCutoffLp_eq_convexProj (u : Lp ℂ 2 μ)
      have hP0 : ofRealLpCLM (unitCutoffLp (reLpCLM u.1)) ∈ complexifyDomain D := by
        rw [mem_complexifyDomain, reLpCLM_ofRealLpCLM, imLpCLM_ofRealLpCLM]
        exact ⟨hP', D.zero_mem⟩
      have hP : PaperLib.SectorialForm.convexProj (lpUnitIntervalSet_nonempty (μ := μ))
          (isClosed_lpUnitIntervalSet (μ := μ)) (convex_lpUnitIntervalSet_complexToReal (μ := μ))
          u ∈ a.domain := by
        change PaperLib.SectorialForm.convexProj (lpUnitIntervalSet_nonempty (μ := μ))
          (isClosed_lpUnitIntervalSet (μ := μ)) (convex_lpUnitIntervalSet_complexToReal (μ := μ))
          u ∈ complexifyDomain D
        rw [← hpeq]; exact hP0
      refine ⟨hP, ?_⟩
      have hsub : (⟨PaperLib.SectorialForm.convexProj _ _ _ (u : Lp ℂ 2 μ), hP⟩ : a.domain) =
          ⟨ofRealLpCLM (unitCutoffLp (reLpCLM u.1)), hP0⟩ := Subtype.ext hpeq.symm
      rw [hsub]
      have hre' := hre_sub ⟨u.1, u.2⟩ ⟨unitCutoffLp (reLpCLM u.1), hP'⟩ hP0
      exact hre'.symm ▸ hre
  rw [hproj_iff]
  constructor
  · intro hmarkov v
    obtain ⟨v_star, hv_ae, _⟩ := hmarkov v
    have hv_eq : unitCutoffLp v.1 = v_star.1 := Lp.ext ((unitCutoffLp_coeFn v.1).trans hv_ae.symm)
    have hP : unitCutoffLp v.1 ∈ D := hv_eq ▸ v_star.2
    refine ⟨hP, ?_⟩
    let vs : D := ⟨unitCutoffLp v.1, hP⟩
    by_contra hlt
    rw [not_le] at hlt
    let ε : ℝ := -(E vs (v - vs)) / (E (v - vs) (v - vs) + 1)
    have hε : 0 < ε := div_pos (neg_pos.mpr hlt) (by linarith [hnonneg (v - vs)])
    let w : D := vs + ε • (v - vs)
    obtain ⟨w_star, hw_ae, hw_le⟩ := hmarkov w
    have hw_eq : w_star = vs := Subtype.ext <| Lp.ext <| by
      filter_upwards [hw_ae, Lp.coeFn_add vs.1 (ε • (v.1 - vs.1)),
        Lp.coeFn_smul ε (v.1 - vs.1), Lp.coeFn_sub v.1 vs.1, unitCutoffLp_coeFn v.1]
        with x hwx hadd hsm hsub huc
      change w_star.1 x = unitCutoffLp v.1 x
      rw [hwx]
      have hwpt : w.1 x = unitCutoff (v.1 x) + ε * (v.1 x - unitCutoff (v.1 x)) := by
        change (vs.1 + ε • (v.1 - vs.1)) x = _
        rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, huc]
      rw [hwpt, huc, unitCutoff_add_mul_sub (v.1 x) ε hε]
    rw [hw_eq] at hw_le
    simp only [w, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hsymm (v - vs) vs] at hw_le
    have hquad : 0 ≤ 2 * E vs (v - vs) + ε * E (v - vs) (v - vs) := by
      have h1 : 0 ≤ ε * (2 * E vs (v - vs) + ε * E (v - vs) (v - vs)) := by linarith
      exact (mul_nonneg_iff_of_pos_left hε).mp h1
    have hcalc : ε * E (v - vs) (v - vs) < -E vs (v - vs) := by
      dsimp only [ε]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith [hnonneg (v - vs)])]
      nlinarith
    linarith
  · intro h v
    obtain ⟨hP, hre⟩ := h v
    let vs : D := ⟨unitCutoffLp v.1, hP⟩
    refine ⟨vs, unitCutoffLp_coeFn v.1, ?_⟩
    have h0 := hnonneg (v - vs)
    simp only [map_sub, LinearMap.sub_apply, hsymm v vs] at h0 hre
    linarith

private lemma subMarkov_scale (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hunit : ∀ g : Lp ℝ 2 μ, 0 ≤ g → g ≤ᵐ[μ] (1 : X → ℝ) → 0 ≤ T g ∧ T g ≤ᵐ[μ] (1 : X → ℝ))
    {M : ℝ} {f : Lp ℝ 2 μ} (hf0 : 0 ≤ f) (hfM : f ≤ᵐ[μ] fun _ ↦ M) :
    0 ≤ T f ∧ T f ≤ᵐ[μ] fun _ ↦ M := by
  rcases le_or_gt M 0 with hM | hM
  · have hfa : ∀ᵐ x ∂μ, (0 : ℝ) ≤ M ∧ f x = 0 := by
      filter_upwards [(Lp.coeFn_nonneg f).mpr hf0, hfM] with x h0 hle
      rw [Pi.zero_apply] at h0
      exact ⟨h0.trans hle, le_antisymm (hle.trans hM) h0⟩
    have hf_zero : f = 0 := by
      apply Lp.ext
      filter_upwards [hfa, Lp.coeFn_zero ℝ 2 μ] with x hx hz
      rw [hx.2, hz, Pi.zero_apply]
    rw [hf_zero, T.map_zero]
    refine ⟨le_rfl, ?_⟩
    filter_upwards [hfa, Lp.coeFn_zero ℝ 2 μ] with x hx hz
    rw [hz, Pi.zero_apply]; exact hx.1
  · have h0 : 0 ≤ M⁻¹ • f := smul_nonneg (inv_nonneg.mpr hM.le) hf0
    have h1 : M⁻¹ • f ≤ᵐ[μ] (1 : X → ℝ) := by
      filter_upwards [hfM, Lp.coeFn_smul M⁻¹ f] with x hx hsm
      rw [Pi.one_apply, hsm, Pi.smul_apply, smul_eq_mul]
      calc M⁻¹ * f x ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hM.le)
        _ = 1 := inv_mul_cancel₀ hM.ne'
    obtain ⟨hT0, hT1⟩ := hunit (M⁻¹ • f) h0 h1
    have heq : M • T (M⁻¹ • f) = T f := by
      rw [← T.map_smul, smul_smul, mul_inv_cancel₀ hM.ne', one_smul]
    refine ⟨heq ▸ smul_nonneg hM.le hT0, ?_⟩
    filter_upwards [hT1, Lp.coeFn_smul M (T (M⁻¹ • f))] with x hx hsm
    rw [Pi.one_apply] at hx
    rw [← heq, hsm, Pi.smul_apply, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hx hM.le).trans_eq (mul_one M)

private lemma tendsto_cutoff_trunc {f : Lp ℝ 2 μ} (hf : 0 ≤ f) :
    Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) • unitCutoffLp ((n + 1 : ℝ)⁻¹ • f)) atTop (𝓝 f) := by
  rw [Metric.tendsto_atTop]
  have hae_min : ∀ n : ℕ, ∀ᵐ x ∂μ,
      ((n + 1 : ℝ) • unitCutoffLp ((n + 1 : ℝ)⁻¹ • f) - f) x = min (f x) (n + 1 : ℝ) - f x := by
    intro n
    filter_upwards [Lp.coeFn_sub ((n + 1 : ℝ) • unitCutoffLp ((n + 1 : ℝ)⁻¹ • f)) f,
      Lp.coeFn_smul (n + 1 : ℝ) (unitCutoffLp ((n + 1 : ℝ)⁻¹ • f)),
      unitCutoffLp_coeFn ((n + 1 : ℝ)⁻¹ • f), Lp.coeFn_smul ((n + 1 : ℝ)⁻¹) f,
      (Lp.coeFn_nonneg f).mpr hf] with x hsub hsm1 huc hsm2 hx0
    rw [Pi.zero_apply] at hx0
    rw [hsub, Pi.sub_apply, hsm1, Pi.smul_apply, smul_eq_mul, huc, hsm2, Pi.smul_apply, smul_eq_mul]
    have hpos : (0 : ℝ) < n + 1 := Nat.cast_add_one_pos n
    rw [unitCutoff_def, max_eq_left (mul_nonneg (inv_nonneg.mpr hpos.le) hx0),
      mul_min_of_nonneg _ _ hpos.le, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_one]
  have hsq : Tendsto (fun n : ℕ ↦
      ∫ x, ((n + 1 : ℝ) • unitCutoffLp ((n + 1 : ℝ)⁻¹ • f) - f) x ^ 2 ∂μ) atTop (𝓝 0) := by
    have hlim := tendsto_integral_of_dominated_convergence
      (F := fun (n : ℕ) ↦ ⇑((n + 1 : ℝ) • unitCutoffLp ((n + 1 : ℝ)⁻¹ • f) - f) ^ 2)
      (fun x ↦ f x ^ 2)
      (fun n ↦
        ((Lp.memLp ((n + 1 : ℝ) • unitCutoffLp ((n + 1 : ℝ)⁻¹ • f) - f)).aestronglyMeasurable.pow
          2))
      (Lp.memLp f).integrable_sq (fun n ↦ by
        filter_upwards [hae_min n, (Lp.coeFn_nonneg f).mpr hf] with x hmin hx0
        rw [Pi.zero_apply] at hx0
        rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), hmin]
        have hbd : |min (f x) (n + 1 : ℝ) - f x| ≤ |f x| := by
          rcases le_total (f x) (n + 1 : ℝ) with hle | hle
          · rw [min_eq_left hle, sub_self, abs_zero]; exact abs_nonneg _
          · rw [min_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonneg hx0]; linarith
        nlinarith [sq_abs (min (f x) (n + 1 : ℝ) - f x), sq_abs (f x),
          abs_nonneg (min (f x) (n + 1 : ℝ) - f x), abs_nonneg (f x)])
      (by
        filter_upwards [ae_all_iff.mpr hae_min] with x hx
        refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (f x)) fun n hn ↦ ?_
        have hle : f x ≤ (n + 1 : ℝ) := (Nat.le_ceil (f x)).trans
          (by exact_mod_cast Nat.le_trans hn (Nat.le_succ n))
        rw [Pi.pow_apply, hx n, min_eq_left hle, sub_self, zero_pow two_ne_zero])
    simpa only [Pi.pow_apply, integral_zero] using hlim
  intro ε hε
  rw [Metric.tendsto_atTop] at hsq
  obtain ⟨N, hN⟩ := hsq (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnorm : ‖(n + 1 : ℝ) • unitCutoffLp ((n + 1 : ℝ)⁻¹ • f) - f‖ ^ 2 =
      ∫ x, ((n + 1 : ℝ) • unitCutoffLp ((n + 1 : ℝ)⁻¹ • f) - f) x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, sq])
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), ← hnorm] at hlt
  rw [dist_eq_norm]
  nlinarith [norm_nonneg ((n + 1 : ℝ) • unitCutoffLp ((n + 1 : ℝ)⁻¹ • f) - f)]

namespace DirichletForm

variable (Q : DirichletForm μ)

/-- Sub-Markovianity on `[0, 1]` for `Q.semigroup`. -/
theorem semigroup_nonneg_and_le_one (t : ℝ≥0) {f : Lp ℝ 2 μ} (hf0 : 0 ≤ f)
    (hf1 : f ≤ᵐ[μ] (1 : X → ℝ)) :
    0 ≤ Q.semigroup t f ∧ Q.semigroup t f ≤ᵐ[μ] (1 : X → ℝ) :=
  (markov_iff_semigroup_mapsTo_unitInterval Q.dense_domain Q.symm Q.nonneg Q.complete).mp
    Q.markov t f hf0 hf1

/-- Sub-Markovianity on `[0, M]` for `Q.semigroup`. -/
theorem semigroup_subMarkov (t : ℝ≥0) {M : ℝ} {f : Lp ℝ 2 μ} (hf0 : 0 ≤ f)
    (hfM : f ≤ᵐ[μ] fun _ ↦ M) :
    0 ≤ Q.semigroup t f ∧ Q.semigroup t f ≤ᵐ[μ] fun _ ↦ M :=
  subMarkov_scale (Q.semigroup t) (fun _ ↦ Q.semigroup_nonneg_and_le_one t) hf0 hfM

/-- Positivity of `Q.semigroup`: `0 ≤ f → 0 ≤ Q.semigroup t f`. -/
theorem semigroup_nonneg (t : ℝ≥0) {f : Lp ℝ 2 μ} (hf : 0 ≤ f) : 0 ≤ Q.semigroup t f := by
  have htrunc := tendsto_cutoff_trunc hf
  have hS : Tendsto (fun n : ℕ ↦ Q.semigroup t ((n + 1 : ℝ) • unitCutoffLp ((n + 1 : ℝ)⁻¹ • f)))
      atTop (𝓝 (Q.semigroup t f)) :=
    (Q.semigroup t).continuous.continuousAt.tendsto.comp htrunc
  refine (isClosed_le (continuous_const : Continuous fun _ : Lp ℝ 2 μ ↦ (0 : Lp ℝ 2 μ))
    continuous_id).mem_of_tendsto hS (Eventually.of_forall fun n ↦ ?_)
  rw [(Q.semigroup t).map_smul]
  exact smul_nonneg (Nat.cast_add_one_pos n).le
    (Q.semigroup_nonneg_and_le_one t (unitCutoffLp_nonneg _) (unitCutoffLp_le_one _)).1

/-- Sub-Markovianity on `[0, M]` for `β • Q.resolvent hβ`. -/
theorem resolvent_subMarkov {β : ℝ} (hβ : 0 < β) {M : ℝ} {f : Lp ℝ 2 μ} (hf0 : 0 ≤ f)
    (hfM : f ≤ᵐ[μ] fun _ ↦ M) :
    0 ≤ β • Q.resolvent hβ f ∧ β • Q.resolvent hβ f ≤ᵐ[μ] fun _ ↦ M := by
  refine subMarkov_scale (β • Q.resolvent hβ) (fun g hg0 hg1 ↦ ?_) hf0 hfM
  have hmaps := (Q.complexify.mapsTo_semigroup_iff_mapsTo_smul_resolvent
    (isClosed_lpUnitIntervalSet (μ := μ)) (convex_lpUnitIntervalSet_complexToReal (μ := μ))).mp
    (fun t h hh ↦ by
      rw [mem_lpUnitIntervalSet_iff] at hh ⊢
      have h_eq : h = ofRealLpCLM (reLpCLM h) := by
        conv_lhs => rw [eq_ofRealLpCLM_re_add_I_smul_im h, hh.1, map_zero, smul_zero, add_zero]
      rw [h_eq, ← Q.ofRealLpCLM_semigroup t (reLpCLM h), imLpCLM_ofRealLpCLM, reLpCLM_ofRealLpCLM]
      exact ⟨rfl, Q.semigroup_nonneg_and_le_one t hh.2.1 hh.2.2⟩)
    β hβ
  have hg_mem : ofRealLpCLM g ∈ lpUnitIntervalSet μ := by
    rw [mem_lpUnitIntervalSet_iff, imLpCLM_ofRealLpCLM, reLpCLM_ofRealLpCLM]
    exact ⟨rfl, hg0, hg1⟩
  have hres := hmaps hg_mem
  have hsm : (β : ℂ) • Q.complexify.resolvent hβ (ofRealLpCLM g) =
      ofRealLpCLM (β • Q.resolvent hβ g) := by
    rw [← Q.ofRealLpCLM_resolvent hβ g, ofRealLpCLM_smul_ofReal]
  rw [smul_apply, hsm, mem_lpUnitIntervalSet_iff, imLpCLM_ofRealLpCLM, reLpCLM_ofRealLpCLM] at hres
  exact hres.2

/-- Positivity of `Q.resolvent`: `0 ≤ f → 0 ≤ Q.resolvent hβ f`. -/
theorem resolvent_nonneg {β : ℝ} (hβ : 0 < β) {f : Lp ℝ 2 μ} (hf : 0 ≤ f) :
    0 ≤ Q.resolvent hβ f := by
  have htrunc := tendsto_cutoff_trunc hf
  have hR : Tendsto (fun n : ℕ ↦ Q.resolvent hβ ((n + 1 : ℝ) • unitCutoffLp ((n + 1 : ℝ)⁻¹ • f)))
      atTop (𝓝 (Q.resolvent hβ f)) :=
    (Q.resolvent hβ).continuous.continuousAt.tendsto.comp htrunc
  refine (isClosed_le (continuous_const : Continuous fun _ : Lp ℝ 2 μ ↦ (0 : Lp ℝ 2 μ))
    continuous_id).mem_of_tendsto hR (Eventually.of_forall fun n ↦ ?_)
  have hsub := (Q.resolvent_subMarkov hβ (M := 1) (unitCutoffLp_nonneg ((n + 1 : ℝ)⁻¹ • f))
    (unitCutoffLp_le_one ((n + 1 : ℝ)⁻¹ • f))).1
  have hnn : 0 ≤ Q.resolvent hβ (unitCutoffLp ((n + 1 : ℝ)⁻¹ • f)) := by
    have h1 := smul_nonneg (inv_nonneg.mpr hβ.le) hsub
    rwa [smul_smul, inv_mul_cancel₀ hβ.ne', one_smul] at h1
  rw [(Q.resolvent hβ).map_smul]
  exact smul_nonneg (Nat.cast_add_one_pos n).le hnn

end DirichletForm

end ComplexifyAndSecondBeurlingDeny

section SemigroupWitnesses

/-- Positive semigroup witness: `DirichletForm.boolTwoPoint.semigroup` preserves positivity. -/
theorem boolTwoPoint_semigroup_nonneg (t : ℝ≥0)
    {f : Lp ℝ 2 (Measure.count : Measure Bool)} (hf : 0 ≤ f) :
    0 ≤ DirichletForm.boolTwoPoint.semigroup t f :=
  DirichletForm.boolTwoPoint.semigroup_nonneg t hf

/-- Positive sub-Markovian witness on `Bool`: `DirichletForm.boolTwoPoint.semigroup` preserves
`[0, 1]`. -/
theorem boolTwoPoint_semigroup_subMarkov (t : ℝ≥0)
    {f : Lp ℝ 2 (Measure.count : Measure Bool)} (hf0 : 0 ≤ f) (hf1 : f ≤ᵐ[Measure.count] 1) :
    0 ≤ DirichletForm.boolTwoPoint.semigroup t f ∧
      DirichletForm.boolTwoPoint.semigroup t f ≤ᵐ[Measure.count] 1 :=
  DirichletForm.boolTwoPoint.semigroup_nonneg_and_le_one t hf0 hf1

/-- Positive resolvent witness on `Bool`: `DirichletForm.boolPureKilling.resolvent` preserves
positivity. -/
theorem boolPureKilling_resolvent_nonneg {β : ℝ} (hβ : 0 < β)
    {f : Lp ℝ 2 (Measure.count : Measure Bool)} (hf : 0 ≤ f) :
    0 ≤ DirichletForm.boolPureKilling.resolvent hβ f :=
  DirichletForm.boolPureKilling.resolvent_nonneg hβ hf

end SemigroupWitnesses

end Analysis
