module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Otsuki's Bilinear Lemma and the Gauss–Otsuki Curvature Inequality

This module develops Otsuki's bilinear lemma for anisotropic symmetric bilinear maps
`β : V →ₗ[ℝ] V →ₗ[ℝ] W` from a finite-dimensional real inner product space `V` into a
finite-dimensional real vector space `W` with `2 ≤ Module.finrank ℝ V` and
`Module.finrank ℝ W ≤ Module.finrank ℝ V - 1`: there exist linearly independent orthogonal vectors
`X, Y : V` satisfying `‖Y‖ = 1`, `1 ≤ ‖X‖`, `β X X = β Y Y`, and `β X Y = 0`. It also specializes
the existence theorem to `EuclideanSpace ℝ (Fin k)` and `EuclideanSpace ℝ (Fin q)`, proves the
Gauss–Otsuki sectional curvature lower bound when `W` carries a real inner product and
`c * ‖v‖ ^ 2 ≤ ‖β v v‖`, and illustrates the theorem and the necessity of anisotropy on
`EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 1)`.

## Main declarations

* `LinearMap.BilinMap.IsAnisotropicSymm`, `LinearMap.BilinMap.isAnisotropicSymm_def`,
  `LinearMap.BilinMap.isAnisotropicSymm_iff`, `LinearMap.BilinMap.IsAnisotropicSymm.symm`,
  `LinearMap.BilinMap.IsAnisotropicSymm.ne_zero_of_ne_zero`,
  `LinearMap.BilinMap.IsAnisotropicSymm.restrict`,
  `LinearMap.BilinMap.IsAnisotropicSymm.comp`: anisotropic symmetric real bilinear maps and their
  basic API.
* `LinearMap.BilinMap.exists_orthogonal_otsuki_pair`: Otsuki's bilinear lemma for any
  finite-dimensional real inner product space `V` and vector space `W` with
  `2 ≤ Module.finrank ℝ V` and `Module.finrank ℝ W ≤ Module.finrank ℝ V - 1`.
* `LinearMap.BilinMap.exists_otsuki_pair_euclideanSpace`: specialization to
  `EuclideanSpace ℝ (Fin k)` and `EuclideanSpace ℝ (Fin q)`.
* `LinearMap.BilinMap.le_div_sub_sq_of_otsuki_pair`: the Gauss–Otsuki algebraic curvature
  inequality for an Otsuki pair when `β` has uniformly bounded-below diagonal norm.
* `LinearMap.BilinMap.stdInnerBilinFinTwoToOne`,
  `LinearMap.BilinMap.isAnisotropicSymm_stdInnerBilinFinTwoToOne`,
  `LinearMap.BilinMap.exists_otsuki_pair_stdInnerBilinFinTwoToOne`,
  `LinearMap.BilinMap.le_div_sub_sq_stdInnerBilinFinTwoToOne`,
  `LinearMap.BilinMap.hyperbolicBilinFinTwoToOne`,
  `LinearMap.BilinMap.not_isAnisotropicSymm_hyperbolicBilinFinTwoToOne`,
  `LinearMap.BilinMap.not_exists_otsuki_pair_hyperbolicBilinFinTwoToOne`: concrete examples on
  `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 1)` illustrating the main theorems and
  the necessity of anisotropy.
-/

public section

namespace LinearMap.BilinMap

section AnisotropicSymm

variable {V W : Type*} [AddCommMonoid V] [Module ℝ V] [AddCommMonoid W] [Module ℝ W]

/-- A real bilinear map `β : V →ₗ[ℝ] V →ₗ[ℝ] W` is *anisotropic symmetric* if `β` is symmetric
and `β x x ≠ 0` whenever `x ≠ 0`. -/
@[expose]
def IsAnisotropicSymm (β : V →ₗ[ℝ] V →ₗ[ℝ] W) : Prop :=
  (∀ x y : V, β x y = β y x) ∧ (∀ x : V, x ≠ 0 → β x x ≠ 0)

/-- Definitional unfolding of `LinearMap.BilinMap.IsAnisotropicSymm`. -/
theorem isAnisotropicSymm_def (β : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    IsAnisotropicSymm β = ((∀ x y : V, β x y = β y x) ∧ (∀ x : V, x ≠ 0 → β x x ≠ 0)) :=
  rfl

/-- Pointwise equivalence characterizing `LinearMap.BilinMap.IsAnisotropicSymm`. -/
theorem isAnisotropicSymm_iff {β : V →ₗ[ℝ] V →ₗ[ℝ] W} :
    IsAnisotropicSymm β ↔ (∀ x y : V, β x y = β y x) ∧ (∀ x : V, x ≠ 0 → β x x ≠ 0) :=
  Iff.rfl

/-- Symmetry of an anisotropic symmetric bilinear map. -/
theorem IsAnisotropicSymm.symm {β : V →ₗ[ℝ] V →ₗ[ℝ] W} (hβ : IsAnisotropicSymm β) (x y : V) :
    β x y = β y x :=
  hβ.1 x y

/-- Anisotropy on the diagonal: `β x x ≠ 0` whenever `x ≠ 0`. -/
theorem IsAnisotropicSymm.ne_zero_of_ne_zero {β : V →ₗ[ℝ] V →ₗ[ℝ] W}
    (hβ : IsAnisotropicSymm β) {x : V} (hx : x ≠ 0) : β x x ≠ 0 :=
  hβ.2 x hx

/-- Restricting an anisotropic symmetric bilinear map to a submodule `S ≤ V` preserves
`IsAnisotropicSymm`. -/
theorem IsAnisotropicSymm.restrict {β : V →ₗ[ℝ] V →ₗ[ℝ] W} (hβ : IsAnisotropicSymm β)
    (S : Submodule ℝ V) : IsAnisotropicSymm (β.domRestrict₁₂ S S) :=
  ⟨fun x y ↦ hβ.symm x.1 y.1, fun _ hx ↦ hβ.ne_zero_of_ne_zero fun h ↦ hx (Subtype.ext h)⟩

/-- Postcomposing an anisotropic symmetric bilinear map with an injective linear map `g` on `W`
preserves `IsAnisotropicSymm`. -/
theorem IsAnisotropicSymm.comp {W' : Type*} [AddCommMonoid W'] [Module ℝ W']
    {β : V →ₗ[ℝ] V →ₗ[ℝ] W} (hβ : IsAnisotropicSymm β)
    (g : W →ₗ[ℝ] W') (hg : Function.Injective g) : IsAnisotropicSymm (β.compr₂ g) :=
  ⟨fun x y ↦ congrArg g (hβ.symm x y),
    fun _ hx h ↦ hβ.ne_zero_of_ne_zero hx (hg (by simpa using h))⟩

end AnisotropicSymm

section OtsukiHelpers

private noncomputable def otsukiJ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    WithLp 2 (V × V) →ₗ[ℝ] WithLp 2 (V × V) where
  toFun z := WithLp.toLp 2 (-z.snd, z.fst)
  map_add' z₁ z₂ := by
    rw [← WithLp.toLp_add]
    exact congrArg (WithLp.toLp 2) (Prod.ext (neg_add _ _) rfl)
  map_smul' c z := by
    rw [RingHom.id_apply, ← WithLp.toLp_smul]
    exact congrArg (WithLp.toLp 2) (Prod.ext (smul_neg _ _).symm rfl)

private lemma otsukiJ_fst {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (z : WithLp 2 (V × V)) : (otsukiJ V z).fst = -z.snd := rfl

private lemma otsukiJ_snd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (z : WithLp 2 (V × V)) : (otsukiJ V z).snd = z.fst := rfl

private lemma norm_otsukiJ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (z : WithLp 2 (V × V)) : ‖otsukiJ V z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2, otsukiJ_fst, otsukiJ_snd, norm_neg, add_comm]

private lemma inner_otsukiJ_left {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (z w : WithLp 2 (V × V)) :
    inner ℝ (otsukiJ V z) w = -inner ℝ z (otsukiJ V w) := by
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, otsukiJ_fst, otsukiJ_snd,
    inner_neg_left, inner_neg_right]
  ring

private lemma inner_otsukiJ_otsukiJ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (z w : WithLp 2 (V × V)) :
    inner ℝ (otsukiJ V z) (otsukiJ V w) = inner ℝ z w := by
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, otsukiJ_fst, otsukiJ_snd,
    inner_neg_left, inner_neg_right, neg_neg]
  ring

private noncomputable def otsukiBilin {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (β : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    WithLp 2 (V × V) →ₗ[ℝ] WithLp 2 (V × V) →ₗ[ℝ] WithLp 2 (W × W) :=
  LinearMap.mk₂ ℝ
    (fun z₁ z₂ ↦ WithLp.toLp 2
      (β z₁.fst z₂.fst - β z₁.snd z₂.snd, β z₁.fst z₂.snd + β z₂.fst z₁.snd))
    (fun z₁ z₂ w ↦ WithLp.ofLp_injective 2 <| Prod.ext
      (by simp only [WithLp.ofLp_add, Prod.fst_add, WithLp.add_fst, WithLp.add_snd, map_add,
            LinearMap.add_apply]; abel)
      (by simp only [WithLp.ofLp_add, Prod.snd_add, WithLp.add_fst, WithLp.add_snd, map_add,
            LinearMap.add_apply]; abel))
    (fun c z₁ z₂ ↦ WithLp.ofLp_injective 2 <| Prod.ext
      (by simp only [WithLp.ofLp_smul, Prod.smul_fst, WithLp.smul_fst, WithLp.smul_snd, map_smul,
            LinearMap.smul_apply, smul_sub])
      (by simp only [WithLp.ofLp_smul, Prod.smul_snd, WithLp.smul_fst, WithLp.smul_snd, map_smul,
            LinearMap.smul_apply, smul_add]))
    (fun z w₁ w₂ ↦ WithLp.ofLp_injective 2 <| Prod.ext
      (by simp only [WithLp.ofLp_add, Prod.fst_add, WithLp.add_fst, WithLp.add_snd, map_add]; abel)
      (by simp only [WithLp.ofLp_add, Prod.snd_add, WithLp.add_fst, WithLp.add_snd, map_add,
            LinearMap.add_apply]; abel))
    (fun c z w ↦ WithLp.ofLp_injective 2 <| Prod.ext
      (by simp only [WithLp.ofLp_smul, Prod.smul_fst, WithLp.smul_fst, WithLp.smul_snd, map_smul,
            smul_sub])
      (by simp only [WithLp.ofLp_smul, Prod.smul_snd, WithLp.smul_fst, WithLp.smul_snd, map_smul,
            LinearMap.smul_apply, smul_add]))

private lemma otsukiBilin_apply {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (β : V →ₗ[ℝ] V →ₗ[ℝ] W) (z₁ z₂ : WithLp 2 (V × V)) :
    otsukiBilin β z₁ z₂ =
      WithLp.toLp 2 (β z₁.fst z₂.fst - β z₁.snd z₂.snd, β z₁.fst z₂.snd + β z₂.fst z₁.snd) :=
  rfl

private lemma otsukiBilin_symm {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {β : V →ₗ[ℝ] V →ₗ[ℝ] W} (hβ : IsAnisotropicSymm β)
    (z₁ z₂ : WithLp 2 (V × V)) :
    otsukiBilin β z₁ z₂ = otsukiBilin β z₂ z₁ := by
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
  · rw [hβ.symm z₁.fst z₂.fst, hβ.symm z₁.snd z₂.snd]
  · rw [add_comm]

private lemma otsukiBilin_otsukiJ_right {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {β : V →ₗ[ℝ] V →ₗ[ℝ] W} (hβ : IsAnisotropicSymm β)
    (z w : WithLp 2 (V × V)) :
    otsukiBilin β z (otsukiJ V w) = otsukiJ W (otsukiBilin β z w) := by
  rw [otsukiBilin_apply, otsukiBilin_apply]
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
  · simp only [otsukiJ_fst, otsukiJ_snd, WithLp.toLp_snd, map_neg, neg_add_rev, sub_eq_add_neg]
    rw [hβ.symm w.fst z.snd, add_comm]
  · simp only [otsukiJ_fst, otsukiJ_snd, WithLp.toLp_fst, map_neg, LinearMap.neg_apply,
      sub_eq_add_neg, hβ.symm w.snd z.snd]

private lemma otsukiBilin_self_otsukiJ {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {β : V →ₗ[ℝ] V →ₗ[ℝ] W} (hβ : IsAnisotropicSymm β)
    (w : WithLp 2 (V × V)) :
    otsukiBilin β (otsukiJ V w) (otsukiJ V w) = -otsukiBilin β w w := by
  rw [otsukiBilin_apply, otsukiBilin_apply, ← WithLp.toLp_neg]
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
  · simp only [otsukiJ_fst, otsukiJ_snd, Prod.fst_neg, map_neg, LinearMap.neg_apply, neg_neg,
      neg_sub]
  · simp only [otsukiJ_fst, otsukiJ_snd, Prod.snd_neg, map_neg, LinearMap.neg_apply, neg_add_rev]
    rw [hβ.symm w.fst w.snd, add_comm]

private lemma otsukiBilin_add_smul {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {β : V →ₗ[ℝ] V →ₗ[ℝ] W} (hβ : IsAnisotropicSymm β)
    (z w : WithLp 2 (V × V)) (t : ℝ) :
    otsukiBilin β (z + t • w) (z + t • w) =
      otsukiBilin β z z + (2 * t) • otsukiBilin β z w + (t ^ 2) • otsukiBilin β w w := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    otsukiBilin_symm hβ w z, smul_add, smul_smul]
  rw [sq]
  module

private lemma otsukiBilin_smul_diag {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (β : V →ₗ[ℝ] V →ₗ[ℝ] W) (c : ℝ) (z : WithLp 2 (V × V)) :
    otsukiBilin β (c • z) (c • z) = (c ^ 2) • otsukiBilin β z z := by
  simp only [map_smul, LinearMap.smul_apply, smul_smul, sq]

private lemma continuous_otsukiBilin_diag {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (β : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    Continuous (fun z : WithLp 2 (V × V) ↦ otsukiBilin β z z) := by
  let Φ : WithLp 2 (V × V) →ₗ[ℝ] (WithLp 2 (V × V) →L[ℝ] WithLp 2 (W × W)) :=
    { toFun := fun z ↦ (otsukiBilin β z).toContinuousLinearMap
      map_add' := fun z₁ z₂ ↦ ContinuousLinearMap.ext fun w ↦ by simp
      map_smul' := fun c z ↦ ContinuousLinearMap.ext fun w ↦ by simp }
  have hΦ : Continuous Φ := Φ.continuous_of_finiteDimensional
  have hev : Continuous (fun p : (WithLp 2 (V × V) →L[ℝ] WithLp 2 (W × W)) × WithLp 2 (V × V) ↦
      p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  exact hev.comp (hΦ.prodMk continuous_id)

private lemma otsuki_sphere_step {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (β : V →ₗ[ℝ] V →ₗ[ℝ] W) {z₀ w : WithLp 2 (V × V)} (hz₀ : ‖z₀‖ = 1)
    (hzw : inner ℝ z₀ w = 0) (t : ℝ) :
    let u := z₀ + t • w
    let zt := ‖u‖⁻¹ • u
    zt ∈ Metric.sphere (0 : WithLp 2 (V × V)) 1 ∧
      ‖u‖ ^ 2 = 1 + t ^ 2 * ‖w‖ ^ 2 ∧
      otsukiBilin β zt zt = (‖u‖ ^ 2)⁻¹ • otsukiBilin β u u := by
  intro u zt
  have hu_sq : ‖u‖ ^ 2 = 1 + t ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_add_sq_real, hz₀, one_pow, real_inner_smul_right, hzw, mul_zero, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hu_pos : 0 < ‖u‖ := by
    have h1 : (0 : ℝ) < 1 + t ^ 2 * ‖w‖ ^ 2 := by positivity
    nlinarith [norm_nonneg u]
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp hu_pos.ne'
  have hzt_sphere : zt ∈ Metric.sphere (0 : WithLp 2 (V × V)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact norm_smul_inv_norm hu_ne
  have hQzt : otsukiBilin β zt zt = (‖u‖ ^ 2)⁻¹ • otsukiBilin β u u := by
    rw [otsukiBilin_smul_diag, inv_pow]
  exact ⟨hzt_sphere, hu_sq, hQzt⟩

private lemma otsuki_surj_contradiction {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {β : V →ₗ[ℝ] V →ₗ[ℝ] W} (hβ : IsAnisotropicSymm β)
    {z₀ w : WithLp 2 (V × V)} (hz₀_norm : ‖z₀‖ = 1)
    (hQz₀_ne : otsukiBilin β z₀ z₀ ≠ 0)
    (hz₀_min : IsMinOn (fun z : WithLp 2 (V × V) ↦ ‖otsukiBilin β z z‖ ^ 2)
      (Metric.sphere 0 1) z₀)
    (hw_orth : inner ℝ z₀ w = 0)
    (hw_B : otsukiBilin β z₀ w = -otsukiBilin β z₀ z₀) : False := by
  let R : ℝ := ‖otsukiBilin β z₀ z₀‖
  let M : ℝ := ‖otsukiBilin β w w‖
  have hR_pos : 0 < R := norm_pos_iff.mpr hQz₀_ne
  let t : ℝ := min (1 / 2) (R / (M + 1))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hR_pos (by positivity))
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_bound : t ≤ R / (M + 1) := min_le_right _ _
  obtain ⟨hzt_sph, hu_sq, hQzt⟩ := otsuki_sphere_step β hz₀_norm hw_orth t
  let u := z₀ + t • w
  let zt := ‖u‖⁻¹ • u
  have hQu : otsukiBilin β u u = (1 - 2 * t) • otsukiBilin β z₀ z₀ +
      (t ^ 2) • otsukiBilin β w w := by
    simp only [u, otsukiBilin_add_smul hβ, hw_B, smul_neg, sub_smul, one_smul]
    abel
  have hu_ge_one : 1 ≤ ‖u‖ ^ 2 := by
    rw [hu_sq]
    linarith [mul_nonneg (sq_nonneg t) (sq_nonneg ‖w‖)]
  have hQzt_norm : ‖otsukiBilin β zt zt‖ ≤ ‖otsukiBilin β u u‖ := by
    rw [hQzt, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hu_ge_one)
  have hQu_norm : ‖otsukiBilin β u u‖ ≤ (1 - 2 * t) * R + t ^ 2 * M := by
    rw [hQu]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (sq_nonneg _)]
  have htM_lt : t * M < R := by
    have h1 : t * M ≤ (R / (M + 1)) * M := mul_le_mul_of_nonneg_right ht_bound (norm_nonneg _)
    have h2 : (R / (M + 1)) * M < R := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (otsukiBilin β w w)]
    exact h1.trans_lt h2
  have hQu_lt : (1 - 2 * t) * R + t ^ 2 * M < R := by
    nlinarith [mul_pos ht_pos (show 0 < 2 * R - t * M by linarith)]
  have hQzt_lt : ‖otsukiBilin β zt zt‖ < R := hQzt_norm.trans_lt (hQu_norm.trans_lt hQu_lt)
  have hmin_le : R ^ 2 ≤ ‖otsukiBilin β zt zt‖ ^ 2 := hz₀_min hzt_sph
  have hsq_lt : ‖otsukiBilin β zt zt‖ ^ 2 < R ^ 2 := by
    nlinarith [norm_nonneg (otsukiBilin β zt zt)]
  exact absurd hmin_le (not_le_of_gt hsq_lt)

private lemma otsuki_not_surj_contradiction {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {β : V →ₗ[ℝ] V →ₗ[ℝ] W} (hβ : IsAnisotropicSymm β)
    {z₀ w₁ : WithLp 2 (V × V)} (hz₀_norm : ‖z₀‖ = 1)
    (hQz₀_ne : otsukiBilin β z₀ z₀ ≠ 0)
    (hz₀_min : IsMinOn (fun z : WithLp 2 (V × V) ↦ ‖otsukiBilin β z z‖ ^ 2)
      (Metric.sphere 0 1) z₀)
    (hw₁_ne : w₁ ≠ 0) (hw₁_orth : inner ℝ z₀ w₁ = 0)
    (hw₁_B : otsukiBilin β z₀ w₁ = 0)
    (hw₁_inner : inner ℝ (otsukiBilin β z₀ z₀) (otsukiBilin β w₁ w₁) ≤ 0) : False := by
  let R2 : ℝ := ‖otsukiBilin β z₀ z₀‖ ^ 2
  let A : ℝ := ‖w₁‖ ^ 2 * R2
  let C : ℝ := ‖otsukiBilin β w₁ w₁‖ ^ 2
  have hw₁_sq_pos : 0 < ‖w₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw₁_ne)
  have hR2_pos : 0 < R2 := sq_pos_of_pos (norm_pos_iff.mpr hQz₀_ne)
  have hA_pos : 0 < A := mul_pos hw₁_sq_pos hR2_pos
  let t : ℝ := min 1 (A / (C + 1))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hA_pos (by positivity))
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have ht_bound : t ≤ A / (C + 1) := min_le_right _ _
  obtain ⟨hzt_sph, hu_sq, hQzt⟩ := otsuki_sphere_step β hz₀_norm hw₁_orth t
  let u := z₀ + t • w₁
  let zt := ‖u‖⁻¹ • u
  have hQu : otsukiBilin β u u = otsukiBilin β z₀ z₀ + (t ^ 2) • otsukiBilin β w₁ w₁ := by
    simp only [u, otsukiBilin_add_smul hβ, hw₁_B, smul_zero, add_zero]
  have hQu_sq : ‖otsukiBilin β u u‖ ^ 2 ≤ R2 + t ^ 4 * C := by
    rw [hQu, norm_add_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (sq_nonneg _)]
    have hmid : 2 * (t ^ 2 * inner ℝ (otsukiBilin β z₀ z₀) (otsukiBilin β w₁ w₁)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hw₁_inner)
    have hpow : (t ^ 2 * ‖otsukiBilin β w₁ w₁‖) ^ 2 = t ^ 4 * C := by simp only [C]; ring
    linarith
  have hQzt_sq : (‖u‖ ^ 2) ^ 2 * ‖otsukiBilin β zt zt‖ ^ 2 = ‖otsukiBilin β u u‖ ^ 2 := by
    dsimp only [zt]
    rw [hQzt, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), mul_pow, inv_pow]
    dsimp only [u]
    have hu_sq_ne : (‖z₀ + t • w₁‖ ^ 2) ^ 2 ≠ 0 := by rw [hu_sq]; positivity
    rw [← mul_assoc, mul_inv_cancel₀ hu_sq_ne, one_mul]
  have ht_sq_le : t ^ 2 ≤ t := by
    rw [sq]
    exact mul_le_of_le_one_right ht_pos.le ht_le_one
  have htC_lt : t ^ 2 * C < 2 * A := by
    have hC_nonneg : 0 ≤ C := sq_nonneg _
    have h1 : t ^ 2 * C ≤ t * C := mul_le_mul_of_nonneg_right ht_sq_le hC_nonneg
    have h2 : t * C ≤ (A / (C + 1)) * C := mul_le_mul_of_nonneg_right ht_bound hC_nonneg
    have h3 : (A / (C + 1)) * C < A := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      linarith [hA_pos]
    linarith
  have hexp : (‖u‖ ^ 2) ^ 2 * R2 = R2 + 2 * t ^ 2 * A + t ^ 4 * ‖w₁‖ ^ 4 * R2 := by
    rw [hu_sq]; simp only [A]; ring
  have h_extra : 0 ≤ t ^ 4 * ‖w₁‖ ^ 4 * R2 := by positivity
  have h_gap : t ^ 4 * C < 2 * t ^ 2 * A := by
    have h0 : t ^ 2 * (t ^ 2 * C) < t ^ 2 * (2 * A) :=
      mul_lt_mul_of_pos_left htC_lt (sq_pos_of_pos ht_pos)
    linarith
  have h_step2 : R2 + t ^ 4 * C < (‖u‖ ^ 2) ^ 2 * R2 := by linarith
  have h_mul_lt : (‖u‖ ^ 2) ^ 2 * ‖otsukiBilin β zt zt‖ ^ 2 < (‖u‖ ^ 2) ^ 2 * R2 :=
    (hQzt_sq ▸ hQu_sq).trans_lt h_step2
  have hu_sq_sq_pos : 0 < (‖u‖ ^ 2) ^ 2 := by rw [hu_sq]; positivity
  exact absurd (hz₀_min hzt_sph) (not_le_of_gt (lt_of_mul_lt_mul_left h_mul_lt hu_sq_sq_pos.le))

private lemma otsuki_rotate_pair {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {β : V →ₗ[ℝ] V →ₗ[ℝ] W} (hβ : IsAnisotropicSymm β)
    {z₀ : WithLp 2 (V × V)} (hz₀_norm : ‖z₀‖ = 1) (hQ_zero : otsukiBilin β z₀ z₀ = 0) :
    ∃ X Y : V, LinearIndependent ℝ ![X, Y] ∧ inner ℝ X Y = 0 ∧ ‖Y‖ = 1 ∧ 1 ≤ ‖X‖ ∧
      β X X = β Y Y ∧ β X Y = 0 := by
  have hQ_fst : β z₀.fst z₀.fst = β z₀.snd z₀.snd := by
    have h0 := congrArg WithLp.fst hQ_zero
    simp only [otsukiBilin_apply, WithLp.toLp_fst, WithLp.zero_fst, sub_eq_zero] at h0
    exact h0
  have hQ_snd : β z₀.fst z₀.snd = 0 := by
    have h0 := congrArg WithLp.snd hQ_zero
    simp only [otsukiBilin_apply, WithLp.toLp_snd, WithLp.zero_snd, ← two_smul ℝ] at h0
    exact (smul_eq_zero.mp h0).resolve_left two_ne_zero
  have hβ_yx : β z₀.snd z₀.fst = 0 := by rw [hβ.symm, hQ_snd]
  let u : ℝ → V := fun θ ↦ Real.cos θ • z₀.fst - Real.sin θ • z₀.snd
  let v : ℝ → V := fun θ ↦ Real.sin θ • z₀.fst + Real.cos θ • z₀.snd
  have hu_diag : ∀ θ, β (u θ) (u θ) = β z₀.fst z₀.fst := fun θ ↦ by
    simp only [u, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hQ_fst, hQ_snd,
      hβ_yx, smul_zero, sub_zero, zero_sub, smul_neg, sub_neg_eq_add, smul_smul]
    rw [← add_smul, ← sq, ← sq, Real.cos_sq_add_sin_sq, one_smul]
  have hv_diag : ∀ θ, β (v θ) (v θ) = β z₀.fst z₀.fst := fun θ ↦ by
    simp only [v, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hQ_fst, hQ_snd,
      hβ_yx, smul_zero, add_zero, zero_add, smul_smul]
    rw [← add_smul, ← sq, ← sq, Real.sin_sq_add_cos_sq, one_smul]
  have huv_off : ∀ θ, β (u θ) (v θ) = 0 := fun θ ↦ by
    simp only [u, v, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      hQ_fst, hQ_snd, hβ_yx, smul_zero, sub_zero, zero_sub, smul_neg, smul_smul]
    rw [mul_comm (Real.sin θ), add_neg_cancel]
  let g : ℝ → ℝ := fun θ ↦ inner ℝ (u θ) (v θ)
  have hg_cont : Continuous g := Continuous.inner
    ((Real.continuous_cos.smul continuous_const).sub (Real.continuous_sin.smul continuous_const))
    ((Real.continuous_sin.smul continuous_const).add (Real.continuous_cos.smul continuous_const))
  have hg_pi_half : g (Real.pi / 2) = -g 0 := by
    simp only [g, u, v, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
      one_smul, zero_smul, sub_zero, add_zero, zero_add, zero_sub, inner_neg_right,
      real_inner_comm]
  have h0_mem : (0 : ℝ) ∈ Set.uIcc (g 0) (g (Real.pi / 2)) := by
    rw [hg_pi_half]
    rcases le_total (g 0) 0 with h | h
    · exact Set.mem_uIcc.mpr (Or.inl ⟨h, neg_nonneg.mpr h⟩)
    · exact Set.mem_uIcc.mpr (Or.inr ⟨neg_nonpos.mpr h, h⟩)
  obtain ⟨θ, -, hθ⟩ := intermediate_value_uIcc hg_cont.continuousOn h0_mem
  have hz₀_ne_both : z₀.fst ≠ 0 ∨ z₀.snd ≠ 0 := by
    by_contra! hboth
    have hnorm0 : ‖z₀‖ ^ 2 = 0 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, hboth.1, hboth.2]
      simp
    rw [hz₀_norm, one_pow] at hnorm0
    norm_num at hnorm0
  have hβ_z₀_ne : β z₀.fst z₀.fst ≠ 0 := by
    rcases hz₀_ne_both with hf | hs
    · exact hβ.ne_zero_of_ne_zero hf
    · rw [hQ_fst]
      exact hβ.ne_zero_of_ne_zero hs
  have hu_ne : u θ ≠ 0 := fun h ↦ by
    have hu0 := hu_diag θ
    rw [h, map_zero] at hu0
    exact hβ_z₀_ne hu0.symm
  have hv_ne : v θ ≠ 0 := fun h ↦ by
    have hv0 := hv_diag θ
    rw [h, map_zero] at hv0
    exact hβ_z₀_ne hv0.symm
  have h_finish : ∀ {p q : V}, p ≠ 0 → q ≠ 0 → ‖q‖ ≤ ‖p‖ → inner ℝ p q = 0 →
      β p p = β q q → β p q = 0 →
      ∃ X Y : V, LinearIndependent ℝ ![X, Y] ∧ inner ℝ X Y = 0 ∧ ‖Y‖ = 1 ∧ 1 ≤ ‖X‖ ∧
        β X X = β Y Y ∧ β X Y = 0 := by
    intro p q _ hq hle hpq_in hpq_diag hpq_off
    let c : ℝ := ‖q‖⁻¹
    have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
    have hc_pos : 0 < c := inv_pos.mpr hq_pos
    let X : V := c • p
    let Y : V := c • q
    have hY_norm : ‖Y‖ = 1 := norm_smul_inv_norm hq
    have hX_norm : 1 ≤ ‖X‖ := by
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le,
        show (1 : ℝ) = c * ‖q‖ from (inv_mul_cancel₀ hq_pos.ne').symm]
      exact mul_le_mul_of_nonneg_left hle hc_pos.le
    have hX_ne : X ≠ 0 := fun h ↦ by rw [h, norm_zero] at hX_norm; norm_num at hX_norm
    have hY_ne : Y ≠ 0 := fun h ↦ by rw [h, norm_zero] at hY_norm; norm_num at hY_norm
    have hXY_in : inner ℝ X Y = 0 := by
      simp [X, Y, inner_smul_left, inner_smul_right, hpq_in]
    have hXY_diag : β X X = β Y Y := by simp [X, Y, map_smul, hpq_diag]
    have hXY_off : β X Y = 0 := by simp [X, Y, map_smul, hpq_off]
    have hli : LinearIndependent ℝ ![X, Y] := by
      rw [LinearIndependent.pair_iff]
      intro a b hab
      have h1 := congrArg (inner ℝ X) hab
      simp only [inner_add_right, inner_smul_right, hXY_in, mul_zero, add_zero, inner_zero_right,
        real_inner_self_eq_norm_sq] at h1
      have ha : a = 0 :=
        (mul_eq_zero.mp h1).resolve_right (sq_pos_of_pos (norm_pos_iff.mpr hX_ne)).ne'
      have h2 := congrArg (fun z ↦ inner ℝ z Y) hab
      simp only [inner_add_left, inner_smul_left, hXY_in, mul_zero, zero_add, inner_zero_left,
        real_inner_self_eq_norm_sq] at h2
      have hb : b = 0 :=
        (mul_eq_zero.mp h2).resolve_right (sq_pos_of_pos (norm_pos_iff.mpr hY_ne)).ne'
      exact ⟨ha, hb⟩
    exact ⟨X, Y, hli, hXY_in, hY_norm, hX_norm, hXY_diag, hXY_off⟩
  rcases le_total ‖v θ‖ ‖u θ‖ with hle | hle
  · exact h_finish hu_ne hv_ne hle hθ ((hu_diag θ).trans (hv_diag θ).symm) (huv_off θ)
  · exact h_finish hv_ne hu_ne hle (by rw [real_inner_comm]; exact hθ)
      ((hv_diag θ).trans (hu_diag θ).symm) (by rw [hβ.symm, huv_off θ])

private lemma exists_otsuki_pair_inner {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {β : V →ₗ[ℝ] V →ₗ[ℝ] W}
    (hV : 2 ≤ Module.finrank ℝ V) (hW : Module.finrank ℝ W ≤ Module.finrank ℝ V - 1)
    (hβ : IsAnisotropicSymm β) :
    ∃ X Y : V, LinearIndependent ℝ ![X, Y] ∧ inner ℝ X Y = 0 ∧ ‖Y‖ = 1 ∧ 1 ≤ ‖X‖ ∧
      β X X = β Y Y ∧ β X Y = 0 := by
  let Z := WithLp 2 (V × V)
  let W₂ := WithLp 2 (W × W)
  have hV_pos : 0 < Module.finrank ℝ V := lt_of_lt_of_le (by norm_num) hV
  have hNontrivV : Nontrivial V := Module.finrank_pos_iff.mp hV_pos
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let z_init : Z := WithLp.toLp 2 (‖v₀‖⁻¹ • v₀, (0 : V))
  have hz_init_sphere : z_init ∈ Metric.sphere (0 : Z) 1 := by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀), norm_zero]
    norm_num
  have : ProperSpace Z := FiniteDimensional.proper ℝ Z
  have hmin_ex := (isCompact_sphere (0 : Z) 1).exists_isMinOn ⟨z_init, hz_init_sphere⟩
    ((continuous_otsukiBilin_diag β).norm.pow 2).continuousOn
  obtain ⟨z₀, hz₀_sphere, hz₀_min⟩ := hmin_ex
  have hz₀_norm : ‖z₀‖ = 1 := mem_sphere_zero_iff_norm.mp hz₀_sphere
  have hQ_zero : otsukiBilin β z₀ z₀ = 0 := by
    by_contra hQz₀_ne
    let S : Submodule ℝ Z := Submodule.span ℝ ({z₀, otsukiJ V z₀} : Set Z)
    let U : Submodule ℝ Z := Sᗮ
    have hmem_U : ∀ w : Z, w ∈ U ↔ inner ℝ z₀ w = 0 ∧ inner ℝ (otsukiJ V z₀) w = 0 := by
      intro w
      rw [Submodule.mem_orthogonal]
      refine ⟨fun h ↦ ⟨h z₀ (Submodule.subset_span (by simp)),
          h (otsukiJ V z₀) (Submodule.subset_span (by simp))⟩, ?_⟩
      rintro ⟨h1, h2⟩ u hu
      have hspan : S = (ℝ ∙ z₀) ⊔ (ℝ ∙ otsukiJ V z₀) := Submodule.span_insert z₀ _
      rw [show S = (ℝ ∙ z₀) ⊔ (ℝ ∙ otsukiJ V z₀) from hspan] at hu
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
      simp [inner_add_left, inner_smul_left, h1, h2]
    have hdim_Z : Module.finrank ℝ Z = 2 * Module.finrank ℝ V := by
      rw [(WithLp.linearEquiv 2 ℝ (V × V)).finrank_eq, Module.finrank_prod, two_mul]
    have hdim_W₂ : Module.finrank ℝ W₂ = 2 * Module.finrank ℝ W := by
      rw [(WithLp.linearEquiv 2 ℝ (W × W)).finrank_eq, Module.finrank_prod, two_mul]
    have hdim_S : Module.finrank ℝ S ≤ 2 := by
      classical
      have hle := finrank_span_le_card (R := ℝ) ({z₀, otsukiJ V z₀} : Set Z)
      have hcard : ({z₀, otsukiJ V z₀} : Set Z).toFinset.card ≤ 2 := by
        simpa using Finset.card_insert_le z₀ {otsukiJ V z₀}
      exact hle.trans hcard
    have hdim_orth : Module.finrank ℝ S + Module.finrank ℝ U = Module.finrank ℝ Z :=
      S.finrank_add_finrank_orthogonal
    have hdim_W₂_le_U : Module.finrank ℝ W₂ ≤ Module.finrank ℝ U := by omega
    let T : U →ₗ[ℝ] W₂ := (otsukiBilin β z₀).domRestrict U
    by_cases hsurj : LinearMap.range T = ⊤
    · obtain ⟨w, hw⟩ :=
        LinearMap.mem_range.mp (hsurj.symm ▸ Submodule.mem_top : -otsukiBilin β z₀ z₀ ∈ _)
      exact otsuki_surj_contradiction hβ hz₀_norm hQz₀_ne hz₀_min
        ((hmem_U w.1).mp w.2).1 hw
    · have hrange_lt : Module.finrank ℝ (LinearMap.range T) < Module.finrank ℝ W₂ :=
        Submodule.finrank_lt hsurj
      have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker T) := by
        have hrank := T.finrank_range_add_finrank_ker
        omega
      have hker_nontriv : Nontrivial (LinearMap.ker T) := Module.finrank_pos_iff.mp hker_pos
      obtain ⟨w₀, hw₀_ne⟩ := exists_ne (0 : LinearMap.ker T)
      have hw₀U_ne : (w₀ : U) ≠ 0 := fun h ↦ hw₀_ne (Subtype.ext h)
      have hw₀Z_ne : (w₀.1 : Z) ≠ 0 := fun h ↦ hw₀U_ne (Subtype.ext h)
      have hw₀_orth : inner ℝ z₀ w₀.1.1 = 0 ∧ inner ℝ (otsukiJ V z₀) w₀.1.1 = 0 :=
        (hmem_U w₀.1.1).mp w₀.1.2
      have hw₀_B : otsukiBilin β z₀ w₀.1.1 = 0 := w₀.2
      have hJw₀_ne : otsukiJ V w₀.1.1 ≠ 0 := by
        rw [← norm_ne_zero_iff, norm_otsukiJ, norm_ne_zero_iff]
        exact hw₀Z_ne
      have hJw₀_orth : inner ℝ z₀ (otsukiJ V w₀.1.1) = 0 := by
        have h1 := inner_otsukiJ_left z₀ w₀.1.1
        rw [hw₀_orth.2] at h1
        linarith
      have hJw₀_B : otsukiBilin β z₀ (otsukiJ V w₀.1.1) = 0 := by
        rw [otsukiBilin_otsukiJ_right hβ, hw₀_B, map_zero]
      by_cases hle : inner ℝ (otsukiBilin β z₀ z₀) (otsukiBilin β w₀.1.1 w₀.1.1) ≤ 0
      · exact otsuki_not_surj_contradiction hβ hz₀_norm hQz₀_ne hz₀_min hw₀Z_ne hw₀_orth.1
          hw₀_B hle
      · refine otsuki_not_surj_contradiction hβ hz₀_norm hQz₀_ne hz₀_min hJw₀_ne hJw₀_orth
          hJw₀_B ?_
        rw [otsukiBilin_self_otsukiJ hβ w₀.1.1, inner_neg_right]
        linarith
  exact otsuki_rotate_pair hβ hz₀_norm hQ_zero

end OtsukiHelpers

section MainTheorems

/-- **Otsuki's bilinear lemma**: for an anisotropic symmetric real bilinear map
`β : V →ₗ[ℝ] V →ₗ[ℝ] W` from a finite-dimensional real inner product space `V` (`2 ≤ finrank ℝ V`)
into a finite-dimensional real vector space `W` with `finrank ℝ W ≤ finrank ℝ V - 1`, there exist
linearly independent orthogonal vectors `X, Y : V` with `‖Y‖ = 1`, `1 ≤ ‖X‖`, `β X X = β Y Y`, and
`β X Y = 0`. -/
theorem exists_orthogonal_otsuki_pair {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    {β : V →ₗ[ℝ] V →ₗ[ℝ] W}
    (hV : 2 ≤ Module.finrank ℝ V) (hW : Module.finrank ℝ W ≤ Module.finrank ℝ V - 1)
    (hβ : IsAnisotropicSymm β) :
    ∃ X Y : V, LinearIndependent ℝ ![X, Y] ∧ inner ℝ X Y = 0 ∧ ‖Y‖ = 1 ∧ 1 ≤ ‖X‖ ∧
      β X X = β Y Y ∧ β X Y = 0 := by
  let b := Module.finBasis ℝ W
  let e : W ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) :=
    b.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ W) → ℝ)).symm
  have hβ' : IsAnisotropicSymm (β.compr₂ e.toLinearMap) :=
    hβ.comp e.toLinearMap e.injective
  have hW' : Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) ≤
      Module.finrank ℝ V - 1 := by
    simpa [finrank_euclideanSpace_fin] using hW
  obtain ⟨X, Y, hli, hXY, hY, hX, hdiag, hoff⟩ :=
    exists_otsuki_pair_inner hV hW' hβ'
  refine ⟨X, Y, hli, hXY, hY, hX, e.injective ?_, e.injective ?_⟩
  · simpa using hdiag
  · simpa using hoff

/-- Specialization of Otsuki's bilinear lemma (`exists_orthogonal_otsuki_pair`) to
`EuclideanSpace ℝ (Fin k)` and `EuclideanSpace ℝ (Fin q)` for `2 ≤ k` and `q ≤ k - 1`. -/
theorem exists_otsuki_pair_euclideanSpace {k q : ℕ}
    {β : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin q)}
    (hk : 2 ≤ k) (hq : q ≤ k - 1) (hβ : IsAnisotropicSymm β) :
    ∃ X Y : EuclideanSpace ℝ (Fin k),
      LinearIndependent ℝ ![X, Y] ∧ inner ℝ X Y = 0 ∧ ‖Y‖ = 1 ∧ 1 ≤ ‖X‖ ∧
        β X X = β Y Y ∧ β X Y = 0 := by
  simpa [finrank_euclideanSpace_fin] using
    exists_orthogonal_otsuki_pair
      (by simpa [finrank_euclideanSpace_fin] using hk)
      (by simpa [finrank_euclideanSpace_fin] using hq)
      hβ

/-- **Gauss–Otsuki algebraic curvature inequality**: if orthogonal vectors `X, Y : V` satisfy
`‖Y‖ = 1`, `1 ≤ ‖X‖`, `β X X = β Y Y`, and `β X Y = 0` for a bilinear map `β` into a real inner
product space `W` satisfying `c * ‖v‖ ^ 2 ≤ ‖β v v‖` with `0 ≤ c`, then
`c ^ 2 ≤ (inner ℝ (β X X) (β Y Y) - ‖β X Y‖ ^ 2) / (‖X‖ ^ 2 * ‖Y‖ ^ 2 - (inner ℝ X Y) ^ 2)`. -/
theorem le_div_sub_sq_of_otsuki_pair {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {β : V →ₗ[ℝ] V →ₗ[ℝ] W} {X Y : V} {c : ℝ}
    (hXY : inner ℝ X Y = 0) (hY : ‖Y‖ = 1) (hX : 1 ≤ ‖X‖)
    (hdiag : β X X = β Y Y) (hoff : β X Y = 0) (hc0 : 0 ≤ c)
    (hc : ∀ v : V, c * ‖v‖ ^ 2 ≤ ‖β v v‖) :
    c ^ 2 ≤ (inner ℝ (β X X) (β Y Y) - ‖β X Y‖ ^ 2) /
      (‖X‖ ^ 2 * ‖Y‖ ^ 2 - (inner ℝ X Y) ^ 2) := by
  have hcX : c * ‖X‖ ^ 2 ≤ ‖β Y Y‖ := by simpa [hdiag] using hc X
  have hcY : c ≤ ‖β Y Y‖ := by simpa [hY] using hc Y
  have hmul : c ^ 2 * ‖X‖ ^ 2 ≤ ‖β Y Y‖ ^ 2 := by
    have h1 : (c * ‖X‖ ^ 2) * c ≤ ‖β Y Y‖ * ‖β Y Y‖ :=
      mul_le_mul hcX hcY hc0 (norm_nonneg _)
    linarith
  have hX_sq_pos : 0 < ‖X‖ ^ 2 := by nlinarith
  have hnum : inner ℝ (β X X) (β Y Y) - ‖β X Y‖ ^ 2 = ‖β Y Y‖ ^ 2 := by
    rw [hdiag, hoff, norm_zero, zero_pow two_ne_zero, sub_zero, real_inner_self_eq_norm_sq]
  have hden : ‖X‖ ^ 2 * ‖Y‖ ^ 2 - (inner ℝ X Y) ^ 2 = ‖X‖ ^ 2 := by
    rw [hY, hXY, one_pow, mul_one, zero_pow two_ne_zero, sub_zero]
  rw [hnum, hden, le_div_iff₀ hX_sq_pos]
  exact hmul

end MainTheorems

section Examples

/-- Standard Euclidean inner-product pairing on `EuclideanSpace ℝ (Fin 2)` valued in
`EuclideanSpace ℝ (Fin 1)`, an anisotropic symmetric bilinear map illustrating
`IsAnisotropicSymm` and the Gauss–Otsuki inequality. -/
@[expose]
noncomputable def stdInnerBilinFinTwoToOne :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LinearMap.mk₂ ℝ
    (fun x y ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ inner ℝ x y))
    (fun x₁ x₂ y ↦ WithLp.ofLp_injective 2 <| funext fun _ ↦ inner_add_left x₁ x₂ y)
    (fun c x y ↦ WithLp.ofLp_injective 2 <| funext fun _ ↦ real_inner_smul_left x y c)
    (fun x y₁ y₂ ↦ WithLp.ofLp_injective 2 <| funext fun _ ↦ inner_add_right x y₁ y₂)
    (fun c x y ↦ WithLp.ofLp_injective 2 <| funext fun _ ↦ real_inner_smul_right x y c)

/-- Evaluating `stdInnerBilinFinTwoToOne` at `x, y` produces the constant `Fin 1` vector
`fun _ ↦ inner ℝ x y`. -/
@[simp, grind =]
theorem stdInnerBilinFinTwoToOne_apply (x y : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    stdInnerBilinFinTwoToOne x y i = inner ℝ x y :=
  rfl

/-- `stdInnerBilinFinTwoToOne` is anisotropic symmetric. -/
theorem isAnisotropicSymm_stdInnerBilinFinTwoToOne :
    IsAnisotropicSymm stdInnerBilinFinTwoToOne := by
  refine ⟨fun x y ↦ congrArg (WithLp.toLp 2) <| funext fun _ ↦ real_inner_comm y x,
    fun x hx h0 ↦ ?_⟩
  have hval := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) h0
  simp only [stdInnerBilinFinTwoToOne_apply, real_inner_self_eq_norm_sq, PiLp.zero_apply] at hval
  exact hx (norm_eq_zero.mp (sq_eq_zero_iff.mp hval))

/-- Application of `exists_otsuki_pair_euclideanSpace` to `stdInnerBilinFinTwoToOne`. -/
theorem exists_otsuki_pair_stdInnerBilinFinTwoToOne :
    ∃ X Y : EuclideanSpace ℝ (Fin 2),
      LinearIndependent ℝ ![X, Y] ∧ inner ℝ X Y = 0 ∧ ‖Y‖ = 1 ∧ 1 ≤ ‖X‖ ∧
        stdInnerBilinFinTwoToOne X X = stdInnerBilinFinTwoToOne Y Y ∧
        stdInnerBilinFinTwoToOne X Y = 0 :=
  exists_otsuki_pair_euclideanSpace (by decide) (by decide)
    isAnisotropicSymm_stdInnerBilinFinTwoToOne

/-- Application of `le_div_sub_sq_of_otsuki_pair` to `stdInnerBilinFinTwoToOne` with `c = 1`. -/
theorem le_div_sub_sq_stdInnerBilinFinTwoToOne :
    ∃ (X Y : EuclideanSpace ℝ (Fin 2)),
      inner ℝ X Y = 0 ∧ ‖Y‖ = 1 ∧ 1 ≤ ‖X‖ ∧
        stdInnerBilinFinTwoToOne X X = stdInnerBilinFinTwoToOne Y Y ∧
        stdInnerBilinFinTwoToOne X Y = 0 ∧
        (1 : ℝ) ^ 2 ≤
          (inner ℝ (stdInnerBilinFinTwoToOne X X) (stdInnerBilinFinTwoToOne Y Y) -
            ‖stdInnerBilinFinTwoToOne X Y‖ ^ 2) /
          (‖X‖ ^ 2 * ‖Y‖ ^ 2 - (inner ℝ X Y) ^ 2) := by
  obtain ⟨X, Y, _, hXY, hY, hX, hdiag, hoff⟩ := exists_otsuki_pair_stdInnerBilinFinTwoToOne
  refine ⟨X, Y, hXY, hY, hX, hdiag, hoff,
    le_div_sub_sq_of_otsuki_pair hXY hY hX hdiag hoff zero_le_one fun v ↦ ?_⟩
  rw [one_mul, EuclideanSpace.norm_eq (stdInnerBilinFinTwoToOne v v)]
  simp [stdInnerBilinFinTwoToOne_apply]

/-- Symmetric hyperbolic bilinear map `(x, y) ↦ (x 0 * y 0 - x 1 * y 1)` from
`EuclideanSpace ℝ (Fin 2)` to `EuclideanSpace ℝ (Fin 1)`, illustrating that anisotropy is
necessary in `exists_orthogonal_otsuki_pair`. -/
@[expose]
noncomputable def hyperbolicBilinFinTwoToOne :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LinearMap.mk₂ ℝ
    (fun x y ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x 0 * y 0 - x 1 * y 1))
    (fun x₁ x₂ y ↦ WithLp.ofLp_injective 2 <| funext fun _ ↦ by
      simp only [PiLp.add_apply]; ring)
    (fun c x y ↦ WithLp.ofLp_injective 2 <| funext fun _ ↦ by
      simp only [PiLp.smul_apply, smul_eq_mul]; ring)
    (fun x y₁ y₂ ↦ WithLp.ofLp_injective 2 <| funext fun _ ↦ by
      simp only [PiLp.add_apply]; ring)
    (fun c x y ↦ WithLp.ofLp_injective 2 <| funext fun _ ↦ by
      simp only [PiLp.smul_apply, smul_eq_mul]; ring)

/-- Evaluating `hyperbolicBilinFinTwoToOne` at `x, y` gives `x 0 * y 0 - x 1 * y 1`. -/
@[simp, grind =]
theorem hyperbolicBilinFinTwoToOne_apply (x y : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    hyperbolicBilinFinTwoToOne x y i = x 0 * y 0 - x 1 * y 1 :=
  rfl

/-- `hyperbolicBilinFinTwoToOne` is not anisotropic symmetric. -/
theorem not_isAnisotropicSymm_hyperbolicBilinFinTwoToOne :
    ¬ IsAnisotropicSymm hyperbolicBilinFinTwoToOne := by
  intro ⟨_, haniso⟩
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hv_ne : v ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
    norm_num [v] at h0
  have hv_diag : hyperbolicBilinFinTwoToOne v v = 0 :=
    WithLp.ofLp_injective 2 <| funext fun _ ↦ by norm_num [v]
  exact haniso v hv_ne hv_diag

/-- Sharpness counterexample: dropping anisotropy in `exists_orthogonal_otsuki_pair` fails even for
a symmetric bilinear map `EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
EuclideanSpace ℝ (Fin 1)` satisfying the dimension bounds. -/
theorem not_exists_otsuki_pair_hyperbolicBilinFinTwoToOne :
    ¬ ∃ X Y : EuclideanSpace ℝ (Fin 2),
      inner ℝ X Y = 0 ∧ ‖Y‖ = 1 ∧ 1 ≤ ‖X‖ ∧
        hyperbolicBilinFinTwoToOne X X = hyperbolicBilinFinTwoToOne Y Y ∧
        hyperbolicBilinFinTwoToOne X Y = 0 := by
  rintro ⟨X, Y, hXY, hY, hX, hdiag, hoff⟩
  have hXY' : X 0 * Y 0 + X 1 * Y 1 = 0 := by
    have h := hXY
    rw [PiLp.inner_apply, Fin.sum_univ_two] at h
    simpa [mul_comm] using h
  have hoff' : X 0 * Y 0 - X 1 * Y 1 = 0 :=
    congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) hoff
  have hdiag' : X 0 * X 0 - X 1 * X 1 = Y 0 * Y 0 - Y 1 * Y 1 :=
    congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) hdiag
  have hY_sq : Y 0 ^ 2 + Y 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hY
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h
    simpa [one_pow] using h
  have hX_sq : 1 ≤ X 0 ^ 2 + X 1 ^ 2 := by
    have h := sq_le_sq' (by linarith [norm_nonneg X]) hX
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h
    linarith
  have hprod0 : X 0 * Y 0 = 0 := by linarith
  have hprod1 : X 1 * Y 1 = 0 := by linarith
  rcases mul_eq_zero.mp hprod0 with hX0 | hY0
  · have hX1_sq : 1 ≤ X 1 ^ 2 := by nlinarith
    have hX1_ne : X 1 ≠ 0 := fun h ↦ by rw [h] at hX1_sq; norm_num at hX1_sq
    have hY1 : Y 1 = 0 := (mul_eq_zero.mp hprod1).resolve_left hX1_ne
    nlinarith
  · have hY1_sq : Y 1 ^ 2 = 1 := by nlinarith
    have hY1_ne : Y 1 ≠ 0 := fun h ↦ by rw [h] at hY1_sq; norm_num at hY1_sq
    have hX1 : X 1 = 0 := (mul_eq_zero.mp hprod1).resolve_right hY1_ne
    nlinarith

end Examples

end LinearMap.BilinMap
