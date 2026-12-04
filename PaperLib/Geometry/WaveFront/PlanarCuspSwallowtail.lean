module

public import PaperLib.Geometry.WaveFront.PlanarRecognition

import PaperLib.Analysis.Calculus.Flatness
import PaperLib.Analysis.Calculus.MalgrangeDivision.BorelFlat
import PaperLib.Analysis.Calculus.MalgrangeDivision.Division
import PaperLib.Analysis.Calculus.MalgrangeDivision.HadamardFactor
import PaperLib.Analysis.ODE.MoserFlow.Basic
import PaperLib.Geometry.WaveFront.PlanarHigherSetup
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Planar Cusp and Swallowtail Recognition Theorems

Sufficiency of the intrinsic Whitney–Rieger–Saji differential criteria for planar cusp and
swallowtail singularities, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Planar cusp sufficiency** (`WaveFront.isPlanarCuspAt_of_criterion`): a $C^\infty$ planar
   map germ satisfying `SatisfiesPlanarCuspCriterionAt g p` is locally $\mathcal{A}$-equivalent to
   `planarCuspModel` `(u, v) ↦ (u, v^3 + u v)` at `0`, proved via `isPlanarCusp_normalized`,
   `MalgrangeDivision.malgrange_preparation` at order `3`, and a Tschirnhaus coordinate change.
2. **Planar swallowtail sufficiency** (`WaveFront.isPlanarSwallowtailAt_of_criterion`): a
   $C^\infty$ planar map germ satisfying `SatisfiesPlanarSwallowtailCriterionAt g p` is locally
   $\mathcal{A}$-equivalent to `planarSwallowtailModel` `(u, v) ↦ (u, v^4 + u v)` at `0`, proved
   via `isPlanarSwallowtail_normalized`, Borel flat splitting, compact-parameter Malgrange
   division with flat perturbations, Hadamard factorization, and Moser homotopy conjugacy.
3. **Witnesses** (`WaveFront.planarCusp_sufficiency_witness`,
   `WaveFront.planarSwallowtail_sufficiency_witness`,
   `WaveFront.not_isPlanarCuspAt_fold_witness`): non-model sufficiency realizations and sharpness
   against a planar fold.

## Main declarations

* `WaveFront.isPlanarCuspAt_of_criterion`
* `WaveFront.isPlanarSwallowtailAt_of_criterion`
* `WaveFront.planarCusp_sufficiency_witness`
* `WaveFront.planarSwallowtail_sufficiency_witness`
* `WaveFront.not_isPlanarCuspAt_fold_witness`
-/

public section

open Filter Matrix Set Topology WithLp
open MalgrangeDivision (hadamard_factor_compact isFlatAt_add isFlatAt_comp_clm
  isFlatAt_fderiv_apply isFlatAt_mul_left isFlatAt_mul_right malgrange_division_compact_add_flat
  malgrange_preparation malgrange_quotient_iteratedDeriv_eq malgrange_quotient_value_eq
  malgrange_remainder_eq_taylor malgrange_remainder_fderiv_param)
open scoped ContDiff

namespace WaveFront

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Private planar calculus and jet-extraction helpers -/

private lemma toLp_zero : (toLp 2 ![(0 : ℝ), 0] : ℝ²) = 0 := by ext i; fin_cases i <;> simp

private lemma toLp_proj_self (q : ℝ²) : toLp 2 ![q 0, q 1] = q := by ext i; fin_cases i <;> simp

private lemma toLp_eq_smul (u v : ℝ) : (toLp 2 ![u, v] : ℝ²) =
    u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      v • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by ext i; fin_cases i <;> simp

private lemma eventually_differentiableAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono fun _ hy ↦
    hy.differentiableAt (by simp)

private lemma contDiffAt_vec2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {z : E} (ha : ContDiffAt ℝ ∞ a z) (hb : ContDiffAt ℝ ∞ b z) :
    ContDiffAt ℝ ∞ (fun q ↦ (toLp 2 ![a q, b q] : ℝ²)) z := by
  simp_rw [toLp_eq_smul]; exact (ha.smul contDiffAt_const).add (hb.smul contDiffAt_const)

private lemma fderiv_vec2_apply (w : ℝ²) {a b : ℝ² → ℝ} {z : ℝ²}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) :
    fderiv ℝ (fun q : ℝ² ↦ (toLp 2 ![a q, b q] : ℝ²)) z w =
      toLp 2 ![fderiv ℝ a z w, fderiv ℝ b z w] := by
  have hf : HasFDerivAt (fun q : ℝ² ↦ (toLp 2 ![a q, b q] : ℝ²))
      ((fderiv ℝ a z).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (fderiv ℝ b z).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) z := by
    simp_rw [toLp_eq_smul]; exact (ha.hasFDerivAt.smul_const _).add (hb.hasFDerivAt.smul_const _)
  rw [hf.fderiv]; ext i; fin_cases i <;> simp

private lemma partialU_vec2 {a b : ℝ² → ℝ} {z : ℝ²}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) :
    partialU (fun q : ℝ² ↦ (toLp 2 ![a q, b q] : ℝ²)) z =
      toLp 2 ![partialU a z, partialU b z] := by
  simp only [partialU_def]; exact fderiv_vec2_apply _ ha hb

private lemma partialV_vec2 {a b : ℝ² → ℝ} {z : ℝ²}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) :
    partialV (fun q : ℝ² ↦ (toLp 2 ![a q, b q] : ℝ²)) z =
      toLp 2 ![partialV a z, partialV b z] := by
  simp only [partialV_def]; exact fderiv_vec2_apply _ ha hb

private lemma planarJacDet_vec2 {a b : ℝ² → ℝ} {z : ℝ²}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) :
    planarJacDet (fun q : ℝ² ↦ (toLp 2 ![a q, b q] : ℝ²)) z =
      partialU a z * partialV b z - partialU b z * partialV a z := by
  rw [planarJacDet_def, partialU_vec2 ha hb, partialV_vec2 ha hb]; simp

private lemma contDiffAt_coord0 : ContDiff ℝ ∞ (fun q : ℝ² ↦ q 0) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).contDiff

private lemma contDiffAt_coord1 : ContDiff ℝ ∞ (fun q : ℝ² ↦ q 1) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).contDiff

private lemma partialU_coord0 (q : ℝ²) : partialU (fun r : ℝ² ↦ r 0) q = 1 := by
  rw [partialU_eq_deriv (contDiffAt_coord0.differentiable (by simp) q)]; simp

private lemma partialV_coord0 (q : ℝ²) : partialV (fun r : ℝ² ↦ r 0) q = 0 := by
  rw [partialV_eq_deriv (contDiffAt_coord0.differentiable (by simp) q)]; simp

private lemma fderiv_affine_apply (w : ℝ²) {f g : ℝ² → ℝ} {q : ℝ²} (c₁ c₂ : ℝ)
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    fderiv ℝ (fun y ↦ c₁ * f y + c₂ * g y) q w = c₁ * fderiv ℝ f q w + c₂ * fderiv ℝ g q w := by
  rw [((hf.hasFDerivAt.const_mul c₁).fun_add (hg.hasFDerivAt.const_mul c₂)).fderiv]; simp

private lemma hasDerivAt_horizSlice {f : ℝ² → ℝ} {u v : ℝ}
    (hf : DifferentiableAt ℝ f (toLp 2 ![u, v])) :
    HasDerivAt (fun t ↦ f (toLp 2 ![t, v])) (partialU f (toLp 2 ![u, v])) u := by
  have hl : HasDerivAt (fun t : ℝ ↦ (toLp 2 ![t, v] : ℝ²))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) u := by
    simp_rw [toLp_eq_smul]
    simpa using
      ((hasDerivAt_id u).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
        (v • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  simpa [Function.comp_def, partialU_def] using hf.hasFDerivAt.comp_hasDerivAt u hl

private lemma hasDerivAt_vertSlice {f : ℝ² → ℝ} {u v : ℝ}
    (hf : DifferentiableAt ℝ f (toLp 2 ![u, v])) :
    HasDerivAt (fun t ↦ f (toLp 2 ![u, t])) (partialV f (toLp 2 ![u, v])) v := by
  have hl : HasDerivAt (fun t : ℝ ↦ (toLp 2 ![u, t] : ℝ²))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) v := by
    simp_rw [toLp_eq_smul]
    simpa using (hasDerivAt_const v (u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).fun_add
      ((hasDerivAt_id v).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  simpa [Function.comp_def, partialV_def] using hf.hasFDerivAt.comp_hasDerivAt v hl

private lemma iteratedDeriv_vertSlice (n : ℕ) {f : ℝ² → ℝ} {u v : ℝ}
    (hf : ContDiffAt ℝ ∞ f (toLp 2 ![u, v])) :
    iteratedDeriv n (fun t ↦ f (toLp 2 ![u, t])) v = (partialV^[n] f) (toLp 2 ![u, v]) := by
  induction n generalizing f v with
  | zero => simp
  | succ n ih =>
    have hcont : ContinuousAt (fun t : ℝ ↦ (toLp 2 ![u, t] : ℝ²)) v :=
      (contDiffAt_vec2 (a := fun _ : ℝ ↦ u) (b := id) (z := v)
        contDiffAt_const contDiffAt_id).continuousAt
    have hderiv_ev : deriv (fun t ↦ f (toLp 2 ![u, t])) =ᶠ[𝓝 v]
        fun t ↦ partialV f (toLp 2 ![u, t]) := by
      filter_upwards [hcont.tendsto.eventually (eventually_differentiableAt hf)] with t ht
      rw [partialV_eq_deriv ht]; simp
    rw [iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq, ih (hf.partialV (m := ∞) (by simp)),
      Function.iterate_succ_apply]

private def L_uv : ℝ × ℝ →L[ℝ] ℝ² :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

private lemma L_uv_apply (v u : ℝ) : L_uv (v, u) = toLp 2 ![u, v] := by
  ext i; fin_cases i <;> simp [L_uv]

private lemma contDiff_vu_toLp : ContDiff ℝ ∞ (fun vu : ℝ × ℝ ↦ (toLp 2 ![vu.2, vu.1] : ℝ²)) := by
  rw [show (fun vu : ℝ × ℝ ↦ (toLp 2 ![vu.2, vu.1] : ℝ²)) = L_uv from
    funext fun vu ↦ (L_uv_apply vu.1 vu.2).symm]
  exact L_uv.contDiff

private lemma contDiff_vert_toLp : ContDiff ℝ ∞ (fun v : ℝ ↦ (toLp 2 ![0, v] : ℝ²)) :=
  contDiff_vu_toLp.comp (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ))))

private lemma contDiff_z_toLp :
    ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) ↦ (toLp 2 ![z.2.2, z.1] : ℝ²)) :=
  contDiff_vu_toLp.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))

private lemma isFlatAt_partialV_iterate {f : ℝ² → ℝ} (hf : ContDiff.IsFlatAt f 0) (n : ℕ) :
    ContDiff.IsFlatAt (partialV^[n] f) 0 := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact isFlatAt_fderiv_apply (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ih

private lemma iteratedDeriv_vertSlice_flat {f : ℝ² → ℝ} (hf : ContDiff.IsFlatAt f 0) (n : ℕ) :
    iteratedDeriv n (fun t ↦ f (toLp 2 ![0, t])) 0 = 0 := by
  rw [iteratedDeriv_vertSlice n (by simpa [toLp_zero] using hf.contDiffAt), toLp_zero]
  exact (isFlatAt_partialV_iterate hf n).apply_eq_zero

private lemma tschirnhaus_cubic_id (v A₀ A₁ A₂ : ℝ) :
    (v + A₂ / 3) ^ 3 + (A₁ - A₂ ^ 2 / 3) * (v + A₂ / 3) +
        (A₀ - A₁ * A₂ / 3 + 2 * A₂ ^ 3 / 27) = v ^ 3 + A₂ * v ^ 2 + A₁ * v + A₀ := by ring

private lemma hasDerivAt_fin3_poly (c : Fin 3 → ℝ) :
    HasDerivAt (fun v : ℝ ↦ v ^ 3 + ∑ j : Fin 3, c j * v ^ (j : ℕ)) (c 1) 0 := by
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, mul_one,
    pow_one]
  exact ((hasDerivAt_pow 3 (0 : ℝ)).fun_add
    (((hasDerivAt_const 0 (c 0)).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul (c 1))).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (c 2)))).congr_deriv (by ring)

private lemma cd_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} {x : E} {y : F}
    (hg : ContDiffAt ℝ ∞ g y) (hf : ContDiffAt ℝ ∞ f x) (hfx : f x = y) :
    ContDiffAt ℝ ∞ (fun t ↦ g (f t)) x := (hfx ▸ hg).fun_comp x hf

private lemma diffAt_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} {x : E} {y : F}
    (hg : ContDiffAt ℝ ∞ g y) (hf : ContDiffAt ℝ ∞ f x) (hfx : f x = y) :
    DifferentiableAt ℝ (fun t ↦ g (f t)) x := (cd_comp hg hf hfx).differentiableAt (by simp)

private lemma deriv_snd_eq_fderiv {Φ : ℝ × ℝ → ℝ} {v : ℝ} (hΦ : DifferentiableAt ℝ Φ (v, 0)) :
    deriv (fun u : ℝ ↦ Φ (v, u)) 0 = fderiv ℝ Φ (v, 0) (0, 1) := by
  have h := (hΦ.hasFDerivAt.comp (0 : ℝ)
    (HasFDerivAt.prodMk (hasFDerivAt_const v (0 : ℝ)) (hasFDerivAt_id (0 : ℝ)))).hasDerivAt
  simpa [Function.comp_def] using h.deriv

private lemma hasDerivAt_comp_pair0 {Φ : ℝ × ℝ → ℝ} {f : ℝ → ℝ}
    (hΦ : DifferentiableAt ℝ Φ (0, 0)) (hf : HasDerivAt f 0 0) (hf0 : f 0 = 0) :
    HasDerivAt (fun v : ℝ ↦ Φ (0, f v)) 0 0 := by
  have hΦ' : DifferentiableAt ℝ Φ (0, f 0) := by rwa [hf0]
  have hp : HasDerivAt (fun v : ℝ ↦ ((0 : ℝ), f v)) (0 : ℝ × ℝ) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk hf
  simpa [Function.comp_def] using hΦ'.hasFDerivAt.comp_hasDerivAt
    (f := fun v : ℝ ↦ ((0 : ℝ), f v)) 0 hp

private lemma deriv_pow_zero_at {f : ℝ → ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hf : DifferentiableAt ℝ f 0) (hf0 : f 0 = 0) :
    deriv (fun x ↦ f x ^ k) 0 = 0 := by
  rw [(hf.hasDerivAt.fun_pow k).deriv, hf0, zero_pow (by omega)]; simp

private lemma deriv_tschirnhaus_P0_along {a : Fin 3 → ℝ × ℝ → ℝ} {p : ℝ → ℝ × ℝ}
    (hp0 : p 0 = (0, 0)) (hp : ContDiffAt ℝ ∞ p 0)
    (ha : ∀ j, ContDiffAt ℝ ∞ (a j) (0, 0)) (ha0 : ∀ j, a j (0, 0) = 0) :
    deriv (fun s ↦ a 0 (p s) - a 1 (p s) * a 2 (p s) / 3 + 2 * a 2 (p s) ^ 3 / 27) 0 =
      deriv (fun s ↦ a 0 (p s)) 0 := by
  have hd (j : Fin 3) : DifferentiableAt ℝ (fun s ↦ a j (p s)) 0 := diffAt_comp (ha j) hp hp0
  have h0 (j : Fin 3) : a j (p 0) = 0 := hp0 ▸ ha0 j
  rw [deriv_fun_add ((hd 0).fun_sub (((hd 1).fun_mul (hd 2)).div_const 3))
      ((((hd 2).fun_pow 3).const_mul 2).div_const 27),
    deriv_fun_sub (hd 0) (((hd 1).fun_mul (hd 2)).div_const 3), deriv_div_const,
    deriv_fun_mul (hd 1) (hd 2), h0 1, h0 2, deriv_div_const,
    deriv_const_mul _ ((hd 2).fun_pow 3), deriv_pow_zero_at (by norm_num) (hd 2) (h0 2)]
  simp

/-! ### 2. Planar cusp recognition (`isPlanarCuspAt_of_criterion`) -/

/-- **Planar cusp sufficiency (standard Lean axioms)**: every smooth planar map germ
`g : ℝ² → ℝ²` satisfying `SatisfiesPlanarCuspCriterionAt g p` is a planar cusp singularity
(`IsPlanarCuspAt g p`). -/
theorem isPlanarCuspAt_of_criterion {g : ℝ² → ℝ²} {p : ℝ²}
    (hg : ContDiffAt ℝ ∞ g p) (hc : SatisfiesPlanarCuspCriterionAt g p) :
    IsPlanarCuspAt g p := by
  obtain ⟨h, hhc, hh_axis, hh_v, hh_vv, hh_vvv, hh_uv, haeq₀⟩ := isPlanarCusp_normalized hg hc
  have hh0 : h 0 = 0 := by simpa [toLp_zero] using hh_axis 0
  let G : ℝ × (ℝ × ℝ) → ℝ := fun z ↦ h (toLp 2 ![z.2.1, z.1]) - z.2.2
  have hG_cd : ContDiffAt ℝ ∞ G (0, (0, 0)) :=
    (cd_comp hhc ((contDiff_vu_toLp.comp (contDiff_fst.prodMk
      (contDiff_fst.comp contDiff_snd))).contDiffAt (x := (0, (0, 0)))) toLp_zero).sub
      (contDiff_snd.comp contDiff_snd).contDiffAt
  have hG_slice : (fun v : ℝ ↦ G (v, (0, 0))) = fun v ↦ h (toLp 2 ![0, v]) :=
    funext fun _ ↦ by simp [G]
  have hG_van : ∀ i < 3, iteratedDeriv i (fun v ↦ G (v, (0, 0))) 0 = 0 := fun i hi ↦ by
    rw [hG_slice, iteratedDeriv_vertSlice i (by simpa [toLp_zero] using hhc), toLp_zero]
    interval_cases i <;> [simpa using hh0; simpa using hh_v; simpa using hh_vv]
  have hG_nz : iteratedDeriv 3 (fun v ↦ G (v, (0, 0))) 0 ≠ 0 := by
    rw [hG_slice, iteratedDeriv_vertSlice 3 (by simpa [toLp_zero] using hhc), toLp_zero]
    simpa using hh_vvv
  obtain ⟨W, a, hW_cd, hW0, ha_cd, hprep⟩ :=
    malgrange_preparation (E := ℝ × ℝ) 3 hG_cd hG_van hG_nz
  let P₁ : ℝ × ℝ → ℝ := fun z ↦ a 1 z - a 2 z ^ 2 / 3
  let P₀ : ℝ × ℝ → ℝ := fun z ↦ a 0 z - a 1 z * a 2 z / 3 + 2 * a 2 z ^ 3 / 27
  have hP₁_cd : ContDiffAt ℝ ∞ P₁ (0, 0) := (ha_cd 1).1.sub (((ha_cd 2).1.pow 2).div_const 3)
  have hP₀_cd : ContDiffAt ℝ ∞ P₀ (0, 0) :=
    ((ha_cd 0).1.sub (((ha_cd 1).1.mul (ha_cd 2).1).div_const 3)).add
      ((contDiffAt_const.mul ((ha_cd 2).1.pow 3)).div_const 27)
  have hP₁0 : P₁ (0, 0) = 0 := by simp [P₁, (ha_cd 1).2, (ha_cd 2).2]
  have hP₀0 : P₀ (0, 0) = 0 := by simp [P₀, (ha_cd 0).2, (ha_cd 1).2, (ha_cd 2).2]
  let Θ₀ : ℝ² → ℝ² := fun z ↦ toLp 2 ![P₁ (z 0, z 1), -P₀ (z 0, z 1)]
  let θ₀ : ℝ² → ℝ² := fun q ↦ toLp 2 ![P₁ (q 0, h q), q 1 + a 2 (q 0, h q) / 3]
  have hpair_z : ContDiffAt ℝ ∞ (fun z : ℝ² ↦ (z 0, z 1)) 0 :=
    contDiffAt_coord0.contDiffAt.prodMk contDiffAt_coord1.contDiffAt
  have hpair_h : ContDiffAt ℝ ∞ (fun q : ℝ² ↦ (q 0, h q)) 0 :=
    contDiffAt_coord0.contDiffAt.prodMk hhc
  have hP₁_z_cd : ContDiffAt ℝ ∞ (fun z : ℝ² ↦ P₁ (z 0, z 1)) 0 :=
    cd_comp hP₁_cd hpair_z (by simp)
  have hP₀_z_cd : ContDiffAt ℝ ∞ (fun z : ℝ² ↦ -P₀ (z 0, z 1)) 0 :=
    (cd_comp hP₀_cd hpair_z (by simp)).neg
  have hP₁_h_cd : ContDiffAt ℝ ∞ (fun q : ℝ² ↦ P₁ (q 0, h q)) 0 :=
    cd_comp hP₁_cd hpair_h (by simp [hh0])
  have ha₂_h_cd : ContDiffAt ℝ ∞ (fun q : ℝ² ↦ q 1 + a 2 (q 0, h q) / 3) 0 :=
    contDiffAt_coord1.contDiffAt.add ((cd_comp (ha_cd 2).1 hpair_h (by simp [hh0])).div_const 3)
  have hΘ₀_cd : ContDiffAt ℝ ∞ Θ₀ 0 := contDiffAt_vec2 hP₁_z_cd hP₀_z_cd
  have hθ₀_cd : ContDiffAt ℝ ∞ θ₀ 0 := contDiffAt_vec2 hP₁_h_cd ha₂_h_cd
  have hΘ₀0 : Θ₀ 0 = 0 := by ext i; fin_cases i <;> simp [Θ₀, hP₁0, hP₀0]
  have hθ₀0 : θ₀ 0 = 0 := by ext i; fin_cases i <;> simp [θ₀, hh0, hP₁0, (ha_cd 2).2]
  have hconj : ∀ᶠ q : ℝ² in 𝓝 0, Θ₀ (toLp 2 ![q 0, h q]) = planarCuspModel (θ₀ q) := by
    have hmap_cont : ContinuousAt (fun q : ℝ² ↦ (q 1, (q 0, h q))) 0 :=
      (contDiffAt_coord1.contDiffAt.prodMk hpair_h).continuousAt
    have hmap0 : ((0 : ℝ²) 1, ((0 : ℝ²) 0, h 0)) = (0, (0, 0)) := by simp [hh0]
    filter_upwards [hmap_cont.tendsto.eventually (hmap0 ▸ hprep),
      hmap_cont.tendsto.eventually (hmap0 ▸ hW_cd.continuousAt.eventually_ne hW0)]
      with q hqp hWq
    rw [show G (q 1, (q 0, h q)) = 0 by simp [G, toLp_proj_self]] at hqp
    have hmul0 := (mul_eq_zero.mp hqp.symm).resolve_left hWq
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two] at hmul0
    have hP_eq : -P₀ (q 0, h q) = (q 1 + a 2 (q 0, h q) / 3) ^ 3 +
        P₁ (q 0, h q) * (q 1 + a 2 (q 0, h q) / 3) := by
      dsimp [P₀, P₁]
      linarith [tschirnhaus_cubic_id (q 1) (a 0 (q 0, h q)) (a 1 (q 0, h q)) (a 2 (q 0, h q))]
    ext i; fin_cases i <;> simp [Θ₀, θ₀, planarCuspModel_apply, hP_eq]
  have ha₀_u : ∀ᶠ u : ℝ in 𝓝 0, a 0 (u, 0) = 0 := by
    have hmap : ContinuousAt (fun u : ℝ ↦ ((0 : ℝ), (u, (0 : ℝ)))) 0 :=
      continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
    filter_upwards [hmap.tendsto.eventually hprep,
      hmap.tendsto.eventually (hW_cd.continuousAt.eventually_ne hW0)] with u hu hWu
    rw [show G (0, (u, 0)) = 0 by simp [G, hh_axis u]] at hu
    simpa [Fin.sum_univ_three] using (mul_eq_zero.mp hu.symm).resolve_left hWu
  have hda₀_u : deriv (fun u ↦ a 0 (u, 0)) 0 = 0 := by
    rw [Filter.EventuallyEq.deriv_eq ha₀_u]; simp
  have h0Y_cd : ContDiffAt ℝ ∞ (fun Y : ℝ ↦ ((0 : ℝ), Y)) 0 :=
    (contDiff_const.prodMk contDiff_id).contDiffAt
  have hu_cd : ContDiffAt ℝ ∞ (fun u : ℝ ↦ (u, (0 : ℝ))) 0 :=
    (contDiff_id.prodMk contDiff_const).contDiffAt
  have hda₀_Y : deriv (fun Y ↦ a 0 (0, Y)) 0 ≠ 0 := by
    have hmap : ContinuousAt (fun Y : ℝ ↦ ((0 : ℝ), ((0 : ℝ), Y))) 0 :=
      continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
    have hev : (fun Y : ℝ ↦ -Y) =ᶠ[𝓝 0] fun Y ↦ W (0, (0, Y)) * a 0 (0, Y) := by
      filter_upwards [hmap.tendsto.eventually hprep] with Y hY
      rw [show G (0, (0, Y)) = -Y by simp [G, toLp_zero, hh0]] at hY
      simpa [Fin.sum_univ_three] using hY
    have hd := hev.deriv_eq
    rw [deriv_neg, deriv_fun_mul (diffAt_comp hW_cd (contDiffAt_const.prodMk h0Y_cd) rfl)
      (diffAt_comp (ha_cd 0).1 h0Y_cd rfl), (ha_cd 0).2, mul_zero, zero_add] at hd
    intro h0; rw [h0, mul_zero] at hd; norm_num at hd
  have hda₁_u : deriv (fun u ↦ a 1 (u, 0)) 0 ≠ 0 := by
    have hmap : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1, (p.2, (0 : ℝ)))) (0, 0) :=
      continuousAt_fst.prodMk (continuousAt_snd.prodMk continuousAt_const)
    have hev_prod : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), h (toLp 2 ![p.2, p.1]) = W (p.1, (p.2, 0)) *
        (p.1 ^ 3 + ∑ j : Fin 3, a j (p.2, 0) * p.1 ^ (j : ℕ)) := by
      filter_upwards [hmap.tendsto.eventually hprep] with p hp; simpa [G] using hp
    rw [nhds_prod_eq] at hev_prod
    obtain ⟨Uv, hUv, Uu, hUu, hVU⟩ := Filter.mem_prod_iff.mp hev_prod
    have hdiff_u : ∀ᶠ u : ℝ in 𝓝 0, DifferentiableAt ℝ h (toLp 2 ![u, 0]) :=
      ((contDiff_vu_toLp.comp ((contDiff_const (c := (0 : ℝ))).prodMk
        contDiff_id)).continuous.continuousAt (x := (0 : ℝ))).tendsto.eventually
        (by simpa [toLp_zero] using eventually_differentiableAt hhc)
    have hW_ev : ∀ᶠ x : ℝ in 𝓝 0, DifferentiableAt ℝ W (0, (x, 0)) :=
      (contDiffAt_const.prodMk hu_cd).continuousAt.tendsto.eventually
        (eventually_differentiableAt hW_cd)
    have hev_pv : (fun u ↦ partialV h (toLp 2 ![u, 0])) =ᶠ[𝓝 0]
        fun u ↦ W (0, (u, 0)) * a 1 (u, 0) := by
      filter_upwards [hUu, ha₀_u, hdiff_u, hW_ev] with u hu ha0u hdu hWu
      have hslice : (fun v ↦ h (toLp 2 ![u, v])) =ᶠ[𝓝 0]
          fun v ↦ W (v, (u, 0)) * (v ^ 3 + ∑ j : Fin 3, a j (u, 0) * v ^ (j : ℕ)) :=
        Filter.eventually_of_mem hUv fun v hv ↦ hVU (Set.mk_mem_prod hv hu)
      have hW_v_d : HasDerivAt (fun v ↦ W (v, (u, 0))) (fderiv ℝ W (0, (u, 0)) (1, 0)) 0 := by
        simpa [Function.comp_def] using (hWu.hasFDerivAt.comp (0 : ℝ) (HasFDerivAt.prodMk
          (hasFDerivAt_id (0 : ℝ)) (hasFDerivAt_const (u, (0 : ℝ)) (0 : ℝ)))).hasDerivAt
      have hprod := hW_v_d.fun_mul (hasDerivAt_fin3_poly fun j ↦ a j (u, 0))
      rw [← (hasDerivAt_vertSlice hdu).deriv, hslice.deriv_eq, hprod.deriv]
      simp [Fin.sum_univ_three, ha0u]
    have hdv_eq := hev_pv.deriv_eq
    have hpu_pv : partialU (partialV h) 0 = deriv (fun u ↦ partialV h (toLp 2 ![u, 0])) 0 := by
      rw [partialU_eq_deriv ((hhc.partialV (m := ∞) (by simp)).differentiableAt (by simp))]; simp
    rw [← hpu_pv, deriv_fun_mul (diffAt_comp hW_cd (contDiffAt_const.prodMk hu_cd) rfl)
      (diffAt_comp (ha_cd 1).1 hu_cd rfl), (ha_cd 1).2, mul_zero, zero_add] at hdv_eq
    intro h0; rw [h0, mul_zero] at hdv_eq; exact hh_uv hdv_eq
  have ha_u_d : ∀ j : Fin 3, DifferentiableAt ℝ (fun u ↦ a j (u, 0)) 0 :=
    fun j ↦ diffAt_comp (ha_cd j).1 hu_cd rfl
  have hdP₀_u : deriv (fun u ↦ P₀ (u, 0)) 0 = 0 := by
    dsimp only [P₀]; rw [deriv_tschirnhaus_P0_along (p := fun u ↦ (u, 0)) rfl hu_cd
      (fun j ↦ (ha_cd j).1) (fun j ↦ (ha_cd j).2), hda₀_u]
  have hdP₀_Y : deriv (fun Y ↦ P₀ (0, Y)) 0 ≠ 0 := by
    dsimp only [P₀]; rw [deriv_tschirnhaus_P0_along (p := fun Y ↦ (0, Y)) rfl h0Y_cd
      (fun j ↦ (ha_cd j).1) (fun j ↦ (ha_cd j).2)]; exact hda₀_Y
  have hdP₁_u : deriv (fun u ↦ P₁ (u, 0)) 0 ≠ 0 := by
    have h2z : deriv (fun u ↦ a 2 (u, 0) ^ 2 / 3) 0 = 0 := by
      rw [deriv_div_const, deriv_pow_zero_at le_rfl (ha_u_d 2) (ha_cd 2).2, zero_div]
    dsimp only [P₁]
    rw [deriv_fun_sub (ha_u_d 1) (((ha_u_d 2).fun_pow 2).div_const 3), h2z, sub_zero]
    exact hda₁_u
  have hΘ₀_det : planarJacDet Θ₀ 0 ≠ 0 := by
    have hP₁d := hP₁_z_cd.differentiableAt (by simp)
    have hP₀d := hP₀_z_cd.differentiableAt (by simp)
    rw [planarJacDet_vec2 hP₁d hP₀d, partialU_eq_deriv hP₁d, partialU_eq_deriv hP₀d,
      partialV_eq_deriv hP₀d]
    simpa [hdP₀_u] using mul_ne_zero hdP₁_u (neg_ne_zero.mpr hdP₀_Y)
  have hθ₀_det : planarJacDet θ₀ 0 ≠ 0 := by
    rw [planarJacDet_vec2 (hP₁_h_cd.differentiableAt (by simp))
      (ha₂_h_cd.differentiableAt (by simp))]
    have hh0' : h (toLp 2 ![0, 0]) = 0 := by simpa [toLp_zero] using hh0
    have hhv : HasDerivAt (fun v : ℝ ↦ h (toLp 2 ![0, v])) 0 0 := by
      have h1 := hasDerivAt_vertSlice (u := 0) (v := 0)
        (by simpa [toLp_zero] using hhc.differentiableAt (by simp))
      rwa [toLp_zero, hh_v] at h1
    have hP₁_v0 : partialV (fun q : ℝ² ↦ P₁ (q 0, h q)) 0 = 0 := by
      rw [partialV_eq_deriv (hP₁_h_cd.differentiableAt (by simp))]
      exact (hasDerivAt_comp_pair0 (hP₁_cd.differentiableAt (by simp)) hhv hh0').deriv
    have hP₁_u0 : partialU (fun q : ℝ² ↦ P₁ (q 0, h q)) 0 = deriv (fun u ↦ P₁ (u, 0)) 0 := by
      rw [partialU_eq_deriv (hP₁_h_cd.differentiableAt (by simp))]; simp [hh_axis]
    have ha₂_v0 : partialV (fun q : ℝ² ↦ q 1 + a 2 (q 0, h q) / 3) 0 = 1 := by
      rw [partialV_eq_deriv (ha₂_h_cd.differentiableAt (by simp))]
      simpa using ((hasDerivAt_id (0 : ℝ)).fun_add
        ((hasDerivAt_comp_pair0 ((ha_cd 2).1.differentiableAt (by simp))
          hhv hh0').div_const 3)).deriv
    rw [hP₁_u0, hP₁_v0, ha₂_v0, mul_one, mul_zero, sub_zero]; exact hdP₁_u
  obtain ⟨θ, hθ_coe, h0_θ, hθ_c, hθs_c⟩ :=
    exists_openPartialHomeomorph_of_planarJacDet_ne_zero hθ₀_cd hθ₀_det
  obtain ⟨Θ, hΘ_coe, h0_Θ, hΘ_c, hΘs_c⟩ :=
    exists_openPartialHomeomorph_of_planarJacDet_ne_zero hΘ₀_cd hΘ₀_det
  rw [hθ₀0] at hθs_c; rw [hΘ₀0] at hΘs_c
  have hgr0 : (toLp 2 ![(0 : ℝ), h 0] : ℝ²) = 0 := by rw [hh0, toLp_zero]
  have hgr_cont : ContinuousAt (fun q : ℝ² ↦ (toLp 2 ![q 0, h q] : ℝ²)) 0 :=
    (contDiffAt_vec2 contDiffAt_coord0.contDiffAt hhc).continuousAt
  have haeq₁ : IsPlanarAEquivAt (fun q : ℝ² ↦ toLp 2 ![q 0, h q]) planarCuspModel 0 0 := by
    have h0_src : (toLp 2 ![(0 : ℝ), h 0] : ℝ²) ∈ Θ.source := by simpa [hgr0] using h0_Θ
    refine ⟨θ, Θ, h0_θ, by rw [hθ_coe, hθ₀0], hθ_c, hθs_c, h0_src,
      by simp [hgr0, hΘ_coe, hΘ₀0, planarCuspModel_apply, toLp_zero],
      by simpa using (hgr0.symm ▸ hΘ_c), by simpa [planarCuspModel_apply, toLp_zero] using hΘs_c,
      ?_⟩
    filter_upwards [hgr_cont.tendsto.eventually (Θ.open_source.mem_nhds h0_src), hconj]
      with q hq_src hq_eq
    exact ⟨hq_src, by simpa [hΘ_coe, hθ_coe] using hq_eq⟩
  exact haeq₀.trans haeq₁

/-! ### 3. Private helpers for planar swallowtail recognition -/

private lemma norm_toLp_fin2_le (u v : ℝ) : ‖(toLp 2 ![u, v] : ℝ²)‖ ≤ |u| + |v| := by
  rw [toLp_eq_smul]
  exact (norm_add_le _ _).trans_eq (by simp [norm_smul, Real.norm_eq_abs])

private lemma mem_ball_zero_of_le {x r s : ℝ} (hx : x ∈ Metric.ball 0 r) (hrs : r ≤ s) :
    x ∈ Metric.ball 0 s :=
  mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hx).trans_le hrs)

private lemma toLp_mem_ball_of_le {u v δ r : ℝ} (hu : u ∈ Metric.ball 0 δ)
    (hv : v ∈ Metric.ball 0 δ) (hδ : δ ≤ r / 2) :
    (toLp 2 ![u, v] : ℝ²) ∈ Metric.ball 0 r := by
  have hu' : |u| < r / 2 := by simpa using (mem_ball_zero_iff.mp hu).trans_le hδ
  have hv' : |v| < r / 2 := by simpa using (mem_ball_zero_iff.mp hv).trans_le hδ
  exact mem_ball_zero_iff.mpr ((norm_toLp_fin2_le u v).trans_lt (by linarith))

private lemma abs_coord_le_norm (q : ℝ²) (i : Fin 2) : |q i| ≤ ‖q‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le q i

private lemma isFlatAt_comp_uv {φ : ℝ² → ℝ} (hφ : ContDiff.IsFlatAt φ 0) :
    ContDiff.IsFlatAt (fun vu : ℝ × ℝ ↦ φ (toLp 2 ![vu.2, vu.1])) (0, 0) := by
  rw [show (fun vu : ℝ × ℝ ↦ φ (toLp 2 ![vu.2, vu.1])) = fun vu ↦ φ (L_uv vu) from
    funext fun vu ↦ by rw [L_uv_apply]]
  exact isFlatAt_comp_clm L_uv
    (by simpa [show L_uv (0, 0) = 0 from L_uv.map_zero] using hφ)

private lemma isFlatAt_partialU {f : ℝ² → ℝ} (hf : ContDiff.IsFlatAt f 0) :
    ContDiff.IsFlatAt (partialU f) 0 :=
  (funext fun q ↦ partialU_def f q : partialU f = _) ▸ isFlatAt_fderiv_apply _ hf

private lemma isFlatAt_partialV {f : ℝ² → ℝ} (hf : ContDiff.IsFlatAt f 0) :
    ContDiff.IsFlatAt (partialV f) 0 :=
  (funext fun q ↦ partialV_def f q : partialV f = _) ▸ isFlatAt_fderiv_apply _ hf

private lemma iteratedDeriv_const_mul_pow (k : ℝ) (d n : ℕ) :
    iteratedDeriv n (fun v : ℝ ↦ k * v ^ d) 0 =
      if n = d then k * (d.factorial : ℝ) else 0 := by
  rw [iteratedDeriv_const_mul _ (contDiffAt_id.pow d),
    iteratedDeriv_fun_pow_zero (𝕜 := ℝ) (n := n) (m := d)]
  split_ifs <;> simp

private lemma iteratedDeriv_affine_pow (c₁ c₂ k : ℝ) (d n : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) :
    iteratedDeriv n (fun v : ℝ ↦ c₁ * f v + c₂ * (k * v ^ d)) 0 =
      c₁ * iteratedDeriv n f 0 + c₂ * (if n = d then k * (d.factorial : ℝ) else 0) := by
  have hf' : ContDiffAt ℝ (n : ℕ∞ω) f 0 := hf.of_le (by simp)
  have hg' : ContDiffAt ℝ (n : ℕ∞ω) (fun v : ℝ ↦ k * v ^ d) 0 :=
    contDiffAt_const.mul (contDiffAt_id.pow d)
  rw [iteratedDeriv_fun_add (contDiffAt_const.mul hf') (contDiffAt_const.mul hg'),
    iteratedDeriv_const_mul _ hf', iteratedDeriv_const_mul _ hg',
    iteratedDeriv_const_mul_pow]

private lemma iteratedDeriv_affine_pow_ne {c₁ c₂ k : ℝ} {d n : ℕ} (hnd : n ≠ d)
    {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) :
    iteratedDeriv n (fun v : ℝ ↦ c₁ * f v + c₂ * (k * v ^ d)) 0 =
      c₁ * iteratedDeriv n f 0 := by
  rw [iteratedDeriv_affine_pow _ _ _ _ _ hf]; simp [hnd]

private lemma iteratedDeriv_affine_pow_eq (c₁ c₂ k : ℝ) (d : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) :
    iteratedDeriv d (fun v : ℝ ↦ c₁ * f v + c₂ * (k * v ^ d)) 0 =
      c₁ * iteratedDeriv d f 0 + c₂ * (k * (d.factorial : ℝ)) := by
  rw [iteratedDeriv_affine_pow _ _ _ _ _ hf]; simp

private lemma iteratedDeriv_mul_vanish_right_lt {f g : ℝ → ℝ} {n m : ℕ} (hnm : n < m)
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (hg0 : ∀ i < m, iteratedDeriv i g 0 = 0) :
    iteratedDeriv n (fun t ↦ f t * g t) 0 = 0 := by
  rw [iteratedDeriv_fun_mul (hf.of_le (by simp)) (hg.of_le (by simp))]
  exact Finset.sum_eq_zero fun j hj ↦ by
    rw [hg0 (n - j) (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega), mul_zero]

private lemma iteratedDeriv_mul_vanish_right_eq {f g : ℝ → ℝ} {m : ℕ}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (hg0 : ∀ i < m, iteratedDeriv i g 0 = 0) :
    iteratedDeriv m (fun t ↦ f t * g t) 0 = f 0 * iteratedDeriv m g 0 := by
  rw [iteratedDeriv_fun_mul (hf.of_le (by simp)) (hg.of_le (by simp)), Finset.sum_eq_single 0]
  · simp
  · intro j hj _
    rw [hg0 (m - j) (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega), mul_zero]
  · simp

private lemma iteratedDeriv_mul_vanish_both_succ {f g : ℝ → ℝ} {m : ℕ}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (hf0 : f 0 = 0) (hg0 : ∀ i < m, iteratedDeriv i g 0 = 0) :
    iteratedDeriv (m + 1) (fun t ↦ f t * g t) 0 =
      (m + 1 : ℝ) * deriv f 0 * iteratedDeriv m g 0 := by
  rw [iteratedDeriv_fun_mul (hf.of_le (by simp)) (hg.of_le (by simp)), Finset.sum_eq_single 1]
  · simp [iteratedDeriv_one]
  · intro j hj hj1
    rcases Nat.eq_zero_or_pos j with rfl | _
    · simp [hf0]
    · rw [hg0 (m + 1 - j) (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega),
        mul_zero]
  · simp

private lemma iteratedDeriv_fin3_poly (c : Fin 3 → ℝ) (i : ℕ) (hi : i < 3) :
    iteratedDeriv i (fun v : ℝ ↦ ∑ l : Fin 3, c l * v ^ (l : ℕ)) 0 =
      (i.factorial : ℝ) * c ⟨i, hi⟩ := by
  have ht : ∀ l ∈ (Finset.univ : Finset (Fin 3)),
      ContDiffAt ℝ (i : ℕ∞ω) (fun v : ℝ ↦ c l * v ^ (l : ℕ)) 0 :=
    fun l _ ↦ contDiffAt_const.mul (contDiffAt_fun_id.pow (l : ℕ))
  rw [iteratedDeriv_fun_sum ht]
  simp_rw [iteratedDeriv_const_mul_pow]
  rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin 3)]
  · simp [mul_comm]
  · intro l _ hl; simp [show i ≠ (l : ℕ) from fun h ↦ hl (Fin.ext h.symm)]
  · simp

private lemma diffAt_snd_nhds {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffAt ℝ ∞ Φ (0, 0)) :
    ∀ᶠ v : ℝ in 𝓝 0, DifferentiableAt ℝ (fun u ↦ Φ (v, u)) 0 := by
  filter_upwards [(continuousAt_id.prodMk continuousAt_const).tendsto.eventually
    (eventually_differentiableAt hΦ)] with v hv
  exact hv.comp 0 ((differentiableAt_const v).prodMk differentiableAt_id)

private lemma contDiffAt_deriv_snd {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffAt ℝ ∞ Φ (0, 0)) :
    ContDiffAt ℝ ∞ (fun v : ℝ ↦ deriv (fun u ↦ Φ (v, u)) 0) 0 := by
  have hfd : ContDiffAt ℝ ∞ (fun v : ℝ ↦ fderiv ℝ Φ (v, 0) (0, 1)) 0 :=
    (cd_comp (hΦ.fderiv_right (m := ∞) (by simp))
      (contDiffAt_id.prodMk (contDiffAt_const (c := (0 : ℝ)))) rfl).clm_apply contDiffAt_const
  have hev : (fun v : ℝ ↦ deriv (fun u ↦ Φ (v, u)) 0) =ᶠ[𝓝 0]
      fun v ↦ fderiv ℝ Φ (v, 0) (0, 1) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).tendsto.eventually
      (eventually_differentiableAt hΦ)] with v hv
    exact deriv_snd_eq_fderiv hv
  exact hfd.congr_of_eventuallyEq hev

private lemma exists_open_ball_ne_zero_of_compact {K : Set ℝ} (hK : IsCompact K)
    {D : ℝ × ℝ → ℝ} (hD_cont : ∀ t ∈ K, ContinuousAt D (t, 0))
    (hD_ne : ∀ t ∈ K, D (t, 0) ≠ 0) :
    ∃ (V : Set ℝ) (δ : ℝ), IsOpen V ∧ K ⊆ V ∧ 0 < δ ∧
      ∀ t ∈ V, ∀ u ∈ Metric.ball (0 : ℝ) δ, D (t, u) ≠ 0 := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨∅, 1, isOpen_empty, Subset.rfl, zero_lt_one, fun _ h ↦ False.elim h⟩
  have hloc : ∀ p : K, ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball (p.1, (0 : ℝ)) r, D z ≠ 0 :=
    fun p ↦ Metric.mem_nhds_iff.mp ((hD_cont p.1 p.2).eventually_ne (hD_ne p.1 p.2))
  choose r hr0 hr using hloc
  obtain ⟨s, hKs⟩ := hK.elim_finite_subcover (fun p : K ↦ Metric.ball p.1 (r p))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr0 ⟨x, hx⟩)⟩)
  have hs_ne : s.Nonempty := let ⟨p₀, hp₀, _⟩ := Set.mem_iUnion₂.mp (hKs hx₀); ⟨p₀, hp₀⟩
  refine ⟨⋃ p ∈ s, Metric.ball p.1 (r p), s.inf' hs_ne fun p ↦ r p,
    isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball, hKs,
    (Finset.lt_inf'_iff hs_ne).mpr fun p _ ↦ hr0 p, fun t ht u hu ↦ ?_⟩
  obtain ⟨p, hp, htp⟩ := Set.mem_iUnion₂.mp ht
  exact hr p (t, u) (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨htp, (Metric.mem_ball.mp hu).trans_le (Finset.inf'_le _ hp)⟩)

private lemma hadamard_zero_factor {r : ℝ × ℝ → ℝ}
    (hr_cd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ r (t, 0))
    (hr0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, r (t, 0) = 0) :
    ∃ (B : ℝ × ℝ → ℝ) (δ : ℝ), 0 < δ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ B (t, 0)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Metric.ball (0 : ℝ) δ, r (t, u) = u * B (t, u)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, B (t, 0) = deriv (fun u ↦ r (t, u)) 0) := by
  obtain ⟨B, _, δ, _, hKU, hδ, hB_cd, hB_eq, hB_0⟩ := hadamard_factor_compact isCompact_Icc hr_cd
  refine ⟨B, δ, hδ, hB_cd, fun t ht u hu ↦ ?_, fun t ht ↦ ?_⟩
  · simpa [hr0 t ht, sub_zero, smul_eq_mul] using hB_eq t (hKU ht) u hu
  · rw [hB_0 t (hKU ht), deriv_snd_eq_fderiv ((hr_cd t ht).differentiableAt (by simp))]

private lemma swallowtail_divide_by_Ft {h₀ h_flat : ℝ² → ℝ}
    (hh₀_cd : ContDiff ℝ ∞ h₀) (hh_flat : ContDiff.IsFlatAt h_flat 0)
    (hF_van : ∀ i < 3, iteratedDeriv i (fun v ↦ partialV h₀ (toLp 2 ![0, v])) 0 = 0)
    (hF_nz : iteratedDeriv 3 (fun v ↦ partialV h₀ (toLp 2 ![0, v])) 0 = 24)
    {M_f : ℕ} (f₀ : ℝ × (ℝ × ℝ) → ℝ) (α : Fin M_f → ℝ → ℝ) (g_f : Fin M_f → ℝ × ℝ → ℝ)
    (hf₀ : ContDiff ℝ ∞ f₀) (hα : ∀ i, ContDiff ℝ ∞ (α i))
    (hg_f : ∀ i, ContDiff.IsFlatAt (g_f i) (0, 0)) :
    ∃ (Q : ℝ × (ℝ × ℝ) → ℝ) (r : Fin 3 → ℝ × ℝ → ℝ) (V : Set ℝ) (δ : ℝ),
      IsOpen V ∧ Set.Icc (0 : ℝ) 1 ⊆ V ∧ 0 < δ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ Q (0, (t, 0))) ∧
      (∀ j : Fin 3, ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (r j) (t, 0)) ∧
      ∀ v ∈ Metric.ball (0 : ℝ) δ, ∀ t ∈ V, ∀ u ∈ Metric.ball (0 : ℝ) δ,
        f₀ (v, (t, u)) + ∑ i : Fin M_f, α i t * g_f i (v, u) =
          ((1 - t) * (partialV h₀ (toLp 2 ![u, v]) + partialV h_flat (toLp 2 ![u, v])) +
            t * (4 * v ^ 3 + u)) * Q (v, (t, u)) +
            ∑ l : Fin 3, r l (t, u) * v ^ (l : ℕ) := by
  have hpvh₀_cd : ContDiff ℝ ∞ (partialV h₀) :=
    contDiff_iff_contDiffAt.mpr fun q ↦ hh₀_cd.contDiffAt.partialV (m := ∞) (by simp)
  let F₀ : ℝ × (ℝ × ℝ) → ℝ := fun z ↦
    (1 - z.2.1) * partialV h₀ (toLp 2 ![z.2.2, z.1]) + z.2.1 * (4 * z.1 ^ 3 + z.2.2)
  have hF₀_cd : ContDiff ℝ ∞ F₀ :=
    ((contDiff_const.sub (contDiff_fst.comp contDiff_snd)).mul
      (hpvh₀_cd.comp contDiff_z_toLp)).add
      ((contDiff_fst.comp contDiff_snd).mul
        ((contDiff_const.mul (contDiff_fst.pow 3)).add (contDiff_snd.comp contDiff_snd)))
  have hpv_cd : ContDiffAt ℝ ∞ (fun v : ℝ ↦ partialV h₀ (toLp 2 ![0, v])) 0 :=
    (hpvh₀_cd.comp contDiff_vert_toLp).contDiffAt
  have hF₀_slice (t : ℝ) : (fun v ↦ F₀ (v, (t, 0))) =
      fun v ↦ (1 - t) * partialV h₀ (toLp 2 ![0, v]) + t * (4 * v ^ 3) :=
    funext fun _ ↦ by simp [F₀]
  have hF₀_van : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i < 3,
      iteratedDeriv i (fun v ↦ F₀ (v, (t, 0))) 0 = 0 := fun t _ i hi ↦ by
    rw [hF₀_slice, iteratedDeriv_affine_pow_ne hi.ne hpv_cd, hF_van i hi, mul_zero]
  have hF₀_nz : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      iteratedDeriv 3 (fun v ↦ F₀ (v, (t, 0))) 0 ≠ 0 := fun t _ ↦ by
    have h24 : (1 - t) * 24 + t * (4 * (Nat.factorial 3 : ℝ)) = 24 := by norm_num; ring
    rw [hF₀_slice, iteratedDeriv_affine_pow_eq (1 - t) t 4 3 hpv_cd, hF_nz, h24]; norm_num
  obtain ⟨Q, r, V, δ, hV, hKV, hδ, hQ_cd, hr_cd, hdiv⟩ :=
    malgrange_division_compact_add_flat 3 M_f 1 isCompact_Icc isOpen_univ
      (Set.subset_univ _) isOpen_univ (Set.subset_univ _) hf₀.contDiffOn hF₀_cd.contDiffOn
      (fun i ↦ (hα i).contDiffOn) hg_f
      (fun _ ↦ ((contDiff_const (c := (1 : ℝ))).sub contDiff_id).contDiffOn)
      (fun _ ↦ isFlatAt_comp_uv (isFlatAt_partialV hh_flat)) hF₀_van hF₀_nz
  refine ⟨Q, r, V, δ, hV, hKV, hδ, hQ_cd, hr_cd, fun v hv t ht u hu ↦ ?_⟩
  have h := hdiv v hv t ht u hu
  dsimp only [F₀] at h; simp only [Fin.sum_univ_one, id_eq] at h; rw [h]; ring

private lemma eval_slice_contDiffAt {Q : ℝ × (ℝ × ℝ) → ℝ} {t : ℝ}
    (hQ : ContDiffAt ℝ ∞ Q (0, (t, 0))) :
    ContDiffAt ℝ ∞ (fun v : ℝ ↦ Q (v, (t, 0))) 0 :=
  cd_comp hQ (contDiffAt_id.prodMk (contDiffAt_const (c := (t, (0 : ℝ))))) rfl

private lemma eval_fst_contDiffAt {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffAt ℝ ∞ Φ (0, 0)) :
    ContDiffAt ℝ ∞ (fun v : ℝ ↦ Φ (v, 0)) 0 :=
  cd_comp hΦ (contDiffAt_id.prodMk contDiffAt_const) rfl

/-! ### 4. Planar swallowtail recognition (`isPlanarSwallowtailAt_of_criterion`) -/

/-- **Planar swallowtail sufficiency (standard Lean axioms)**: every smooth planar map germ
`g : ℝ² → ℝ²` satisfying `SatisfiesPlanarSwallowtailCriterionAt g p` is a planar swallowtail
singularity (`IsPlanarSwallowtailAt g p`). -/
theorem isPlanarSwallowtailAt_of_criterion {g : ℝ² → ℝ²} {p : ℝ²}
    (hg : ContDiffAt ℝ ∞ g p) (hsw : SatisfiesPlanarSwallowtailCriterionAt g p) :
    IsPlanarSwallowtailAt g p := by
  obtain ⟨h, hh_c, hh_axis, hh_vv, hh_vvv, hh_vvvv, haeq₀⟩ :=
    isPlanarSwallowtail_normalized hg hsw
  have hh0 : h 0 = 0 := by simpa [toLp_zero] using hh_axis.self_of_nhds.1
  have hh_v0 : partialV h 0 = 0 := by simpa [toLp_zero] using hh_axis.self_of_nhds.2
  have hpu_h0 : partialU h 0 = 0 := by
    rw [partialU_eq_deriv (hh_c.differentiableAt (by simp))]
    simpa using Filter.EventuallyEq.deriv_eq (hh_axis.mono fun u hu ↦ hu.1)
  have hpu_pv_h0 : partialU (partialV h) 0 = 1 := by
    rw [partialU_eq_deriv ((hh_c.partialV (m := ∞) (by simp)).differentiableAt (by simp))]
    simpa using Filter.EventuallyEq.deriv_eq (hh_axis.mono fun u hu ↦ hu.2)
  have hpv_pu_h0 : partialV (partialU h) 0 = 1 := by
    rwa [← partialU_partialV_eq_partialV_partialU (hh_c.of_le (by norm_num))]
  obtain ⟨h₀, hh₀_cd, _, hh₀_jet⟩ := hh_c.exists_contDiff_hasCompactSupport_iteratedFDeriv_eq
  let h_flat : ℝ² → ℝ := fun q ↦ h q - h₀ q
  have hh_flat : ContDiff.IsFlatAt h_flat 0 :=
    (ContDiff.isFlatAt_iff h_flat 0).mpr ⟨hh_c.sub hh₀_cd.contDiffAt, fun k ↦ by
      rw [show h_flat = h - h₀ from rfl,
        iteratedFDeriv_sub_apply (hh_c.of_le (by simp)) (hh₀_cd.contDiffAt.of_le (by simp)),
        hh₀_jet k, sub_self]⟩
  have hh_diff_ev := eventually_differentiableAt hh_c
  have hhf_diff_ev := eventually_differentiableAt hh_flat.contDiffAt
  have hsplit_eq : h = fun y ↦ h₀ y + h_flat y := funext fun y ↦ by simp [h_flat]
  have hpv_h_split : partialV h =ᶠ[𝓝 0] fun q ↦ partialV h₀ q + partialV h_flat q :=
    (hh_diff_ev.and hhf_diff_ev).mono fun q hq ↦ by
      rw [hsplit_eq, partialV_add (hh₀_cd.differentiable (by simp) q) hq.2]
  have hpu_h_split : partialU h =ᶠ[𝓝 0] fun q ↦ partialU h₀ q + partialU h_flat q :=
    (hh_diff_ev.and hhf_diff_ev).mono fun q hq ↦ by
      rw [hsplit_eq, partialU_add (hh₀_cd.differentiable (by simp) q) hq.2]
  have hpuh₀_cd : ContDiff ℝ ∞ (partialU h₀) :=
    contDiff_iff_contDiffAt.mpr fun q ↦ hh₀_cd.contDiffAt.partialU (m := ∞) (by simp)
  have hh_vert_cd := cd_comp hh_c contDiff_vert_toLp.contDiffAt toLp_zero
  have hpuh_vert_cd :=
    cd_comp (hh_c.partialU (m := ∞) (by simp)) contDiff_vert_toLp.contDiffAt toLp_zero
  have hpvh_vert_cd :=
    cd_comp (hh_c.partialV (m := ∞) (by simp)) contDiff_vert_toLp.contDiffAt toLp_zero
  have hvert_tend : Tendsto (fun v : ℝ ↦ (toLp 2 ![0, v] : ℝ²)) (𝓝 0) (𝓝 0) := by
    simpa [toLp_zero] using (contDiff_vert_toLp.continuous.continuousAt (x := (0 : ℝ))).tendsto
  have hF_vert : ∀ i : ℕ, iteratedDeriv i (fun v ↦ partialV h₀ (toLp 2 ![0, v])) 0 =
      (partialV^[i + 1] h) 0 := fun i ↦ by
    have hev : (fun v ↦ partialV h₀ (toLp 2 ![0, v])) =ᶠ[𝓝 0]
        fun v ↦ partialV h (toLp 2 ![0, v]) - partialV h_flat (toLp 2 ![0, v]) :=
      (hvert_tend.eventually hpv_h_split).mono fun _ hv ↦ by linarith
    have hpvf_vert := cd_comp (hh_flat.contDiffAt.partialV (m := ∞) (by simp))
      contDiff_vert_toLp.contDiffAt toLp_zero
    rw [hev.iteratedDeriv_eq, iteratedDeriv_fun_sub (hpvh_vert_cd.of_le (by simp))
      (hpvf_vert.of_le (by simp)), iteratedDeriv_vertSlice_flat (isFlatAt_partialV hh_flat) i,
      sub_zero, iteratedDeriv_vertSlice i
        (by simpa [toLp_zero] using hh_c.partialV (m := ∞) (by simp)),
      toLp_zero, ← Function.iterate_succ_apply (f := partialV)]
  have hF_van : ∀ i < 3, iteratedDeriv i (fun v ↦ partialV h₀ (toLp 2 ![0, v])) 0 = 0 :=
    fun i hi ↦ by rw [hF_vert i]; interval_cases i <;> [exact hh_v0; exact hh_vv; exact hh_vvv]
  have hF_nz : iteratedDeriv 3 (fun v ↦ partialV h₀ (toLp 2 ![0, v])) 0 = 24 := by
    rw [hF_vert 3]; exact hh_vvvv
  have hM_cd : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) ↦ z.1 ^ 4 + z.2.2 * z.1) :=
    (contDiff_fst.pow 4).add ((contDiff_snd.comp contDiff_snd).mul contDiff_fst)
  have hMvu_cd : ContDiff ℝ ∞ (fun vu : ℝ × ℝ ↦ vu.1 ^ 4 + vu.2 * vu.1) :=
    (contDiff_fst.pow 4).add (contDiff_snd.mul contDiff_fst)
  let f₀_Δ : ℝ × (ℝ × ℝ) → ℝ := fun z ↦ z.1 ^ 4 + z.2.2 * z.1 - h₀ (toLp 2 ![z.2.2, z.1])
  let α_Δ : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1
  let g_Δ : Fin 1 → ℝ × ℝ → ℝ := fun _ vu ↦ -h_flat (toLp 2 ![vu.2, vu.1])
  obtain ⟨Q_Δ, r_Δ, V_Δ, δ_Δ, hV_Δ, hKV_Δ, hδ_Δ, hQΔ_cd, hrΔ_cd, hdiv_Δ⟩ :=
    swallowtail_divide_by_Ft hh₀_cd hh_flat hF_van hF_nz f₀_Δ α_Δ g_Δ
      (hM_cd.sub (hh₀_cd.comp contDiff_z_toLp)) (fun _ ↦ contDiff_const) fun _ ↦ by
        simpa [g_Δ] using isFlatAt_mul_left (contDiffAt_const (c := (-1 : ℝ)))
          (isFlatAt_comp_uv hh_flat)
  let f₀_1 : ℝ × (ℝ × ℝ) → ℝ := fun z ↦
    (1 - z.2.1) * partialU h₀ (toLp 2 ![z.2.2, z.1]) + z.2.1 * z.1
  let α_1 : Fin 1 → ℝ → ℝ := fun _ t ↦ 1 - t
  let g_1 : Fin 1 → ℝ × ℝ → ℝ := fun _ vu ↦ partialU h_flat (toLp 2 ![vu.2, vu.1])
  have hf₀_1_cd : ContDiff ℝ ∞ f₀_1 :=
    ((contDiff_const.sub (contDiff_fst.comp contDiff_snd)).mul
      (hpuh₀_cd.comp contDiff_z_toLp)).add ((contDiff_fst.comp contDiff_snd).mul contDiff_fst)
  have hAf_flat : ContDiff.IsFlatAt (g_1 0) (0, 0) :=
    isFlatAt_comp_uv (isFlatAt_partialU hh_flat)
  obtain ⟨Q₁, r₁, V₁, δ₁, hV₁, hKV₁, hδ₁, hQ₁_cd, hr₁_cd, hdiv_1⟩ :=
    swallowtail_divide_by_Ft hh₀_cd hh_flat hF_van hF_nz f₀_1 α_1 g_1
      hf₀_1_cd (fun _ ↦ contDiff_const.sub contDiff_id) (fun _ ↦ hAf_flat)
  let A₀_vu : ℝ × ℝ → ℝ := fun vu ↦ partialU h₀ (toLp 2 ![vu.2, vu.1])
  let B₀_vu : ℝ × ℝ → ℝ := fun vu ↦ h₀ (toLp 2 ![vu.2, vu.1])
  let A_f_vu : ℝ × ℝ → ℝ := fun vu ↦ partialU h_flat (toLp 2 ![vu.2, vu.1])
  let B_f_vu : ℝ × ℝ → ℝ := fun vu ↦ h_flat (toLp 2 ![vu.2, vu.1])
  have hBf_flat : ContDiff.IsFlatAt B_f_vu (0, 0) := isFlatAt_comp_uv hh_flat
  let f₀_3 : ℝ × (ℝ × ℝ) → ℝ := fun z ↦
    ((1 - z.2.1) * A₀_vu (z.1, z.2.2) + z.2.1 * z.1) *
      ((1 - z.2.1) * B₀_vu (z.1, z.2.2) + z.2.1 * (z.1 ^ 4 + z.2.2 * z.1))
  let α_3 : Fin 2 → ℝ → ℝ := ![fun t ↦ (1 - t) ^ 2, fun t ↦ (1 - t) * t]
  let g_3 : Fin 2 → ℝ × ℝ → ℝ := ![
    fun vu ↦ A_f_vu vu * B₀_vu vu + A₀_vu vu * B_f_vu vu + A_f_vu vu * B_f_vu vu,
    fun vu ↦ A_f_vu vu * (vu.1 ^ 4 + vu.2 * vu.1) + vu.1 * B_f_vu vu]
  obtain ⟨Q₃, r₃, V₃, δ₃, hV₃, hKV₃, hδ₃, hQ₃_cd, hr₃_cd, hdiv_3⟩ :=
    swallowtail_divide_by_Ft hh₀_cd hh_flat hF_van hF_nz f₀_3 α_3 g_3
      (hf₀_1_cd.mul (((contDiff_const.sub (contDiff_fst.comp contDiff_snd)).mul
        (hh₀_cd.comp contDiff_z_toLp)).add ((contDiff_fst.comp contDiff_snd).mul hM_cd)))
      (fun i ↦ by fin_cases i <;> [exact (contDiff_const.sub contDiff_id).pow 2;
        exact (contDiff_const.sub contDiff_id).mul contDiff_id])
      fun i ↦ by
        fin_cases i
        · exact isFlatAt_add (isFlatAt_add
              (isFlatAt_mul_right hAf_flat (hh₀_cd.comp contDiff_vu_toLp).contDiffAt)
              (isFlatAt_mul_left (hpuh₀_cd.comp contDiff_vu_toLp).contDiffAt hBf_flat))
            (isFlatAt_mul_right hAf_flat hBf_flat.contDiffAt)
        · exact isFlatAt_add (isFlatAt_mul_right hAf_flat hMvu_cd.contDiffAt)
            (isFlatAt_mul_left contDiffAt_fst hBf_flat)
  obtain ⟨r_h, hr_h, hr_h_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hh_diff_ev (Filter.inter_mem hpu_h_split hpv_h_split))
  let V₀ : Set ℝ := V_Δ ∩ (V₁ ∩ V₃)
  have hKV₀ : Set.Icc (0 : ℝ) 1 ⊆ V₀ := Set.subset_inter hKV_Δ (Set.subset_inter hKV₁ hKV₃)
  let δ₀ : ℝ := min (min δ_Δ (min δ₁ δ₃)) (r_h / 2)
  have hδ₀ : 0 < δ₀ := lt_min (lt_min hδ_Δ (lt_min hδ₁ hδ₃)) (half_pos hr_h)
  have hδ₀_le : δ₀ ≤ δ_Δ ∧ δ₀ ≤ δ₁ ∧ δ₀ ≤ δ₃ ∧ δ₀ ≤ r_h / 2 := by
    simp only [δ₀, min_le_iff, le_refl, true_or, or_true, and_self]
  let h_model : ℝ² → ℝ := fun q ↦ q 1 ^ 4 + q 0 * q 1
  let h_t : ℝ → ℝ² → ℝ := fun t q ↦ (1 - t) * h q + t * h_model q
  let Δ : ℝ² → ℝ := fun q ↦ h_model q - h q
  let F_t : ℝ → ℝ → ℝ → ℝ := fun t u v ↦
    (1 - t) * partialV h (toLp 2 ![u, v]) + t * (4 * v ^ 3 + u)
  let g₁_fn : ℝ → ℝ → ℝ → ℝ := fun t u v ↦ (1 - t) * partialU h (toLp 2 ![u, v]) + t * v
  let g₃_fn : ℝ → ℝ → ℝ → ℝ := fun t u v ↦
    g₁_fn t u v * ((1 - t) * h (toLp 2 ![u, v]) + t * (v ^ 4 + u * v))
  have hdiv_all : ∀ v ∈ Metric.ball (0 : ℝ) δ₀, ∀ t ∈ V₀, ∀ u ∈ Metric.ball (0 : ℝ) δ₀,
      Δ (toLp 2 ![u, v]) =
        F_t t u v * Q_Δ (v, (t, u)) + ∑ l : Fin 3, r_Δ l (t, u) * v ^ (l : ℕ) ∧
      g₁_fn t u v =
        F_t t u v * Q₁ (v, (t, u)) + ∑ l : Fin 3, r₁ l (t, u) * v ^ (l : ℕ) ∧
      g₃_fn t u v =
        F_t t u v * Q₃ (v, (t, u)) + ∑ l : Fin 3, r₃ l (t, u) * v ^ (l : ℕ) := by
    intro v hv t ht u hu
    obtain ⟨_, hpu_eq, hpv_eq⟩ := hr_h_sub (toLp_mem_ball_of_le hu hv hδ₀_le.2.2.2)
    dsimp only at hpu_eq hpv_eq
    have hb {x r : ℝ} (hx : x ∈ Metric.ball 0 δ₀) (hr : δ₀ ≤ r) := mem_ball_zero_of_le hx hr
    have hΔ := hdiv_Δ v (hb hv hδ₀_le.1) t ht.1 u (hb hu hδ₀_le.1)
    have h1 := hdiv_1 v (hb hv hδ₀_le.2.1) t ht.2.1 u (hb hu hδ₀_le.2.1)
    have h3 := hdiv_3 v (hb hv hδ₀_le.2.2.1) t ht.2.2 u (hb hu hδ₀_le.2.2.1)
    simp only [f₀_Δ, α_Δ, g_Δ, f₀_1, α_1, g_1, f₀_3, α_3, g_3, A₀_vu, B₀_vu, A_f_vu, B_f_vu,
      Fin.sum_univ_one, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      at hΔ h1 h3
    refine ⟨?_, ?_, ?_⟩
    · rw [show Δ (toLp 2 ![u, v]) = v ^ 4 + u * v - h (toLp 2 ![u, v]) by simp [Δ, h_model]]
      dsimp only [F_t]; rw [← hpv_eq] at hΔ; dsimp only [h_flat] at hΔ; linarith
    · dsimp only [g₁_fn, F_t]; rw [hpu_eq]; rw [← hpv_eq] at h1; linarith
    · have hg3_split : g₃_fn t u v = ((1 - t) * partialU h₀ (toLp 2 ![u, v]) + t * v +
            (1 - t) * partialU h_flat (toLp 2 ![u, v])) *
          ((1 - t) * h₀ (toLp 2 ![u, v]) + t * (v ^ 4 + u * v) +
            (1 - t) * h_flat (toLp 2 ![u, v])) := by
        dsimp only [g₃_fn, g₁_fn]
        rw [hpu_eq, show h (toLp 2 ![u, v]) = h₀ (toLp 2 ![u, v]) + h_flat (toLp 2 ![u, v])
          from by simp [h_flat]]; ring
      rw [hg3_split]; rw [← hpv_eq] at h3; linarith [h3]
  have hFt_vert_cd (t : ℝ) : ContDiffAt ℝ ∞ (fun v ↦ F_t t 0 v) 0 :=
    ((contDiffAt_const (c := 1 - t)).mul hpvh_vert_cd).add
      ((contDiffAt_const (c := t)).mul
        (((contDiffAt_const (c := (4 : ℝ))).mul (contDiffAt_id.pow 3)).add contDiffAt_const))
  have hF_slice (t : ℝ) :
      (fun v ↦ F_t t 0 v) = fun v ↦ (1 - t) * partialV h (toLp 2 ![0, v]) + t * (4 * v ^ 3) :=
    funext fun _ ↦ by simp [F_t]
  have hPt_van : ∀ t : ℝ, ∀ i < 3, iteratedDeriv i (fun v ↦ F_t t 0 v) 0 = 0 := fun t i hi ↦ by
    rw [hF_slice, iteratedDeriv_affine_pow_ne hi.ne hpvh_vert_cd, iteratedDeriv_vertSlice i
      (by simpa [toLp_zero] using hh_c.partialV (m := ∞) (by simp)), toLp_zero,
      ← Function.iterate_succ_apply (f := partialV)]
    interval_cases i <;> simp [hh_v0, hh_vv, hh_vvv]
  have hPt_nz : ∀ t : ℝ, iteratedDeriv 3 (fun v ↦ F_t t 0 v) 0 = 24 := fun t ↦ by
    rw [hF_slice, iteratedDeriv_affine_pow_eq (1 - t) t 4 3 hpvh_vert_cd,
      iteratedDeriv_vertSlice 3 (by simpa [toLp_zero] using hh_c.partialV (m := ∞) (by simp)),
      toLp_zero]; simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [hh_vvvv]; norm_num; ring
  have hh_vert_van : ∀ i < 4, iteratedDeriv i (fun v : ℝ ↦ h (toLp 2 ![0, v])) 0 = 0 :=
      fun i hi ↦ by
    rw [iteratedDeriv_vertSlice i (by simpa [toLp_zero] using hh_c), toLp_zero]
    interval_cases i <;> [exact hh0; exact hh_v0; exact hh_vv; exact hh_vvv]
  have hh_vert_4 : iteratedDeriv 4 (fun v : ℝ ↦ h (toLp 2 ![0, v])) 0 = 24 := by
    rw [iteratedDeriv_vertSlice 4 (by simpa [toLp_zero] using hh_c), toLp_zero]; exact hh_vvvv
  have hg1_vert_1 (t : ℝ) : iteratedDeriv 1 (fun v ↦ g₁_fn t 0 v) 0 = 1 := by
    rw [show (fun v ↦ g₁_fn t 0 v) = fun v ↦ (1 - t) * partialU h (toLp 2 ![0, v]) +
        t * (1 * v ^ 1) from funext fun _ ↦ by simp [g₁_fn],
      iteratedDeriv_affine_pow_eq (1 - t) t 1 1 hpuh_vert_cd, iteratedDeriv_vertSlice 1
        (by simpa [toLp_zero] using hh_c.partialU (m := ∞) (by simp)), toLp_zero,
      Function.iterate_one, hpv_pu_h0]; norm_num
  have hdiv_vert (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∀ᶠ v in 𝓝 (0 : ℝ),
      Δ (toLp 2 ![0, v]) = F_t t 0 v * Q_Δ (v, (t, 0)) + ∑ l : Fin 3, r_Δ l (t, 0) * v ^ (l : ℕ) ∧
      g₁_fn t 0 v = F_t t 0 v * Q₁ (v, (t, 0)) + ∑ l : Fin 3, r₁ l (t, 0) * v ^ (l : ℕ) ∧
      g₃_fn t 0 v = F_t t 0 v * Q₃ (v, (t, 0)) + ∑ l : Fin 3, r₃ l (t, 0) * v ^ (l : ℕ) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ₀) fun v hv ↦
      hdiv_all v hv t (hKV₀ ht) 0 (Metric.mem_ball_self hδ₀)
  have hrem_eq {f Q : ℝ → ℝ} {r : Fin 3 → ℝ} {t : ℝ} (hQ : ContDiffAt ℝ ∞ Q 0)
      (hd : ∀ᶠ v in 𝓝 (0 : ℝ), f v = F_t t 0 v * Q v + ∑ l : Fin 3, r l * v ^ (l : ℕ))
      (l : Fin 3) : r l = (l.1.factorial : ℝ)⁻¹ * iteratedDeriv (l : ℕ) f 0 :=
    malgrange_remainder_eq_taylor ((hFt_vert_cd t).of_le (by simp))
      (hQ.of_le (by simp)) (hPt_van t) hd l
  have hΔ_vert : ∀ i < 4, iteratedDeriv i (fun v ↦ Δ (toLp 2 ![0, v])) 0 = 0 := fun i hi ↦ by
    rw [show (fun v ↦ Δ (toLp 2 ![0, v])) = fun v ↦ v ^ 4 - h (toLp 2 ![0, v]) from
        funext fun _ ↦ by simp [Δ, h_model],
      iteratedDeriv_fun_sub (contDiffAt_fun_id.pow 4) (hh_vert_cd.of_le (by simp)),
      iteratedDeriv_fun_pow_zero (𝕜 := ℝ) (n := i) (m := 4),
      ite_eq_right_iff.mpr fun h ↦ absurd h hi.ne, hh_vert_van i hi, sub_zero, Nat.cast_zero]
  have hrΔ_zero : ∀ l : Fin 3, ∀ t ∈ Set.Icc (0 : ℝ) 1, r_Δ l (t, 0) = 0 := fun l t ht ↦ by
    rw [hrem_eq (eval_slice_contDiffAt (hQΔ_cd t ht)) ((hdiv_vert t ht).mono fun _ h ↦ h.1) l,
      hΔ_vert l.1 (by omega), mul_zero]
  have hQΔ_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, Q_Δ (0, (t, 0)) = 0 := fun t ht ↦ by
    have hqv := malgrange_quotient_value_eq ((hFt_vert_cd t).of_le (by simp))
      ((eval_slice_contDiffAt (hQΔ_cd t ht)).of_le (by simp)) (hPt_van t)
      ((hdiv_vert t ht).mono fun _ h ↦ h.1)
    rw [hΔ_vert 3 (by norm_num), hPt_nz t] at hqv; linarith
  have hr1_0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, r₁ 0 (t, 0) = 0 := fun t ht ↦ by
    simpa [g₁_fn, toLp_zero, hpu_h0] using
      hrem_eq (eval_slice_contDiffAt (hQ₁_cd t ht)) ((hdiv_vert t ht).mono fun _ h ↦ h.2.1) 0
  have hr1_1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, r₁ 1 (t, 0) = 1 := fun t ht ↦ by
    simpa [hg1_vert_1 t] using
      hrem_eq (eval_slice_contDiffAt (hQ₁_cd t ht)) ((hdiv_vert t ht).mono fun _ h ↦ h.2.1) 1
  have hB_vert_cd (t : ℝ) : ContDiffAt ℝ ∞ (fun v ↦ (1 - t) * h (toLp 2 ![0, v]) + t * v ^ 4) 0 :=
    ((contDiffAt_const (c := 1 - t)).mul hh_vert_cd).add
      ((contDiffAt_const (c := t)).mul (contDiffAt_id.pow 4))
  have hB_eq (t : ℝ) : (fun v ↦ (1 - t) * h (toLp 2 ![0, v]) + t * v ^ 4) =
      fun v ↦ (1 - t) * h (toLp 2 ![0, v]) + t * (1 * v ^ 4) := funext fun _ ↦ by ring
  have hB_van (t : ℝ) : ∀ i < 4,
      iteratedDeriv i (fun v ↦ (1 - t) * h (toLp 2 ![0, v]) + t * v ^ 4) 0 = 0 := fun i hi ↦ by
    rw [hB_eq, iteratedDeriv_affine_pow_ne hi.ne hh_vert_cd, hh_vert_van i hi, mul_zero]
  have hB4 (t : ℝ) :
      iteratedDeriv 4 (fun v ↦ (1 - t) * h (toLp 2 ![0, v]) + t * v ^ 4) 0 = 24 := by
    rw [hB_eq, iteratedDeriv_affine_pow_eq (1 - t) t 1 4 hh_vert_cd, hh_vert_4]; norm_num; ring
  have hg₃_vert : ∀ t : ℝ, (∀ i < 5, iteratedDeriv i (fun v ↦ g₃_fn t 0 v) 0 = 0) ∧
      iteratedDeriv 5 (fun v ↦ g₃_fn t 0 v) 0 = 120 := fun t ↦ by
    let A : ℝ → ℝ := fun v ↦ g₁_fn t 0 v
    let B : ℝ → ℝ := fun v ↦ (1 - t) * h (toLp 2 ![0, v]) + t * v ^ 4
    have hA_cd : ContDiffAt ℝ ∞ A 0 :=
      ((contDiffAt_const (c := 1 - t)).mul hpuh_vert_cd).add
        ((contDiffAt_const (c := t)).mul contDiffAt_id)
    have hA0 : A 0 = 0 := by simp [A, g₁_fn, toLp_zero, hpu_h0]
    have hdA0 : deriv A 0 = 1 := by rw [← iteratedDeriv_one]; exact hg1_vert_1 t
    rw [show (fun v ↦ g₃_fn t 0 v) = fun v ↦ A v * B v from funext fun _ ↦ by simp [g₃_fn, A, B]]
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hi4
      · rw [iteratedDeriv_mul_vanish_right_eq hA_cd (hB_vert_cd t) (hB_van t), hA0, zero_mul]
      · exact iteratedDeriv_mul_vanish_right_lt hi4 hA_cd (hB_vert_cd t) (hB_van t)
    · rw [iteratedDeriv_mul_vanish_both_succ hA_cd (hB_vert_cd t) hA0 (hB_van t), hdA0, hB4 t]
      norm_num
  have hr3_zero : ∀ l : Fin 3, ∀ t ∈ Set.Icc (0 : ℝ) 1, r₃ l (t, 0) = 0 := fun l t ht ↦ by
    rw [hrem_eq (eval_slice_contDiffAt (hQ₃_cd t ht)) ((hdiv_vert t ht).mono fun _ h ↦ h.2.2) l,
      (hg₃_vert t).1 l.1 (by omega), mul_zero]
  have hQ3_jet : ∀ t ∈ Set.Icc (0 : ℝ) 1, Q₃ (0, (t, 0)) = 0 ∧
      deriv (fun v ↦ Q₃ (v, (t, 0))) 0 = 0 ∧
      iteratedDeriv 2 (fun v ↦ Q₃ (v, (t, 0))) 0 = 1 / 2 := fun t ht ↦ by
    have hQ_cd := eval_slice_contDiffAt (hQ₃_cd t ht); have hFt := hFt_vert_cd t
    have hdiv_t := (hdiv_vert t ht).mono fun _ h ↦ h.2.2
    have h0 := malgrange_quotient_value_eq
      (hFt.of_le (by simp)) (hQ_cd.of_le (by simp)) (hPt_van t) hdiv_t
    rw [(hg₃_vert t).1 3 (by norm_num), hPt_nz t] at h0
    have hq0 : Q₃ (0, (t, 0)) = 0 := by linarith
    have hquot {n : ℕ} (hn : 3 ≤ n) := malgrange_quotient_iteratedDeriv_eq (k := 3) hn
      (hFt.of_le (by simp)) (hQ_cd.of_le (by simp)) (hPt_van t) hdiv_t
    have h1 := hquot (by norm_num : 3 ≤ 4)
    rw [(hg₃_vert t).1 4 (by norm_num), show Finset.Icc 3 4 = {3, 4} by decide,
      Finset.sum_pair (by norm_num)] at h1
    simp only [Nat.sub_self, show (4 - 3 : ℕ) = 1 from rfl, iteratedDeriv_zero, hq0, mul_zero,
      add_zero, hPt_nz t, iteratedDeriv_one, show Nat.choose 4 3 = 4 by decide] at h1
    have hq1 : deriv (fun v ↦ Q₃ (v, (t, 0))) 0 = 0 := by norm_num at h1; exact h1
    have h2 := hquot (by norm_num : 3 ≤ 5)
    rw [(hg₃_vert t).2, show Finset.Icc 3 5 = {3, 4, 5} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by norm_num)] at h2
    simp only [show (5 - 3 : ℕ) = 2 from rfl, show (5 - 4 : ℕ) = 1 from rfl, Nat.sub_self,
      iteratedDeriv_zero, iteratedDeriv_one, hq0, hq1, mul_zero, add_zero, hPt_nz t,
      show Nat.choose 5 3 = 10 by decide] at h2
    exact ⟨hq0, hq1, by norm_num at h2; linarith⟩
  have hdr3_u : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      deriv (fun u ↦ r₃ 1 (t, u)) 0 = 0 ∧ deriv (fun u ↦ r₃ 2 (t, u)) 0 = 3 / 4 := fun t ht ↦ by
    let F_vu : ℝ × ℝ → ℝ := fun p ↦ F_t t p.2 p.1
    let Q_vu : ℝ × ℝ → ℝ := fun p ↦ Q₃ (p.1, (t, p.2))
    let A_vu : ℝ × ℝ → ℝ := fun p ↦ g₁_fn t p.2 p.1
    let B_vu : ℝ × ℝ → ℝ := fun p ↦ (1 - t) * h (toLp 2 ![p.2, p.1]) + t * (p.1 ^ 4 + p.2 * p.1)
    have hF_vu_cd : ContDiffAt ℝ ∞ F_vu (0, 0) :=
      ((contDiffAt_const (c := 1 - t)).mul
        (cd_comp (hh_c.partialV (m := ∞) (by simp)) contDiff_vu_toLp.contDiffAt toLp_zero)).add
        ((contDiffAt_const (c := t)).mul
          ((contDiffAt_const.mul (contDiffAt_fst.pow 3)).add contDiffAt_snd))
    have hQ_vu_cd : ContDiffAt ℝ ∞ Q_vu (0, 0) := cd_comp (hQ₃_cd t ht)
      (contDiffAt_fst.prodMk ((contDiffAt_const (c := t)).prodMk contDiffAt_snd)) rfl
    have hA_vu_cd : ContDiffAt ℝ ∞ A_vu (0, 0) :=
      ((contDiffAt_const (c := 1 - t)).mul
        (cd_comp (hh_c.partialU (m := ∞) (by simp)) contDiff_vu_toLp.contDiffAt toLp_zero)).add
        ((contDiffAt_const (c := t)).mul contDiffAt_fst)
    have hB_vu_cd : ContDiffAt ℝ ∞ B_vu (0, 0) :=
      ((contDiffAt_const (c := 1 - t)).mul
        (cd_comp hh_c contDiff_vu_toLp.contDiffAt toLp_zero)).add
        ((contDiffAt_const (c := t)).mul hMvu_cd.contDiffAt)
    have hr_diff : ∀ l : Fin 3, DifferentiableAt ℝ (fun u ↦ r₃ l (t, u)) 0 := fun l ↦
      (cd_comp (hr₃_cd l t ht) ((contDiffAt_const (c := t)).prodMk contDiffAt_id)
        rfl).differentiableAt (by simp)
    have heq_vu : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), g₃_fn t p.2 p.1 =
        F_vu p * Q_vu p + ∑ l : Fin 3, r₃ l (t, p.2) * p.1 ^ (l : ℕ) :=
      Filter.eventually_of_mem (prod_mem_nhds (Metric.ball_mem_nhds 0 hδ₀)
        (Metric.ball_mem_nhds 0 hδ₀)) fun p hp ↦ (hdiv_all p.1 hp.1 t (hKV₀ ht) p.2 hp.2).2.2
    have hparam := malgrange_remainder_fderiv_param (f := fun p : ℝ × ℝ ↦ g₃_fn t p.2 p.1)
      (F := F_vu) (q := Q_vu) (r := fun l u ↦ r₃ l (t, u))
      (diffAt_snd_nhds hF_vu_cd) (diffAt_snd_nhds hQ_vu_cd) hr_diff heq_vu 1
    have hB_u_eq : ∀ᶠ v : ℝ in 𝓝 0, deriv (fun u ↦ B_vu (v, u)) 0 = A_vu (v, 0) := by
      filter_upwards [hvert_tend.eventually hh_diff_ev] with v hv
      have hd_h := hasDerivAt_horizSlice (u := 0) (v := v) (by simpa using hv)
      have hd_p : HasDerivAt (fun u ↦ v ^ 4 + u * v) v 0 := by
        simpa using (hasDerivAt_const 0 (v ^ 4)).fun_add ((hasDerivAt_id 0).mul_const v)
      simpa [B_vu, A_vu, g₁_fn] using ((hd_h.const_mul (1 - t)).fun_add (hd_p.const_mul t)).deriv
    have hev_eq : (fun v ↦ deriv (fun u ↦ A_vu (v, u)) 0 * B_vu (v, 0) + A_vu (v, 0) ^ 2) =ᶠ[𝓝 0]
        fun v ↦ deriv (fun u ↦ F_vu (v, u)) 0 * Q_vu (v, 0) +
          F_vu (v, 0) * deriv (fun u ↦ Q_vu (v, u)) 0 +
          ∑ l : Fin 3, deriv (fun u ↦ r₃ l (t, u)) 0 * v ^ (l : ℕ) := by
      filter_upwards [hparam, hB_u_eq, diffAt_snd_nhds hA_vu_cd, diffAt_snd_nhds hB_vu_cd]
        with v hp hBu hAv hBv
      have hLHS : deriv (fun u ↦ g₃_fn t u v) 0 =
          deriv (fun u ↦ A_vu (v, u)) 0 * B_vu (v, 0) + A_vu (v, 0) ^ 2 := by
        change deriv (fun u ↦ A_vu (v, u) * B_vu (v, u)) 0 = _
        rw [deriv_fun_mul hAv hBv, hBu, sq]
      simp only [fderiv_eq_smul_deriv, smul_eq_mul, one_mul] at hp; rw [← hLHS]; exact hp
    have hA0_0 : A_vu (0, 0) = 0 := by simp [A_vu, g₁_fn, toLp_zero, hpu_h0]
    have hA_van : ∀ i < 1, iteratedDeriv i (fun v ↦ A_vu (v, 0)) 0 = 0 :=
      fun i hi ↦ (Nat.lt_one_iff.mp hi) ▸ hA0_0
    have hdA0_0 : deriv (fun v ↦ A_vu (v, 0)) 0 = 1 := by
      rw [← iteratedDeriv_one]; exact hg1_vert_1 t
    have hQ3_van : ∀ i < 2, iteratedDeriv i (fun v ↦ Q_vu (v, 0)) 0 = 0 := fun i hi ↦ by
      interval_cases i <;>
        [exact (hQ3_jet t ht).1; exact by rw [iteratedDeriv_one]; exact (hQ3_jet t ht).2.1]
    have hFu0 : deriv (fun u ↦ F_vu (0, u)) 0 = 1 := by
      have hev : (fun u ↦ F_vu (0, u)) =ᶠ[𝓝 0] id :=
        hh_axis.mono fun u hu ↦ by simp [F_vu, F_t, hu.2]; ring
      rw [hev.deriv_eq]; simp
    have hA0 := eval_fst_contDiffAt hA_vu_cd; have hB0 := eval_fst_contDiffAt hB_vu_cd
    have hQ0 := eval_fst_contDiffAt hQ_vu_cd; have hF0 := eval_fst_contDiffAt hF_vu_cd
    have hdA := contDiffAt_deriv_snd hA_vu_cd; have hdF := contDiffAt_deriv_snd hF_vu_cd
    have hdQ := contDiffAt_deriv_snd hQ_vu_cd
    have hL_val (n : ℕ) (hn : n < 4) : iteratedDeriv n
        (fun v ↦ deriv (fun u ↦ A_vu (v, u)) 0 * B_vu (v, 0) + A_vu (v, 0) ^ 2) 0 =
        iteratedDeriv n (fun v ↦ A_vu (v, 0) * A_vu (v, 0)) 0 := by
      rw [iteratedDeriv_fun_add ((hdA.mul hB0).of_le (by simp)) ((hA0.pow 2).of_le (by simp)),
        iteratedDeriv_mul_vanish_right_lt hn hdA hB0 (by simpa [B_vu] using hB_van t),
        zero_add]; simp_rw [sq]
    have hT_rhs (n : ℕ) (hn : n < 3) : iteratedDeriv n (fun v ↦
        deriv (fun u ↦ F_vu (v, u)) 0 * Q_vu (v, 0) +
          F_vu (v, 0) * deriv (fun u ↦ Q_vu (v, u)) 0 +
          ∑ l : Fin 3, deriv (fun u ↦ r₃ l (t, u)) 0 * v ^ (l : ℕ)) 0 =
        iteratedDeriv n (fun v ↦ deriv (fun u ↦ F_vu (v, u)) 0 * Q_vu (v, 0)) 0 +
          (n.factorial : ℝ) * deriv (fun u ↦ r₃ ⟨n, hn⟩ (t, u)) 0 := by
      have hsum_cd : ContDiffAt ℝ (n : ℕ∞ω)
          (fun v : ℝ ↦ ∑ l : Fin 3, deriv (fun u ↦ r₃ l (t, u)) 0 * v ^ (l : ℕ)) 0 :=
        ContDiffAt.sum fun l _ ↦ contDiffAt_const.mul (contDiffAt_fun_id.pow (l : ℕ))
      rw [iteratedDeriv_fun_add (((hdF.mul hQ0).add (hF0.mul hdQ)).of_le (by simp)) hsum_cd,
        iteratedDeriv_fun_add ((hdF.mul hQ0).of_le (by simp)) ((hF0.mul hdQ).of_le (by simp)),
        show (fun v ↦ F_vu (v, 0) * deriv (fun u ↦ Q_vu (v, u)) 0) =
          fun v ↦ deriv (fun u ↦ Q_vu (v, u)) 0 * F_vu (v, 0) from funext fun _ ↦ mul_comm _ _,
        iteratedDeriv_mul_vanish_right_lt hn hdQ hF0 (hPt_van t), add_zero,
        iteratedDeriv_fin3_poly _ n hn]
    have he1 := hev_eq.iteratedDeriv_eq 1
    rw [hL_val 1 (by norm_num), hT_rhs 1 (by norm_num),
      iteratedDeriv_mul_vanish_right_eq hA0 hA0 hA_van,
      iteratedDeriv_mul_vanish_right_lt (by norm_num) hdF hQ0 hQ3_van,
      hA0_0, zero_mul, zero_add] at he1
    have he2 := hev_eq.iteratedDeriv_eq 2
    rw [hL_val 2 (by norm_num), hT_rhs 2 (by norm_num),
      iteratedDeriv_mul_vanish_both_succ (m := 1) hA0 hA0 hA0_0 hA_van,
      iteratedDeriv_mul_vanish_right_eq hdF hQ0 hQ3_van,
      hdA0_0, iteratedDeriv_one, hdA0_0, hFu0, (hQ3_jet t ht).2.2] at he2
    refine ⟨by simpa using he1.symm, ?_⟩
    rw [show (⟨2, (by norm_num : 2 < 3)⟩ : Fin 3) = 2 from rfl] at he2
    norm_num [Nat.factorial] at he2; linarith
  obtain ⟨B₁, δ_B1, hδB1, hB1_cd, hB1_eq, _⟩ := hadamard_zero_factor (hrΔ_cd 1) (hrΔ_zero 1)
  obtain ⟨B₂, δ_B2, hδB2, hB2_cd, hB2_eq, _⟩ := hadamard_zero_factor (hrΔ_cd 2) (hrΔ_zero 2)
  obtain ⟨A₃₁, δ_A1, hδA1, hA1_cd, hA1_eq, hA1_0⟩ :=
    hadamard_zero_factor (hr₃_cd 1) (hr3_zero 1)
  obtain ⟨A₃₂, δ_A2, hδA2, hA2_cd, hA2_eq, hA2_0⟩ :=
    hadamard_zero_factor (hr₃_cd 2) (hr3_zero 2)
  let D : ℝ × ℝ → ℝ := fun z ↦ r₁ 1 z * A₃₂ z - A₃₁ z * r₁ 2 z
  have hD_cd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ D (t, 0) := fun t ht ↦
    ((hr₁_cd 1 t ht).mul (hA2_cd t ht)).sub ((hA1_cd t ht).mul (hr₁_cd 2 t ht))
  have hD_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, D (t, 0) ≠ 0 := fun t ht ↦ by
    rw [show D (t, 0) = 3 / 4 by
      simp [D, hr1_1 t ht, hA1_0 t ht, hA2_0 t ht, (hdr3_u t ht).1, (hdr3_u t ht).2]]; norm_num
  obtain ⟨V_D, δ_D, hVD, hKVD, hδD, hD_nz⟩ := exists_open_ball_ne_zero_of_compact
    isCompact_Icc (fun t ht ↦ (hD_cd t ht).continuousAt) hD_ne
  let γ₀ : ℝ × ℝ → ℝ := fun z ↦ -(A₃₂ z * B₁ z - A₃₁ z * B₂ z) / D z
  let γ₁ : ℝ × ℝ → ℝ := fun z ↦ -(r₁ 1 z * B₂ z - r₁ 2 z * B₁ z) / D z
  let α₀ : ℝ × ℝ → ℝ := fun z ↦ r_Δ 0 z + z.2 * γ₀ z * r₁ 0 z + γ₁ z * r₃ 0 z
  have hγ₀_cd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ γ₀ (t, 0) := fun t ht ↦
    ((((hA2_cd t ht).mul (hB1_cd t ht)).sub ((hA1_cd t ht).mul (hB2_cd t ht))).neg).div
      (hD_cd t ht) (hD_ne t ht)
  have hγ₁_cd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ γ₁ (t, 0) := fun t ht ↦
    ((((hr₁_cd 1 t ht).mul (hB2_cd t ht)).sub ((hr₁_cd 2 t ht).mul (hB1_cd t ht))).neg).div
      (hD_cd t ht) (hD_ne t ht)
  have hα₀_cd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ α₀ (t, 0) := fun t ht ↦
    ((hrΔ_cd 0 t ht).add ((contDiffAt_snd.mul (hγ₀_cd t ht)).mul (hr₁_cd 0 t ht))).add
      ((hγ₁_cd t ht).mul (hr₃_cd 0 t ht))
  let H : ℝ → ℝ² → ℝ² := fun t q ↦ toLp 2 ![q 0, h_t t q]
  let Y : ℝ → ℝ² → ℝ² := fun t y ↦
    toLp 2 ![y 0 * γ₀ (t, y 0) + γ₁ (t, y 0) * y 1, α₀ (t, y 0)]
  let X₁ : ℝ → ℝ² → ℝ := fun t q ↦ q 0 * γ₀ (t, q 0) + γ₁ (t, q 0) * h_t t q
  let X₂ : ℝ → ℝ² → ℝ := fun t q ↦
    -(Q_Δ (q 1, (t, q 0)) + q 0 * γ₀ (t, q 0) * Q₁ (q 1, (t, q 0)) +
      γ₁ (t, q 0) * Q₃ (q 1, (t, q 0)))
  let X : ℝ → ℝ² → ℝ² := fun t q ↦ toLp 2 ![X₁ t q, X₂ t q]
  have hq0_cd (t : ℝ) : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ² ↦ p.2 0) (t, 0) :=
    contDiffAt_coord0.contDiffAt.comp (t, 0) contDiffAt_snd
  have hq1_cd (t : ℝ) : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ² ↦ p.2 1) (t, 0) :=
    contDiffAt_coord1.contDiffAt.comp (t, 0) contDiffAt_snd
  have hht_p_cd (t : ℝ) : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ² ↦ h_t p.1 p.2) (t, 0) :=
    ((contDiffAt_const.sub contDiffAt_fst).mul (hh_c.comp (t, 0) contDiffAt_snd)).add
      (contDiffAt_fst.mul (((hq1_cd t).pow 4).add ((hq0_cd t).mul (hq1_cd t))))
  have htu_cd (t : ℝ) : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ² ↦ (p.1, p.2 0)) (t, 0) :=
    contDiffAt_fst.prodMk (hq0_cd t)
  have hqtu_cd (t : ℝ) : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ² ↦ (p.2 1, (p.1, p.2 0))) (t, 0) :=
    (hq1_cd t).prodMk (htu_cd t)
  have hH_cd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (fun p : ℝ × ℝ² ↦ H p.1 p.2) (t, 0) :=
    fun t _ ↦ contDiffAt_vec2 (hq0_cd t) (hht_p_cd t)
  have hY_cd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (fun p : ℝ × ℝ² ↦ Y p.1 p.2) (t, 0) :=
    fun t ht ↦ contDiffAt_vec2
      (((hq0_cd t).mul (cd_comp (hγ₀_cd t ht) (htu_cd t) (by simp))).add
        ((cd_comp (hγ₁_cd t ht) (htu_cd t) (by simp)).mul (hq1_cd t)))
      (cd_comp (hα₀_cd t ht) (htu_cd t) (by simp))
  have hX_cd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (fun p : ℝ × ℝ² ↦ X p.1 p.2) (t, 0) :=
    fun t ht ↦
      let hγ₀_p := cd_comp (hγ₀_cd t ht) (htu_cd t) (by simp)
      let hγ₁_p := cd_comp (hγ₁_cd t ht) (htu_cd t) (by simp)
      contDiffAt_vec2 (((hq0_cd t).mul hγ₀_p).add (hγ₁_p.mul (hht_p_cd t)))
        ((((cd_comp (hQΔ_cd t ht) (hqtu_cd t) (by simp)).add
            (((hq0_cd t).mul hγ₀_p).mul (cd_comp (hQ₁_cd t ht) (hqtu_cd t) (by simp)))).add
          (hγ₁_p.mul (cd_comp (hQ₃_cd t ht) (hqtu_cd t) (by simp)))).neg)
  have hH₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, H t 0 = 0 := fun t _ ↦ by
    ext i; fin_cases i <;> simp [H, h_t, h_model, hh0]
  have hX₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, X t 0 = 0 := fun t ht ↦ by
    ext i; fin_cases i <;> simp [X, X₁, X₂, h_t, h_model, hh0, hQΔ_zero t ht, (hQ3_jet t ht).1]
  have hY₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, Y t 0 = 0 := fun t ht ↦ by
    ext i; fin_cases i <;> simp [Y, α₀, hrΔ_zero 0 t ht, hr3_zero 0 t ht]
  let δ_all : ℝ := min δ₀ (min (min δ_B1 δ_B2) (min (min δ_A1 δ_A2) δ_D))
  have hδ_all : 0 < δ_all :=
    lt_min hδ₀ (lt_min (lt_min hδB1 hδB2) (lt_min (lt_min hδA1 hδA2) hδD))
  have hδ_le : δ_all ≤ δ₀ ∧ δ_all ≤ δ_B1 ∧ δ_all ≤ δ_B2 ∧ δ_all ≤ δ_A1 ∧
      δ_all ≤ δ_A2 ∧ δ_all ≤ δ_D := by
    simp only [δ_all, min_le_iff, le_refl, true_or, or_true, and_self]
  have hhm_cd : ContDiff ℝ ∞ h_model :=
    (contDiffAt_coord1.pow 4).add (contDiffAt_coord0.mul contDiffAt_coord1)
  have hEq : ∃ U ∈ 𝓝 (0 : ℝ²), ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ U,
      HasDerivAt (fun τ ↦ H τ q) (Y t (H t q) - fderiv ℝ (H t) q (X t q)) t := by
    refine ⟨Metric.ball 0 δ_all, Metric.ball_mem_nhds 0 hδ_all, fun t ht q hq ↦ ?_⟩
    have hq_norm : ‖q‖ < δ_all := mem_ball_zero_iff.mp hq
    have hq_ball : ∀ {r : ℝ} (i : Fin 2), δ_all ≤ r → q i ∈ Metric.ball 0 r := fun {r} i hr ↦
      mem_ball_zero_iff.mpr (((abs_coord_le_norm q i).trans_lt hq_norm).trans_le hr)
    have hq_rh : q ∈ Metric.ball (0 : ℝ²) r_h := toLp_proj_self q ▸
      toLp_mem_ball_of_le (hq_ball 0 hδ_le.1) (hq_ball 1 hδ_le.1) hδ₀_le.2.2.2
    have hq_diff := (hr_h_sub hq_rh).1; have hhm_diff := hhm_cd.differentiable (by simp) q
    have hht_diff : DifferentiableAt ℝ (h_t t) q :=
      ((differentiableAt_const _).fun_mul hq_diff).fun_add
        ((differentiableAt_const _).fun_mul hhm_diff)
    have hpu_ht : partialU (h_t t) q = g₁_fn t (q 0) (q 1) := by
      have hpu_hm : partialU h_model q = q 1 := by
        rw [partialU_eq_deriv hhm_diff, show (fun u : ℝ ↦ h_model (toLp 2 ![u, q 1])) =
          fun u ↦ q 1 ^ 4 + u * q 1 from funext fun _ ↦ by simp [h_model]]; simp
      rw [partialU_def, fderiv_affine_apply _ (1 - t) t hq_diff hhm_diff, ← partialU_def,
        ← partialU_def, hpu_hm]; simp [g₁_fn, toLp_proj_self]
    have hpv_ht : partialV (h_t t) q = F_t t (q 0) (q 1) := by
      have hpv_hm : partialV h_model q = 4 * q 1 ^ 3 + q 0 := by
        rw [partialV_eq_deriv hhm_diff, show (fun v : ℝ ↦ h_model (toLp 2 ![q 0, v])) =
          fun v ↦ v ^ 4 + q 0 * v from funext fun _ ↦ by simp [h_model]]; simp [mul_comm]
      rw [partialV_def, fderiv_affine_apply _ (1 - t) t hq_diff hhm_diff, ← partialV_def,
        ← partialV_def, hpv_hm]; simp [F_t, toLp_proj_self]
    have hH_fd : fderiv ℝ (H t) q (X t q) =
        toLp 2 ![X₁ t q, X₁ t q * g₁_fn t (q 0) (q 1) + X₂ t q * F_t t (q 0) (q 1)] := by
      have h0d := contDiffAt_coord0.differentiable (by simp) q
      rw [fderiv_eq_partialU_add_partialV,
        partialU_vec2 (a := fun y : ℝ² ↦ y 0) (b := h_t t) h0d hht_diff, partialU_coord0,
        hpu_ht, partialV_vec2 (a := fun y : ℝ² ↦ y 0) (b := h_t t) h0d hht_diff,
        partialV_coord0, hpv_ht]
      ext i; fin_cases i <;> simp [X]
    have hD_q : D (t, q 0) ≠ 0 := hD_nz t (hKVD ht) (q 0) (hq_ball 0 hδ_le.2.2.2.2.2)
    obtain ⟨hdΔ, hd1, hd3⟩ :=
      hdiv_all (q 1) (hq_ball 1 hδ_le.1) t (hKV₀ ht) (q 0) (hq_ball 0 hδ_le.1)
    simp only [toLp_proj_self, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      pow_zero, mul_one, pow_one] at hdΔ hd1 hd3
    have hPDE_vec : toLp 2 ![0, Δ q] = Y t (H t q) - fderiv ℝ (H t) q (X t q) := by
      rw [hH_fd]; ext i; fin_cases i
      · simp [Y, H, X₁]
      · simp only [Y, H, PiLp.sub_apply]
        change Δ q = α₀ (t, q 0) -
          (X₁ t q * g₁_fn t (q 0) (q 1) + X₂ t q * F_t t (q 0) (q 1))
        have hg3 : g₃_fn t (q 0) (q 1) = g₁_fn t (q 0) (q 1) * h_t t q := by
          simp [g₃_fn, h_t, h_model, toLp_proj_self]
        rw [show α₀ (t, q 0) - (X₁ t q * g₁_fn t (q 0) (q 1) + X₂ t q * F_t t (q 0) (q 1)) =
            α₀ (t, q 0) - q 0 * γ₀ (t, q 0) * g₁_fn t (q 0) (q 1) -
            γ₁ (t, q 0) * g₃_fn t (q 0) (q 1) - X₂ t q * F_t t (q 0) (q 1) by
          dsimp only [X₁]; rw [hg3]; ring, hdΔ, hd1, hd3,
          hB1_eq t ht (q 0) (hq_ball 0 hδ_le.2.1), hB2_eq t ht (q 0) (hq_ball 0 hδ_le.2.2.1),
          hA1_eq t ht (q 0) (hq_ball 0 hδ_le.2.2.2.1),
          hA2_eq t ht (q 0) (hq_ball 0 hδ_le.2.2.2.2.1)]
        dsimp only [α₀, X₂, γ₀, γ₁, D] at hD_q ⊢
        rw [mul_comm (r₁ 1 (t, q 0))] at hD_q; field_simp; ring
    have hderiv_H : HasDerivAt (fun τ : ℝ ↦ H τ q) (toLp 2 ![0, Δ q]) t := by
      have hd_snd : HasDerivAt (fun τ : ℝ ↦ (1 - τ) * h q + τ * h_model q) (Δ q) t :=
        ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (h q)).fun_add
          ((hasDerivAt_id t).mul_const (h_model q))).congr_deriv (by dsimp only [Δ]; ring)
      dsimp only [H, h_t]; simp_rw [toLp_eq_smul]
      simpa using
        (hasDerivAt_const t (q 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).fun_add
          (hd_snd.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    rwa [hPDE_vec] at hderiv_H
  obtain ⟨φ, Φ, h0_φ, hφ0, hφ_c, hφs_c, h0_Φ, hΦ0, hΦ_c, hΦs_c, -, hconj⟩ :=
    ODE.moser_homotopy_conjugacy hH_cd hX_cd hY_cd hH₀ hX₀ hY₀ hEq
  have hH0_eq : H 0 = fun q : ℝ² ↦ toLp 2 ![q 0, h q] := by
    funext q; ext i; fin_cases i <;> simp [H, h_t]
  have hH1_eq : H 1 = planarSwallowtailModel := by
    funext q; ext i; fin_cases i <;> simp [H, h_t, h_model, planarSwallowtailModel_apply]
  have h0h : (toLp 2 ![(0 : ℝ), h 0] : ℝ²) = 0 := by rw [hh0, toLp_zero]
  refine haeq₀.trans ⟨φ, Φ, h0_φ, hφ0, hφ_c, hφs_c, by simpa [h0h] using h0_Φ,
    by simpa [h0h, planarSwallowtailModel_apply, toLp_zero] using hΦ0,
    by simpa [h0h] using hΦ_c,
    by simpa [planarSwallowtailModel_apply, toLp_zero] using hΦs_c,
    hconj.mono fun q hq ↦ by simpa [hH0_eq, hH1_eq] using hq⟩

/-! ### 5. Non-vacuity and sharpness witnesses -/

private lemma partialV_eq_of_slice {F G : ℝ² → ℝ} (hF : ContDiff ℝ ∞ F)
    (hd : ∀ q : ℝ², HasDerivAt (fun t : ℝ ↦ F (toLp 2 ![q 0, t])) (G q) (q 1)) :
    partialV F = G := funext fun q ↦ by
  have hFq : DifferentiableAt ℝ F (toLp 2 ![q 0, q 1]) := by
    simpa [toLp_proj_self] using hF.differentiable (by simp) q
  simpa [toLp_proj_self] using (hasDerivAt_vertSlice hFq).unique (hd q)

private lemma dirDeriv_single1_eq_of_eq {F F₀ G : ℝ² → ℝ} (hFF₀ : F = F₀)
    (hF₀ : ContDiff ℝ ∞ F₀)
    (hd : ∀ q : ℝ², HasDerivAt (fun t : ℝ ↦ F₀ (toLp 2 ![q 0, t])) (G q) (q 1)) :
    dirDeriv (fun _ ↦ EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) F = G := by
  rw [hFF₀, show dirDeriv (fun _ ↦ EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) F₀ =
      partialV F₀ from funext fun _ ↦ by rw [dirDeriv_def, partialV_def]]
  exact partialV_eq_of_slice hF₀ hd

private lemma fderiv_ne_zero_of_axis_id {Λ G : ℝ² → ℝ} (hΛG : Λ = G) (hG : ContDiff ℝ ∞ G)
    (hax : ∀ u : ℝ, G (toLp 2 ![u, 0]) = u) : fderiv ℝ Λ 0 ≠ 0 := fun h0 ↦ by
  have h1 := hasDerivAt_horizSlice (u := 0) (v := 0)
    (by simpa [toLp_zero] using (hΛG ▸ hG).differentiable (by simp) 0)
  have h2 : HasDerivAt (fun u : ℝ ↦ Λ (toLp 2 ![u, 0])) 1 0 := by
    simpa [hΛG, hax] using hasDerivAt_id' (0 : ℝ)
  exact one_ne_zero (by rw [← h1.unique h2, toLp_zero, partialU_def, h0]; simp)

private lemma planarGraph_witness_setup {F : ℝ² → ℝ} (hF : ContDiff ℝ ∞ F)
    (hFv0 : partialV F 0 = 0) :
    let g : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0, F q]
    let η : ℝ² → ℝ² := fun _ ↦ EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    ContDiff ℝ ∞ g ∧ IsPlanarCorankOneAt g 0 ∧
      IsPlanarIdentifierAt g (partialV F) 0 ∧ IsPlanarNullFieldAt g (partialV F) η 0 := by
  intro g η
  have hg : ContDiff ℝ ∞ g :=
    contDiff_iff_contDiffAt.mpr fun q ↦ contDiffAt_vec2 contDiffAt_coord0.contDiffAt hF.contDiffAt
  have hjac : planarJacDet g = partialV F :=
    funext fun q ↦ planarJacDet_graph (hF.differentiable (by simp) q)
  have hcor : IsPlanarCorankOneAt g 0 := by
    refine ⟨by rw [hjac, hFv0], fun h0 ↦ one_ne_zero (α := ℝ) ?_⟩
    have hU : partialU g 0 = toLp 2 ![1, partialU F 0] := by
      change partialU (fun r : ℝ² ↦ toLp 2 ![r 0, F r]) 0 = _
      rw [partialU_vec2 (contDiffAt_coord0.differentiable (by simp) 0)
        (hF.differentiable (by simp) 0), partialU_coord0]
    simpa [partialU_def, h0] using congrArg (fun v : ℝ² ↦ v (0 : Fin 2)) hU.symm
  have hnull : IsPlanarNullFieldAt g (partialV F) η 0 := by
    refine ⟨contDiffAt_const, fun h0 ↦ one_ne_zero (α := ℝ) ?_, ?_⟩
    · simpa [η] using congrArg (fun v : ℝ² ↦ v (1 : Fin 2)) h0
    · filter_upwards with q hq
      change partialV (fun r : ℝ² ↦ toLp 2 ![r 0, F r]) q = 0
      rw [partialV_vec2 (contDiffAt_coord0.differentiable (by simp) q)
        (hF.differentiable (by simp) q), partialV_coord0, hq, toLp_zero]
  exact ⟨hg, hcor, hjac ▸ isPlanarIdentifierAt_planarJacDet hg.contDiffAt, hnull⟩

private lemma dirDeriv_single1_twoPow {F : ℝ² → ℝ} {a b a' b' : ℝ} {m n : ℕ}
    (ha : a * ((m : ℝ) + 1) = a') (hb : b * ((n : ℝ) + 1) = b')
    (hF : F = fun q : ℝ² ↦ a * q 1 ^ (m + 1) + b * q 1 ^ (n + 1)) :
    dirDeriv (fun _ ↦ EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) F =
      fun q : ℝ² ↦ a' * q 1 ^ m + b' * q 1 ^ n :=
  dirDeriv_single1_eq_of_eq hF ((contDiff_const.mul (contDiffAt_coord1.pow (m + 1))).add
    (contDiff_const.mul (contDiffAt_coord1.pow (n + 1)))) fun q ↦
      (((hasDerivAt_pow (m + 1) (q 1)).const_mul a).fun_add
        ((hasDerivAt_pow (n + 1) (q 1)).const_mul b)).congr_deriv
        (by rw [← ha, ← hb]; push_cast; ring)

private lemma planarGraph_pert_setup (m : ℕ) (hm : 1 ≤ m) :
    let F : ℝ² → ℝ := fun q ↦ q 1 ^ (m + 1) + q 0 * q 1 + q 1 ^ (m + 2)
    let g : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0, F q]
    let η : ℝ² → ℝ² := fun _ ↦ EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    ContDiff ℝ ∞ g ∧ IsPlanarCorankOneAt g 0 ∧ IsPlanarIdentifierAt g (partialV F) 0 ∧
      fderiv ℝ (partialV F) 0 ≠ 0 ∧ IsPlanarNullFieldAt g (partialV F) η 0 ∧
      dirDeriv η (partialV F) = fun q : ℝ² ↦
        ((m + 1 : ℝ) * m) * q 1 ^ (m - 1) + ((m + 2 : ℝ) * (m + 1)) * q 1 ^ m := by
  intro F g η
  have hF : ContDiff ℝ ∞ F :=
    ((contDiffAt_coord1.pow (m + 1)).add (contDiffAt_coord0.mul contDiffAt_coord1)).add
      (contDiffAt_coord1.pow (m + 2))
  have hFv : partialV F = fun q : ℝ² ↦
      (m + 1 : ℝ) * q 1 ^ m + q 0 + (m + 2 : ℝ) * q 1 ^ (m + 1) :=
    partialV_eq_of_slice hF fun q ↦ (((hasDerivAt_pow (m + 1) (q 1)).fun_add
      ((hasDerivAt_id (q 1)).const_mul (q 0))).fun_add
      (hasDerivAt_pow (m + 2) (q 1))).congr_deriv (by push_cast; ring)
  obtain ⟨hg, hcor, hId, hnull⟩ :=
    planarGraph_witness_setup hF (by rw [hFv]; simp [zero_pow (by omega : m ≠ 0)])
  have hΛc : ContDiff ℝ ∞ (fun q : ℝ² ↦
      (m + 1 : ℝ) * q 1 ^ m + q 0 + (m + 2 : ℝ) * q 1 ^ (m + 1)) :=
    ((contDiff_const.mul (contDiffAt_coord1.pow m)).add contDiffAt_coord0).add
      (contDiff_const.mul (contDiffAt_coord1.pow (m + 1)))
  have hdΛ := fderiv_ne_zero_of_axis_id hFv hΛc fun u ↦ by simp [zero_pow (by omega : m ≠ 0)]
  have hdir1 : dirDeriv η (partialV F) = fun q : ℝ² ↦
      ((m + 1 : ℝ) * m) * q 1 ^ (m - 1) + ((m + 2 : ℝ) * (m + 1)) * q 1 ^ m :=
    dirDeriv_single1_eq_of_eq hFv hΛc fun q ↦
      ((((hasDerivAt_pow m (q 1)).const_mul (m + 1 : ℝ)).add_const (q 0)).fun_add
        ((hasDerivAt_pow (m + 1) (q 1)).const_mul (m + 2 : ℝ))).congr_deriv
        (by cases m with | zero => omega | succ k => push_cast; ring)
  exact ⟨hg, hcor, hId, hdΛ, hnull, hdir1⟩

/-- Non-model planar cusp sufficiency witness: `(u, v) ↦ (u, v^3 + u v + v^4)` satisfies
`SatisfiesPlanarCuspCriterionAt` at `0` and hence is a planar cusp singularity (`IsPlanarCuspAt`)
by `WaveFront.isPlanarCuspAt_of_criterion`. -/
theorem planarCusp_sufficiency_witness :
    let g : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0, q 1 ^ 3 + q 0 * q 1 + q 1 ^ 4]
    ContDiff ℝ ∞ g ∧ SatisfiesPlanarCuspCriterionAt g 0 ∧ IsPlanarCuspAt g 0 := by
  let F : ℝ² → ℝ := fun q ↦ q 1 ^ 3 + q 0 * q 1 + q 1 ^ 4
  let η : ℝ² → ℝ² := fun _ ↦ EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  obtain ⟨hg, hcor, hId, hdΛ, hnull, hdir1⟩ := planarGraph_pert_setup 2 (by norm_num)
  have hdir1' : dirDeriv η (partialV F) = fun q : ℝ² ↦ 6 * q 1 ^ 1 + 12 * q 1 ^ 2 := by
    simpa [F, η] using hdir1.trans (funext fun q ↦ by norm_num)
  have hdir2 : iterDirDeriv η 2 (partialV F) = fun q : ℝ² ↦ 6 * q 1 ^ 0 + 24 * q 1 ^ 1 := by
    rw [iterDirDeriv_succ, iterDirDeriv_one]
    exact dirDeriv_single1_twoPow (by norm_num) (by norm_num) hdir1'
  have hc : SatisfiesPlanarCuspCriterionAt (fun q ↦ toLp 2 ![q 0, F q]) 0 :=
    (satisfiesPlanarCuspCriterionAt_iff_of_identifier_null hg.contDiffAt hcor hId hdΛ hnull).mpr
      ⟨by rw [hdir1']; simp, by rw [hdir2]; norm_num⟩
  exact ⟨hg, hc, isPlanarCuspAt_of_criterion hg.contDiffAt hc⟩

/-- Non-model planar swallowtail sufficiency witness: `(u, v) ↦ (u, v^4 + u v + v^5)` satisfies
`SatisfiesPlanarSwallowtailCriterionAt` at `0` and hence is a planar swallowtail singularity
(`IsPlanarSwallowtailAt`) by `WaveFront.isPlanarSwallowtailAt_of_criterion`. -/
theorem planarSwallowtail_sufficiency_witness :
    let g : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0, q 1 ^ 4 + q 0 * q 1 + q 1 ^ 5]
    ContDiff ℝ ∞ g ∧ SatisfiesPlanarSwallowtailCriterionAt g 0 ∧ IsPlanarSwallowtailAt g 0 := by
  let F : ℝ² → ℝ := fun q ↦ q 1 ^ 4 + q 0 * q 1 + q 1 ^ 5
  let η : ℝ² → ℝ² := fun _ ↦ EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  obtain ⟨hg, hcor, hId, hdΛ, hnull, hdir1⟩ := planarGraph_pert_setup 3 (by norm_num)
  have hdir1' : dirDeriv η (partialV F) = fun q : ℝ² ↦ 12 * q 1 ^ 2 + 20 * q 1 ^ 3 := by
    simpa [F, η] using hdir1.trans (funext fun q ↦ by norm_num)
  have hdir2 : iterDirDeriv η 2 (partialV F) = fun q : ℝ² ↦ 24 * q 1 ^ 1 + 60 * q 1 ^ 2 := by
    rw [iterDirDeriv_succ, iterDirDeriv_one]
    exact dirDeriv_single1_twoPow (by norm_num) (by norm_num) hdir1'
  have hdir3 : iterDirDeriv η 3 (partialV F) = fun q : ℝ² ↦ 24 * q 1 ^ 0 + 120 * q 1 ^ 1 := by
    rw [iterDirDeriv_succ]
    exact dirDeriv_single1_twoPow (by norm_num) (by norm_num) hdir2
  have hsw : SatisfiesPlanarSwallowtailCriterionAt (fun q ↦ toLp 2 ![q 0, F q]) 0 :=
    (satisfiesPlanarSwallowtailCriterionAt_iff_of_identifier_null hg.contDiffAt hcor hId hdΛ
      hnull).mpr ⟨by rw [hdir1']; simp, by rw [hdir2]; simp, by rw [hdir3]; norm_num⟩
  exact ⟨hg, hsw, isPlanarSwallowtailAt_of_criterion hg.contDiffAt hsw⟩

/-- Sharpness witness: `planarFoldModel` `(u, v) ↦ (u, v^2)` is a planar fold at `0`, fails
`SatisfiesPlanarCuspCriterionAt`, and is not a planar cusp (`¬ IsPlanarCuspAt`). -/
theorem not_isPlanarCuspAt_fold_witness :
    IsPlanarFoldAt planarFoldModel 0 ∧
      ¬ SatisfiesPlanarCuspCriterionAt planarFoldModel 0 ∧
      ¬ IsPlanarCuspAt planarFoldModel 0 := by
  let F : ℝ² → ℝ := fun q ↦ q 1 ^ 2
  have hF : ContDiff ℝ ∞ F := contDiffAt_coord1.pow 2
  have hFv : partialV F = fun q : ℝ² ↦ 2 * q 1 :=
    partialV_eq_of_slice hF fun q ↦ (hasDerivAt_pow 2 (q 1)).congr_deriv (by ring)
  obtain ⟨hg, hcor, hId, hnull⟩ := planarGraph_witness_setup hF (by rw [hFv]; simp)
  rw [show (fun q : ℝ² ↦ toLp 2 ![q 0, F q]) = planarFoldModel from
    funext fun q ↦ (planarFoldModel_apply q).symm] at hg hcor hId hnull
  let η : ℝ² → ℝ² := fun _ ↦ EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hdir : dirDeriv η (partialV F) 0 = 2 := congrFun (dirDeriv_single1_eq_of_eq hFv
    (contDiff_const.mul contDiffAt_coord1) fun q ↦ by
      simpa using (hasDerivAt_id (q 1)).const_mul (2 : ℝ)) 0
  have hdΛ : fderiv ℝ (partialV F) 0 ≠ 0 := fun h0 ↦ by simp [dirDeriv_def, h0] at hdir
  have hnot_crit : ¬ SatisfiesPlanarCuspCriterionAt planarFoldModel 0 := fun hc ↦ by
    linarith [((satisfiesPlanarCuspCriterionAt_iff_of_identifier_null hg.contDiffAt
      hcor hId hdΛ hnull).mp hc).1, hdir]
  exact ⟨isPlanarFoldAt_planarFoldModel_zero, hnot_crit,
    fun hc ↦ hnot_crit hc.satisfiesPlanarCuspCriterionAt⟩

end

end WaveFront
