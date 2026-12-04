module

public import PaperLib.Geometry.WaveFront.PlanarRecognition

import PaperLib.Geometry.WaveFront.PlanarHigherSetup
import PaperLib.Analysis.Calculus.Flatness
import PaperLib.Analysis.Calculus.MalgrangeDivision.BorelFlat
import PaperLib.Analysis.Calculus.MalgrangeDivision.HadamardFactor
import PaperLib.Analysis.Calculus.MalgrangeDivision.Division
import PaperLib.Analysis.ODE.MoserFlow.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Compactness.Compact

/-!
# Planar Lips and Beaks Singularity Recognition

Constructive sufficiency proofs for the Whitney–Rieger–Saji planar lips and beaks recognition
theorems, together with explicit non-vacuity and separation witnesses, proved solely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Planar lips recognition** (`WaveFront.isPlanarLipsAt_of_criterion`): every $C^\infty$
   planar map germ `g : ℝ² → ℝ²` at `p` satisfying `SatisfiesPlanarLipsCriterionAt g p` is
   locally $C^\infty$ $\mathcal{A}$-equivalent at `(p, 0)` to `planarLipsModel`
   `(u, v) ↦ (u, v^3 + u^2 v)`.
2. **Planar beaks recognition** (`WaveFront.isPlanarBeaksAt_of_criterion`): every $C^\infty$
   planar map germ `g : ℝ² → ℝ²` at `p` satisfying `SatisfiesPlanarBeaksCriterionAt g p` is
   locally $C^\infty$ $\mathcal{A}$-equivalent at `(p, 0)` to `planarBeaksModel`
   `(u, v) ↦ (u, v^3 - u^2 v)`.
3. **Non-vacuity and sharpness witnesses**:
   `WaveFront.planarLips_sufficiency_witness`, `WaveFront.planarBeaks_sufficiency_witness`, and
   `WaveFront.not_isPlanarLipsAt_beaks_witness`.

## Main declarations

* `WaveFront.isPlanarLipsAt_of_criterion`
* `WaveFront.isPlanarBeaksAt_of_criterion`
* `WaveFront.planarLips_sufficiency_witness`
* `WaveFront.planarBeaks_sufficiency_witness`
* `WaveFront.not_isPlanarLipsAt_beaks_witness`
-/

public section

open Filter Metric Set Topology WithLp
open scoped ContDiff

namespace WaveFront

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Private calculus, coordinate-slice, and division-jet helpers -/

private def uvCLM : ℝ × ℝ →L[ℝ] ℝ² :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 (1 : ℝ)) +
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 (1 : ℝ))

private lemma uvCLM_apply (p : ℝ × ℝ) : uvCLM p = toLp 2 ![p.2, p.1] := by
  ext i; fin_cases i <;> simp [uvCLM]

private lemma toLp_zero_zero : (toLp 2 ![(0 : ℝ), 0] : ℝ²) = 0 := by
  ext i; fin_cases i <;> simp

private lemma toLp_proj_self (q : ℝ²) : toLp 2 ![q 0, q 1] = q := by
  ext i; fin_cases i <;> simp

private lemma eventually_differentiableAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono fun _ hy ↦
    hy.differentiableAt (by simp)

private lemma vec2_eq_smul {E : Type*} (a b : E → ℝ) :
    (fun q : E ↦ (toLp 2 ![a q, b q] : ℝ²)) =
      fun q ↦ a q • EuclideanSpace.single 0 (1 : ℝ) +
        b q • EuclideanSpace.single 1 (1 : ℝ) := by
  funext q; ext i; fin_cases i <;> simp

private lemma contDiffAt_vec2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {z : E} (ha : ContDiffAt ℝ ∞ a z) (hb : ContDiffAt ℝ ∞ b z) :
    ContDiffAt ℝ ∞ (fun q : E ↦ (toLp 2 ![a q, b q] : ℝ²)) z := by
  rw [vec2_eq_smul]; exact (ha.smul contDiffAt_const).add (hb.smul contDiffAt_const)

private lemma partialU_vec2 {a b : ℝ² → ℝ} {z : ℝ²}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) :
    partialU (fun q : ℝ² ↦ (toLp 2 ![a q, b q] : ℝ²)) z =
      toLp 2 ![partialU a z, partialU b z] := by
  rw [vec2_eq_smul, partialU_add (ha.fun_smul (differentiableAt_const _))
      (hb.fun_smul (differentiableAt_const _)),
    partialU_smul ha (differentiableAt_const _),
    partialU_smul hb (differentiableAt_const _),
    partialU_const, partialU_const, smul_zero, smul_zero, add_zero, add_zero]
  ext i; fin_cases i <;> simp

private lemma partialV_vec2 {a b : ℝ² → ℝ} {z : ℝ²}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) :
    partialV (fun q : ℝ² ↦ (toLp 2 ![a q, b q] : ℝ²)) z =
      toLp 2 ![partialV a z, partialV b z] := by
  rw [vec2_eq_smul, partialV_add (ha.fun_smul (differentiableAt_const _))
      (hb.fun_smul (differentiableAt_const _)),
    partialV_smul ha (differentiableAt_const _),
    partialV_smul hb (differentiableAt_const _),
    partialV_const, partialV_const, smul_zero, smul_zero, add_zero, add_zero]
  ext i; fin_cases i <;> simp

private lemma planarJacDet_vec2 {a b : ℝ² → ℝ} {z : ℝ²}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) :
    planarJacDet (fun q : ℝ² ↦ (toLp 2 ![a q, b q] : ℝ²)) z =
      partialU a z * partialV b z - partialU b z * partialV a z := by
  rw [planarJacDet_def, partialU_vec2 ha hb, partialV_vec2 ha hb]; simp

private lemma vertSlice_contDiff {u : ℝ} :
    ContDiff ℝ ∞ (fun v : ℝ ↦ (toLp 2 ![u, v] : ℝ²)) := by
  have heq : (fun v : ℝ ↦ (toLp 2 ![u, v] : ℝ²)) =
      fun v ↦ u • EuclideanSpace.single 0 (1 : ℝ) +
        v • EuclideanSpace.single 1 (1 : ℝ) := by
    funext v; ext i; fin_cases i <;> simp
  rw [heq]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

private lemma iteratedDeriv_vertSlice {f : ℝ² → ℝ} (hf : ContDiffAt ℝ ∞ f 0) :
    ∀ n : ℕ, iteratedDeriv n (fun v ↦ f (toLp 2 ![0, v])) 0 = (partialV^[n] f) 0 := by
  intro n
  induction n generalizing f with
  | zero => simp [toLp_zero_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have ht : Tendsto (fun v : ℝ ↦ (toLp 2 ![0, v] : ℝ²)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa [toLp_zero_zero] using
        ((vertSlice_contDiff (u := 0)).continuous.continuousAt (x := (0 : ℝ))).tendsto
    have hev : deriv (fun v ↦ f (toLp 2 ![0, v])) =ᶠ[𝓝 (0 : ℝ)]
        fun v ↦ partialV f (toLp 2 ![0, v]) := by
      filter_upwards [ht.eventually (eventually_differentiableAt hf)] with v hv
      simpa using (partialV_eq_deriv hv).symm
    rw [hev.iteratedDeriv_eq]
    exact (ih (hf.partialV (m := ∞) (by simp))).trans (by rw [Function.iterate_succ_apply])

private lemma isFlatAt_partialV_iterate {f : ℝ² → ℝ} (hf : ContDiff.IsFlatAt f 0) (n : ℕ) :
    ContDiff.IsFlatAt (partialV^[n] f) 0 := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact MalgrangeDivision.isFlatAt_fderiv_apply (EuclideanSpace.single 1 1) ih

private lemma iteratedDeriv_vertSlice_flat {f : ℝ² → ℝ} (hf : ContDiff.IsFlatAt f 0) (n : ℕ) :
    iteratedDeriv n (fun v ↦ f (toLp 2 ![0, v])) 0 = 0 := by
  rw [iteratedDeriv_vertSlice hf.contDiffAt n]
  exact (isFlatAt_partialV_iterate hf n).apply_eq_zero

private lemma contDiffAt_slice_param {Φ : ℝ × (ℝ × ℝ) → ℝ} {t : ℝ}
    (hΦ : ContDiffAt ℝ ∞ Φ (0, (t, 0))) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ Φ (p.1, (t, p.2))) (0, 0) := by
  have hm : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1, (t, p.2))) (0, 0) :=
    contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd)
  exact hΦ.comp (0, 0) hm

private lemma contDiffAt_vert_param {Φ : ℝ × (ℝ × ℝ) → ℝ} {t : ℝ}
    (hΦ : ContDiffAt ℝ ∞ Φ (0, (t, 0))) :
    ContDiffAt ℝ ∞ (fun v : ℝ ↦ Φ (v, (t, 0))) 0 := by
  have hm : ContDiffAt ℝ ∞ (fun v : ℝ ↦ (v, (t, (0 : ℝ)))) 0 :=
    contDiffAt_id.prodMk contDiffAt_const
  exact hΦ.comp 0 hm

private lemma contDiffAt_rem_slice {r : ℝ × ℝ → ℝ} {t : ℝ}
    (hr : ContDiffAt ℝ ∞ r (t, 0)) :
    ContDiffAt ℝ ∞ (fun u : ℝ ↦ r (t, u)) 0 := by
  have hm : ContDiffAt ℝ ∞ (fun u : ℝ ↦ (t, u)) 0 := contDiffAt_const.prodMk contDiffAt_id
  exact hr.comp 0 hm

private lemma fderiv_rem_snd_eq_deriv {r : ℝ × ℝ → ℝ} {t : ℝ}
    (hr : ContDiffAt ℝ ∞ r (t, 0)) :
    fderiv ℝ r (t, 0) (0, 1) = deriv (fun u : ℝ ↦ r (t, u)) 0 := by
  have hin : HasDerivAt (fun u : ℝ ↦ (t, u)) ((0 : ℝ), (1 : ℝ)) 0 :=
    ((hasFDerivAt_const t (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ))).hasDerivAt
  have hcomp : HasDerivAt (fun u : ℝ ↦ r (t, u)) (fderiv ℝ r (t, 0) (0, 1)) 0 :=
    (hr.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hin
  exact hcomp.deriv.symm

private lemma fderiv_slice_snd_eq_fderiv_dir {G : ℝ × ℝ → ℝ}
    (hG : ContDiffAt ℝ ∞ G (0, 0)) :
    (fun v : ℝ ↦ fderiv ℝ (fun u ↦ G (v, u)) 0 1) =ᶠ[𝓝 (0 : ℝ)]
      fun v : ℝ ↦ fderiv ℝ G (v, 0) (0, 1) := by
  have ht : Tendsto (fun v : ℝ ↦ (v, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [ht.eventually (eventually_differentiableAt hG)] with v hv
  have hin : HasFDerivAt (fun u : ℝ ↦ (v, u)) (ContinuousLinearMap.inr ℝ ℝ ℝ) 0 :=
    (hasFDerivAt_const v 0).prodMk (hasFDerivAt_id 0)
  rw [show (fun u : ℝ ↦ G (v, u)) = G ∘ fun u : ℝ ↦ (v, u) from rfl,
    fderiv_comp 0 hv hin.differentiableAt, hin.fderiv]
  simp

private lemma contDiffAt_fderiv_slice_snd {G : ℝ × ℝ → ℝ}
    (hG : ContDiffAt ℝ ∞ G (0, 0)) :
    ContDiffAt ℝ ∞ (fun v : ℝ ↦ fderiv ℝ (fun u ↦ G (v, u)) 0 1) 0 := by
  have hfd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ fderiv ℝ G p (0, 1)) (0, 0) :=
    (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hm : ContDiffAt ℝ ∞ (fun v : ℝ ↦ (v, (0 : ℝ))) 0 :=
    contDiffAt_id.prodMk contDiffAt_const
  exact (hfd.comp (f := fun v : ℝ ↦ (v, (0 : ℝ))) 0 hm).congr_of_eventuallyEq
    (fderiv_slice_snd_eq_fderiv_dir hG)

private lemma remainder_one_deriv_zero_of_division
    {f F q : ℝ × ℝ → ℝ} {r : Fin 2 → ℝ → ℝ}
    (hF : ContDiffAt ℝ ∞ F (0, 0)) (hq : ContDiffAt ℝ ∞ q (0, 0))
    (hr : ∀ j : Fin 2, ContDiffAt ℝ ∞ (r j) 0)
    (heq : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      f p = F p * q p + ∑ j : Fin 2, r j p.2 * p.1 ^ (j : ℕ))
    (hF0 : F (0, 0) = 0) (hFv0 : deriv (fun v ↦ F (v, 0)) 0 = 0) :
    deriv (fun v ↦ fderiv ℝ (fun u ↦ f (v, u)) 0 1) 0 =
      deriv (fun v ↦ fderiv ℝ (fun u ↦ F (v, u)) 0 1) 0 * q (0, 0) +
        fderiv ℝ (fun u ↦ F (0, u)) 0 1 * deriv (fun v ↦ q (v, 0)) 0 +
        deriv (r 1) 0 := by
  have ht : Tendsto (fun v : ℝ ↦ (v, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
    continuousAt_id.prodMk continuousAt_const
  have hdiff_at : ∀ {G : ℝ × ℝ → ℝ}, ContDiffAt ℝ ∞ G (0, 0) →
      ∀ᶠ v in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun u ↦ G (v, u)) 0 := fun hG ↦ by
    filter_upwards [ht.eventually (eventually_differentiableAt hG)] with v hv
    exact hv.comp 0 ((differentiableAt_const v).prodMk differentiableAt_id)
  have hparam := MalgrangeDivision.malgrange_remainder_fderiv_param (E := ℝ) (x₀ := (0 : ℝ))
    (hdiff_at hF) (hdiff_at hq) (fun j ↦ (hr j).differentiableAt (by simp)) heq (1 : ℝ)
  have hsum_eq : (fun v : ℝ ↦ ∑ j : Fin 2, fderiv ℝ (r j) 0 1 * v ^ (j : ℕ)) =
      fun v : ℝ ↦ deriv (r 0) 0 + deriv (r 1) 0 * v := by
    funext v; rw [Fin.sum_univ_two]; simp [fderiv_eq_smul_deriv, smul_eq_mul]
  have hFu_d : DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun u ↦ F (v, u)) 0 1) 0 :=
    (contDiffAt_fderiv_slice_snd hF).differentiableAt (by simp)
  have hqu_d : DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun u ↦ q (v, u)) 0 1) 0 :=
    (contDiffAt_fderiv_slice_snd hq).differentiableAt (by simp)
  have hm_c : ContDiffAt ℝ ∞ (fun v : ℝ ↦ (v, (0 : ℝ))) 0 :=
    contDiffAt_id.prodMk contDiffAt_const
  have hF_d : DifferentiableAt ℝ (fun v ↦ F (v, 0)) 0 :=
    (hF.comp (f := fun v : ℝ ↦ (v, (0 : ℝ))) 0 hm_c).differentiableAt (by simp)
  have hq_d : DifferentiableAt ℝ (fun v ↦ q (v, 0)) 0 :=
    (hq.comp (f := fun v : ℝ ↦ (v, (0 : ℝ))) 0 hm_c).differentiableAt (by simp)
  have hr_d :
      DifferentiableAt ℝ (fun v : ℝ ↦ ∑ j : Fin 2, fderiv ℝ (r j) 0 1 * v ^ (j : ℕ)) 0 := by
    rw [hsum_eq]
    exact (differentiableAt_const _).fun_add
      ((differentiableAt_const _).fun_mul differentiableAt_id)
  have hderiv := EventuallyEq.deriv_eq hparam
  rw [deriv_fun_add ((hFu_d.fun_mul hq_d).fun_add (hF_d.fun_mul hqu_d)) hr_d,
    deriv_fun_add (hFu_d.fun_mul hq_d) (hF_d.fun_mul hqu_d),
    deriv_fun_mul hFu_d hq_d, deriv_fun_mul hF_d hqu_d] at hderiv
  have hr_deriv : deriv (fun v : ℝ ↦ ∑ j : Fin 2, fderiv ℝ (r j) 0 1 * v ^ (j : ℕ)) 0 =
      deriv (r 1) 0 := by
    rw [hsum_eq]
    have hd : HasDerivAt (fun v : ℝ ↦ deriv (r 0) 0 + deriv (r 1) 0 * v) (deriv (r 1) 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (deriv (r 1) 0)).const_add (deriv (r 0) 0)
    exact hd.deriv
  rw [hr_deriv, hF0, hFv0] at hderiv
  simpa [zero_mul, add_zero] using hderiv

private lemma deriv_fderiv_linear_poly_combo {H : ℝ² → ℝ} {G : ℝ × ℝ → ℝ}
    (hH : ContDiffAt ℝ ∞ H 0) (a b p₀ p₁ p₂ p₃ p₄ : ℝ)
    (hG : G =ᶠ[𝓝 ((0 : ℝ), 0)] fun p : ℝ × ℝ ↦
      a * H (toLp 2 ![p.2, p.1]) +
        b * (p₀ * p.1 ^ 2 + p₁ * p.2 ^ 2 + p₂ * p.1 * p.2 +
          p₃ * p.1 ^ 3 + p₄ * p.2 ^ 2 * p.1)) :
    fderiv ℝ (fun u ↦ G (0, u)) 0 1 = a * partialU H 0 ∧
      deriv (fun v ↦ fderiv ℝ (fun u ↦ G (v, u)) 0 1) 0 =
        a * partialV (partialU H) 0 + b * p₂ := by
  rw [nhds_prod_eq] at hG
  obtain ⟨S, hS, U, hU, hSU⟩ := Filter.mem_prod_iff.mp hG
  have ht : Tendsto (fun v : ℝ ↦ (toLp 2 ![0, v] : ℝ²)) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa [toLp_zero_zero] using
      ((vertSlice_contDiff (u := 0)).continuous.continuousAt (x := (0 : ℝ))).tendsto
  have hev : (fun v : ℝ ↦ fderiv ℝ (fun u ↦ G (v, u)) 0 1) =ᶠ[𝓝 (0 : ℝ)]
      fun v : ℝ ↦ a * partialU H (toLp 2 ![0, v]) + b * p₂ * v := by
    filter_upwards [hS, ht.eventually (eventually_differentiableAt hH)] with v hvS hvH
    have hslice : (fun u ↦ G (v, u)) =ᶠ[𝓝 (0 : ℝ)] fun u ↦
        a * H (toLp 2 ![u, v]) +
          b * (p₀ * v ^ 2 + p₁ * u ^ 2 + p₂ * v * u + p₃ * v ^ 3 + p₄ * u ^ 2 * v) := by
      filter_upwards [hU] with u huU
      have h := hSU (Set.mk_mem_prod hvS huU)
      dsimp only at h
      rw [h]
    have hcomp : HasDerivAt (fun u : ℝ ↦ (toLp 2 ![u, v] : ℝ²))
        (EuclideanSpace.single 0 (1 : ℝ)) 0 := by
      have heq : (fun u : ℝ ↦ (toLp 2 ![u, v] : ℝ²)) =
          fun u ↦ u • EuclideanSpace.single 0 (1 : ℝ) +
            v • EuclideanSpace.single 1 (1 : ℝ) := by
        funext u; ext i; fin_cases i <;> simp
      rw [heq]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
          (v • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    have hH_d : HasDerivAt (fun u : ℝ ↦ a * H (toLp 2 ![u, v]))
        (a * partialU H (toLp 2 ![0, v])) 0 := by
      have hd0 : HasDerivAt (fun u : ℝ ↦ H (toLp 2 ![u, v])) (partialU H (toLp 2 ![0, v])) 0 := by
        rw [partialU_def]
        exact hvH.hasFDerivAt.comp_hasDerivAt 0 hcomp
      exact hd0.const_mul a
    have hP_d : HasDerivAt (fun u : ℝ ↦
        b * (p₀ * v ^ 2 + p₁ * u ^ 2 + p₂ * v * u + p₃ * v ^ 3 + p₄ * u ^ 2 * v))
        (b * (p₂ * v)) 0 := by
      have h1 := hasDerivAt_const (0 : ℝ) (p₀ * v ^ 2)
      have h2 : HasDerivAt (fun u : ℝ ↦ p₁ * u ^ 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul p₁
      have h3 : HasDerivAt (fun u : ℝ ↦ p₂ * v * u) (p₂ * v) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (p₂ * v)
      have h4 := hasDerivAt_const (0 : ℝ) (p₃ * v ^ 3)
      have h5 : HasDerivAt (fun u : ℝ ↦ p₄ * u ^ 2 * v) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul p₄).mul_const v
      simpa using ((((h1.add h2).add h3).add h4).add h5).const_mul b
    have hsum := hH_d.add hP_d
    have hsum' : deriv (fun u ↦ a * H (toLp 2 ![u, v]) +
        b * (p₀ * v ^ 2 + p₁ * u ^ 2 + p₂ * v * u + p₃ * v ^ 3 + p₄ * u ^ 2 * v)) 0 =
        a * partialU H (toLp 2 ![0, v]) + b * (p₂ * v) := hsum.deriv
    rw [fderiv_eq_smul_deriv, smul_eq_mul, one_mul, hslice.deriv_eq, hsum']
    ring
  refine ⟨?_, ?_⟩
  · have h0 := hev.eq_of_nhds
    simpa [toLp_zero_zero] using h0
  · rw [hev.deriv_eq]
    have hpu0 : ContDiffAt ℝ ∞ (partialU H) (toLp 2 ![0, 0]) := by
      simpa [toLp_zero_zero] using hH.partialU (m := ∞) (by simp)
    have hvs : ContDiffAt ℝ ∞ (fun v : ℝ ↦ (toLp 2 ![0, v] : ℝ²)) 0 :=
      (vertSlice_contDiff (u := 0)).contDiffAt
    have hpu_v_d : DifferentiableAt ℝ (fun v : ℝ ↦ partialU H (toLp 2 ![0, v])) 0 :=
      (hpu0.comp (f := fun v : ℝ ↦ (toLp 2 ![0, v] : ℝ²)) 0 hvs).differentiableAt (by simp)
    have hpu_d : DifferentiableAt ℝ (fun v : ℝ ↦ a * partialU H (toLp 2 ![0, v])) 0 :=
      (differentiableAt_const a).fun_mul hpu_v_d
    have hlin_d : DifferentiableAt ℝ (fun v : ℝ ↦ b * p₂ * v) 0 :=
      (differentiableAt_const _).fun_mul differentiableAt_id
    have hld : deriv (fun v : ℝ ↦ b * p₂ * v) 0 = b * p₂ := by
      simp
    have hpvu : deriv (fun v : ℝ ↦ partialU H (toLp 2 ![0, v])) 0 = partialV (partialU H) 0 := by
      have hpud : DifferentiableAt ℝ (partialU H) 0 :=
        (hH.partialU (m := ∞) (by simp)).differentiableAt (by simp)
      simpa using (partialV_eq_deriv hpud).symm
    rw [deriv_fun_add hpu_d hlin_d, deriv_const_mul a hpu_v_d, hld, hpvu]

private lemma exists_uniform_ne_zero_Icc {A : ℝ × ℝ → ℝ}
    (hA : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ A (t, 0))
    (hAne : ∀ t ∈ Set.Icc (0 : ℝ) 1, A (t, 0) ≠ 0) :
    ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Metric.ball (0 : ℝ) δ, A (t, u) ≠ 0 := by
  have hloc : ∀ t : Set.Icc (0 : ℝ) 1, ∃ ρ > 0,
      ∀ t' ∈ Metric.ball t.1 ρ, ∀ u ∈ Metric.ball (0 : ℝ) ρ, A (t', u) ≠ 0 := by
    intro t
    have hev : ∀ᶠ z : ℝ × ℝ in 𝓝 (t.1, (0 : ℝ)), A z ≠ 0 :=
      (hA t.1 t.2).continuousAt.eventually_ne (hAne t.1 t.2)
    obtain ⟨ρ, hρ0, hρ_sub⟩ := Metric.mem_nhds_iff.mp hev
    refine ⟨ρ, hρ0, fun t' ht' u hu ↦ hρ_sub ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨ht', hu⟩
  choose ρ hρ0 hρ_ne using hloc
  obtain ⟨S, hKS⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Set.Icc (0 : ℝ) 1 ↦ Metric.ball t.1 (ρ t))
    (fun _ ↦ Metric.isOpen_ball)
    (fun t ht ↦ Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hρ0 ⟨t, ht⟩)⟩)
  have hSne : S.Nonempty := by
    obtain ⟨t₀, ht₀, _⟩ := Set.mem_iUnion₂.mp (hKS (Set.left_mem_Icc.mpr zero_le_one))
    exact ⟨t₀, ht₀⟩
  refine ⟨S.inf' hSne ρ, (Finset.lt_inf'_iff hSne).mpr fun t _ ↦ hρ0 t, fun t ht u hu ↦ ?_⟩
  obtain ⟨t₀, ht₀S, ht₀⟩ := Set.mem_iUnion₂.mp (hKS ht)
  exact hρ_ne t₀ t ht₀ u (Metric.ball_subset_ball (Finset.inf'_le ρ ht₀S) hu)

/-! ### 2. Shared Malgrange–Hadamard–Moser normal-form reduction (`s = ±1`) -/

private lemma isPlanarLipsOrBeaks_of_normalized (s : ℝ) (hs : s = 1 ∨ s = -1) {h : ℝ² → ℝ}
    (hh : ContDiffAt ℝ ∞ h 0) (hh_axis : ∀ u : ℝ, h (toLp 2 ![u, 0]) = 0)
    (hh_v : partialV h 0 = 0) (hh_uv : partialU (partialV h) 0 = 0)
    (hh_vv : partialV (partialV h) 0 = 0) (hh_uvv : partialU (partialV (partialV h)) 0 = 0)
    (hh_vvv : partialV (partialV (partialV h)) 0 = 6)
    (hh_uuv : partialU (partialU (partialV h)) 0 = 2 * s) :
    IsPlanarAEquivAt (fun q : ℝ² ↦ toLp 2 ![q 0, h q])
      (fun q : ℝ² ↦ toLp 2 ![q 0, q 1 ^ 3 + s * q 0 ^ 2 * q 1]) 0 0 := by
  have hs_ne : 2 * s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  -- Step 1: Borel-split `h = h₀ + h_flat`.
  obtain ⟨h₀, hh₀_cd, _, hh₀_jet⟩ :=
    ContDiffAt.exists_contDiff_hasCompactSupport_iteratedFDeriv_eq hh
  let h_flat : ℝ² → ℝ := fun q ↦ h q - h₀ q
  have hh_flat : ContDiff.IsFlatAt h_flat 0 := by
    refine (ContDiff.isFlatAt_iff h_flat 0).mpr ⟨hh.sub hh₀_cd.contDiffAt, fun k ↦ ?_⟩
    have heq : (fun q ↦ h q - h₀ q) = h - h₀ := rfl
    change iteratedFDeriv ℝ k (fun q ↦ h q - h₀ q) 0 = 0
    rw [heq, iteratedFDeriv_sub_apply (hh.of_le (by simp)) (hh₀_cd.contDiffAt.of_le (by simp)),
      hh₀_jet k, sub_self]
  have hpv_flat : ContDiff.IsFlatAt (partialV h_flat) 0 :=
    MalgrangeDivision.isFlatAt_fderiv_apply (EuclideanSpace.single 1 1) hh_flat
  have hpu_flat : ContDiff.IsFlatAt (partialU h_flat) 0 :=
    MalgrangeDivision.isFlatAt_fderiv_apply (EuclideanSpace.single 0 1) hh_flat
  have hflat_v : ContDiff.IsFlatAt (fun p : ℝ × ℝ ↦ partialV h_flat (toLp 2 ![p.2, p.1]))
      (0, 0) := by
    have h0 : ContDiff.IsFlatAt (partialV h_flat) (uvCLM (0, 0)) := by
      simpa [uvCLM_apply, toLp_zero_zero] using hpv_flat
    simpa [uvCLM_apply] using MalgrangeDivision.isFlatAt_comp_clm (x₀ := ((0 : ℝ), 0)) uvCLM h0
  have hflat_u : ContDiff.IsFlatAt (fun p : ℝ × ℝ ↦ partialU h_flat (toLp 2 ![p.2, p.1]))
      (0, 0) := by
    have h0 : ContDiff.IsFlatAt (partialU h_flat) (uvCLM (0, 0)) := by
      simpa [uvCLM_apply, toLp_zero_zero] using hpu_flat
    simpa [uvCLM_apply] using MalgrangeDivision.isFlatAt_comp_clm (x₀ := ((0 : ℝ), 0)) uvCLM h0
  have hflat_neg : ContDiff.IsFlatAt (fun p : ℝ × ℝ ↦ -h_flat (toLp 2 ![p.2, p.1])) (0, 0) := by
    have h0 : ContDiff.IsFlatAt h_flat (uvCLM (0, 0)) := by
      simpa [uvCLM_apply, toLp_zero_zero] using hh_flat
    have hcomp := MalgrangeDivision.isFlatAt_comp_clm (x₀ := ((0 : ℝ), 0)) uvCLM h0
    have hmul := MalgrangeDivision.isFlatAt_mul_left (contDiffAt_const (c := (-1 : ℝ))) hcomp
    simpa [uvCLM_apply] using hmul
  -- Step 2: Model, homotopy `H`, and shared Malgrange divisor `F_t = F₀ + (1 - t) * ∂_v h_flat`.
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let h_model : ℝ² → ℝ := fun q ↦ q 1 ^ 3 + s * q 0 ^ 2 * q 1
  let Δ : ℝ² → ℝ := fun q ↦ h_model q - h q
  let h_t : ℝ → ℝ² → ℝ := fun t q ↦ (1 - t) * h q + t * h_model q
  let H : ℝ → ℝ² → ℝ² := fun t q ↦ toLp 2 ![q 0, h_t t q]
  let f₀_Δ : ℝ × (ℝ × ℝ) → ℝ := fun z ↦
    h_model (toLp 2 ![z.2.2, z.1]) - h₀ (toLp 2 ![z.2.2, z.1])
  let f₀_1 : ℝ × (ℝ × ℝ) → ℝ := fun z ↦
    (1 - z.2.1) * partialU h₀ (toLp 2 ![z.2.2, z.1]) + z.2.1 * (2 * s * z.2.2 * z.1)
  let g₁ : ℝ × (ℝ × ℝ) → ℝ := fun z ↦
    f₀_1 z + (1 - z.2.1) * partialU h_flat (toLp 2 ![z.2.2, z.1])
  let F₀ : ℝ × (ℝ × ℝ) → ℝ := fun z ↦
    (1 - z.2.1) * partialV h₀ (toLp 2 ![z.2.2, z.1]) + z.2.1 * (3 * z.1 ^ 2 + s * z.2.2 ^ 2)
  let F_t : ℝ × (ℝ × ℝ) → ℝ := fun z ↦
    F₀ z + (1 - z.2.1) * partialV h_flat (toLp 2 ![z.2.2, z.1])
  have h_model_cd : ContDiff ℝ ∞ h_model :=
    (P1.contDiff.pow 3).add ((contDiff_const.mul (P0.contDiff.pow 2)).mul P1.contDiff)
  have h_uv_cd : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) ↦ (toLp 2 ![z.2.2, z.1] : ℝ²)) := by
    have heq : (fun z : ℝ × (ℝ × ℝ) ↦ (toLp 2 ![z.2.2, z.1] : ℝ²)) =
        fun z ↦ uvCLM (z.1, z.2.2) := by funext z; rw [uvCLM_apply]
    rw [heq]
    exact uvCLM.contDiff.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  have hf₀Δ_cd : ContDiff ℝ ∞ f₀_Δ :=
    (h_model_cd.comp h_uv_cd).sub (hh₀_cd.comp h_uv_cd)
  have hf₀1_cd : ContDiff ℝ ∞ f₀_1 := by
    have hpu_h₀ : ContDiff ℝ ∞ (partialU h₀) :=
      (hh₀_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact ((contDiff_const.sub (contDiff_fst.comp contDiff_snd)).mul (hpu_h₀.comp h_uv_cd)).add
      ((contDiff_fst.comp contDiff_snd).mul
        ((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).mul contDiff_fst))
  have hF₀_cd : ContDiff ℝ ∞ F₀ := by
    have hpv_h₀ : ContDiff ℝ ∞ (partialV h₀) :=
      (hh₀_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have h3 : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) ↦ 3 * z.1 ^ 2 + s * z.2.2 ^ 2) :=
      (contDiff_const.mul (contDiff_fst.pow 2)).add
        (contDiff_const.mul ((contDiff_snd.comp contDiff_snd).pow 2))
    exact ((contDiff_const.sub (contDiff_fst.comp contDiff_snd)).mul
      (hpv_h₀.comp h_uv_cd)).add ((contDiff_fst.comp contDiff_snd).mul h3)
  have h_h0_flat_pv : ∀ᶠ q in 𝓝 (0 : ℝ²), partialV h₀ q + partialV h_flat q = partialV h q := by
    filter_upwards [eventually_differentiableAt hh] with q hhq
    have hh₀q := (hh₀_cd.differentiable (by simp)) q
    change partialV h₀ q + partialV (fun r ↦ h r - h₀ r) q = partialV h q
    rw [partialV_sub hhq hh₀q]; ring
  have h_h0_flat_pu : ∀ᶠ q in 𝓝 (0 : ℝ²), partialU h₀ q + partialU h_flat q = partialU h q := by
    filter_upwards [eventually_differentiableAt hh] with q hhq
    have hh₀q := (hh₀_cd.differentiable (by simp)) q
    change partialU h₀ q + partialU (fun r ↦ h r - h₀ r) q = partialU h q
    rw [partialU_sub hhq hh₀q]; ring
  have hFt_eq_h : ∀ t : ℝ, (fun p : ℝ × ℝ ↦ F_t (p.1, (t, p.2))) =ᶠ[𝓝 (0, 0)]
      fun p : ℝ × ℝ ↦ (1 - t) * partialV h (toLp 2 ![p.2, p.1]) +
        t * (3 * p.1 ^ 2 + s * p.2 ^ 2) := by
    intro t
    have hev := (uvCLM.continuous.continuousAt (x := (0, 0))).tendsto.eventually
      (by simpa [uvCLM_apply, toLp_zero_zero] using h_h0_flat_pv)
    filter_upwards [hev] with p hp
    simp only [uvCLM_apply] at hp
    change F₀ (p.1, (t, p.2)) + (1 - t) * partialV h_flat (toLp 2 ![p.2, p.1]) = _
    dsimp only [F₀]
    linear_combination (1 - t) * hp
  have hg₁_eq_h : ∀ t : ℝ, (fun p : ℝ × ℝ ↦ g₁ (p.1, (t, p.2))) =ᶠ[𝓝 (0, 0)]
      fun p : ℝ × ℝ ↦ (1 - t) * partialU h (toLp 2 ![p.2, p.1]) +
        t * (2 * s * p.2 * p.1) := by
    intro t
    have hev := (uvCLM.continuous.continuousAt (x := (0, 0))).tendsto.eventually
      (by simpa [uvCLM_apply, toLp_zero_zero] using h_h0_flat_pu)
    filter_upwards [hev] with p hp
    simp only [uvCLM_apply] at hp
    change f₀_1 (p.1, (t, p.2)) + (1 - t) * partialU h_flat (toLp 2 ![p.2, p.1]) = _
    dsimp only [f₀_1]
    linear_combination (1 - t) * hp
  have hh0 : h 0 = 0 := by simpa [toLp_zero_zero] using hh_axis 0
  have hh_u0 : partialU h 0 = 0 := by
    rw [partialU_eq_deriv (hh.differentiableAt (by simp))]
    have hconst : (fun u : ℝ ↦ h (toLp 2 ![u, (0 : ℝ²) 1])) = fun _ ↦ 0 := funext fun u ↦ by
      simpa using hh_axis u
    rw [hconst]; simp
  have hh_v_cd : ContDiffAt ℝ ∞ (partialV h) 0 := hh.partialV (m := ∞) (by simp)
  have hh_u_cd : ContDiffAt ℝ ∞ (partialU h) 0 := hh.partialU (m := ∞) (by simp)
  have hΔ_vert : ∀ i : ℕ, i < 4 → iteratedDeriv i (fun v ↦ Δ (toLp 2 ![0, v])) 0 = 0 := by
    intro i hi
    have heq : (fun v : ℝ ↦ Δ (toLp 2 ![0, v])) = fun v ↦ v ^ 3 - h (toLp 2 ![0, v]) := by
      funext v; simp [Δ, h_model]
    have hv3_cd : ContDiffAt ℝ ∞ (fun v : ℝ ↦ v ^ 3) 0 := contDiffAt_id.pow 3
    have hh0' : ContDiffAt ℝ ∞ h (toLp 2 ![0, 0]) := by simpa [toLp_zero_zero] using hh
    have hh_slice_cd : ContDiffAt ℝ ∞ (fun v : ℝ ↦ h (toLp 2 ![0, v])) 0 :=
      hh0'.comp (f := fun v : ℝ ↦ (toLp 2 ![0, v] : ℝ²)) 0
        (vertSlice_contDiff (u := 0)).contDiffAt
    rw [heq, iteratedDeriv_fun_sub (hv3_cd.of_le (by simp)) (hh_slice_cd.of_le (by simp)),
      iteratedDeriv_pow 3 i, iteratedDeriv_vertSlice hh i]
    have h3it : (partialV^[3] h) 0 = 6 := hh_vvv
    interval_cases i
    · simp [hh0]
    · simp [hh_v]
    · simp [hh_vv]
    · simp [h3it]
  have hF_vert : ∀ t : ℝ,
      iteratedDeriv 0 (fun v ↦ F_t (v, (t, 0))) 0 = 0 ∧
      iteratedDeriv 1 (fun v ↦ F_t (v, (t, 0))) 0 = 0 ∧
      iteratedDeriv 2 (fun v ↦ F_t (v, (t, 0))) 0 = 6 := by
    intro t
    have hev : (fun v : ℝ ↦ F_t (v, (t, 0))) =ᶠ[𝓝 (0 : ℝ)]
        fun v : ℝ ↦ (1 - t) * partialV h (toLp 2 ![0, v]) + t * (3 * v ^ 2) := by
      have ht := (continuousAt_id.prodMk (continuousAt_const (y := (0 : ℝ)))).tendsto.eventually
        (hFt_eq_h t)
      filter_upwards [ht] with v hv
      simpa using hv
    have hpv0 : ContDiffAt ℝ ∞ (partialV h) (toLp 2 ![0, 0]) := by
      simpa [toLp_zero_zero] using hh_v_cd
    have hcd_left : ContDiffAt ℝ ∞ (fun v : ℝ ↦ (1 - t) * partialV h (toLp 2 ![0, v])) 0 :=
      contDiffAt_const.mul (hpv0.comp (f := fun v : ℝ ↦ (toLp 2 ![0, v] : ℝ²)) 0
        (vertSlice_contDiff (u := 0)).contDiffAt)
    have hcd_right : ContDiffAt ℝ ∞ (fun v : ℝ ↦ t * (3 * v ^ 2)) 0 :=
      contDiffAt_const.mul (contDiffAt_const.mul (contDiffAt_id.pow 2))
    have hid (i : ℕ) : iteratedDeriv i (fun v ↦ F_t (v, (t, 0))) 0 =
        (1 - t) * (partialV^[i + 1] h) 0 +
          t * (3 * ((Nat.descFactorial 2 i : ℝ) * (0 : ℝ) ^ (2 - i))) := by
      rw [hev.iteratedDeriv_eq,
        iteratedDeriv_fun_add (hcd_left.of_le (by simp)) (hcd_right.of_le (by simp)),
        iteratedDeriv_const_mul_field (1 - t),
        iteratedDeriv_const_mul_field t,
        iteratedDeriv_const_mul_field 3,
        iteratedDeriv_pow 2 i,
        iteratedDeriv_vertSlice hh_v_cd i, Function.iterate_succ_apply]
    refine ⟨?_, ?_, ?_⟩
    · simp [hid 0, hh_v]
    · simp [hid 1, hh_vv]
    · have h2 := hid 2
      have h3it : (partialV^[3] h) 0 = 6 := hh_vvv
      simp only [Nat.descFactorial_self, Nat.factorial_two, Nat.cast_ofNat,
        Nat.reduceAdd, h3it] at h2
      rw [h2]; ring
  have hF₀_vert : ∀ t : ℝ, ∀ i : ℕ,
      iteratedDeriv i (fun v ↦ F₀ (v, (t, 0))) 0 =
        iteratedDeriv i (fun v ↦ F_t (v, (t, 0))) 0 := by
    intro t i
    have heq : (fun v ↦ F₀ (v, (t, 0))) =
        fun v ↦ F_t (v, (t, 0)) - (1 - t) * partialV h_flat (toLp 2 ![0, v]) := by
      funext v; dsimp only [F_t]; ring
    have hpv0 : ContDiffAt ℝ ∞ (partialV h) (toLp 2 ![0, 0]) := by
      simpa [toLp_zero_zero] using hh_v_cd
    have hFt_vert_cd : ContDiffAt ℝ ∞ (fun v ↦ F_t (v, (t, 0))) 0 := by
      have ht := (continuousAt_id.prodMk (continuousAt_const (y := (0 : ℝ)))).tendsto.eventually
        (hFt_eq_h t)
      have hcd1 : ContDiffAt ℝ ∞ (fun v : ℝ ↦
          (1 - t) * partialV h (toLp 2 ![0, v]) + t * (3 * v ^ 2)) 0 :=
        (contDiffAt_const.mul (hpv0.comp (f := fun v : ℝ ↦ (toLp 2 ![0, v] : ℝ²)) 0
          (vertSlice_contDiff (u := 0)).contDiffAt)).add
          (contDiffAt_const.mul (contDiffAt_const.mul (contDiffAt_id.pow 2)))
      exact hcd1.congr_of_eventuallyEq (ht.mono fun v hv ↦ by simpa using hv)
    have hpvf0 : ContDiffAt ℝ ∞ (partialV h_flat) (toLp 2 ![0, 0]) := by
      simpa [toLp_zero_zero] using hpv_flat.contDiffAt
    have hfl_vert_cd : ContDiffAt ℝ ∞ (fun v ↦ (1 - t) * partialV h_flat (toLp 2 ![0, v])) 0 :=
      contDiffAt_const.mul (hpvf0.comp (f := fun v : ℝ ↦ (toLp 2 ![0, v] : ℝ²)) 0
        (vertSlice_contDiff (u := 0)).contDiffAt)
    rw [heq, iteratedDeriv_fun_sub (hFt_vert_cd.of_le (by simp)) (hfl_vert_cd.of_le (by simp)),
      iteratedDeriv_const_mul_field (1 - t), iteratedDeriv_vertSlice_flat hpv_flat i,
      mul_zero, sub_zero]
  -- Step 3: Divide `Δ` and `g₁` by `F_t` at order `k = 2`.
  have hF₀_van : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i < 2,
      iteratedDeriv i (fun v ↦ F₀ (v, (t, 0))) 0 = 0 := fun t _ i hi ↦ by
    rw [hF₀_vert t i]
    interval_cases i
    · exact (hF_vert t).1
    · exact (hF_vert t).2.1
  have hF₀_nz : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      iteratedDeriv 2 (fun v ↦ F₀ (v, (t, 0))) 0 ≠ 0 := fun t _ ↦ by
    rw [hF₀_vert t 2, (hF_vert t).2.2]; norm_num
  have hDiv_Δ := MalgrangeDivision.malgrange_division_compact_add_flat (P := ℝ) (E := ℝ)
    2 1 1 isCompact_Icc isOpen_univ (Set.subset_univ _) isOpen_univ (Set.subset_univ _)
    (α := fun (_ : Fin 1) (_ : ℝ) ↦ (1 : ℝ))
    (β := fun (_ : Fin 1) (t : ℝ) ↦ 1 - t)
    hf₀Δ_cd.contDiffOn hF₀_cd.contDiffOn
    (fun _ ↦ contDiffOn_const) (fun _ ↦ hflat_neg)
    (fun _ ↦ (contDiff_const.sub contDiff_id).contDiffOn) (fun _ ↦ hflat_v)
    hF₀_van hF₀_nz
  obtain ⟨Q_Δ, r_Δ, V_Δ, δ_Δ, _, hK_VΔ, hδΔ_pos, hQΔ_cd, hrΔ_cd, hdivΔ⟩ := hDiv_Δ
  have hDiv_1 := MalgrangeDivision.malgrange_division_compact_add_flat (P := ℝ) (E := ℝ)
    2 1 1 isCompact_Icc isOpen_univ (Set.subset_univ _) isOpen_univ (Set.subset_univ _)
    (α := fun (_ : Fin 1) (t : ℝ) ↦ 1 - t)
    (β := fun (_ : Fin 1) (t : ℝ) ↦ 1 - t)
    hf₀1_cd.contDiffOn hF₀_cd.contDiffOn
    (fun _ ↦ (contDiff_const.sub contDiff_id).contDiffOn) (fun _ ↦ hflat_u)
    (fun _ ↦ (contDiff_const.sub contDiff_id).contDiffOn) (fun _ ↦ hflat_v)
    hF₀_van hF₀_nz
  obtain ⟨Q₁, r₁, V₁, δ₁, _, hK_V1, hδ1_pos, hQ1_cd, hr1_cd, hdiv1⟩ := hDiv_1
  -- Step 4: Extract Taylor jets of `r_Δ`, `Q_Δ`, `r₁` along `u = 0` for `t ∈ [0, 1]`.
  have hFt_slice_cd : ∀ t : ℝ, ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ F_t (p.1, (t, p.2))) (0, 0) := by
    intro t
    have hc1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ partialV h (toLp 2 ![p.2, p.1])) (0, 0) := by
      have hpv0 : ContDiffAt ℝ ∞ (partialV h) (uvCLM (0, 0)) := by
        simpa [uvCLM_apply, toLp_zero_zero] using hh_v_cd
      exact (hpv0.comp (0, 0) uvCLM.contDiff.contDiffAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦ by simp [uvCLM_apply])
    have hc : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦
        (1 - t) * partialV h (toLp 2 ![p.2, p.1]) + t * (3 * p.1 ^ 2 + s * p.2 ^ 2)) (0, 0) :=
      (contDiffAt_const.mul hc1).add (contDiffAt_const.mul
        ((contDiffAt_const.mul (contDiffAt_fst.pow 2)).add
          (contDiffAt_const.mul (contDiffAt_snd.pow 2))))
    exact hc.congr_of_eventuallyEq (hFt_eq_h t)
  have hFt_vert_cd : ∀ t : ℝ, ContDiffAt ℝ ∞ (fun v : ℝ ↦ F_t (v, (t, 0))) 0 := fun t ↦
    (hFt_slice_cd t).comp (f := fun v : ℝ ↦ (v, (0 : ℝ))) 0
      (contDiffAt_id.prodMk contDiffAt_const)
  have hF_van_lt2 : ∀ t : ℝ, ∀ i < 2, iteratedDeriv i (fun v ↦ F_t (v, (t, 0))) 0 = 0 :=
    fun t i hi ↦ by
      interval_cases i
      · exact (hF_vert t).1
      · exact (hF_vert t).2.1
  have hdivΔ_nhds : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      Δ (toLp 2 ![p.2, p.1]) = F_t (p.1, (t, p.2)) * Q_Δ (p.1, (t, p.2)) +
        ∑ j : Fin 2, r_Δ j (t, p.2) * p.1 ^ (j : ℕ) := fun t ht ↦ by
    have hm : (Metric.ball (0 : ℝ) δ_Δ ×ˢ Metric.ball (0 : ℝ) δ_Δ) ∈ 𝓝 ((0 : ℝ), 0) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Metric.ball_mem_nhds 0 hδΔ_pos) (Metric.ball_mem_nhds 0 hδΔ_pos)
    filter_upwards [hm] with p hp
    have h := hdivΔ p.1 hp.1 t (hK_VΔ ht) p.2 hp.2
    simp only [Fin.sum_univ_one, one_mul] at h
    have hlhs : f₀_Δ (p.1, (t, p.2)) + -h_flat (toLp 2 ![p.2, p.1]) = Δ (toLp 2 ![p.2, p.1]) := by
      dsimp only [f₀_Δ, h_flat, Δ]; ring
    simpa [hlhs, F_t] using h
  have hdiv1_nhds : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      g₁ (p.1, (t, p.2)) = F_t (p.1, (t, p.2)) * Q₁ (p.1, (t, p.2)) +
        ∑ j : Fin 2, r₁ j (t, p.2) * p.1 ^ (j : ℕ) := fun t ht ↦ by
    have hm : (Metric.ball (0 : ℝ) δ₁ ×ˢ Metric.ball (0 : ℝ) δ₁) ∈ 𝓝 ((0 : ℝ), 0) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Metric.ball_mem_nhds 0 hδ1_pos) (Metric.ball_mem_nhds 0 hδ1_pos)
    filter_upwards [hm] with p hp
    have h := hdiv1 p.1 hp.1 t (hK_V1 ht) p.2 hp.2
    simp only [Fin.sum_univ_one] at h
    simpa [g₁, F_t] using h
  have hdivΔ_vert : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ v : ℝ in 𝓝 0,
      Δ (toLp 2 ![0, v]) = F_t (v, (t, 0)) * Q_Δ (v, (t, 0)) +
        ∑ j : Fin 2, r_Δ j (t, 0) * v ^ (j : ℕ) := fun t ht ↦
    (continuousAt_id.prodMk (continuousAt_const (y := (0 : ℝ)))).tendsto.eventually
      (hdivΔ_nhds t ht)
  have hdiv1_vert : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ v : ℝ in 𝓝 0,
      g₁ (v, (t, 0)) = F_t (v, (t, 0)) * Q₁ (v, (t, 0)) +
        ∑ j : Fin 2, r₁ j (t, 0) * v ^ (j : ℕ) := fun t ht ↦
    (continuousAt_id.prodMk (continuousAt_const (y := (0 : ℝ)))).tendsto.eventually
      (hdiv1_nhds t ht)
  have hrΔ_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j : Fin 2, r_Δ j (t, 0) = 0 := fun t ht j ↦ by
    have hrem := MalgrangeDivision.malgrange_remainder_eq_taylor (k := 2)
      ((hFt_vert_cd t).of_le (by simp))
      ((contDiffAt_vert_param (hQΔ_cd t ht)).of_le (by simp))
      (hF_van_lt2 t) (hdivΔ_vert t ht) j
    rw [hΔ_vert j (j.isLt.trans (by norm_num)), mul_zero] at hrem
    exact hrem
  have hQΔ_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, Q_Δ (0, (t, 0)) = 0 := fun t ht ↦ by
    have hq := MalgrangeDivision.malgrange_quotient_value_eq (k := 2)
      ((hFt_vert_cd t).of_le (by simp))
      ((contDiffAt_vert_param (hQΔ_cd t ht)).of_le (by simp))
      (hF_van_lt2 t) (hdivΔ_vert t ht)
    rw [hΔ_vert 2 (by norm_num), (hF_vert t).2.2] at hq
    linarith
  have hQΔ_deriv_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      deriv (fun v ↦ Q_Δ (v, (t, 0))) 0 = 0 := fun t ht ↦ by
    have hq := MalgrangeDivision.malgrange_quotient_iteratedDeriv_eq (k := 2) (n := 3)
      (by norm_num) ((hFt_vert_cd t).of_le (by simp))
      ((contDiffAt_vert_param (hQΔ_cd t ht)).of_le (by simp))
      (hF_van_lt2 t) (hdivΔ_vert t ht)
    rw [hΔ_vert 3 (by norm_num), Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_self,
      Finset.sum_singleton, Nat.sub_self, iteratedDeriv_zero, hQΔ_zero t ht, mul_zero, add_zero,
      iteratedDeriv_one, (hF_vert t).2.2] at hq
    norm_num at hq
    linarith
  have hFt_param_jet : ∀ t : ℝ,
      fderiv ℝ (fun u ↦ F_t (0, (t, u))) 0 1 = 0 ∧
      deriv (fun v ↦ fderiv ℝ (fun u ↦ F_t (v, (t, u))) 0 1) 0 = 0 := fun t ↦ by
    have hjet := deriv_fderiv_linear_poly_combo hh_v_cd (1 - t) t 3 s 0 0 0
      (G := fun p : ℝ × ℝ ↦ F_t (p.1, (t, p.2))) (by simpa [mul_assoc] using hFt_eq_h t)
    have hpvu : partialV (partialU (partialV h)) 0 = 0 := by
      rw [← partialU_partialV_eq_partialV_partialU (hh_v_cd.of_le (by simp))]
      exact hh_uvv
    refine ⟨?_, ?_⟩
    · rw [hjet.1, hh_uv, mul_zero]
    · rw [hjet.2, hpvu, mul_zero, mul_zero, add_zero]
  have hrΔ1_deriv_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv (fun u ↦ r_Δ 1 (t, u)) 0 = 0 :=
    fun t ht ↦ by
      have hF0 : F_t (0, (t, 0)) = 0 := by simpa [iteratedDeriv_zero] using (hF_vert t).1
      have hFv0 : deriv (fun v ↦ F_t (v, (t, 0))) 0 = 0 := by
        simpa [iteratedDeriv_one] using (hF_vert t).2.1
      have hparam := remainder_one_deriv_zero_of_division
        (hFt_slice_cd t) (contDiffAt_slice_param (hQΔ_cd t ht))
        (fun j ↦ contDiffAt_rem_slice (hrΔ_cd j t ht))
        (hdivΔ_nhds t ht) hF0 hFv0
      have hΔ_jet := deriv_fderiv_linear_poly_combo hh (-1) 1 0 0 0 1 s
        (G := fun p : ℝ × ℝ ↦ Δ (toLp 2 ![p.2, p.1]))
        (Filter.Eventually.of_forall fun p ↦ by simp [Δ, h_model]; ring)
      have hpvu : partialV (partialU h) 0 = 0 := by
        rw [← partialU_partialV_eq_partialV_partialU (hh.of_le (by simp))]
        exact hh_uv
      rw [hΔ_jet.2, hpvu, hQΔ_zero t ht, hQΔ_deriv_zero t ht] at hparam
      linarith
  have hr1_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j : Fin 2, r₁ j (t, 0) = 0 := fun t ht j ↦ by
    have hrem := MalgrangeDivision.malgrange_remainder_eq_taylor (k := 2)
      ((hFt_vert_cd t).of_le (by simp))
      ((contDiffAt_vert_param (hQ1_cd t ht)).of_le (by simp))
      (hF_van_lt2 t) (hdiv1_vert t ht) j
    have hev : (fun v : ℝ ↦ g₁ (v, (t, 0))) =ᶠ[𝓝 (0 : ℝ)]
        fun v : ℝ ↦ (1 - t) * partialU h (toLp 2 ![0, v]) := by
      have h0 := (continuousAt_id.prodMk (continuousAt_const (y := (0 : ℝ)))).tendsto.eventually
        (hg₁_eq_h t)
      filter_upwards [h0] with v hv
      simpa using hv
    have h0 : iteratedDeriv 0 (fun v ↦ g₁ (v, (t, 0))) 0 = 0 := by
      rw [iteratedDeriv_zero, hev.eq_of_nhds, toLp_zero_zero, hh_u0, mul_zero]
    have h1 : iteratedDeriv 1 (fun v ↦ g₁ (v, (t, 0))) 0 = 0 := by
      rw [iteratedDeriv_one, hev.deriv_eq]
      have hpu0 : ContDiffAt ℝ ∞ (partialU h) (toLp 2 ![0, 0]) := by
        simpa [toLp_zero_zero] using hh_u_cd
      have hpu_v_d : DifferentiableAt ℝ (fun v : ℝ ↦ partialU h (toLp 2 ![0, v])) 0 :=
        (hpu0.comp (f := fun v : ℝ ↦ (toLp 2 ![0, v] : ℝ²)) 0
          (vertSlice_contDiff (u := 0)).contDiffAt).differentiableAt (by simp)
      have hpvu : deriv (fun v : ℝ ↦ partialU h (toLp 2 ![0, v])) 0 = 0 := by
        rw [show deriv (fun v ↦ partialU h (toLp 2 ![0, v])) 0 = partialV (partialU h) 0 from by
          simpa using (partialV_eq_deriv (hh_u_cd.differentiableAt (by simp))).symm,
          ← partialU_partialV_eq_partialV_partialU (hh.of_le (by simp))]
        exact hh_uv
      rw [deriv_const_mul (1 - t) hpu_v_d, hpvu, mul_zero]
    fin_cases j
    · rw [h0, mul_zero] at hrem; exact hrem
    · rw [h1, mul_zero] at hrem; exact hrem
  have hr11_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv (fun u ↦ r₁ 1 (t, u)) 0 = 2 * s :=
    fun t ht ↦ by
      have hF0 : F_t (0, (t, 0)) = 0 := by simpa [iteratedDeriv_zero] using (hF_vert t).1
      have hFv0 : deriv (fun v ↦ F_t (v, (t, 0))) 0 = 0 := by
        simpa [iteratedDeriv_one] using (hF_vert t).2.1
      have hparam := remainder_one_deriv_zero_of_division
        (hFt_slice_cd t) (contDiffAt_slice_param (hQ1_cd t ht))
        (fun j ↦ contDiffAt_rem_slice (hr1_cd j t ht))
        (hdiv1_nhds t ht) hF0 hFv0
      have hg1_jet := deriv_fderiv_linear_poly_combo hh_u_cd (1 - t) t 0 0 (2 * s) 0 0
        (G := fun p : ℝ × ℝ ↦ g₁ (p.1, (t, p.2)))
        (by
          filter_upwards [hg₁_eq_h t] with p hp
          rw [hp]; ring)
      have hpuu : partialV (partialU (partialU h)) 0 = 2 * s := by
        rw [← partialU_partialU_partialV_eq (hh.of_le (by simp))]
        exact hh_uuv
      rw [(hFt_param_jet t).1, (hFt_param_jet t).2, zero_mul, zero_mul, add_zero, zero_add,
        hg1_jet.2, hpuu] at hparam
      linarith
  -- Step 5: Hadamard factorization on `r_Δ 1` and `r₁ 1`.
  obtain ⟨B, U_B, δ_B, _, hK_UB, hδB_pos, hB_cd, hB_eq, hB0⟩ :=
    MalgrangeDivision.hadamard_factor_compact isCompact_Icc (hrΔ_cd 1)
  obtain ⟨A, U_A, δ_A, _, hK_UA, hδA_pos, hA_cd, hA_eq, hA0⟩ :=
    MalgrangeDivision.hadamard_factor_compact isCompact_Icc (hr1_cd 1)
  have hB_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, B (t, 0) = 0 := fun t ht ↦ by
    rw [hB0 t (hK_UB ht), fderiv_rem_snd_eq_deriv (hrΔ_cd 1 t ht), hrΔ1_deriv_zero t ht]
  have hA_val : ∀ t ∈ Set.Icc (0 : ℝ) 1, A (t, 0) = 2 * s := fun t ht ↦ by
    rw [hA0 t (hK_UA ht), fderiv_rem_snd_eq_deriv (hr1_cd 1 t ht), hr11_deriv t ht]
  have hA_ne_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, A (t, 0) ≠ 0 := fun t ht ↦ by
    rw [hA_val t ht]; exact hs_ne
  obtain ⟨δ₂, hδ2_pos, hA_unif_ne⟩ := exists_uniform_ne_zero_Icc hA_cd hA_ne_zero
  -- Step 6: Moser vector fields `X`, `Y` and `moser_homotopy_conjugacy`.
  let X₁ : ℝ → ℝ² → ℝ := fun t q ↦ -B (t, q 0) / A (t, q 0)
  let X₂ : ℝ → ℝ² → ℝ := fun t q ↦ -(Q_Δ (q 1, (t, q 0)) + X₁ t q * Q₁ (q 1, (t, q 0)))
  let X : ℝ → ℝ² → ℝ² := fun t q ↦ toLp 2 ![X₁ t q, X₂ t q]
  let Y₁ : ℝ → ℝ² → ℝ := fun t y ↦ -B (t, y 0) / A (t, y 0)
  let Y₂ : ℝ → ℝ² → ℝ := fun t y ↦ r_Δ 0 (t, y 0) + Y₁ t y * r₁ 0 (t, y 0)
  let Y : ℝ → ℝ² → ℝ² := fun t y ↦ toLp 2 ![Y₁ t y, Y₂ t y]
  have hp_tu_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ² ↦ (p.1, p.2 0)) :=
    contDiff_fst.prodMk (P0.contDiff.comp contDiff_snd)
  have hp_vtu_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ² ↦ (p.2 1, (p.1, p.2 0))) :=
    (P1.contDiff.comp contDiff_snd).prodMk hp_tu_cd
  have hH_cd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ² ↦ H p.1 p.2) (t, 0) := fun t _ ↦ by
    have h0_cd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ² ↦ p.2 0) (t, 0) :=
      (P0.contDiff.comp contDiff_snd).contDiffAt
    have hh_p : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ² ↦ h p.2) (t, 0) :=
      hh.comp (t, 0) contDiffAt_snd
    have hm_p : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ² ↦ h_model p.2) (t, 0) :=
      (h_model_cd.comp contDiff_snd).contDiffAt
    have hht_cd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ² ↦ h_t p.1 p.2) (t, 0) :=
      ((contDiffAt_const.sub contDiffAt_fst).mul hh_p).add (contDiffAt_fst.mul hm_p)
    exact contDiffAt_vec2 h0_cd hht_cd
  have hX₁_cd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ² ↦ X₁ p.1 p.2) (t, 0) := fun t ht ↦ by
    have hBp : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ² ↦ B (p.1, p.2 0)) (t, 0) :=
      (hB_cd t ht).comp (f := fun p : ℝ × ℝ² ↦ (p.1, p.2 0)) (t, 0) hp_tu_cd.contDiffAt
    have hAp : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ² ↦ A (p.1, p.2 0)) (t, 0) :=
      (hA_cd t ht).comp (f := fun p : ℝ × ℝ² ↦ (p.1, p.2 0)) (t, 0) hp_tu_cd.contDiffAt
    exact hBp.neg.div hAp (hA_ne_zero t ht)
  have hX_cd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ² ↦ X p.1 p.2) (t, 0) := fun t ht ↦ by
    have hQΔp : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ² ↦ Q_Δ (p.2 1, (p.1, p.2 0))) (t, 0) :=
      (hQΔ_cd t ht).comp (f := fun p : ℝ × ℝ² ↦ (p.2 1, (p.1, p.2 0))) (t, 0)
        hp_vtu_cd.contDiffAt
    have hQ1p : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ² ↦ Q₁ (p.2 1, (p.1, p.2 0))) (t, 0) :=
      (hQ1_cd t ht).comp (f := fun p : ℝ × ℝ² ↦ (p.2 1, (p.1, p.2 0))) (t, 0)
        hp_vtu_cd.contDiffAt
    have hX₂p : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ² ↦ X₂ p.1 p.2) (t, 0) :=
      (hQΔp.add ((hX₁_cd t ht).mul hQ1p)).neg
    exact contDiffAt_vec2 (hX₁_cd t ht) hX₂p
  have hY_cd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ² ↦ Y p.1 p.2) (t, 0) := fun t ht ↦ by
    have hrΔ0p : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ² ↦ r_Δ 0 (p.1, p.2 0)) (t, 0) :=
      (hrΔ_cd 0 t ht).comp (f := fun p : ℝ × ℝ² ↦ (p.1, p.2 0)) (t, 0) hp_tu_cd.contDiffAt
    have hr10p : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ² ↦ r₁ 0 (p.1, p.2 0)) (t, 0) :=
      (hr1_cd 0 t ht).comp (f := fun p : ℝ × ℝ² ↦ (p.1, p.2 0)) (t, 0) hp_tu_cd.contDiffAt
    have hY₂p : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ² ↦ Y₂ p.1 p.2) (t, 0) :=
      hrΔ0p.add ((hX₁_cd t ht).mul hr10p)
    exact contDiffAt_vec2 (hX₁_cd t ht) hY₂p
  have hH₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, H t 0 = 0 := fun t _ ↦ by
    ext i; fin_cases i <;> simp [H, h_t, h_model, hh0]
  have hX₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, X t 0 = 0 := fun t ht ↦ by
    ext i; fin_cases i <;> simp [X, X₁, X₂, hB_zero t ht, hQΔ_zero t ht]
  have hY₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, Y t 0 = 0 := fun t ht ↦ by
    ext i; fin_cases i <;> simp [Y, Y₁, Y₂, hB_zero t ht, hrΔ_zero t ht 0]
  have hEq : ∃ U ∈ 𝓝 (0 : ℝ²), ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ U,
      HasDerivAt (fun τ ↦ H τ q) (Y t (H t q) - fderiv ℝ (H t) q (X t q)) t := by
    let δ : ℝ := min δ_Δ (min δ₁ (min δ_B (min δ_A δ₂)))
    have hδ_pos : 0 < δ :=
      lt_min hδΔ_pos (lt_min hδ1_pos (lt_min hδB_pos (lt_min hδA_pos hδ2_pos)))
    refine ⟨{q : ℝ² | DifferentiableAt ℝ h q ∧
        partialV h₀ q + partialV h_flat q = partialV h q ∧
        partialU h₀ q + partialU h_flat q = partialU h q} ∩ Metric.ball (0 : ℝ²) δ,
      Filter.inter_mem (eventually_differentiableAt hh |>.and
        (h_h0_flat_pv.and h_h0_flat_pu)) (Metric.ball_mem_nhds 0 hδ_pos), ?_⟩
    rintro t ht q ⟨⟨hq_diff, hpvq, hpuq⟩, hq_ball⟩
    have hq_norm : ‖q‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hq_ball
    have hq_c : ∀ i : Fin 2, ∀ r : ℝ, δ ≤ r → q i ∈ Metric.ball (0 : ℝ) r := fun i r hr ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      have hle : |q i| ≤ ‖q‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le q i
      exact hle.trans_lt (hq_norm.trans_le hr)
    have hq0_Δ := hq_c 0 δ_Δ (min_le_left _ _)
    have hq1_Δ := hq_c 1 δ_Δ (min_le_left _ _)
    have hq0_1 := hq_c 0 δ₁ ((min_le_right _ _).trans (min_le_left _ _))
    have hq1_1 := hq_c 1 δ₁ ((min_le_right _ _).trans (min_le_left _ _))
    have hq0_B := hq_c 0 δ_B
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hq0_A := hq_c 0 δ_A ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hq0_2 := hq_c 0 δ₂ ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have hA_ne : A (t, q 0) ≠ 0 := hA_unif_ne t ht (q 0) hq0_2
    have hdivΔ_pt : Δ q = F_t (q 1, (t, q 0)) * Q_Δ (q 1, (t, q 0)) +
        r_Δ 0 (t, q 0) + r_Δ 1 (t, q 0) * q 1 := by
      have h := hdivΔ (q 1) hq1_Δ t (hK_VΔ ht) (q 0) hq0_Δ
      simp only [Fin.sum_univ_one, one_mul, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
        pow_zero, pow_one, mul_one, toLp_proj_self] at h
      have hlhs : f₀_Δ (q 1, (t, q 0)) + -h_flat q = Δ q := by
        dsimp only [f₀_Δ, h_flat, Δ]; simp only [toLp_proj_self]; ring
      dsimp only [F_t]; simp only [toLp_proj_self] at h ⊢; linarith [hlhs, h]
    have hdiv1_pt : g₁ (q 1, (t, q 0)) = F_t (q 1, (t, q 0)) * Q₁ (q 1, (t, q 0)) +
        r₁ 0 (t, q 0) + r₁ 1 (t, q 0) * q 1 := by
      have h := hdiv1 (q 1) hq1_1 t (hK_V1 ht) (q 0) hq0_1
      simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
        pow_zero, pow_one, mul_one] at h
      dsimp only [g₁, F_t]; linarith [h]
    have hB_pt : r_Δ 1 (t, q 0) = q 0 * B (t, q 0) := by
      have h := hB_eq t (hK_UB ht) (q 0) hq0_B
      rw [hrΔ_zero t ht 1, sub_zero, smul_eq_mul] at h; exact h
    have hA_pt : r₁ 1 (t, q 0) = q 0 * A (t, q 0) := by
      have h := hA_eq t (hK_UA ht) (q 0) hq0_A
      rw [hr1_zero t ht 1, sub_zero, smul_eq_mul] at h; exact h
    have hm_d : DifferentiableAt ℝ h_model q := h_model_cd.differentiable (by simp) q
    have hht_d : DifferentiableAt ℝ (h_t t) q :=
      ((differentiableAt_const (1 - t)).fun_mul hq_diff).fun_add
        ((differentiableAt_const t).fun_mul hm_d)
    have hm_u : partialU h_model q = 2 * s * q 0 * q 1 := by
      rw [partialU_eq_deriv hm_d]
      have hline : (fun u : ℝ ↦ h_model (toLp 2 ![u, q 1])) =
          fun u ↦ q 1 ^ 3 + s * u ^ 2 * q 1 := by funext u; simp [h_model]
      rw [hline]
      have hd := (hasDerivAt_const (q 0) (q 1 ^ 3)).fun_add
        (((hasDerivAt_pow 2 (q 0)).const_mul s).mul_const (q 1))
      exact hd.deriv.trans (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
    have hm_v : partialV h_model q = 3 * q 1 ^ 2 + s * q 0 ^ 2 := by
      rw [partialV_eq_deriv hm_d]
      have hline : (fun v : ℝ ↦ h_model (toLp 2 ![q 0, v])) =
          fun v ↦ v ^ 3 + s * q 0 ^ 2 * v := by funext v; simp [h_model]
      rw [hline]
      have hd := (hasDerivAt_pow 3 (q 1)).fun_add ((hasDerivAt_id (q 1)).const_mul (s * q 0 ^ 2))
      exact hd.deriv.trans (by simp only [Nat.cast_ofNat, Nat.reduceSub]; ring)
    have hht_u : partialU (h_t t) q = g₁ (q 1, (t, q 0)) := by
      dsimp only [h_t, g₁, f₀_1]
      rw [partialU_add ((differentiableAt_const _).fun_mul hq_diff)
          ((differentiableAt_const _).fun_mul hm_d),
        partialU_mul (differentiableAt_const _) hq_diff,
        partialU_mul (differentiableAt_const _) hm_d,
        partialU_const, partialU_const, zero_mul, zero_mul, zero_add, zero_add, hm_u]
      simp only [toLp_proj_self]
      linear_combination -(1 - t) * hpuq
    have hht_v : partialV (h_t t) q = F_t (q 1, (t, q 0)) := by
      dsimp only [h_t, F_t, F₀]
      rw [partialV_add ((differentiableAt_const _).fun_mul hq_diff)
          ((differentiableAt_const _).fun_mul hm_d),
        partialV_mul (differentiableAt_const _) hq_diff,
        partialV_mul (differentiableAt_const _) hm_d,
        partialV_const, partialV_const, zero_mul, zero_mul, zero_add, zero_add, hm_v]
      simp only [toLp_proj_self]
      linear_combination -(1 - t) * hpvq
    have hHT_u : partialU (H t) q = toLp 2 ![1, g₁ (q 1, (t, q 0))] := by
      change partialU (fun q : ℝ² ↦ (toLp 2 ![P0 q, h_t t q] : ℝ²)) q = _
      rw [partialU_vec2 P0.differentiableAt hht_d, hht_u,
        show partialU P0 q = 1 by rw [partialU_def, P0.fderiv]; simp [P0]]
    have hHT_v : partialV (H t) q = toLp 2 ![0, F_t (q 1, (t, q 0))] := by
      change partialV (fun q : ℝ² ↦ (toLp 2 ![P0 q, h_t t q] : ℝ²)) q = _
      rw [partialV_vec2 P0.differentiableAt hht_d, hht_v,
        show partialV P0 q = 0 by rw [partialV_def, P0.fderiv]; simp [P0]]
    have hRHS_eq : Y t (H t q) - fderiv ℝ (H t) q (X t q) = toLp 2 ![0, Δ q] := by
      rw [fderiv_eq_partialU_add_partialV, hHT_u, hHT_v]
      ext i; fin_cases i
      · simp [Y, Y₁, X, X₁, H]
      · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_one, Y, Y₁, Y₂, X, X₁, X₂, H]
        have hX1A : (-B (t, q 0) / A (t, q 0)) * A (t, q 0) = -B (t, q 0) :=
          div_mul_cancel₀ (-B (t, q 0)) hA_ne
        calc r_Δ 0 (t, q 0) + -B (t, q 0) / A (t, q 0) * r₁ 0 (t, q 0) -
              (-B (t, q 0) / A (t, q 0) * g₁ (q 1, (t, q 0)) +
                -(Q_Δ (q 1, (t, q 0)) + -B (t, q 0) / A (t, q 0) * Q₁ (q 1, (t, q 0))) *
                  F_t (q 1, (t, q 0)))
          _ = r_Δ 0 (t, q 0) + F_t (q 1, (t, q 0)) * Q_Δ (q 1, (t, q 0)) +
                (-B (t, q 0) / A (t, q 0)) *
                  (r₁ 0 (t, q 0) + F_t (q 1, (t, q 0)) * Q₁ (q 1, (t, q 0)) -
                    g₁ (q 1, (t, q 0))) := by ring
          _ = r_Δ 0 (t, q 0) + F_t (q 1, (t, q 0)) * Q_Δ (q 1, (t, q 0)) -
                ((-B (t, q 0) / A (t, q 0)) * (q 0 * A (t, q 0))) * q 1 := by
              rw [hdiv1_pt, hA_pt]; ring
          _ = r_Δ 0 (t, q 0) + F_t (q 1, (t, q 0)) * Q_Δ (q 1, (t, q 0)) +
                q 0 * B (t, q 0) * q 1 := by
              rw [show (-B (t, q 0) / A (t, q 0)) * (q 0 * A (t, q 0)) =
                  q 0 * ((-B (t, q 0) / A (t, q 0)) * A (t, q 0)) by ring, hX1A]
              ring
          _ = Δ q := by rw [← hB_pt, hdivΔ_pt]; ring
    rw [hRHS_eq]
    have hH_eq : (fun τ : ℝ ↦ H τ q) = fun τ ↦
        q 0 • EuclideanSpace.single 0 (1 : ℝ) +
          ((1 - τ) * h q + τ * h_model q) • EuclideanSpace.single 1 (1 : ℝ) := by
      funext τ; ext i; fin_cases i <;> simp [H, h_t]
    have h_deriv_ht : HasDerivAt (fun τ : ℝ ↦ (1 - τ) * h q + τ * h_model q) (Δ q) t := by
      have hd1 : HasDerivAt (fun τ : ℝ ↦ (1 - τ) * h q) (-h q) t := by
        simpa using (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (h q))
      have hd2 : HasDerivAt (fun τ : ℝ ↦ τ * h_model q) (h_model q) t := by
        simpa using (hasDerivAt_id t).mul_const (h_model q)
      simpa [Δ, add_comm, sub_eq_add_neg] using hd1.fun_add hd2
    have hd_H : HasDerivAt (fun τ : ℝ ↦ H τ q)
        (Δ q • EuclideanSpace.single 1 (1 : ℝ)) t := by
      rw [hH_eq]
      exact (h_deriv_ht.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add _
    have hvec : Δ q • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = toLp 2 ![0, Δ q] := by
      ext i; fin_cases i <;> simp
    rwa [hvec] at hd_H
  obtain ⟨φ, Φ, hφs, hφ0, hφc, hφsc, hΦs, hΦ0, hΦc, hΦsc, -, hconj⟩ :=
    ODE.moser_homotopy_conjugacy hH_cd hX_cd hY_cd hH₀ hX₀ hY₀ hEq
  have hH0_eq : H 0 = fun q : ℝ² ↦ (toLp 2 ![q 0, h q] : ℝ²) := by
    funext q; simp [H, h_t]
  have hH1_eq : H 1 = fun q : ℝ² ↦ (toLp 2 ![q 0, q 1 ^ 3 + s * q 0 ^ 2 * q 1] : ℝ²) := by
    funext q; simp [H, h_t, h_model]
  have hf1_0 : (toLp 2 ![(0 : ℝ²) 0, h 0] : ℝ²) = 0 := by ext i; fin_cases i <;> simp [hh0]
  have hf2_0 : (toLp 2 ![(0 : ℝ²) 0,
      (0 : ℝ²) 1 ^ 3 + s * (0 : ℝ²) 0 ^ 2 * (0 : ℝ²) 1] : ℝ²) = 0 := by
    ext i; fin_cases i <;> simp
  refine ⟨φ, Φ, hφs, hφ0, hφc, hφsc, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only; rwa [hf1_0]
  · dsimp only; rwa [hf1_0, hf2_0]
  · dsimp only; rwa [hf1_0]
  · dsimp only; rwa [hf2_0]
  · rw [hH0_eq, hH1_eq] at hconj; exact hconj

/-! ### 3. Public planar lips and beaks recognition theorems -/

/-- **Planar lips recognition (standard Lean axioms)**: every $C^\infty$ planar map germ
`g : ℝ² → ℝ²` at `p` satisfying `SatisfiesPlanarLipsCriterionAt g p` is locally $C^\infty$
$\mathcal{A}$-equivalent at `(p, 0)` to `planarLipsModel` `(u, v) ↦ (u, v^3 + u^2 v)`. -/
theorem isPlanarLipsAt_of_criterion {g : ℝ² → ℝ²} {p : ℝ²}
    (hg : ContDiffAt ℝ ∞ g p) (hl : SatisfiesPlanarLipsCriterionAt g p) :
    IsPlanarLipsAt g p := by
  obtain ⟨h, hhc, hh_axis, hh_v, hh_uv, hh_vv, hh_uvv, hh_vvv, hh_uuv, haeq₀⟩ :=
    isPlanarLips_normalized hg hl
  have haeq₁ := isPlanarLipsOrBeaks_of_normalized 1 (Or.inl rfl) hhc hh_axis hh_v hh_uv hh_vv
    hh_uvv hh_vvv (by norm_num; exact hh_uuv)
  have hmod : (fun q : ℝ² ↦ (toLp 2 ![q 0, q 1 ^ 3 + 1 * q 0 ^ 2 * q 1] : ℝ²)) =
      planarLipsModel := by
    funext q; simp [planarLipsModel_apply]
  rw [isPlanarLipsAt_def, ← hmod]
  exact haeq₀.trans haeq₁

/-- **Planar beaks recognition (standard Lean axioms)**: every $C^\infty$ planar map germ
`g : ℝ² → ℝ²` at `p` satisfying `SatisfiesPlanarBeaksCriterionAt g p` is locally $C^\infty$
$\mathcal{A}$-equivalent at `(p, 0)` to `planarBeaksModel` `(u, v) ↦ (u, v^3 - u^2 v)`. -/
theorem isPlanarBeaksAt_of_criterion {g : ℝ² → ℝ²} {p : ℝ²}
    (hg : ContDiffAt ℝ ∞ g p) (hb : SatisfiesPlanarBeaksCriterionAt g p) :
    IsPlanarBeaksAt g p := by
  obtain ⟨h, hhc, hh_axis, hh_v, hh_uv, hh_vv, hh_uvv, hh_vvv, hh_uuv, haeq₀⟩ :=
    isPlanarBeaks_normalized hg hb
  have haeq₁ := isPlanarLipsOrBeaks_of_normalized (-1) (Or.inr rfl) hhc hh_axis hh_v hh_uv hh_vv
    hh_uvv hh_vvv (by norm_num; exact hh_uuv)
  have hmod : (fun q : ℝ² ↦ (toLp 2 ![q 0, q 1 ^ 3 + (-1) * q 0 ^ 2 * q 1] : ℝ²)) =
      planarBeaksModel := by
    funext q; simp [planarBeaksModel_apply, sub_eq_add_neg]
  rw [isPlanarBeaksAt_def, ← hmod]
  exact haeq₀.trans haeq₁

/-! ### 4. Non-vacuity and sharpness witnesses -/

private lemma perturbed_model_props (s : ℝ) :
    let g : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0, q 1 ^ 3 + s * q 0 ^ 2 * q 1 + q 1 ^ 4]
    let Λ : ℝ² → ℝ := fun q ↦ 3 * q 1 ^ 2 + s * q 0 ^ 2 + 4 * q 1 ^ 3
    let η : ℝ² → ℝ² := fun _ ↦ EuclideanSpace.single 1 (1 : ℝ)
    ContDiff ℝ ∞ g ∧
      IsPlanarCorankOneAt g 0 ∧
      planarJacDet g = Λ ∧
      fderiv ℝ Λ 0 = 0 ∧
      (planarHessian Λ 0).det = 12 * s ∧
      IsPlanarNullFieldAt g Λ η 0 ∧
      iterDirDeriv η 2 Λ 0 = 6 := by
  intro g Λ η
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let h : ℝ² → ℝ := fun q ↦ q 1 ^ 3 + s * q 0 ^ 2 * q 1 + q 1 ^ 4
  have hh_cd : ContDiff ℝ ∞ h :=
    ((P1.contDiff.pow 3).add ((contDiff_const.mul (P0.contDiff.pow 2)).mul P1.contDiff)).add
      (P1.contDiff.pow 4)
  have hg_cd : ContDiff ℝ ∞ g := by
    have heq : g = fun q ↦ P0 q • EuclideanSpace.single 0 (1 : ℝ) +
        h q • EuclideanSpace.single 1 (1 : ℝ) := by
      funext q; ext i; fin_cases i <;> simp [g, P0, h]
    rw [heq]
    exact (P0.contDiff.smul contDiff_const).add (hh_cd.smul contDiff_const)
  have hhv : partialV h = Λ := by
    funext q; rw [partialV_eq_deriv (hh_cd.differentiable (by simp) q)]
    have hl : (fun v : ℝ ↦ h (toLp 2 ![q 0, v])) =
        fun v ↦ v ^ 3 + s * q 0 ^ 2 * v + v ^ 4 := by funext v; simp [h]
    rw [hl]
    exact (((hasDerivAt_pow 3 (q 1)).add
      ((hasDerivAt_id (q 1)).const_mul (s * q 0 ^ 2))).add
      (hasDerivAt_pow 4 (q 1))).deriv.trans (by ring)
  have hjac : planarJacDet g = Λ := by
    rw [← hhv]; exact funext fun q ↦ planarJacDet_graph (hh_cd.differentiable (by simp) q)
  have hcor : IsPlanarCorankOneAt g 0 := by
    refine ⟨by rw [hjac]; simp [Λ], fun hz ↦ ?_⟩
    have hU : partialU g 0 0 = 1 := by
      change partialU (fun q : ℝ² ↦ (toLp 2 ![P0 q, h q] : ℝ²)) 0 0 = 1
      rw [partialU_vec2 P0.differentiableAt (hh_cd.differentiable (by simp) 0),
        show partialU P0 0 = 1 by rw [partialU_def, P0.fderiv]; simp [P0]]
      simp
    have hU0 : partialU g 0 0 = 0 := by simp [partialU_def, hz]
    linarith
  have hΛd : ∀ q : ℝ², DifferentiableAt ℝ Λ q := fun q ↦
    (((differentiableAt_const (3 : ℝ)).fun_mul (P1.differentiableAt.fun_pow 2)).fun_add
      ((differentiableAt_const s).fun_mul (P0.differentiableAt.fun_pow 2))).fun_add
      ((differentiableAt_const (4 : ℝ)).fun_mul (P1.differentiableAt.fun_pow 3))
  have hΛu : partialU Λ = fun q : ℝ² ↦ 2 * s * q 0 := by
    funext q; rw [partialU_eq_deriv (hΛd q)]
    have hl : (fun u : ℝ ↦ Λ (toLp 2 ![u, q 1])) =
        fun u ↦ 3 * q 1 ^ 2 + s * u ^ 2 + 4 * q 1 ^ 3 := by funext u; simp [Λ]
    rw [hl]
    exact (((hasDerivAt_const (q 0) (3 * q 1 ^ 2)).add
      ((hasDerivAt_pow 2 (q 0)).const_mul s)).add_const (4 * q 1 ^ 3)).deriv.trans (by ring)
  have hΛv : partialV Λ = fun q : ℝ² ↦ 6 * q 1 + 12 * q 1 ^ 2 := by
    funext q; rw [partialV_eq_deriv (hΛd q)]
    have hl : (fun v : ℝ ↦ Λ (toLp 2 ![q 0, v])) =
        fun v ↦ 3 * v ^ 2 + s * q 0 ^ 2 + 4 * v ^ 3 := by funext v; simp [Λ]
    rw [hl]
    exact ((((hasDerivAt_pow 2 (q 1)).const_mul (3 : ℝ)).add_const (s * q 0 ^ 2)).add
      ((hasDerivAt_pow 3 (q 1)).const_mul (4 : ℝ))).deriv.trans (by ring)
  have hcrit : fderiv ℝ Λ 0 = 0 := by
    ext v; rw [fderiv_eq_partialU_add_partialV, hΛu, hΛv]; simp
  have hd0 : DifferentiableAt ℝ (fun q : ℝ² ↦ 2 * s * q 0) 0 :=
    (differentiableAt_const (2 * s)).fun_mul P0.differentiableAt
  have hd1 : DifferentiableAt ℝ (fun q : ℝ² ↦ 6 * q 1 + 12 * q 1 ^ 2) 0 :=
    ((differentiableAt_const (6 : ℝ)).fun_mul P1.differentiableAt).fun_add
      ((differentiableAt_const (12 : ℝ)).fun_mul (P1.differentiableAt.fun_pow 2))
  have huu : partialU (fun q : ℝ² ↦ 2 * s * q 0) 0 = 2 * s := by
    rw [partialU_eq_deriv hd0, show (fun u : ℝ ↦ 2 * s * (toLp 2 ![u, (0 : ℝ²) 1] : ℝ²) 0) =
      fun u ↦ 2 * s * u from funext fun _ ↦ rfl]; simp
  have huv : partialU (fun q : ℝ² ↦ 6 * q 1 + 12 * q 1 ^ 2) 0 = 0 := by
    rw [partialU_eq_deriv hd1, show (fun u : ℝ ↦ 6 * (toLp 2 ![u, (0 : ℝ²) 1] : ℝ²) 1 +
      12 * (toLp 2 ![u, (0 : ℝ²) 1] : ℝ²) 1 ^ 2) = fun _ ↦ 0 from funext fun _ ↦ by simp]; simp
  have hvu : partialV (fun q : ℝ² ↦ 2 * s * q 0) 0 = 0 := by
    rw [partialV_eq_deriv hd0, show (fun v : ℝ ↦ 2 * s * (toLp 2 ![(0 : ℝ²) 0, v] : ℝ²) 0) =
      fun _ ↦ 0 from funext fun _ ↦ by simp]; simp
  have hvv : partialV (fun q : ℝ² ↦ 6 * q 1 + 12 * q 1 ^ 2) 0 = 6 := by
    rw [partialV_eq_deriv hd1, show (fun v : ℝ ↦ 6 * (toLp 2 ![(0 : ℝ²) 0, v] : ℝ²) 1 +
      12 * (toLp 2 ![(0 : ℝ²) 0, v] : ℝ²) 1 ^ 2) =
        fun v ↦ 6 * v + 12 * v ^ 2 from funext fun _ ↦ rfl]
    exact (((hasDerivAt_id (0 : ℝ)).const_mul 6).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 12)).deriv.trans (by ring)
  have hdet : (planarHessian Λ 0).det = 12 * s := by
    rw [planarHessian_det_eq, hΛu, hΛv, huu, huv, hvu, hvv]; ring
  have hnull : IsPlanarNullFieldAt g Λ η 0 := by
    refine ⟨contDiffAt_const, fun hz ↦ by
        have := congrArg (fun v : ℝ² ↦ v 1) hz; simp [η] at this, ?_⟩
    filter_upwards with q hq
    rw [← partialV_def]
    change partialV (fun q : ℝ² ↦ (toLp 2 ![P0 q, h q] : ℝ²)) q = 0
    rw [partialV_vec2 P0.differentiableAt (hh_cd.differentiable (by simp) q)]
    have hP0v : partialV P0 q = 0 := by rw [partialV_def, P0.fderiv]; simp [P0]
    rw [hP0v, hhv, hq]
    ext i; fin_cases i <;> simp
  have hη2 : iterDirDeriv η 2 Λ 0 = 6 := by
    rw [iterDirDeriv_succ, iterDirDeriv_one]
    have h1 : dirDeriv η Λ = fun q : ℝ² ↦ 6 * q 1 + 12 * q 1 ^ 2 := by
      funext q; rw [dirDeriv_def, ← partialV_def, hΛv]
    rw [h1, dirDeriv_def, ← partialV_def, hvv]
  exact ⟨hg_cd, hcor, hjac, hcrit, hdet, hnull, hη2⟩

/-- **Non-model sufficiency witness for planar lips recognition (standard Lean axioms)**:
`(u, v) ↦ (u, v^3 + u^2 v + v^4)` differs from `planarLipsModel`, is $C^\infty$, satisfies
`SatisfiesPlanarLipsCriterionAt` at `0`, and therefore realizes `IsPlanarLipsAt` at `0`. -/
theorem planarLips_sufficiency_witness :
    ∃ g : ℝ² → ℝ²,
      g ≠ planarLipsModel ∧
      ContDiff ℝ ∞ g ∧
      SatisfiesPlanarLipsCriterionAt g 0 ∧
      IsPlanarLipsAt g 0 := by
  let g : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0, q 1 ^ 3 + 1 * q 0 ^ 2 * q 1 + q 1 ^ 4]
  obtain ⟨hg_cd, hcor, hjac, hcrit, hdet, -, -⟩ := perturbed_model_props 1
  have hne : g ≠ planarLipsModel := by
    intro h
    have hv := congrArg (fun f : ℝ² → ℝ² ↦ f (toLp 2 ![0, 1]) 1) h
    simp [g, planarLipsModel_apply] at hv
  have hId : IsPlanarIdentifierAt g (fun q ↦ 3 * q 1 ^ 2 + 1 * q 0 ^ 2 + 4 * q 1 ^ 3) 0 := by
    rw [← hjac]; exact isPlanarIdentifierAt_planarJacDet hg_cd.contDiffAt
  have hsat : SatisfiesPlanarLipsCriterionAt g 0 :=
    (satisfiesPlanarLipsCriterionAt_iff_of_identifier hcor hId).mpr ⟨hcrit, by linarith⟩
  exact ⟨g, hne, hg_cd, hsat, isPlanarLipsAt_of_criterion hg_cd.contDiffAt hsat⟩

/-- **Non-model sufficiency witness for planar beaks recognition (standard Lean axioms)**:
`(u, v) ↦ (u, v^3 - u^2 v + v^4)` differs from `planarBeaksModel`, is $C^\infty$, satisfies
`SatisfiesPlanarBeaksCriterionAt` at `0`, and therefore realizes `IsPlanarBeaksAt` at `0`. -/
theorem planarBeaks_sufficiency_witness :
    ∃ g : ℝ² → ℝ²,
      g ≠ planarBeaksModel ∧
      ContDiff ℝ ∞ g ∧
      SatisfiesPlanarBeaksCriterionAt g 0 ∧
      IsPlanarBeaksAt g 0 := by
  let g : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0, q 1 ^ 3 + (-1) * q 0 ^ 2 * q 1 + q 1 ^ 4]
  obtain ⟨hg_cd, hcor, hjac, hcrit, hdet, hnull, hη2⟩ := perturbed_model_props (-1)
  have hne : g ≠ planarBeaksModel := by
    intro h
    have hv := congrArg (fun f : ℝ² → ℝ² ↦ f (toLp 2 ![0, 1]) 1) h
    simp [g, planarBeaksModel_apply] at hv
  have hId : IsPlanarIdentifierAt g (fun q ↦ 3 * q 1 ^ 2 + (-1) * q 0 ^ 2 + 4 * q 1 ^ 3) 0 := by
    rw [← hjac]; exact isPlanarIdentifierAt_planarJacDet hg_cd.contDiffAt
  have hsat : SatisfiesPlanarBeaksCriterionAt g 0 :=
    (satisfiesPlanarBeaksCriterionAt_iff_of_identifier_null hcor hId hnull).mpr
      ⟨hcrit, by linarith, by rw [hη2]; norm_num⟩
  exact ⟨g, hne, hg_cd, hsat, isPlanarBeaksAt_of_criterion hg_cd.contDiffAt hsat⟩

/-- **Separation witness (standard Lean axioms)**: `planarBeaksModel` satisfies the planar beaks
criterion and `IsPlanarBeaksAt` at `0`, violates `SatisfiesPlanarLipsCriterionAt` at `0`, and is
not a planar lips singularity (`¬ IsPlanarLipsAt planarBeaksModel 0`). -/
theorem not_isPlanarLipsAt_beaks_witness :
    SatisfiesPlanarBeaksCriterionAt planarBeaksModel 0 ∧
    IsPlanarBeaksAt planarBeaksModel 0 ∧
    ¬ SatisfiesPlanarLipsCriterionAt planarBeaksModel 0 ∧
    ¬ IsPlanarLipsAt planarBeaksModel 0 := by
  have hb := satisfiesPlanarBeaksCriterionAt_planarBeaksModel_zero
  obtain ⟨Λ, η, hcor, hId, -, -, hdet, -⟩ :=
    (satisfiesPlanarBeaksCriterionAt_def planarBeaksModel 0).mp hb
  have hnot_crit : ¬ SatisfiesPlanarLipsCriterionAt planarBeaksModel 0 := by
    intro hl
    have hpos := ((satisfiesPlanarLipsCriterionAt_iff_of_identifier hcor hId).mp hl).2
    linarith
  exact ⟨hb, isPlanarBeaksAt_planarBeaksModel_zero, hnot_crit,
    fun hl ↦ hnot_crit hl.satisfiesPlanarLipsCriterionAt⟩

end

end WaveFront
