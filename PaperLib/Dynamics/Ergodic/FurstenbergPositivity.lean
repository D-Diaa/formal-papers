module

public import PaperLib.Dynamics.Ergodic.FurstenbergLemmas
public import PaperLib.Topology.GeometricManifolds.HyperbolicBarycenter

import Mathlib.Analysis.Real.Pi.Irrational
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Independence.InfinitePi

/-!
# Furstenberg's Positivity Theorem for Random Walks on $\mathrm{SL}^{\pm}(2, \mathbb{R})$

This module proves Furstenberg's positivity theorem for the i.i.d.\ top Lyapunov exponent on
`Dynamics.slPm2Subgroup` ($\mathrm{SL}^\pm(2, \mathbb{R})$) via the hyperbolic barycenter on
$\mathbb{H}^2$, deduces the contrapositive dichotomy, and constructs concrete sharpness witnesses:

1. **Furstenberg's positivity theorem**:
   - `Dynamics.iidTopLyapunovExponent_pos_of_noncompact_no_finite_invariant`: if $\nu$ is a Borel
     probability measure on $\mathrm{SL}^\pm(2, \mathbb{R})$ with $\log \|g\|_2 \in L^1(\nu)$
     whose closed generated subgroup $G_\nu = \overline{\langle \mathrm{supp}(\nu) \rangle}$ is
     noncompact and preserves no nonempty finite subset of $\mathbb{P}^1(\mathbb{R})$, then
     $\lambda_1(\nu) > 0$.
   - `Dynamics.isCompact_or_exists_invariant_finset_of_iidTopLyapunovExponent_le_zero`: if
     $\lambda_1(\nu) \le 0$, then either $G_\nu$ is compact or $G_\nu$ preserves a nonempty finite
     subset $F \subseteq \mathbb{P}^1(\mathbb{R})$ of cardinality at most $2$.
2. **Positive witness and sharpness counterexamples**:
   - `Dynamics.posWitnessMeasure`, `Dynamics.posWitnessMeasure_pos`:
     $\nu = \frac{1}{2}(\delta_{\mathrm{diag}(2, 1/2)} + \delta_{R_{\pi/3}})$ has $\lambda_1 > 0$.
   - `Dynamics.rotOneMeasure`, `Dynamics.rotOneMeasure_witness`:
     $\nu = \delta_{R_1}$ generates a compact irreducible subgroup with $\lambda_1 = 0$.
   - `Dynamics.diagRWMeasure`, `Dynamics.diagRWMeasure_witness`:
     $\nu = \frac{1}{2}(\delta_D + \delta_{D^{-1}})$ generates a noncompact reducible subgroup
     with $\lambda_1 = 0$.

## Main declarations

- `Dynamics.iidTopLyapunovExponent_pos_of_noncompact_no_finite_invariant`,
  `Dynamics.isCompact_or_exists_invariant_finset_of_iidTopLyapunovExponent_le_zero`:
  Furstenberg's positivity theorem and its contrapositive dichotomy.
- `Dynamics.posWitnessMeasure`, `Dynamics.posWitnessMeasure_pos`, `Dynamics.rotOneMeasure`,
  `Dynamics.rotOneMeasure_witness`, `Dynamics.diagRWMeasure`, `Dynamics.diagRWMeasure_witness`:
  positive witness and sharpness counterexamples.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Mostow
open scoped ENNReal InnerProductSpace LinearAlgebra.Projectivization Matrix
  Matrix.Norms.L2Operator MatrixGroups

namespace Dynamics

/-! ### 1. Furstenberg's positivity theorem on `SL^{±}(2, ℝ)` -/

section FurstenbergPositivityTheorem

private lemma busemannPotential_eq_integral (μ : Measure (LorentzGroup.HypSphere 1))
    [IsFiniteMeasure μ] (y : HypSpace 1) :
    busemannPotential μ y = ∫ θ : LorentzGroup.HypSphere 1, LorentzGroup.busemann y θ ∂μ := by
  obtain ⟨A, rfl⟩ := LorentzGroup.exists_smul_hypOrigin_eq y
  have hbp := busemannPotential_map_lorentzGroup A⁻¹ μ (A • hypOrigin 1)
  rw [inv_smul_smul, busemannPotential_hypOrigin] at hbp
  have hfn : (fun θ : LorentzGroup.HypSphere 1 ↦
      Real.log (LorentzGroup.lorentzFactor A⁻¹ θ)) =
      fun θ ↦ LorentzGroup.busemann (A • hypOrigin 1) θ := funext fun θ ↦ by
    have hs := LorentzGroup.busemann_smul A⁻¹ (A • hypOrigin 1) θ
    rw [inv_smul_smul, LorentzGroup.busemann_hypOrigin] at hs
    linarith
  have heq : ∫ θ : LorentzGroup.HypSphere 1, Real.log (LorentzGroup.lorentzFactor A⁻¹ θ) ∂μ =
      ∫ θ : LorentzGroup.HypSphere 1, LorentzGroup.busemann (A • hypOrigin 1) θ ∂μ := by
    rw [hfn]
  linarith

private lemma busemannPotential_barycenter_lt (μ : Measure (LorentzGroup.HypSphere 1))
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {y : HypSpace 1} (hy : y ≠ barycenter μ) :
    busemannPotential μ (barycenter μ) < busemannPotential μ y :=
  lt_of_le_of_ne (barycenter_isMin μ (mem_univ y)) fun heq ↦ hy
    (eq_barycenter_of_isMin μ fun z _ ↦ heq.symm.trans_le (barycenter_isMin μ (mem_univ z)))

private noncomputable def slPm2Cocycle (g : slPm2Subgroup) (p : ℙ ℝ (Fin 2 → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * Real.log (LorentzGroup.lorentzFactor (symTwoRep g) (projHomeoHypSphere p))

private lemma slPm2Cocycle_mk (g : slPm2Subgroup) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    slPm2Cocycle g (Projectivization.mk ℝ v hv) =
      Real.log (‖slPm2EuclideanCLE g (WithLp.toLp 2 v)‖ / ‖WithLp.toLp 2 v‖) := by
  rw [slPm2Cocycle, lorentzFactor_symTwoRep_projHomeoHypSphere g hv, ← slPm2EuclideanCLE_apply g]
  change (1 / 2 : ℝ) * Real.log (‖slPm2EuclideanCLE g (WithLp.toLp 2 v)‖ ^ 2 /
      ‖WithLp.toLp 2 v‖ ^ 2) =
    Real.log (‖slPm2EuclideanCLE g (WithLp.toLp 2 v)‖ / ‖WithLp.toLp 2 v‖)
  rw [← div_pow, Real.log_pow]; ring

private lemma slPm2Cocycle_mul (a b : slPm2Subgroup) (p : ℙ ℝ (Fin 2 → ℝ)) :
    slPm2Cocycle (a * b) p = slPm2Cocycle a ((b : GL (Fin 2) ℝ) • p) + slPm2Cocycle b p := by
  unfold slPm2Cocycle
  rw [map_mul symTwoRep, LorentzGroup.lorentzFactor_mul, projHomeoHypSphere_smul,
    Real.log_mul (LorentzGroup.lorentzFactor_pos _ _).ne'
      (LorentzGroup.lorentzFactor_pos _ _).ne', mul_add]

private lemma slPm2Cocycle_one (p : ℙ ℝ (Fin 2 → ℝ)) : slPm2Cocycle 1 p = 0 := by
  induction p using Projectivization.ind with | h v hv =>
  rw [slPm2Cocycle_mk, slPm2EuclideanCLE_one]
  have hv_ne : WithLp.toLp 2 v ≠ 0 := fun h0 ↦ hv (funext fun i ↦
    congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) h0)
  rw [ContinuousLinearEquiv.refl_apply, div_self (norm_ne_zero_iff.mpr hv_ne), Real.log_one]

private lemma abs_slPm2Cocycle_le (g : slPm2Subgroup) (p : ℙ ℝ (Fin 2 → ℝ)) :
    |slPm2Cocycle g p| ≤ Real.log ‖(slPm2EuclideanCLE g :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ := by
  induction p using Projectivization.ind with | h v hv =>
  rw [slPm2Cocycle_mk]
  set x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 v
  have hx0 : x ≠ 0 := fun h0 ↦ hv (funext fun i ↦
    congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) h0)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hgx_pos : 0 < ‖slPm2EuclideanCLE g x‖ :=
    norm_pos_iff.mpr ((slPm2EuclideanCLE g).map_ne_zero_iff.mpr hx0)
  set N : ℝ := ‖(slPm2EuclideanCLE g :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (one_le_norm_slPm2EuclideanCLE g)
  have hhi : ‖slPm2EuclideanCLE g x‖ / ‖x‖ ≤ N :=
    (div_le_iff₀ hx_pos).mpr
      ((slPm2EuclideanCLE g : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).le_opNorm x)
  have hlo : N⁻¹ ≤ ‖slPm2EuclideanCLE g x‖ / ‖x‖ := by
    have hsymm := ((slPm2EuclideanCLE g).symm :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).le_opNorm (slPm2EuclideanCLE g x)
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
      norm_slPm2EuclideanCLE_symm g] at hsymm
    rw [inv_le_iff_one_le_mul₀ hN_pos, div_mul_eq_mul_div, le_div_iff₀ hx_pos]
    linarith
  rw [abs_le]
  exact ⟨by have := Real.log_le_log (inv_pos.mpr hN_pos) hlo; rwa [Real.log_inv] at this,
    Real.log_le_log (div_pos hgx_pos hx_pos) hhi⟩

private lemma continuous_slPm2Cocycle_snd (g : slPm2Subgroup) :
    Continuous (fun p : ℙ ℝ (Fin 2 → ℝ) ↦ slPm2Cocycle g p) :=
  continuous_const.mul (((continuous_lorentzFactor (symTwoRep g)).comp
    projHomeoHypSphere.continuous).log fun _ ↦ (LorentzGroup.lorentzFactor_pos _ _).ne')

private lemma continuous_slPm2Cocycle :
    Continuous (fun gp : slPm2Subgroup × ℙ ℝ (Fin 2 → ℝ) ↦ slPm2Cocycle gp.1 gp.2) := by
  have h1 : Continuous (fun gp : slPm2Subgroup × ℙ ℝ (Fin 2 → ℝ) ↦
      ((symTwoRep gp.1).toContinuousLinearEquiv :
        (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 2)))) :=
    (continuous_induced_dom.comp continuous_symTwoRep).comp continuous_fst
  have h2 : Continuous (fun gp : slPm2Subgroup × ℙ ℝ (Fin 2 → ℝ) ↦
      ((1 : ℝ), (projHomeoHypSphere gp.2 : EuclideanSpace ℝ (Fin 2)))) :=
    continuous_const.prodMk (continuous_subtype_val.comp
      (projHomeoHypSphere.continuous.comp continuous_snd))
  have hcont_eval := isBoundedBilinearMap_apply.continuous.comp (h1.prodMk h2)
  have hlf : Continuous (fun gp : slPm2Subgroup × ℙ ℝ (Fin 2 → ℝ) ↦
      LorentzGroup.lorentzFactor (symTwoRep gp.1) (projHomeoHypSphere gp.2)) := by
    have heq : (fun gp : slPm2Subgroup × ℙ ℝ (Fin 2 → ℝ) ↦
          LorentzGroup.lorentzFactor (symTwoRep gp.1) (projHomeoHypSphere gp.2)) =
        fun gp ↦ ((symTwoRep gp.1).toContinuousLinearEquiv
          (1, (projHomeoHypSphere gp.2 : EuclideanSpace ℝ (Fin 2)))).1 := funext fun gp ↦ by
      rw [LorentzGroup.coe_toContinuousLinearEquiv]
      simpa [Prod.smul_fst, smul_eq_mul] using (congrArg Prod.fst
        (LorentzGroup.lorentz_apply_null (symTwoRep gp.1) (projHomeoHypSphere gp.2))).symm
    rw [heq]; exact continuous_fst.comp hcont_eval
  exact continuous_const.mul (hlf.log fun gp ↦ (LorentzGroup.lorentzFactor_pos _ _).ne')

private lemma hypDist_symTwoRep_le_log_norm (g : slPm2Subgroup) :
    hypDist (hypOrigin 1) (symTwoRep g • hypOrigin 1) ≤
      2 * Real.log ‖(slPm2EuclideanCLE g :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ + Real.log 4 := by
  set d := hypDist (hypOrigin 1) (symTwoRep g • hypOrigin 1)
  have hcosh := cosh_hypDist_hypOrigin_symTwoRep g
  set N := ‖(slPm2EuclideanCLE g : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (one_le_norm_slPm2EuclideanCLE g)
  have hentry : ∀ i j : Fin 2, ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j ^ 2 ≤ N ^ 2 :=
    fun i j ↦ by
      have h1 := Matrix.norm_apply_le_l2_opNorm ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j
      rw [← Matrix.l2_opNorm_toEuclideanCLM (n := Fin 2) (𝕜 := ℝ), ← coe_slPm2EuclideanCLE] at h1
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using h1) 2
  have hsum_le : ∑ i : Fin 2, ∑ j : Fin 2,
      ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j ^ 2 ≤ 4 * N ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j).trans_eq (by simp; ring)
  have hexp_le : Real.exp d ≤ 4 * N ^ 2 := by
    have h1 : Real.exp d / 2 ≤ Real.cosh d := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-d)]
    linarith
  have hlog := Real.log_le_log (Real.exp_pos d) hexp_le
  rw [Real.log_exp, Real.log_mul (by norm_num) (pow_ne_zero 2 hN_pos.ne'), Real.log_pow] at hlog
  norm_num at hlog
  linarith

private def matProd : ℕ → (ℕ → slPm2Subgroup) → slPm2Subgroup
  | 0, _ => 1
  | n + 1, ω => ω n * matProd n ω

private lemma slPm2EuclideanCLE_matProd (n : ℕ) (ω : ℕ → slPm2Subgroup) :
    slPm2EuclideanCLE (matProd n ω) =
      MeasureTheory.linearEquivCocycle (TauCeti.Probability.shift slPm2Subgroup)
        (fun ω' ↦ slPm2EuclideanCLE (ω' 0)) n ω := by
  induction n with
  | zero => exact slPm2EuclideanCLE_one
  | succ k ih =>
    rw [matProd, slPm2EuclideanCLE_mul, ih, MeasureTheory.linearEquivCocycle_succ]
    congr 2; ext x i
    have hs : ∀ (m : ℕ) (ω' : ℕ → slPm2Subgroup),
        ((TauCeti.Probability.shift slPm2Subgroup)^[m] ω') 0 = ω' m := fun m ↦ by
      induction m with
      | zero => intro _; rfl
      | succ m ihm => intro ω'; rw [Function.iterate_succ_apply, ihm]; rfl
    rw [hs k ω]

private lemma matProd_succ_right (k : ℕ) (ω : ℕ → slPm2Subgroup) :
    matProd (k + 1) ω = matProd k (TauCeti.Probability.shift slPm2Subgroup ω) * ω 0 := by
  induction k with
  | zero => simp [matProd]
  | succ k ih => rw [matProd, ih, ← mul_assoc]; rfl

private lemma slPm2Cocycle_matProd (n : ℕ) (ω : ℕ → slPm2Subgroup) (p : ℙ ℝ (Fin 2 → ℝ)) :
    slPm2Cocycle (matProd n ω) p =
      ∑ k ∈ Finset.range n, slPm2Cocycle (ω k) ((matProd k ω : GL (Fin 2) ℝ) • p) := by
  induction n with
  | zero => simp [matProd, slPm2Cocycle_one]
  | succ k ih => rw [Finset.sum_range_succ, ← ih, matProd, slPm2Cocycle_mul, add_comm]

private lemma slPm2Cocycle_matProd_le_logOperatorCocycle (n : ℕ) (ω : ℕ → slPm2Subgroup)
    (p : ℙ ℝ (Fin 2 → ℝ)) :
    slPm2Cocycle (matProd n ω) p ≤
      MeasureTheory.logOperatorCocycle (TauCeti.Probability.shift slPm2Subgroup)
        (fun ω' ↦ slPm2EuclideanCLE (ω' 0)) n ω := by
  induction p using Projectivization.ind with | h v hv =>
  rw [slPm2Cocycle_mk, slPm2EuclideanCLE_matProd]
  have hv_ne : WithLp.toLp 2 v ≠ 0 := fun h0 ↦ hv (funext fun i ↦
    congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) h0)
  set L := MeasureTheory.linearEquivCocycle (TauCeti.Probability.shift slPm2Subgroup)
    (fun ω' ↦ slPm2EuclideanCLE (ω' 0)) n ω
  have hpos1 : 0 < ‖L (WithLp.toLp 2 v)‖ / ‖WithLp.toLp 2 v‖ :=
    div_pos (norm_pos_iff.mpr (L.map_ne_zero_iff.mpr hv_ne)) (norm_pos_iff.mpr hv_ne)
  have hle : ‖L (WithLp.toLp 2 v)‖ / ‖WithLp.toLp 2 v‖ ≤
      ‖(L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ :=
    (div_le_iff₀ (norm_pos_iff.mpr hv_ne)).mpr
      ((L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).le_opNorm _)
  rw [MeasureTheory.logOperatorCocycle_def, MeasureTheory.operatorCocycle_def]
  exact Real.log_le_log hpos1 hle

private lemma measurable_matProd (n : ℕ) : Measurable (matProd n) := by
  induction n with
  | zero => exact measurable_const
  | succ k ih =>
    have hval : Measurable (fun g : slPm2Subgroup ↦
        ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) :=
      Units.continuous_val.measurable.comp continuous_subtype_val.measurable
    have hm1 := hval.comp (measurable_pi_apply k : Measurable fun ω : ℕ → slPm2Subgroup ↦ ω k)
    have hm2 := hval.comp ih
    refine Measurable.subtype_mk ?_
    rw [measurable_iff_comap_le]
    change MeasurableSpace.comap
        (fun ω : ℕ → slPm2Subgroup ↦ (ω k * matProd k ω : GL (Fin 2) ℝ))
        (MeasurableSpace.comap Units.val inferInstance) ≤ MeasurableSpace.pi
    rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
    refine Matrix.measurable_iff.mpr fun i j ↦ ?_
    simp only [Function.comp_apply, Units.val_mul, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun l _ ↦ hm1.eval_matrix.mul hm2.eval_matrix

private lemma iidPathMeasure_map_head_tail (ν : Measure slPm2Subgroup) [IsProbabilityMeasure ν] :
    (iidPathMeasure ν).map (fun ω : ℕ → slPm2Subgroup ↦
        (ω 0, TauCeti.Probability.shift slPm2Subgroup ω)) =
      ν.prod (iidPathMeasure ν) := by
  let P := iidPathMeasure ν
  let e : Unit → ℕ := fun _ ↦ 0
  have hdisj : Disjoint (Set.range e) (Set.range Nat.succ) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, rfl⟩ ⟨k, hk⟩; exact Nat.succ_ne_zero k hk
  have hpair := TauCeti.Probability.infinitePi_map_pair_comp (fun _ : ℕ ↦ ν)
    Nat.succ_injective hdisj (e := e)
  let Φ : (Unit → slPm2Subgroup) × (ℕ → slPm2Subgroup) → slPm2Subgroup × (ℕ → slPm2Subgroup) :=
    Prod.map (fun f : Unit → slPm2Subgroup ↦ f ()) id
  have hΦ : Measurable Φ := (measurable_pi_apply ()).prodMap measurable_id
  have hg_meas : Measurable (fun ω : ℕ → slPm2Subgroup ↦
      (fun a : Unit ↦ ω (e a), fun b : ℕ ↦ ω b.succ)) :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply 0).prodMk
      TauCeti.Probability.measurable_shift
  have h0_meas : Measurable (fun ω : ℕ → slPm2Subgroup ↦ fun a : Unit ↦ ω (e a)) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply 0
  have hLHS : Measure.map Φ (Measure.map (fun ω : ℕ → slPm2Subgroup ↦
      (fun a : Unit ↦ ω (e a), fun b : ℕ ↦ ω b.succ)) P) =
      Measure.map Φ ((P.map fun ω (a : Unit) ↦ ω (e a)).prod P) :=
    congrArg (Measure.map Φ) hpair
  have hleft : Measure.map Φ (Measure.map (fun ω : ℕ → slPm2Subgroup ↦
      (fun a : Unit ↦ ω (e a), fun b : ℕ ↦ ω b.succ)) P) =
      P.map (fun ω : ℕ → slPm2Subgroup ↦ (ω 0, TauCeti.Probability.shift slPm2Subgroup ω)) := by
    rw [Measure.map_map hΦ hg_meas]; rfl
  have h0 : (P.map fun ω (a : Unit) ↦ ω (e a)).map (fun f : Unit → slPm2Subgroup ↦ f ()) = ν := by
    rw [Measure.map_map (measurable_pi_apply ()) h0_meas]
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) 0
  have hright : Measure.map Φ ((P.map fun ω (a : Unit) ↦ ω (e a)).prod P) = ν.prod P := by
    rw [← Measure.map_prod_map _ _ (measurable_pi_apply ()) measurable_id, Measure.map_id, h0]
  exact hleft.symm.trans (hLHS.trans hright)

/-- **Furstenberg's positivity theorem for `slPm2Subgroup`**: if `ν` is a Borel probability
measure on `slPm2Subgroup` with `log ‖g‖ ∈ L¹(ν)` such that `closedGeneratedSubgroup ν` is
noncompact and preserves no nonempty finite subset of `ℙ ℝ (Fin 2 → ℝ)`, then
`0 < iidTopLyapunovExponent ν`. -/
theorem iidTopLyapunovExponent_pos_of_noncompact_no_finite_invariant (ν : Measure slPm2Subgroup)
    [IsProbabilityMeasure ν]
    (hint : Integrable (fun g : slPm2Subgroup ↦
      Real.log ‖(slPm2EuclideanCLE g :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖) ν)
    (hnc : ¬ IsCompact (closedGeneratedSubgroup ν : Set slPm2Subgroup))
    (hnf : ¬ ∃ F : Finset (ℙ ℝ (Fin 2 → ℝ)), F.Nonempty ∧
      ∀ h ∈ closedGeneratedSubgroup ν,
        ((h : GL (Fin 2) ℝ) • ·) '' (F : Set (ℙ ℝ (Fin 2 → ℝ))) = F) :
    0 < iidTopLyapunovExponent ν := by
  obtain ⟨μ, -, hprob_μ, hstat⟩ :=
    exists_regular_isProbabilityMeasure_isRandomWalkStationary ν
  have hns_μ : NullSingletonClass μ := nullSingletonClass_of_isRandomWalkStationary hstat hnf
  let μS : Measure (LorentzGroup.HypSphere 1) := Measure.map projHomeoHypSphere μ
  have hprob_μS : IsProbabilityMeasure μS :=
    ⟨by rw [Measure.map_apply projHomeoHypSphere.continuous.measurable .univ]; simp⟩
  have hns_μS : NullSingletonClass μS := nullSingletonClass_map_homeomorph projHomeoHypSphere
  let y₀ : HypSpace 1 := barycenter μS
  have hy₀_min : ∀ y : HypSpace 1, y ≠ y₀ → busemannPotential μS y₀ < busemannPotential μS y :=
    fun y hy ↦ busemannPotential_barycenter_lt μS hy
  let Δ : slPm2Subgroup → ℝ := fun g ↦
    busemannPotential μS ((symTwoRep g)⁻¹ • y₀) - busemannPotential μS y₀
  have hΔ_nonneg : ∀ g : slPm2Subgroup, 0 ≤ Δ g := fun g ↦ by
    by_cases hfix : (symTwoRep g)⁻¹ • y₀ = y₀
    · simp [Δ, hfix]
    · exact sub_nonneg.mpr (hy₀_min _ hfix).le
  have hΔ_cont : Continuous Δ := by
    have hact : Continuous (fun g : slPm2Subgroup ↦ (symTwoRep g)⁻¹ • y₀) := by
      have heq : (fun g : slPm2Subgroup ↦ (symTwoRep g)⁻¹ • y₀) =
          fun g ↦ TauCeti.WithMetric.toWithMetric (hypMetric 1)
            ((symTwoRep g⁻¹).toContinuousLinearEquiv (hypLift y₀.ofWithMetric)).2 :=
        funext fun g ↦ by
          rw [← map_inv symTwoRep g, LorentzGroup.coe_toContinuousLinearEquiv]
          exact TauCeti.WithMetric.ofWithMetric_injective (LorentzGroup.ofWithMetric_smul _ _)
      rw [heq]
      have hclm : Continuous (fun g : slPm2Subgroup ↦
          ((symTwoRep g⁻¹).toContinuousLinearEquiv :
            (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 2)))) :=
        continuous_induced_dom.comp (continuous_symTwoRep.comp continuous_inv)
      exact TauCeti.WithMetric.continuous_toWithMetric.comp
        (continuous_snd.comp (isBoundedBilinearMap_apply.continuous.comp
          (hclm.prodMk continuous_const)))
    exact ((continuous_busemannPotential μS).comp hact).sub continuous_const
  have hint_symm_log : Integrable (fun g : slPm2Subgroup ↦
      Real.log ‖(slPm2EuclideanCLE g⁻¹ :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖) ν := by
    simpa only [slPm2EuclideanCLE_inv, norm_slPm2EuclideanCLE_symm] using hint
  have hΔ_int : Integrable Δ ν := by
    refine ((integrable_const (2 * hypDist (hypOrigin 1) y₀)).add
      ((hint_symm_log.const_mul 2).add (integrable_const (Real.log 4)))).mono'
      hΔ_cont.measurable.aestronglyMeasurable (Eventually.of_forall fun g ↦ ?_)
    rw [Real.norm_of_nonneg (hΔ_nonneg g)]
    have hlip : Δ g ≤ hypDist ((symTwoRep g)⁻¹ • y₀) y₀ := by
      change busemannPotential μS ((symTwoRep g)⁻¹ • y₀) - busemannPotential μS y₀ ≤ _
      rw [busemannPotential_eq_integral, busemannPotential_eq_integral, ← integral_sub
        ((continuous_busemann_snd _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((continuous_busemann_snd _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
      calc ∫ θ : LorentzGroup.HypSphere 1,
            (LorentzGroup.busemann ((symTwoRep g)⁻¹ • y₀) θ - LorentzGroup.busemann y₀ θ) ∂μS
          ≤ ∫ _ : LorentzGroup.HypSphere 1, hypDist ((symTwoRep g)⁻¹ • y₀) y₀ ∂μS :=
            integral_mono (((continuous_busemann_snd _).sub
                (continuous_busemann_snd _)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              (integrable_const _) fun θ ↦
                by
                  have hab := (le_abs_self _).trans
                    (abs_busemann_sub_le_hypDist θ y₀ ((symTwoRep g)⁻¹ • y₀))
                  rwa [hypDist_comm] at hab
        _ = hypDist ((symTwoRep g)⁻¹ • y₀) y₀ := by simp [smul_eq_mul]
    have htri : hypDist ((symTwoRep g)⁻¹ • y₀) y₀ ≤
        2 * hypDist (hypOrigin 1) y₀ + hypDist (hypOrigin 1) (symTwoRep g⁻¹ • hypOrigin 1) := by
      rw [← map_inv symTwoRep g]
      calc hypDist (symTwoRep g⁻¹ • y₀) y₀
          ≤ hypDist (symTwoRep g⁻¹ • y₀) (symTwoRep g⁻¹ • hypOrigin 1) +
              hypDist (symTwoRep g⁻¹ • hypOrigin 1) y₀ := hypDist_triangle _ _ _
        _ ≤ hypDist y₀ (hypOrigin 1) +
              (hypDist (symTwoRep g⁻¹ • hypOrigin 1) (hypOrigin 1) +
                hypDist (hypOrigin 1) y₀) := by
            rw [hypDist_smul]
            exact add_le_add le_rfl (hypDist_triangle _ _ _)
        _ = 2 * hypDist (hypOrigin 1) y₀ +
              hypDist (hypOrigin 1) (symTwoRep g⁻¹ • hypOrigin 1) := by
            rw [hypDist_comm y₀ (hypOrigin 1),
              hypDist_comm (symTwoRep g⁻¹ • hypOrigin 1) _]
            ring
    simp only [Pi.add_apply]
    linarith [hypDist_symTwoRep_le_log_norm g⁻¹]
  let α : ℝ := ∫ g : slPm2Subgroup, ∫ p : ℙ ℝ (Fin 2 → ℝ), slPm2Cocycle g p ∂μ ∂ν
  have hcoc_eq : ∀ g : slPm2Subgroup,
      ∫ p : ℙ ℝ (Fin 2 → ℝ), slPm2Cocycle g p ∂μ =
        (1 / 2 : ℝ) * Δ g + (1 / 2 : ℝ) * (busemannPotential μS y₀ -
          ∫ p : ℙ ℝ (Fin 2 → ℝ),
            LorentzGroup.busemann y₀ (projHomeoHypSphere ((g : GL (Fin 2) ℝ) • p)) ∂μ) := by
    intro g
    have hbp := busemannPotential_map_lorentzGroup (symTwoRep g) μS ((symTwoRep g)⁻¹ • y₀)
    rw [smul_inv_smul, busemannPotential_eq_integral] at hbp
    have hmap_lhs : ∫ θ : LorentzGroup.HypSphere 1, LorentzGroup.busemann y₀ θ
          ∂(Measure.map (lorentzSphereHomeo (symTwoRep g)) μS) =
        ∫ p : ℙ ℝ (Fin 2 → ℝ),
          LorentzGroup.busemann y₀ (projHomeoHypSphere ((g : GL (Fin 2) ℝ) • p)) ∂μ := by
      rw [integral_map (lorentzSphereHomeo (symTwoRep g)).continuous.measurable.aemeasurable
          (continuous_busemann_snd y₀).aestronglyMeasurable]
      have hsub_map : ∫ x : LorentzGroup.HypSphere 1,
            LorentzGroup.busemann y₀ (lorentzSphereHomeo (symTwoRep g) x) ∂μS =
          ∫ p : ℙ ℝ (Fin 2 → ℝ),
            LorentzGroup.busemann y₀ (lorentzSphereHomeo (symTwoRep g) (projHomeoHypSphere p))
              ∂μ :=
        integral_map projHomeoHypSphere.continuous.measurable.aemeasurable
          ((continuous_busemann_snd y₀).comp
            (lorentzSphereHomeo (symTwoRep g)).continuous).aestronglyMeasurable
      rw [hsub_map]
      congr 1; funext p; rw [lorentzSphereHomeo_apply, projHomeoHypSphere_smul]
    have hmap_rhs : ∫ θ : LorentzGroup.HypSphere 1,
          Real.log (LorentzGroup.lorentzFactor (symTwoRep g) θ) ∂μS =
        2 * ∫ p : ℙ ℝ (Fin 2 → ℝ), slPm2Cocycle g p ∂μ := by
      dsimp only [μS]
      rw [integral_map projHomeoHypSphere.continuous.measurable.aemeasurable
          ((continuous_lorentzFactor (symTwoRep g)).log fun _ ↦
            (LorentzGroup.lorentzFactor_pos _ _).ne').aestronglyMeasurable, ← integral_const_mul]
      congr 1; funext p; simp [slPm2Cocycle]
    rw [hmap_lhs, hmap_rhs] at hbp
    linarith
  have hα_eq : α = (1 / 2 : ℝ) * ∫ g : slPm2Subgroup, Δ g ∂ν := by
    let ψb : C(ℙ ℝ (Fin 2 → ℝ), ℝ) :=
      ⟨fun p ↦ LorentzGroup.busemann y₀ (projHomeoHypSphere p),
        (continuous_busemann_snd y₀).comp projHomeoHypSphere.continuous⟩
    have hstat_ψb := (isRandomWalkStationary_iff_forall_continuousMap.mp hstat) ψb
    have hψb_eq : ∫ p : ℙ ℝ (Fin 2 → ℝ), ψb p ∂μ = busemannPotential μS y₀ := by
      rw [busemannPotential_eq_integral]; dsimp only [μS]
      rw [integral_map projHomeoHypSphere.continuous.measurable.aemeasurable
        (continuous_busemann_snd y₀).aestronglyMeasurable]; rfl
    have hint_ψb_prod : Integrable (fun gp : slPm2Subgroup × ℙ ℝ (Fin 2 → ℝ) ↦
        ψb ((gp.1 : GL (Fin 2) ℝ) • gp.2)) (ν.prod μ) :=
      Integrable.of_bound (ψb.continuous.comp continuous_slPm2_smul_proj).aestronglyMeasurable
        ‖BoundedContinuousFunction.mkOfCompact ψb‖
        (Eventually.of_forall fun gp ↦
          (BoundedContinuousFunction.mkOfCompact ψb).norm_coe_le_norm _)
    have hint_act : Integrable (fun g : slPm2Subgroup ↦
        ∫ p : ℙ ℝ (Fin 2 → ℝ), ψb ((g : GL (Fin 2) ℝ) • p) ∂μ) ν :=
      hint_ψb_prod.integral_prod_left
    have hdiff_int : Integrable (fun g : slPm2Subgroup ↦
        (1 / 2 : ℝ) * (busemannPotential μS y₀ -
          ∫ p : ℙ ℝ (Fin 2 → ℝ), ψb ((g : GL (Fin 2) ℝ) • p) ∂μ)) ν :=
      ((integrable_const _).sub hint_act).const_mul _
    calc α = ∫ g : slPm2Subgroup, ((1 / 2 : ℝ) * Δ g + (1 / 2 : ℝ) * (busemannPotential μS y₀ -
            ∫ p : ℙ ℝ (Fin 2 → ℝ), ψb ((g : GL (Fin 2) ℝ) • p) ∂μ)) ∂ν :=
          integral_congr_ae (Eventually.of_forall hcoc_eq)
      _ = (1 / 2 : ℝ) * ∫ g : slPm2Subgroup, Δ g ∂ν + (1 / 2 : ℝ) * ∫ g : slPm2Subgroup,
            (busemannPotential μS y₀ -
              ∫ p : ℙ ℝ (Fin 2 → ℝ), ψb ((g : GL (Fin 2) ℝ) • p) ∂μ) ∂ν := by
          rw [integral_add (hΔ_int.const_mul _) hdiff_int, integral_const_mul, integral_const_mul]
      _ = (1 / 2 : ℝ) * ∫ g : slPm2Subgroup, Δ g ∂ν := by
          rw [integral_sub (integrable_const _) hint_act, integral_const]
          simp [← hstat_ψb, hψb_eq]
  have hα_pos : 0 < α := by
    by_contra hle; push Not at hle
    have hae0 : Δ =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg hΔ_nonneg hΔ_int).mp
      (le_antisymm (by linarith) (integral_nonneg hΔ_nonneg))
    let H_y₀ : Subgroup slPm2Subgroup :=
      { carrier := {g : slPm2Subgroup | symTwoRep g • y₀ = y₀}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by
          simp only [mem_ofPred_eq, map_mul, mul_smul] at ha hb ⊢; rw [hb, ha]
        inv_mem' := fun {a} ha ↦ by
          simp only [mem_ofPred_eq, map_inv] at ha ⊢
          calc (symTwoRep a)⁻¹ • y₀ = (symTwoRep a)⁻¹ • (symTwoRep a • y₀) := by rw [ha]
            _ = y₀ := inv_smul_smul _ _ }
    have hH_y₀_closed : IsClosed (H_y₀ : Set slPm2Subgroup) := by
      have heq : (H_y₀ : Set slPm2Subgroup) = {g : slPm2Subgroup | Δ g = 0} := by
        ext g
        change symTwoRep g • y₀ = y₀ ↔ Δ g = 0
        refine ⟨fun hg ↦ ?_, fun h0 ↦ ?_⟩
        · have hinv : (symTwoRep g)⁻¹ • y₀ = y₀ := by
            calc (symTwoRep g)⁻¹ • y₀ = (symTwoRep g)⁻¹ • (symTwoRep g • y₀) := by rw [hg]
              _ = y₀ := inv_smul_smul _ _
          simp [Δ, hinv]
        · by_contra hne
          have hinv : (symTwoRep g)⁻¹ • y₀ ≠ y₀ := fun he ↦ hne (by
            calc symTwoRep g • y₀ = symTwoRep g • ((symTwoRep g)⁻¹ • y₀) := by rw [he]
              _ = y₀ := smul_inv_smul _ _)
          exact (hy₀_min _ hinv).ne (sub_eq_zero.mp h0).symm
      rw [heq]; exact isClosed_eq hΔ_cont continuous_const
    have hsupp_y₀ : ν.support ⊆ (H_y₀ : Set slPm2Subgroup) :=
      Measure.support_subset_of_isClosed hH_y₀_closed (by
        filter_upwards [hae0] with g hg; change symTwoRep g • y₀ = y₀
        by_contra hne
        have hinv : (symTwoRep g)⁻¹ • y₀ ≠ y₀ := fun he ↦ hne (by
          calc symTwoRep g • y₀ = symTwoRep g • ((symTwoRep g)⁻¹ • y₀) := by rw [he]
            _ = y₀ := smul_inv_smul _ _)
        exact (hy₀_min _ hinv).ne (sub_eq_zero.mp hg).symm)
    have hG_le : closedGeneratedSubgroup ν ≤ H_y₀ := by
      rw [closedGeneratedSubgroup_def]
      exact Subgroup.topologicalClosure_minimal _
        ((Subgroup.closure_le H_y₀).mpr hsupp_y₀) hH_y₀_closed
    exact hnc (isCompact_of_isClosed_stabilizes_hypSpace (closedGeneratedSubgroup ν)
      (isClosed_closedGeneratedSubgroup ν) y₀ fun h hh ↦ hG_le hh)
  let P := iidPathMeasure ν
  let T := TauCeti.Probability.shift slPm2Subgroup
  have hcoc_int_P_prod : ∀ k : ℕ, Integrable
      (fun ωp : (ℕ → slPm2Subgroup) × ℙ ℝ (Fin 2 → ℝ) ↦
        slPm2Cocycle (ωp.1 k) ((matProd k ωp.1 : GL (Fin 2) ℝ) • ωp.2)) (P.prod μ) := fun k ↦
    ((integrable_log_norm_eval_iid ν hint k).comp_fst (ν := μ)).mono'
      (continuous_slPm2Cocycle.measurable.comp
        ((measurable_pi_apply k).comp measurable_fst |>.prodMk
          (continuous_slPm2_smul_proj.measurable.comp
            (((measurable_matProd k).comp measurable_fst).prodMk
              measurable_snd)))).aestronglyMeasurable
      (Eventually.of_forall fun ωp ↦ abs_slPm2Cocycle_le _ _)
  have hF_const : ∀ k : ℕ,
      ∫ ω : ℕ → slPm2Subgroup, ∫ p : ℙ ℝ (Fin 2 → ℝ),
        slPm2Cocycle (ω k) ((matProd k ω : GL (Fin 2) ℝ) • p) ∂μ ∂P = α := fun k ↦ by
    induction k with
    | zero =>
      have hmap0 : P.map (fun ω : ℕ → slPm2Subgroup ↦ ω 0) = ν :=
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) 0
      have hG_int : Integrable (fun g : slPm2Subgroup ↦
          ∫ p : ℙ ℝ (Fin 2 → ℝ), slPm2Cocycle g p ∂μ) ν :=
        ((hint.comp_fst (ν := μ)).mono' continuous_slPm2Cocycle.measurable.aestronglyMeasurable
          (Eventually.of_forall fun gp ↦ abs_slPm2Cocycle_le _ _)).integral_prod_left
      calc ∫ ω : ℕ → slPm2Subgroup, ∫ p : ℙ ℝ (Fin 2 → ℝ),
              slPm2Cocycle (ω 0) ((matProd 0 ω : GL (Fin 2) ℝ) • p) ∂μ ∂P
          = ∫ ω : ℕ → slPm2Subgroup, ∫ p : ℙ ℝ (Fin 2 → ℝ), slPm2Cocycle (ω 0) p ∂μ ∂P := by
              congr 1; funext ω; congr 1; funext p; simp [matProd]
        _ = ∫ g : slPm2Subgroup, ∫ p : ℙ ℝ (Fin 2 → ℝ), slPm2Cocycle g p ∂μ
              ∂(P.map (fun ω ↦ ω 0)) := by
              rw [integral_map (measurable_pi_apply 0).aemeasurable
                (hmap0 ▸ hG_int.aestronglyMeasurable)]
        _ = α := by rw [hmap0]
    | succ k ih =>
      let Ψ : (ℕ → slPm2Subgroup) → ℙ ℝ (Fin 2 → ℝ) → ℝ := fun ω' q ↦
        slPm2Cocycle (ω' k) ((matProd k ω' : GL (Fin 2) ℝ) • q)
      let G : slPm2Subgroup × (ℕ → slPm2Subgroup) → ℝ := fun gω' ↦
        ∫ p : ℙ ℝ (Fin 2 → ℝ), Ψ gω'.2 ((gω'.1 : GL (Fin 2) ℝ) • p) ∂μ
      have hprod3 : Integrable
          (fun x : (slPm2Subgroup × (ℕ → slPm2Subgroup)) × ℙ ℝ (Fin 2 → ℝ) ↦
            Ψ x.1.2 ((x.1.1 : GL (Fin 2) ℝ) • x.2)) ((ν.prod P).prod μ) := by
        have hact3 : Measurable
            (fun x : (slPm2Subgroup × (ℕ → slPm2Subgroup)) × ℙ ℝ (Fin 2 → ℝ) ↦
              (x.1.2 k, (matProd k x.1.2 : GL (Fin 2) ℝ) • ((x.1.1 : GL (Fin 2) ℝ) • x.2))) :=
          ((measurable_pi_apply k).comp (measurable_snd.comp measurable_fst)).prodMk
            (continuous_slPm2_smul_proj.measurable.comp
              (((measurable_matProd k).comp (measurable_snd.comp measurable_fst)).prodMk
                (continuous_slPm2_smul_proj.measurable.comp
                  ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))
        exact ((integrable_log_norm_eval_iid ν hint k).comp_snd (μ := ν) |>.comp_fst
          (ν := μ)).mono' (continuous_slPm2Cocycle.measurable.comp hact3).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ abs_slPm2Cocycle_le _ _)
      have hG_int := hprod3.integral_prod_left
      have hhead := iidPathMeasure_map_head_tail ν
      have hstep_eq : (fun ω : ℕ → slPm2Subgroup ↦
            ∫ p : ℙ ℝ (Fin 2 → ℝ),
              slPm2Cocycle (ω (k + 1)) ((matProd (k + 1) ω : GL (Fin 2) ℝ) • p) ∂μ) =
          fun ω ↦ G (ω 0, T ω) := funext fun ω ↦ by
        dsimp only [G, Ψ]; congr 1; funext p; rw [matProd_succ_right]
        change slPm2Cocycle ((T ω) k)
          (((matProd k (T ω) : GL (Fin 2) ℝ) * (ω 0 : GL (Fin 2) ℝ)) • p) =
          slPm2Cocycle ((T ω) k) ((matProd k (T ω) : GL (Fin 2) ℝ) • ((ω 0 : GL (Fin 2) ℝ) • p))
        rw [mul_smul]
      rw [hstep_eq, ← integral_map ((measurable_pi_apply 0).prodMk
          TauCeti.Probability.measurable_shift).aemeasurable (hhead ▸ hG_int.aestronglyMeasurable),
        hhead, integral_prod_symm G hG_int]
      have hstat_ω : ∀ ω' : ℕ → slPm2Subgroup,
          ∫ g : slPm2Subgroup, G (g, ω') ∂ν = ∫ p : ℙ ℝ (Fin 2 → ℝ), Ψ ω' p ∂μ := fun ω' ↦
        ((isRandomWalkStationary_iff_forall_continuousMap.mp hstat)
          ⟨Ψ ω', (continuous_slPm2Cocycle_snd (ω' k)).comp
            (continuous_const_smul (matProd k ω' : GL (Fin 2) ℝ))⟩).symm
      simp_rw [hstat_ω]; exact ih
  obtain ⟨hfek, -⟩ := iidTopLyapunovExponent_eq_iInf_and_ae_tendsto ν hint
  have hle_iInf : α ≤ iidTopLyapunovExponent ν := by
    rw [hfek]
    refine le_ciInf fun n ↦ ?_
    have hn_pos : (0 : ℝ) < n.1 := Nat.cast_pos.mpr (Set.mem_Ici.mp n.2)
    have hsum_alpha : (n.1 : ℝ) * α =
        ∫ ω : ℕ → slPm2Subgroup, ∫ p : ℙ ℝ (Fin 2 → ℝ),
          slPm2Cocycle (matProd n.1 ω) p ∂μ ∂P := by
      have hsum : (n.1 : ℝ) * α = ∑ k ∈ Finset.range n.1,
          ∫ ω : ℕ → slPm2Subgroup, ∫ p : ℙ ℝ (Fin 2 → ℝ),
            slPm2Cocycle (ω k) ((matProd k ω : GL (Fin 2) ℝ) • p) ∂μ ∂P := by
        simp_rw [hF_const]; simp [Finset.sum_const, nsmul_eq_mul]
      have hint_term : ∀ k ∈ Finset.range n.1, Integrable (fun ω : ℕ → slPm2Subgroup ↦
          ∫ p : ℙ ℝ (Fin 2 → ℝ),
            slPm2Cocycle (ω k) ((matProd k ω : GL (Fin 2) ℝ) • p) ∂μ) P := fun k _ ↦
        (hcoc_int_P_prod k).integral_prod_left
      rw [hsum, ← integral_finsetSum _ hint_term]
      congr 1; funext ω
      have hint_in : ∀ k ∈ Finset.range n.1, Integrable (fun p : ℙ ℝ (Fin 2 → ℝ) ↦
          slPm2Cocycle (ω k) ((matProd k ω : GL (Fin 2) ℝ) • p)) μ := fun k _ ↦
        ((continuous_slPm2Cocycle_snd (ω k)).comp
          (continuous_const_smul (matProd k ω : GL (Fin 2) ℝ))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← integral_finsetSum _ hint_in]
      congr 1; funext p; exact (slPm2Cocycle_matProd n.1 ω p).symm
    have hint_matProd_P : Integrable (fun ω : ℕ → slPm2Subgroup ↦
        ∫ p : ℙ ℝ (Fin 2 → ℝ), slPm2Cocycle (matProd n.1 ω) p ∂μ) P := by
      have hsum_eq : (fun ωp : (ℕ → slPm2Subgroup) × ℙ ℝ (Fin 2 → ℝ) ↦
          slPm2Cocycle (matProd n.1 ωp.1) ωp.2) = fun ωp ↦ ∑ k ∈ Finset.range n.1,
            slPm2Cocycle (ωp.1 k) ((matProd k ωp.1 : GL (Fin 2) ℝ) • ωp.2) :=
        funext fun ωp ↦ slPm2Cocycle_matProd n.1 ωp.1 ωp.2
      have hint_sum : Integrable (fun ωp : (ℕ → slPm2Subgroup) × ℙ ℝ (Fin 2 → ℝ) ↦
          ∑ k ∈ Finset.range n.1,
            slPm2Cocycle (ωp.1 k) ((matProd k ωp.1 : GL (Fin 2) ℝ) • ωp.2)) (P.prod μ) :=
        integrable_finsetSum _ fun k _ ↦ hcoc_int_P_prod k
      rw [← hsum_eq] at hint_sum
      exact hint_sum.integral_prod_left
    have hlog_coc_int : Integrable (fun ω : ℕ → slPm2Subgroup ↦
        MeasureTheory.logOperatorCocycle T (fun ω' ↦ slPm2EuclideanCLE (ω' 0)) n.1 ω) P := by
      have hmp := (Measure.ergodic_shift_infinitePi_const ν).toMeasurePreserving
      have hA_meas : AEStronglyMeasurable (fun ω : ℕ → slPm2Subgroup ↦
          (slPm2EuclideanCLE (ω 0) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) P :=
        (continuous_slPm2EuclideanCLE.measurable.comp (measurable_pi_apply 0)).aestronglyMeasurable
      have hint_symm : Integrable (fun ω : ℕ → slPm2Subgroup ↦
          Real.log ‖((slPm2EuclideanCLE (ω 0)).symm :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖) P := by
        simpa only [norm_slPm2EuclideanCLE_symm] using integrable_log_norm_eval_iid ν hint 0
      exact hmp.integrable_logOperatorCocycle hA_meas (integrable_log_norm_eval_iid ν hint 0)
        hint_symm n.1
    have hupper : ∫ ω : ℕ → slPm2Subgroup, ∫ p : ℙ ℝ (Fin 2 → ℝ),
          slPm2Cocycle (matProd n.1 ω) p ∂μ ∂P ≤
        ∫ ω : ℕ → slPm2Subgroup,
          MeasureTheory.logOperatorCocycle T (fun ω' ↦ slPm2EuclideanCLE (ω' 0)) n.1 ω ∂P := by
      refine integral_mono hint_matProd_P hlog_coc_int fun ω ↦ ?_
      calc ∫ p : ℙ ℝ (Fin 2 → ℝ), slPm2Cocycle (matProd n.1 ω) p ∂μ
          ≤ ∫ _ : ℙ ℝ (Fin 2 → ℝ),
              MeasureTheory.logOperatorCocycle T (fun ω' ↦ slPm2EuclideanCLE (ω' 0)) n.1 ω ∂μ :=
            integral_mono ((continuous_slPm2Cocycle_snd _).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              (integrable_const _) (fun p ↦ slPm2Cocycle_matProd_le_logOperatorCocycle n.1 ω p)
        _ = MeasureTheory.logOperatorCocycle T (fun ω' ↦ slPm2EuclideanCLE (ω' 0)) n.1 ω := by
            simp [smul_eq_mul]
    rw [← hsum_alpha] at hupper
    rw [← div_eq_inv_mul, le_div_iff₀ hn_pos]; linarith
  exact lt_of_lt_of_le hα_pos hle_iInf

/-- Contrapositive of Furstenberg's positivity theorem: if `log ‖g‖ ∈ L¹(ν)` and
`iidTopLyapunovExponent ν ≤ 0`, then either `closedGeneratedSubgroup ν` is compact or it preserves
a nonempty finite subset `F ⊆ ℙ ℝ (Fin 2 → ℝ)` of cardinality at most `2`. -/
theorem isCompact_or_exists_invariant_finset_of_iidTopLyapunovExponent_le_zero
    (ν : Measure slPm2Subgroup) [IsProbabilityMeasure ν]
    (hint : Integrable (fun g : slPm2Subgroup ↦
      Real.log ‖(slPm2EuclideanCLE g :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖) ν)
    (hle : iidTopLyapunovExponent ν ≤ 0) :
    IsCompact (closedGeneratedSubgroup ν : Set slPm2Subgroup) ∨
      ∃ F : Finset (ℙ ℝ (Fin 2 → ℝ)), F.Nonempty ∧ F.card ≤ 2 ∧
        ∀ h ∈ closedGeneratedSubgroup ν,
          ((h : GL (Fin 2) ℝ) • ·) '' (F : Set (ℙ ℝ (Fin 2 → ℝ))) = F := by
  by_cases hc : IsCompact (closedGeneratedSubgroup ν : Set slPm2Subgroup)
  · exact Or.inl hc
  · have hf : ∃ F : Finset (ℙ ℝ (Fin 2 → ℝ)), F.Nonempty ∧
        ∀ h ∈ closedGeneratedSubgroup ν,
          ((h : GL (Fin 2) ℝ) • ·) '' (F : Set (ℙ ℝ (Fin 2 → ℝ))) = F := by
      by_contra hnf
      exact (not_le_of_gt (iidTopLyapunovExponent_pos_of_noncompact_no_finite_invariant
        ν hint hc hnf)) hle
    obtain ⟨F, hF_ne, hF_inv⟩ := hf
    by_cases hle2 : F.card ≤ 2
    · exact Or.inr ⟨F, hF_ne, hle2, hF_inv⟩
    · exact Or.inl (isCompact_of_preserves_finset_three
        (closedGeneratedSubgroup ν) (by omega) hF_inv)

end FurstenbergPositivityTheorem

/-! ### 2. Positive witness and sharpness counterexamples -/

section Witnesses

private def matToSLPm2 (M : Matrix (Fin 2) (Fin 2) ℝ) (hdet : |M.det| = 1) : slPm2Subgroup :=
  ⟨((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr
    (fun h0 ↦ by simp [h0] at hdet))).unit, hdet⟩

private lemma coe_matToSLPm2 (M : Matrix (Fin 2) (Fin 2) ℝ) (hdet : |M.det| = 1) :
    ((matToSLPm2 M hdet : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = M := rfl

private def diagTwoMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, (2 : ℝ)⁻¹]]

private lemma diagTwoMat_det : |diagTwoMat.det| = 1 := by simp [diagTwoMat, Matrix.det_fin_two]

private def diagTwoSL : slPm2Subgroup := matToSLPm2 diagTwoMat diagTwoMat_det

private lemma diagTwoSL_inv_mat :
    (((diagTwoSL⁻¹ : slPm2Subgroup) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![(2 : ℝ)⁻¹, 0], ![0, 2]] := by
  change ((diagTwoSL.1⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = _
  rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diagTwoSL, coe_matToSLPm2, diagTwoMat, Matrix.det_fin_two, Matrix.adjugate_fin_two]

private lemma diagTwoSL_inv_ne : diagTwoSL⁻¹ ≠ diagTwoSL := fun h ↦ by
  have h00 := congrArg (fun g : slPm2Subgroup ↦
    ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
  rw [diagTwoSL_inv_mat] at h00
  simp only [diagTwoSL, coe_matToSLPm2, diagTwoMat, Matrix.of_apply, Matrix.cons_val_zero] at h00
  norm_num at h00

private def rotMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]

private lemma rotMat_det (θ : ℝ) : |(rotMat θ).det| = 1 := by
  have h : (rotMat θ).det = 1 := by
    simp only [rotMat, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; nlinarith [Real.cos_sq_add_sin_sq θ]
  simp [h]

private def rotSL (θ : ℝ) : slPm2Subgroup := matToSLPm2 (rotMat θ) (rotMat_det θ)

private lemma rotSL_pow (θ : ℝ) (n : ℕ) : rotSL θ ^ n = rotSL (n * θ) := by
  induction n with
  | zero =>
    apply Subtype.ext; apply Units.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [rotSL, coe_matToSLPm2, rotMat]
  | succ k ih =>
    rw [pow_succ, ih]; apply Subtype.ext; apply Units.ext
    change ((rotSL (k * θ) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
      ((rotSL θ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      ((rotSL (((k + 1 : ℕ) : ℝ) * θ) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
    simp only [rotSL, coe_matToSLPm2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add,
        add_mul] <;> ring

private lemma diagTwoMat_pow (n : ℕ) :
    ((diagTwoSL ^ n : slPm2Subgroup) : GL (Fin 2) ℝ).val 0 0 = (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    change (((diagTwoSL ^ k : slPm2Subgroup) : GL (Fin 2) ℝ).val *
      ((diagTwoSL : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, ih]
    simp [diagTwoSL, coe_matToSLPm2, diagTwoMat, pow_succ]

private lemma diagTwoSL_pow_apply (n : ℕ) (v : Fin 2 → ℝ) :
    ((diagTwoSL ^ n : slPm2Subgroup) : GL (Fin 2) ℝ).val *ᵥ v =
      ![(2 : ℝ) ^ n * v 0, ((2 : ℝ)⁻¹) ^ n * v 1] := by
  induction n generalizing v with
  | zero => ext i; fin_cases i <;> simp
  | succ k ih =>
    rw [pow_succ', Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ih]
    ext i; fin_cases i <;>
      simp [diagTwoSL, coe_matToSLPm2, diagTwoMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        pow_succ'] <;> ring

private lemma not_isCompact_of_diagTwoSL_mem {H : Subgroup slPm2Subgroup} (hD : diagTwoSL ∈ H) :
    ¬ IsCompact (H : Set slPm2Subgroup) := fun hcpt ↦ by
  have hcont : Continuous (fun g : slPm2Subgroup ↦
      ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0) :=
    (continuous_apply 0).comp ((continuous_apply 0).comp
      ((Units.continuous_val :
        Continuous (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)).comp
        continuous_subtype_val))
  obtain ⟨C, hC⟩ := (hcpt.image hcont).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hle : (2 : ℝ) ^ n ≤ C := by
    have h1 := hC ⟨diagTwoSL ^ n, H.pow_mem hD n, rfl⟩
    change ((diagTwoSL ^ n : slPm2Subgroup) : GL (Fin 2) ℝ).val 0 0 ≤ C at h1
    rwa [diagTwoMat_pow] at h1
  have h2n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
  linarith

private lemma integrable_log_norm_dirac_pair (a b : slPm2Subgroup) :
    Integrable (fun g : slPm2Subgroup ↦
      Real.log ‖(slPm2EuclideanCLE g :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) :=
  ((integrable_dirac eNorm_lt_top).smul_measure (by simp)).add_measure
    ((integrable_dirac eNorm_lt_top).smul_measure (by simp))

/-- Symmetric Bernoulli measure `ν = (1/2) δ_A + (1/2) δ_B` supported on `diag(2, 1/2)` and
rotation by `π / 3`. -/
def posWitnessMeasure : Measure slPm2Subgroup :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac diagTwoSL + (1 / 2 : ℝ≥0∞) • Measure.dirac (rotSL (Real.pi / 3))

@[simp]
lemma posWitnessMeasure_univ : posWitnessMeasure Set.univ = 1 := by
  simp only [posWitnessMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one]
  exact ENNReal.add_halves 1

/-- `posWitnessMeasure` is a Borel probability measure satisfying the hypothesis of Furstenberg's
positivity theorem, and therefore `0 < iidTopLyapunovExponent posWitnessMeasure`. -/
theorem posWitnessMeasure_pos :
    IsProbabilityMeasure posWitnessMeasure ∧ 0 < iidTopLyapunovExponent posWitnessMeasure := by
  have hprob : IsProbabilityMeasure posWitnessMeasure := ⟨posWitnessMeasure_univ⟩
  refine ⟨hprob, ?_⟩
  have hA_mem : diagTwoSL ∈ closedGeneratedSubgroup posWitnessMeasure := by
    refine support_subset_closedGeneratedSubgroup posWitnessMeasure ?_
    rw [Measure.support_eq_forall_isOpen]
    intro U hUa _; simp [posWitnessMeasure, hUa]
  have hB_mem : rotSL (Real.pi / 3) ∈ closedGeneratedSubgroup posWitnessMeasure := by
    refine support_subset_closedGeneratedSubgroup posWitnessMeasure ?_
    rw [Measure.support_eq_forall_isOpen]
    intro U hUb _; simp [posWitnessMeasure, hUb]
  have hnf : ¬ ∃ F : Finset (ℙ ℝ (Fin 2 → ℝ)), F.Nonempty ∧
      ∀ h ∈ closedGeneratedSubgroup posWitnessMeasure,
        ((h : GL (Fin 2) ℝ) • ·) '' (F : Set (ℙ ℝ (Fin 2 → ℝ))) = F := by
    rintro ⟨F, hF_ne, hF_inv⟩
    have hmem : ∀ h ∈ closedGeneratedSubgroup posWitnessMeasure, ∀ p ∈ F,
        (h : GL (Fin 2) ℝ) • p ∈ F := fun h hh p hp ↦ by
      rw [← Finset.mem_coe, ← hF_inv h hh]; exact ⟨p, hp, rfl⟩
    have haxes : ∀ p ∈ F, ∀ v : Fin 2 → ℝ, ∀ hv : v ≠ 0,
        p = Projectivization.mk ℝ v hv → v 0 = 0 ∨ v 1 = 0 := by
      intro p hp v hv hpv
      by_contra hboth; push Not at hboth
      have hsub : ∀ n : ℕ, (diagTwoSL ^ n : GL (Fin 2) ℝ) • Projectivization.mk ℝ v hv ∈ F :=
        fun n ↦ hpv ▸ hmem _ ((closedGeneratedSubgroup posWitnessMeasure).pow_mem hA_mem n) p hp
      have hinj : Function.Injective (fun n : ℕ ↦
          (diagTwoSL ^ n : GL (Fin 2) ℝ) • Projectivization.mk ℝ v hv) := fun m n hmn ↦ by
        dsimp only at hmn
        by_contra hne
        rw [Projectivization.smul_mk, Projectivization.smul_mk,
          Projectivization.mk_eq_mk_iff_detFinTwo_eq_zero,
          Projectivization.detFinTwo_def] at hmn
        change (((diagTwoSL ^ m : slPm2Subgroup) : GL (Fin 2) ℝ).val *ᵥ v) 0 *
            (((diagTwoSL ^ n : slPm2Subgroup) : GL (Fin 2) ℝ).val *ᵥ v) 1 -
          (((diagTwoSL ^ m : slPm2Subgroup) : GL (Fin 2) ℝ).val *ᵥ v) 1 *
            (((diagTwoSL ^ n : slPm2Subgroup) : GL (Fin 2) ℝ).val *ᵥ v) 0 = 0 at hmn
        rw [diagTwoSL_pow_apply, diagTwoSL_pow_apply] at hmn
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hmn
        have hfac : v 0 * v 1 * ((2 : ℝ) ^ m * ((2 : ℝ)⁻¹) ^ n - ((2 : ℝ)⁻¹) ^ m * (2 : ℝ) ^ n) =
            0 := by linarith
        rcases mul_eq_zero.mp hfac with h00 | hpow
        · rcases mul_eq_zero.mp h00 with h0 | h1
          · exact hboth.1 h0
          · exact hboth.2 h1
        · have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
          have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
          have hmul := congrArg (· * ((2 : ℝ) ^ m * (2 : ℝ) ^ n)) hpow
          rw [zero_mul, sub_mul, inv_pow] at hmul
          have heqpow : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (2 * n) := by
            have h1 : (2 : ℝ) ^ m * ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ m * (2 : ℝ) ^ n) =
                (2 : ℝ) ^ (2 * m) := by
              rw [show 2 * m = m + m by ring, pow_add]; field_simp [h2n]
            have h2 : ((2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ n * ((2 : ℝ) ^ m * (2 : ℝ) ^ n) =
                (2 : ℝ) ^ (2 * n) := by
              rw [show 2 * n = n + n by ring, pow_add]; field_simp [h2m]
            rw [inv_pow] at hmul
            linarith
          have hlt := (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective heqpow
          exact hne (by omega)
      have hrange_fin : ((fun n : ℕ ↦
          (diagTwoSL ^ n : GL (Fin 2) ℝ) • Projectivization.mk ℝ v hv) '' Set.univ).Finite :=
        F.finite_toSet.subset (Set.image_subset_iff.mpr fun n _ ↦ hsub n)
      exact Set.infinite_univ (hrange_fin.of_finite_image fun m _ n _ h ↦ hinj h)
    obtain ⟨p, hp⟩ := hF_ne
    induction p using Projectivization.ind with | h v hv =>
    have hBp : (rotSL (Real.pi / 3) : GL (Fin 2) ℝ) • Projectivization.mk ℝ v hv ∈ F :=
      hmem _ hB_mem _ hp
    rw [Projectivization.smul_mk] at hBp
    have h01 := haxes _ hBp _ _ rfl
    have hc0 : (1 / 2 : ℝ) * v 0 - (Real.sqrt 3 / 2) * v 1 = 0 ∨
        (Real.sqrt 3 / 2) * v 0 + (1 / 2 : ℝ) * v 1 = 0 := by
      simp only [rotSL, rotMat, Real.cos_pi_div_three, Real.sin_pi_div_three] at h01
      simpa [coe_matToSLPm2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using h01
    have hsq3_pos : 0 < Real.sqrt 3 := by positivity
    rcases haxes _ hp v hv rfl with hv0 | hv1
    · have hv1_ne : v 1 ≠ 0 := fun h1 ↦ hv (funext fun i ↦ by fin_cases i <;> [exact hv0; exact h1])
      rcases hc0 with h | h
      · exact hv1_ne (by nlinarith)
      · rw [hv0, mul_zero, zero_add] at h; exact hv1_ne (by linarith)
    · have hv0_ne : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i <;> [exact h0; exact hv1])
      rcases hc0 with h | h
      · rw [hv1, mul_zero, sub_zero] at h; exact hv0_ne (by linarith)
      · exact hv0_ne (by nlinarith)
  exact iidTopLyapunovExponent_pos_of_noncompact_no_finite_invariant posWitnessMeasure
    (integrable_log_norm_dirac_pair diagTwoSL (rotSL (Real.pi / 3)))
    (not_isCompact_of_diagTwoSL_mem hA_mem) hnf

/-- Point-mass measure at the rotation matrix `rotSL 1` by angle `1` radian. -/
def rotOneMeasure : Measure slPm2Subgroup := Measure.dirac (rotSL 1)

@[simp]
lemma rotOneMeasure_univ : rotOneMeasure Set.univ = 1 := by
  simp [rotOneMeasure]

private def so2Subgroup : Subgroup slPm2Subgroup where
  carrier := {g : slPm2Subgroup |
    ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
      ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [mem_ofPred_eq, Subgroup.coe_mul, Units.val_mul, Matrix.transpose_mul] at ha hb ⊢
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((a : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ,
      ha, Matrix.one_mul, hb]
  inv_mem' {a} ha := by
    simp only [mem_ofPred_eq, Subgroup.coe_inv] at ha ⊢
    have hinv_mat : (((a⁻¹ : slPm2Subgroup) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        ((a : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
      have hmul : (((a⁻¹ : slPm2Subgroup) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
          ((a : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
        change ((a.1⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * (a.1 : _) = 1
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      calc (((a⁻¹ : slPm2Subgroup) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
          = (((a⁻¹ : slPm2Subgroup) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
              (((a : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
                ((a : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)⁻¹) := by
              rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr a.1.det_ne_zero),
                Matrix.mul_one]
        _ = ((a : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ := by
              rw [← Matrix.mul_assoc, hmul, Matrix.one_mul]
        _ = ((a : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := Matrix.inv_eq_left_inv ha
    have h1 : ((a : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
        (((a⁻¹ : slPm2Subgroup) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      change (a.1 : Matrix (Fin 2) (Fin 2) ℝ) * ((a.1⁻¹ : GL (Fin 2) ℝ) : _) = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    change (((a⁻¹ : slPm2Subgroup) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
        (((a⁻¹ : slPm2Subgroup) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1
    rw [hinv_mat, Matrix.transpose_transpose]
    rwa [hinv_mat] at h1

private lemma norm_slPm2EuclideanCLE_eq_one_of_mem_so2 {g : slPm2Subgroup} (hg : g ∈ so2Subgroup) :
    ‖(slPm2EuclideanCLE g : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  refine le_antisymm ?_ (one_le_norm_slPm2EuclideanCLE g)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  let M : Matrix (Fin 2) (Fin 2) ℝ := ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
  have hsq : ‖slPm2EuclideanCLE g x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, slPm2EuclideanCLE_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    have h00 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ N 0 0) hg
    have h01 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ N 0 1) hg
    have h11 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ N 1 1) hg
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h00 h01 h11
    calc (M 0 0 * x.ofLp 0 + M 0 1 * x.ofLp 1) ^ 2 + (M 1 0 * x.ofLp 0 + M 1 1 * x.ofLp 1) ^ 2
        = (M 0 0 * M 0 0 + M 1 0 * M 1 0) * x.ofLp 0 ^ 2 +
            2 * (M 0 0 * M 0 1 + M 1 0 * M 1 1) * (x.ofLp 0 * x.ofLp 1) +
            (M 0 1 * M 0 1 + M 1 1 * M 1 1) * x.ofLp 1 ^ 2 := by ring
      _ = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by rw [h00, h01, h11]; ring
  have h := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
  exact le_of_eq h

/-- **Sharpness witness (noncompactness needed)**: `rotOneMeasure` generates a compact,
irreducible subgroup of `slPm2Subgroup` with top Lyapunov exponent `0`. -/
theorem rotOneMeasure_witness :
    IsProbabilityMeasure rotOneMeasure ∧
    IsCompact (closedGeneratedSubgroup rotOneMeasure : Set slPm2Subgroup) ∧
    (¬ ∃ F : Finset (ℙ ℝ (Fin 2 → ℝ)), F.Nonempty ∧
      ∀ h ∈ closedGeneratedSubgroup rotOneMeasure,
        ((h : GL (Fin 2) ℝ) • ·) '' (F : Set (ℙ ℝ (Fin 2 → ℝ))) = F) ∧
    iidTopLyapunovExponent rotOneMeasure = 0 := by
  have hprob : IsProbabilityMeasure rotOneMeasure := Measure.dirac.isProbabilityMeasure
  have hso2_closed : IsClosed (so2Subgroup : Set slPm2Subgroup) := by
    have hg : Continuous (fun g : slPm2Subgroup ↦
        ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) :=
      (Units.continuous_val :
        Continuous (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)).comp
        continuous_subtype_val
    exact isClosed_eq (hg.matrix_transpose.matrix_mul hg) continuous_const
  have hso2_cpt : IsCompact (so2Subgroup : Set slPm2Subgroup) := by
    refine isCompact_slPm2Subgroup_of_isClosed_bounded hso2_closed ⟨1, fun g hg i j ↦ ?_⟩
    have hjj := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M j j) hg
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq] at hjj
    have hsq : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j ^ 2 ≤ 1 := by
      have h0 : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 j ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 j)]
      have h1 : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 j ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 j)]
      fin_cases i <;> [exact h0; exact h1]
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
  have hR1_so2 : rotSL 1 ∈ so2Subgroup := by
    change (rotMat 1)ᵀ * rotMat 1 = 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two]
    · nlinarith [Real.cos_sq_add_sin_sq 1]
    · ring
    · ring
    · nlinarith [Real.cos_sq_add_sin_sq 1]
  have hG_le : closedGeneratedSubgroup rotOneMeasure ≤ so2Subgroup := by
    rw [closedGeneratedSubgroup_def]
    refine Subgroup.topologicalClosure_minimal _
      ((Subgroup.closure_le so2Subgroup).mpr fun g hg ↦ ?_) hso2_closed
    by_contra hnot
    exact (Measure.notMem_support_iff_exists.mpr
      ⟨{rotSL 1}ᶜ, isOpen_compl_singleton.mem_nhds (fun (h : g = rotSL 1) ↦
        hnot (by rwa [h])), by simp [rotOneMeasure]⟩) hg
  have hG_cpt : IsCompact (closedGeneratedSubgroup rotOneMeasure : Set slPm2Subgroup) :=
    hso2_cpt.of_isClosed_subset (isClosed_closedGeneratedSubgroup _) hG_le
  have hR1_mem : rotSL 1 ∈ closedGeneratedSubgroup rotOneMeasure := by
    refine support_subset_closedGeneratedSubgroup rotOneMeasure ?_
    rw [rotOneMeasure, Measure.support_eq_forall_isOpen]
    intro U hU _; simp [hU]
  have hnf : ¬ ∃ F : Finset (ℙ ℝ (Fin 2 → ℝ)), F.Nonempty ∧
      ∀ h ∈ closedGeneratedSubgroup rotOneMeasure,
        ((h : GL (Fin 2) ℝ) • ·) '' (F : Set (ℙ ℝ (Fin 2 → ℝ))) = F := by
    rintro ⟨F, ⟨p₀, hp₀⟩, hF_inv⟩
    have hmem : ∀ h ∈ closedGeneratedSubgroup rotOneMeasure, ∀ p ∈ F,
        (h : GL (Fin 2) ℝ) • p ∈ F := fun h hh p hp ↦ by
      rw [← Finset.mem_coe, ← hF_inv h hh]; exact ⟨p, hp, rfl⟩
    let φ : Fin (F.card + 1) → F := fun n ↦
      ⟨((rotSL 1 ^ n.1 : slPm2Subgroup) : GL (Fin 2) ℝ) • p₀,
        hmem _ ((closedGeneratedSubgroup rotOneMeasure).pow_mem hR1_mem n.1) p₀ hp₀⟩
    obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ (by simp)
    wlog hij : i.1 < j.1 generalizing i j
    · exact this j i hij_ne.symm hij_eq.symm
        (lt_of_le_of_ne (not_lt.mp hij) (Fin.val_ne_iff.mpr hij_ne).symm)
    let m : ℕ := j.1 - i.1
    have hm_pos : 0 < m := Nat.sub_pos_of_lt hij
    let p : ℙ ℝ (Fin 2 → ℝ) := ((rotSL 1 ^ i.1 : slPm2Subgroup) : GL (Fin 2) ℝ) • p₀
    have hfix : ((rotSL 1 ^ m : slPm2Subgroup) : GL (Fin 2) ℝ) • p = p := by
      have h1 : ((rotSL 1 ^ j.1 : slPm2Subgroup) : GL (Fin 2) ℝ) • p₀ =
          ((rotSL 1 ^ i.1 : slPm2Subgroup) : GL (Fin 2) ℝ) • p₀ :=
        (congrArg Subtype.val hij_eq).symm
      rw [show j.1 = m + i.1 by omega, pow_add, Subgroup.coe_mul, mul_smul] at h1
      exact h1
    revert hfix
    induction p using Projectivization.ind with | h v hv =>
    intro hfix
    have hrot_m : rotSL 1 ^ m = rotSL (m : ℝ) := by simpa [mul_one] using rotSL_pow 1 m
    rw [hrot_m, Projectivization.smul_mk,
      Projectivization.mk_eq_mk_iff_detFinTwo_eq_zero,
      Projectivization.detFinTwo_def] at hfix
    change ((((rotSL (m : ℝ) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) 0 * v 1 -
      (((rotSL (m : ℝ) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) 1 * v 0 = 0) at hfix
    have hv_sum : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by
      have h00 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have h11 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      fin_cases i <;> [exact h00; exact h11])
    have hdet_sin : (((rotSL (m : ℝ) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) 0 * v 1 -
        (((rotSL (m : ℝ) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) 1 * v 0 =
        -Real.sin (m : ℝ) * (v 0 ^ 2 + v 1 ^ 2) := by
      simp only [rotSL, coe_matToSLPm2, rotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hdet_sin] at hfix
    have hsin0 : Real.sin (m : ℝ) = 0 :=
      (mul_eq_zero.mp hfix).elim (fun h ↦ by linarith) (fun h ↦ False.elim (hv_sum h))
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
    have hk0 : k ≠ 0 := fun hz ↦ by
      rw [hz, Int.cast_zero, zero_mul] at hk; exact (Nat.cast_pos.mpr hm_pos).ne' hk.symm
    exact irrational_pi.ne_rat (m / k : ℚ)
      (by push_cast; rw [eq_div_iff (Int.cast_ne_zero.mpr hk0), mul_comm, hk])
  have hconst_0 : iidTopLyapunovExponent rotOneMeasure = 0 := by
    obtain ⟨hfek, -⟩ := iidTopLyapunovExponent_eq_iInf_and_ae_tendsto rotOneMeasure
      (MeasureTheory.integrable_dirac eNorm_lt_top)
    have hcoc_0 : ∀ n : ℕ, ∫ ω : ℕ → slPm2Subgroup,
          MeasureTheory.logOperatorCocycle (TauCeti.Probability.shift slPm2Subgroup)
            (fun ω' ↦ slPm2EuclideanCLE (ω' 0)) n ω ∂(iidPathMeasure rotOneMeasure) = 0 := by
      intro n
      have hae_const : ∀ᵐ ω ∂(iidPathMeasure rotOneMeasure), ∀ k : ℕ, ω k = rotSL 1 := by
        rw [ae_all_iff]; intro k
        have hmap : (iidPathMeasure rotOneMeasure).map (fun ω : ℕ → slPm2Subgroup ↦ ω k) =
            rotOneMeasure := Measure.infinitePi_map_eval (fun _ : ℕ ↦ rotOneMeasure) k
        rw [ae_iff, show {ω : ℕ → slPm2Subgroup | ¬ ω k = rotSL 1} =
            (fun ω ↦ ω k) ⁻¹' {rotSL 1}ᶜ from rfl,
          ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton _).compl, hmap,
          rotOneMeasure]
        simp
      have hae0 : (fun ω : ℕ → slPm2Subgroup ↦
          MeasureTheory.logOperatorCocycle (TauCeti.Probability.shift slPm2Subgroup)
            (fun ω' ↦ slPm2EuclideanCLE (ω' 0)) n ω) =ᵐ[iidPathMeasure rotOneMeasure]
          fun _ ↦ 0 := by
        filter_upwards [hae_const] with ω hω
        have hmem_so2 : matProd n ω ∈ so2Subgroup := by
          induction n with
          | zero => exact so2Subgroup.one_mem
          | succ k ih => rw [matProd]; exact so2Subgroup.mul_mem (hω k ▸ hR1_so2) ih
        rw [MeasureTheory.logOperatorCocycle_def, MeasureTheory.operatorCocycle_def,
          ← slPm2EuclideanCLE_matProd, norm_slPm2EuclideanCLE_eq_one_of_mem_so2 hmem_so2,
          Real.log_one]
      rw [integral_congr_ae hae0, integral_zero]
    rw [hfek]
    simp_rw [hcoc_0, mul_zero, ciInf_const]
  exact ⟨hprob, hG_cpt, hnf, hconst_0⟩

/-- Symmetric random walk `ν = (1/2) δ_D + (1/2) δ_{D⁻¹}` on diagonal matrices `diag(2, 1/2)`. -/
def diagRWMeasure : Measure slPm2Subgroup :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac diagTwoSL + (1 / 2 : ℝ≥0∞) • Measure.dirac diagTwoSL⁻¹

@[simp]
lemma diagRWMeasure_univ : diagRWMeasure Set.univ = 1 := by
  simp only [diagRWMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one]
  exact ENNReal.add_halves 1

/-- **Sharpness witness (irreducibility needed)**: `diagRWMeasure` generates a noncompact
subgroup of `slPm2Subgroup`, preserves a 2-point subset of `ℙ¹(ℝ)`, and has top Lyapunov
exponent `0`. -/
theorem diagRWMeasure_witness :
    IsProbabilityMeasure diagRWMeasure ∧
    ¬ IsCompact (closedGeneratedSubgroup diagRWMeasure : Set slPm2Subgroup) ∧
    (∃ F : Finset (ℙ ℝ (Fin 2 → ℝ)), F.Nonempty ∧ F.card ≤ 2 ∧
      ∀ h ∈ closedGeneratedSubgroup diagRWMeasure,
        ((h : GL (Fin 2) ℝ) • ·) '' (F : Set (ℙ ℝ (Fin 2 → ℝ))) = F) ∧
    iidTopLyapunovExponent diagRWMeasure = 0 := by
  classical
  have hprob : IsProbabilityMeasure diagRWMeasure := ⟨diagRWMeasure_univ⟩
  have hD_mem : diagTwoSL ∈ closedGeneratedSubgroup diagRWMeasure := by
    refine support_subset_closedGeneratedSubgroup diagRWMeasure ?_
    rw [Measure.support_eq_forall_isOpen]
    intro U hU _; simp [diagRWMeasure, hU]
  have hnc := not_isCompact_of_diagTwoSL_mem hD_mem
  let p0 : ℙ ℝ (Fin 2 → ℝ) :=
    Projectivization.mk ℝ ![1, 0] (fun h ↦ by have := congrFun h 0; norm_num at this)
  let p1 : ℙ ℝ (Fin 2 → ℝ) :=
    Projectivization.mk ℝ ![0, 1] (fun h ↦ by have := congrFun h 1; norm_num at this)
  let H_diag : Subgroup slPm2Subgroup :=
    { carrier := {g : slPm2Subgroup |
        ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 ∧
        ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0}
      one_mem' := by simp
      mul_mem' {a b} ha hb := by
        simp only [mem_ofPred_eq, Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply,
          Fin.sum_univ_two] at ha hb ⊢
        exact ⟨by rw [ha.1, hb.1, mul_zero, zero_mul, add_zero],
          by rw [ha.2, hb.2, mul_zero, zero_mul, add_zero]⟩
      inv_mem' {a} ha := by
        simp only [mem_ofPred_eq, Subgroup.coe_inv] at ha ⊢
        have hinv_eq : (((a⁻¹ : slPm2Subgroup) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
            ((a : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det⁻¹ •
              ((a : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).adjugate := by
          change ((a.1⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = _
          rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
        change (((a⁻¹ : slPm2Subgroup) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 ∧
          (((a⁻¹ : slPm2Subgroup) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0
        rw [hinv_eq]; simp [Matrix.adjugate_fin_two, ha.1, ha.2] }
  have hH_diag_closed : IsClosed (H_diag : Set slPm2Subgroup) := by
    have hg : Continuous (fun g : slPm2Subgroup ↦
        ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) :=
      (Units.continuous_val :
        Continuous (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)).comp
        continuous_subtype_val
    exact (isClosed_eq ((continuous_apply 1).comp ((continuous_apply 0).comp hg))
        continuous_const).inter
      (isClosed_eq ((continuous_apply 0).comp ((continuous_apply 1).comp hg))
        continuous_const)
  have hD_diag : diagTwoSL ∈ H_diag := by simp [H_diag, diagTwoSL, coe_matToSLPm2, diagTwoMat]
  have hG_le : closedGeneratedSubgroup diagRWMeasure ≤ H_diag := by
    rw [closedGeneratedSubgroup_def]
    refine Subgroup.topologicalClosure_minimal _
      ((Subgroup.closure_le H_diag).mpr fun g hg ↦ ?_) hH_diag_closed
    have hsub : diagRWMeasure.support ⊆ {diagTwoSL, diagTwoSL⁻¹} := by
      rw [diagRWMeasure, Measure.support_add]
      rintro x (hx | hx)
      · left; by_contra hne
        exact (Measure.notMem_support_iff_exists.mpr
          ⟨{diagTwoSL}ᶜ, isOpen_compl_singleton.mem_nhds hne, by simp⟩) hx
      · right; by_contra hne
        exact (Measure.notMem_support_iff_exists.mpr
          ⟨{diagTwoSL⁻¹}ᶜ, isOpen_compl_singleton.mem_nhds hne, by simp⟩) hx
    rcases hsub hg with rfl | rfl
    · exact hD_diag
    · exact H_diag.inv_mem hD_diag
  have hF_inv : ∃ F : Finset (ℙ ℝ (Fin 2 → ℝ)), F.Nonempty ∧ F.card ≤ 2 ∧
      ∀ h ∈ closedGeneratedSubgroup diagRWMeasure,
        ((h : GL (Fin 2) ℝ) • ·) '' (F : Set (ℙ ℝ (Fin 2 → ℝ))) = F := by
    refine ⟨{p0, p1}, ⟨p0, by simp⟩, Finset.card_le_two, fun h hh ↦ ?_⟩
    have hh_diag := hG_le hh
    have hp0_fix : (h : GL (Fin 2) ℝ) • p0 = p0 := by
      dsimp only [p0]
      rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff_detFinTwo_eq_zero,
        Projectivization.detFinTwo_def]
      simp [hh_diag.2]
    have hp1_fix : (h : GL (Fin 2) ℝ) • p1 = p1 := by
      dsimp only [p1]
      rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff_detFinTwo_eq_zero,
        Projectivization.detFinTwo_def]
      simp [hh_diag.1]
    ext x; simp [hp0_fix, hp1_fix]
  have hexp0 : iidTopLyapunovExponent diagRWMeasure = 0 := by
    have hint := integrable_log_norm_dirac_pair diagTwoSL diagTwoSL⁻¹
    obtain ⟨hfek, -⟩ := iidTopLyapunovExponent_eq_iInf_and_ae_tendsto diagRWMeasure hint
    have hge0 : 0 ≤ iidTopLyapunovExponent diagRWMeasure := by
      rw [hfek]; refine le_ciInf fun n ↦
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (integral_nonneg fun ω ↦ ?_)
      rw [MeasureTheory.logOperatorCocycle_def, MeasureTheory.operatorCocycle_def,
        ← slPm2EuclideanCLE_matProd]
      exact Real.log_nonneg (one_le_norm_slPm2EuclideanCLE _)
    have hle0 : iidTopLyapunovExponent diagRWMeasure ≤ 0 := by
      let P := iidPathMeasure diagRWMeasure
      let X : ℕ → (ℕ → slPm2Subgroup) → ℝ := fun k ω ↦ if ω k = diagTwoSL then 1 else -1
      have hX_meas : ∀ k, Measurable (X k) := fun k ↦
        Measurable.ite ((measurableSet_singleton diagTwoSL).preimage (measurable_pi_apply k))
          measurable_const measurable_const
      let f : slPm2Subgroup → ℝ := fun g ↦ if g = diagTwoSL then 1 else -1
      have hf_meas : Measurable f :=
        Measurable.ite (measurableSet_singleton diagTwoSL) measurable_const measurable_const
      have hf_mean0 : ∫ g, f g ∂diagRWMeasure = 0 := by
        rw [diagRWMeasure,
          integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure (by simp))
            ((integrable_dirac eNorm_lt_top).smul_measure (by simp)),
          integral_smul_measure, integral_smul_measure, integral_dirac f diagTwoSL,
          integral_dirac f diagTwoSL⁻¹]
        simp [f, diagTwoSL_inv_ne]
      have hX_cross0 : ∀ j k : ℕ, j ≠ k → ∫ ω, X j ω * X k ω ∂P = 0 := fun j k hjk ↦ by
        have hmap : P.map (fun ω : ℕ → slPm2Subgroup ↦ (ω j, ω k)) =
            diagRWMeasure.prod diagRWMeasure := Measure.infinitePi_map_eval_prod hjk
        have hint_fg : Integrable (fun gp : slPm2Subgroup × slPm2Subgroup ↦ f gp.1 * f gp.2)
            (diagRWMeasure.prod diagRWMeasure) :=
          Integrable.of_bound ((hf_meas.comp measurable_fst).mul
            (hf_meas.comp measurable_snd)).aestronglyMeasurable 1 (Eventually.of_forall fun gp ↦ by
              dsimp only [f]; split_ifs <;> norm_num)
        have hm := integral_map (f := fun gp : slPm2Subgroup × slPm2Subgroup ↦ f gp.1 * f gp.2)
          ((measurable_pi_apply j : Measurable fun ω : ℕ → slPm2Subgroup ↦ ω j).prodMk
            (measurable_pi_apply k : Measurable fun ω : ℕ → slPm2Subgroup ↦ ω k)).aemeasurable
          (hmap ▸ hint_fg.aestronglyMeasurable)
        have hzero : ∫ gp : slPm2Subgroup × slPm2Subgroup, f gp.1 * f gp.2
              ∂(diagRWMeasure.prod diagRWMeasure) = 0 := by
          rw [integral_prod _ hint_fg]
          simp_rw [integral_const_mul, hf_mean0, mul_zero, integral_zero]
        rw [hmap, hzero] at hm
        exact hm.symm
      have hSn_sq : ∀ n : ℕ, ∫ ω, (∑ k ∈ Finset.range n, X k ω) ^ 2 ∂P = (n : ℝ) := fun n ↦ by
        have hint_jk : ∀ j k : ℕ, Integrable (fun ω ↦ X j ω * X k ω) P := fun j k ↦
          Integrable.of_bound ((hX_meas j).mul (hX_meas k)).aestronglyMeasurable 1
            (Eventually.of_forall fun ω ↦ by dsimp only [X]; split_ifs <;> norm_num)
        have hsum_sq : ∀ ω : ℕ → slPm2Subgroup, (∑ k ∈ Finset.range n, X k ω) ^ 2 =
            ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, X j ω * X k ω := fun ω ↦ by
          rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
        simp_rw [hsum_sq]
        rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_jk j k]
        have hrow : ∀ j ∈ Finset.range n,
            ∫ ω, ∑ k ∈ Finset.range n, X j ω * X k ω ∂P = 1 := fun j hj ↦ by
          rw [integral_finsetSum _ fun k _ ↦ hint_jk j k, Finset.sum_eq_single j]
          · simp_rw [show ∀ ω, X j ω * X j ω = 1 from fun ω ↦ by
                dsimp only [X]; split_ifs <;> norm_num]
            simp
          · exact fun k _ hkj ↦ hX_cross0 j k hkj.symm
          · exact fun hnj ↦ False.elim (hnj hj)
        rw [Finset.sum_congr rfl hrow]; simp [Finset.sum_const, nsmul_eq_mul]
      have hae_supp : ∀ᵐ ω ∂P, ∀ k : ℕ, ω k = diagTwoSL ∨ ω k = diagTwoSL⁻¹ := by
        rw [ae_all_iff]; intro k
        have hmap : P.map (fun ω : ℕ → slPm2Subgroup ↦ ω k) = diagRWMeasure :=
          Measure.infinitePi_map_eval (fun _ : ℕ ↦ diagRWMeasure) k
        have hms : MeasurableSet ({diagTwoSL, diagTwoSL⁻¹} : Set slPm2Subgroup) :=
          (measurableSet_singleton diagTwoSL⁻¹).insert diagTwoSL
        rw [ae_iff, show {ω : ℕ → slPm2Subgroup | ¬(ω k = diagTwoSL ∨ ω k = diagTwoSL⁻¹)} =
            (fun ω ↦ ω k) ⁻¹' ({diagTwoSL, diagTwoSL⁻¹}ᶜ) from by ext ω; simp,
          ← Measure.map_apply (measurable_pi_apply k) hms.compl, hmap]
        simp [diagRWMeasure]
      have hlog_bound_n : ∀ n : Set.Ici (1 : ℕ),
          iidTopLyapunovExponent diagRWMeasure ≤ Real.log 2 / Real.sqrt (n.1 : ℝ) := fun n ↦ by
        have hn_pos : (0 : ℝ) < n.1 := Nat.cast_pos.mpr (Set.mem_Ici.mp n.2)
        have hle_n : iidTopLyapunovExponent diagRWMeasure ≤ (n.1 : ℝ)⁻¹ * ∫ ω,
            MeasureTheory.logOperatorCocycle (TauCeti.Probability.shift slPm2Subgroup)
              (fun ω' ↦ slPm2EuclideanCLE (ω' 0)) n.1 ω ∂P := by
          rw [hfek]
          exact ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact mul_nonneg (inv_nonneg.mpr
            (Nat.cast_nonneg _)) (integral_nonneg fun ω ↦ by
              rw [MeasureTheory.logOperatorCocycle_def, MeasureTheory.operatorCocycle_def,
                ← slPm2EuclideanCLE_matProd]
              exact Real.log_nonneg (one_le_norm_slPm2EuclideanCLE _))⟩ n
        have hae_coc : ∀ᵐ ω ∂P,
            MeasureTheory.logOperatorCocycle (TauCeti.Probability.shift slPm2Subgroup)
              (fun ω' ↦ slPm2EuclideanCLE (ω' 0)) n.1 ω ≤
              |∑ k ∈ Finset.range n.1, X k ω| * Real.log 2 := by
          filter_upwards [hae_supp] with ω hω
          have hmat_pow : ∀ m : ℕ,
              ((matProd m ω : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
                Matrix.of ![![((2 : ℝ) ^ (∑ k ∈ Finset.range m, X k ω)), 0],
                  ![0, (2 : ℝ) ^ (-(∑ k ∈ Finset.range m, X k ω))]] := fun m ↦ by
            induction m with
            | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [matProd]
            | succ k ih =>
              rw [matProd, Subgroup.coe_mul, Units.val_mul, ih, Finset.sum_range_succ]
              rcases hω k with hk | hk
              · rw [hk, show X k ω = 1 from by simp [X, hk]]
                ext i j; fin_cases i <;> fin_cases j <;>
                  simp [diagTwoSL, coe_matToSLPm2, diagTwoMat, Matrix.mul_apply,
                    Fin.sum_univ_two, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                · ring_nf
                · simp [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
              · rw [hk, show X k ω = -1 from by simp [X, hk, diagTwoSL_inv_ne], diagTwoSL_inv_mat]
                ext i j; fin_cases i <;> fin_cases j <;>
                  simp [Matrix.mul_apply, Fin.sum_univ_two,
                    Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
                · ring_nf
          set S := ∑ k ∈ Finset.range n.1, X k ω
          have hle_b : ‖(slPm2EuclideanCLE (matProd n.1 ω) :
              EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ (2 : ℝ) ^ |S| := by
            refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
            have hsq : ‖slPm2EuclideanCLE (matProd n.1 ω) x‖ ^ 2 ≤ ((2 : ℝ) ^ |S| * ‖x‖) ^ 2 := by
              rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
                Fin.sum_univ_two, Fin.sum_univ_two]
              simp only [Real.norm_eq_abs, sq_abs, slPm2EuclideanCLE_apply, hmat_pow n.1,
                Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, zero_add]
              have h2S : ((2 : ℝ) ^ S) ^ 2 ≤ ((2 : ℝ) ^ |S|) ^ 2 := pow_le_pow_left₀ (by positivity)
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_abs_self S)) 2
              have h2mS : ((2 : ℝ) ^ (-S)) ^ 2 ≤ ((2 : ℝ) ^ |S|) ^ 2 :=
                pow_le_pow_left₀ (by positivity)
                  (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_abs S)) 2
              nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
            have h := Real.sqrt_le_sqrt hsq
            rwa [Real.sqrt_sq (norm_nonneg _),
              Real.sqrt_sq (mul_nonneg (by positivity) (norm_nonneg _))] at h
          rw [MeasureTheory.logOperatorCocycle_def, MeasureTheory.operatorCocycle_def,
            ← slPm2EuclideanCLE_matProd, ← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
          exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (one_le_norm_slPm2EuclideanCLE _)) hle_b
        have hSn_le : ∀ ω, |∑ k ∈ Finset.range n.1, X k ω| ≤ n.1 := fun ω ↦ by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          rw [Finset.sum_congr rfl fun k _ ↦
            (by dsimp only [X]; split_ifs <;> norm_num : |X k ω| = (1 : ℝ))]
          simp [Finset.sum_const, nsmul_eq_mul]
        have hSn_int : Integrable (fun ω ↦ |∑ k ∈ Finset.range n.1, X k ω|) P :=
          Integrable.of_bound
            (continuous_abs.measurable.comp
              (Finset.measurable_sum _ fun k _ ↦ hX_meas k)).aestronglyMeasurable
            n.1 (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hSn_le ω)
        have hSn_sq_int : Integrable (fun ω ↦ (∑ k ∈ Finset.range n.1, X k ω) ^ 2) P :=
          Integrable.of_bound
            (Measurable.pow_const (Finset.measurable_sum _ fun k _ ↦
              hX_meas k) 2).aestronglyMeasurable
            ((n.1 : ℝ) ^ 2) (Eventually.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hSn_le ω) 2)
        have hcs : (∫ ω, |∑ k ∈ Finset.range n.1, X k ω| ∂P) ^ 2 ≤ (n.1 : ℝ) := by
          set E := ∫ ω, |∑ k ∈ Finset.range n.1, X k ω| ∂P
          have hvar : 0 ≤ ∫ ω, (|∑ k ∈ Finset.range n.1, X k ω| - E) ^ 2 ∂P :=
            integral_nonneg fun ω ↦ sq_nonneg _
          have hexp : ∫ ω, (|∑ k ∈ Finset.range n.1, X k ω| - E) ^ 2 ∂P =
              ∫ ω, (∑ k ∈ Finset.range n.1, X k ω) ^ 2 ∂P - E ^ 2 := by
            have hpoly : (fun ω ↦ (|∑ k ∈ Finset.range n.1, X k ω| - E) ^ 2) =
                fun ω ↦ (∑ k ∈ Finset.range n.1, X k ω) ^ 2 -
                  (2 * E) * |∑ k ∈ Finset.range n.1, X k ω| + E ^ 2 := funext fun ω ↦ by
              rw [sub_sq, sq_abs]; ring
            have h12 : Integrable (fun ω ↦ (∑ k ∈ Finset.range n.1, X k ω) ^ 2 -
                (2 * E) * |∑ k ∈ Finset.range n.1, X k ω|) P :=
              hSn_sq_int.sub (hSn_int.const_mul (2 * E))
            rw [hpoly, integral_add h12 (integrable_const _),
              integral_sub hSn_sq_int (hSn_int.const_mul (2 * E)), integral_const_mul,
              integral_const]
            simp only [smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
            change ∫ ω, (∑ k ∈ Finset.range n.1, X k ω) ^ 2 ∂P - 2 * E * E + E ^ 2 = _
            ring
          rw [hexp, hSn_sq n.1] at hvar; linarith
        have hE_le : ∫ ω, |∑ k ∈ Finset.range n.1, X k ω| ∂P ≤ Real.sqrt (n.1 : ℝ) := by
          have h := Real.sqrt_le_sqrt hcs
          rwa [Real.sqrt_sq (integral_nonneg fun ω ↦ abs_nonneg _)] at h
        have hmp := (Measure.ergodic_shift_infinitePi_const diagRWMeasure).toMeasurePreserving
        have hA_meas : AEStronglyMeasurable (fun ω : ℕ → slPm2Subgroup ↦
            (slPm2EuclideanCLE (ω 0) :
              EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) P :=
          (continuous_slPm2EuclideanCLE.measurable.comp
            (measurable_pi_apply 0)).aestronglyMeasurable
        have hint0 := integrable_log_norm_eval_iid diagRWMeasure hint 0
        have hint_symm0 : Integrable (fun ω : ℕ → slPm2Subgroup ↦
            Real.log ‖((slPm2EuclideanCLE (ω 0)).symm :
              EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖) P := by
          simpa only [norm_slPm2EuclideanCLE_symm] using hint0
        have hint_coc := hmp.integrable_logOperatorCocycle hA_meas hint0 hint_symm0 n.1
        calc iidTopLyapunovExponent diagRWMeasure
            ≤ (n.1 : ℝ)⁻¹ * ∫ ω,
                MeasureTheory.logOperatorCocycle (TauCeti.Probability.shift slPm2Subgroup)
                  (fun ω' ↦ slPm2EuclideanCLE (ω' 0)) n.1 ω ∂P := hle_n
          _ ≤ (n.1 : ℝ)⁻¹ * ∫ ω, |∑ k ∈ Finset.range n.1, X k ω| * Real.log 2 ∂P :=
              mul_le_mul_of_nonneg_left (integral_mono_ae hint_coc
                (hSn_int.mul_const _) hae_coc) (by positivity)
          _ = (n.1 : ℝ)⁻¹ * ((∫ ω, |∑ k ∈ Finset.range n.1, X k ω| ∂P) * Real.log 2) := by
              rw [integral_mul_const]
          _ ≤ (n.1 : ℝ)⁻¹ * (Real.sqrt (n.1 : ℝ) * Real.log 2) := by
              gcongr
          _ = Real.log 2 / Real.sqrt (n.1 : ℝ) := by
              have hsq : Real.sqrt (n.1 : ℝ) ^ 2 = (n.1 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
              have hsqrt_pos : 0 < Real.sqrt (n.1 : ℝ) := Real.sqrt_pos.mpr hn_pos
              calc (n.1 : ℝ)⁻¹ * (Real.sqrt (n.1 : ℝ) * Real.log 2)
                  = (Real.sqrt (n.1 : ℝ) ^ 2)⁻¹ * (Real.sqrt (n.1 : ℝ) * Real.log 2) := by
                      rw [hsq]
                _ = Real.log 2 / Real.sqrt (n.1 : ℝ) := by field_simp [hsqrt_pos.ne']
      by_contra hpos; push Not at hpos
      have hpos' : 0 < iidTopLyapunovExponent diagRWMeasure := hpos
      obtain ⟨N, hN⟩ := exists_nat_gt ((Real.log 2 / iidTopLyapunovExponent diagRWMeasure) ^ 2)
      let M : Set.Ici (1 : ℕ) := ⟨max N 1, Set.mem_Ici.mpr (le_max_right _ _)⟩
      have hbound := hlog_bound_n M
      have hM_gt : (Real.log 2 / iidTopLyapunovExponent diagRWMeasure) ^ 2 < M.1 :=
        lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
      have hsqrt_gt : Real.log 2 / iidTopLyapunovExponent diagRWMeasure < Real.sqrt (M.1 : ℝ) := by
        have h := Real.sqrt_lt_sqrt (sq_nonneg _) hM_gt
        rcases le_or_gt 0 (Real.log 2 / iidTopLyapunovExponent diagRWMeasure) with h0 | h0
        · rwa [Real.sqrt_sq h0] at h
        · exact lt_of_lt_of_le h0 (Real.sqrt_nonneg _)
      have hsqrt_pos : 0 < Real.sqrt (M.1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hcontr : Real.log 2 / Real.sqrt (M.1 : ℝ) < iidTopLyapunovExponent diagRWMeasure := by
        rw [div_lt_iff₀ hsqrt_pos]; linarith [(div_lt_iff₀ hpos').mp hsqrt_gt]
      linarith
    exact le_antisymm hle0 hge0
  exact ⟨hprob, hnc, hF_inv, hexp0⟩

end Witnesses

end Dynamics
