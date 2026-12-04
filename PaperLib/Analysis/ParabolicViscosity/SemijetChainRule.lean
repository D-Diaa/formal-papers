module

public import PaperLib.Analysis.ParabolicViscosity.Semijet
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Monotone `C²` Scalar Chain Rule for Second-Order Semijets

Monotone `C²` scalar composition calculus (`v = ψ ∘ u` with `deriv ψ > 0`) for
`TauCeti.PDE.parabolicSuperjet1`, `TauCeti.PDE.parabolicSubjet1`, `TauCeti.PDE.ellipticSuperjet`,
`TauCeti.PDE.ellipticSubjet`, and their sequential closures, together with concrete `Fin 2`
non-vacuity witnesses on single-time parabolic superjets and subjets.

## Main declarations

* `TauCeti.PDE.mem_parabolicSuperjet1_comp_iff`,
  `TauCeti.PDE.mem_parabolicSubjet1_comp_iff`,
  `TauCeti.PDE.mem_parabolicSuperjet1Closure_comp_iff`,
  `TauCeti.PDE.mem_parabolicSubjet1Closure_comp_iff`.
* `TauCeti.PDE.mem_ellipticSuperjet_comp_iff`,
  `TauCeti.PDE.mem_ellipticSubjet_comp_iff`,
  `TauCeti.PDE.mem_ellipticSuperjetClosure_comp_iff`,
  `TauCeti.PDE.mem_ellipticSubjetClosure_comp_iff`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Matrix Metric Set
open scoped RealInnerProductSpace Topology

/-! ### Internal helpers -/

section ChainHelpers

variable {ι : Type*} [Fintype ι]

private lemma inner_toLp_mulVec_ch (X : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    ⟪WithLp.toLp 2 (X *ᵥ v.ofLp), v⟫ = v.ofLp ⬝ᵥ (X *ᵥ v.ofLp) := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]

private lemma inner_eq_dotProduct_ch (p v : EuclideanSpace ℝ ι) : ⟪p, v⟫ = p.ofLp ⬝ᵥ v.ofLp := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]

private lemma quad_vecMulVec_self (p v : EuclideanSpace ℝ ι) :
    v.ofLp ⬝ᵥ (Matrix.vecMulVec p.ofLp p.ofLp *ᵥ v.ofLp) = ⟪p, v⟫ ^ 2 := by
  rw [Matrix.vecMulVec_mulVec, dotProduct_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    ← inner_eq_dotProduct_ch, dotProduct_comm, ← inner_eq_dotProduct_ch, real_inner_comm v p, sq]

omit [Fintype ι] in
private lemma isSymm_vecMulVec_self (v : ι → ℝ) : (Matrix.vecMulVec v v).IsSymm := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

omit [Fintype ι] in
private lemma vecMulVec_neg_self (p : EuclideanSpace ℝ ι) :
    Matrix.vecMulVec (-p).ofLp (-p).ofLp = Matrix.vecMulVec p.ofLp p.ofLp := by
  ext i j; simp [Matrix.vecMulVec_apply]

omit [Fintype ι] in
private lemma isSymm_smul_iff_of_pos_ch {c : ℝ} (hc : 0 < c) {X : Matrix ι ι ℝ} :
    (c • X).IsSymm ↔ X.IsSymm :=
  ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using h.smul c⁻¹, fun h ↦ h.smul c⟩

private lemma abs_quad_le_ch (X : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    |v.ofLp ⬝ᵥ (X *ᵥ v.ofLp)| ≤ (∑ i, ∑ j, |X i j|) * ‖v‖ ^ 2 := by
  have hc : ∀ i : ι, |v.ofLp i| ≤ ‖v‖ := fun i ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  calc |v.ofLp ⬝ᵥ (X *ᵥ v.ofLp)|
      = |∑ i, ∑ j, X i j * (v.ofLp i * v.ofLp j)| := by
        congr 1; simp only [dotProduct, Matrix.mulVec]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ i, ∑ j, |X i j * (v.ofLp i * v.ofLp j)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, |X i j| * ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_mul, sq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hc i) (hc j) (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
    _ = (∑ i, ∑ j, |X i j|) * ‖v‖ ^ 2 := by simp only [← Finset.sum_mul]

private lemma mem_parabolicSuperjet1_iff_nhds_ch {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ} {X : Matrix ι ι ℝ} :
    (a, p, X) ∈ parabolicSuperjet1 Ω I u x₀ t₀ ↔ X.IsSymm ∧ ∀ ε > 0,
      ∀ᶠ q : EuclideanSpace ℝ ι × ℝ in 𝓝[Ω ×ˢ (I ∩ Iic t₀)] (x₀, t₀),
        u q.1 q.2 ≤ u x₀ t₀ + a * (q.2 - t₀) + ⟪p, q.1 - x₀⟫ +
          (1 / 2 : ℝ) * ((q.1 - x₀).ofLp ⬝ᵥ (X *ᵥ (q.1 - x₀).ofLp)) +
          ε * (t₀ - q.2 + ‖q.1 - x₀‖ ^ 2) := by
  rw [mem_parabolicSuperjet1_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦ ?_
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
  refine ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun q ⟨hqb, hx, ht, htle⟩ ↦ ?_⟩,
    fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun x hx t ht htle hdx hdt ↦ h (a := (x, t)) ⟨?_, hx, ht, htle⟩⟩⟩
  · rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr htle), neg_sub, max_lt_iff] at hqb
    exact h q.1 hx q.2 ht htle hqb.1 hqb.2
  · rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr htle), neg_sub]
    exact max_lt hdx hdt

private lemma mem_ellipticSuperjet_iff_parabolicSuperjet1_const_ch {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ} :
    (p, X) ∈ ellipticSuperjet Ω u x₀ ↔
      (0, p, X) ∈ parabolicSuperjet1 Ω {0} (fun x _ ↦ u x) x₀ 0 := by
  rw [mem_ellipticSuperjet_iff, mem_parabolicSuperjet1_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦ exists_congr fun δ ↦
    and_congr_right fun _ ↦ ⟨fun h x hx t ht _ hdx _ ↦ ?_, fun h x hx hdx ↦ ?_⟩
  · rcases ht with rfl; simpa using h x hx hdx
  · simpa using h x hx 0 rfl le_rfl hdx (by linarith)

private lemma mem_ellipticSubjet_iff_parabolicSubjet1_const_ch {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ} :
    (p, X) ∈ ellipticSubjet Ω u x₀ ↔
      (0, p, X) ∈ parabolicSubjet1 Ω {0} (fun x _ ↦ u x) x₀ 0 := by
  rw [mem_ellipticSubjet_iff_neg, mem_parabolicSubjet1_iff_neg]
  simpa using mem_ellipticSuperjet_iff_parabolicSuperjet1_const_ch (Ω := Ω) (u := -u) (x₀ := x₀)
    (p := -p) (X := -X)

private lemma mem_ellipticSuperjetClosure_iff_parabolicSuperjet1Closure_const_ch
    {Ω : Set (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι}
    {X : Matrix ι ι ℝ} :
    (p, X) ∈ ellipticSuperjetClosure Ω u x₀ ↔
      (0, p, X) ∈ parabolicSuperjet1Closure Ω {0} (fun x _ ↦ u x) x₀ 0 := by
  rw [mem_ellipticSuperjetClosure_iff, mem_parabolicSuperjet1Closure_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨xSeq, pSeq, XSeq, hxΩ, hjet, hx, hv, hp, hX⟩
    exact ⟨xSeq, fun _ ↦ 0, fun _ ↦ 0, pSeq, XSeq, hxΩ, fun _ ↦ rfl, fun _ ↦ le_rfl,
      fun n ↦ mem_ellipticSuperjet_iff_parabolicSuperjet1_const_ch.mp (hjet n),
      hx, tendsto_const_nhds, hv, tendsto_const_nhds, hp, hX⟩
  · rintro ⟨xSeq, _, _, pSeq, XSeq, hxΩ, ht0, _, hjet, hx, _, hv, _, hp, hX⟩
    exact ⟨xSeq, pSeq, XSeq, hxΩ,
      fun n ↦ mem_ellipticSuperjet_of_mem_parabolicSuperjet1 (ht0 n) (hjet n), hx, hv, hp, hX⟩

private lemma mem_ellipticSubjetClosure_iff_parabolicSubjet1Closure_const_ch
    {Ω : Set (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι}
    {X : Matrix ι ι ℝ} :
    (p, X) ∈ ellipticSubjetClosure Ω u x₀ ↔
      (0, p, X) ∈ parabolicSubjet1Closure Ω {0} (fun x _ ↦ u x) x₀ 0 := by
  rw [mem_ellipticSubjetClosure_iff_neg, mem_parabolicSubjet1Closure_iff_neg]
  simpa using mem_ellipticSuperjetClosure_iff_parabolicSuperjet1Closure_const_ch (Ω := Ω) (u := -u)
    (x₀ := x₀) (p := -p) (X := -X)

omit [Fintype ι] in
private lemma contDiffAt_two_real_taylor_eps {ψ : ℝ → ℝ} {u₀ : ℝ} (hψ : ContDiffAt ℝ 2 ψ u₀) :
    ∀ ε > 0, ∀ᶠ r in 𝓝 u₀,
      |ψ r - (ψ u₀ + deriv ψ u₀ * (r - u₀) +
        (1 / 2 : ℝ) * deriv (deriv ψ) u₀ * (r - u₀) ^ 2)| ≤ ε * (r - u₀) ^ 2 := by
  intro ε hε
  obtain ⟨r₀, hr₀, hr₀_cd⟩ := Metric.eventually_nhds_iff.mp (hψ.eventually (by simp))
  have hIcc_cd : ∀ z ∈ Icc (u₀ - r₀ / 2) (u₀ + r₀ / 2), ContDiffAt ℝ 2 ψ z := fun z hz ↦
    hr₀_cd (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2])
  obtain ⟨δ₁, hδ₁, hbound⟩ :=
    TauCeti.exists_pos_forall_abs_sub_taylorWithinEval_two_le hIcc_cd hε
  refine Metric.eventually_nhds_iff.mpr ⟨min (r₀ / 2) δ₁, lt_min (half_pos hr₀) hδ₁, fun r hr ↦ ?_⟩
  rw [Real.dist_eq] at hr
  have hlt := abs_lt.mp (hr.trans_le (min_le_left _ _))
  have hb := hbound u₀ ⟨by linarith, by linarith⟩ r ⟨by linarith, by linarith⟩
    (hr.trans_le (min_le_right _ _))
  rwa [TauCeti.taylorWithinEval_univ_two] at hb

omit [Fintype ι] in
private lemma exists_ball_strictMonoOn_of_contDiffAt_deriv_pos {ψ : ℝ → ℝ} {u₀ : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ u₀) (hpos : 0 < deriv ψ u₀) :
    ∃ ρ > 0, StrictMonoOn ψ (Ioo (u₀ - ρ) (u₀ + ρ)) := by
  have hd_cont : ContinuousAt (deriv ψ) u₀ := (hψ.derivWithin (m := 1) (by norm_num)).continuousAt
  obtain ⟨ρ, hρ, hρ_all⟩ := Metric.eventually_nhds_iff.mp
    ((hψ.eventually (by simp)).and (hd_cont.eventually (Ioi_mem_nhds hpos)))
  have hdist : ∀ z ∈ Ioo (u₀ - ρ) (u₀ + ρ), dist z u₀ < ρ := fun z hz ↦ by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2]
  exact ⟨ρ, hρ, strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun z hz ↦ (hρ_all (hdist z hz)).1.continuousAt.continuousWithinAt)
    (fun z hz ↦ (hρ_all (hdist z (by rwa [interior_Ioo] at hz))).2)⟩

omit [Fintype ι] in
private lemma neg_comp_derivs {ψ : ℝ → ℝ} {u₀ : ℝ} (hψ : ContDiffAt ℝ 2 ψ u₀) :
    ContDiffAt ℝ 2 (fun r ↦ -ψ (-r)) (-u₀) ∧
    deriv (fun r ↦ -ψ (-r)) (-u₀) = deriv ψ u₀ ∧
    deriv (deriv (fun r ↦ -ψ (-r))) (-u₀) = -deriv (deriv ψ) u₀ := by
  have h1 : ContDiffAt ℝ 2 (fun r ↦ -ψ (-r)) (-u₀) :=
    ((by simpa using hψ : ContDiffAt ℝ 2 ψ (-(-u₀))).comp (-u₀) contDiffAt_id.neg).neg
  have hd1 : deriv (fun r ↦ -ψ (-r)) (-u₀) = deriv ψ u₀ :=
    (((by simpa using (hψ.differentiableAt two_ne_zero).hasDerivAt :
      HasDerivAt ψ (deriv ψ u₀) (-(-u₀))).comp (-u₀) (hasDerivAt_neg (-u₀))).neg.deriv).trans
      (by ring)
  have hd2 : deriv (deriv (fun r ↦ -ψ (-r))) (-u₀) = -deriv (deriv ψ) u₀ := by
    have hev : deriv (fun r ↦ -ψ (-r)) =ᶠ[𝓝 (-u₀)] fun r ↦ deriv ψ (-r) := by
      filter_upwards [(continuous_neg.continuousAt.tendsto (x := -u₀)).eventually
        (by simpa using hψ.eventually (by simp))] with r hr
      exact ((hr.differentiableAt two_ne_zero).hasDerivAt.comp r
        (hasDerivAt_neg r)).neg.deriv.trans (by ring)
    rw [hev.deriv_eq]
    exact (((by simpa using ((hψ.derivWithin (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasDerivAt : HasDerivAt (deriv ψ) (deriv (deriv ψ) u₀) (-(-u₀))).comp
        (-u₀) (hasDerivAt_neg (-u₀))).deriv).trans (by ring)
  exact ⟨h1, hd1, hd2⟩

omit [Fintype ι] in
private lemma deriv_localInverse_eq {ψ : ℝ → ℝ} {u₀ : ℝ} (hψ : ContDiffAt ℝ 2 ψ u₀)
    (hpos : 0 < deriv ψ u₀) :
    let hstr := hψ.hasStrictDerivAt_deriv (by norm_num)
    let φ := hstr.localInverse ψ (deriv ψ u₀) u₀ hpos.ne'
    ContDiffAt ℝ 2 φ (ψ u₀) ∧ φ (ψ u₀) = u₀ ∧ deriv φ (ψ u₀) = (deriv ψ u₀)⁻¹ ∧
    deriv (deriv φ) (ψ u₀) = -deriv (deriv ψ) u₀ / (deriv ψ u₀) ^ 3 ∧
    (∀ᶠ r in 𝓝 u₀, φ (ψ r) = r) := by
  intro hstr φ
  have hφ_cd : ContDiffAt ℝ 2 φ (ψ u₀) :=
    hψ.to_localInverse (hstr.hasStrictFDerivAt_equiv hpos.ne').hasFDerivAt two_ne_zero
  have hφ_at : φ (ψ u₀) = u₀ := (hstr.hasStrictFDerivAt_equiv hpos.ne').localInverse_apply_image
  have hleft : ∀ᶠ r in 𝓝 u₀, φ (ψ r) = r := hstr.eventually_left_inverse hpos.ne'
  have hφ_d1 : deriv φ (ψ u₀) = (deriv ψ u₀)⁻¹ := (hstr.to_localInverse hpos.ne').hasDerivAt.deriv
  have hφ_d2 : deriv (deriv φ) (ψ u₀) = -deriv (deriv ψ) u₀ / (deriv ψ u₀) ^ 3 := by
    have hderiv_ev : ∀ᶠ r in 𝓝 u₀, deriv φ (ψ r) * deriv ψ r = 1 := by
      filter_upwards [hleft.eventually_nhds, hψ.eventually (by simp),
        hψ.continuousAt.tendsto.eventually (hφ_cd.eventually (by simp))] with r hr hψr hφr
      exact ((hφr.differentiableAt two_ne_zero).hasDerivAt.comp r
        (hψr.differentiableAt two_ne_zero).hasDerivAt).unique
          ((hasDerivAt_id r).congr_of_eventuallyEq hr)
    have ha :=
      ((hφ_cd.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt.comp u₀
        (hψ.differentiableAt two_ne_zero).hasDerivAt
    have hb := ((hψ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
    have heq := (ha.mul hb).unique ((hasDerivAt_const u₀ (1 : ℝ)).congr_of_eventuallyEq hderiv_ev)
    change deriv (deriv φ) (ψ u₀) * deriv ψ u₀ * deriv ψ u₀ +
      deriv φ (ψ u₀) * deriv (deriv ψ) u₀ = 0 at heq
    rw [hφ_d1] at heq; field_simp [hpos.ne'] at heq ⊢; linarith
  exact ⟨hφ_cd, hφ_at, hφ_d1, hφ_d2, hleft⟩

end ChainHelpers

/-! ### Monotone `C²` scalar chain rule -/

section MonotoneChainRule

variable {ι : Type*} [Fintype ι] {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
variable {ψ : ℝ → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ} {X : Matrix ι ι ℝ}

private lemma parabolicSuperjet1_comp_forward {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu_cont : ContinuousWithinAt (fun q : EuclideanSpace ℝ ι × ℝ ↦ u q.1 q.2)
      (Ω ×ˢ (I ∩ Iic t₀)) (x₀, t₀))
    (hψ : ContDiffAt ℝ 2 ψ (u x₀ t₀)) (hψ_pos : 0 < deriv ψ (u x₀ t₀))
    (h : (a, p, X) ∈ parabolicSuperjet1 Ω I u x₀ t₀) :
    (deriv ψ (u x₀ t₀) * a, deriv ψ (u x₀ t₀) • p,
      deriv ψ (u x₀ t₀) • X + deriv (deriv ψ) (u x₀ t₀) • Matrix.vecMulVec p.ofLp p.ofLp) ∈
      parabolicSuperjet1 Ω I (fun x t ↦ ψ (u x t)) x₀ t₀ := by
  set u₀ := u x₀ t₀; set ψ' := deriv ψ u₀; set ψ'' := deriv (deriv ψ) u₀
  rw [mem_parabolicSuperjet1_iff_nhds_ch] at h ⊢
  refine ⟨(h.1.smul ψ').add ((isSymm_vecMulVec_self p.ofLp).smul ψ''), fun ε hε ↦ ?_⟩
  obtain ⟨ρ, hρ, hmono⟩ := exists_ball_strictMonoOn_of_contDiffAt_deriv_pos hψ hψ_pos
  set ε₁ := ε / (3 * ψ'); set CX := ∑ i, ∑ j, |X i j|
  have hCX : 0 ≤ CX := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hε₁ : 0 < ε₁ := div_pos hε (by positivity)
  set Cη := |a| + (1 / 2 : ℝ) * CX + ε₁; set Csq := 2 * (‖p‖ ^ 2 + 2 * Cη ^ 2) + 1
  have hCη : 0 < Cη := by positivity
  have hCsq : 0 < Csq := by positivity
  let Sfn : EuclideanSpace ℝ ι × ℝ → ℝ := fun q ↦ t₀ - q.2 + ‖q.1 - x₀‖ ^ 2
  let ηfn : EuclideanSpace ℝ ι × ℝ → ℝ := fun q ↦
    a * (q.2 - t₀) + (1 / 2 : ℝ) * ((q.1 - x₀).ofLp ⬝ᵥ (X *ᵥ (q.1 - x₀).ofLp)) + ε₁ * Sfn q
  let hfn : EuclideanSpace ℝ ι × ℝ → ℝ := fun q ↦ ⟪p, q.1 - x₀⟫ + ηfn q
  have hS0 : Tendsto Sfn (𝓝[Ω ×ˢ (I ∩ Iic t₀)] (x₀, t₀)) (𝓝 0) := by
    have hc : ContinuousAt Sfn (x₀, t₀) :=
      ((continuous_const.sub continuous_snd).add
        ((continuous_fst.sub continuous_const).norm.pow 2)).continuousAt
    simpa [Sfn] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ω ×ˢ (I ∩ Iic t₀)))
  have hdx0 : Tendsto (fun q : EuclideanSpace ℝ ι × ℝ ↦ ‖q.1 - x₀‖)
      (𝓝[Ω ×ˢ (I ∩ Iic t₀)] (x₀, t₀)) (𝓝 0) := by
    have hc : ContinuousAt (fun q : EuclideanSpace ℝ ι × ℝ ↦ ‖q.1 - x₀‖) (x₀, t₀) :=
      ((continuous_fst.sub continuous_const).norm).continuousAt
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ω ×ˢ (I ∩ Iic t₀)))
  have hh0 : Tendsto (fun q ↦ u₀ + hfn q) (𝓝[Ω ×ˢ (I ∩ Iic t₀)] (x₀, t₀)) (𝓝 u₀) := by
    have hq0 : Tendsto (fun q : EuclideanSpace ℝ ι × ℝ ↦
        (q.1 - x₀).ofLp ⬝ᵥ (X *ᵥ (q.1 - x₀).ofLp))
        (𝓝[Ω ×ˢ (I ∩ Iic t₀)] (x₀, t₀)) (𝓝 0) :=
      squeeze_zero_norm (a := fun q : EuclideanSpace ℝ ι × ℝ ↦ CX * ‖q.1 - x₀‖ ^ 2)
        (fun q ↦ by rw [Real.norm_eq_abs]; exact abs_quad_le_ch X _)
        (by simpa only [mul_zero, zero_pow two_ne_zero] using (hdx0.pow 2).const_mul CX)
    have hp0 : Tendsto (fun q : EuclideanSpace ℝ ι × ℝ ↦ ⟪p, q.1 - x₀⟫)
        (𝓝[Ω ×ˢ (I ∩ Iic t₀)] (x₀, t₀)) (𝓝 0) :=
      squeeze_zero_norm (a := fun q : EuclideanSpace ℝ ι × ℝ ↦ ‖p‖ * ‖q.1 - x₀‖)
        (fun q ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm p _)
        (by simpa only [mul_zero] using hdx0.const_mul ‖p‖)
    have ht0 : Tendsto (fun q : EuclideanSpace ℝ ι × ℝ ↦ a * (q.2 - t₀))
        (𝓝[Ω ×ˢ (I ∩ Iic t₀)] (x₀, t₀)) (𝓝 0) := by
      have hc : ContinuousAt (fun q : EuclideanSpace ℝ ι × ℝ ↦ a * (q.2 - t₀)) (x₀, t₀) :=
        (continuous_const.mul (continuous_snd.sub continuous_const)).continuousAt
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ω ×ˢ (I ∩ Iic t₀)))
    have hfn0 : Tendsto hfn (𝓝[Ω ×ˢ (I ∩ Iic t₀)] (x₀, t₀)) (𝓝 0) := by
      simpa [hfn, ηfn] using hp0.add ((ht0.add (hq0.const_mul (1 / 2 : ℝ))).add (hS0.const_mul ε₁))
    simpa using tendsto_const_nhds.add hfn0
  have hIoo : Ioo (u₀ - ρ) (u₀ + ρ) ∈ 𝓝 u₀ := Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [h.2 ε₁ hε₁, self_mem_nhdsWithin, hu_cont.tendsto.eventually hIoo,
    hh0.eventually hIoo,
    hh0.eventually (contDiffAt_two_real_taylor_eps hψ (ε / (3 * Csq)) (by positivity)),
    hS0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 2)),
    hdx0.eventually (Iio_mem_nhds
      (show (0 : ℝ) < ε / (6 * (|ψ''| + 1) * (‖p‖ + 1) * Cη) by positivity)),
    hS0.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / (3 * (|ψ''| + 1) * Cη ^ 2) by positivity))]
    with q hule hq hu_in htarget_in hTaylor hS_lt2 hdx_A hS_B
  have hdt_nn : 0 ≤ t₀ - q.2 := sub_nonneg.mpr hq.2.2
  have hS_nn : 0 ≤ Sfn q := add_nonneg hdt_nn (sq_nonneg _)
  have hη_abs : |ηfn q| ≤ Cη * Sfn q := by
    have ht_a : |a * (q.2 - t₀)| = |a| * (t₀ - q.2) := by
      rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hq.2.2), neg_sub]
    have hq_a : |(1 / 2 : ℝ) * ((q.1 - x₀).ofLp ⬝ᵥ (X *ᵥ (q.1 - x₀).ofLp))| ≤
        (1 / 2 : ℝ) * CX * ‖q.1 - x₀‖ ^ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_quad_le_ch X _) (by norm_num)
    have h1 : |ηfn q| ≤ |a * (q.2 - t₀)| +
        |(1 / 2 : ℝ) * ((q.1 - x₀).ofLp ⬝ᵥ (X *ᵥ (q.1 - x₀).ofLp))| + |ε₁ * Sfn q| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    rw [ht_a, abs_of_nonneg (mul_nonneg hε₁.le hS_nn)] at h1
    have h1' : |a| * (t₀ - q.2) ≤ |a| * Sfn q :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (abs_nonneg _)
    have h2' : (1 / 2 : ℝ) * CX * ‖q.1 - x₀‖ ^ 2 ≤ (1 / 2 : ℝ) * CX * Sfn q :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hdt_nn) (by positivity)
    have : Cη * Sfn q = |a| * Sfn q + (1 / 2 : ℝ) * CX * Sfn q + ε₁ * Sfn q := by
      dsimp only [Cη]; ring
    linarith
  have hψ_mono : ψ (u q.1 q.2) ≤ ψ (u₀ + hfn q) :=
    hmono.monotoneOn hu_in htarget_in (by dsimp only [hfn, ηfn, Sfn, u₀]; linarith)
  have hψ_taylor := (abs_le.mp hTaylor).2; simp only [add_sub_cancel_left] at hψ_taylor
  have hη_sq : ηfn q ^ 2 ≤ Cη ^ 2 * Sfn q ^ 2 := by
    rw [← sq_abs (ηfn q), ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hη_abs 2
  have hdiff_sq : |(1 / 2 : ℝ) * ψ'' * (hfn q ^ 2 - ⟪p, q.1 - x₀⟫ ^ 2)| ≤ (ε / 3) * Sfn q := by
    have htA : |ψ''| * |⟪p, q.1 - x₀⟫| * |ηfn q| ≤ (ε / 6) * Sfn q :=
      calc _ ≤ (|ψ''| + 1) * ((‖p‖ + 1) * ‖q.1 - x₀‖) * (Cη * Sfn q) :=
            mul_le_mul (mul_le_mul (by linarith) ((abs_real_inner_le_norm p _).trans
              (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
              (abs_nonneg _) (by positivity)) hη_abs (abs_nonneg _) (by positivity)
        _ = ((|ψ''| + 1) * (‖p‖ + 1) * Cη * ‖q.1 - x₀‖) * Sfn q := by ring
        _ ≤ ((|ψ''| + 1) * (‖p‖ + 1) * Cη *
              (ε / (6 * (|ψ''| + 1) * (‖p‖ + 1) * Cη))) * Sfn q :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdx_A.le (by positivity)) hS_nn
        _ = (ε / 6) * Sfn q := by
            field_simp [show |ψ''| + 1 ≠ 0 by positivity, show ‖p‖ + 1 ≠ 0 by positivity, hCη.ne']
    have htB : (1 / 2 : ℝ) * |ψ''| * ηfn q ^ 2 ≤ (ε / 6) * Sfn q :=
      calc _ ≤ (1 / 2 : ℝ) * (|ψ''| + 1) * (Cη ^ 2 * Sfn q ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
              hη_sq (sq_nonneg _) (by positivity)
        _ = ((1 / 2 : ℝ) * (|ψ''| + 1) * Cη ^ 2 * Sfn q) * Sfn q := by ring
        _ ≤ ((1 / 2 : ℝ) * (|ψ''| + 1) * Cη ^ 2 *
              (ε / (3 * (|ψ''| + 1) * Cη ^ 2))) * Sfn q :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS_B.le (by positivity)) hS_nn
        _ = (ε / 6) * Sfn q := by field_simp [show |ψ''| + 1 ≠ 0 by positivity, hCη.ne']; ring
    rw [show hfn q ^ 2 - ⟪p, q.1 - x₀⟫ ^ 2 = 2 * ⟪p, q.1 - x₀⟫ * ηfn q + ηfn q ^ 2 by
      dsimp only [hfn]; ring, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc _ ≤ (1 / 2 : ℝ) * |ψ''| * (|2 * ⟪p, q.1 - x₀⟫ * ηfn q| + |ηfn q ^ 2|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
      _ = |ψ''| * |⟪p, q.1 - x₀⟫| * |ηfn q| + (1 / 2 : ℝ) * |ψ''| * ηfn q ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, sq_abs]; ring
      _ ≤ (ε / 6) * Sfn q + (ε / 6) * Sfn q := add_le_add htA htB
      _ = (ε / 3) * Sfn q := by ring
  have hh_sq : hfn q ^ 2 ≤ Csq * Sfn q := by
    have hp_sq : ⟪p, q.1 - x₀⟫ ^ 2 ≤ ‖p‖ ^ 2 * ‖q.1 - x₀‖ ^ 2 := by
      rw [← sq_abs ⟪p, q.1 - x₀⟫, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm p _) 2
    have h2ab : hfn q ^ 2 ≤ 2 * ⟪p, q.1 - x₀⟫ ^ 2 + 2 * ηfn q ^ 2 := by
      have hs : 0 ≤ (⟪p, q.1 - x₀⟫ - ηfn q) ^ 2 := sq_nonneg _
      have he : 2 * ⟪p, q.1 - x₀⟫ ^ 2 + 2 * ηfn q ^ 2 - hfn q ^ 2 =
          (⟪p, q.1 - x₀⟫ - ηfn q) ^ 2 := by
        dsimp only [hfn]; ring
      linarith
    have h1 : 2 * ⟪p, q.1 - x₀⟫ ^ 2 ≤ 2 * ‖p‖ ^ 2 * Sfn q :=
      (mul_le_mul_of_nonneg_left hp_sq (by norm_num)).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hdt_nn) (by positivity))
    have hS2 : Sfn q ^ 2 ≤ 2 * Sfn q := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hS_lt2.le hS_nn
    have h2 : 2 * ηfn q ^ 2 ≤ 4 * Cη ^ 2 * Sfn q :=
      calc 2 * ηfn q ^ 2 ≤ 2 * (Cη ^ 2 * Sfn q ^ 2) := mul_le_mul_of_nonneg_left hη_sq (by norm_num)
        _ = 2 * Cη ^ 2 * Sfn q ^ 2 := by ring
        _ ≤ 2 * Cη ^ 2 * (2 * Sfn q) := mul_le_mul_of_nonneg_left hS2 (by positivity)
        _ = 4 * Cη ^ 2 * Sfn q := by ring
    have h3 : (2 * ‖p‖ ^ 2 + 4 * Cη ^ 2) * Sfn q ≤ Csq * Sfn q :=
      mul_le_mul_of_nonneg_right (by dsimp only [Csq]; linarith) hS_nn
    linarith
  have hrem_bd : (ε / (3 * Csq)) * hfn q ^ 2 ≤ (ε / 3) * Sfn q :=
    (mul_le_mul_of_nonneg_left hh_sq (by positivity)).trans_eq (by field_simp [hCsq.ne'])
  have hlin_rem : ψ' * (ε₁ * Sfn q) = (ε / 3) * Sfn q := by dsimp only [ε₁]; field_simp [hψ_pos.ne']
  rw [real_inner_smul_left, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, quad_vecMulVec_self]
  have hdiff_le := (abs_le.mp hdiff_sq).2
  have hquad_split : ψ u₀ + ψ' * hfn q + (1 / 2 : ℝ) * ψ'' * hfn q ^ 2 +
      (ε / (3 * Csq)) * hfn q ^ 2 =
      ψ u₀ + ψ' * a * (q.2 - t₀) + ψ' * ⟪p, q.1 - x₀⟫ +
      (1 / 2 : ℝ) * (ψ' * ((q.1 - x₀).ofLp ⬝ᵥ (X *ᵥ (q.1 - x₀).ofLp)) + ψ'' * ⟪p, q.1 - x₀⟫ ^ 2) +
      (1 / 2 : ℝ) * ψ'' * (hfn q ^ 2 - ⟪p, q.1 - x₀⟫ ^ 2) +
      ψ' * (ε₁ * Sfn q) + (ε / (3 * Csq)) * hfn q ^ 2 := by
    dsimp only [hfn, ηfn]; ring
  linarith

/-- **Monotone `C²` scalar chain rule (`iff`) for single-time parabolic superjets**. -/
theorem mem_parabolicSuperjet1_comp_iff {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu_cont : ContinuousWithinAt (fun q : EuclideanSpace ℝ ι × ℝ ↦ u q.1 q.2)
      (Ω ×ˢ (I ∩ Iic t₀)) (x₀, t₀))
    (hψ : ContDiffAt ℝ 2 ψ (u x₀ t₀)) (hψ_pos : 0 < deriv ψ (u x₀ t₀)) :
    (a, p, X) ∈ parabolicSuperjet1 Ω I u x₀ t₀ ↔
      (deriv ψ (u x₀ t₀) * a, deriv ψ (u x₀ t₀) • p,
        deriv ψ (u x₀ t₀) • X + deriv (deriv ψ) (u x₀ t₀) • Matrix.vecMulVec p.ofLp p.ofLp) ∈
        parabolicSuperjet1 Ω I (fun x t ↦ ψ (u x t)) x₀ t₀ := by
  refine ⟨parabolicSuperjet1_comp_forward hu_cont hψ hψ_pos, fun hcomp ↦ ?_⟩
  set u₀ := u x₀ t₀; set ψ' := deriv ψ u₀; set ψ'' := deriv (deriv ψ) u₀
  let hstr := hψ.hasStrictDerivAt_deriv (by norm_num)
  let φ := hstr.localInverse ψ ψ' u₀ hψ_pos.ne'
  obtain ⟨hφ_cd, hφ_at, hφ_d1, hφ_d2, hleft⟩ := deriv_localInverse_eq hψ hψ_pos
  have hψu_cont := ContinuousAt.comp_continuousWithinAt
    (f := fun q : EuclideanSpace ℝ ι × ℝ ↦ u q.1 q.2) hψ.continuousAt hu_cont
  have hback := parabolicSuperjet1_comp_forward hψu_cont hφ_cd
    (by rw [hφ_d1]; exact inv_pos.mpr hψ_pos) hcomp
  have ha_eq : deriv φ (ψ u₀) * (ψ' * a) = a := by
    rw [hφ_d1, ← mul_assoc, inv_mul_cancel₀ hψ_pos.ne', one_mul]
  have hp_eq : deriv φ (ψ u₀) • (ψ' • p) = p := by
    rw [hφ_d1, smul_smul, inv_mul_cancel₀ hψ_pos.ne', one_smul]
  have hX_eq : deriv φ (ψ u₀) • (ψ' • X + ψ'' • Matrix.vecMulVec p.ofLp p.ofLp) +
      deriv (deriv φ) (ψ u₀) • Matrix.vecMulVec (ψ' • p).ofLp (ψ' • p).ofLp = X := by
    have hv : Matrix.vecMulVec (ψ' • p).ofLp (ψ' • p).ofLp =
        (ψ' ^ 2) • Matrix.vecMulVec p.ofLp p.ofLp := by
      ext i j; simp [Matrix.vecMulVec_apply]; ring
    rw [hφ_d1, hφ_d2, hv, smul_add, smul_smul, inv_mul_cancel₀ hψ_pos.ne', one_smul,
      smul_smul, smul_smul, add_assoc, ← add_smul,
      show ψ'⁻¹ * ψ'' + -ψ'' / ψ' ^ 3 * ψ' ^ 2 = 0 by field_simp [hψ_pos.ne']; ring,
      zero_smul, add_zero]
  rw [ha_eq, hp_eq, hX_eq, mem_parabolicSuperjet1_iff_nhds_ch] at hback
  rw [mem_parabolicSuperjet1_iff_nhds_ch]
  refine ⟨hback.1, fun ε hε ↦ ?_⟩
  filter_upwards [hback.2 ε hε, hu_cont.tendsto.eventually hleft] with q hstep hqt
  rwa [hqt, hφ_at] at hstep

/-- **Monotone `C²` scalar chain rule (`iff`) for single-time parabolic subjets**. -/
theorem mem_parabolicSubjet1_comp_iff {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu_cont : ContinuousWithinAt (fun q : EuclideanSpace ℝ ι × ℝ ↦ u q.1 q.2)
      (Ω ×ˢ (I ∩ Iic t₀)) (x₀, t₀))
    (hψ : ContDiffAt ℝ 2 ψ (u x₀ t₀)) (hψ_pos : 0 < deriv ψ (u x₀ t₀)) :
    (a, p, X) ∈ parabolicSubjet1 Ω I u x₀ t₀ ↔
      (deriv ψ (u x₀ t₀) * a, deriv ψ (u x₀ t₀) • p,
        deriv ψ (u x₀ t₀) • X + deriv (deriv ψ) (u x₀ t₀) • Matrix.vecMulVec p.ofLp p.ofLp) ∈
        parabolicSubjet1 Ω I (fun x t ↦ ψ (u x t)) x₀ t₀ := by
  obtain ⟨hψneg, hd1, hd2⟩ := neg_comp_derivs hψ
  have h1 := mem_parabolicSuperjet1_comp_iff (Ω := Ω) (I := I) (u := fun x t ↦ -u x t)
    (ψ := fun r ↦ -ψ (-r)) (x₀ := x₀) (t₀ := t₀) (a := -a) (p := -p) (X := -X)
    hu_cont.neg hψneg (by rwa [hd1])
  rw [hd1, hd2, show (fun x t ↦ -ψ (-(-u x t))) = fun x t ↦ -ψ (u x t) by ext x t; simp,
    vecMulVec_neg_self, mul_neg, smul_neg, smul_neg, neg_smul, ← neg_add] at h1
  simpa [mem_parabolicSubjet1_iff_neg] using h1

/-- **Monotone `C²` scalar chain rule (`iff`) for single-time parabolic superjet closures**. -/
theorem mem_parabolicSuperjet1Closure_comp_iff {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu_cont₀ : ContinuousWithinAt (fun r : EuclideanSpace ℝ ι × ℝ ↦ u r.1 r.2)
      (Ω ×ˢ (I ∩ Iic t₀)) (x₀, t₀))
    (hu_cont : ∀ᶠ q : EuclideanSpace ℝ ι × ℝ in 𝓝[Ω ×ˢ (I ∩ Iic t₀)] (x₀, t₀),
      ContinuousWithinAt (fun r : EuclideanSpace ℝ ι × ℝ ↦ u r.1 r.2) (Ω ×ˢ (I ∩ Iic q.2)) q)
    (hψ : ContDiffAt ℝ 2 ψ (u x₀ t₀)) (hψ_pos : 0 < deriv ψ (u x₀ t₀)) :
    (a, p, X) ∈ parabolicSuperjet1Closure Ω I u x₀ t₀ ↔
      (deriv ψ (u x₀ t₀) * a, deriv ψ (u x₀ t₀) • p,
        deriv ψ (u x₀ t₀) • X + deriv (deriv ψ) (u x₀ t₀) • Matrix.vecMulVec p.ofLp p.ofLp) ∈
        parabolicSuperjet1Closure Ω I (fun x t ↦ ψ (u x t)) x₀ t₀ := by
  have hd1_c : ContinuousAt (deriv ψ) (u x₀ t₀) :=
    (hψ.derivWithin (m := 1) (by norm_num)).continuousAt
  have hd2_c : ContinuousAt (deriv (deriv ψ)) (u x₀ t₀) :=
    ((hψ.derivWithin (m := 1) (by norm_num)).derivWithin (m := 0) (by norm_num)).continuousAt
  have hψ_ev : ∀ᶠ r in 𝓝 (u x₀ t₀), ContDiffAt ℝ 2 ψ r ∧ 0 < deriv ψ r :=
    (hψ.eventually (by simp)).and (hd1_c.eventually (Ioi_mem_nhds hψ_pos))
  have hvec_tendsto : ∀ {qSeq : ℕ → EuclideanSpace ℝ ι} {q : EuclideanSpace ℝ ι},
      Tendsto qSeq atTop (𝓝 q) →
      Tendsto (fun n ↦ Matrix.vecMulVec (qSeq n).ofLp (qSeq n).ofLp) atTop
        (𝓝 (Matrix.vecMulVec q.ofLp q.ofLp)) := fun hq ↦
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
      simpa [Matrix.vecMulVec_apply] using
        ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).continuousAt.tendsto.comp hq).mul
          ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j).continuousAt.tendsto.comp hq)
  constructor
  · intro hmem
    obtain ⟨hX, xSeq, tSeq, aSeq, pSeq, XSeq, hxΩ, htI, htle, hjet, hx, ht, hu, ha, hp, hXlim⟩ :=
      mem_parabolicSuperjet1Closure_iff.mp hmem
    have hxt : Tendsto (fun n ↦ (xSeq n, tSeq n)) atTop (𝓝[Ω ×ˢ (I ∩ Iic t₀)] (x₀, t₀)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hx.prodMk_nhds ht)
        (Eventually.of_forall fun n ↦ ⟨hxΩ n, htI n, htle n⟩)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hxt.eventually hu_cont).and (hu.eventually hψ_ev))
    let s := tendsto_add_atTop_nat N
    let x' n := xSeq (n + N); let t' n := tSeq (n + N); let v n := u (x' n) (t' n)
    have hd1_l := (hd1_c.tendsto.comp hu).comp s
    have hd2_l := (hd2_c.tendsto.comp hu).comp s
    exact mem_parabolicSuperjet1Closure_iff.mpr
      ⟨(hX.smul _).add ((isSymm_vecMulVec_self p.ofLp).smul _), x', t',
        fun n ↦ deriv ψ (v n) * aSeq (n + N), fun n ↦ deriv ψ (v n) • pSeq (n + N),
        fun n ↦ deriv ψ (v n) • XSeq (n + N) +
          deriv (deriv ψ) (v n) • Matrix.vecMulVec (pSeq (n + N)).ofLp (pSeq (n + N)).ofLp,
        fun n ↦ hxΩ (n + N), fun n ↦ htI (n + N), fun n ↦ htle (n + N),
        fun n ↦ (mem_parabolicSuperjet1_comp_iff (hN (n + N) (Nat.le_add_left N n)).1
          (hN (n + N) (Nat.le_add_left N n)).2.1 (hN (n + N) (Nat.le_add_left N n)).2.2).mp
            (hjet (n + N)),
        hx.comp s, ht.comp s, (hψ.continuousAt.tendsto.comp hu).comp s,
        hd1_l.mul (ha.comp s), hd1_l.smul (hp.comp s),
        (hd1_l.smul (hXlim.comp s)).add (hd2_l.smul (hvec_tendsto (hp.comp s)))⟩
  · intro hmem
    set u₀ := u x₀ t₀; set ψ' := deriv ψ u₀; set ψ'' := deriv (deriv ψ) u₀
    obtain ⟨hX, xSeq, tSeq, aSeq, pSeq, XSeq, hxΩ, htI, htle, hjet, hx, ht, _, ha, hp, hXlim⟩ :=
      mem_parabolicSuperjet1Closure_iff.mp hmem
    have hxt : Tendsto (fun n ↦ (xSeq n, tSeq n)) atTop (𝓝[Ω ×ˢ (I ∩ Iic t₀)] (x₀, t₀)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hx.prodMk_nhds ht)
        (Eventually.of_forall fun n ↦ ⟨hxΩ n, htI n, htle n⟩)
    have hu : Tendsto (fun n ↦ u (xSeq n) (tSeq n)) atTop (𝓝 u₀) := hu_cont₀.tendsto.comp hxt
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hxt.eventually hu_cont).and (hu.eventually hψ_ev))
    let s := tendsto_add_atTop_nat N
    let x' n := xSeq (n + N); let t' n := tSeq (n + N); let v n := u (x' n) (t' n)
    let p' n := (deriv ψ (v n))⁻¹ • pSeq (n + N)
    have hd1_l := (hd1_c.tendsto.comp hu).comp s
    have hd2_l := (hd2_c.tendsto.comp hu).comp s
    have hd1_inv := hd1_l.inv₀ hψ_pos.ne'
    have hp_b : Tendsto p' atTop (𝓝 p) := by
      have h1 := hd1_inv.smul (hp.comp s)
      rwa [show ψ'⁻¹ • (ψ' • p) = p by rw [smul_smul, inv_mul_cancel₀ hψ_pos.ne', one_smul]] at h1
    have hX_b : Tendsto (fun n ↦ (deriv ψ (v n))⁻¹ •
        (XSeq (n + N) - deriv (deriv ψ) (v n) • Matrix.vecMulVec (p' n).ofLp (p' n).ofLp))
        atTop (𝓝 X) := by
      have h1 := hd1_inv.smul ((hXlim.comp s).sub (hd2_l.smul (hvec_tendsto hp_b)))
      rwa [show ψ'⁻¹ • ((ψ' • X + ψ'' • Matrix.vecMulVec p.ofLp p.ofLp) -
          ψ'' • Matrix.vecMulVec p.ofLp p.ofLp) = X by
        rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hψ_pos.ne', one_smul]] at h1
    have ha_b : Tendsto (fun n ↦ (deriv ψ (v n))⁻¹ * aSeq (n + N)) atTop (𝓝 a) := by
      have h1 := hd1_inv.mul (ha.comp s)
      rwa [show ψ'⁻¹ * (ψ' * a) = a by rw [← mul_assoc, inv_mul_cancel₀ hψ_pos.ne', one_mul]] at h1
    refine mem_parabolicSuperjet1Closure_iff.mpr
      ⟨(isSymm_smul_iff_of_pos_ch hψ_pos).mp
          (by simpa using hX.sub ((isSymm_vecMulVec_self p.ofLp).smul ψ'')),
        x', t', fun n ↦ (deriv ψ (v n))⁻¹ * aSeq (n + N), p',
        fun n ↦ (deriv ψ (v n))⁻¹ •
          (XSeq (n + N) - deriv (deriv ψ) (v n) • Matrix.vecMulVec (p' n).ofLp (p' n).ofLp),
        fun n ↦ hxΩ (n + N), fun n ↦ htI (n + N), fun n ↦ htle (n + N), fun n ↦ ?_,
        hx.comp s, ht.comp s, hu.comp s, ha_b, hp_b, hX_b⟩
    have hn := hN (n + N) (Nat.le_add_left N n)
    have hne : deriv ψ (v n) ≠ 0 := hn.2.2.ne'
    rw [mem_parabolicSuperjet1_comp_iff hn.1 hn.2.1 hn.2.2]
    simpa [x', t', v, p', ← mul_assoc, smul_smul, mul_inv_cancel₀ hne] using hjet (n + N)

/-- **Monotone `C²` scalar chain rule (`iff`) for single-time parabolic subjet closures**. -/
theorem mem_parabolicSubjet1Closure_comp_iff {u : EuclideanSpace ℝ ι → ℝ → ℝ}
    (hu_cont₀ : ContinuousWithinAt (fun r : EuclideanSpace ℝ ι × ℝ ↦ u r.1 r.2)
      (Ω ×ˢ (I ∩ Iic t₀)) (x₀, t₀))
    (hu_cont : ∀ᶠ q : EuclideanSpace ℝ ι × ℝ in 𝓝[Ω ×ˢ (I ∩ Iic t₀)] (x₀, t₀),
      ContinuousWithinAt (fun r : EuclideanSpace ℝ ι × ℝ ↦ u r.1 r.2) (Ω ×ˢ (I ∩ Iic q.2)) q)
    (hψ : ContDiffAt ℝ 2 ψ (u x₀ t₀)) (hψ_pos : 0 < deriv ψ (u x₀ t₀)) :
    (a, p, X) ∈ parabolicSubjet1Closure Ω I u x₀ t₀ ↔
      (deriv ψ (u x₀ t₀) * a, deriv ψ (u x₀ t₀) • p,
        deriv ψ (u x₀ t₀) • X + deriv (deriv ψ) (u x₀ t₀) • Matrix.vecMulVec p.ofLp p.ofLp) ∈
        parabolicSubjet1Closure Ω I (fun x t ↦ ψ (u x t)) x₀ t₀ := by
  obtain ⟨hψneg, hd1, hd2⟩ := neg_comp_derivs hψ
  have h1 := mem_parabolicSuperjet1Closure_comp_iff (Ω := Ω) (I := I) (u := fun x t ↦ -u x t)
    (ψ := fun r ↦ -ψ (-r)) (x₀ := x₀) (t₀ := t₀) (a := -a) (p := -p) (X := -X)
    hu_cont₀.neg (hu_cont.mono fun _ hq ↦ hq.neg) hψneg (by rwa [hd1])
  rw [hd1, hd2, show (fun x t ↦ -ψ (-(-u x t))) = fun x t ↦ -ψ (u x t) by ext x t; simp,
    vecMulVec_neg_self, mul_neg, smul_neg, smul_neg, neg_smul, ← neg_add] at h1
  simpa [mem_parabolicSubjet1Closure_iff_neg] using h1

/-- **Monotone `C²` scalar chain rule (`iff`) for elliptic superjets**. -/
theorem mem_ellipticSuperjet_comp_iff {u : EuclideanSpace ℝ ι → ℝ}
    (hu_cont : ContinuousWithinAt u Ω x₀) (hψ : ContDiffAt ℝ 2 ψ (u x₀))
    (hψ_pos : 0 < deriv ψ (u x₀)) :
    (p, X) ∈ ellipticSuperjet Ω u x₀ ↔
      (deriv ψ (u x₀) • p,
        deriv ψ (u x₀) • X + deriv (deriv ψ) (u x₀) • Matrix.vecMulVec p.ofLp p.ofLp) ∈
        ellipticSuperjet Ω (fun x ↦ ψ (u x)) x₀ := by
  rw [mem_ellipticSuperjet_iff_parabolicSuperjet1_const_ch,
    mem_ellipticSuperjet_iff_parabolicSuperjet1_const_ch]
  simpa using mem_parabolicSuperjet1_comp_iff (I := {0}) (u := fun x _ ↦ u x) (t₀ := 0) (a := 0)
    (hu_cont.comp continuous_fst.continuousWithinAt (fun _ h ↦ h.1)) hψ hψ_pos

/-- **Monotone `C²` scalar chain rule (`iff`) for elliptic subjets**. -/
theorem mem_ellipticSubjet_comp_iff {u : EuclideanSpace ℝ ι → ℝ}
    (hu_cont : ContinuousWithinAt u Ω x₀) (hψ : ContDiffAt ℝ 2 ψ (u x₀))
    (hψ_pos : 0 < deriv ψ (u x₀)) :
    (p, X) ∈ ellipticSubjet Ω u x₀ ↔
      (deriv ψ (u x₀) • p,
        deriv ψ (u x₀) • X + deriv (deriv ψ) (u x₀) • Matrix.vecMulVec p.ofLp p.ofLp) ∈
        ellipticSubjet Ω (fun x ↦ ψ (u x)) x₀ := by
  rw [mem_ellipticSubjet_iff_parabolicSubjet1_const_ch,
    mem_ellipticSubjet_iff_parabolicSubjet1_const_ch]
  simpa using mem_parabolicSubjet1_comp_iff (I := {0}) (u := fun x _ ↦ u x) (t₀ := 0) (a := 0)
    (hu_cont.comp continuous_fst.continuousWithinAt (fun _ h ↦ h.1)) hψ hψ_pos

/-- **Monotone `C²` scalar chain rule (`iff`) for elliptic superjet closures**. -/
theorem mem_ellipticSuperjetClosure_comp_iff {u : EuclideanSpace ℝ ι → ℝ}
    (hu_cont₀ : ContinuousWithinAt u Ω x₀) (hu_cont : ∀ᶠ x in 𝓝[Ω] x₀, ContinuousWithinAt u Ω x)
    (hψ : ContDiffAt ℝ 2 ψ (u x₀)) (hψ_pos : 0 < deriv ψ (u x₀)) :
    (p, X) ∈ ellipticSuperjetClosure Ω u x₀ ↔
      (deriv ψ (u x₀) • p,
        deriv ψ (u x₀) • X + deriv (deriv ψ) (u x₀) • Matrix.vecMulVec p.ofLp p.ofLp) ∈
        ellipticSuperjetClosure Ω (fun x ↦ ψ (u x)) x₀ := by
  rw [mem_ellipticSuperjetClosure_iff_parabolicSuperjet1Closure_const_ch,
    mem_ellipticSuperjetClosure_iff_parabolicSuperjet1Closure_const_ch]
  have hfst : Tendsto Prod.fst (𝓝[Ω ×ˢ ({(0 : ℝ)} ∩ Iic 0)] (x₀, 0)) (𝓝[Ω] x₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ h ↦ h.1)
  simpa using mem_parabolicSuperjet1Closure_comp_iff (I := {0}) (u := fun x _ ↦ u x) (t₀ := 0)
    (a := 0) (hu_cont₀.comp continuous_fst.continuousWithinAt (fun _ h ↦ h.1))
    ((hfst.eventually hu_cont).mono fun _ hq ↦
      hq.comp continuous_fst.continuousWithinAt (fun _ h ↦ h.1)) hψ hψ_pos

/-- **Monotone `C²` scalar chain rule (`iff`) for elliptic subjet closures**. -/
theorem mem_ellipticSubjetClosure_comp_iff {u : EuclideanSpace ℝ ι → ℝ}
    (hu_cont₀ : ContinuousWithinAt u Ω x₀) (hu_cont : ∀ᶠ x in 𝓝[Ω] x₀, ContinuousWithinAt u Ω x)
    (hψ : ContDiffAt ℝ 2 ψ (u x₀)) (hψ_pos : 0 < deriv ψ (u x₀)) :
    (p, X) ∈ ellipticSubjetClosure Ω u x₀ ↔
      (deriv ψ (u x₀) • p,
        deriv ψ (u x₀) • X + deriv (deriv ψ) (u x₀) • Matrix.vecMulVec p.ofLp p.ofLp) ∈
        ellipticSubjetClosure Ω (fun x ↦ ψ (u x)) x₀ := by
  rw [mem_ellipticSubjetClosure_iff_parabolicSubjet1Closure_const_ch,
    mem_ellipticSubjetClosure_iff_parabolicSubjet1Closure_const_ch]
  have hfst : Tendsto Prod.fst (𝓝[Ω ×ˢ ({(0 : ℝ)} ∩ Iic 0)] (x₀, 0)) (𝓝[Ω] x₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ h ↦ h.1)
  simpa using mem_parabolicSubjet1Closure_comp_iff (I := {0}) (u := fun x _ ↦ u x) (t₀ := 0)
    (a := 0) (hu_cont₀.comp continuous_fst.continuousWithinAt (fun _ h ↦ h.1))
    ((hfst.eventually hu_cont).mono fun _ hq ↦
      hq.comp continuous_fst.continuousWithinAt (fun _ h ↦ h.1)) hψ hψ_pos

end MonotoneChainRule

/-! ### Non-vacuity witnesses on `ℝ²` -/

section Witnesses

/-- Concrete `Fin 2` non-vacuity witness exercising the monotone `C²` scalar chain rule (with
`ψ(r) = exp r`) on `u(x, t) = t + ⟪e₀, x⟫` for both single-time parabolic superjets and subjets. -/
theorem semijetChainRule_witness_fin2 :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x t ↦ t + ⟪e₀, x⟫
    (1, e₀, Matrix.vecMulVec e₀.ofLp e₀.ofLp) ∈
      parabolicSuperjet1 Set.univ Set.univ (fun x t ↦ Real.exp (u x t)) 0 0 ∧
    (1, e₀, Matrix.vecMulVec e₀.ofLp e₀.ofLp) ∈
      parabolicSubjet1 Set.univ Set.univ (fun x t ↦ Real.exp (u x t)) 0 0 := by
  intro e₀ u
  obtain ⟨hsup, hsub, _, _, _, _⟩ := exists_mem_and_not_mem_parabolicSemijets1_fin2
  have hu0 : u 0 0 = 0 := by simp [u]
  have hcont : ContinuousWithinAt (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u q.1 q.2)
      (Set.univ ×ˢ (Set.univ ∩ Iic 0)) (0, 0) :=
    (continuous_snd.add (continuous_const.inner continuous_fst)).continuousAt.continuousWithinAt
  have hexp_cd : ContDiffAt ℝ 2 Real.exp (u 0 0) := Real.contDiff_exp.contDiffAt
  have hexp_d1 : deriv Real.exp (u 0 0) = 1 := by simp [hu0, Real.deriv_exp]
  have hexp_d2 : deriv (deriv Real.exp) (u 0 0) = 1 := by simp [hu0, Real.deriv_exp]
  have hch_sup := (mem_parabolicSuperjet1_comp_iff hcont hexp_cd
    (by rw [hexp_d1]; norm_num)).mp hsup
  have hch_sub := (mem_parabolicSubjet1_comp_iff hcont hexp_cd
    (by rw [hexp_d1]; norm_num)).mp hsub
  rw [hexp_d1, hexp_d2, mul_one, one_smul, one_smul, one_smul, zero_add] at hch_sup hch_sub
  exact ⟨hch_sup, hch_sub⟩

end Witnesses

end TauCeti.PDE
