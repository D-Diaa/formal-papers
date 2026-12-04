module

public import PaperLib.Analysis.PDE.MongeAmpere.LinearizedOperator
public import PaperLib.Meta.Megatheorem

import PaperLib.Analysis.PDE.MongeAmpere.LinearizedGlobalHolder
import PaperLib.Analysis.PDE.MongeAmpere.SectionHolder

/-!
# Linearized Monge–Ampère Interior and Global Hölder Regularity with Drift

Canonical Layer-3 interior and global Hölder regularity theory for linearized Monge–Ampère
equations with bounded drift on `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`), built on top of
`PaperLib.Analysis.PDE.MongeAmpere.BoundaryRegularity` and
`PaperLib.Analysis.PDE.MongeAmpere.LinearizedOperator`:

* Under standard Lean axioms, interior Hölder estimate with bounded drift on normalized sections
  (`le_linearizedMongeAmpere_drift_interior_holder`; Caffarelli–Gutiérrez 1997; Le 2018) and its
  (under standard Lean axioms) rescaled-section corollary
  (`le_linearizedMongeAmpere_drift_rescaled_section_holder`).
* Global Hölder regularity theorem for driftless linearized Monge–Ampère Dirichlet problems with
  `L^q` (`q > n / 2`) right-hand side on uniformly convex `C³` domains (Le 2013; Le–Nguyen 2014,
  2017), proved under standard Lean axioms via
  `PaperLib.Analysis.PDE.MongeAmpere.LinearizedGlobalHolder`.
* Derived `@[megatheorem_corollary]` consequences proved from the interior Hölder theorem, Savin's
  tangent-section localization (`savin_tangent_section_localization`), and the (Lean with standard
  axioms) ABP
  maximum principle with bounded drift (`linearizedMongeAmpere_abp_drift_estimate`):
  1. Uniform compact-subset interior Hölder estimate with universal exponent
     (`le_linearizedMongeAmpere_drift_compact_interior_holder`).
  2. Global Hölder estimate with bounded drift under uniform pointwise boundary Hölder control
     (`linearizedMongeAmpere_drift_global_holder_of_boundary_holder`).

## Main declarations

* `TauCeti.PDE.le_linearizedMongeAmpere_drift_interior_holder`,
  `TauCeti.PDE.leNguyen_linearizedMongeAmpere_global_holder`.
* `TauCeti.PDE.le_linearizedMongeAmpere_drift_rescaled_section_holder`,
  `TauCeti.PDE.le_linearizedMongeAmpere_drift_compact_interior_holder`,
  `TauCeti.PDE.linearizedMongeAmpere_drift_global_holder_of_boundary_holder`.
-/

public section

noncomputable section

open PaperLib.PDE (IsUniformlyConvexDomainOfClass mongeAmpereDet
  not_isUniformlyConvexDomainOfClass_univ savin_tangent_section_localization)
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Section 1: Interior and global linearized Monge–Ampère Hölder regularity -/

section Megatheorems

/-- **Interior Hölder estimate for linearized Monge–Ampère equations with bounded drift**
(Caffarelli–Gutiérrez 1997, *Amer. J. Math.* 119, 423–465; Le 2018, *Commun. Contemp. Math.* 20,
no. 1, 1750012, Theorem 1.1).
Given `n ≥ 1`, `0 < r₁ ≤ r₂`, `0 < lam ≤ Lam`, and `M ≥ 0`, there exist universal constants
`β₀ ∈ (0, 1)` and `C > 0` such that on every bounded open domain `Ω ⊆ ℝⁿ` containing `0`, for
every convex `u ∈ C²(Ω)` with `lam ≤ det D²u ≤ Lam`, normalized unit section
`ball 0 r₁ ⊆ S_u(0, 1) ⊆ ball 0 r₂` having compact sublevel sections
`closure (S_u(0, t)) ⊆ Ω` (`0 < t < 1`), drift `‖b‖ ≤ M`, `f ∈ Lⁿ(S_u(0, 1))`, and classical
solution `v ∈ C²(S_u(0, 1))` of `L_{u, b} v = f` bounded by `V_sup`, one has
`|v x - v y| ≤ C * ‖x - y‖^{β₀} * (V_sup + ‖f‖_{Lⁿ(S_u(0, 1))})` for all `x, y ∈ S_u(0, 1/2)`. -/
theorem le_linearizedMongeAmpere_drift_interior_holder
    {n : ℕ} (hn : 0 < n) {r₁ r₂ lam Lam M : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hM : 0 ≤ M) :
    ∃ (β₀ : ℝ≥0) (C : ℝ), 0 < β₀ ∧ β₀ < 1 ∧ 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} {u v f : EuclideanSpace ℝ (Fin n) → ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {V_sup : ℝ},
        IsOpen Ω → Bornology.IsBounded Ω → (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω →
        ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        let S₁ := TauCeti.convexSection Ω u 0 (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u 0)) 1
        let S_half :=
          TauCeti.convexSection Ω u 0 (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u 0)) (1 / 2)
        ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S₁ →
        S₁ ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂ →
        (∀ t : ℝ, 0 < t → t < 1 →
          closure (TauCeti.convexSection Ω u 0 (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u 0)) t)
            ⊆ Ω) →
        (∀ x ∈ S₁, ‖b x‖ ≤ M) →
        MemLp f n (volume.restrict S₁) →
        ContDiffOn ℝ 2 v S₁ →
        0 ≤ V_sup → (∀ x ∈ S₁, |v x| ≤ V_sup) →
        (∀ x ∈ S₁, linearizedMongeAmpereDriftOp u b v x = f x) →
        ∀ x ∈ S_half, ∀ y ∈ S_half,
          |v x - v y| ≤ C * ‖x - y‖ ^ (β₀ : ℝ) *
            (V_sup + (eLpNorm f n (volume.restrict S₁)).toReal) :=
  le_linearizedMongeAmpere_drift_interior_holder_proof hn hr₁ hr₁₂ hlam hlamLam hM

/-- **Global Hölder regularity for driftless linearized Monge–Ampère equations**
(Le 2013, *Int. Math. Res. Not. IMRN*, no. 11, Theorem 1.4; Le–Nguyen 2014, *Math. Ann.* 358,
Theorem 4.1; Le–Nguyen 2017, *J. Geom. Anal.* 27, Theorem 1.7).
On a bounded uniformly convex `C³` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), given `0 < lam ≤ Lam`, `Mφ ≥ 0`,
`α ∈ (0, 1)`, and `q > n / 2` (`1 ≤ q < ∞`), there exist universal constants `β ∈ (0, 1)` and
`C > 0` such that for every convex `u ∈ C(closure Ω) ∩ C²(Ω)` with `lam ≤ det D²u ≤ Lam` and
`C³` boundary datum `φ_u` bounded by `Mφ`, every `C^{0,α}` boundary datum `ψ` on `frontier Ω`,
every `f ∈ L^q(Ω)`, and every classical solution `v ∈ C(closure Ω) ∩ C²(Ω)` of `L_{u, 0} v = f`
with `v = ψ` on `frontier Ω`, the global `C^{0,β}(closure Ω)` norm of `v` is controlled by
`C * (Mψ + Kψ + ‖f‖_{L^q(Ω)})`. -/
theorem leNguyen_linearizedMongeAmpere_global_holder
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {lam Lam Mφ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq : ENNReal.ofReal ((n : ℝ) / 2) < q) (hq_top : q ≠ ⊤) :
    ∃ (β : ℝ≥0) (C : ℝ), 0 < β ∧ β < 1 ∧ 0 < C ∧
      ∀ {u φ_u v ψ f : EuclideanSpace ℝ (Fin n) → ℝ} {Mψ Kψ : ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        ContinuousOn φ_u (closure Ω) → ContDiffOn ℝ 3 φ_u Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ_u x‖ ≤ Mφ) →
        Set.EqOn u φ_u (frontier Ω) →
        0 ≤ Mψ → 0 ≤ Kψ →
        (∀ z ∈ frontier Ω, |ψ z| ≤ Mψ) →
        HolderOnWith Kψ.toNNReal α ψ (frontier Ω) →
        MemLp f q (volume.restrict Ω) →
        ContinuousOn v (closure Ω) → ContDiffOn ℝ 2 v Ω →
        Set.EqOn v ψ (frontier Ω) →
        (∀ x ∈ Ω, linearizedMongeAmpereDriftOp u 0 v x = f x) →
        let N := Mψ + Kψ + (eLpNorm f q (volume.restrict Ω)).toReal
        (∀ x ∈ closure Ω, |v x| ≤ C * N) ∧ HolderOnWith (C * N).toNNReal β v (closure Ω) :=
  leNguyen_linearizedMongeAmpere_global_holder_proof hΩ hlam hlamLam hMφ hα hα1 hq1 hq hq_top

end Megatheorems

/-! ### Section 2: Derived `@[megatheorem_corollary]` consequences -/

section Corollaries

/-- Private shorthand for the conclusion of `le_linearizedMongeAmpere_drift_interior_holder`. -/
private abbrev InteriorHolderBound (n : ℕ) (r₁ r₂ lam Lam M : ℝ) (β₀ : ℝ≥0) (C : ℝ) : Prop :=
  ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} {u v f : EuclideanSpace ℝ (Fin n) → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {V_sup : ℝ},
    IsOpen Ω → Bornology.IsBounded Ω → (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω →
    ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
    (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
    let S₁ := TauCeti.convexSection Ω u 0 (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u 0)) 1
    let S_half :=
      TauCeti.convexSection Ω u 0 (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u 0)) (1 / 2)
    ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S₁ →
    S₁ ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂ →
    (∀ t : ℝ, 0 < t → t < 1 →
      closure (TauCeti.convexSection Ω u 0 (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u 0)) t) ⊆ Ω) →
    (∀ x ∈ S₁, ‖b x‖ ≤ M) → MemLp f n (volume.restrict S₁) → ContDiffOn ℝ 2 v S₁ →
    0 ≤ V_sup → (∀ x ∈ S₁, |v x| ≤ V_sup) →
    (∀ x ∈ S₁, linearizedMongeAmpereDriftOp u b v x = f x) →
    ∀ x ∈ S_half, ∀ y ∈ S_half,
      |v x - v y| ≤ C * ‖x - y‖ ^ (β₀ : ℝ) * (V_sup + (eLpNorm f n (volume.restrict S₁)).toReal)

/-- Elementary logarithmic decay bound `t^a |log t|^b ≤ (b / a)^b` for `a, b > 0`, `0 < t ≤ 1`. -/
private lemma rpow_mul_abs_log_rpow_le_const {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht0 : 0 < t) (ht1 : t ≤ 1) : t ^ a * |Real.log t| ^ b ≤ (b / a) ^ b := by
  have hε : 0 < a / b := div_pos ha hb
  have hlog : |Real.log t| ≤ (a / b)⁻¹ * t ^ (-(a / b)) := by
    rw [abs_of_nonpos (Real.log_nonpos ht0.le ht1)]
    have hexp := Real.add_one_le_exp (-(a / b) * Real.log t)
    rw [show Real.exp (-(a / b) * Real.log t) = t ^ (-(a / b)) by
      rw [Real.rpow_def_of_pos ht0, mul_comm]] at hexp
    have h2 := mul_le_mul_of_nonneg_left
      (show (a / b) * (-Real.log t) ≤ t ^ (-(a / b)) by linarith) (inv_pos.mpr hε).le
    rwa [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul] at h2
  have hpow := Real.rpow_le_rpow (abs_nonneg _) hlog hb.le
  rw [Real.mul_rpow (inv_nonneg.mpr hε.le) (Real.rpow_nonneg ht0.le _),
    ← Real.rpow_mul ht0.le, inv_div, neg_mul, div_mul_cancel₀ _ hb.ne'] at hpow
  calc t ^ a * |Real.log t| ^ b
      ≤ t ^ a * ((b / a) ^ b * t ^ (-a)) :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg ht0.le _)
    _ = (b / a) ^ b * (t ^ a * t ^ (-a)) := by ring
    _ = (b / a) ^ b := by rw [← Real.rpow_add ht0, add_neg_cancel, Real.rpow_zero, mul_one]

/-- Uniform bound on `√h * (1 + |log h|)` over `(0, H_max]` (`H_max ≥ 1`). -/
private lemma sqrt_mul_one_add_abs_log_le {h H_max : ℝ} (hh : 0 < h) (hH1 : 1 ≤ H_max)
    (hhH : h ≤ H_max) :
    Real.sqrt h * (1 + |Real.log h|) ≤ max 3 (Real.sqrt H_max * (1 + Real.log H_max)) := by
  rcases le_or_gt h 1 with h1 | h1
  · refine le_trans ?_ (le_max_left _ _)
    have hdec := rpow_mul_abs_log_rpow_le_const (a := (1 / 2 : ℝ)) (b := 1)
      (by norm_num) one_pos hh h1
    rw [← Real.sqrt_eq_rpow, Real.rpow_one, Real.rpow_one] at hdec
    have hsq1 : Real.sqrt h ≤ 1 := by simpa using Real.sqrt_le_sqrt h1
    linarith [show Real.sqrt h * (1 + |Real.log h|) =
      Real.sqrt h + Real.sqrt h * |Real.log h| by ring]
  · refine le_trans ?_ (le_max_right _ _)
    rw [abs_of_nonneg (Real.log_nonneg h1.le)]
    have hlog_nn : 0 ≤ Real.log h := Real.log_nonneg h1.le
    have hlog := Real.log_le_log hh hhH
    gcongr

/-- For `0 < t < exp (-1)`, we have `t < 1` and `1 < |log t|`. -/
private lemma one_lt_abs_log_of_lt_exp_neg_one {t : ℝ} (ht : 0 < t) (hte : t < Real.exp (-1)) :
    t < 1 ∧ 1 < |Real.log t| := by
  have he1 : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
  have ht1 : t < 1 := hte.trans he1
  refine ⟨ht1, ?_⟩
  rw [abs_of_nonpos (Real.log_nonpos ht.le ht1.le)]
  have := Real.log_lt_log ht hte; rw [Real.log_exp] at this; linarith

/-- Exponent comparison `t^α ≤ M^{α - β} t^β` for `0 ≤ t ≤ M` and `0 < β ≤ α`. -/
private lemma rpow_le_mul_rpow_of_le {t M : ℝ} {α β : ℝ≥0}
    (ht0 : 0 ≤ t) (htM : t ≤ M) (hβ : 0 < β) (hβα : (β : ℝ) ≤ (α : ℝ)) :
    t ^ (α : ℝ) ≤ M ^ ((α : ℝ) - (β : ℝ)) * t ^ (β : ℝ) := by
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · rw [Real.zero_rpow ((NNReal.coe_pos.mpr hβ).trans_le hβα).ne',
      Real.zero_rpow (NNReal.coe_pos.mpr hβ).ne', mul_zero]
  · calc t ^ (α : ℝ) = t ^ ((α : ℝ) - (β : ℝ)) * t ^ (β : ℝ) := by
          rw [← Real.rpow_add hpos, sub_add_cancel]
      _ ≤ M ^ ((α : ℝ) - (β : ℝ)) * t ^ (β : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos.le htM (sub_nonneg.mpr hβα))
            (by positivity)

/-- Trivial Hölder bound for separated pairs: `|a| ≤ V`, `|b| ≤ V`, `0 < ρ ≤ d` implies
`|a - b| ≤ (2 * V * ρ^(-β)) * d^β`. -/
private lemma abs_sub_le_of_norm_ge {a b V ρ d : ℝ} {β : ℝ≥0}
    (ha : |a| ≤ V) (hb : |b| ≤ V) (hV : 0 ≤ V) (hρ : 0 < ρ) (hd : ρ ≤ d) :
    |a - b| ≤ 2 * V * ρ ^ (-(β : ℝ)) * d ^ (β : ℝ) := by
  have h1 : (1 : ℝ) ≤ ρ ^ (-(β : ℝ)) * d ^ (β : ℝ) := by
    rw [Real.rpow_neg hρ.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hρ _)]
    exact Real.rpow_le_rpow hρ.le hd β.coe_nonneg
  have hdiff : |a - b| ≤ 2 * V := by linarith [abs_sub a b]
  nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * V by linarith)]

/-- Conversion between `HolderOnWith R.toNNReal β v s` and the pointwise real inequality. -/
private lemma holderOnWith_toNNReal_iff {n : ℕ} {R : ℝ} (hR : 0 ≤ R) {β : ℝ≥0}
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (s : Set (EuclideanSpace ℝ (Fin n))) :
    HolderOnWith R.toNNReal β v s ↔
      ∀ x ∈ s, ∀ y ∈ s, |v x - v y| ≤ R * ‖x - y‖ ^ (β : ℝ) := by
  refine ⟨fun h x hx y hy ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · have hstep := h x hx y hy
    rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal R hR, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) β.coe_nonneg,
      ← ENNReal.ofReal_mul hR] at hstep
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hstep
  · rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal R hR, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) β.coe_nonneg,
      ← ENNReal.ofReal_mul hR]
    exact ENNReal.ofReal_le_ofReal (h x hx y hy)

/-- Openness of any convex section of a continuous function on an open set. -/
private lemma isOpen_convexSection {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsOpen Ω) (hu : ContinuousOn u Ω)
    (y : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) (t : ℝ) :
    IsOpen (TauCeti.convexSection Ω u y p t) := by
  have hp : Continuous p := p.continuous_of_finiteDimensional
  have hsub : ContinuousOn (fun z ↦ u z - (u y + p (z - y) + t)) Ω := hu.sub (by fun_prop)
  have heq : TauCeti.convexSection Ω u y p t =
      Ω ∩ (fun z ↦ u z - (u y + p (z - y) + t)) ⁻¹' Iio 0 := by
    ext z; simp [TauCeti.mem_convexSection_iff]
  exact heq ▸ hsub.isOpen_inter_preimage hΩ isOpen_Iio

/-- Nonemptiness of `frontier Ω`, `0 < infDist x (frontier Ω) ≤ diam Ω` on a uniformly convex
domain. -/
private lemma frontier_nonempty_and_infDist_bounds {n : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass k Ω) :
    (frontier Ω).Nonempty ∧ (∀ x ∈ Ω, 0 < infDist x (frontier Ω)) ∧
      (∀ x ∈ Ω, infDist x (frontier Ω) ≤ diam Ω) := by
  have hfr_ne : (frontier Ω).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, frontier_eq_empty_iff] at hemp
    rcases hemp with h0 | huniv
    · exact hΩ.nonempty.ne_empty h0
    · rw [huniv] at hΩ; exact not_isUniformlyConvexDomainOfClass_univ k hΩ
  refine ⟨hfr_ne, fun x hx ↦ (isClosed_frontier.notMem_iff_infDist_pos hfr_ne).mp
      fun hmem ↦ hmem.2 (hΩ.isOpen.interior_eq.symm ▸ hx), fun x hx ↦ ?_⟩
  obtain ⟨w, hw, hdw⟩ := isClosed_frontier.exists_infDist_eq_dist hfr_ne x
  rw [hdw, ← diam_closure]
  exact dist_le_diam_of_mem hΩ.isBounded.closure (subset_closure hx) (frontier_subset_closure hw)

/-- Membership in the half-section `S_u(y, h/2)` whenever `‖(√h)⁻¹ • A (y - z)‖ < r₁ / 2`. -/
private lemma lma_mem_half_section_of_norm_lt {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {y z : EuclideanSpace ℝ (Fin n)} {h r₁ : ℝ}
    {A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hΩ : IsOpen Ω) (hy : y ∈ Ω) (hh : 0 < h) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_conv : ConvexOn ℝ Ω u)
    (hball₁ : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆
      (fun w ↦ (Real.sqrt h)⁻¹ • A (w - y)) ''
        TauCeti.convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h)
    (hlt : ‖(Real.sqrt h)⁻¹ • A (y - z)‖ < r₁ / 2) :
    z ∈ TauCeti.convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) (h / 2) := by
  set z' : EuclideanSpace ℝ (Fin n) := (Real.sqrt h)⁻¹ • A (z - y)
  have hz'_lt : ‖z'‖ < r₁ / 2 := by
    simpa only [z', ← neg_sub y z, map_neg, smul_neg, norm_neg] using hlt
  have h2z : (2 : ℝ) • z' ∈ TauCeti.convexSection (mongeAmpereSectionMap y h A ⁻¹' Ω)
      (mongeAmpereSectionPotential u y h A) 0 0 1 := by
    rw [mongeAmpereSection_convexSection Ω u y hh A 1, one_mul,
      ← image_normalizingMap_eq_preimage_sectionMap y hh A]
    exact hball₁ (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]; linarith)
  have hmem := half_smul_mem_mongeAmpereSection_half hΩ hy hh A hu_cd hu_conv h2z
  rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
    mongeAmpereSection_convexSection Ω u y hh A (1 / 2), one_div_mul_eq_div, mem_preimage,
    mongeAmpereSectionMap_apply] at hmem
  simpa [z', map_smul, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hh).ne'] using hmem

/-- Uniform bound on the rescaled drift `√h ‖A (b w)‖` under Savin's `‖A‖ ≤ K₀ (1 + |log h|)`. -/
private lemma lma_rescaled_drift_bound {n : ℕ} {h H_max K₀ M : ℝ}
    {A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)}
    (hh : 0 < h) (hH1 : 1 ≤ H_max) (hhH : h ≤ H_max) (hK₀ : 0 < K₀) (hM : 0 ≤ M)
    (hA : ‖A.toContinuousLinearMap‖ ≤ K₀ * (1 + |Real.log h|)) (hv : ‖v‖ ≤ M) :
    Real.sqrt h * ‖A v‖ ≤ K₀ * max 3 (Real.sqrt H_max * (1 + Real.log H_max)) * M := by
  have h1 : Real.sqrt h * ‖A v‖ ≤ K₀ * (Real.sqrt h * (1 + |Real.log h|)) * M := by
    have := mul_le_mul_of_nonneg_left
      ((show ‖A v‖ ≤ ‖A.toContinuousLinearMap‖ * ‖v‖ from A.toContinuousLinearMap.le_opNorm v).trans
        (mul_le_mul hA hv (norm_nonneg v) (by positivity))) (Real.sqrt_nonneg h)
    linarith [show Real.sqrt h * (K₀ * (1 + |Real.log h|) * M) =
      K₀ * (Real.sqrt h * (1 + |Real.log h|)) * M by ring]
  exact h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sqrt_mul_one_add_abs_log_le hh hH1 hhH) hK₀.le) hM)

/-- Shared rescaling bridge across `T z = y + √h • A⁻¹ z` with shift `c₀`. -/
private lemma lma_apply_interior_holder_on_section {n : ℕ} (hn : 0 < n)
    {r₁ r₂ lam Lam M' : ℝ} {β₀ : ℝ≥0} {C : ℝ} (hInt : InteriorHolderBound n r₁ r₂ lam Lam M' β₀ C)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u v f : EuclideanSpace ℝ (Fin n) → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)} {h c₀ V_sup : ℝ}
    {A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hy : y ∈ Ω) (hh : 0 < h)
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hdet : ∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam)
    (hdetA : A.toLinearMap.det = 1)
    (hball₁ : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆
      (fun z ↦ (Real.sqrt h)⁻¹ • A (z - y)) ''
        TauCeti.convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h)
    (hball₂ : (fun z ↦ (Real.sqrt h)⁻¹ • A (z - y)) ''
        TauCeti.convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h ⊆
      ball (0 : EuclideanSpace ℝ (Fin n)) r₂)
    (hsub_cl : ∀ h' : ℝ, 0 < h' → h' < h →
      closure (TauCeti.convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h') ⊆ Ω)
    (hb' : ∀ z ∈ TauCeti.convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h,
      Real.sqrt h * ‖A (b z)‖ ≤ M')
    (hf : MemLp f n (volume.restrict
      (TauCeti.convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h)))
    (hv_cd : ContDiffOn ℝ 2 v
      (TauCeti.convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h))
    (hV0 : 0 ≤ V_sup)
    (hV : ∀ z ∈ TauCeti.convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h,
      |v z - c₀| ≤ V_sup)
    (heq : ∀ z ∈ TauCeti.convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h,
      linearizedMongeAmpereDriftOp u b v z = f z) :
    ∀ x ∈ TauCeti.convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) (h / 2),
    ∀ z ∈ TauCeti.convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) (h / 2),
      |v x - v z| ≤ C * ‖(Real.sqrt h)⁻¹ • A (x - z)‖ ^ (β₀ : ℝ) *
        (V_sup + Real.sqrt h * (eLpNorm f n (volume.restrict
          (TauCeti.convexSection Ω u y
            (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h))).toReal) := by
  set T := mongeAmpereSectionMap y h A
  set S_h := TauCeti.convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h
  set u' := mongeAmpereSectionPotential u y h A
  set v' := mongeAmpereSectionSol v y h A c₀
  set b' := mongeAmpereSectionDrift b y h A
  set f' := mongeAmpereSectionRHS f y h A
  have hs_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hT_cont : Continuous T := by
    rw [show T = fun z ↦ y + Real.sqrt h • A.symm z from mongeAmpereSectionMap_def y h A]; fun_prop
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    A.symm.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 (Real.sqrt h) hs_pos.ne'))
  let hT_homeo : Homeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    L.toHomeomorph.trans (Homeomorph.addLeft y)
  have hT_eq_h : (hT_homeo : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = T :=
    funext fun w ↦ by simp [hT_homeo, L, T]
  have hOm'_bdd : Bornology.IsBounded (T ⁻¹' Ω) := by
    rw [← image_normalizingMap_eq_preimage_sectionMap y hh A]
    have hlip : LipschitzWith ((Real.sqrt h)⁻¹ * ‖A.toContinuousLinearMap‖).toNNReal
        (fun w ↦ (Real.sqrt h)⁻¹ • A (w - y)) := fun w₁ w₂ ↦ by
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← smul_sub, ← map_sub,
        show (w₁ - y) - (w₂ - y) = w₁ - w₂ by abel, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hs_pos), ← ENNReal.ofReal_coe_nnreal,
        Real.coe_toNNReal _ (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (show ‖A (w₁ - w₂)‖ ≤ ‖A.toContinuousLinearMap‖ * ‖w₁ - w₂‖ from
          A.toContinuousLinearMap.le_opNorm _)
        (inv_nonneg.mpr hs_pos.le))
    exact hlip.isBounded_image hΩb
  obtain ⟨-, hgrad0, hu'_cd, hu'_conv⟩ := mongeAmpereSectionPotential_props hΩ hy hh A hu_cd hu_conv
  have hslope0 : innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u' 0) = 0 := by
    rw [show ∇ u' 0 = 0 from hgrad0]; ext w; simp
  have hS_eq : ∀ t, TauCeti.convexSection (T ⁻¹' Ω) u' 0 (innerₗ _ (∇ u' 0)) t =
      T ⁻¹' TauCeti.convexSection Ω u y (innerₗ _ (∇ u y)) (t * h) :=
    fun t ↦ by rw [hslope0]; exact mongeAmpereSection_convexSection Ω u y hh A t
  have hS1_eq : TauCeti.convexSection (T ⁻¹' Ω) u' 0 (innerₗ _ (∇ u' 0)) 1 = T ⁻¹' S_h := by
    simpa only [one_mul] using hS_eq 1
  have hS_open : IsOpen S_h := isOpen_convexSection hΩ hu_cd.continuousOn y _ h
  obtain ⟨hmem_iff, hnorm_f'⟩ :=
    mongeAmpereSectionRHS_memLp_and_eLpNorm hn y hh hdetA hS_open.measurableSet
  have hv'_cd : ContDiffOn ℝ 2 v' (T ⁻¹' S_h) := by
    have hT_cd : ContDiff ℝ 2 T := by
      rw [show T = fun z ↦ y + Real.sqrt h • A.symm z from mongeAmpereSectionMap_def y h A]
      exact contDiff_const.add ((A.symm.contDiff.of_le le_top).const_smul (Real.sqrt h))
    rw [show v' = fun z ↦ v (T z) - c₀ from mongeAmpereSectionSol_def v y h A c₀]
    exact (hv_cd.comp hT_cd.contDiffOn (mapsTo_preimage T S_h)).sub contDiffOn_const
  intro x hx z hz
  let x' : EuclideanSpace ℝ (Fin n) := (Real.sqrt h)⁻¹ • A (x - y)
  let z' : EuclideanSpace ℝ (Fin n) := (Real.sqrt h)⁻¹ • A (z - y)
  have hTx' : T x' = x := by simp [T, x', map_smul, smul_smul, mul_inv_cancel₀ hs_pos.ne']
  have hTz' : T z' = z := by simp [T, z', map_smul, smul_smul, mul_inv_cancel₀ hs_pos.ne']
  have hres := hInt (u := u') (v := v') (f := f') (b := b') (hΩ.preimage hT_cont) hOm'_bdd
    (by simpa [T] using hy) hu'_cd hu'_conv
    (fun w hw ↦ by
      obtain ⟨-, hdw, -⟩ :=
        mongeAmpere_sectionPotential_identities hh hdetA (hu_cd.contDiffAt (hΩ.mem_nhds hw))
      rw [hdw]; exact hdet (T w) hw)
    (by rw [hS1_eq, ← image_normalizingMap_eq_preimage_sectionMap y hh A]; exact hball₁)
    (by rw [hS1_eq, ← image_normalizingMap_eq_preimage_sectionMap y hh A]; exact hball₂)
    (fun t ht0 ht1 ↦ by
      rw [hS_eq t, ← hT_eq_h, ← hT_homeo.preimage_closure]
      exact preimage_mono (hsub_cl (t * h) (mul_pos ht0 hh) (mul_lt_of_lt_one_left hh ht1)))
    (fun w hw ↦ by
      rw [hS1_eq] at hw
      simpa only [b', mongeAmpereSectionDrift_apply, norm_smul, Real.norm_eq_abs,
        abs_of_pos hs_pos] using hb' (T w) hw)
    (hS1_eq ▸ hmem_iff.mpr hf) (hS1_eq ▸ hv'_cd)
    hV0 (fun w hw ↦ by
      rw [hS1_eq] at hw; dsimp only [v']; rw [mongeAmpereSectionSol_apply]; exact hV (T w) hw)
    (fun w hw ↦ by
      rw [hS1_eq] at hw
      have hwΩ : T w ∈ Ω := (TauCeti.mem_convexSection_iff.mp hw).1
      dsimp only [f']
      rw [linearizedMongeAmpereDriftOp_sectionRescale b y hh hdetA c₀
        (hu_cd.contDiffAt (hΩ.mem_nhds hwΩ)) (hv_cd.contDiffAt (hS_open.mem_nhds hw)),
        heq (T w) hw, mongeAmpereSectionRHS_apply])
    x' (by rw [hS_eq (1 / 2), one_div_mul_eq_div, mem_preimage, hTx']; exact hx)
    z' (by rw [hS_eq (1 / 2), one_div_mul_eq_div, mem_preimage, hTz']; exact hz)
  have hv_diff : v' x' - v' z' = v x - v z := by
    dsimp only [v']
    dsimp only [T] at hTx' hTz'
    rw [mongeAmpereSectionSol_apply, mongeAmpereSectionSol_apply, hTx', hTz',
      sub_sub_sub_cancel_right]
  have hxz : x' - z' = (Real.sqrt h)⁻¹ • A (x - z) := by
    simp only [x', z', ← smul_sub, ← map_sub, show (x - y) - (z - y) = x - z by abel]
  rwa [hv_diff, hxz, hS1_eq, hnorm_f', ENNReal.toReal_mul, ENNReal.toReal_ofReal hs_pos.le] at hres

/-- **Rescaled interior section Hölder estimate with bounded drift**: pulling back
`le_linearizedMongeAmpere_drift_interior_holder` across `T z = y + √h • A⁻¹ z` with `‖A‖ ≤ ΛA`. -/
theorem le_linearizedMongeAmpere_drift_rescaled_section_holder
    {n : ℕ} (hn : 0 < n) {r₁ r₂ lam Lam M h ΛA : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hM : 0 ≤ M) (hh : 0 < h) (hΛA : 0 < ΛA) :
    ∃ (β₀ : ℝ≥0) (C : ℝ), 0 < β₀ ∧ β₀ < 1 ∧ 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} {u v f : EuclideanSpace ℝ (Fin n) → ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {y : EuclideanSpace ℝ (Fin n)}
        {A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)} {V_sup : ℝ},
        IsOpen Ω → Bornology.IsBounded Ω → y ∈ Ω →
        ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        A.toLinearMap.det = 1 →
        ‖(A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤ ΛA →
        let S_h := TauCeti.convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h
        let S_half :=
          TauCeti.convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) (h / 2)
        ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆
          (fun z ↦ (Real.sqrt h)⁻¹ • A (z - y)) '' S_h →
        (fun z ↦ (Real.sqrt h)⁻¹ • A (z - y)) '' S_h ⊆
          ball (0 : EuclideanSpace ℝ (Fin n)) r₂ →
        (∀ h' : ℝ, 0 < h' → h' < h →
          closure (TauCeti.convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h')
            ⊆ Ω) →
        (∀ z ∈ S_h, ‖b z‖ ≤ M) →
        MemLp f n (volume.restrict S_h) →
        ContDiffOn ℝ 2 v S_h →
        0 ≤ V_sup → (∀ z ∈ S_h, |v z| ≤ V_sup) →
        (∀ z ∈ S_h, linearizedMongeAmpereDriftOp u b v z = f z) →
        ∀ x ∈ S_half, ∀ z ∈ S_half,
          |v x - v z| ≤ C * ((Real.sqrt h)⁻¹ * ΛA) ^ (β₀ : ℝ) * max 1 (Real.sqrt h) *
            ‖x - z‖ ^ (β₀ : ℝ) * (V_sup + (eLpNorm f n (volume.restrict S_h)).toReal) := by
  obtain ⟨β₀, C, hβ₀, hβ₀1, hC, hInt⟩ :=
    le_linearizedMongeAmpere_drift_interior_holder hn hr₁ hr₁₂ hlam hlamLam
      (show 0 ≤ Real.sqrt h * ΛA * M by positivity)
  refine ⟨β₀, C, hβ₀, hβ₀1, hC, fun {Ω u v f b y A V_sup} hΩ hΩb hy hu_cd hu_conv hdet hdetA
    hAnorm hball₁ hball₂ hsub_cl hb hf hv_cd hV0 hV heq x hx z hz ↦ ?_⟩
  set S_h := TauCeti.convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h
  have hres := lma_apply_interior_holder_on_section hn (c₀ := 0) hInt hΩ hΩb hy hh hu_cd hu_conv
    hdet hdetA hball₁ hball₂ hsub_cl
    (fun w hw ↦ (mul_le_mul_of_nonneg_left ((A.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul hAnorm (hb w hw) (norm_nonneg _) hΛA.le)) (Real.sqrt_nonneg _)).trans_eq
      (by ring))
    hf hv_cd hV0 (fun w hw ↦ by simpa using hV w hw) heq x hx z hz
  have hnorm : ‖(Real.sqrt h)⁻¹ • A (x - z)‖ ≤ (Real.sqrt h)⁻¹ * ΛA * ‖x - z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hh)), mul_assoc]
    exact mul_le_mul_of_nonneg_left ((A.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hAnorm (norm_nonneg _))) (by positivity)
  have hpow : ‖(Real.sqrt h)⁻¹ • A (x - z)‖ ^ (β₀ : ℝ) ≤
      ((Real.sqrt h)⁻¹ * ΛA) ^ (β₀ : ℝ) * ‖x - z‖ ^ (β₀ : ℝ) := by
    rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hnorm β₀.coe_nonneg
  have hsum : V_sup + Real.sqrt h * (eLpNorm f n (volume.restrict S_h)).toReal ≤
      max 1 (Real.sqrt h) * (V_sup + (eLpNorm f n (volume.restrict S_h)).toReal) := by
    nlinarith [le_max_left 1 (Real.sqrt h), le_max_right 1 (Real.sqrt h),
      ENNReal.toReal_nonneg (a := eLpNorm f n (volume.restrict S_h))]
  calc |v x - v z|
      ≤ C * (((Real.sqrt h)⁻¹ * ΛA) ^ (β₀ : ℝ) * ‖x - z‖ ^ (β₀ : ℝ)) *
          (max 1 (Real.sqrt h) * (V_sup + (eLpNorm f n (volume.restrict S_h)).toReal)) :=
        hres.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow hC.le) hsum
          (by positivity) (by positivity))
    _ = C * ((Real.sqrt h)⁻¹ * ΛA) ^ (β₀ : ℝ) * max 1 (Real.sqrt h) * ‖x - z‖ ^ (β₀ : ℝ) *
          (V_sup + (eLpNorm f n (volume.restrict S_h)).toReal) := by ring

/-- **Uniform compact-subset interior Hölder regularity with bounded drift** on a bounded
uniformly convex `C³` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`) with boundary datum `φ_u` having `C³`
modulus `ωφ` on `Ω`: the exponent `β₀ ∈ (0, 1)` is universal and for every compact
`K ⊆ Ω` there exists `C_K > 0` such that
`|v x - v z| ≤ C_K * ‖x - z‖^{β₀} * (V_sup + ‖f‖_{Lⁿ(Ω)})` for all `x, z ∈ K`. -/
@[megatheorem_corollary]
theorem le_linearizedMongeAmpere_drift_compact_interior_holder
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {lam Lam Mφ M : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ) (hM : 0 ≤ M)
    {ωφ : ℝ → ℝ} (hω : Filter.Tendsto ωφ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ∃ β₀ : ℝ≥0, 0 < β₀ ∧ β₀ < 1 ∧
      ∀ {K : Set (EuclideanSpace ℝ (Fin n))}, IsCompact K → K ⊆ Ω →
        ∃ C_K : ℝ, 0 < C_K ∧
          ∀ {u φ_u v f : EuclideanSpace ℝ (Fin n) → ℝ}
            {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {V_sup : ℝ},
            ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
            (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
            ContinuousOn φ_u (closure Ω) → ContDiffOn ℝ 3 φ_u Ω →
            (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ_u x‖ ≤ Mφ) →
            (∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y →
              ‖iteratedFDeriv ℝ 3 φ_u x - iteratedFDeriv ℝ 3 φ_u y‖ ≤
                ωφ ‖x - y‖) →
            Set.EqOn u φ_u (frontier Ω) →
            (∀ x ∈ Ω, ‖b x‖ ≤ M) →
            MemLp f n (volume.restrict Ω) →
            ContDiffOn ℝ 2 v Ω →
            0 ≤ V_sup → (∀ x ∈ Ω, |v x| ≤ V_sup) →
            (∀ x ∈ Ω, linearizedMongeAmpereDriftOp u b v x = f x) →
            ∀ x ∈ K, ∀ z ∈ K,
              |v x - v z| ≤ C_K * ‖x - z‖ ^ (β₀ : ℝ) *
                (V_sup + (eLpNorm f n (volume.restrict Ω)).toReal) := by
  obtain ⟨r₁, r₂, c₁, C₁, K₀, hr₁, hr₁₂, hc₁, hc₁C₁, hK₀, hLoc⟩ :=
    savin_tangent_section_localization hΩ hlam hlamLam hMφ hω
  let H_max : ℝ := max 1 (C₁ * (diam Ω) ^ 2)
  let B₀ : ℝ := max 3 (Real.sqrt H_max * (1 + Real.log H_max))
  have hB₀ : 0 < B₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨β₀, C_int, hβ₀, hβ₀1, hC_int, hInt⟩ :=
    le_linearizedMongeAmpere_drift_interior_holder hΩ.dim_pos hr₁ hr₁₂ hlam hlamLam
      (M := K₀ * B₀ * M) (by positivity)
  refine ⟨β₀, hβ₀, hβ₀1, fun {K} hK_comp hK_sub ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx ↦ hx.elim⟩
  obtain ⟨-, hinf_pos, hinf_diam⟩ := frontier_nonempty_and_infDist_bounds hΩ
  obtain ⟨x_min, hx_min_mem, hx_min⟩ := hK_comp.exists_isMinOn hK_ne
    (Metric.continuous_infDist_pt (frontier Ω)).continuousOn
  set d_K : ℝ := infDist x_min (frontier Ω)
  have hd_K : 0 < d_K := hinf_pos x_min (hK_sub hx_min_mem)
  have hlow_h : 0 < c₁ * d_K ^ 2 := by positivity
  let L_K : ℝ := K₀ * (1 + max |Real.log (c₁ * d_K ^ 2)| |Real.log H_max|)
  have hL_K : 0 < L_K := by positivity
  let ρ_K : ℝ := r₁ * Real.sqrt (c₁ * d_K ^ 2) / (2 * L_K)
  have hρ_K : 0 < ρ_K := by positivity
  let C_K : ℝ := max (C_int * (L_K / Real.sqrt (c₁ * d_K ^ 2)) ^ (β₀ : ℝ) *
      max 1 (Real.sqrt H_max)) (2 * ρ_K ^ (-(β₀ : ℝ)))
  refine ⟨C_K, lt_of_lt_of_le (by positivity) (le_max_right _ _),
    fun {u φ_u v f b V_sup} hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hφ_mod hbdry hb hf hv_cd
      hV0 hV heq x hx z hz ↦ ?_⟩
  rcases lt_or_ge ‖x - z‖ ρ_K with hlt | hge
  · obtain ⟨h, A, ⟨hh, hc₁_le, hC₁_le, -, hsub_cl, hdetA, hAnorm, -, hball₁, hball₂⟩⟩ :=
      hLoc hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hφ_mod hbdry x (hK_sub hx)
    have hh_low : c₁ * d_K ^ 2 ≤ h :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd_K.le (hx_min hx) 2) hc₁.le).trans hc₁_le
    have hh_up : h ≤ H_max :=
      (hC₁_le.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ infDist_nonneg (hinf_diam x (hK_sub hx)) 2)
        (hc₁.le.trans hc₁C₁))).trans (le_max_right _ _)
    have hA_le : ‖A.toContinuousLinearMap‖ ≤ L_K := by
      have hlog : |Real.log h| ≤ max |Real.log (c₁ * d_K ^ 2)| |Real.log H_max| := by
        refine abs_le.mpr ⟨?_,
          (Real.log_le_log hh hh_up).trans ((le_abs_self _).trans (le_max_right _ _))⟩
        linarith [Real.log_le_log hlow_h hh_low, neg_abs_le (Real.log (c₁ * d_K ^ 2)),
          le_max_left |Real.log (c₁ * d_K ^ 2)| |Real.log H_max|]
      exact hAnorm.trans (mul_le_mul_of_nonneg_left (by linarith) hK₀.le)
    set S_h := TauCeti.convexSection Ω u x (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x)) h
    have hS_sub : S_h ⊆ Ω := fun _ hw ↦ (TauCeti.mem_convexSection_iff.mp hw).1
    have hnorm_xz : ‖(Real.sqrt h)⁻¹ • A (x - z)‖ ≤ (L_K / Real.sqrt (c₁ * d_K ^ 2)) * ‖x - z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hh)),
        div_eq_mul_inv, mul_comm L_K, mul_assoc]
      exact mul_le_mul (inv_anti₀ (Real.sqrt_pos.mpr hlow_h) (Real.sqrt_le_sqrt hh_low))
        ((A.toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hA_le (norm_nonneg _)))
        (norm_nonneg _) (by positivity)
    have hlt_half : ‖(Real.sqrt h)⁻¹ • A (x - z)‖ < r₁ / 2 :=
      hnorm_xz.trans_lt ((mul_lt_mul_of_pos_left hlt (by positivity)).trans_eq (by
        simp only [ρ_K]; field_simp [hL_K.ne', (Real.sqrt_pos.mpr hlow_h).ne']))
    have hres := lma_apply_interior_holder_on_section hΩ.dim_pos (c₀ := 0) hInt hΩ.isOpen
      hΩ.isBounded (hK_sub hx) hh hu_cd hu_conv hdet hdetA hball₁ hball₂ hsub_cl
      (fun w hw ↦
        lma_rescaled_drift_bound hh (le_max_left _ _) hh_up hK₀ hM hAnorm (hb w (hS_sub hw)))
      (hf.mono_measure (Measure.restrict_mono hS_sub le_rfl)) (hv_cd.mono hS_sub)
      hV0 (fun w hw ↦ by simpa using hV w (hS_sub hw)) (fun w hw ↦ heq w (hS_sub hw))
      x (TauCeti.mem_convexSection_iff.mpr ⟨hK_sub hx, by simp [half_pos hh]⟩)
      z (lma_mem_half_section_of_norm_lt hΩ.isOpen (hK_sub hx) hh hu_cd hu_conv hball₁ hlt_half)
    have hpow : ‖(Real.sqrt h)⁻¹ • A (x - z)‖ ^ (β₀ : ℝ) ≤
        (L_K / Real.sqrt (c₁ * d_K ^ 2)) ^ (β₀ : ℝ) * ‖x - z‖ ^ (β₀ : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) hnorm_xz β₀.coe_nonneg
    have hf_mono : (eLpNorm f n (volume.restrict S_h)).toReal ≤
        (eLpNorm f n (volume.restrict Ω)).toReal :=
      ENNReal.toReal_mono hf.eLpNorm_lt_top.ne
        (eLpNorm_mono_measure f (Measure.restrict_mono hS_sub le_rfl))
    have hsum : V_sup + Real.sqrt h * (eLpNorm f n (volume.restrict S_h)).toReal ≤
        max 1 (Real.sqrt H_max) * (V_sup + (eLpNorm f n (volume.restrict Ω)).toReal) := by
      have hsq : Real.sqrt h ≤ max 1 (Real.sqrt H_max) :=
        (Real.sqrt_le_sqrt hh_up).trans (le_max_right _ _)
      nlinarith [le_max_left 1 (Real.sqrt H_max),
        ENNReal.toReal_nonneg (a := eLpNorm f n (volume.restrict S_h)),
        ENNReal.toReal_nonneg (a := eLpNorm f n (volume.restrict Ω))]
    calc |v x - v z|
        ≤ C_int * ((L_K / Real.sqrt (c₁ * d_K ^ 2)) ^ (β₀ : ℝ) * ‖x - z‖ ^ (β₀ : ℝ)) *
            (max 1 (Real.sqrt H_max) * (V_sup + (eLpNorm f n (volume.restrict Ω)).toReal)) :=
          hres.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow hC_int.le) hsum
            (by positivity) (by positivity))
      _ = (C_int * (L_K / Real.sqrt (c₁ * d_K ^ 2)) ^ (β₀ : ℝ) * max 1 (Real.sqrt H_max)) *
            ‖x - z‖ ^ (β₀ : ℝ) * (V_sup + (eLpNorm f n (volume.restrict Ω)).toReal) := by ring
      _ ≤ C_K * ‖x - z‖ ^ (β₀ : ℝ) * (V_sup + (eLpNorm f n (volume.restrict Ω)).toReal) := by
            gcongr; exact le_max_left _ _
  · have hsep :=
      abs_sub_le_of_norm_ge (β := β₀) (hV x (hK_sub hx)) (hV z (hK_sub hz)) hV0 hρ_K hge
    calc |v x - v z|
        ≤ 2 * ρ_K ^ (-(β₀ : ℝ)) * ‖x - z‖ ^ (β₀ : ℝ) * V_sup := by linarith
      _ ≤ 2 * ρ_K ^ (-(β₀ : ℝ)) * ‖x - z‖ ^ (β₀ : ℝ) *
            (V_sup + (eLpNorm f n (volume.restrict Ω)).toReal) := by
          gcongr; linarith [ENNReal.toReal_nonneg (a := eLpNorm f n (volume.restrict Ω))]
      _ ≤ C_K * ‖x - z‖ ^ (β₀ : ℝ) * (V_sup + (eLpNorm f n (volume.restrict Ω)).toReal) := by
          gcongr; exact le_max_right _ _

/-- Step 1 near-boundary tangent-section Hölder estimate for normalized solutions. -/
private lemma lma_step1_tangent_holder {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {r₁ r₂ c₁ C₁ K₀ lam Lam M δ C_int : ℝ} {β₀ β γ : ℝ≥0}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hc₁ : 0 < c₁) (hc₁C₁ : c₁ ≤ C₁) (hK₀ : 0 < K₀)
    (hM : 0 ≤ M) (hC_int : 0 < C_int) (hβ : 0 < β) (hβ_le_β₀ : (β : ℝ) ≤ (β₀ : ℝ))
    (hγ_lt1 : (γ : ℝ) < 1) (hγ_sub_β : 0 < (γ : ℝ) - (β : ℝ))
    (hInt : InteriorHolderBound n r₁ r₂ lam Lam
      (K₀ * max 3 (Real.sqrt (max 1 (C₁ * (diam Ω) ^ 2)) *
        (1 + Real.log (max 1 (C₁ * (diam Ω) ^ 2)))) * M) β₀ C_int)
    {u v f : EuclideanSpace ℝ (Fin n) → ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hdet : ∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam)
    (hb : ∀ x ∈ Ω, ‖b x‖ ≤ M) (hf : MemLp f n (volume.restrict Ω))
    (hf_le1 : (eLpNorm f n (volume.restrict Ω)).toReal ≤ 1)
    (hv_cd : ContDiffOn ℝ 2 v Ω) (heq : ∀ x ∈ Ω, linearizedMongeAmpereDriftOp u b v x = f x)
    (hptw : ∀ x₀ ∈ frontier Ω, ∀ x ∈ Ω, ‖x - x₀‖ < δ → |v x - v x₀| ≤ ‖x - x₀‖ ^ (γ : ℝ))
    {y z : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω)
    {h : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hh : 0 < h) (hc₁_le : c₁ * (infDist y (frontier Ω)) ^ 2 ≤ h)
    (hC₁_le : h ≤ C₁ * (infDist y (frontier Ω)) ^ 2)
    (hx₀_fr : x₀ ∈ frontier Ω)
    (hx₀_cl : x₀ ∈ closure (TauCeti.convexSection Ω u y (innerₗ _ (∇ u y)) h))
    (hsub_cl : ∀ h' : ℝ, 0 < h' → h' < h →
      closure (TauCeti.convexSection Ω u y (innerₗ _ (∇ u y)) h') ⊆ Ω)
    (hdetA : A.toLinearMap.det = 1)
    (hAnorm : ‖A.toContinuousLinearMap‖ ≤ K₀ * (1 + |Real.log h|))
    (hAsymm : ‖A.symm.toContinuousLinearMap‖ ≤ K₀ * (1 + |Real.log h|))
    (hball₁ : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆
      (fun w ↦ (Real.sqrt h)⁻¹ • A (w - y)) '' TauCeti.convexSection Ω u y (innerₗ _ (∇ u y)) h)
    (hball₂ : (fun w ↦ (Real.sqrt h)⁻¹ • A (w - y)) ''
      TauCeti.convexSection Ω u y (innerₗ _ (∇ u y)) h ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂)
    (hr_e : infDist y (frontier Ω) < Real.exp (-1)) (hh_e : h < Real.exp (-1))
    (h2C₂ : 2 * (r₂ * Real.sqrt C₁ * (K₀ * (3 + |Real.log c₁|))) *
      infDist y (frontier Ω) * |Real.log (infDist y (frontier Ω))| < δ)
    (hyz : ‖y - z‖ < min 1 (r₁ * Real.sqrt c₁ / (2 * (K₀ * (3 + |Real.log c₁|)))) *
      infDist y (frontier Ω) / |Real.log (infDist y (frontier Ω))|) :
    let L₀ := K₀ * (3 + |Real.log c₁|)
    let C₂ := r₂ * Real.sqrt C₁ * L₀
    |v y - v z| ≤
      C_int * (2 * r₂) ^ ((β₀ : ℝ) - (β : ℝ)) * (L₀ / Real.sqrt c₁) ^ (β : ℝ) *
        ((2 * C₂) ^ (γ : ℝ) + Real.sqrt C₁) *
        ((((γ : ℝ) + (β : ℝ)) / ((γ : ℝ) - (β : ℝ))) ^ ((γ : ℝ) + (β : ℝ))) *
        ‖y - z‖ ^ (β : ℝ) := by
  intro L₀ C₂
  obtain ⟨-, hinf_pos, hinf_diam⟩ := frontier_nonempty_and_infDist_bounds hΩ
  set r := infDist y (frontier Ω)
  have hr_pos : 0 < r := hinf_pos y hy
  obtain ⟨hr_lt1, hlogr_gt1⟩ := one_lt_abs_log_of_lt_exp_neg_one hr_pos hr_e
  obtain ⟨hh_lt1, -⟩ := one_lt_abs_log_of_lt_exp_neg_one hh hh_e
  have hC₁_pos : 0 < C₁ := hc₁.trans_le hc₁C₁
  have hr₂ : 0 < r₂ := hr₁.trans_le hr₁₂
  have hL₀ : 0 < L₀ := by positivity
  have hC₂ : 0 < C₂ := mul_pos (mul_pos hr₂ (Real.sqrt_pos.mpr hC₁_pos)) hL₀
  have hlogh : 1 + |Real.log h| ≤ (3 + |Real.log c₁|) * |Real.log r| := by
    have hlogr_neg : 1 < -Real.log r := by
      rwa [abs_of_nonpos (Real.log_nonpos hr_pos.le hr_lt1.le)] at hlogr_gt1
    rw [abs_of_nonpos (Real.log_nonpos hh.le hh_lt1.le),
      abs_of_nonpos (Real.log_nonpos hr_pos.le hr_lt1.le)]
    have h1 := Real.log_le_log (by positivity : 0 < c₁ * r ^ 2) hc₁_le
    rw [Real.log_mul hc₁.ne' (pow_pos hr_pos 2).ne', Real.log_pow] at h1; push_cast at h1
    have hmul : |Real.log c₁| ≤ |Real.log c₁| * (-Real.log r) :=
      le_mul_of_one_le_right (abs_nonneg _) hlogr_neg.le
    linarith [neg_abs_le (Real.log c₁), h1, hlogr_neg, hmul]
  have hA_L₀ : ‖A.toContinuousLinearMap‖ ≤ L₀ * |Real.log r| :=
    hAnorm.trans (by
      rw [show L₀ * |Real.log r| = K₀ * ((3 + |Real.log c₁|) * |Real.log r|) by simp [L₀]; ring]
      exact mul_le_mul_of_nonneg_left hlogh hK₀.le)
  have hAsymm_L₀ : ‖A.symm.toContinuousLinearMap‖ ≤ L₀ * |Real.log r| :=
    hAsymm.trans (by
      rw [show L₀ * |Real.log r| = K₀ * ((3 + |Real.log c₁|) * |Real.log r|) by simp [L₀]; ring]
      exact mul_le_mul_of_nonneg_left hlogh hK₀.le)
  have hsqh_up : Real.sqrt h ≤ Real.sqrt C₁ * r :=
    (Real.sqrt_le_sqrt hC₁_le).trans_eq (by rw [Real.sqrt_mul hC₁_pos.le, Real.sqrt_sq hr_pos.le])
  have hsqh_low : Real.sqrt c₁ * r ≤ Real.sqrt h := by
    rw [← Real.sqrt_sq hr_pos.le, ← Real.sqrt_mul hc₁.le]
    exact Real.sqrt_le_sqrt hc₁_le
  set S_h := TauCeti.convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h
  have hS_sub : S_h ⊆ Ω := fun _ hw ↦ (TauCeti.mem_convexSection_iff.mp hw).1
  have hSh_ball : S_h ⊆ ball y (C₂ * r * |Real.log r|) := fun w hw ↦ by
    have hw' : ‖(Real.sqrt h)⁻¹ • A (w - y)‖ < r₂ := by
      simpa [mem_ball_zero_iff] using hball₂ ⟨w, hw, rfl⟩
    have hw_eq : w - y = Real.sqrt h • A.symm ((Real.sqrt h)⁻¹ • A (w - y)) := by
      simp [map_smul, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hh).ne']
    rw [mem_ball, dist_eq_norm, hw_eq, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr hh)]
    have hlt1 : ‖A.symm ((Real.sqrt h)⁻¹ • A (w - y))‖ < L₀ * |Real.log r| * r₂ :=
      ((A.symm.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hAsymm_L₀ (norm_nonneg _))).trans_lt
        (mul_lt_mul_of_pos_left hw' (by positivity))
    calc Real.sqrt h * ‖A.symm ((Real.sqrt h)⁻¹ • A (w - y))‖
        < Real.sqrt h * (L₀ * |Real.log r| * r₂) :=
          mul_lt_mul_of_pos_left hlt1 (Real.sqrt_pos.mpr hh)
      _ ≤ Real.sqrt C₁ * r * (L₀ * |Real.log r| * r₂) :=
          mul_le_mul_of_nonneg_right hsqh_up (by positivity)
      _ = C₂ * r * |Real.log r| := by simp [C₂]; ring
  have hx₀_dist : ‖x₀ - y‖ ≤ C₂ * r * |Real.log r| := by
    simpa [mem_closedBall, dist_eq_norm] using
      closure_ball_subset_closedBall (closure_mono hSh_ball hx₀_cl)
  have hV_sec : ∀ w ∈ S_h, |v w - v x₀| ≤ (2 * C₂ * r * |Real.log r|) ^ (γ : ℝ) := fun w hw ↦ by
    have hw_y : ‖w - y‖ < C₂ * r * |Real.log r| := by
      simpa [mem_ball, dist_eq_norm] using hSh_ball hw
    have hwx₀ : ‖w - x₀‖ < 2 * C₂ * r * |Real.log r| := by
      have := norm_sub_le (w - y) (x₀ - y)
      rw [show (w - y) - (x₀ - y) = w - x₀ by abel] at this; linarith
    exact (hptw x₀ hx₀_fr w (hS_sub hw) (hwx₀.trans h2C₂)).trans
      (Real.rpow_le_rpow (norm_nonneg _) hwx₀.le γ.coe_nonneg)
  have hnorm_yz :
      ‖(Real.sqrt h)⁻¹ • A (y - z)‖ ≤ (L₀ / Real.sqrt c₁) * (|Real.log r| / r) * ‖y - z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hh))]
    calc (Real.sqrt h)⁻¹ * ‖A (y - z)‖
        ≤ (Real.sqrt c₁ * r)⁻¹ * (L₀ * |Real.log r| * ‖y - z‖) :=
          mul_le_mul (inv_anti₀ (by positivity) hsqh_low)
            ((A.toContinuousLinearMap.le_opNorm _).trans
              (mul_le_mul_of_nonneg_right hA_L₀ (norm_nonneg _)))
            (norm_nonneg _) (by positivity)
      _ = (L₀ / Real.sqrt c₁) * (|Real.log r| / r) * ‖y - z‖ := by ring
  have hnorm_lt : ‖(Real.sqrt h)⁻¹ • A (y - z)‖ < r₁ / 2 := by
    refine hnorm_yz.trans_lt ((mul_lt_mul_of_pos_left hyz (by positivity)).trans_le ?_)
    have hrew : (L₀ / Real.sqrt c₁) * (|Real.log r| / r) *
        (min 1 (r₁ * Real.sqrt c₁ / (2 * L₀)) * r / |Real.log r|) =
        (L₀ / Real.sqrt c₁) * min 1 (r₁ * Real.sqrt c₁ / (2 * L₀)) := by
      field_simp [hr_pos.ne', (lt_trans zero_lt_one hlogr_gt1).ne', (Real.sqrt_pos.mpr hc₁).ne']
    rw [hrew]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
      (by field_simp [hL₀.ne', (Real.sqrt_pos.mpr hc₁).ne'])
  have hh_up : h ≤ max 1 (C₁ * (diam Ω) ^ 2) :=
    (hC₁_le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_pos.le (hinf_diam y hy) 2)
      hC₁_pos.le)).trans (le_max_right _ _)
  have hres := lma_apply_interior_holder_on_section hΩ.dim_pos (c₀ := v x₀) hInt hΩ.isOpen
    hΩ.isBounded hy hh hu_cd hu_conv hdet hdetA hball₁ hball₂ hsub_cl
    (fun w hw ↦
      lma_rescaled_drift_bound hh (le_max_left _ _) hh_up hK₀ hM hAnorm (hb w (hS_sub hw)))
    (hf.mono_measure (Measure.restrict_mono hS_sub le_rfl)) (hv_cd.mono hS_sub)
    (by positivity) hV_sec (fun w hw ↦ heq w (hS_sub hw))
    y (TauCeti.mem_convexSection_iff.mpr ⟨hy, by simp [half_pos hh]⟩)
    z (lma_mem_half_section_of_norm_lt hΩ.isOpen hy hh hu_cd hu_conv hball₁ hnorm_lt)
  have hpow_b : ‖(Real.sqrt h)⁻¹ • A (y - z)‖ ^ (β : ℝ) ≤
      (L₀ / Real.sqrt c₁) ^ (β : ℝ) * (|Real.log r| / r) ^ (β : ℝ) * ‖y - z‖ ^ (β : ℝ) := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hnorm_yz β.coe_nonneg
  have hpow0 : ‖(Real.sqrt h)⁻¹ • A (y - z)‖ ^ (β₀ : ℝ) ≤
      (2 * r₂) ^ ((β₀ : ℝ) - (β : ℝ)) * ((L₀ / Real.sqrt c₁) ^ (β : ℝ) *
        (|Real.log r| / r) ^ (β : ℝ) * ‖y - z‖ ^ (β : ℝ)) :=
    (rpow_le_mul_rpow_of_le (norm_nonneg _) (by linarith) hβ hβ_le_β₀).trans
      (mul_le_mul_of_nonneg_left hpow_b (by positivity))
  have hf_sec : Real.sqrt h * (eLpNorm f n (volume.restrict S_h)).toReal ≤ Real.sqrt C₁ * r := by
    have hfn : (eLpNorm f n (volume.restrict S_h)).toReal ≤ 1 :=
      (ENNReal.toReal_mono hf.eLpNorm_lt_top.ne
        (eLpNorm_mono_measure f (Measure.restrict_mono hS_sub le_rfl))).trans hf_le1
    nlinarith [Real.sqrt_nonneg h, ENNReal.toReal_nonneg (a := eLpNorm f n (volume.restrict S_h))]
  have hr_le : r ≤ (r * |Real.log r|) ^ (γ : ℝ) :=
    (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt1.le hγ_lt1.le :
      r ≤ r ^ (γ : ℝ)).trans (Real.rpow_le_rpow hr_pos.le
        (le_mul_of_one_le_right hr_pos.le hlogr_gt1.le) γ.coe_nonneg)
  have hbr : (2 * C₂ * r * |Real.log r|) ^ (γ : ℝ) + Real.sqrt C₁ * r ≤
      ((2 * C₂) ^ (γ : ℝ) + Real.sqrt C₁) * (r * |Real.log r|) ^ (γ : ℝ) := by
    rw [show 2 * C₂ * r * |Real.log r| = (2 * C₂) * (r * |Real.log r|) by ring,
      Real.mul_rpow (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hr_le (Real.sqrt_nonneg C₁)
    linarith
  have hdec : (|Real.log r| / r) ^ (β : ℝ) * (r * |Real.log r|) ^ (γ : ℝ) ≤
      (((γ : ℝ) + (β : ℝ)) / ((γ : ℝ) - (β : ℝ))) ^ ((γ : ℝ) + (β : ℝ)) := by
    rw [Real.div_rpow (abs_nonneg _) hr_pos.le, Real.mul_rpow hr_pos.le (abs_nonneg _),
      div_eq_mul_inv, ← Real.rpow_neg hr_pos.le]
    have hcomb : |Real.log r| ^ (β : ℝ) * r ^ (-(β : ℝ)) * (r ^ (γ : ℝ) * |Real.log r| ^ (γ : ℝ)) =
        r ^ ((γ : ℝ) - (β : ℝ)) * |Real.log r| ^ ((γ : ℝ) + (β : ℝ)) := by
      rw [Real.rpow_sub hr_pos, Real.rpow_add (lt_trans zero_lt_one hlogr_gt1),
        div_eq_mul_inv, ← Real.rpow_neg hr_pos.le]; ring
    rw [hcomb]; exact rpow_mul_abs_log_rpow_le_const hγ_sub_β (by positivity) hr_pos hr_lt1.le
  calc |v y - v z|
      ≤ C_int * ((2 * r₂) ^ ((β₀ : ℝ) - (β : ℝ)) * ((L₀ / Real.sqrt c₁) ^ (β : ℝ) *
          (|Real.log r| / r) ^ (β : ℝ) * ‖y - z‖ ^ (β : ℝ))) *
          (((2 * C₂) ^ (γ : ℝ) + Real.sqrt C₁) * (r * |Real.log r|) ^ (γ : ℝ)) :=
        hres.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow0 hC_int.le)
          ((add_le_add_right hf_sec _).trans hbr) (by positivity) (by positivity))
    _ = C_int * (2 * r₂) ^ ((β₀ : ℝ) - (β : ℝ)) * (L₀ / Real.sqrt c₁) ^ (β : ℝ) *
          ((2 * C₂) ^ (γ : ℝ) + Real.sqrt C₁) *
          ((|Real.log r| / r) ^ (β : ℝ) * (r * |Real.log r|) ^ (γ : ℝ)) * ‖y - z‖ ^ (β : ℝ) := by
        ring
    _ ≤ _ := by gcongr

/-- Case 3 boundary-bridge Hölder estimate for near-boundary pairs separated relative to `rx`. -/
private lemma lma_case3_boundary_holder {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 3 Ω) {c₂ δ : ℝ} {α γ β : ℝ≥0}
    (hc₂ : 0 < c₂) (hc₂_le1 : c₂ ≤ 1) (hγ : 0 < γ) (hγα : γ ≤ α)
    (hγ_sub_β : 0 < (γ : ℝ) - (β : ℝ))
    {v ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hbdry_v : Set.EqOn v ψ (frontier Ω))
    (hψ_hol : ∀ x₀ ∈ frontier Ω, ∀ y₀ ∈ frontier Ω, |ψ x₀ - ψ y₀| ≤ ‖x₀ - y₀‖ ^ (α : ℝ))
    (hptw : ∀ x₀ ∈ frontier Ω, ∀ x ∈ Ω, ‖x - x₀‖ < δ → |v x - v x₀| ≤ ‖x - x₀‖ ^ (γ : ℝ))
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hry_le : infDist y (frontier Ω) ≤ infDist x (frontier Ω))
    (hrx_e : infDist x (frontier Ω) < Real.exp (-1))
    (hrx_δ : infDist x (frontier Ω) < δ)
    (hfar : c₂ * infDist x (frontier Ω) / |Real.log (infDist x (frontier Ω))| ≤ ‖x - y‖)
    (hsmall : ‖x - y‖ < Real.exp (-1)) :
    |v x - v y| ≤ ((c₂⁻¹) ^ (γ : ℝ) + (max 1 (diam Ω)) ^ ((α : ℝ) - (γ : ℝ)) *
        (2 * c₂⁻¹ + 1) ^ (γ : ℝ) + (c₂⁻¹) ^ (γ : ℝ)) *
        (((γ : ℝ) / ((γ : ℝ) - (β : ℝ))) ^ (γ : ℝ)) * ‖x - y‖ ^ (β : ℝ) := by
  obtain ⟨hfr_ne, hinf_pos, -⟩ := frontier_nonempty_and_infDist_bounds hΩ
  set rx := infDist x (frontier Ω); set ry := infDist y (frontier Ω)
  have hrx_pos : 0 < rx := hinf_pos x hx
  obtain ⟨hrx_lt1, hlogrx⟩ := one_lt_abs_log_of_lt_exp_neg_one hrx_pos hrx_e
  have hd_pos : 0 < ‖x - y‖ :=
    lt_of_lt_of_le (div_pos (mul_pos hc₂ hrx_pos) (lt_trans zero_lt_one hlogrx)) hfar
  obtain ⟨hd_lt1, hlogd⟩ := one_lt_abs_log_of_lt_exp_neg_one hd_pos hsmall
  have hrx_le : rx ≤ c₂⁻¹ * (‖x - y‖ * |Real.log ‖x - y‖|) := by
    rcases lt_or_ge rx ‖x - y‖ with hlt | hge
    · have h1 : 1 ≤ c₂⁻¹ := (one_le_inv₀ hc₂).mpr hc₂_le1
      nlinarith [le_mul_of_one_le_right hd_pos.le hlogd.le]
    · have hlm : |Real.log rx| ≤ |Real.log ‖x - y‖| := by
        rw [abs_of_nonpos (Real.log_nonpos hrx_pos.le hrx_lt1.le),
          abs_of_nonpos (Real.log_nonpos hd_pos.le hd_lt1.le)]
        linarith [Real.log_le_log hd_pos hge]
      have h2 := ((div_le_iff₀ (lt_trans zero_lt_one hlogrx)).mp hfar).trans
        (mul_le_mul_of_nonneg_left hlm hd_pos.le)
      have := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hc₂).le
      rwa [← mul_assoc, inv_mul_cancel₀ hc₂.ne', one_mul] at this
  obtain ⟨x₀, hx₀_fr, hx₀_eq⟩ := isClosed_frontier.exists_infDist_eq_dist hfr_ne x
  obtain ⟨y₀, hy₀_fr, hy₀_eq⟩ := isClosed_frontier.exists_infDist_eq_dist hfr_ne y
  have hxx₀ : ‖x - x₀‖ = rx := by rw [← dist_eq_norm, ← hx₀_eq]
  have hyy₀ : ‖y - y₀‖ = ry := by rw [← dist_eq_norm, ← hy₀_eq]
  have hx₀y₀_le : ‖x₀ - y₀‖ ≤ (2 * c₂⁻¹ + 1) * (‖x - y‖ * |Real.log ‖x - y‖|) := by
    have htri : ‖x₀ - y₀‖ ≤ ‖x - x₀‖ + ‖x - y‖ + ‖y - y₀‖ := by
      have h1 := norm_add_le (-(x - x₀) + (x - y)) (y - y₀)
      have h2 := norm_add_le (-(x - x₀)) (x - y)
      rw [show -(x - x₀) + (x - y) + (y - y₀) = x₀ - y₀ by abel] at h1
      rw [norm_neg] at h2; linarith
    rw [hxx₀, hyy₀] at htri; linarith [le_mul_of_one_le_right hd_pos.le hlogd.le]
  have hψ_bd : |v x₀ - v y₀| ≤ (max 1 (diam Ω)) ^ ((α : ℝ) - (γ : ℝ)) * ‖x₀ - y₀‖ ^ (γ : ℝ) := by
    rw [hbdry_v hx₀_fr, hbdry_v hy₀_fr]; refine (hψ_hol x₀ hx₀_fr y₀ hy₀_fr).trans ?_
    have hdiam : ‖x₀ - y₀‖ ≤ max 1 (diam Ω) := by
      rw [← dist_eq_norm, ← diam_closure]
      exact (dist_le_diam_of_mem hΩ.isBounded.closure (frontier_subset_closure hx₀_fr)
        (frontier_subset_closure hy₀_fr)).trans (le_max_right _ _)
    exact rpow_le_mul_rpow_of_le (norm_nonneg _) hdiam hγ (by exact_mod_cast hγα)
  have h1 := hptw x₀ hx₀_fr x hx (by rw [hxx₀]; exact hrx_δ)
  have h2 := hptw y₀ hy₀_fr y hy (by rw [hyy₀]; exact hry_le.trans_lt hrx_δ)
  rw [hxx₀] at h1; rw [hyy₀] at h2
  have htri_v : |v x - v y| ≤ |v x - v x₀| + |v x₀ - v y₀| + |v y - v y₀| := by
    have := abs_sub_le (v x) (v x₀) (v y)
    have := abs_sub_le (v x₀) (v y₀) (v y); rw [abs_sub_comm (v y₀) (v y)] at this; linarith
  have hlog_bd : (‖x - y‖ * |Real.log ‖x - y‖|) ^ (γ : ℝ) ≤
      (((γ : ℝ) / ((γ : ℝ) - (β : ℝ))) ^ (γ : ℝ)) * ‖x - y‖ ^ (β : ℝ) := by
    rw [Real.mul_rpow hd_pos.le (abs_nonneg _),
      show ‖x - y‖ ^ (γ : ℝ) = ‖x - y‖ ^ ((γ : ℝ) - (β : ℝ)) * ‖x - y‖ ^ (β : ℝ) by
        rw [← Real.rpow_add hd_pos, sub_add_cancel],
      show ‖x - y‖ ^ ((γ : ℝ) - (β : ℝ)) * ‖x - y‖ ^ (β : ℝ) * |Real.log ‖x - y‖| ^ (γ : ℝ) =
        (‖x - y‖ ^ ((γ : ℝ) - (β : ℝ)) * |Real.log ‖x - y‖| ^ (γ : ℝ)) * ‖x - y‖ ^ (β : ℝ) by ring]
    exact mul_le_mul_of_nonneg_right
      (rpow_mul_abs_log_rpow_le_const hγ_sub_β (NNReal.coe_pos.mpr hγ) hd_pos hd_lt1.le)
      (by positivity)
  have hrp1 : rx ^ (γ : ℝ) ≤ (c₂⁻¹) ^ (γ : ℝ) * (‖x - y‖ * |Real.log ‖x - y‖|) ^ (γ : ℝ) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow hrx_pos.le hrx_le γ.coe_nonneg
  have hrp2 : ry ^ (γ : ℝ) ≤ (c₂⁻¹) ^ (γ : ℝ) * (‖x - y‖ * |Real.log ‖x - y‖|) ^ (γ : ℝ) :=
    (Real.rpow_le_rpow infDist_nonneg hry_le γ.coe_nonneg).trans hrp1
  have hx₀y₀_p : ‖x₀ - y₀‖ ^ (γ : ℝ) ≤
      (2 * c₂⁻¹ + 1) ^ (γ : ℝ) * (‖x - y‖ * |Real.log ‖x - y‖|) ^ (γ : ℝ) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (norm_nonneg _) hx₀y₀_le γ.coe_nonneg
  have hmid := mul_le_mul_of_nonneg_left hx₀y₀_p
    (Real.rpow_nonneg (zero_le_one.trans (le_max_left 1 (diam Ω))) ((α : ℝ) - (γ : ℝ)))
  have hfact : ((c₂⁻¹) ^ (γ : ℝ) + (max 1 (diam Ω)) ^ ((α : ℝ) - (γ : ℝ)) *
        (2 * c₂⁻¹ + 1) ^ (γ : ℝ) + (c₂⁻¹) ^ (γ : ℝ)) * (‖x - y‖ * |Real.log ‖x - y‖|) ^ (γ : ℝ) =
      (c₂⁻¹) ^ (γ : ℝ) * (‖x - y‖ * |Real.log ‖x - y‖|) ^ (γ : ℝ) +
      (max 1 (diam Ω)) ^ ((α : ℝ) - (γ : ℝ)) *
        ((2 * c₂⁻¹ + 1) ^ (γ : ℝ) * (‖x - y‖ * |Real.log ‖x - y‖|) ^ (γ : ℝ)) +
      (c₂⁻¹) ^ (γ : ℝ) * (‖x - y‖ * |Real.log ‖x - y‖|) ^ (γ : ℝ) := by ring
  have hsum_v : |v x - v y| ≤ ((c₂⁻¹) ^ (γ : ℝ) + (max 1 (diam Ω)) ^ ((α : ℝ) - (γ : ℝ)) *
      (2 * c₂⁻¹ + 1) ^ (γ : ℝ) + (c₂⁻¹) ^ (γ : ℝ)) * (‖x - y‖ * |Real.log ‖x - y‖|) ^ (γ : ℝ) := by
    linarith [htri_v, h1, h2, hψ_bd, hrp1, hrp2, hmid, hfact]
  calc |v x - v y|
      ≤ _ := hsum_v.trans (mul_le_mul_of_nonneg_left hlog_bd (by positivity))
    _ = _ := by ring

/-- Elementary threshold bounds for the boundary-strip width `r₀`. -/
private lemma lma_global_holder_r0_bounds {δ C₁ C₂ : ℝ} (hδ : 0 < δ) (hC₁ : 0 < C₁)
    (hC₂ : 0 < C₂) :
    let r₀ : ℝ := min (Real.exp (-1) / 2)
      (min (δ / 2) (min (Real.sqrt (Real.exp (-1) / (2 * C₁))) ((δ / (4 * C₂ + 1)) ^ 2 / 2)))
    0 < r₀ ∧ r₀ < Real.exp (-1) ∧ r₀ < δ ∧ C₁ * r₀ ^ 2 < Real.exp (-1) ∧
      ∀ r, 0 < r → r ≤ r₀ → 2 * C₂ * r * |Real.log r| < δ := by
  intro r₀
  have hr₀ : 0 < r₀ := lt_min (by positivity)
    (lt_min (by positivity) (lt_min (Real.sqrt_pos.mpr (by positivity)) (by positivity)))
  have hr₀_e : r₀ < Real.exp (-1) := (min_le_left _ _).trans_lt (by linarith [Real.exp_pos (-1)])
  have hr₀_δ : r₀ < δ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hr₀_C₁ : C₁ * r₀ ^ 2 < Real.exp (-1) := by
    have h1 : r₀ ^ 2 ≤ Real.exp (-1) / (2 * C₁) := by
      have := pow_le_pow_left₀ hr₀.le
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) 2
      rwa [Real.sq_sqrt (by positivity)] at this
    calc C₁ * r₀ ^ 2 ≤ C₁ * (Real.exp (-1) / (2 * C₁)) := mul_le_mul_of_nonneg_left h1 hC₁.le
      _ = Real.exp (-1) / 2 := by field_simp [hC₁.ne']
      _ < Real.exp (-1) := by linarith [Real.exp_pos (-1)]
  refine ⟨hr₀, hr₀_e, hr₀_δ, hr₀_C₁, fun r hr hrr₀ ↦ ?_⟩
  have hr1 := (one_lt_abs_log_of_lt_exp_neg_one hr (hrr₀.trans_lt hr₀_e)).1
  have hdec := rpow_mul_abs_log_rpow_le_const (a := (1 / 2 : ℝ)) (b := 1)
    (by norm_num) one_pos hr hr1.le
  rw [← Real.sqrt_eq_rpow, Real.rpow_one, Real.rpow_one] at hdec
  have hsq : Real.sqrt r < δ / (4 * C₂ + 1) := by
    have hlt : r < (δ / (4 * C₂ + 1)) ^ 2 := hrr₀.trans_lt
      (((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt
        (by linarith [sq_pos_of_pos (div_pos hδ (by linarith : (0 : ℝ) < 4 * C₂ + 1))]))
    simpa [Real.sqrt_sq (div_nonneg hδ.le (by linarith : (0 : ℝ) ≤ 4 * C₂ + 1))] using
      Real.sqrt_lt_sqrt hr.le hlt
  have hdec2 : Real.sqrt r * |Real.log r| ≤ 2 := by norm_num at hdec; exact hdec
  calc 2 * C₂ * r * |Real.log r|
      = 2 * C₂ * (Real.sqrt r * Real.sqrt r) * |Real.log r| := by rw [Real.mul_self_sqrt hr.le]
    _ = (2 * C₂ * Real.sqrt r) * (Real.sqrt r * |Real.log r|) := by ring
    _ ≤ (2 * C₂ * Real.sqrt r) * 2 :=
        mul_le_mul_of_nonneg_left hdec2 (mul_nonneg (by linarith) (Real.sqrt_nonneg r))
    _ < (4 * C₂ + 1) * (δ / (4 * C₂ + 1)) :=
        (by linarith [Real.sqrt_nonneg r] :
          (2 * C₂ * Real.sqrt r) * 2 ≤ (4 * C₂ + 1) * Real.sqrt r).trans_lt
          (mul_lt_mul_of_pos_left hsq (by linarith))
    _ = δ := mul_div_cancel₀ δ (by linarith)

/-- Continuous extension of a symmetric interior Hölder bound on `Ω` to `closure Ω`. -/
private lemma lma_holder_closure_of_open {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ} {β : ℝ≥0}
    (hv_c : ContinuousOn v (closure Ω))
    (hΩ_symm : ∀ x ∈ Ω, ∀ y ∈ Ω, |v x - v y| ≤ M * ‖x - y‖ ^ (β : ℝ)) :
    ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |v x - v y| ≤ M * ‖x - y‖ ^ (β : ℝ) := by
  intro x hx y hy
  obtain ⟨sx, hsx_mem, hsx_lim⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨sy, hsy_mem, hsy_lim⟩ := mem_closure_iff_seq_limit.mp hy
  have hlim_l : Tendsto (fun k ↦ |v (sx k) - v (sy k)|) atTop (nhds |v x - v y|) :=
    (((hv_c.continuousWithinAt hx).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsx_lim
          (Eventually.of_forall fun k ↦ subset_closure (hsx_mem k)))).sub
      ((hv_c.continuousWithinAt hy).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsy_lim
          (Eventually.of_forall fun k ↦ subset_closure (hsy_mem k))))).abs
  have hlim_r : Tendsto (fun k ↦ M * ‖sx k - sy k‖ ^ (β : ℝ)) atTop
      (nhds (M * ‖x - y‖ ^ (β : ℝ))) :=
    (((hsx_lim.sub hsy_lim).norm).rpow_const (Or.inr β.coe_nonneg)).const_mul M
  exact le_of_tendsto_of_tendsto hlim_l hlim_r
    (Eventually.of_forall fun k ↦ hΩ_symm (sx k) (hsx_mem k) (sy k) (hsy_mem k))

/-- Case 1 interior estimate: when `r₀ ≤ dist(x, ∂Ω)`, either `‖x - y‖ ≥ r₀ / 2` or both points lie
in the compact interior core `K_int = {z ∈ closure Ω : dist(z, ∂Ω) ≥ r₀ / 2}`. -/
private lemma lma_case1_interior_pair {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded Ω) {r₀ C_abp1 C_K : ℝ} {β β_c : ℝ≥0}
    (hr₀ : 0 < r₀) (hCabp1 : 0 < C_abp1) (hC_K : 0 < C_K) (hβ : 0 < β)
    (hβ_le_βc : (β : ℝ) ≤ (β_c : ℝ))
    {v' f' : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv'_sup : ∀ x ∈ closure Ω, |v' x| ≤ 2 * C_abp1)
    (hf'_norm : (eLpNorm f' n (volume.restrict Ω)).toReal ≤ 1)
    (hComp_K : ∀ x ∈ closure Ω ∩ (fun z ↦ infDist z (frontier Ω)) ⁻¹' Ici (r₀ / 2),
      ∀ y ∈ closure Ω ∩ (fun z ↦ infDist z (frontier Ω)) ⁻¹' Ici (r₀ / 2),
        |v' x - v' y| ≤ C_K * ‖x - y‖ ^ (β_c : ℝ) *
          (2 * C_abp1 + (eLpNorm f' n (volume.restrict Ω)).toReal))
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hrx : r₀ ≤ infDist x (frontier Ω)) :
    |v' x - v' y| ≤ max (2 * (2 * C_abp1) * (r₀ / 2) ^ (-(β : ℝ)))
      (C_K * (max 1 (diam Ω)) ^ ((β_c : ℝ) - (β : ℝ)) * (2 * C_abp1 + 1)) * ‖x - y‖ ^ (β : ℝ) := by
  by_cases hxy : r₀ / 2 ≤ ‖x - y‖
  · exact (abs_sub_le_of_norm_ge (β := β) (hv'_sup x (subset_closure hx))
      (hv'_sup y (subset_closure hy)) (by positivity) (half_pos hr₀) hxy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at hxy
    have hry_ge : r₀ / 2 ≤ infDist y (frontier Ω) := by
      have := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := frontier Ω)
      rw [dist_eq_norm] at this; linarith
    have hcomp_est := hComp_K x ⟨subset_closure hx, by simp only [mem_preimage, mem_Ici]; linarith⟩
      y ⟨subset_closure hy, hry_ge⟩
    have hpow_c := rpow_le_mul_rpow_of_le (norm_nonneg (x - y))
      ((dist_eq_norm x y ▸ dist_le_diam_of_mem hΩb hx hy).trans (le_max_right 1 _)) hβ hβ_le_βc
    calc |v' x - v' y|
        ≤ C_K * ((max 1 (diam Ω)) ^ ((β_c : ℝ) - (β : ℝ)) * ‖x - y‖ ^ (β : ℝ)) *
            (2 * C_abp1 + 1) :=
          hcomp_est.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow_c hC_K.le)
            (add_le_add_right hf'_norm _) (by positivity) (by positivity))
      _ = C_K * (max 1 (diam Ω)) ^ ((β_c : ℝ) - (β : ℝ)) * (2 * C_abp1 + 1) *
            ‖x - y‖ ^ (β : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Global Hölder estimate for linearized Monge–Ampère equations with bounded drift and
uniform pointwise boundary Hölder control** (Le 2013; Kim–Le–Wang–Zhou), with `C³`
modulus `ωφ` on the Monge–Ampère boundary datum `φ_u`.
Derived directly from the (under standard Lean axioms) ABP estimate with drift, Savin's
tangent-section localization,
and Le's interior Hölder estimate with bounded drift (plus its compact-subset corollary). -/
@[megatheorem_corollary]
theorem linearizedMongeAmpere_drift_global_holder_of_boundary_holder
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {lam Lam Mφ M : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ) (hM : 0 ≤ M)
    {ωφ : ℝ → ℝ} (hω : Filter.Tendsto ωφ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    {γ : ℝ≥0} (hγ : 0 < γ) (hγ1 : γ < 1) :
    ∃ β : ℝ≥0, 0 < β ∧ β < 1 ∧
      ∀ {δ : ℝ}, 0 < δ → ∀ {α : ℝ≥0}, γ ≤ α →
        ∃ C : ℝ, 0 < C ∧
          ∀ {u φ_u v ψ f : EuclideanSpace ℝ (Fin n) → ℝ}
            {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Mψ Kψ K : ℝ},
            ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
            (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
            ContinuousOn φ_u (closure Ω) → ContDiffOn ℝ 3 φ_u Ω →
            (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ_u x‖ ≤ Mφ) →
            (∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y →
              ‖iteratedFDeriv ℝ 3 φ_u x - iteratedFDeriv ℝ 3 φ_u y‖ ≤
                ωφ ‖x - y‖) →
            Set.EqOn u φ_u (frontier Ω) →
            (∀ x ∈ Ω, ‖b x‖ ≤ M) →
            MemLp f n (volume.restrict Ω) →
            0 ≤ Mψ → 0 ≤ Kψ → 0 ≤ K →
            (∀ z ∈ frontier Ω, |ψ z| ≤ Mψ) →
            HolderOnWith Kψ.toNNReal α ψ (frontier Ω) →
            ContinuousOn v (closure Ω) → ContDiffOn ℝ 2 v Ω →
            Set.EqOn v ψ (frontier Ω) →
            (∀ x ∈ Ω, linearizedMongeAmpereDriftOp u b v x = f x) →
            (∀ x₀ ∈ frontier Ω, ∀ x ∈ Ω, ‖x - x₀‖ < δ →
              |v x - v x₀| ≤ K * ‖x - x₀‖ ^ (γ : ℝ)) →
            let N := Mψ + Kψ + (eLpNorm f n (volume.restrict Ω)).toReal + K
            (∀ x ∈ closure Ω, |v x| ≤ C * N) ∧ HolderOnWith (C * N).toNNReal β v (closure Ω) := by
  obtain ⟨C_abp, hC_abp, hABP⟩ :=
    linearizedMongeAmpere_abp_drift_estimate hΩ.dim_pos hΩ.isBounded hΩ.isOpen hlam hM
  obtain ⟨r₁, r₂, c₁, C₁, K₀, hr₁, hr₁₂, hc₁, hc₁C₁, hK₀, hLoc⟩ :=
    savin_tangent_section_localization hΩ hlam hlamLam hMφ hω
  let H_max : ℝ := max 1 (C₁ * (diam Ω) ^ 2)
  let B₀ : ℝ := max 3 (Real.sqrt H_max * (1 + Real.log H_max))
  have hB₀ : 0 < B₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨β₀, C_int, hβ₀, hβ₀1, hC_int, hInt⟩ :=
    le_linearizedMongeAmpere_drift_interior_holder hΩ.dim_pos hr₁ hr₁₂ hlam hlamLam
      (M := K₀ * B₀ * M) (by positivity)
  obtain ⟨β_c, hβ_c, -, hComp⟩ :=
    le_linearizedMongeAmpere_drift_compact_interior_holder hΩ hlam hlamLam hMφ hM hω
  let β : ℝ≥0 := min (min β₀ β_c) (γ / 2)
  have hβ_pos : 0 < β := lt_min (lt_min hβ₀ hβ_c) (half_pos hγ)
  have hβ_lt1 : β < 1 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) hβ₀1
  have hβ_le_β₀ : (β : ℝ) ≤ (β₀ : ℝ) := by
    exact_mod_cast (min_le_left _ _).trans (min_le_left _ _)
  have hβ_le_βc : (β : ℝ) ≤ (β_c : ℝ) := by
    exact_mod_cast (min_le_left _ _).trans (min_le_right _ _)
  have hγ_lt1 : (γ : ℝ) < 1 := by exact_mod_cast hγ1
  have hγ_sub_β : 0 < (γ : ℝ) - (β : ℝ) := by
    have : (β : ℝ) ≤ (γ : ℝ) / 2 := by exact_mod_cast min_le_right _ _
    linarith [NNReal.coe_pos.mpr hγ]
  have hC₁_pos : 0 < C₁ := hc₁.trans_le hc₁C₁
  let L₀ : ℝ := K₀ * (3 + |Real.log c₁|)
  have hL₀ : 0 < L₀ := by positivity
  let C₂ : ℝ := r₂ * Real.sqrt C₁ * L₀
  have hC₂ : 0 < C₂ := mul_pos (mul_pos (hr₁.trans_le hr₁₂) (Real.sqrt_pos.mpr hC₁_pos)) hL₀
  let c₂ : ℝ := min 1 (r₁ * Real.sqrt c₁ / (2 * L₀))
  have hc₂ : 0 < c₂ := lt_min one_pos (by positivity)
  set C_abp1 : ℝ := max 1 C_abp
  have hCabp1_pos : 0 < C_abp1 := zero_lt_one.trans_le (le_max_left _ _)
  set C₄ : ℝ := C_int * (2 * r₂) ^ ((β₀ : ℝ) - (β : ℝ)) * (L₀ / Real.sqrt c₁) ^ (β : ℝ) *
    ((2 * C₂) ^ (γ : ℝ) + Real.sqrt C₁) *
    ((((γ : ℝ) + (β : ℝ)) / ((γ : ℝ) - (β : ℝ))) ^ ((γ : ℝ) + (β : ℝ)))
  refine ⟨β, hβ_pos, hβ_lt1, fun {δ} hδ {α} hγα ↦ ?_⟩
  let r₀ : ℝ := min (Real.exp (-1) / 2)
    (min (δ / 2) (min (Real.sqrt (Real.exp (-1) / (2 * C₁))) ((δ / (4 * C₂ + 1)) ^ 2 / 2)))
  obtain ⟨hr₀, hr₀_e, hr₀_δ, hr₀_C₁, hr₀_2C₂⟩ := lma_global_holder_r0_bounds hδ hC₁_pos hC₂
  let K_int : Set (EuclideanSpace ℝ (Fin n)) :=
    closure Ω ∩ (fun z ↦ infDist z (frontier Ω)) ⁻¹' Ici (r₀ / 2)
  have hK_sub : K_int ⊆ Ω := fun z ⟨hz_cl, hz_d⟩ ↦ by
    have hnf : z ∉ frontier Ω := fun hfr ↦ by
      simp only [mem_preimage, mem_Ici, infDist_zero_of_mem hfr] at hz_d; linarith
    rw [frontier, hΩ.isOpen.interior_eq, Set.mem_sdiff, not_and_or, not_not] at hnf
    exact hnf.resolve_left (not_not.mpr hz_cl)
  obtain ⟨C_K, hC_K, hComp_K⟩ := hComp
    (hΩ.isBounded.isCompact_closure.of_isClosed_subset
      (isClosed_closure.inter (isClosed_Ici.preimage (Metric.continuous_infDist_pt (frontier Ω))))
      inter_subset_left) hK_sub
  set C₅ : ℝ := C_K * (max 1 (diam Ω)) ^ ((β_c : ℝ) - (β : ℝ)) * (2 * C_abp1 + 1)
  set C₇ : ℝ := ((c₂⁻¹) ^ (γ : ℝ) + (max 1 (diam Ω)) ^ ((α : ℝ) - (γ : ℝ)) *
    (2 * c₂⁻¹ + 1) ^ (γ : ℝ) + (c₂⁻¹) ^ (γ : ℝ)) * (((γ : ℝ) / ((γ : ℝ) - (β : ℝ))) ^ (γ : ℝ))
  set C_grad : ℝ := max (max (2 * (2 * C_abp1) * (r₀ / 2) ^ (-(β : ℝ))) C₅)
    (max C₄ (max (2 * (2 * C_abp1) * (Real.exp (-1)) ^ (-(β : ℝ))) C₇))
  set C_tot : ℝ := max (2 * C_abp1) C_grad
  refine ⟨C_tot, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun {u φ_u v ψ f b Mψ Kψ K} hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hφ_mod hbdry_u hb hf
      hMψ hKψ hK hψ_b hψ_hol hv_c hv_cd hbdry_v heq hptw ↦ ?_⟩
  set N : ℝ := Mψ + Kψ + (eLpNorm f n (volume.restrict Ω)).toReal + K
  have hN_nn : 0 ≤ N := by positivity
  have hsup_v : ∀ x ∈ closure Ω, |v x| ≤ 2 * C_abp1 * N := fun x hx ↦ by
    have hab := hABP hu_cd hu_conv (fun y hy ↦ (hdet y hy).1) hb hf hv_c hv_cd
      (fun z hz ↦ by rw [hbdry_v hz]; exact hψ_b z hz) heq x hx
    have hf_nn : 0 ≤ (eLpNorm f n (volume.restrict Ω)).toReal := ENNReal.toReal_nonneg
    have h1 : Mψ ≤ C_abp1 * N := by nlinarith [le_max_left (1 : ℝ) C_abp]
    have h2 := mul_le_mul (le_max_right (1 : ℝ) C_abp) (show _ ≤ N by linarith) hf_nn hCabp1_pos.le
    linarith
  refine ⟨fun x hx ↦ (hsup_v x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hN_nn), ?_⟩
  rw [holderOnWith_toNNReal_iff
    (mul_nonneg (lt_of_lt_of_le (by positivity) (le_max_left _ _)).le hN_nn)]
  rcases eq_or_lt_of_le hN_nn with hN0 | hN_pos
  · intro x hx y hy
    have hvx : v x = 0 :=
      abs_eq_zero.mp (le_antisymm (by simpa [← hN0] using hsup_v x hx) (abs_nonneg _))
    have hvy : v y = 0 :=
      abs_eq_zero.mp (le_antisymm (by simpa [← hN0] using hsup_v y hy) (abs_nonneg _))
    simp [hvx, hvy, ← hN0]
  set v' : EuclideanSpace ℝ (Fin n) → ℝ := N⁻¹ • v
  set ψ' : EuclideanSpace ℝ (Fin n) → ℝ := N⁻¹ • ψ
  set f' : EuclideanSpace ℝ (Fin n) → ℝ := N⁻¹ • f
  have hv'_sup : ∀ x ∈ closure Ω, |v' x| ≤ 2 * C_abp1 := fun x hx ↦ by
    simp only [v', Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    exact (inv_mul_le_iff₀ hN_pos).mpr (by linarith [hsup_v x hx])
  have hf'_mem : MemLp f' n (volume.restrict Ω) := hf.const_smul N⁻¹
  have hf'_norm : (eLpNorm f' n (volume.restrict Ω)).toReal ≤ 1 := by
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (inv_pos.mpr hN_pos).le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_pos.mpr hN_pos).le, inv_mul_le_iff₀ hN_pos, mul_one]; linarith
  have hψ'_hol : ∀ x₀ ∈ frontier Ω, ∀ y₀ ∈ frontier Ω,
      |ψ' x₀ - ψ' y₀| ≤ ‖x₀ - y₀‖ ^ (α : ℝ) := fun x₀ hx₀ y₀ hy₀ ↦ by
    have h1 := (holderOnWith_toNNReal_iff hKψ ψ (frontier Ω)).mp hψ_hol x₀ hx₀ y₀ hy₀
    simp only [ψ', Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    exact (inv_mul_le_iff₀ hN_pos).mpr (h1.trans (mul_le_mul_of_nonneg_right
      (by linarith [ENNReal.toReal_nonneg (a := eLpNorm f n (volume.restrict Ω))]) (by positivity)))
  have hptw' : ∀ x₀ ∈ frontier Ω, ∀ x ∈ Ω, ‖x - x₀‖ < δ →
      |v' x - v' x₀| ≤ ‖x - x₀‖ ^ (γ : ℝ) := fun x₀ hx₀ x hx hlt ↦ by
    simp only [v', Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    exact (inv_mul_le_iff₀ hN_pos).mpr ((hptw x₀ hx₀ x hx hlt).trans (mul_le_mul_of_nonneg_right
      (by linarith [ENNReal.toReal_nonneg (a := eLpNorm f n (volume.restrict Ω))]) (by positivity)))
  have hv'_eq : ∀ x ∈ Ω, linearizedMongeAmpereDriftOp u b v' x = f' x := fun x hx ↦ by
    rw [linearizedMongeAmpereDriftOp_smul, heq x hx]; rfl
  have hΩ_ord : ∀ x ∈ Ω, ∀ y ∈ Ω, infDist y (frontier Ω) ≤ infDist x (frontier Ω) →
      |v' x - v' y| ≤ C_grad * ‖x - y‖ ^ (β : ℝ) := fun x hx y hy hry_le ↦ by
    by_cases hrx : r₀ ≤ infDist x (frontier Ω)
    · exact (lma_case1_interior_pair hΩ.isBounded hr₀ hCabp1_pos hC_K hβ_pos hβ_le_βc hv'_sup
        hf'_norm (fun a ha b' hb' ↦ hComp_K hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b
          hφ_mod hbdry_u hb hf'_mem (hv_cd.const_smul N⁻¹) (by positivity)
          (fun w hw ↦ hv'_sup w (subset_closure hw)) hv'_eq a ha b' hb') hx hy hrx).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · push Not at hrx
      by_cases hclose : ‖x - y‖ < c₂ * infDist x (frontier Ω) / |Real.log (infDist x (frontier Ω))|
      · obtain ⟨h, A, ⟨hh, hc₁_le, hC₁_le, ⟨x₀, hx₀_fr, hx₀_cl⟩, hsub_cl, hdetA, hAnorm, hAsymm,
          hball₁, hball₂⟩⟩ :=
            hLoc hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hφ_mod hbdry_u x hx
        have hh_e : h < Real.exp (-1) := hC₁_le.trans_lt ((mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ infDist_nonneg hrx.le 2) hC₁_pos.le).trans_lt hr₀_C₁)
        exact (lma_step1_tangent_holder hΩ hr₁ hr₁₂ hc₁ hc₁C₁ hK₀ hM hC_int hβ_pos hβ_le_β₀
          hγ_lt1 hγ_sub_β hInt hu_cd hu_conv hdet hb hf'_mem hf'_norm (hv_cd.const_smul N⁻¹)
          hv'_eq hptw' hx hh hc₁_le hC₁_le hx₀_fr hx₀_cl hsub_cl hdetA hAnorm hAsymm hball₁ hball₂
          (hrx.trans hr₀_e) hh_e
          (hr₀_2C₂ _ ((frontier_nonempty_and_infDist_bounds hΩ).2.1 x hx) hrx.le)
          hclose).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
            (by positivity))
      · push Not at hclose
        by_cases hbig : Real.exp (-1) ≤ ‖x - y‖
        · exact (abs_sub_le_of_norm_ge (β := β) (hv'_sup x (subset_closure hx))
            (hv'_sup y (subset_closure hy)) (by positivity) (Real.exp_pos _) hbig).trans
            (mul_le_mul_of_nonneg_right
              (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
              (by positivity))
        · push Not at hbig
          exact (lma_case3_boundary_holder hΩ hc₂ (min_le_left _ _) hγ hγα hγ_sub_β
            (fun z hz ↦ by simp [v', ψ', hbdry_v hz]) hψ'_hol hptw' hx hy hry_le
            (hrx.trans hr₀_e) (hrx.trans hr₀_δ) hclose hbig).trans
            (mul_le_mul_of_nonneg_right
              (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
              (by positivity))
  refine lma_holder_closure_of_open hv_c fun x hx y hy ↦ ?_
  have hhat : |v' x - v' y| ≤ C_grad * ‖x - y‖ ^ (β : ℝ) := by
    rcases le_total (infDist y (frontier Ω)) (infDist x (frontier Ω)) with hle | hle
    · exact hΩ_ord x hx y hy hle
    · rw [abs_sub_comm, norm_sub_rev]; exact hΩ_ord y hy x hx hle
  have hrew : N * |v' x - v' y| = |v x - v y| := by
    simp only [v', Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hN_pos), ← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
  have hmul := mul_le_mul_of_nonneg_left hhat hN_pos.le; rw [hrew] at hmul
  calc |v x - v y| ≤ C_grad * N * ‖x - y‖ ^ (β : ℝ) := by linarith
    _ ≤ C_tot * N * ‖x - y‖ ^ (β : ℝ) := by gcongr; exact le_max_right _ _

end Corollaries

end TauCeti.PDE
