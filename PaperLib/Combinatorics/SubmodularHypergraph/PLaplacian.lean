module

public import PaperLib.Combinatorics.SubmodularHypergraph.Connectivity
public import PaperLib.Combinatorics.SubmodularHypergraph.LovaszSubdiff
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Set-Valued `p`-Laplacians and `p`-Dirichlet Energies on Submodular Hypergraphs

This file develops the nonlinear set-valued `p`-Laplacian operator `△_p` (`p ≥ 1`), the weighted
`ℓ_{p,μ}` norm and unit sphere `𝒮_{p,μ}`, the `p`-Dirichlet energy `Q_p`, the Rayleigh quotient
`R_p`, and the exact Clarke generalized gradient identity `∂^C Q_p(x) = p • △_p(x)` on finite
submodular hypergraphs.

## Main declarations

* `SubmodularHypergraph.lpMuNormPow`, `SubmodularHypergraph.lpMuNorm`,
  `SubmodularHypergraph.lpMuSphere`, `SubmodularHypergraph.lpMuSphereEuc`: weighted `ℓ_{p,μ}` norm
  and unit sphere.
* `SubmodularHypergraph.powerSignSet`, `SubmodularHypergraph.muPowerSignSet`: set-valued power-sign
  map `(φ_p(x))_v = |x_v|^{p - 1} sgn(x_v)` and vertex-weighted image `U φ_p(x)`.
* `SubmodularHypergraph.pDirichlet`, `SubmodularHypergraph.pLaplacian`,
  `SubmodularHypergraph.pRayleigh`: `p`-Dirichlet energy `Q_p(x) = ∑_{e ∈ E} ϑ_e f_e(x)^p`,
  set-valued `p`-Laplacian `△_p(x)`, and Rayleigh quotient `R_p(x) = Q_p(x) / ‖x‖_{ℓ_p,μ}^p`.
* `SubmodularHypergraph.convexOn_pDirichlet`, `SubmodularHypergraph.continuous_pDirichlet`,
  `SubmodularHypergraph.clarkeGradSubdiff_pDirichlet_eq`: convexity, continuity, and exact Clarke
  generalized gradient `∂^C Q_p(x) = p • △_p(x)` for all `1 ≤ p`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Finset InnerProductSpace Pointwise Topology

namespace SubmodularHypergraph

/-! ### Weighted `ℓ_{p,μ}` norm, sphere, and power-sign correspondence -/

section NormAndPowerSign

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SubmodularHypergraph V)

/-- Weighted `p`-th power `∑_v μ_v |x_v|^p` of the `ℓ_{p,μ}` norm. -/
def lpMuNormPow (p : ℝ) (x : V → ℝ) : ℝ :=
  ∑ v : V, G.mu v * |x v| ^ p

/-- Definitional formula for `SubmodularHypergraph.lpMuNormPow`. -/
theorem lpMuNormPow_def (p : ℝ) (x : V → ℝ) :
    G.lpMuNormPow p x = ∑ v : V, G.mu v * |x v| ^ p := rfl

/-- Weighted `ℓ_{p,μ}` norm `(∑_v μ_v |x_v|^p)^{1 / p}`. -/
def lpMuNorm (p : ℝ) (x : V → ℝ) : ℝ :=
  (G.lpMuNormPow p x) ^ (1 / p)

/-- Definitional formula for `SubmodularHypergraph.lpMuNorm`. -/
theorem lpMuNorm_def (p : ℝ) (x : V → ℝ) :
    G.lpMuNorm p x = (G.lpMuNormPow p x) ^ (1 / p) := rfl

/-- The weighted `ℓ_{p,μ}` unit sphere `{x : V → ℝ | ‖x‖_{ℓ_p,μ} = 1}`. -/
def lpMuSphere (p : ℝ) : Set (V → ℝ) :=
  {x : V → ℝ | G.lpMuNorm p x = 1}

/-- Definitional formula for `SubmodularHypergraph.lpMuSphere`. -/
theorem lpMuSphere_def (p : ℝ) :
    G.lpMuSphere p = {x : V → ℝ | G.lpMuNorm p x = 1} := rfl

/-- The weighted `ℓ_{p,μ}` unit sphere inside `EuclideanSpace ℝ V`. -/
def lpMuSphereEuc (p : ℝ) : Set (EuclideanSpace ℝ V) :=
  {x : EuclideanSpace ℝ V | G.lpMuNorm p x.ofLp = 1}

/-- Definitional formula for `SubmodularHypergraph.lpMuSphereEuc`. -/
theorem lpMuSphereEuc_def (p : ℝ) :
    G.lpMuSphereEuc p = {x : EuclideanSpace ℝ V | G.lpMuNorm p x.ofLp = 1} := rfl

/-- Nonnegativity of `G.lpMuNormPow p x`. -/
theorem lpMuNormPow_nonneg (p : ℝ) (x : V → ℝ) : 0 ≤ G.lpMuNormPow p x :=
  Finset.sum_nonneg fun v _ ↦ mul_nonneg (G.mu_pos v).le (Real.rpow_nonneg (abs_nonneg _) p)

/-- Nonnegativity of `G.lpMuNorm p x`. -/
theorem lpMuNorm_nonneg (p : ℝ) (x : V → ℝ) : 0 ≤ G.lpMuNorm p x :=
  Real.rpow_nonneg (G.lpMuNormPow_nonneg p x) _

/-- Evenness of `G.lpMuNormPow p`. -/
@[simp]
theorem lpMuNormPow_neg (p : ℝ) (x : V → ℝ) :
    G.lpMuNormPow p (-x) = G.lpMuNormPow p x := by
  simp [lpMuNormPow_def]

/-- Evenness of `G.lpMuNorm p`. -/
@[simp]
theorem lpMuNorm_neg (p : ℝ) (x : V → ℝ) :
    G.lpMuNorm p (-x) = G.lpMuNorm p x := by
  simp [lpMuNorm_def]

/-- Positive `p`-homogeneity of `G.lpMuNormPow p` under scalar multiplication. -/
theorem lpMuNormPow_smul (p c : ℝ) (x : V → ℝ) :
    G.lpMuNormPow p (c • x) = |c| ^ p * G.lpMuNormPow p x := by
  rw [lpMuNormPow_def, lpMuNormPow_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  rw [Real.mul_rpow (abs_nonneg c) (abs_nonneg (x v))]
  ring

/-- `1`-homogeneity of `G.lpMuNorm p` for `0 < p`. -/
theorem lpMuNorm_smul {p : ℝ} (hp : 0 < p) (c : ℝ) (x : V → ℝ) :
    G.lpMuNorm p (c • x) = |c| * G.lpMuNorm p x := by
  rw [lpMuNorm_def, lpMuNorm_def, G.lpMuNormPow_smul p,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p) (G.lpMuNormPow_nonneg p x),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- For `0 < p`, `G.lpMuNormPow p x = 0` if and only if `x = 0`. -/
theorem lpMuNormPow_eq_zero_iff {p : ℝ} (hp : 0 < p) {x : V → ℝ} :
    G.lpMuNormPow p x = 0 ↔ x = 0 := by
  rw [lpMuNormPow_def,
    Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
      mul_nonneg (G.mu_pos v).le (Real.rpow_nonneg (abs_nonneg _) p)]
  constructor
  · intro h
    ext v
    have hv := h v (Finset.mem_univ v)
    rcases mul_eq_zero.mp hv with hμ | hpow
    · linarith [G.mu_pos v]
    · exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp.ne').mp hpow)
  · rintro rfl
    intro v _
    simp [Real.zero_rpow hp.ne']

/-- Strict positivity of `G.lpMuNormPow p x` for `0 < p` and `x ≠ 0`. -/
theorem lpMuNormPow_pos_of_ne_zero {p : ℝ} (hp : 0 < p) {x : V → ℝ} (hx : x ≠ 0) :
    0 < G.lpMuNormPow p x :=
  lt_of_le_of_ne (G.lpMuNormPow_nonneg p x)
    (fun h ↦ hx ((G.lpMuNormPow_eq_zero_iff hp).mp h.symm))

/-- For `0 < p`, `G.lpMuNorm p x = 0` if and only if `x = 0`. -/
theorem lpMuNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) {x : V → ℝ} :
    G.lpMuNorm p x = 0 ↔ x = 0 := by
  have h1p : (1 / p : ℝ) ≠ 0 := one_div_ne_zero hp.ne'
  rw [lpMuNorm_def, Real.rpow_eq_zero (G.lpMuNormPow_nonneg p x) h1p, G.lpMuNormPow_eq_zero_iff hp]

/-- Strict positivity of `G.lpMuNorm p x` for `0 < p` and `x ≠ 0`. -/
theorem lpMuNorm_pos_of_ne_zero {p : ℝ} (hp : 0 < p) {x : V → ℝ} (hx : x ≠ 0) :
    0 < G.lpMuNorm p x :=
  lt_of_le_of_ne (G.lpMuNorm_nonneg p x) (fun h ↦ hx ((G.lpMuNorm_eq_zero_iff hp).mp h.symm))

/-- Identity `(G.lpMuNorm p x) ^ p = G.lpMuNormPow p x` for `0 < p`. -/
theorem lpMuNorm_rpow {p : ℝ} (hp : 0 < p) (x : V → ℝ) :
    G.lpMuNorm p x ^ p = G.lpMuNormPow p x := by
  rw [lpMuNorm_def, ← Real.rpow_mul (G.lpMuNormPow_nonneg p x), one_div_mul_cancel hp.ne',
    Real.rpow_one]

/-- Membership in `G.lpMuSphere p` (`0 < p`) is equivalent to `G.lpMuNormPow p x = 1`. -/
theorem mem_lpMuSphere_iff_lpMuNormPow_eq_one {p : ℝ} (hp : 0 < p) {x : V → ℝ} :
    x ∈ G.lpMuSphere p ↔ G.lpMuNormPow p x = 1 := by
  rw [lpMuSphere_def, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ by rw [← G.lpMuNorm_rpow hp x, h, Real.one_rpow], fun h ↦ ?_⟩
  rw [lpMuNorm_def, h, Real.one_rpow]

/-- Every point on `G.lpMuSphere p` (`0 < p`) is nonzero. -/
theorem ne_zero_of_mem_lpMuSphere {p : ℝ} (hp : 0 < p) {x : V → ℝ} (hx : x ∈ G.lpMuSphere p) :
    x ≠ 0 := by
  rintro rfl
  have h1 := (G.mem_lpMuSphere_iff_lpMuNormPow_eq_one hp).mp hx
  have h0 := (G.lpMuNormPow_eq_zero_iff hp).mpr rfl
  linarith

/-- Convexity of `x ↦ |x| ^ p` on `ℝ` for `1 ≤ p`. -/
private theorem convexOn_abs_rpow {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ |t| ^ p) := by
  refine ⟨convex_univ, fun a _ b _ α β hα hβ hab ↦ ?_⟩
  have htri : |α * a + β * b| ≤ α * |a| + β * |b| := by
    calc |α * a + β * b|
      _ ≤ |α * a| + |β * b| := abs_add_le _ _
      _ = α * |a| + β * |b| := by rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
  have hmono : |α * a + β * b| ^ p ≤ (α * |a| + β * |b|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) htri ( zero_le_one.trans hp )
  have hconv := (convexOn_rpow hp).2 (Set.mem_Ici.mpr (abs_nonneg a))
    (Set.mem_Ici.mpr (abs_nonneg b)) hα hβ hab
  exact hmono.trans hconv

/-- Convexity of `z ↦ G.lpMuNormPow p z.ofLp` on `EuclideanSpace ℝ V` for `1 ≤ p`. -/
theorem convexOn_lpMuNormPow {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ V ↦ G.lpMuNormPow p z.ofLp) := by
  refine ⟨convex_univ, fun x _ y _ α β hα hβ hab ↦ ?_⟩
  simp only [lpMuNormPow_def, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hv := (convexOn_abs_rpow hp).2 trivial trivial hα hβ hab (x := x.ofLp v) (y := y.ofLp v)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hv ⊢
  nlinarith [G.mu_pos v]

/-- Continuity of `x ↦ G.lpMuNormPow p x` on `V → ℝ` for `0 < p`. -/
private theorem continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : X ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    have hfn : (fun x : X ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun _ ↦ Finset.sum_cons ha
    rw [hfn]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Continuity of `x ↦ G.lpMuNormPow p x` on `V → ℝ` for `0 < p`. -/
theorem continuous_lpMuNormPow {p : ℝ} (hp : 0 < p) :
    Continuous (G.lpMuNormPow p) := by
  rw [show G.lpMuNormPow p = fun x : V → ℝ ↦ ∑ v : V, G.mu v * |x v| ^ p from rfl]
  refine continuous_sum_finset Finset.univ fun v _ ↦ continuous_const.mul ?_
  exact ((continuous_apply v).abs).rpow_const fun _ ↦ Or.inr hp.le

/-- Continuity of `x ↦ G.lpMuNorm p x` on `V → ℝ` for `0 < p`. -/
theorem continuous_lpMuNorm {p : ℝ} (hp : 0 < p) :
    Continuous (G.lpMuNorm p) := by
  have hpos : 0 ≤ (1 / p : ℝ) := one_div_nonneg.mpr hp.le
  exact (G.continuous_lpMuNormPow hp).rpow_const fun _ ↦ Or.inr hpos

/-- Triangle inequality for `G.lpMuNorm p` (`1 ≤ p`). -/
theorem lpMuNorm_add_le {p : ℝ} (hp : 1 ≤ p) (x y : V → ℝ) :
    G.lpMuNorm p (x + y) ≤ G.lpMuNorm p x + G.lpMuNorm p y := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  by_cases hx : x = 0
  · subst hx; rw [zero_add, (G.lpMuNorm_eq_zero_iff hp0).mpr rfl, zero_add]
  by_cases hy : y = 0
  · subst hy; rw [add_zero, (G.lpMuNorm_eq_zero_iff hp0).mpr rfl, add_zero]
  have ha : 0 < G.lpMuNorm p x := G.lpMuNorm_pos_of_ne_zero hp0 hx
  have hb : 0 < G.lpMuNorm p y := G.lpMuNorm_pos_of_ne_zero hp0 hy
  let s := G.lpMuNorm p x + G.lpMuNorm p y
  have hs : 0 < s := add_pos ha hb
  let x' : EuclideanSpace ℝ V := WithLp.toLp 2 ((G.lpMuNorm p x)⁻¹ • x)
  let y' : EuclideanSpace ℝ V := WithLp.toLp 2 ((G.lpMuNorm p y)⁻¹ • y)
  have hx' : G.lpMuNormPow p x'.ofLp = 1 := by
    dsimp only [x']
    rw [G.lpMuNormPow_smul p, abs_inv, abs_of_pos ha, Real.inv_rpow ha.le, G.lpMuNorm_rpow hp0,
      inv_mul_cancel₀ (G.lpMuNormPow_pos_of_ne_zero hp0 hx).ne']
  have hy' : G.lpMuNormPow p y'.ofLp = 1 := by
    dsimp only [y']
    rw [G.lpMuNormPow_smul p, abs_inv, abs_of_pos hb, Real.inv_rpow hb.le, G.lpMuNorm_rpow hp0,
      inv_mul_cancel₀ (G.lpMuNormPow_pos_of_ne_zero hp0 hy).ne']
  have hcomb : ((G.lpMuNorm p x / s) • x' + (G.lpMuNorm p y / s) • y').ofLp = s⁻¹ • (x + y) := by
    ext v
    dsimp only [x', y']
    simp only [PiLp.add_apply, PiLp.smul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      div_eq_mul_inv]
    field_simp [ha.ne', hb.ne', hs.ne']
  have hle := (G.convexOn_lpMuNormPow hp).2 trivial trivial
    (div_nonneg ha.le hs.le) (div_nonneg hb.le hs.le)
    (by rw [← add_div, div_self hs.ne']) (x := x') (y := y')
  dsimp only at hle
  rw [hcomb, hx', hy'] at hle
  simp only [smul_eq_mul, mul_one] at hle
  have hle' : G.lpMuNormPow p (s⁻¹ • (x + y)) ≤ 1 := by
    linarith [show G.lpMuNorm p x / s + G.lpMuNorm p y / s = 1 by rw [← add_div, div_self hs.ne']]
  have hn : G.lpMuNorm p (s⁻¹ • (x + y)) ≤ 1 := by
    rw [lpMuNorm_def]
    exact (Real.rpow_le_rpow (G.lpMuNormPow_nonneg p _) hle' (one_div_nonneg.mpr hp0.le)).trans_eq
      (Real.one_rpow (1 / p))
  rw [G.lpMuNorm_smul hp0, abs_inv, abs_of_pos hs] at hn
  simpa [s] using (inv_mul_le_iff₀ hs).mp hn

/-- Compactness of `G.lpMuSphereEuc p` inside `EuclideanSpace ℝ V` for `0 < p`. -/
theorem isCompact_lpMuSphereEuc {p : ℝ} (hp : 0 < p) :
    IsCompact (G.lpMuSphereEuc p) := by
  have hclosed : IsClosed (G.lpMuSphereEuc p) := by
    rw [lpMuSphereEuc_def]
    exact isClosed_eq ((G.continuous_lpMuNorm hp).comp (PiLp.continuous_ofLp 2 _)) continuous_const
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, ?_⟩
  rw [isBounded_iff_forall_norm_le]
  let B : ℝ := √(∑ v : V, ((G.mu v)⁻¹ ^ (1 / p)) ^ 2)
  refine ⟨B, fun x hx ↦ ?_⟩
  have hpow : G.lpMuNormPow p x.ofLp = 1 :=
    (G.mem_lpMuSphere_iff_lpMuNormPow_eq_one hp).mp hx
  have hcoord : ∀ v : V, |x.ofLp v| ≤ (G.mu v)⁻¹ ^ (1 / p) := by
    intro v
    have hterm : G.mu v * |x.ofLp v| ^ p ≤ 1 := by
      rw [← hpow, lpMuNormPow_def]
      exact Finset.single_le_sum
        (fun w _ ↦ mul_nonneg (G.mu_pos w).le (Real.rpow_nonneg (abs_nonneg _) p))
        (Finset.mem_univ v)
    have habsp : |x.ofLp v| ^ p ≤ (G.mu v)⁻¹ := by
      have hμ := G.mu_pos v
      calc |x.ofLp v| ^ p = (G.mu v)⁻¹ * (G.mu v * |x.ofLp v| ^ p) := by field_simp [hμ.ne']
        _ ≤ (G.mu v)⁻¹ * 1 := mul_le_mul_of_nonneg_left hterm (inv_nonneg.mpr hμ.le)
        _ = (G.mu v)⁻¹ := mul_one _
    calc |x.ofLp v|
      _ = (|x.ofLp v| ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
      _ ≤ (G.mu v)⁻¹ ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) habsp (one_div_nonneg.mpr hp.le)
  rw [← Real.sqrt_sq (norm_nonneg x), PiLp.norm_sq_eq_of_L2]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun v _ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hcoord v) 2

end NormAndPowerSign

section PowerSignMap

/-- Set-valued coordinate power-sign map `(φ_p(x))_v = |x_v|^{p - 1} sgn(x_v)`: single-valued for
`p > 1` (`0` at `x_v = 0`) and taking values in `[-1, 1]` at zero coordinates when `p = 1`. -/
def powerSignSet {W : Type*} (p : ℝ) (x : W → ℝ) : Set (W → ℝ) :=
  {s : W → ℝ | ∀ v : W,
    if p = 1 then s v ∈ realSignSet (x v)
    else ∃ η ∈ realSignSet (x v), s v = |x v| ^ (p - 1) * η}

/-- Definitional formula for `SubmodularHypergraph.powerSignSet`. -/
theorem powerSignSet_def {W : Type*} (p : ℝ) (x : W → ℝ) :
    powerSignSet p x =
      {s : W → ℝ | ∀ v : W,
        if p = 1 then s v ∈ realSignSet (x v)
        else ∃ η ∈ realSignSet (x v), s v = |x v| ^ (p - 1) * η} := rfl

/-- Single-valued power-sign vector `(φ_p(x))_v = |x_v|^{p - 1} sign(x_v)` for `p > 1`. -/
def powerSignVec {W : Type*} (p : ℝ) (x : W → ℝ) (v : W) : ℝ :=
  if 0 < x v then |x v| ^ (p - 1)
  else if x v < 0 then -(|x v| ^ (p - 1))
  else 0

/-- Definitional formula for `SubmodularHypergraph.powerSignVec`. -/
theorem powerSignVec_def {W : Type*} (p : ℝ) (x : W → ℝ) (v : W) :
    powerSignVec p x v =
      (if 0 < x v then |x v| ^ (p - 1)
       else if x v < 0 then -(|x v| ^ (p - 1))
       else 0) := rfl

/-- For `1 < p`, `powerSignSet p x` reduces to the singleton `{powerSignVec p x}`. -/
theorem powerSignSet_eq_singleton_of_one_lt {W : Type*} {p : ℝ} (hp : 1 < p) (x : W → ℝ) :
    powerSignSet p x = {powerSignVec p x} := by
  have hp1 : p ≠ 1 := hp.ne'
  have hp0 : 0 < p - 1 := sub_pos.mpr hp
  ext s
  simp only [powerSignSet_def, Set.mem_ofPred_eq, hp1, ↓reduceIte, Set.mem_singleton_iff,
    funext_iff]
  refine forall_congr' fun v ↦ ?_
  by_cases hpos : 0 < x v
  · simp [realSignSet_of_pos hpos, powerSignVec_def, hpos]
  · by_cases hneg : x v < 0
    · simp [realSignSet_of_neg hneg, powerSignVec_def, hpos, hneg]
    · have hz : x v = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      rw [powerSignVec_def, hz, realSignSet_zero]
      simp only [lt_irrefl, ↓reduceIte, abs_zero, Real.zero_rpow hp0.ne', zero_mul]
      exact ⟨fun ⟨_, _, hs⟩ ↦ hs, fun hs ↦ ⟨0, ⟨by norm_num, by norm_num⟩, hs⟩⟩

end PowerSignMap

section MuPowerSign

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SubmodularHypergraph V)

/-- Vertex-weighted power-sign correspondence `U φ_p(x)` where `U = diag(μ)`. -/
def muPowerSignSet (p : ℝ) (x : V → ℝ) : Set (V → ℝ) :=
  {u : V → ℝ | ∃ s ∈ powerSignSet p x, ∀ v : V, u v = G.mu v * s v}

/-- Definitional formula for `SubmodularHypergraph.muPowerSignSet`. -/
theorem muPowerSignSet_def (p : ℝ) (x : V → ℝ) :
    G.muPowerSignSet p x =
      {u : V → ℝ | ∃ s ∈ powerSignSet p x, ∀ v : V, u v = G.mu v * s v} := rfl

/-- For `1 < p`, `G.muPowerSignSet p x` is the singleton `{fun v ↦ G.mu v * powerSignVec p x v}`. -/
theorem muPowerSignSet_eq_singleton_of_one_lt {p : ℝ} (hp : 1 < p) (x : V → ℝ) :
    G.muPowerSignSet p x = {fun v ↦ G.mu v * powerSignVec p x v} := by
  ext u
  simp only [muPowerSignSet_def, powerSignSet_eq_singleton_of_one_lt hp, Set.mem_ofPred_eq,
    Set.mem_singleton_iff, exists_eq_left]
  exact funext_iff.symm

/-- Nonemptiness of `G.muPowerSignSet p x` for all `p : ℝ` and `x : V → ℝ`. -/
theorem nonempty_muPowerSignSet (p : ℝ) (x : V → ℝ) : (G.muPowerSignSet p x).Nonempty := by
  let η : V → ℝ := fun v ↦ if 0 < x v then 1 else if x v < 0 then -1 else 0
  have hη : ∀ v : V, η v ∈ realSignSet (x v) := by
    intro v
    by_cases hp' : 0 < x v
    · simp [η, hp', realSignSet_of_pos hp']
    · by_cases hn' : x v < 0
      · simp [η, hp', hn', realSignSet_of_neg hn']
      · have hz : x v = 0 := le_antisymm (not_lt.mp hp') (not_lt.mp hn')
        simp [η, hz, realSignSet_zero]
  by_cases hp1 : p = 1
  · refine ⟨fun v ↦ G.mu v * η v, ⟨η, ?_, fun _ ↦ rfl⟩⟩
    simp [powerSignSet_def, hp1, hη]
  · refine ⟨fun v ↦ G.mu v * (|x v| ^ (p - 1) * η v), ⟨fun v ↦ |x v| ^ (p - 1) * η v, ?_,
      fun _ ↦ rfl⟩⟩
    simp only [powerSignSet_def, Set.mem_ofPred_eq, hp1, ↓reduceIte]
    exact fun v ↦ ⟨η v, hη v, rfl⟩

/-- Pairing identity `∑_v x_v u_v = ‖x‖_{ℓ_p,μ}^p` for any `u ∈ G.muPowerSignSet p x` (`1 ≤ p`). -/
theorem sum_mul_eq_lpMuNormPow_of_mem_muPowerSignSet {p : ℝ} (hp : 1 ≤ p) {x u : V → ℝ}
    (hu : u ∈ G.muPowerSignSet p x) :
    ∑ v : V, x v * u v = G.lpMuNormPow p x := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨s, hs, hu_eq⟩ := hu
  rw [lpMuNormPow_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [hu_eq v]
  by_cases hp1 : p = 1
  · subst hp1
    have hsv : s v ∈ realSignSet (x v) := by simpa [powerSignSet_def] using hs v
    have hm := (abs_le_one_and_mul_eq_abs_of_mem_realSignSet hsv).2
    calc x v * (G.mu v * s v) = G.mu v * (s v * x v) := by ring
      _ = G.mu v * |x v| ^ (1 : ℝ) := by rw [hm, Real.rpow_one]
  · obtain ⟨η, hη, hsv⟩ := (by simpa [powerSignSet_def, hp1] using hs v :
      ∃ η ∈ realSignSet (x v), s v = |x v| ^ (p - 1) * η)
    have hm : x v * η = |x v| := by linarith [(abs_le_one_and_mul_eq_abs_of_mem_realSignSet hη).2]
    rw [hsv]
    by_cases hxv : x v = 0
    · simp [hxv, Real.zero_rpow hp0.ne']
    · have habs : 0 < |x v| := abs_pos.mpr hxv
      calc x v * (G.mu v * (|x v| ^ (p - 1) * η))
        _ = G.mu v * (|x v| ^ (p - 1) * (x v * η)) := by ring
        _ = G.mu v * (|x v| ^ (p - 1) * |x v| ^ (1 : ℝ)) := by rw [hm, Real.rpow_one]
        _ = G.mu v * |x v| ^ p := by rw [← Real.rpow_add habs, sub_add_cancel]

end MuPowerSign

/-! ### Generalized gradient of `lpMuNormPow` (`p = 1` and `p > 1`) -/

section NormSubdiff

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SubmodularHypergraph V)

private def scalarPowerSign (p t : ℝ) : ℝ :=
  if 0 < t then |t| ^ (p - 1) else if t < 0 then -(|t| ^ (p - 1)) else 0

private theorem hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ p) (p * scalarPowerSign p t) t := by
  have hp0 : 0 < p - 1 := sub_pos.mpr hp
  by_cases hpos : 0 < t
  · have hd : HasDerivAt (fun s : ℝ ↦ s ^ p) (p * t ^ (p - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
    have heq : (fun s : ℝ ↦ |s| ^ p) =ᶠ[𝓝 t] (fun s : ℝ ↦ s ^ p) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun s hs ↦ by
        simp [abs_of_pos (Set.mem_Ioi.mp hs)]
    have hval : p * scalarPowerSign p t = p * t ^ (p - 1) := by
      simp [scalarPowerSign, hpos, abs_of_pos hpos]
    rw [hval]
    exact hd.congr_of_eventuallyEq heq
  · by_cases hneg : t < 0
    · have hnt : 0 < -t := neg_pos.mpr hneg
      have hd : HasDerivAt (fun s : ℝ ↦ (-s) ^ p) (p * (-t) ^ (p - 1) * (-1)) t :=
        (Real.hasDerivAt_rpow_const (Or.inl hnt.ne')).comp t (hasDerivAt_neg t)
      have heq : (fun s : ℝ ↦ |s| ^ p) =ᶠ[𝓝 t] (fun s : ℝ ↦ (-s) ^ p) :=
        Filter.eventually_of_mem (Iio_mem_nhds hneg) fun s hs ↦ by
          simp [abs_of_neg (Set.mem_Iio.mp hs)]
      have hval : p * scalarPowerSign p t = p * (-t) ^ (p - 1) * (-1) := by
        simp only [scalarPowerSign, hpos, ↓reduceIte, hneg, abs_of_neg hneg]
        ring
      rw [hval]
      exact hd.congr_of_eventuallyEq heq
    · have hz : t = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      subst hz
      have hval : p * scalarPowerSign p 0 = 0 := by simp [scalarPowerSign]
      rw [hval, hasDerivAt_iff_tendsto_slope_zero]
      have hcont : Continuous (fun h : ℝ ↦ |h| ^ (p - 1)) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le
      have hlim : Filter.Tendsto (fun h : ℝ ↦ |h| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
        have h0 := hcont.tendsto 0
        rw [abs_zero, Real.zero_rpow hp0.ne'] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      rw [Metric.tendsto_nhds] at hlim ⊢
      intro ε hε
      filter_upwards [hlim ε hε, self_mem_nhdsWithin] with h hh hne
      have habs : 0 < |h| := abs_pos.mpr hne
      have hquot : ‖h⁻¹ * (|(0 : ℝ) + h| ^ p - |(0 : ℝ)| ^ p)‖ = |h| ^ (p - 1) := by
        rw [zero_add, abs_zero, Real.zero_rpow (zero_lt_one.trans hp).ne', sub_zero,
          Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg h) p)]
        calc |h|⁻¹ * |h| ^ p = |h|⁻¹ * (|h| ^ (1 : ℝ) * |h| ^ (p - 1)) := by
              rw [← Real.rpow_add habs, add_sub_cancel]
          _ = |h| ^ (p - 1) := by rw [Real.rpow_one, inv_mul_cancel_left₀ habs.ne']
      simp only [smul_eq_mul]
      rw [dist_zero_right, hquot]
      simpa [dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg h) (p - 1))] using hh

private theorem continuous_scalarPowerSign {p : ℝ} (hp : 1 < p) :
    Continuous (scalarPowerSign p) := by
  have hp0 : 0 < p - 1 := sub_pos.mpr hp
  rw [continuous_iff_continuousAt]
  intro t
  by_cases hpos : 0 < t
  · have hc : ContinuousAt (fun s : ℝ ↦ |s| ^ (p - 1)) t :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le).continuousAt
    exact hc.congr (Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun s hs ↦ by
      simp [scalarPowerSign, Set.mem_Ioi.mp hs])
  · by_cases hneg : t < 0
    · have hc : ContinuousAt (fun s : ℝ ↦ -(|s| ^ (p - 1))) t :=
        (continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le).neg.continuousAt
      exact hc.congr (Filter.eventually_of_mem (Iio_mem_nhds hneg) fun s hs ↦ by
        have hlt : s < 0 := Set.mem_Iio.mp hs
        have hn : ¬ 0 < s := not_lt.mpr hlt.le
        simp [scalarPowerSign, hn, hlt])
    · have hz : t = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      subst hz
      rw [ContinuousAt, show scalarPowerSign p 0 = 0 by simp [scalarPowerSign],
        Metric.tendsto_nhds]
      have h0 : Filter.Tendsto (fun s : ℝ ↦ |s| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
        have hc := (continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le).tendsto 0
        rwa [abs_zero, Real.zero_rpow hp0.ne'] at hc
      rw [Metric.tendsto_nhds] at h0
      intro ε hε
      filter_upwards [h0 ε hε] with s hs
      have hnorm : |scalarPowerSign p s| ≤ |s| ^ (p - 1) := by
        by_cases hs1 : 0 < s
        · simp [scalarPowerSign, hs1, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _)]
        · by_cases hs2 : s < 0
          · simp [scalarPowerSign, hs1, hs2, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _)]
          · simp [scalarPowerSign, hs1, hs2, Real.rpow_nonneg (abs_nonneg s)]
      rw [Real.dist_eq, sub_zero] at hs ⊢
      exact hnorm.trans_lt (by rwa [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _)] at hs)

/-- Strict Fréchet differentiability of `z ↦ G.lpMuNormPow p z.ofLp` on `EuclideanSpace ℝ V` when
`1 < p`, with gradient `p • (U φ_p(x))`. -/
theorem hasStrictFDerivAt_lpMuNormPow_of_one_lt {p : ℝ} (hp : 1 < p) (x : EuclideanSpace ℝ V) :
    HasStrictFDerivAt (fun z : EuclideanSpace ℝ V ↦ G.lpMuNormPow p z.ofLp)
      (innerSL ℝ (WithLp.toLp 2 (fun v : V ↦ p * (G.mu v * powerSignVec p x.ofLp v)))) x := by
  let g : EuclideanSpace ℝ V → EuclideanSpace ℝ V :=
    fun y ↦ WithLp.toLp 2 (fun v : V ↦ p * (G.mu v * powerSignVec p y.ofLp v))
  let projV : V → (EuclideanSpace ℝ V →L[ℝ] ℝ) := fun v ↦
    (ContinuousLinearMap.proj v).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : V ↦ ℝ)).toContinuousLinearMap
  have hfderiv : ∀ y : EuclideanSpace ℝ V,
      HasFDerivAt (fun z : EuclideanSpace ℝ V ↦ G.lpMuNormPow p z.ofLp) (innerSL ℝ (g y)) y := by
    intro y
    have hterm_fd : ∀ v : V, HasFDerivAt
        (fun z : EuclideanSpace ℝ V ↦ G.mu v * |z.ofLp v| ^ p)
        ((G.mu v * (p * scalarPowerSign p (y.ofLp v))) • projV v) y := by
      intro v
      have hcoord : HasFDerivAt (fun z : EuclideanSpace ℝ V ↦ z.ofLp v) (projV v) y :=
        (projV v).hasFDerivAt
      have h1d := (hasDerivAt_abs_rpow hp (y.ofLp v)).comp_hasFDerivAt y hcoord
      exact (h1d.const_mul (G.mu v)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
        simp only [smul_apply, smul_eq_mul]; ring)
    have hsum : HasFDerivAt
        (fun z : EuclideanSpace ℝ V ↦ G.lpMuNormPow p z.ofLp)
        (∑ v : V, (G.mu v * (p * scalarPowerSign p (y.ofLp v))) • projV v) y := by
      have hind : ∀ s : Finset V, HasFDerivAt
          (fun z : EuclideanSpace ℝ V ↦ ∑ v ∈ s, G.mu v * |z.ofLp v| ^ p)
          (∑ v ∈ s, (G.mu v * (p * scalarPowerSign p (y.ofLp v))) • projV v) y := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simpa using hasFDerivAt_const (0 : ℝ) y
        | cons a s ha ih =>
          have hfn : (fun z : EuclideanSpace ℝ V ↦
              ∑ v ∈ Finset.cons a s ha, G.mu v * |z.ofLp v| ^ p) =
              fun z ↦ G.mu a * |z.ofLp a| ^ p + ∑ v ∈ s, G.mu v * |z.ofLp v| ^ p :=
            funext fun _ ↦ Finset.sum_cons ha
          rw [hfn, Finset.sum_cons]
          exact (hterm_fd a).add ih
      exact hind Finset.univ
    refine hsum.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    rw [sum_apply, innerSL_apply_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hps : powerSignVec p y.ofLp v = scalarPowerSign p (y.ofLp v) := rfl
    have hpv : projV v w = w.ofLp v := rfl
    dsimp only [g]
    rw [smul_apply, hpv]
    simp only [hps, RCLike.inner_apply, conj_trivial, smul_eq_mul]
    ring
  have hcont : Continuous g := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun v ↦ ?_)
    have hps : (fun y : EuclideanSpace ℝ V ↦ powerSignVec p y.ofLp v) =
        fun y ↦ scalarPowerSign p (y.ofLp v) := rfl
    rw [show (fun y : EuclideanSpace ℝ V ↦ p * (G.mu v * powerSignVec p y.ofLp v)) =
        fun y ↦ p * (G.mu v * scalarPowerSign p (y.ofLp v)) from rfl]
    exact continuous_const.mul (continuous_const.mul
      ((continuous_scalarPowerSign hp).comp ((continuous_apply v).comp (PiLp.continuous_ofLp 2 _))))
  exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (Filter.Eventually.of_forall hfderiv) ((innerSL ℝ).continuous.comp hcont).continuousAt

/-- Exact Clarke generalized gradient of `z ↦ G.lpMuNormPow 1 z.ofLp` at `x`:
`∂^C N_1(x) = U φ_1(x)`. -/
theorem clarkeGradSubdiff_lpMuNormPow_one_eq (x : EuclideanSpace ℝ V) :
    VariationalAnalysis.clarkeGradSubdiff
        (fun z : EuclideanSpace ℝ V ↦ G.lpMuNormPow 1 z.ofLp) x =
      {g : EuclideanSpace ℝ V | g.ofLp ∈ G.muPowerSignSet 1 x.ofLp} := by
  have hconv := G.convexOn_lpMuNormPow le_rfl
  have hcont : Continuous (fun z : EuclideanSpace ℝ V ↦ G.lpMuNormPow 1 z.ofLp) :=
    (G.continuous_lpMuNormPow one_pos).comp (PiLp.continuous_ofLp 2 _)
  rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hconv
    hcont.continuousAt]
  ext g
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hg
    refine ⟨fun v ↦ g.ofLp v / G.mu v, ?_, fun v ↦ by field_simp [(G.mu_pos v).ne']⟩
    simp only [powerSignSet_def, Set.mem_ofPred_eq, ↓reduceIte]
    intro v
    have htest : ∀ t : ℝ, g.ofLp v * (t - x.ofLp v) ≤ G.mu v * (|t| - |x.ofLp v|) := by
      intro t
      let y : EuclideanSpace ℝ V := WithLp.toLp 2 (Function.update x.ofLp v t)
      have hy := hg y
      have hin : ⟪g, y - x⟫_ℝ = g.ofLp v * (t - x.ofLp v) := by
        rw [PiLp.inner_apply]
        have hterm : ∀ w : V, (y.ofLp w - x.ofLp w) * g.ofLp w =
            if w = v then g.ofLp v * (t - x.ofLp v) else 0 := by
          intro w
          by_cases hw : w = v
          · subst hw; simp [y, mul_comm]
          · simp [y, hw]
        simp [RCLike.inner_apply, hterm]
      have hrhs : G.lpMuNormPow 1 y.ofLp - G.lpMuNormPow 1 x.ofLp =
          G.mu v * (|t| - |x.ofLp v|) := by
        simp only [lpMuNormPow_def, Real.rpow_one, ← Finset.sum_sub_distrib]
        have hterm : ∀ w : V, G.mu w * |y.ofLp w| - G.mu w * |x.ofLp w| =
            if w = v then G.mu v * (|t| - |x.ofLp v|) else 0 := by
          intro w
          by_cases hw : w = v
          · subst hw; simp [y]; ring
          · simp [y, hw]
        simp [hterm]
      linarith
    have hμ := G.mu_pos v
    have h0 := htest 0
    have h2x := htest (2 * x.ofLp v)
    have h1 := htest 1
    have hm1 := htest (-1)
    by_cases hpos : 0 < x.ofLp v
    · rw [realSignSet_of_pos hpos, Set.mem_singleton_iff, div_eq_one_iff_eq hμ.ne']
      rw [abs_zero, abs_of_pos hpos] at h0
      rw [abs_mul, abs_of_pos two_pos, abs_of_pos hpos] at h2x
      nlinarith
    · by_cases hneg : x.ofLp v < 0
      · rw [realSignSet_of_neg hneg, Set.mem_singleton_iff, div_eq_iff hμ.ne']
        rw [abs_zero, abs_of_neg hneg] at h0
        rw [abs_mul, abs_of_pos two_pos, abs_of_neg hneg] at h2x
        nlinarith
      · have hz : x.ofLp v = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
        rw [hz, realSignSet_zero, Set.mem_Icc]
        rw [hz] at h1 hm1
        norm_num at h1 hm1
        exact ⟨(le_div_iff₀ hμ).mpr (by linarith), (div_le_iff₀ hμ).mpr (by linarith)⟩
  · rintro ⟨s, hs, hg_eq⟩ y
    rw [PiLp.inner_apply, lpMuNormPow_def, lpMuNormPow_def]
    have hlhs : ∑ v : V, ⟪g.ofLp v, (y - x).ofLp v⟫_ℝ =
        ∑ v : V, g.ofLp v * (y.ofLp v - x.ofLp v) :=
      Finset.sum_congr rfl fun v _ ↦ by simp [RCLike.inner_apply, mul_comm]
    rw [hlhs]
    suffices ∑ v : V, g.ofLp v * (y.ofLp v - x.ofLp v) ≤
        ∑ v : V, (G.mu v * |y.ofLp v| ^ (1 : ℝ) - G.mu v * |x.ofLp v| ^ (1 : ℝ)) by
      rw [Finset.sum_sub_distrib] at this
      linarith
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hsv : s v ∈ realSignSet (x.ofLp v) := by simpa [powerSignSet_def] using hs v
    obtain ⟨habs, hmul⟩ := abs_le_one_and_mul_eq_abs_of_mem_realSignSet hsv
    have hsy : s v * y.ofLp v ≤ |y.ofLp v| := by
      calc s v * y.ofLp v ≤ |s v * y.ofLp v| := le_abs_self _
        _ = |s v| * |y.ofLp v| := abs_mul _ _
        _ ≤ 1 * |y.ofLp v| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
        _ = |y.ofLp v| := one_mul _
    rw [hg_eq v, Real.rpow_one, Real.rpow_one]
    have hxs : s v * x.ofLp v = |x.ofLp v| := by linarith
    nlinarith [G.mu_pos v]

end NormSubdiff

/-! ### `p`-Dirichlet energy `Q_p`, set-valued `p`-Laplacian `△_p`, and Rayleigh quotient `R_p` -/

section OperatorAndEnergy

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SubmodularHypergraph V)

/-- The `p`-Dirichlet energy `Q_p(x) = ∑_{e ∈ E} ϑ_e f_e(x)^p` of a submodular hypergraph. -/
def pDirichlet (p : ℝ) (x : V → ℝ) : ℝ :=
  ∑ e ∈ G.edges, G.edgeScale e * (G.edgeLovasz e x) ^ p

/-- Definitional formula for `SubmodularHypergraph.pDirichlet`. -/
theorem pDirichlet_def (p : ℝ) (x : V → ℝ) :
    G.pDirichlet p x = ∑ e ∈ G.edges, G.edgeScale e * (G.edgeLovasz e x) ^ p := rfl

/-- The set-valued `p`-Laplacian operator `△_p(x)` (`p ≥ 1`):
`∑_{e ∈ E} ϑ_e ∇f_e(x)` at `p = 1`, and `∑_{e ∈ E} ϑ_e f_e(x)^{p - 1} ∇f_e(x)` for `p ≠ 1`. -/
def pLaplacian (p : ℝ) (x : V → ℝ) : Set (V → ℝ) :=
  {y : V → ℝ | ∃ t : Finset V → V → ℝ,
    (∀ e ∈ G.edges, t e ∈ G.edgeSubdiff e x) ∧
    y = ∑ e ∈ G.edges,
      (if p = 1 then G.edgeScale e else G.edgeScale e * (G.edgeLovasz e x) ^ (p - 1)) • t e}

/-- Definitional formula for `SubmodularHypergraph.pLaplacian`. -/
theorem pLaplacian_def (p : ℝ) (x : V → ℝ) :
    G.pLaplacian p x =
      {y : V → ℝ | ∃ t : Finset V → V → ℝ,
        (∀ e ∈ G.edges, t e ∈ G.edgeSubdiff e x) ∧
        y = ∑ e ∈ G.edges,
          (if p = 1 then G.edgeScale e else G.edgeScale e * (G.edgeLovasz e x) ^ (p - 1)) • t e} :=
  rfl

/-- The `p`-Rayleigh quotient `R_p(x) = Q_p(x) / ‖x‖_{ℓ_p,μ}^p`. -/
def pRayleigh (p : ℝ) (x : V → ℝ) : ℝ :=
  G.pDirichlet p x / G.lpMuNormPow p x

/-- Definitional formula for `SubmodularHypergraph.pRayleigh`. -/
theorem pRayleigh_def (p : ℝ) (x : V → ℝ) :
    G.pRayleigh p x = G.pDirichlet p x / G.lpMuNormPow p x := rfl

/-- Nonnegativity of `G.pDirichlet p x`. -/
theorem pDirichlet_nonneg (p : ℝ) (x : V → ℝ) : 0 ≤ G.pDirichlet p x :=
  Finset.sum_nonneg fun e _ ↦
    mul_nonneg (G.edgeScale_nonneg e) (Real.rpow_nonneg (G.edgeLovasz_nonneg e x) p)

/-- Evenness of `G.pDirichlet p`. -/
@[simp]
theorem pDirichlet_neg (p : ℝ) (x : V → ℝ) : G.pDirichlet p (-x) = G.pDirichlet p x := by
  simp [pDirichlet_def, G.edgeLovasz_neg]

/-- Positive `p`-homogeneity `G.pDirichlet p (c • x) = |c|^p * G.pDirichlet p x` (`0 ≤ p`). -/
theorem pDirichlet_smul (p c : ℝ) (x : V → ℝ) :
    G.pDirichlet p (c • x) = |c| ^ p * G.pDirichlet p x := by
  rw [pDirichlet_def, pDirichlet_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [G.edgeLovasz_smul, Real.mul_rpow (abs_nonneg c) (G.edgeLovasz_nonneg e x)]
  ring

/-- Translation invariance `G.pDirichlet p (x + fun _ ↦ c) = G.pDirichlet p x`. -/
theorem pDirichlet_add_const (p : ℝ) (x : V → ℝ) (c : ℝ) :
    G.pDirichlet p (x + fun _ ↦ c) = G.pDirichlet p x := by
  rw [pDirichlet_def, pDirichlet_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hfn : (x + fun _ : V ↦ c) = fun v ↦ x v + c := rfl
  rw [hfn, G.edgeLovasz_add_const]

/-- On a constant vector, `G.pDirichlet p (fun _ ↦ c) = 0` for `0 < p`. -/
theorem pDirichlet_const {p : ℝ} (hp : 0 < p) (c : ℝ) :
    G.pDirichlet p (fun _ ↦ c) = 0 := by
  have h0 : G.pDirichlet p (0 + fun _ ↦ c) = G.pDirichlet p 0 := G.pDirichlet_add_const p 0 c
  rw [zero_add] at h0
  rw [h0, pDirichlet_def]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  have he0 : G.edgeLovasz e 0 = 0 := by
    simpa using G.edgeLovasz_smul e 0 0
  rw [he0, Real.zero_rpow hp.ne', mul_zero]

/-- Nonnegativity of `G.pRayleigh p x`. -/
theorem pRayleigh_nonneg (p : ℝ) (x : V → ℝ) : 0 ≤ G.pRayleigh p x :=
  div_nonneg (G.pDirichlet_nonneg p x) (G.lpMuNormPow_nonneg p x)

/-- Evenness of `G.pRayleigh p`. -/
@[simp]
theorem pRayleigh_neg (p : ℝ) (x : V → ℝ) : G.pRayleigh p (-x) = G.pRayleigh p x := by
  simp [pRayleigh_def]

/-- `0`-homogeneity `G.pRayleigh p (c • x) = G.pRayleigh p x` for `c ≠ 0` and `0 < p`. -/
theorem pRayleigh_smul_of_ne_zero (p : ℝ) {c : ℝ} (hc : c ≠ 0) (x : V → ℝ) :
    G.pRayleigh p (c • x) = G.pRayleigh p x := by
  have hcp : |c| ^ p ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hc) p).ne'
  rw [pRayleigh_def, pRayleigh_def, G.pDirichlet_smul p, G.lpMuNormPow_smul p,
    mul_div_mul_left _ _ hcp]

/-- On `G.lpMuSphere p` (`0 < p`), `G.pRayleigh p x = G.pDirichlet p x`. -/
theorem pRayleigh_eq_pDirichlet_of_mem_lpMuSphere {p : ℝ} (hp : 0 < p) {x : V → ℝ}
    (hx : x ∈ G.lpMuSphere p) :
    G.pRayleigh p x = G.pDirichlet p x := by
  rw [pRayleigh_def, (G.mem_lpMuSphere_iff_lpMuNormPow_eq_one hp).mp hx, div_one]

/-- Fundamental pairing identity `∑_v x_v y_v = Q_p(x)` for every `y ∈ G.pLaplacian p x` (`1 ≤ p`).
-/
theorem sum_mul_eq_pDirichlet_of_mem_pLaplacian {p : ℝ} (hp : 1 ≤ p) {x y : V → ℝ}
    (hy : y ∈ G.pLaplacian p x) :
    ∑ v : V, x v * y v = G.pDirichlet p x := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨t, ht, rfl⟩ := hy
  have hswap : ∑ v : V, x v * (∑ e ∈ G.edges,
      (if p = 1 then G.edgeScale e else G.edgeScale e * (G.edgeLovasz e x) ^ (p - 1)) • t e) v =
      ∑ e ∈ G.edges,
        (if p = 1 then G.edgeScale e else G.edgeScale e * (G.edgeLovasz e x) ^ (p - 1)) *
          ∑ v : V, x v * t e v := by
    trans ∑ v : V, ∑ e ∈ G.edges,
        x v * ((if p = 1 then G.edgeScale e else G.edgeScale e * (G.edgeLovasz e x) ^ (p - 1)) *
          t e v)
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by simp [Pi.smul_apply, smul_eq_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hswap, pDirichlet_def]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hte : ∑ v : V, x v * t e v = G.edgeLovasz e x :=
    sum_mul_eq_lovaszExtension_of_mem_lovaszSubdiff (ht e he)
  rw [hte]
  by_cases hp1 : p = 1
  · subst hp1; simp [Real.rpow_one]
  · simp only [hp1, ↓reduceIte]
    by_cases hfe : G.edgeLovasz e x = 0
    · simp [hfe, Real.zero_rpow hp0.ne']
    · have hpos : 0 < G.edgeLovasz e x :=
        lt_of_le_of_ne (G.edgeLovasz_nonneg e x) (Ne.symm hfe)
      calc G.edgeScale e * G.edgeLovasz e x ^ (p - 1) * G.edgeLovasz e x
        _ = G.edgeScale e * (G.edgeLovasz e x ^ (p - 1) * G.edgeLovasz e x ^ (1 : ℝ)) := by
          rw [Real.rpow_one, mul_assoc]
        _ = G.edgeScale e * G.edgeLovasz e x ^ p := by
          rw [← Real.rpow_add hpos, sub_add_cancel]

/-- Nonemptiness of `G.pLaplacian p x`. -/
theorem nonempty_pLaplacian (p : ℝ) (x : V → ℝ) : (G.pLaplacian p x).Nonempty := by
  obtain ⟨σ, hσ⟩ := exists_equiv_antitone x
  refine ⟨∑ e ∈ G.edges,
    (if p = 1 then G.edgeScale e else G.edgeScale e * (G.edgeLovasz e x) ^ (p - 1)) •
      greedyVec (G.edgeCut e) σ,
    fun e ↦ greedyVec (G.edgeCut e) σ, fun e _ ↦ ?_, rfl⟩
  rw [edgeSubdiff_def]
  exact greedyVec_mem_lovaszSubdiff (G.edgeCut_empty e) (G.isSubmodular_edgeCut e) hσ

/-- Convexity of `G.pLaplacian p x`. -/
theorem convex_pLaplacian (p : ℝ) (x : V → ℝ) : Convex ℝ (G.pLaplacian p x) := by
  rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
  refine ⟨fun e ↦ a • t₁ e + b • t₂ e, fun e he ↦ ?_, ?_⟩
  · rw [edgeSubdiff_def]
    exact convex_lovaszSubdiff (G.edgeCut e) x (ht₁ e he) (ht₂ e he) ha hb hab
  · ext v
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ by ring

/-- Compactness of `G.pLaplacian p x`. -/
theorem isCompact_pLaplacian (p : ℝ) (x : V → ℝ) : IsCompact (G.pLaplacian p x) := by
  have hcomp_edge : ∀ e ∈ G.edges, IsCompact (G.edgeSubdiff e x) := by
    intro e _
    have heq : G.edgeSubdiff e x =
        basePolyhedron (G.edgeCut e) ∩
          {y : V → ℝ | ∑ v : V, x v * y v = lovaszExtension (G.edgeCut e) x} := by
      ext y
      rw [edgeSubdiff_def,
        mem_lovaszSubdiff_iff_mem_basePolyhedron (G.edgeCut_empty e) (G.isSubmodular_edgeCut e),
        Set.mem_inter_iff]; rfl
    rw [heq]
    refine (isCompact_basePolyhedron (G.edgeCut e)).inter_right ?_
    exact isClosed_eq
      (continuous_sum_finset Finset.univ fun v _ ↦ continuous_const.mul (continuous_apply v))
      continuous_const
  let P : Set (Finset V → V → ℝ) :=
    Set.pi Set.univ fun e ↦ if e ∈ G.edges then G.edgeSubdiff e x else {0}
  have hcompP : IsCompact P := isCompact_univ_pi fun e ↦ by
    by_cases he : e ∈ G.edges
    · simpa [he] using hcomp_edge e he
    · simp [he]
  let Φ : (Finset V → V → ℝ) → (V → ℝ) := fun t ↦
    ∑ e ∈ G.edges,
      (if p = 1 then G.edgeScale e else G.edgeScale e * (G.edgeLovasz e x) ^ (p - 1)) • t e
  have hcontΦ : Continuous Φ := by
    refine continuous_pi fun v ↦ ?_
    have hv : (fun t : Finset V → V → ℝ ↦ Φ t v) = fun t ↦ ∑ e ∈ G.edges,
        (if p = 1 then G.edgeScale e else G.edgeScale e * (G.edgeLovasz e x) ^ (p - 1)) *
          t e v := by
      ext t; dsimp only [Φ]; rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun e _ ↦ by simp [Pi.smul_apply]
    rw [hv]
    exact continuous_sum_finset G.edges fun e _ ↦
      continuous_const.mul ((continuous_apply v).comp (continuous_apply e))
  have himg : G.pLaplacian p x = Φ '' P := by
    ext y
    simp only [pLaplacian_def, Set.mem_ofPred_eq, Set.mem_image, P, Set.mem_univ_pi, Φ]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨fun e ↦ if e ∈ G.edges then t e else 0, fun e ↦ ?_, ?_⟩
      · by_cases he : e ∈ G.edges <;> simp [he, ht e]
      · refine Finset.sum_congr rfl fun e he ↦ by simp [he]
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, fun e he ↦ by simpa [he] using ht e, rfl⟩
  rw [himg]
  exact hcompP.image hcontΦ

/-- Convexity of `z ↦ G.pDirichlet p z.ofLp` on `EuclideanSpace ℝ V` for `1 ≤ p`. -/
theorem convexOn_pDirichlet {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ V ↦ G.pDirichlet p z.ofLp) := by
  refine ⟨convex_univ, fun x _ y _ α β hα hβ hab ↦ ?_⟩
  simp only [pDirichlet_def, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have hlov : G.edgeLovasz e (α • x.ofLp + β • y.ofLp) ≤
      α * G.edgeLovasz e x.ofLp + β * G.edgeLovasz e y.ofLp := by
    have hsub := (isSubmodular_iff_lovaszExtension_subadditive (G.edgeCut_empty e)).mp
      (G.isSubmodular_edgeCut e) (α • x.ofLp) (β • y.ofLp)
    rw [edgeLovasz_def, edgeLovasz_def, edgeLovasz_def]
    have h1 := lovaszExtension_smul_nonneg (G.edgeCut e) hα x.ofLp
    have h2 := lovaszExtension_smul_nonneg (G.edgeCut e) hβ y.ofLp
    linarith
  have hmono : G.edgeLovasz e (α • x.ofLp + β • y.ofLp) ^ p ≤
      (α * G.edgeLovasz e x.ofLp + β * G.edgeLovasz e y.ofLp) ^ p :=
    Real.rpow_le_rpow (G.edgeLovasz_nonneg e _) hlov (zero_le_one.trans hp)
  have hconv := (convexOn_rpow hp).2
    (Set.mem_Ici.mpr (G.edgeLovasz_nonneg e x.ofLp))
    (Set.mem_Ici.mpr (G.edgeLovasz_nonneg e y.ofLp)) hα hβ hab
  have htot : G.edgeLovasz e ((α • x + β • y).ofLp) ^ p ≤
      α * G.edgeLovasz e x.ofLp ^ p + β * G.edgeLovasz e y.ofLp ^ p :=
    hmono.trans hconv
  nlinarith [G.edgeScale_nonneg e]

/-- Continuity of `x ↦ G.pDirichlet p x` on `V → ℝ` for `0 < p`. -/
theorem continuous_pDirichlet {p : ℝ} (hp : 0 < p) :
    Continuous (G.pDirichlet p) := by
  rw [show G.pDirichlet p = fun x : V → ℝ ↦
      ∑ e ∈ G.edges, G.edgeScale e * G.edgeLovasz e x ^ p from rfl]
  refine continuous_sum_finset G.edges fun e _ ↦ continuous_const.mul ?_
  obtain ⟨K, hlip⟩ := exists_lipschitzWith_lovaszExtension (G.edgeCut_empty e)
    (G.isSubmodular_edgeCut e)
  exact hlip.continuous.rpow_const fun _ ↦ Or.inr hp.le

private theorem rpow_sub_rpow_ge_mul_sub {p a u : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hu : 0 ≤ u) :
    p * a ^ (p - 1) * (u - a) ≤ u ^ p - a ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow hp1.ne', Real.zero_rpow hp0.ne', Real.rpow_nonneg hu p]
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp only [Real.zero_rpow hp0.ne', zero_sub]
    have hap : a ^ (p - 1) * a = a ^ p := by
      calc a ^ (p - 1) * a = a ^ (p - 1) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = a ^ p := by rw [← Real.rpow_add ha_pos, sub_add_cancel]
    have hpos : 0 ≤ a ^ p := Real.rpow_nonneg ha_pos.le p
    nlinarith
  have hw1 : 0 ≤ 1 / p := div_nonneg zero_le_one hp0.le
  have hw2 : 0 ≤ (p - 1) / p := div_nonneg hp1.le hp0.le
  have hwsum : 1 / p + (p - 1) / p = 1 := by field_simp [hp0.ne']; ring
  have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (Real.rpow_nonneg hu_pos.le p) (Real.rpow_nonneg ha_pos.le p) hwsum
  have hl1 : (u ^ p) ^ (1 / p) = u := by
    rw [← Real.rpow_mul hu_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hl2 : (a ^ p) ^ ((p - 1) / p) = a ^ (p - 1) := by
    rw [← Real.rpow_mul ha_pos.le, mul_div_cancel₀ _ hp0.ne']
  rw [hl1, hl2] at hgm
  have hpmul := mul_le_mul_of_nonneg_left hgm hp0.le
  have hrhs : p * (1 / p * u ^ p + (p - 1) / p * a ^ p) = u ^ p + (p - 1) * a ^ p := by
    field_simp [hp0.ne']
  have hap : a ^ (p - 1) * a = a ^ p := by
    calc a ^ (p - 1) * a = a ^ (p - 1) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = a ^ p := by rw [← Real.rpow_add ha_pos, sub_add_cancel]
  nlinarith

private theorem exists_antitone_perturbation {W : Type*} [Fintype W] (x v : W → ℝ) :
    ∃ (ε : ℝ) (σ : Fin (Fintype.card W) ≃ W),
      0 < ε ∧ Antitone (x ∘ σ) ∧ ∀ t ∈ Set.Icc (0 : ℝ) ε, Antitone ((x + t • v) ∘ σ) := by
  classical
  let pairs : Finset (W × W) := Finset.univ.filter fun q : W × W ↦ x q.2 < x q.1
  let gap : ℝ := if hp : pairs.Nonempty then pairs.inf' hp (fun q ↦ x q.1 - x q.2) else 1
  have hgap_pos : 0 < gap := by
    by_cases hp : pairs.Nonempty
    · simp only [gap, hp, ↓reduceDIte, Finset.lt_inf'_iff]
      intro q hq
      exact sub_pos.mpr (Finset.mem_filter.mp hq).2
    · simp [gap, hp]
  let M : ℝ := 1 + 2 * ∑ u : W, |v u|
  have hM_pos : 0 < M := by
    have hs : 0 ≤ ∑ u : W, |v u| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let ε : ℝ := gap / (2 * M)
  have hε_pos : 0 < ε := div_pos hgap_pos (mul_pos two_pos hM_pos)
  obtain ⟨σ, hσ_eps⟩ := exists_equiv_antitone (x + ε • v)
  have hσ_x : Antitone (x ∘ σ) := by
    intro i j hij
    by_contra hlt
    push Not at hlt
    have hmem : (σ j, σ i) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    have hne_p : pairs.Nonempty := ⟨(σ j, σ i), hmem⟩
    have hgap_le : gap ≤ x (σ j) - x (σ i) := by
      rw [show gap = pairs.inf' hne_p (fun q ↦ x q.1 - x q.2) from
        dite_eq_left_of_eq_true (eq_true hne_p)]
      exact Finset.inf'_le (fun q : W × W ↦ x q.1 - x q.2) hmem
    have hv_diff : |v (σ i) - v (σ j)| ≤ 2 * ∑ u : W, |v u| := by
      have hi : |v (σ i)| ≤ ∑ u : W, |v u| :=
        Finset.single_le_sum (f := fun u : W ↦ |v u|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
      have hj : |v (σ j)| ≤ ∑ u : W, |v u| :=
        Finset.single_le_sum (f := fun u : W ↦ |v u|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
      linarith [abs_sub (v (σ i)) (v (σ j))]
    have hεv : ε * (v (σ i) - v (σ j)) < gap := by
      calc ε * (v (σ i) - v (σ j)) ≤ ε * |v (σ i) - v (σ j)| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le
        _ ≤ ε * (2 * ∑ u : W, |v u|) := mul_le_mul_of_nonneg_left hv_diff hε_pos.le
        _ < (gap / (2 * M)) * (2 * M) := by
          refine mul_lt_mul_of_pos_left ?_ hε_pos
          dsimp [M]; linarith [Finset.sum_nonneg fun u (_ : u ∈ Finset.univ) ↦ abs_nonneg (v u)]
        _ = gap := div_mul_cancel₀ gap (mul_pos two_pos hM_pos).ne'
    have hle := hσ_eps hij
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hle
    linarith
  refine ⟨ε, σ, hε_pos, hσ_x, fun t ht i j hij ↦ ?_⟩
  have ha : 0 ≤ 1 - t / ε := sub_nonneg.mpr ((div_le_one hε_pos).mpr ht.2)
  have hb : 0 ≤ t / ε := div_nonneg ht.1 hε_pos.le
  have hx_ij := hσ_x hij
  have heps_ij := hσ_eps hij
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx_ij heps_ij ⊢
  have hcomb : ∀ w : W, x w + t * v w = (1 - t / ε) * x w + (t / ε) * (x w + ε * v w) := by
    intro w; field_simp [hε_pos.ne']; ring
  rw [hcomb (σ j), hcomb (σ i)]
  nlinarith

private theorem pLaplacian_subset_convexGradSubdiff {p : ℝ} (hp : 1 ≤ p)
    (x : EuclideanSpace ℝ V) :
    {g : EuclideanSpace ℝ V | g.ofLp ∈ p • G.pLaplacian p x.ofLp} ⊆
      {g : EuclideanSpace ℝ V |
        ∀ z : EuclideanSpace ℝ V,
          G.pDirichlet p x.ofLp + ⟪g, z - x⟫_ℝ ≤ G.pDirichlet p z.ofLp} := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rintro g ⟨y, ⟨t, ht, rfl⟩, hgy⟩ z
  suffices ⟪g, z - x⟫_ℝ ≤ G.pDirichlet p z.ofLp - G.pDirichlet p x.ofLp by linarith
  have hin : ⟪g, z - x⟫_ℝ = ∑ e ∈ G.edges,
      p * (if p = 1 then G.edgeScale e else G.edgeScale e * (G.edgeLovasz e x.ofLp) ^ (p - 1)) *
        ∑ v : V, t e v * (z.ofLp v - x.ofLp v) := by
    rw [PiLp.inner_apply, ← hgy]
    trans ∑ v : V, ∑ e ∈ G.edges,
        (z.ofLp v - x.ofLp v) * (p *
          (if p = 1 then G.edgeScale e else G.edgeScale e * (G.edgeLovasz e x.ofLp) ^ (p - 1)) *
            t e v)
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [PiLp.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum,
        RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun e _ ↦ by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hin, pDirichlet_def, pDirichlet_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun e he ↦ ?_
  have hsubg : ∑ v : V, t e v * (z.ofLp v - x.ofLp v) ≤
      G.edgeLovasz e z.ofLp - G.edgeLovasz e x.ofLp := ht e he z.ofLp
  by_cases hp1 : p = 1
  · subst hp1
    simp only [↓reduceIte, one_mul, Real.rpow_one]
    nlinarith [G.edgeScale_nonneg e]
  · have hp_gt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
    simp only [hp1, ↓reduceIte]
    have hpow := rpow_sub_rpow_ge_mul_sub hp_gt
      (G.edgeLovasz_nonneg e x.ofLp) (G.edgeLovasz_nonneg e z.ofLp)
    have hcoef : 0 ≤ p * G.edgeLovasz e x.ofLp ^ (p - 1) :=
      mul_nonneg hp0.le (Real.rpow_nonneg (G.edgeLovasz_nonneg e x.ofLp) _)
    have h1 : p * G.edgeLovasz e x.ofLp ^ (p - 1) * ∑ v : V, t e v * (z.ofLp v - x.ofLp v) ≤
        G.edgeLovasz e z.ofLp ^ p - G.edgeLovasz e x.ofLp ^ p :=
      (mul_le_mul_of_nonneg_left hsubg hcoef).trans hpow
    nlinarith [G.edgeScale_nonneg e]

private theorem tendsto_edge_pDirichlet_slope_of_one_lt {p : ℝ} (hp_gt : 1 < p)
    {s a b ε : ℝ} (ha_nn : 0 ≤ a) (hε_pos : 0 < ε) (hab_nn : 0 ≤ a + ε * b) :
    Filter.Tendsto (fun t : ℝ ↦ s * ((a + t * b) ^ p - a ^ p) / t) (𝓝[>] 0)
      (𝓝 (p * (s * a ^ (p - 1)) * b)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp_gt
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp_gt
  rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
  · have hb_nonneg : 0 ≤ b := by have ha0' : a = 0 := ha0.symm; nlinarith
    have ht0 : Filter.Tendsto (fun t : ℝ ↦ s * (t ^ (p - 1) * b ^ p)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ s * (|t| ^ (p - 1) * b ^ p)) :=
        continuous_const.mul
          ((continuous_abs.rpow_const fun _ ↦ Or.inr hp1_pos.le).mul continuous_const)
      have h0 := hc.tendsto 0
      rw [abs_zero, Real.zero_rpow hp1_pos.ne', zero_mul, mul_zero] at h0
      exact (h0.mono_left nhdsWithin_le_nhds).congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
          simp [abs_of_pos (Set.mem_Ioi.mp ht)])
    have hlim_zero : p * (s * a ^ (p - 1)) * b = 0 := by
      rw [← ha0, Real.zero_rpow hp1_pos.ne']; ring
    rw [hlim_zero]
    refine ht0.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    dsimp only
    rw [← ha0, zero_add, Real.zero_rpow hp0.ne', sub_zero]
    calc s * (t ^ (p - 1) * b ^ p)
      _ = s * (t ^ (p - 1) * t * b ^ p) / t := by field_simp [ht_pos.ne']
      _ = s * (t ^ (p - 1) * t ^ (1 : ℝ) * b ^ p) / t := by rw [Real.rpow_one]
      _ = s * ((t * b) ^ p) / t := by
        rw [← Real.rpow_add ht_pos, sub_add_cancel, Real.mul_rpow ht_pos.le hb_nonneg]
  · have hd : HasDerivAt (fun t : ℝ ↦ s * (a + t * b) ^ p) (s * (p * (a + 0 * b) ^ (p - 1) * b))
        0 := by
      have hinner : HasDerivAt (fun t : ℝ ↦ a + t * b) b 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
      have hrp : HasDerivAt (fun t : ℝ ↦ (a + t * b) ^ p) (p * (a + 0 * b) ^ (p - 1) * b) 0 :=
        (hinner.rpow_const (p := p) (Or.inl (by simpa using ha_pos.ne'))).congr_deriv (by ring)
      exact (hrp.const_mul s).congr_deriv (by ring)
    rw [zero_mul, add_zero] at hd
    have hgoal_eq : p * (s * a ^ (p - 1)) * b = s * (p * a ^ (p - 1) * b) := by ring
    rw [hgoal_eq]
    have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
      (nhdsWithin_mono 0 fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ (Set.mem_Ioi.mp ht).ne')
    refine hsl.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
    have ht_ne : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
    dsimp only [slope]
    simp only [zero_add, zero_mul, add_zero, smul_eq_mul]
    field_simp [ht_ne]

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {l : Filter ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (g i))) :
    Filter.Tendsto (fun t ↦ ∑ i ∈ s, f i t) l (𝓝 (∑ i ∈ s, g i)) := by
  induction s using Finset.cons_induction with
  | empty => simpa using tendsto_const_nhds
  | cons a t ha ih =>
    have hfn : (fun x ↦ ∑ i ∈ Finset.cons a t ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ t, f i x := funext fun _ ↦ Finset.sum_cons ha
    rw [hfn, Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a t)).add
      (ih fun i hi ↦ hf i (Finset.subset_cons ha hi))

/-- **Exact Clarke generalized gradient of `Q_p`**: for all `1 ≤ p` and `x : EuclideanSpace ℝ V`,
`∂^C Q_p(x) = p • △_p(x)`. -/
theorem clarkeGradSubdiff_pDirichlet_eq {p : ℝ} (hp : 1 ≤ p) (x : EuclideanSpace ℝ V) :
    VariationalAnalysis.clarkeGradSubdiff
        (fun z : EuclideanSpace ℝ V ↦ G.pDirichlet p z.ofLp) x =
      {g : EuclideanSpace ℝ V | g.ofLp ∈ p • G.pLaplacian p x.ofLp} := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hconv := G.convexOn_pDirichlet hp
  have hcont : Continuous (fun z : EuclideanSpace ℝ V ↦ G.pDirichlet p z.ofLp) :=
    (G.continuous_pDirichlet hp0).comp (PiLp.continuous_ofLp 2 _)
  rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hconv
    hcont.continuousAt]
  let S : Set (EuclideanSpace ℝ V) :=
    {g : EuclideanSpace ℝ V | g.ofLp ∈ p • G.pLaplacian p x.ofLp}
  have hsub_right := G.pLaplacian_subset_convexGradSubdiff hp x
  apply Set.Subset.antisymm _ hsub_right
  have hconvS : Convex ℝ S := by
    rintro g₁ hg₁ g₂ hg₂ a b ha hb hab
    exact ((G.convex_pLaplacian p x.ofLp).smul p) hg₁ hg₂ ha hb hab
  have hclosedS : IsClosed S := by
    have himg : S = (fun y : V → ℝ ↦ WithLp.toLp 2 (p • y)) '' G.pLaplacian p x.ofLp := by
      ext g
      simp only [S, Set.mem_ofPred_eq, Set.mem_smul_set, Set.mem_image]
      refine ⟨fun ⟨y, hy, hgy⟩ ↦ ⟨y, hy, ?_⟩, fun ⟨y, hy, hgy⟩ ↦ ⟨y, hy, ?_⟩⟩
      · ext v; exact congrFun hgy v
      · rw [← hgy]
    rw [himg]
    have hcont_map : Continuous (fun y : V → ℝ ↦ WithLp.toLp 2 (p • y)) :=
      (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun v ↦ continuous_const.mul (continuous_apply v))
    exact ((G.isCompact_pLaplacian p x.ofLp).image hcont_map).isClosed
  intro g hg
  by_contra hg_notMem
  obtain ⟨L, c, hL_lt, hc_lt⟩ :=
    geometric_hahn_banach_closed_point hconvS hclosedS hg_notMem
  let v : EuclideanSpace ℝ V := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ V)).symm L
  have hL_eq : ∀ z : EuclideanSpace ℝ V, L z = ⟪z, v⟫_ℝ := fun z ↦ by
    rw [real_inner_comm]
    change L z = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ V) v z
    rw [LinearIsometryEquiv.apply_symm_apply]
  obtain ⟨ε, σ, hε_pos, hσ_x, hσ_t⟩ := exists_antitone_perturbation x.ofLp v.ofLp
  let yσ : V → ℝ := ∑ e ∈ G.edges,
    (if p = 1 then G.edgeScale e else G.edgeScale e * (G.edgeLovasz e x.ofLp) ^ (p - 1)) •
      greedyVec (G.edgeCut e) σ
  have hyσ : yσ ∈ G.pLaplacian p x.ofLp := by
    refine ⟨fun e ↦ greedyVec (G.edgeCut e) σ, fun e _ ↦ ?_, rfl⟩
    rw [edgeSubdiff_def]
    exact greedyVec_mem_lovaszSubdiff (G.edgeCut_empty e) (G.isSubmodular_edgeCut e) hσ_x
  let wσ : EuclideanSpace ℝ V := WithLp.toLp 2 (p • yσ)
  have hwσ_mem : wσ ∈ S := ⟨yσ, hyσ, rfl⟩
  have hwσ_lt : ⟪wσ, v⟫_ℝ < ⟪g, v⟫_ℝ := by
    have h1 := hL_lt wσ hwσ_mem; rw [hL_eq] at h1 hc_lt; linarith
  have hfe_lin : ∀ e ∈ G.edges, ∀ t ∈ Set.Icc (0 : ℝ) ε,
      G.edgeLovasz e (x.ofLp + t • v.ofLp) =
        G.edgeLovasz e x.ofLp + t * ∑ u : V, v.ofLp u * greedyVec (G.edgeCut e) σ u := by
    intro e _ t ht
    rw [edgeLovasz_def, edgeLovasz_def, lovaszExtension_eq_sum_greedyVec _ (hσ_t t ht),
      lovaszExtension_eq_sum_greedyVec _ hσ_x]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hwσ_inner : ⟪wσ, v⟫_ℝ = ∑ e ∈ G.edges,
      p * (if p = 1 then G.edgeScale e else G.edgeScale e * (G.edgeLovasz e x.ofLp) ^ (p - 1)) *
        ∑ u : V, v.ofLp u * greedyVec (G.edgeCut e) σ u := by
    rw [PiLp.inner_apply]
    trans ∑ u : V, ∑ e ∈ G.edges,
        v.ofLp u * (p *
          (if p = 1 then G.edgeScale e else G.edgeScale e * (G.edgeLovasz e x.ofLp) ^ (p - 1)) *
            greedyVec (G.edgeCut e) σ u)
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [wσ, yσ, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        Finset.mul_sum, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun e _ ↦ by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
  have hslope_ge : ∀ t : ℝ, 0 < t →
      ⟪g, v⟫_ℝ ≤ (G.pDirichlet p (x.ofLp + t • v.ofLp) - G.pDirichlet p x.ofLp) / t := by
    intro t ht
    have hz : G.pDirichlet p x.ofLp + ⟪g, (x + t • v) - x⟫_ℝ ≤
        G.pDirichlet p (x + t • v).ofLp := hg (x + t • v)
    have hsub : x + t • v - x = t • v := add_sub_cancel_left x (t • v)
    rw [hsub, real_inner_smul_right] at hz
    have hofLp : (x + t • v).ofLp = x.ofLp + t • v.ofLp := rfl
    rw [hofLp] at hz
    exact (le_div_iff₀ ht).mpr (by linarith)
  by_cases hp1 : p = 1
  · subst hp1
    have hε_le := hslope_ge ε hε_pos
    have hnum : G.pDirichlet 1 (x.ofLp + ε • v.ofLp) - G.pDirichlet 1 x.ofLp =
        ε * ⟪wσ, v⟫_ℝ := by
      rw [pDirichlet_def, pDirichlet_def, ← Finset.sum_sub_distrib, hwσ_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [hfe_lin e he ε ⟨hε_pos.le, le_rfl⟩, Real.rpow_one, Real.rpow_one]
      simp only [↓reduceIte, one_mul]; ring
    rw [hnum, mul_div_cancel_left₀ _ hε_pos.ne'] at hε_le
    linarith
  · have hp_gt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
    have hp1_pos : 0 < p - 1 := sub_pos.mpr hp_gt
    have htend : Filter.Tendsto
        (fun t : ℝ ↦ (G.pDirichlet p (x.ofLp + t • v.ofLp) - G.pDirichlet p x.ofLp) / t)
        (𝓝[>] 0) (𝓝 ⟪wσ, v⟫_ℝ) := by
      have hterm_tend : ∀ e ∈ G.edges, Filter.Tendsto
          (fun t : ℝ ↦ G.edgeScale e *
            ((G.edgeLovasz e x.ofLp + t * ∑ u : V, v.ofLp u * greedyVec (G.edgeCut e) σ u) ^ p -
              G.edgeLovasz e x.ofLp ^ p) / t)
          (𝓝[>] 0)
          (𝓝 (p * (if p = 1 then G.edgeScale e
              else G.edgeScale e * (G.edgeLovasz e x.ofLp) ^ (p - 1)) *
            ∑ u : V, v.ofLp u * greedyVec (G.edgeCut e) σ u)) := by
        intro e he
        simp only [hp1, ↓reduceIte]
        exact tendsto_edge_pDirichlet_slope_of_one_lt hp_gt (G.edgeLovasz_nonneg e x.ofLp) hε_pos
          (hfe_lin e he ε ⟨hε_pos.le, le_rfl⟩ ▸ G.edgeLovasz_nonneg e (x.ofLp + ε • v.ofLp))
      rw [hwσ_inner]
      have hsum_tend := tendsto_finset_sum_real G.edges hterm_tend
      refine hsum_tend.congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hε_pos) fun t ht ↦ ?_)
      dsimp only
      rw [pDirichlet_def, pDirichlet_def, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [hfe_lin e he t ⟨ht.1.le, ht.2.le⟩, ← mul_sub]
    have hle := ge_of_tendsto htend
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ hslope_ge t ht)
    linarith

end OperatorAndEnergy

end SubmodularHypergraph

end
