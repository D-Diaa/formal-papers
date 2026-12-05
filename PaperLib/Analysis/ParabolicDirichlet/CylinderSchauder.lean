module

public import PaperLib.Analysis.ParabolicDirichlet.Defs
public import PaperLib.Analysis.ParabolicCauchyRegularity.SchauderEstimate
public import TauCeti.Analysis.PDE.Parabolic.Holder.Backward

import PaperLib.Analysis.ParabolicCauchyRegularity.TemporalCutoff
import PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicEstimate.Backward
import PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicEstimate.Localization
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.PDE.Parabolic.Holder.Localization

/-!
# Cylinder Drift Retractions, Cutoffs, and Schauder Bounds for Backward Penalized PDEs

This module develops cylinder coefficient retractions, explicit polynomial concentric cylinder
cutoffs, and uniform interior cylinder Schauder estimates for backward penalized parabolic
drift-diffusion equations `∂_t v + (1 / 2) Δ_x v + D_x v (b(t, x)) - V(t, x) v = 0`:

1. **Penalized backward PDE predicate and parabolic Hölder exponent**:
   `TauCeti.PDE.SolvesBackwardPenalizedAt` and `TauCeti.PDE.parabolicDriftExponent`.
2. **Global slab Hölder coefficients and cylinder drift retraction**:
   `TauCeti.PDE.exists_holderSpace_of_global_space_lip_time_holder` and
   `TauCeti.PDE.exists_global_drift_holderSpace_of_isParabolicDriftOn_cylinder`.
3. **Concentric polynomial cylinder cutoffs and uniform cylinder Schauder bound**:
   `TauCeti.PDE.exists_parabolic_cylinder_cutoff_rpow_bound` and
   `TauCeti.PDE.exists_cylinder_cutoff_parabolicC2Holder_bound`.

## Main declarations

* `TauCeti.PDE.SolvesBackwardPenalizedAt`, `TauCeti.PDE.solvesBackwardPenalizedAt_iff`,
  `TauCeti.PDE.solvesBackwardPenalizedAt_zero`, `TauCeti.PDE.parabolicDriftExponent`,
  `TauCeti.PDE.halfIdentityHolder`, `TauCeti.PDE.isUniformlyParabolic_halfIdentityHolder`.
* `TauCeti.PDE.exists_holderSpace_of_global_space_lip_time_holder`,
  `TauCeti.PDE.exists_global_drift_holderSpace_of_isParabolicDriftOn_cylinder`.
* `TauCeti.PDE.exists_parabolic_cylinder_cutoff_rpow_bound`,
  `TauCeti.PDE.exists_cylinder_cutoff_parabolicC2Holder_bound`.
-/

@[expose] public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open TauCeti TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open scoped BoundedContinuousFunction ContDiff NNReal RealInnerProductSpace

namespace TauCeti.PDE

/-! ### 1. Penalized Backward PDE Predicate and Parabolic Drift Exponent -/

section PredicatesAndExponent

/-- Pointwise classical backward penalized drift-heat equation at `(t, x)`:
`∂_t v(t, x) + (1 / 2) Δ_x v(t, x) + fderiv ℝ (v t) x (b t x) - V t x * v t x = 0`. -/
def SolvesBackwardPenalizedAt {ι : Type*} [Fintype ι]
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (V v : ℝ → EuclideanSpace ℝ ι → ℝ) (t : ℝ) (x : EuclideanSpace ℝ ι) : Prop :=
  ∃ v_t : ℝ, HasDerivAt (fun s ↦ v s x) v_t t ∧ ContDiffAt ℝ 2 (v t) x ∧
    v_t + (1 / 2 : ℝ) * Δ (v t) x + fderiv ℝ (v t) x (b t x) - V t x * v t x = 0

/-- Simp characterization of `SolvesBackwardPenalizedAt`. -/
@[simp]
theorem solvesBackwardPenalizedAt_iff {ι : Type*} [Fintype ι]
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V v : ℝ → EuclideanSpace ℝ ι → ℝ} {t : ℝ} {x : EuclideanSpace ℝ ι} :
    SolvesBackwardPenalizedAt b V v t x ↔
      ∃ v_t : ℝ, HasDerivAt (fun s ↦ v s x) v_t t ∧ ContDiffAt ℝ 2 (v t) x ∧
        v_t + (1 / 2 : ℝ) * Δ (v t) x + fderiv ℝ (v t) x (b t x) - V t x * v t x = 0 :=
  Iff.rfl

/-- At zero potential `V = 0`, `SolvesBackwardPenalizedAt` coincides with
`SolvesBackwardDriftHeatAt`. -/
theorem solvesBackwardPenalizedAt_zero {ι : Type*} [Fintype ι]
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {v : ℝ → EuclideanSpace ℝ ι → ℝ} {t : ℝ} {x : EuclideanSpace ℝ ι} :
    SolvesBackwardPenalizedAt b 0 v t x ↔ SolvesBackwardDriftHeatAt b v t x := by
  simp only [solvesBackwardPenalizedAt_iff, solvesBackwardDriftHeatAt_iff, Pi.zero_apply,
    zero_mul, sub_zero]

/-- Congruence of `SolvesBackwardPenalizedAt` under pointwise agreement of `b` and `V`. -/
theorem SolvesBackwardPenalizedAt.congr_coeffs {ι : Type*} [Fintype ι]
    {b₁ b₂ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {V₁ V₂ v : ℝ → EuclideanSpace ℝ ι → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ ι} (hv : SolvesBackwardPenalizedAt b₁ V₁ v t x)
    (hb : b₁ t x = b₂ t x) (hV : V₁ t x = V₂ t x) : SolvesBackwardPenalizedAt b₂ V₂ v t x := by
  obtain ⟨v_t, hdt, hcd, hpde⟩ := hv
  exact ⟨v_t, hdt, hcd, by rwa [← hb, ← hV]⟩

/-- Parabolic Hölder exponent `min (max α 0) (1 / 2) / 2 ∈ [0, 1 / 4]` associated to `α : ℝ`. -/
def parabolicDriftExponent (α : ℝ) : ℝ≥0 := ⟨min (max α 0) (1 / 2) / 2, by positivity⟩

/-- Coercion of `parabolicDriftExponent α` to `ℝ`. -/
@[simp]
theorem coe_parabolicDriftExponent (α : ℝ) :
    (parabolicDriftExponent α : ℝ) = min (max α 0) (1 / 2) / 2 := rfl

/-- Strict positivity of `parabolicDriftExponent α` when `0 < α`. -/
theorem parabolicDriftExponent_pos {α : ℝ} (hα : 0 < α) : 0 < parabolicDriftExponent α := by
  rw [← NNReal.coe_pos, coe_parabolicDriftExponent]
  have h1 : (0 : ℝ) < max α 0 := lt_max_of_lt_left hα
  have h2 : (0 : ℝ) < min (max α 0) (1 / 2) := lt_min h1 (by norm_num)
  linarith

/-- `parabolicDriftExponent α` is strictly less than `1` for every `α : ℝ`. -/
theorem parabolicDriftExponent_lt_one (α : ℝ) : parabolicDriftExponent α < 1 := by
  rw [← NNReal.coe_lt_coe, coe_parabolicDriftExponent, NNReal.coe_one]
  linarith [min_le_right (max α 0) (1 / 2 : ℝ)]

/-- Upper bound `(parabolicDriftExponent α : ℝ) ≤ 1 / 4`. -/
theorem coe_parabolicDriftExponent_le_quarter (α : ℝ) :
    (parabolicDriftExponent α : ℝ) ≤ 1 / 4 := by
  rw [coe_parabolicDriftExponent]
  linarith [min_le_right (max α 0) (1 / 2 : ℝ)]

/-- Upper bound `(parabolicDriftExponent α : ℝ) ≤ α` for `0 ≤ α`. -/
theorem coe_parabolicDriftExponent_le {α : ℝ} (hα : 0 ≤ α) :
    (parabolicDriftExponent α : ℝ) ≤ α := by
  rw [coe_parabolicDriftExponent, max_eq_left hα]
  linarith [min_le_left α (1 / 2), le_min hα (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Constant half-identity principal diffusion matrix `(1 / 2) δ_{ij}` in `HolderSpace γ`. -/
def halfIdentityHolder {ι : Type*} [Fintype ι] [DecidableEq ι] (γ : ℝ≥0) (a b : ℝ)
    (i j : ι) : HolderSpace γ (slab (E := EuclideanSpace ℝ ι) a b) ℝ :=
  (1 / 2 : ℝ) • HolderSpace.const ((1 : Matrix ι ι ℝ) i j)

/-- Pointwise evaluation of `halfIdentityHolder`. -/
@[simp]
theorem halfIdentityHolder_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (γ : ℝ≥0) (a b : ℝ)
    (i j : ι) (p : slab (E := EuclideanSpace ℝ ι) a b) :
    halfIdentityHolder γ a b i j p = (1 / 2 : ℝ) * (1 : Matrix ι ι ℝ) i j := by
  simp [halfIdentityHolder]

/-- `halfIdentityHolder` is uniformly parabolic with lower and upper constants `(1 / 2, 1 / 2)`. -/
theorem isUniformlyParabolic_halfIdentityHolder {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : ℝ≥0) (a b : ℝ) :
    IsUniformlyParabolic (halfIdentityHolder (ι := ι) γ a b) (1 / 2) (1 / 2) := by
  unfold halfIdentityHolder
  simpa only [mul_one] using (isUniformlyParabolic_one (α := γ) (ι := ι) (t₀ := a) (t₁ := b)).smul
    (by norm_num : (0 : ℝ) < 1 / 2)

/-- Norm bound `‖halfIdentityHolder γ a b i j‖ ≤ 1 / 2`. -/
theorem norm_halfIdentityHolder_le {ι : Type*} [Fintype ι] [DecidableEq ι] (γ : ℝ≥0) (a b : ℝ)
    (i j : ι) : ‖halfIdentityHolder γ a b i j‖ ≤ 1 / 2 := by
  rw [halfIdentityHolder, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h1 : ‖HolderSpace.const (α := γ) (X := slab (E := EuclideanSpace ℝ ι) a b)
      ((1 : Matrix ι ι ℝ) i j)‖ ≤ 1 := by
    refine (HolderSpace.norm_const_le _).trans ?_
    by_cases hij : i = j
    · simp [Matrix.one_apply, hij]
    · simp [hij]
  linarith

end PredicatesAndExponent

/-! ### 2. Global Slab Hölder Coefficients and Cylinder Drift Retraction -/

section CoeffLiftsAndRetraction

private lemma rpow_le_rpow_of_le_one {d p q : ℝ} (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1)
    (hp : 0 < p) (hpq : p ≤ q) : d ^ q ≤ d ^ p := by
  rcases hd₀.eq_or_lt with rfl | hd_pos
  · rw [Real.zero_rpow (hp.trans_le hpq).ne', Real.zero_rpow hp.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hd_pos hd₁ hpq

/-- Any globally bounded scalar function `f : ℝ → E → ℝ` that is spatially `L_f`-Lipschitz and
temporally `(α, L_f)`-Hölder (`0 < α ≤ 1`) defines an element of
`HolderSpace (parabolicDriftExponent α) (slab a b) ℝ` of norm at most `3 * M_f + 2 * L_f`. -/
theorem exists_holderSpace_of_global_space_lip_time_holder
    {E : Type*} [NormedAddCommGroup E] {a b α M_f L_f : ℝ}
    (hα₀ : 0 < α) (hM : 0 ≤ M_f) (hL : 0 ≤ L_f) {f : ℝ → E → ℝ}
    (hf_bdd : ∀ t x, |f t x| ≤ M_f)
    (hf_sp : ∀ t x y, |f t x - f t y| ≤ L_f * ‖x - y‖)
    (hf_tm : ∀ t s x, |f t x - f s x| ≤ L_f * |t - s| ^ α) :
    ∃ F : HolderSpace (parabolicDriftExponent α) (slab (E := E) a b) ℝ,
      (∀ p : slab (E := E) a b, F p = f p.1.time p.1.space) ∧ ‖F‖ ≤ 3 * M_f + 2 * L_f := by
  set γ : ℝ≥0 := parabolicDriftExponent α
  have hγ_pos : 0 < (γ : ℝ) := by exact_mod_cast parabolicDriftExponent_pos hα₀
  have hγ_le1 : (γ : ℝ) ≤ 1 := (coe_parabolicDriftExponent_le_quarter α).trans (by norm_num)
  have hγ_le_2α : (γ : ℝ) ≤ 2 * α := by linarith [coe_parabolicDriftExponent_le hα₀.le]
  set K : ℝ := 2 * M_f + 2 * L_f
  have hK_nn : 0 ≤ K := by positivity
  have hH : HolderWith (Real.toNNReal K) γ
      (fun p : slab (E := E) a b ↦ f p.1.time p.1.space) := by
    rw [← holderOnWith_univ]
    refine HolderOnWith.of_dist_le fun p _ q _ ↦ ?_
    rw [Real.coe_toNNReal _ hK_nn, Real.dist_eq]
    rcases le_or_gt (dist p q) 1 with hd | hd
    · have hdx : ‖p.1.space - q.1.space‖ ≤ dist p q := by
        rw [← dist_eq_norm, Subtype.dist_eq]
        exact dist_space_le p.1 q.1
      have hdx_pow : ‖p.1.space - q.1.space‖ ≤ dist p q ^ (γ : ℝ) :=
        hdx.trans (by
          simpa only [Real.rpow_one] using rpow_le_rpow_of_le_one dist_nonneg hd hγ_pos hγ_le1)
      have hdt_sqrt : √|p.1.time - q.1.time| ≤ dist p q := by
        rw [Subtype.dist_eq]
        exact sqrt_abs_time_sub_le_dist p.1 q.1
      have hdt_pow : |p.1.time - q.1.time| ^ α ≤ dist p q ^ (γ : ℝ) := by
        have habs_eq : |p.1.time - q.1.time| = √|p.1.time - q.1.time| ^ (2 : ℝ) := by
          rw [Real.rpow_two, Real.sq_sqrt (abs_nonneg _)]
        rw [habs_eq, ← Real.rpow_mul (Real.sqrt_nonneg _)]
        exact (Real.rpow_le_rpow (Real.sqrt_nonneg _) hdt_sqrt (by positivity)).trans
          (rpow_le_rpow_of_le_one dist_nonneg hd hγ_pos hγ_le_2α)
      calc |f p.1.time p.1.space - f q.1.time q.1.space|
          ≤ |f p.1.time p.1.space - f p.1.time q.1.space| +
              |f p.1.time q.1.space - f q.1.time q.1.space| := abs_sub_le _ _ _
        _ ≤ L_f * ‖p.1.space - q.1.space‖ + L_f * |p.1.time - q.1.time| ^ α :=
            add_le_add (hf_sp _ _ _) (hf_tm _ _ _)
        _ ≤ L_f * dist p q ^ (γ : ℝ) + L_f * dist p q ^ (γ : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left hdx_pow hL) (mul_le_mul_of_nonneg_left hdt_pow hL)
        _ = (2 * L_f) * dist p q ^ (γ : ℝ) := by ring
        _ ≤ K * dist p q ^ (γ : ℝ) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
    · have h1_le : (1 : ℝ) ≤ dist p q ^ (γ : ℝ) := Real.one_le_rpow hd.le γ.coe_nonneg
      calc |f p.1.time p.1.space - f q.1.time q.1.space|
          ≤ |f p.1.time p.1.space| + |f q.1.time q.1.space| := abs_sub _ _
        _ ≤ M_f + M_f := add_le_add (hf_bdd _ _) (hf_bdd _ _)
        _ ≤ (2 * M_f) * dist p q ^ (γ : ℝ) := by nlinarith
        _ ≤ K * dist p q ^ (γ : ℝ) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hcont := hH.continuous (parabolicDriftExponent_pos hα₀)
  let bcf : slab (E := E) a b →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ hcont M_f
      (fun p ↦ by simpa only [Real.norm_eq_abs] using hf_bdd _ _)
  have hH_bcf : HolderWith (Real.toNNReal K) γ (bcf : slab (E := E) a b → ℝ) := hH
  let F : HolderSpace γ (slab (E := E) a b) ℝ :=
    HolderSpace.ofBoundedContinuousFunction bcf hH_bcf.memHolder
  refine ⟨F, fun p ↦ by simp [F, bcf], ?_⟩
  rw [HolderSpace.norm_def, HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
  have hsup : ‖bcf‖ ≤ M_f := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hcont hM _
  have hsemi : (nnHolderNorm γ (bcf : slab (E := E) a b → ℝ) : ℝ) ≤ K :=
    (NNReal.coe_le_coe.2 hH_bcf.nnholderNorm_le).trans_eq (Real.coe_toNNReal K hK_nn)
  linarith

private def ballRetract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) (z : E) : E :=
  if ‖z‖ ≤ r then z else (r / ‖z‖) • z

private lemma norm_ballRetract_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (z : E) : ‖ballRetract r z‖ ≤ r := by
  dsimp only [ballRetract]
  split_ifs with hz
  · exact hz
  · have hpos : 0 < ‖z‖ := hr.trans (not_le.mp hz)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hpos.le), div_mul_cancel₀ _ hpos.ne']

private lemma ballRetract_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} {z : E} (hz : ‖z‖ ≤ r) : ballRetract r z = z := by simp [ballRetract, hz]

private lemma norm_ballRetract_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (z w : E) : ‖ballRetract r z - ballRetract r w‖ ≤ 2 * ‖z - w‖ := by
  have h_out : ∀ {u v : E}, r < ‖u‖ → r < ‖v‖ →
      ‖(r / ‖u‖) • u - (r / ‖v‖) • v‖ ≤ 2 * ‖u - v‖ := fun {u v} hu hv ↦ by
    have hu0 : 0 < ‖u‖ := hr.trans hu
    have hv0 : 0 < ‖v‖ := hr.trans hv
    have h1 : ‖(r / ‖u‖) • (u - v)‖ ≤ ‖u - v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hu0.le)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hu0).2 hu.le)
    have h2 : ‖(r / ‖u‖ - r / ‖v‖) • v‖ ≤ ‖u - v‖ := by
      rw [norm_smul, Real.norm_eq_abs,
        show r / ‖u‖ - r / ‖v‖ = r * (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) by field_simp [hu0.ne', hv0.ne'],
        abs_div, abs_mul, abs_of_pos hr, abs_of_pos (mul_pos hu0 hv0),
        show r * |‖v‖ - ‖u‖| / (‖u‖ * ‖v‖) * ‖v‖ = (r / ‖u‖) * |‖v‖ - ‖u‖| by
          field_simp [hu0.ne', hv0.ne']]
      exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hu0).2 hu.le)).trans
        (abs_sub_comm ‖v‖ ‖u‖ ▸ abs_norm_sub_norm_le u v)
    have hd : (r / ‖u‖) • u - (r / ‖v‖) • v =
        (r / ‖u‖) • (u - v) + (r / ‖u‖ - r / ‖v‖) • v := by
      rw [smul_sub, sub_smul]
      abel
    rw [hd]
    exact (norm_add_le _ _).trans (by linarith)
  have h_in : ∀ {u v : E}, ‖u‖ ≤ r → r < ‖v‖ → ‖u - (r / ‖v‖) • v‖ ≤ 2 * ‖u - v‖ :=
    fun {u v} hu hv ↦ by
      have hv0 : 0 < ‖v‖ := hr.trans hv
      have hd : u - (r / ‖v‖) • v = (u - v) + ((‖v‖ - r) / ‖v‖) • v := by
        rw [show (‖v‖ - r) / ‖v‖ = 1 - r / ‖v‖ by field_simp [hv0.ne'], sub_smul, one_smul]
        abel
      have h2 : ‖((‖v‖ - r) / ‖v‖) • v‖ ≤ ‖u - v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.2 hv.le) hv0.le),
          div_mul_cancel₀ _ hv0.ne']
        linarith [norm_sub_rev v u ▸ norm_sub_norm_le v u]
      rw [hd]
      exact (norm_add_le _ _).trans (by linarith)
  dsimp only [ballRetract]
  by_cases hz : ‖z‖ ≤ r
  · by_cases hw : ‖w‖ ≤ r
    · simp only [hz, hw, ↓reduceIte]
      linarith [norm_nonneg (z - w)]
    · simp only [hz, hw, ↓reduceIte]
      exact h_in hz (not_le.mp hw)
  · by_cases hw : ‖w‖ ≤ r
    · simp only [hz, hw, ↓reduceIte]
      rw [norm_sub_rev, norm_sub_rev z w]
      exact h_in hw (not_le.mp hz)
    · simp only [hz, hw, ↓reduceIte]
      exact h_out (not_le.mp hz) (not_le.mp hw)

private lemma abs_projIcc_sub_le {a b : ℝ} (hab : a ≤ b) (t s : ℝ) :
    |(projIcc a b hab t : ℝ) - (projIcc a b hab s : ℝ)| ≤ |t - s| := by
  simpa only [Real.dist_eq, Subtype.dist_eq, NNReal.coe_one, one_mul] using
    (LipschitzWith.projIcc hab).dist_le_mul t s

/-- Given `hb : IsParabolicDriftOn Q α M L b` and a closed space-time cylinder
`Icc (t₀ - r₀) (t₀ + r₀) ×ˢ closedBall x₀ r₀ ⊆ Q` (`0 < r₀`), retracting space-time onto that
cylinder yields global `HolderSpace (parabolicDriftExponent α)` drift coordinates on `slab a t₁`
bounded in norm by `3 * M + 4 * L` and agreeing with `b` throughout the cylinder. -/
theorem exists_global_drift_holderSpace_of_isParabolicDriftOn_cylinder
    {ι : Type*} [Fintype ι] {Q : Set (ℝ × EuclideanSpace ℝ ι)}
    {α M L a t₁ t₀ r₀ : ℝ} {x₀ : EuclideanSpace ℝ ι}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) (hr₀ : 0 < r₀)
    (hcyl : Icc (t₀ - r₀) (t₀ + r₀) ×ˢ Metric.closedBall x₀ r₀ ⊆ Q) :
    ∃ b_loc : ι → HolderSpace (parabolicDriftExponent α) (slab (E := EuclideanSpace ℝ ι) a t₁) ℝ,
      (∀ i, ‖b_loc i‖ ≤ 3 * M + 4 * L) ∧
      ∀ p : slab (E := EuclideanSpace ℝ ι) a t₁,
        p.1.time ∈ Icc (t₀ - r₀) (t₀ + r₀) → p.1.space ∈ Metric.closedBall x₀ r₀ →
        ∀ i, b_loc i p = b p.1.time p.1.space i := by
  obtain ⟨hα₀, _, hM, hL, hb_norm, hb_sp, hb_tm⟩ := hb
  have hle_t : t₀ - r₀ ≤ t₀ + r₀ := by linarith
  let tRet : ℝ → ℝ := fun t ↦ (projIcc (t₀ - r₀) (t₀ + r₀) hle_t t : ℝ)
  let xRet : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun x ↦ x₀ + ballRetract r₀ (x - x₀)
  have hmem_Q : ∀ t x, (tRet t, xRet x) ∈ Q := fun t x ↦ by
    refine hcyl ⟨(projIcc (t₀ - r₀) (t₀ + r₀) hle_t t).2, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact norm_ballRetract_le hr₀ (x - x₀)
  have hcoord : ∀ i : ι, ∃ bi : HolderSpace (parabolicDriftExponent α)
        (slab (E := EuclideanSpace ℝ ι) a t₁) ℝ,
      (∀ p : slab (E := EuclideanSpace ℝ ι) a t₁, bi p = b (tRet p.1.time) (xRet p.1.space) i) ∧
      ‖bi‖ ≤ 3 * M + 2 * (2 * L) := fun i ↦ by
    refine exists_holderSpace_of_global_space_lip_time_holder hα₀ hM (by positivity)
      (f := fun t x ↦ b (tRet t) (xRet x) i)
      (fun t x ↦ (PiLp.norm_apply_le (b (tRet t) (xRet x)) i).trans (hb_norm (hmem_Q t x)))
      (fun t x y ↦ ?_) (fun t s x ↦ ?_)
    · calc |b (tRet t) (xRet x) i - b (tRet t) (xRet y) i|
          ≤ ‖b (tRet t) (xRet x) - b (tRet t) (xRet y)‖ :=
            PiLp.norm_apply_le (b (tRet t) (xRet x) - b (tRet t) (xRet y)) i
        _ ≤ L * ‖xRet x - xRet y‖ := hb_sp (hmem_Q t x) (hmem_Q t y)
        _ = L * ‖ballRetract r₀ (x - x₀) - ballRetract r₀ (y - x₀)‖ := by
            congr 2
            dsimp only [xRet]
            abel
        _ ≤ L * (2 * ‖(x - x₀) - (y - x₀)‖) :=
            mul_le_mul_of_nonneg_left (norm_ballRetract_sub_le hr₀ _ _) hL
        _ = (2 * L) * ‖x - y‖ := by
            rw [sub_sub_sub_cancel_right]
            ring
    · calc |b (tRet t) (xRet x) i - b (tRet s) (xRet x) i|
          ≤ ‖b (tRet t) (xRet x) - b (tRet s) (xRet x)‖ :=
            PiLp.norm_apply_le (b (tRet t) (xRet x) - b (tRet s) (xRet x)) i
        _ ≤ L * |tRet t - tRet s| ^ α := hb_tm (hmem_Q t x) (hmem_Q s x)
        _ ≤ L * |t - s| ^ α := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg _) (abs_projIcc_sub_le hle_t t s) hα₀.le) hL
        _ ≤ (2 * L) * |t - s| ^ α := by nlinarith [Real.rpow_nonneg (abs_nonneg (t - s)) α]
  choose b_loc hb_apply hb_le using hcoord
  refine ⟨b_loc, fun i ↦ (hb_le i).trans_eq (by ring), fun p ht hx i ↦ ?_⟩
  rw [hb_apply i p]
  have ht_eq : tRet p.1.time = p.1.time := by
    dsimp only [tRet]
    rw [projIcc_of_mem hle_t ht]
  have hx_eq : xRet p.1.space = p.1.space := by
    dsimp only [xRet]
    rw [ballRetract_eq_self (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx),
      add_sub_cancel]
  rw [ht_eq, hx_eq]

end CoeffLiftsAndRetraction

/-! ### 3. Concentric Cylinder Cutoffs and Uniform Schauder Bound -/

section CylinderCutoffSchauder

private def quinticRamp (z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else if z < 1 then 10 * z ^ 3 - 15 * z ^ 4 + 6 * z ^ 5 else 1

private def quinticRampDeriv (z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else if z < 1 then 30 * z ^ 2 * (1 - z) ^ 2 else 0

private def quinticRampDeriv2 (z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else if z < 1 then 60 * z * (1 - z) * (1 - 2 * z) else 0

private lemma quinticRamp_of_nonpos {z : ℝ} (hz : z ≤ 0) : quinticRamp z = 0 := ite_eq_left hz

private lemma quinticRamp_of_one_le {z : ℝ} (hz : 1 ≤ z) : quinticRamp z = 1 := by
  simp only [quinticRamp, not_le.2 (zero_lt_one.trans_le hz), ↓reduceIte, not_lt.2 hz]

private lemma quinticRamp_of_mem_Icc {z : ℝ} (hz : z ∈ Icc 0 1) :
    quinticRamp z = 10 * z ^ 3 - 15 * z ^ 4 + 6 * z ^ 5 := by
  simp only [quinticRamp]
  split_ifs with h₀ h₁
  · rw [le_antisymm h₀ hz.1]
    ring
  · rfl
  · rw [le_antisymm hz.2 (not_lt.1 h₁)]
    ring

private lemma quinticRampDeriv_of_nonpos {z : ℝ} (hz : z ≤ 0) : quinticRampDeriv z = 0 :=
  ite_eq_left hz

private lemma quinticRampDeriv_of_one_le {z : ℝ} (hz : 1 ≤ z) : quinticRampDeriv z = 0 := by
  simp only [quinticRampDeriv, not_le.2 (zero_lt_one.trans_le hz), ↓reduceIte, not_lt.2 hz]

private lemma quinticRampDeriv_of_mem_Icc {z : ℝ} (hz : z ∈ Icc 0 1) :
    quinticRampDeriv z = 30 * z ^ 2 * (1 - z) ^ 2 := by
  simp only [quinticRampDeriv]
  split_ifs with h₀ h₁
  · rw [le_antisymm h₀ hz.1]
    ring
  · rfl
  · rw [le_antisymm hz.2 (not_lt.1 h₁)]
    ring

private lemma quinticRampDeriv2_of_nonpos {z : ℝ} (hz : z ≤ 0) : quinticRampDeriv2 z = 0 :=
  ite_eq_left hz

private lemma quinticRampDeriv2_of_one_le {z : ℝ} (hz : 1 ≤ z) : quinticRampDeriv2 z = 0 := by
  simp only [quinticRampDeriv2, not_le.2 (zero_lt_one.trans_le hz), ↓reduceIte, not_lt.2 hz]

private lemma quinticRampDeriv2_of_mem_Icc {z : ℝ} (hz : z ∈ Icc 0 1) :
    quinticRampDeriv2 z = 60 * z * (1 - z) * (1 - 2 * z) := by
  simp only [quinticRampDeriv2]
  split_ifs with h₀ h₁
  · rw [le_antisymm h₀ hz.1]
    ring
  · rfl
  · rw [le_antisymm hz.2 (not_lt.1 h₁)]
    ring

private lemma quinticRamp_mem_Icc (z : ℝ) : quinticRamp z ∈ Icc 0 1 := by
  rcases le_total z 0 with hz₀ | hz₀
  · rw [quinticRamp_of_nonpos hz₀]
    exact ⟨le_rfl, zero_le_one⟩
  · rcases le_total z 1 with hz₁ | hz₁
    · rw [quinticRamp_of_mem_Icc ⟨hz₀, hz₁⟩]
      have h1 : 0 ≤ z ^ 3 * (6 * (z - 5 / 4) ^ 2 + 5 / 8) :=
        mul_nonneg (pow_nonneg hz₀ 3) (by positivity)
      have h2 : 0 ≤ (1 - z) ^ 3 * (1 + 3 * z + 6 * z ^ 2) :=
        mul_nonneg (pow_nonneg (sub_nonneg.2 hz₁) 3) (by positivity)
      exact ⟨by linarith [show 10 * z ^ 3 - 15 * z ^ 4 + 6 * z ^ 5 =
        z ^ 3 * (6 * (z - 5 / 4) ^ 2 + 5 / 8) by ring],
        by linarith [show 1 - (10 * z ^ 3 - 15 * z ^ 4 + 6 * z ^ 5) =
          (1 - z) ^ 3 * (1 + 3 * z + 6 * z ^ 2) by ring]⟩
    · rw [quinticRamp_of_one_le hz₁]
      exact ⟨zero_le_one, le_rfl⟩

private lemma quinticRampDeriv_mem_Icc (z : ℝ) : quinticRampDeriv z ∈ Icc 0 2 := by
  rcases le_total z 0 with hz₀ | hz₀
  · rw [quinticRampDeriv_of_nonpos hz₀]
    exact ⟨le_rfl, zero_le_two⟩
  · rcases le_total z 1 with hz₁ | hz₁
    · rw [quinticRampDeriv_of_mem_Icc ⟨hz₀, hz₁⟩]
      have hsq : (z * (1 - z)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hz₀ (sub_nonneg.2 hz₁))
          (by nlinarith [sq_nonneg (z - 1 / 2)]) 2
      exact ⟨by positivity, by linarith [show 30 * z ^ 2 * (1 - z) ^ 2 =
        30 * (z * (1 - z)) ^ 2 by ring]⟩
    · rw [quinticRampDeriv_of_one_le hz₁]
      exact ⟨le_rfl, zero_le_two⟩

private lemma abs_quinticRampDeriv2_le (z : ℝ) : |quinticRampDeriv2 z| ≤ 15 := by
  rcases le_total z 0 with hz₀ | hz₀
  · rw [quinticRampDeriv2_of_nonpos hz₀, abs_zero]
    norm_num
  · rcases le_total z 1 with hz₁ | hz₁
    · rw [quinticRampDeriv2_of_mem_Icc ⟨hz₀, hz₁⟩]
      have hzz_le : z * (1 - z) ≤ 1 / 4 := by nlinarith [sq_nonneg (z - 1 / 2)]
      have h12 : |1 - 2 * z| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      rw [show 60 * z * (1 - z) * (1 - 2 * z) = (60 * (z * (1 - z))) * (1 - 2 * z) by ring,
        abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (mul_nonneg hz₀ (sub_nonneg.2 hz₁)))]
      nlinarith [abs_nonneg (1 - 2 * z)]
    · rw [quinticRampDeriv2_of_one_le hz₁, abs_zero]
      norm_num

private lemma hasDerivAt_piecewise_Icc {f g : ℝ → ℝ}
    (h_le0 : ∀ x ≤ (0 : ℝ), f x = 0 ∧ g x = 0)
    (h_ge1 : ∀ x, 1 ≤ x → f x = f 1 ∧ g x = 0)
    (h_mid : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (g x) (Icc 0 1) x)
    (z : ℝ) : HasDerivAt f (g z) z := by
  have h_Iic : ∀ x ≤ (0 : ℝ), HasDerivWithinAt f (g x) (Iic 0) x := fun x hx ↦ by
    rw [(h_le0 x hx).2]
    exact (hasDerivWithinAt_const x (Iic 0) (0 : ℝ)).congr_of_mem
      (fun y hy ↦ (h_le0 y hy).1) hx
  have h_Ici : ∀ x, 1 ≤ x → HasDerivWithinAt f (g x) (Ici 1) x := fun x hx ↦ by
    rw [(h_ge1 x hx).2]
    exact (hasDerivWithinAt_const x (Ici 1) (f 1)).congr_of_mem
      (fun y hy ↦ (h_ge1 y hy).1) hx
  rcases lt_trichotomy z 0 with hz₀ | rfl | hz₀
  · exact (h_Iic z hz₀.le).hasDerivAt (Iic_mem_nhds hz₀)
  · refine ((h_Iic 0 le_rfl).union (h_mid 0 ⟨le_rfl, zero_le_one⟩)).hasDerivAt ?_
    exact Filter.mem_of_superset (Iic_mem_nhds zero_lt_one) fun y hy ↦
      (le_total y 0).imp id fun hy₀ ↦ ⟨hy₀, hy⟩
  · rcases lt_trichotomy z 1 with hz₁ | rfl | hz₁
    · exact (h_mid z ⟨hz₀.le, hz₁.le⟩).hasDerivAt (Icc_mem_nhds hz₀ hz₁)
    · refine ((h_mid 1 ⟨zero_le_one, le_rfl⟩).union (h_Ici 1 le_rfl)).hasDerivAt ?_
      exact Filter.mem_of_superset (Ici_mem_nhds zero_lt_one) fun y hy ↦
        (le_total y 1).imp (fun hy₁ ↦ ⟨hy, hy₁⟩) id
    · exact (h_Ici z hz₁.le).hasDerivAt (Ici_mem_nhds hz₁)

private lemma hasDerivAt_quinticRamp (z : ℝ) :
    HasDerivAt quinticRamp (quinticRampDeriv z) z := by
  refine hasDerivAt_piecewise_Icc
    (fun x hx ↦ ⟨quinticRamp_of_nonpos hx, quinticRampDeriv_of_nonpos hx⟩)
    (fun x hx ↦ ⟨by rw [quinticRamp_of_one_le hx, quinticRamp_of_one_le le_rfl],
      quinticRampDeriv_of_one_le hx⟩)
    (fun x hx ↦ ?_) z
  rw [quinticRampDeriv_of_mem_Icc hx]
  have hpoly : HasDerivAt (fun y : ℝ ↦ 10 * y ^ 3 - 15 * y ^ 4 + 6 * y ^ 5)
      (30 * x ^ 2 * (1 - x) ^ 2) x := by
    convert ((((hasDerivAt_pow 3 x).const_mul 10).sub ((hasDerivAt_pow 4 x).const_mul 15)).add
      ((hasDerivAt_pow 5 x).const_mul 6)) using 1
    ring
  exact hpoly.hasDerivWithinAt.congr_of_mem (fun y hy ↦ quinticRamp_of_mem_Icc hy) hx

private lemma hasDerivAt_quinticRampDeriv (z : ℝ) :
    HasDerivAt quinticRampDeriv (quinticRampDeriv2 z) z := by
  refine hasDerivAt_piecewise_Icc
    (fun x hx ↦ ⟨quinticRampDeriv_of_nonpos hx, quinticRampDeriv2_of_nonpos hx⟩)
    (fun x hx ↦ ⟨by rw [quinticRampDeriv_of_one_le hx, quinticRampDeriv_of_one_le le_rfl],
      quinticRampDeriv2_of_one_le hx⟩)
    (fun x hx ↦ ?_) z
  rw [quinticRampDeriv2_of_mem_Icc hx]
  have hpoly : HasDerivAt (fun y : ℝ ↦ 30 * y ^ 2 - 60 * y ^ 3 + 30 * y ^ 4)
      (60 * x * (1 - x) * (1 - 2 * x)) x := by
    convert ((((hasDerivAt_pow 2 x).const_mul 30).sub ((hasDerivAt_pow 3 x).const_mul 60)).add
      ((hasDerivAt_pow 4 x).const_mul 30)) using 1
    ring
  refine hpoly.hasDerivWithinAt.congr_of_mem (fun y hy ↦ ?_) hx
  rw [quinticRampDeriv_of_mem_Icc hy]
  ring

private lemma abs_quinticRampDeriv_sub_le (x y : ℝ) :
    |quinticRampDeriv x - quinticRampDeriv y| ≤ 15 * |x - y| := by
  have hlip : LipschitzWith 15 quinticRampDeriv := by
    refine lipschitzWith_of_nnNorm_deriv_le
      (fun z ↦ (hasDerivAt_quinticRampDeriv z).differentiableAt) fun z ↦ ?_
    rw [(hasDerivAt_quinticRampDeriv z).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    exact abs_quinticRampDeriv2_le z
  simpa only [Real.dist_eq, NNReal.coe_ofNat] using hlip.dist_le_mul x y

private lemma abs_quinticRampDeriv2_sub_le (x y : ℝ) :
    |quinticRampDeriv2 x - quinticRampDeriv2 y| ≤ 800 * |x - y| := by
  have heq : ∀ z : ℝ, quinticRampDeriv2 z = 60 * (projIcc 0 1 zero_le_one z : ℝ) *
      (1 - (projIcc 0 1 zero_le_one z : ℝ)) * (1 - 2 * (projIcc 0 1 zero_le_one z : ℝ)) :=
    fun z ↦ by
      rcases le_total z 0 with hz₀ | hz₀
      · rw [quinticRampDeriv2_of_nonpos hz₀, projIcc_of_le_left zero_le_one hz₀]
        norm_num
      · rcases le_total z 1 with hz₁ | hz₁
        · rw [quinticRampDeriv2_of_mem_Icc ⟨hz₀, hz₁⟩, projIcc_of_mem zero_le_one ⟨hz₀, hz₁⟩]
        · rw [quinticRampDeriv2_of_one_le hz₁, projIcc_of_right_le zero_le_one hz₁]
          norm_num
  rw [heq x, heq y]
  set u : ℝ := (projIcc 0 1 zero_le_one x : ℝ)
  set v : ℝ := (projIcc 0 1 zero_le_one y : ℝ)
  have hu : u ∈ Icc 0 1 := (projIcc 0 1 zero_le_one x).2
  have hv : v ∈ Icc 0 1 := (projIcc 0 1 zero_le_one y).2
  have hfactor : |60 - 180 * (u + v) + 120 * (u ^ 2 + u * v + v ^ 2)| ≤ 800 :=
    abs_le.2 ⟨by nlinarith [hu.1, hu.2, hv.1, hv.2, sq_nonneg u, sq_nonneg v, mul_nonneg hu.1 hv.1],
      by nlinarith [hu.1, hu.2, hv.1, hv.2]⟩
  rw [show 60 * u * (1 - u) * (1 - 2 * u) - 60 * v * (1 - v) * (1 - 2 * v) =
    (u - v) * (60 - 180 * (u + v) + 120 * (u ^ 2 + u * v + v ^ 2)) by ring, abs_mul]
  exact (mul_le_mul (abs_projIcc_sub_le zero_le_one x y) hfactor (abs_nonneg _)
    (abs_nonneg _)).trans_eq (mul_comm _ _)

private lemma inv_le_inv_pow_of_le_one {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    1 ≤ δ⁻¹ ∧ δ⁻¹ ≤ (δ⁻¹) ^ 2 ∧ (δ⁻¹) ^ 2 ≤ (δ⁻¹) ^ 3 := by
  have h1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ₀).2 hδ₁
  exact ⟨h1, by nlinarith, by nlinarith⟩

private lemma abs_time_sub_le_dist_rpow {E : Type*} [NormedAddCommGroup E] {γ : ℝ≥0}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) {a b : ℝ} {p q : slab (E := E) a b} (hd : dist p q ≤ 1) :
    |p.1.time - q.1.time| ≤ dist p q ^ (γ : ℝ) := by
  have hγ_pos : (0 : ℝ) < γ := by exact_mod_cast hγ₀
  have hγ_le1 : (γ : ℝ) ≤ 1 := by exact_mod_cast hγ₁
  have hsq_rt : √|p.1.time - q.1.time| ≤ dist p q :=
    (Subtype.dist_eq p q).symm ▸ sqrt_abs_time_sub_le_dist p.1 q.1
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_rt 2
  rw [Real.sq_sqrt (abs_nonneg _)] at hsq
  have ht_le_d : |p.1.time - q.1.time| ≤ dist p q :=
    hsq.trans (by nlinarith [dist_nonneg (x := p) (y := q)])
  exact ht_le_d.trans (by
    simpa only [Real.rpow_one] using rpow_le_rpow_of_le_one dist_nonneg hd hγ_pos hγ_le1)

private lemma exists_timeBallCutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ≥0} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) {a t₁ : ℝ} (hat₁ : a < t₁)
    (t₀ : ℝ) {R_mid δ : ℝ} (hR₁ : R_mid ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ χ_t : ParabolicC2HolderSpace γ E ℝ hat₁,
      ‖χ_t‖ ≤ 106 * (δ⁻¹) ^ 2 ∧
      (∀ p, χ_t p ∈ Icc 0 1) ∧
      (∀ p : slab (E := E) a t₁, (p.1.time - t₀) ^ 2 ≤ R_mid - δ → χ_t p = 1) ∧
      (∀ p : slab (E := E) a t₁, R_mid ≤ (p.1.time - t₀) ^ 2 → χ_t p = 0) := by
  let z_t : ℝ → ℝ := fun t ↦ δ⁻¹ * (R_mid - (t - t₀) ^ 2)
  let ut_fn : ℝ → ℝ := fun t ↦ (-2 * (t - t₀) * δ⁻¹) * hermiteRampDeriv (z_t t)
  obtain ⟨h1_δ, hδ_2, _⟩ := inv_le_inv_pow_of_le_one hδ₀ hδ₁
  have h1_δ2 : 1 ≤ (δ⁻¹) ^ 2 := h1_δ.trans hδ_2
  have hut_bdd : ∀ t, |ut_fn t| ≤ 3 * (δ⁻¹) ^ 2 := fun t ↦ by
    by_cases hz : z_t t ≤ 0
    · dsimp only [ut_fn]
      rw [hermiteRampDeriv_of_nonpos hz, mul_zero, abs_zero]
      positivity
    · have hpos : 0 < R_mid - (t - t₀) ^ 2 :=
        (mul_pos_iff_of_pos_left (inv_pos.2 hδ₀)).1 (not_le.mp hz)
      have habs_t : |t - t₀| ≤ 1 := by
        nlinarith [sq_abs (t - t₀), abs_nonneg (t - t₀)]
      have hhd := hermiteRampDeriv_mem_Icc (z_t t)
      have hprod_th : |t - t₀| * hermiteRampDeriv (z_t t) ≤ 3 / 2 :=
        by nlinarith [habs_t, hhd.1, hhd.2, abs_nonneg (t - t₀)]
      dsimp only [ut_fn]
      rw [show -2 * (t - t₀) * δ⁻¹ * hermiteRampDeriv (z_t t) =
        (-2 * δ⁻¹) * ((t - t₀) * hermiteRampDeriv (z_t t)) by ring,
        abs_mul, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num,
        abs_of_pos (inv_pos.2 hδ₀), abs_of_nonneg hhd.1]
      nlinarith [inv_pos.2 hδ₀]
  have hut_holder : HolderWith (Real.toNNReal (102 * (δ⁻¹) ^ 2)) γ
      (fun p : slab (E := E) a t₁ ↦ ut_fn p.1.time) := by
    rw [← holderOnWith_univ]
    refine HolderOnWith.of_dist_le fun p _ q _ ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
    rcases le_or_gt (dist p q) 1 with hd | hd
    · by_cases hboth : z_t p.1.time ≤ 0 ∧ z_t q.1.time ≤ 0
      · dsimp only [ut_fn]
        rw [hermiteRampDeriv_of_nonpos hboth.1, hermiteRampDeriv_of_nonpos hboth.2,
          mul_zero, mul_zero, sub_self, abs_zero]
        positivity
      · have hdt_le1 : |p.1.time - q.1.time| ≤ 1 :=
          (abs_time_sub_le_dist_rpow hγ₀ hγ₁ hd).trans
            (Real.rpow_le_one dist_nonneg hd γ.coe_nonneg)
        have hboth_2 : |p.1.time - t₀| ≤ 2 ∧ |q.1.time - t₀| ≤ 2 := by
          rcases not_and_or.1 hboth with hpz | hqz
          · have hp_pos := (mul_pos_iff_of_pos_left (inv_pos.2 hδ₀)).1 (not_le.mp hpz)
            have hp1 : |p.1.time - t₀| ≤ 1 :=
              by nlinarith [sq_abs (p.1.time - t₀), abs_nonneg (p.1.time - t₀)]
            rw [abs_sub_comm] at hdt_le1
            exact ⟨hp1.trans one_le_two, (abs_sub_le q.1.time p.1.time t₀).trans (by linarith)⟩
          · have hq_pos := (mul_pos_iff_of_pos_left (inv_pos.2 hδ₀)).1 (not_le.mp hqz)
            have hq1 : |q.1.time - t₀| ≤ 1 :=
              by nlinarith [sq_abs (q.1.time - t₀), abs_nonneg (q.1.time - t₀)]
            exact ⟨(abs_sub_le p.1.time q.1.time t₀).trans (by linarith), hq1.trans one_le_two⟩
        have hz_diff : |z_t p.1.time - z_t q.1.time| ≤ 4 * δ⁻¹ * |p.1.time - q.1.time| := by
          have hid : z_t p.1.time - z_t q.1.time =
              -(δ⁻¹ * ((p.1.time - t₀ + (q.1.time - t₀)) * (p.1.time - q.1.time))) := by
            dsimp only [z_t]
            ring
          have hsum4 : |p.1.time - t₀ + (q.1.time - t₀)| ≤ 4 :=
            (abs_add_le _ _).trans (by linarith [hboth_2.1, hboth_2.2])
          rw [hid, abs_neg, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hδ₀)]
          exact (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsum4 (abs_nonneg _)) (inv_nonneg.2 hδ₀.le)).trans_eq
            (by ring)
        have hhd_lip : |hermiteRampDeriv (z_t p.1.time) - hermiteRampDeriv (z_t q.1.time)| ≤
            24 * δ⁻¹ * |p.1.time - q.1.time| := by
          have hl : |hermiteRampDeriv (z_t p.1.time) - hermiteRampDeriv (z_t q.1.time)| ≤
              6 * |z_t p.1.time - z_t q.1.time| := by
            simpa only [Real.dist_eq, NNReal.coe_ofNat] using
              lipschitzWith_hermiteRampDeriv.dist_le_mul (z_t p.1.time) (z_t q.1.time)
          exact hl.trans ((mul_le_mul_of_nonneg_left hz_diff (by positivity)).trans_eq (by ring))
        have hsplit : ut_fn p.1.time - ut_fn q.1.time =
            (-2 * (p.1.time - q.1.time) * δ⁻¹) * hermiteRampDeriv (z_t p.1.time) +
              (-2 * (q.1.time - t₀) * δ⁻¹) *
                (hermiteRampDeriv (z_t p.1.time) - hermiteRampDeriv (z_t q.1.time)) := by
          dsimp only [ut_fn]
          ring
        have hp_hd := hermiteRampDeriv_mem_Icc (z_t p.1.time)
        have hterm1 : |(-2 * (p.1.time - q.1.time) * δ⁻¹) * hermiteRampDeriv (z_t p.1.time)| ≤
            3 * δ⁻¹ * |p.1.time - q.1.time| := by
          rw [show -2 * (p.1.time - q.1.time) * δ⁻¹ = (-2) * (δ⁻¹ * (p.1.time - q.1.time)) by ring,
            abs_mul, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num,
            abs_of_pos (inv_pos.2 hδ₀), abs_of_nonneg hp_hd.1]
          exact (mul_le_mul_of_nonneg_left hp_hd.2 (by positivity)).trans_eq (by ring)
        have hterm2 : |(-2 * (q.1.time - t₀) * δ⁻¹) *
            (hermiteRampDeriv (z_t p.1.time) - hermiteRampDeriv (z_t q.1.time))| ≤
            96 * (δ⁻¹) ^ 2 * |p.1.time - q.1.time| := by
          have hcoef : |-2 * (q.1.time - t₀) * δ⁻¹| ≤ 4 * δ⁻¹ := by
            rw [show -2 * (q.1.time - t₀) * δ⁻¹ = (-2) * ((q.1.time - t₀) * δ⁻¹) by ring,
              abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_of_pos (inv_pos.2 hδ₀)]
            nlinarith [hboth_2.2, inv_pos.2 hδ₀]
          rw [abs_mul]
          exact (mul_le_mul hcoef hhd_lip (abs_nonneg _) (by positivity)).trans_eq (by ring)
        have htot_t : |ut_fn p.1.time - ut_fn q.1.time| ≤
            102 * (δ⁻¹) ^ 2 * |p.1.time - q.1.time| := by
          rw [hsplit]
          refine (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans ?_)
          nlinarith [abs_nonneg (p.1.time - q.1.time)]
        exact htot_t.trans (mul_le_mul_of_nonneg_left
          (abs_time_sub_le_dist_rpow hγ₀ hγ₁ hd) (by positivity))
    · have h1_le : (1 : ℝ) ≤ dist p q ^ (γ : ℝ) := Real.one_le_rpow hd.le γ.coe_nonneg
      calc |ut_fn p.1.time - ut_fn q.1.time|
          ≤ |ut_fn p.1.time| + |ut_fn q.1.time| := abs_sub _ _
        _ ≤ 3 * (δ⁻¹) ^ 2 + 3 * (δ⁻¹) ^ 2 := add_le_add (hut_bdd _) (hut_bdd _)
        _ ≤ 102 * (δ⁻¹) ^ 2 * dist p q ^ (γ : ℝ) := by nlinarith [sq_nonneg δ⁻¹]
  let val_bcf : slab (E := E) a t₁ →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p : slab (E := E) a t₁ ↦ hermiteRamp (z_t p.1.time))
      (lipschitzWith_hermiteRamp.continuous.comp
        (continuous_const.mul (continuous_const.sub
          (((continuous_time.comp continuous_subtype_val).sub continuous_const).pow 2))))
      1 (fun p ↦ by
        have hm := hermiteRamp_mem_Icc (z_t p.1.time)
        rw [Real.norm_eq_abs, abs_of_nonneg hm.1]
        exact hm.2)
  let ut_bcf : slab (E := E) a t₁ →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p : slab (E := E) a t₁ ↦ ut_fn p.1.time)
      (hut_holder.continuous hγ₀)
      (3 * (δ⁻¹) ^ 2) (fun p ↦ by simpa only [Real.norm_eq_abs] using hut_bdd p.1.time)
  have hut_H_bcf : HolderWith (Real.toNNReal (102 * (δ⁻¹) ^ 2)) γ
      (ut_bcf : slab (E := E) a t₁ → ℝ) := hut_holder
  let ut_hol : HolderSpace γ (slab (E := E) a t₁) ℝ :=
    HolderSpace.ofBoundedContinuousFunction ut_bcf hut_H_bcf.memHolder
  let χ_t : ParabolicC2HolderSpace γ E ℝ hat₁ :=
    ParabolicC2HolderSpace.mk val_bcf 0 0 ut_hol
      (fun t x ↦ by
        simpa only [val_bcf, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
          FunLike.coe_zero, Pi.zero_apply, time_slabMk] using
          hasFDerivAt_const (hermiteRamp (z_t (t : ℝ))) x)
      (fun _ x ↦ by simpa using hasFDerivAt_const (0 : E →L[ℝ] ℝ) x)
      (fun x t ↦ by
        have hinner : HasDerivAt z_t (-2 * ((t : ℝ) - t₀) * δ⁻¹) (t : ℝ) := by
          have hsq : HasDerivAt (fun r : ℝ ↦ (r - t₀) ^ 2) (2 * ((t : ℝ) - t₀) ^ 1 * 1) (t : ℝ) :=
            ((hasDerivAt_id (t : ℝ)).sub_const t₀).pow 2
          convert ((hasDerivAt_const (t : ℝ) R_mid).sub hsq).const_mul δ⁻¹ using 1
          ring
        have hd : HasDerivAt (fun r : ℝ ↦ hermiteRamp (z_t r)) (ut_fn (t : ℝ)) (t : ℝ) :=
          ((hasDerivAt_hermiteRamp (z_t (t : ℝ))).comp (t : ℝ) hinner).congr_deriv (mul_comm _ _)
        simpa only [ut_hol, HolderSpace.ofBoundedContinuousFunction_apply, ut_bcf,
          BoundedContinuousFunction.coe_ofNormedAddCommGroup, time_slabMk] using
          hd.hasDerivWithinAt.congr_of_mem
            (fun r hr ↦ by simp [timeExtension_def, projIcc_of_mem hat₁.le hr, val_bcf]) t.2)
  have hχ_t_apply : ∀ p : slab (E := E) a t₁, χ_t p = hermiteRamp (z_t p.1.time) := fun p ↦ by
    dsimp only [χ_t]
    rw [mk_apply]
    rfl
  refine ⟨χ_t, ?_, fun p ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [ParabolicC2HolderSpace.norm_eq, valueL_mk, spatialFDerivL_mk, spatialSecondFDerivL_mk,
      timeDerivL_mk, norm_zero, norm_zero, add_zero, zero_add, HolderSpace.norm_def,
      HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
    have hv : ‖val_bcf‖ ≤ 1 :=
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one _
    have hut_sup : ‖ut_bcf‖ ≤ 3 * (δ⁻¹) ^ 2 :=
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _
    have hut_semi : (nnHolderNorm γ (ut_bcf : slab (E := E) a t₁ → ℝ) : ℝ) ≤ 102 * (δ⁻¹) ^ 2 :=
      (NNReal.coe_le_coe.2 hut_H_bcf.nnholderNorm_le).trans_eq
        (Real.coe_toNNReal _ (by positivity))
    linarith
  · rw [hχ_t_apply p]
    exact hermiteRamp_mem_Icc _
  · rw [hχ_t_apply p]
    refine hermiteRamp_of_one_le ?_
    dsimp only [z_t]
    rw [mul_comm, ← div_eq_mul_inv, one_le_div hδ₀]
    linarith
  · rw [hχ_t_apply p]
    exact hermiteRamp_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hδ₀.le) (by linarith))

private def innerBilinCLM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ

section SpaceCutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance

private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

private lemma norm_smulRight_clm_le (ℓ v : E →L[ℝ] ℝ) :
    ‖ℓ.smulRight v‖ ≤ ‖ℓ‖ * ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
    rw [ContinuousLinearMap.smulRight_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_right (ℓ.le_opNorm w) (norm_nonneg v)).trans_eq
      (mul_right_comm _ _ _)

private lemma innerBilinCLM_apply (v w : E) : innerBilinCLM E v w = ⟪v, w⟫ := rfl

private lemma norm_innerBilinCLM_apply_le (v : E) : ‖innerBilinCLM E v‖ ≤ ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun w ↦ by
    simpa only [innerBilinCLM_apply, Real.norm_eq_abs] using abs_real_inner_le_norm v w

private lemma norm_innerBilinCLM_le : ‖innerBilinCLM E‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
    simpa only [one_mul] using norm_innerBilinCLM_apply_le w

private lemma exists_spaceBallCutoff
    {γ : ℝ≥0} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) {a t₁ : ℝ} (hat₁ : a < t₁)
    (x₀ : E) {R_mid δ : ℝ} (hR₁ : R_mid ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ χ_x : ParabolicC2HolderSpace γ E ℝ hat₁,
      ‖χ_x‖ ≤ 53000 * (δ⁻¹) ^ 3 ∧
      (∀ p, χ_x p ∈ Icc 0 1) ∧
      (∀ p : slab (E := E) a t₁, ‖p.1.space - x₀‖ ^ 2 ≤ R_mid - δ → χ_x p = 1) ∧
      (∀ p : slab (E := E) a t₁, R_mid ≤ ‖p.1.space - x₀‖ ^ 2 → χ_x p = 0) := by
  have hγ_pos : (0 : ℝ) < γ := by exact_mod_cast hγ₀
  have hγ_le1 : (γ : ℝ) ≤ 1 := by exact_mod_cast hγ₁
  obtain ⟨h1_δ, hδ_2, hδ_3⟩ := inv_le_inv_pow_of_le_one hδ₀ hδ₁
  have h1_δ3 : 1 ≤ (δ⁻¹) ^ 3 := (h1_δ.trans hδ_2).trans hδ_3
  have hδ_1_3 : δ⁻¹ ≤ (δ⁻¹) ^ 3 := hδ_2.trans hδ_3
  let z_x : E → ℝ := fun x ↦ δ⁻¹ * (R_mid - ‖x - x₀‖ ^ 2)
  let L_x : E → (E →L[ℝ] ℝ) := fun x ↦ innerBilinCLM E (x - x₀)
  let φ_x : E → ℝ := fun x ↦ -2 * δ⁻¹ * quinticRampDeriv (z_x x)
  let ψ_x : E → ℝ := fun x ↦ 4 * (δ⁻¹) ^ 2 * quinticRampDeriv2 (z_x x)
  let ux_fn : E → (E →L[ℝ] ℝ) := fun x ↦ φ_x x • L_x x
  let uxx_fn : E → (E →L[ℝ] E →L[ℝ] ℝ) := fun x ↦
    φ_x x • innerBilinCLM E + (ψ_x x • L_x x).smulRight (L_x x)
  have hL_norm : ∀ x, ‖L_x x‖ ≤ ‖x - x₀‖ := fun x ↦ norm_innerBilinCLM_apply_le (x - x₀)
  have hφ_bdd : ∀ x, |φ_x x| ≤ 4 * δ⁻¹ := fun x ↦ by
    have hm := quinticRampDeriv_mem_Icc (z_x x)
    dsimp only [φ_x]
    rw [show -2 * δ⁻¹ * quinticRampDeriv (z_x x) =
      (-2) * (δ⁻¹ * quinticRampDeriv (z_x x)) by ring,
      abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num,
      abs_of_pos (inv_pos.2 hδ₀), abs_of_nonneg hm.1]
    nlinarith [hm.2, inv_pos.2 hδ₀]
  have hψ_bdd : ∀ x, |ψ_x x| ≤ 60 * (δ⁻¹) ^ 2 := fun x ↦ by
    have hm := abs_quinticRampDeriv2_le (z_x x)
    dsimp only [ψ_x]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * (δ⁻¹) ^ 2)]
    nlinarith [sq_nonneg δ⁻¹]
  have hux_bdd : ∀ x, ‖ux_fn x‖ ≤ 4 * (δ⁻¹) ^ 3 := fun x ↦ by
    by_cases hz : z_x x ≤ 0
    · dsimp only [ux_fn, φ_x]
      rw [quinticRampDeriv_of_nonpos hz, mul_zero, zero_smul, norm_zero]
      positivity
    · have hpos : 0 < R_mid - ‖x - x₀‖ ^ 2 :=
        (mul_pos_iff_of_pos_left (inv_pos.2 hδ₀)).1 (not_le.mp hz)
      have hx1 : ‖L_x x‖ ≤ 1 := (hL_norm x).trans (by nlinarith [norm_nonneg (x - x₀)])
      dsimp only [ux_fn]
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [hφ_bdd x, abs_nonneg (φ_x x), norm_nonneg (L_x x)]
  have huxx_bdd : ∀ x, ‖uxx_fn x‖ ≤ 64 * (δ⁻¹) ^ 3 := fun x ↦ by
    by_cases hz : z_x x ≤ 0
    · dsimp only [uxx_fn, φ_x, ψ_x]
      simp only [quinticRampDeriv_of_nonpos hz, quinticRampDeriv2_of_nonpos hz, mul_zero,
        zero_smul, ContinuousLinearMap.zero_smulRight, add_zero, norm_zero]
      positivity
    · have hpos : 0 < R_mid - ‖x - x₀‖ ^ 2 :=
        (mul_pos_iff_of_pos_left (inv_pos.2 hδ₀)).1 (not_le.mp hz)
      have hLx1 : ‖L_x x‖ ≤ 1 := (hL_norm x).trans (by nlinarith [norm_nonneg (x - x₀)])
      have ht1 : ‖φ_x x • innerBilinCLM E‖ ≤ 4 * δ⁻¹ := by
        rw [norm_smul, Real.norm_eq_abs]
        nlinarith [hφ_bdd x, abs_nonneg (φ_x x), norm_innerBilinCLM_le (E := E),
          norm_nonneg (innerBilinCLM E)]
      have ht2 : ‖(ψ_x x • L_x x).smulRight (L_x x)‖ ≤ 60 * (δ⁻¹) ^ 2 := by
        refine (norm_smulRight_clm_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
        have h1 : |ψ_x x| * ‖L_x x‖ ≤ 60 * (δ⁻¹) ^ 2 := by
          nlinarith [hψ_bdd x, abs_nonneg (ψ_x x), norm_nonneg (L_x x)]
        nlinarith [norm_nonneg (L_x x), sq_nonneg δ⁻¹]
      dsimp only [uxx_fn]
      exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans (by linarith))
  have huxx_holder : HolderWith (Real.toNNReal (52000 * (δ⁻¹) ^ 3)) γ
      (fun p : slab (E := E) a t₁ ↦ uxx_fn p.1.space) := by
    rw [← holderOnWith_univ]
    refine HolderOnWith.of_dist_le fun p _ q _ ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
    set x := p.1.space
    set y := q.1.space
    rcases le_or_gt (dist p q) 1 with hd | hd
    · have hdx : ‖x - y‖ ≤ dist p q := by
        rw [← dist_eq_norm, Subtype.dist_eq]
        exact dist_space_le p.1 q.1
      have hdx_pow : ‖x - y‖ ≤ dist p q ^ (γ : ℝ) :=
        hdx.trans (by
          simpa only [Real.rpow_one] using rpow_le_rpow_of_le_one dist_nonneg hd hγ_pos hγ_le1)
      by_cases hboth : z_x x ≤ 0 ∧ z_x y ≤ 0
      · dsimp only [uxx_fn, φ_x, ψ_x]
        simp only [quinticRampDeriv_of_nonpos hboth.1, quinticRampDeriv2_of_nonpos hboth.1,
          quinticRampDeriv_of_nonpos hboth.2, quinticRampDeriv2_of_nonpos hboth.2,
          mul_zero, zero_smul, ContinuousLinearMap.zero_smulRight, add_zero, sub_self, norm_zero]
        positivity
      · have hboth_2 : ‖x - x₀‖ ≤ 2 ∧ ‖y - x₀‖ ≤ 2 := by
          rcases not_and_or.1 hboth with hxz | hyz
          · have hpos := (mul_pos_iff_of_pos_left (inv_pos.2 hδ₀)).1 (not_le.mp hxz)
            have hx1 : ‖x - x₀‖ ≤ 1 := by nlinarith [norm_nonneg (x - x₀)]
            have htri := norm_sub_le_norm_sub_add_norm_sub y x x₀
            rw [norm_sub_rev y x] at htri
            exact ⟨hx1.trans one_le_two, by linarith⟩
          · have hpos := (mul_pos_iff_of_pos_left (inv_pos.2 hδ₀)).1 (not_le.mp hyz)
            have hy1 : ‖y - x₀‖ ≤ 1 := by nlinarith [norm_nonneg (y - x₀)]
            have htri := norm_sub_le_norm_sub_add_norm_sub x y x₀
            exact ⟨by linarith, hy1.trans one_le_two⟩
        have hz_lip : |z_x x - z_x y| ≤ 4 * δ⁻¹ * ‖x - y‖ := by
          have hnorm_diff : |‖y - x₀‖ - ‖x - x₀‖| ≤ ‖x - y‖ := by
            rw [abs_sub_comm]
            have hsub : x - x₀ - (y - x₀) = x - y := by abel
            exact hsub ▸ abs_norm_sub_norm_le (x - x₀) (y - x₀)
          rw [show z_x x - z_x y = δ⁻¹ * ((‖y - x₀‖ + ‖x - x₀‖) * (‖y - x₀‖ - ‖x - x₀‖)) by
            dsimp only [z_x]
            ring, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hδ₀),
            abs_of_nonneg (by positivity : 0 ≤ ‖y - x₀‖ + ‖x - x₀‖)]
          exact (mul_le_mul_of_nonneg_left
            (mul_le_mul (by linarith [hboth_2.1, hboth_2.2]) hnorm_diff (abs_nonneg _) zero_le_four)
            (inv_nonneg.2 hδ₀.le)).trans_eq (by ring)
        have hφ_lip : |φ_x x - φ_x y| ≤ 120 * (δ⁻¹) ^ 2 * ‖x - y‖ := by
          have hid : φ_x x - φ_x y =
              (-2) * (δ⁻¹ * (quinticRampDeriv (z_x x) - quinticRampDeriv (z_x y))) := by
            dsimp only [φ_x]
            ring
          rw [hid, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_of_pos (inv_pos.2 hδ₀)]
          exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (abs_quinticRampDeriv_sub_le _ _) (inv_nonneg.2 hδ₀.le)) zero_le_two).trans
            ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hz_lip (by positivity)) (inv_nonneg.2 hδ₀.le))
              zero_le_two).trans_eq (by ring))
        have hψ_lip : |ψ_x x - ψ_x y| ≤ 12800 * (δ⁻¹) ^ 3 * ‖x - y‖ := by
          have hid : ψ_x x - ψ_x y =
              (4 * (δ⁻¹) ^ 2) * (quinticRampDeriv2 (z_x x) - quinticRampDeriv2 (z_x y)) := by
            dsimp only [ψ_x]
            ring
          rw [hid, abs_mul, abs_of_pos (by positivity : 0 < 4 * (δ⁻¹) ^ 2)]
          exact (mul_le_mul_of_nonneg_left (abs_quinticRampDeriv2_sub_le _ _) (by positivity)).trans
            ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz_lip (by positivity))
              (by positivity)).trans_eq (by ring))
        have hpart1 : ‖(φ_x x - φ_x y) • innerBilinCLM E‖ ≤
            120 * (δ⁻¹) ^ 2 * ‖x - y‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          nlinarith [abs_nonneg (φ_x x - φ_x y), norm_innerBilinCLM_le (E := E),
            norm_nonneg (innerBilinCLM E)]
        have hL_diff_norm : ‖L_x x - L_x y‖ ≤ ‖x - y‖ := by
          have hL_diff : L_x x - L_x y = innerBilinCLM E (x - y) := by
            dsimp only [L_x]
            rw [← map_sub, sub_sub_sub_cancel_right]
          exact hL_diff ▸ norm_innerBilinCLM_apply_le (x - y)
        have hLx_le2 : ‖L_x x‖ ≤ 2 := (hL_norm x).trans hboth_2.1
        have hLy_le2 : ‖L_x y‖ ≤ 2 := (hL_norm y).trans hboth_2.2
        have hB_decomp : (ψ_x x • L_x x).smulRight (L_x x) - (ψ_x y • L_x y).smulRight (L_x y) =
            ((ψ_x x - ψ_x y) • L_x x).smulRight (L_x x) +
              ((ψ_x y • (L_x x - L_x y)).smulRight (L_x x) +
                (ψ_x y • L_x y).smulRight (L_x x - L_x y)) := by
          ext v w
          simp only [_root_.sub_apply, _root_.add_apply, ContinuousLinearMap.smulRight_apply,
            _root_.smul_apply, smul_eq_mul]
          ring
        have hb1 : ‖((ψ_x x - ψ_x y) • L_x x).smulRight (L_x x)‖ ≤ 51200 * (δ⁻¹) ^ 3 * ‖x - y‖ := by
          refine (norm_smulRight_clm_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs]
          have hLx2 : ‖L_x x‖ * ‖L_x x‖ ≤ 4 := by nlinarith [norm_nonneg (L_x x)]
          exact ((mul_assoc _ _ _).le.trans
            (mul_le_mul hψ_lip hLx2 (by positivity) (by positivity))).trans_eq (by ring)
        have hb2 : ‖(ψ_x y • (L_x x - L_x y)).smulRight (L_x x)‖ ≤ 120 * (δ⁻¹) ^ 2 * ‖x - y‖ := by
          refine (norm_smulRight_clm_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul (mul_le_mul (hψ_bdd y) hL_diff_norm (norm_nonneg _) (by positivity))
            hLx_le2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
        have hb3 : ‖(ψ_x y • L_x y).smulRight (L_x x - L_x y)‖ ≤ 120 * (δ⁻¹) ^ 2 * ‖x - y‖ := by
          refine (norm_smulRight_clm_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul (mul_le_mul (hψ_bdd y) hLy_le2 (norm_nonneg _) (by positivity))
            hL_diff_norm (norm_nonneg _) (by positivity)).trans_eq (by ring)
        have hpart2 : ‖(ψ_x x • L_x x).smulRight (L_x x) - (ψ_x y • L_x y).smulRight (L_x y)‖ ≤
            (51200 * (δ⁻¹) ^ 3 + 240 * (δ⁻¹) ^ 2) * ‖x - y‖ := by
          rw [hB_decomp]
          exact (norm_add_le _ _).trans
            ((add_le_add hb1 ((norm_add_le _ _).trans (add_le_add hb2 hb3))).trans_eq (by ring))
        have huxx_sub : uxx_fn x - uxx_fn y = (φ_x x - φ_x y) • innerBilinCLM E +
            ((ψ_x x • L_x x).smulRight (L_x x) - (ψ_x y • L_x y).smulRight (L_x y)) := by
          dsimp only [uxx_fn]
          rw [sub_smul]
          abel
        have htot_x : ‖uxx_fn x - uxx_fn y‖ ≤ 52000 * (δ⁻¹) ^ 3 * ‖x - y‖ := by
          rw [huxx_sub]
          refine (norm_add_le _ _).trans ((add_le_add hpart1 hpart2).trans ?_)
          nlinarith [norm_nonneg (x - y)]
        exact htot_x.trans (mul_le_mul_of_nonneg_left hdx_pow (by positivity))
    · have h1_le : (1 : ℝ) ≤ dist p q ^ (γ : ℝ) := Real.one_le_rpow hd.le γ.coe_nonneg
      calc ‖uxx_fn x - uxx_fn y‖
          ≤ ‖uxx_fn x‖ + ‖uxx_fn y‖ := norm_sub_le _ _
        _ ≤ 64 * (δ⁻¹) ^ 3 + 64 * (δ⁻¹) ^ 3 := add_le_add (huxx_bdd x) (huxx_bdd y)
        _ ≤ 52000 * (δ⁻¹) ^ 3 * dist p q ^ (γ : ℝ) :=
            by nlinarith [pow_nonneg (inv_nonneg.2 hδ₀.le) 3]
  have hz_fderiv : ∀ x : E, HasFDerivAt z_x ((-2 * δ⁻¹) • L_x x) x := fun x ↦ by
    have hsq : HasFDerivAt (fun y : E ↦ ‖y - x₀‖ ^ 2) ((2 : ℝ) • L_x x) x :=
      (((hasFDerivAt_id x).sub_const x₀).norm_sq).congr_fderiv (by
        ext w
        simp [L_x, innerBilinCLM_apply, two_smul])
    refine (((hasFDerivAt_const R_mid x).sub hsq).const_smul δ⁻¹).congr_fderiv ?_
    rw [zero_sub, smul_neg, smul_smul]
    ext w
    simp only [_root_.neg_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have hx_fderiv : ∀ x : E, HasFDerivAt (fun y : E ↦ quinticRamp (z_x y)) (ux_fn x) x := fun x ↦ by
    refine ((hasDerivAt_quinticRamp (z_x x)).comp_hasFDerivAt x (hz_fderiv x)).congr_fderiv ?_
    dsimp only [ux_fn, φ_x]
    rw [smul_smul, mul_comm]
  have hxx_fderiv : ∀ x : E, HasFDerivAt ux_fn (uxx_fn x) x := fun x ↦ by
    have hφ_d : HasFDerivAt φ_x (ψ_x x • L_x x) x := by
      refine (((hasDerivAt_quinticRampDeriv (z_x x)).comp_hasFDerivAt x
        (hz_fderiv x)).const_smul (-2 * δ⁻¹)).congr_fderiv ?_
      dsimp only [ψ_x]
      rw [smul_smul, smul_smul]
      congr 1
      ring
    have hL_d : HasFDerivAt L_x (innerBilinCLM E) x := by
      simpa only [L_x, Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using
        ((innerBilinCLM E).hasFDerivAt (x := x - x₀)).comp x ((hasFDerivAt_id x).sub_const x₀)
    exact hφ_d.smul hL_d
  have hux_cont : Continuous (fun p : slab (E := E) a t₁ ↦ ux_fn p.1.space) :=
    ((continuous_iff_continuousAt.2 fun x ↦ (hxx_fderiv x).continuousAt)).comp
      (continuous_space.comp continuous_subtype_val)
  have hval_cont : Continuous (fun p : slab (E := E) a t₁ ↦ quinticRamp (z_x p.1.space)) :=
    ((continuous_iff_continuousAt.2 fun x ↦ (hx_fderiv x).continuousAt)).comp
      (continuous_space.comp continuous_subtype_val)
  let val_bcf : slab (E := E) a t₁ →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p : slab (E := E) a t₁ ↦ quinticRamp (z_x p.1.space)) hval_cont 1 fun p ↦ by
        have hm := quinticRamp_mem_Icc (z_x p.1.space)
        rw [Real.norm_eq_abs, abs_of_nonneg hm.1]
        exact hm.2
  let ux_bcf : slab (E := E) a t₁ →ᵇ (E →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p : slab (E := E) a t₁ ↦ ux_fn p.1.space) hux_cont (4 * (δ⁻¹) ^ 3)
      (fun p ↦ hux_bdd p.1.space)
  let uxx_bcf : slab (E := E) a t₁ →ᵇ (E →L[ℝ] E →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p : slab (E := E) a t₁ ↦ uxx_fn p.1.space) (huxx_holder.continuous hγ₀)
      (64 * (δ⁻¹) ^ 3) (fun p ↦ huxx_bdd p.1.space)
  have huxx_H_bcf : HolderWith (Real.toNNReal (52000 * (δ⁻¹) ^ 3)) γ
      (uxx_bcf : slab (E := E) a t₁ → (E →L[ℝ] E →L[ℝ] ℝ)) := huxx_holder
  let uxx_hol : HolderSpace γ (slab (E := E) a t₁) (E →L[ℝ] E →L[ℝ] ℝ) :=
    HolderSpace.ofBoundedContinuousFunction uxx_bcf huxx_H_bcf.memHolder
  let χ_x : ParabolicC2HolderSpace γ E ℝ hat₁ :=
    ParabolicC2HolderSpace.mk val_bcf ux_bcf uxx_hol 0
      (fun _ x ↦ by
        simpa only [val_bcf, ux_bcf, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
          space_slabMk] using hx_fderiv x)
      (fun _ x ↦ by
        simpa only [ux_bcf, uxx_hol, HolderSpace.ofBoundedContinuousFunction_apply, uxx_bcf,
          BoundedContinuousFunction.coe_ofNormedAddCommGroup, space_slabMk] using hxx_fderiv x)
      (fun x t ↦ by
        have hconst : timeExtension hat₁.le val_bcf x = fun _ ↦ quinticRamp (z_x x) :=
          funext fun _ ↦ by simp only [timeExtension_def, val_bcf,
            BoundedContinuousFunction.coe_ofNormedAddCommGroup, space_slabMk]
        rw [hconst]
        simpa using hasDerivWithinAt_const (t : ℝ) (Icc a t₁) (quinticRamp (z_x x)))
  have hχ_x_apply : ∀ p : slab (E := E) a t₁, χ_x p = quinticRamp (z_x p.1.space) := fun p ↦ by
    dsimp only [χ_x]
    rw [mk_apply]
    rfl
  refine ⟨χ_x, ?_, fun p ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [ParabolicC2HolderSpace.norm_eq, valueL_mk, spatialFDerivL_mk, spatialSecondFDerivL_mk,
      timeDerivL_mk, norm_zero, add_zero, HolderSpace.norm_def,
      HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
    have hv1 : ‖val_bcf‖ ≤ 1 :=
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one _
    have hux_s : ‖ux_bcf‖ ≤ 4 * (δ⁻¹) ^ 3 :=
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _
    have huxx_s : ‖uxx_bcf‖ ≤ 64 * (δ⁻¹) ^ 3 :=
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _
    have huxx_semi : (nnHolderNorm γ
        (uxx_bcf : slab (E := E) a t₁ → (E →L[ℝ] E →L[ℝ] ℝ)) : ℝ) ≤ 52000 * (δ⁻¹) ^ 3 :=
      (NNReal.coe_le_coe.2 huxx_H_bcf.nnholderNorm_le).trans_eq
        (Real.coe_toNNReal _ (by positivity))
    linarith
  · rw [hχ_x_apply p]
    exact quinticRamp_mem_Icc _
  · rw [hχ_x_apply p]
    refine quinticRamp_of_one_le ?_
    dsimp only [z_x]
    rw [mul_comm, ← div_eq_mul_inv, one_le_div hδ₀]
    linarith
  · rw [hχ_x_apply p]
    exact quinticRamp_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hδ₀.le) (by linarith))

end SpaceCutoff

/-- **Concentric polynomial space-time cylinder cutoffs with singular `(r - s) ^ (-5)` norm bound.**
For `0 < γ ≤ 1`, `a < t₁`, `R₀ ≤ 1 / 2`, and `0 ≤ s < r ≤ 3 * R₀ / 4`, there exists a cutoff
`χ : ParabolicC2HolderSpace γ E ℝ hat₁` on any real inner product space `E` taking values in
`[0, 1]`, equal to `1` on `{ ‖x - x₀‖² ≤ R₀ - r ∧ (t - t₀)² ≤ R₀ - r }`, vanishing outside
`{ ‖x - x₀‖² < R₀ - (r + s) / 2 ∧ (t - t₀)² < R₀ - (r + s) / 2 }`, and satisfying the universal
norm bound `‖χ‖ ≤ (1200 * 53000 * 106 * 32) * (r - s) ^ (-5 : ℝ)`. -/
theorem exists_parabolic_cylinder_cutoff_rpow_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ≥0} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) {a t₁ : ℝ} (hat₁ : a < t₁)
    (t₀ : ℝ) (x₀ : E) {R₀ s r : ℝ}
    (hR₀_half : R₀ ≤ 1 / 2) (hs₀ : 0 ≤ s) (hsr : s < r) (hr_top : r ≤ 3 * R₀ / 4) :
    ∃ χ : ParabolicC2HolderSpace γ E ℝ hat₁,
      ‖χ‖ ≤ (1200 * 53000 * 106 * 32) * (r - s) ^ (-5 : ℝ) ∧
      (∀ p : slab (E := E) a t₁, χ p ∈ Icc 0 1) ∧
      (∀ p : slab (E := E) a t₁,
        ‖p.1.space - x₀‖ ^ 2 ≤ R₀ - r → (p.1.time - t₀) ^ 2 ≤ R₀ - r → χ p = 1) ∧
      (∀ p : slab (E := E) a t₁,
        R₀ - (r + s) / 2 ≤ ‖p.1.space - x₀‖ ^ 2 ∨ R₀ - (r + s) / 2 ≤ (p.1.time - t₀) ^ 2 →
          χ p = 0) := by
  set R_mid : ℝ := R₀ - (r + s) / 2 with hR_mid_def
  set δ : ℝ := (r - s) / 2 with hδ_def
  have hR_le1 : R_mid ≤ 1 := by linarith
  have hδ₀ : 0 < δ := by linarith
  have hδ₁ : δ ≤ 1 := by linarith
  obtain ⟨χ_x, hχ_x_norm, hχ_x_Icc, hχ_x_one, hχ_x_zero⟩ :=
    exists_spaceBallCutoff hγ₀ hγ₁ hat₁ x₀ hR_le1 hδ₀ hδ₁
  obtain ⟨χ_t, hχ_t_norm, hχ_t_Icc, hχ_t_one, hχ_t_zero⟩ :=
    exists_timeBallCutoff (E := E) hγ₀ hγ₁ hat₁ t₀ hR_le1 hδ₀ hδ₁
  have hprod := (ContinuousLinearMap.mul ℝ ℝ).norm_compParabolicC2Holder₂_apply_le hγ₁ χ_x χ_t
  have hmul : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  have h1 : 1200 * ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖χ_x‖ ≤ 1200 * (53000 * (δ⁻¹) ^ 3) :=
    by nlinarith [norm_nonneg χ_x]
  have h2 : 1200 * ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖χ_x‖ * ‖χ_t‖ ≤
      1200 * (53000 * (δ⁻¹) ^ 3) * (106 * (δ⁻¹) ^ 2) :=
    mul_le_mul h1 hχ_t_norm (norm_nonneg χ_t) (by positivity)
  have hrs : 0 < r - s := sub_pos.2 hsr
  have hpow : (δ⁻¹) ^ 5 = 32 * (r - s) ^ (-5 : ℝ) := by
    have hd_inv : δ⁻¹ = 2 * (r - s)⁻¹ := by
      rw [hδ_def, inv_div, div_eq_mul_inv]
    rw [hd_inv, mul_pow, Real.rpow_neg hrs.le, Real.rpow_ofNat, inv_pow]
    ring
  have hnorm : ‖(ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hγ₁ χ_x χ_t‖ ≤
      (1200 * 53000 * 106 * 32) * (r - s) ^ (-5 : ℝ) := by
    have h3 : 1200 * (53000 * (δ⁻¹) ^ 3) * (106 * (δ⁻¹) ^ 2) =
        (1200 * 53000 * 106 * 32) * (r - s) ^ (-5 : ℝ) := by
      calc 1200 * (53000 * (δ⁻¹) ^ 3) * (106 * (δ⁻¹) ^ 2)
          = (1200 * 53000 * 106) * (δ⁻¹) ^ 5 := by ring
        _ = (1200 * 53000 * 106 * 32) * (r - s) ^ (-5 : ℝ) := by
            rw [hpow]
            ring
    linarith
  exact ⟨(ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hγ₁ χ_x χ_t, hnorm,
    fun p ↦ by
      rw [ContinuousLinearMap.compParabolicC2Holder₂_apply, ContinuousLinearMap.mul_apply']
      exact ⟨mul_nonneg (hχ_x_Icc p).1 (hχ_t_Icc p).1,
        (mul_le_of_le_one_right (hχ_x_Icc p).1 (hχ_t_Icc p).2).trans (hχ_x_Icc p).2⟩,
    fun p hx ht ↦ by
      have hgap : R₀ - r = R_mid - δ := by linarith
      rw [hgap] at hx ht
      rw [ContinuousLinearMap.compParabolicC2Holder₂_apply, ContinuousLinearMap.mul_apply',
        hχ_x_one p hx, hχ_t_one p ht, mul_one],
    fun p hp ↦ by
      rw [ContinuousLinearMap.compParabolicC2Holder₂_apply, ContinuousLinearMap.mul_apply']
      rcases hp with hx | ht
      · rw [hχ_x_zero p hx, zero_mul]
      · rw [hχ_t_zero p ht, mul_zero]⟩

private local instance {ι : Type*} [Fintype ι] :
    NormedAddCommGroup (EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance

private local instance {ι : Type*} [Fintype ι] :
    NormedSpace ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ) := inferInstance
attribute [local instance] instNormedAddCommGroupContinuousLinearMapRealId
  instNormedSpaceRealContinuousLinearMapId

/-- **Uniform interior cylinder cutoff Schauder bound.**
Given `0 < γ < 1`, `a < t₁`, `0 < r₀`, `0 ≤ M_b`, `Icc (t₀ - r₀) (t₀ + r₀) ⊆ Ioo a t₁`, and drift
coordinates `b_loc` bounded in `HolderSpace γ` by `M_b`, there exist a cutoff `χ`, an inner radius
`0 < r₁ ≤ r₀`, and a constant `C_cyl > 0` (independent of any solution `U`) such that `χ = 1` on
`Icc (t₀ - r₁) (t₀ + r₁) ×ˢ closedBall x₀ r₁`, `χ = 0` outside
`Icc (t₀ - r₀) (t₀ + r₀) ×ˢ closedBall x₀ r₀`, and every `U` bounded by `K_bdd` satisfying
`euclideanBackwardParabolicOperatorL ... U = 0` on the open cylinder `Ioo (t₀ - r₀) (t₀ + r₀) ×ˢ
ball x₀ r₀` obeys `‖χ * U‖ ≤ C_cyl * K_bdd`. -/
theorem exists_cylinder_cutoff_parabolicC2Holder_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ℝ≥0} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {a t₁ t₀ r₀ M_b : ℝ} (hat₁ : a < t₁) (hr₀ : 0 < r₀) (hM_b : 0 ≤ M_b)
    (ht₀_sub : Icc (t₀ - r₀) (t₀ + r₀) ⊆ Ioo a t₁) (x₀ : EuclideanSpace ℝ ι)
    (b_loc : ι → HolderSpace γ (slab (E := EuclideanSpace ℝ ι) a t₁) ℝ)
    (hb_loc : ∀ i, ‖b_loc i‖ ≤ M_b) :
    ∃ (χ : ParabolicC2HolderSpace γ (EuclideanSpace ℝ ι) ℝ hat₁) (r₁ C_cyl : ℝ),
      0 < r₁ ∧ r₁ ≤ r₀ ∧ 0 < C_cyl ∧
      (∀ p : slab (E := EuclideanSpace ℝ ι) a t₁, χ p ∈ Icc 0 1) ∧
      (∀ p : slab (E := EuclideanSpace ℝ ι) a t₁,
        p.1.time ∈ Icc (t₀ - r₁) (t₀ + r₁) → p.1.space ∈ Metric.closedBall x₀ r₁ → χ p = 1) ∧
      (∀ p : slab (E := EuclideanSpace ℝ ι) a t₁,
        p.1.time ∉ Icc (t₀ - r₀) (t₀ + r₀) ∨ p.1.space ∉ Metric.closedBall x₀ r₀ → χ p = 0) ∧
      ∀ (U : ParabolicC2HolderSpace γ (EuclideanSpace ℝ ι) ℝ hat₁) {K_bdd : ℝ},
        0 ≤ K_bdd → (∀ p : slab (E := EuclideanSpace ℝ ι) a t₁, |U p| ≤ K_bdd) →
        (∀ p : slab (E := EuclideanSpace ℝ ι) a t₁,
          p.1.time ∈ Ioo (t₀ - r₀) (t₀ + r₀) → p.1.space ∈ Metric.ball x₀ r₀ →
          euclideanBackwardParabolicOperatorL hγ₁.le (halfIdentityHolder γ a t₁) b_loc 0 U p = 0) →
        ‖(ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hγ₁.le χ U‖ ≤ C_cyl * K_bdd := by
  have h1γ : 0 < 1 - (γ : ℝ) := sub_pos.2 (by exact_mod_cast hγ₁)
  set R₀ : ℝ := min (1 / 2) (r₀ ^ 2 / 2)
  have hR₀_pos : 0 < R₀ := lt_min (by norm_num) (half_pos (sq_pos_of_pos hr₀))
  have hR₀_half : R₀ ≤ 1 / 2 := min_le_left _ _
  have hR₀_lt_r₀2 : R₀ < r₀ ^ 2 :=
    (min_le_right _ _).trans_lt (half_lt_self (sq_pos_of_pos hr₀))
  have ht₁_out : R₀ ≤ (t₁ - t₀) ^ 2 := by
    have ht_in : t₀ + r₀ < t₁ := (ht₀_sub ⟨by linarith, le_rfl⟩).2
    nlinarith
  set M_coeff : ℝ := max 1 M_b
  obtain ⟨C_par, hC_par_pos, hSchauder⟩ :=
    exists_norm_le_euclideanBackwardParabolicOperatorL (ι := ι) hγ₀ hγ₁
      (lam := 1 / 2) (by norm_num) (1 / 2) (M_coeff := M_coeff) (T_max := t₁ - a)
      (zero_le_one.trans (le_max_left _ _)) (sub_nonneg.2 hat₁.le)
  let a_half := halfIdentityHolder (ι := ι) γ a t₁
  have ha_par : IsUniformlyParabolic a_half (1 / 2) (1 / 2) :=
    isUniformlyParabolic_halfIdentityHolder γ a t₁
  let A := -euclideanSecondOrderCoeff a_half
  let B := -euclideanFirstOrderCoeff b_loc
  have hP_eq : ∀ w : ParabolicC2HolderSpace γ (EuclideanSpace ℝ ι) ℝ hat₁,
      euclideanBackwardParabolicOperatorL hγ₁.le a_half b_loc 0 w =
        parabolicOperatorL hγ₁.le A B 0 w := fun w ↦ by
    ext p
    simp only [A, B, euclideanBackwardParabolicOperatorL_apply, parabolicOperatorL_apply,
      HolderSpace.neg_apply, _root_.neg_apply, euclideanSecondOrderCoeff_apply,
      euclideanFirstOrderCoeff_apply, HolderSpace.zero_apply, _root_.zero_apply, zero_mul, add_zero]
    ring
  set K_A : ℝ := (Fintype.card ι : ℝ) ^ 2 * (1 / 2)
  set K_B : ℝ := (Fintype.card ι : ℝ) * M_b
  have hA_le : ‖A‖ ≤ K_A := (norm_neg _).trans_le
    (PaperLib.ParabolicC2HolderSpace.norm_euclideanSecondOrderCoeff_le_card_sq_mul (by norm_num)
      a_half (norm_halfIdentityHolder_le γ a t₁))
  have hB_le : ‖B‖ ≤ K_B := (norm_neg _).trans_le
    (PaperLib.ParabolicC2HolderSpace.norm_euclideanFirstOrderCoeff_le_card_mul hM_b b_loc hb_loc)
  set C_cut : ℝ := 1200 * 53000 * 106 * 32
  set C_comm : ℝ := (1 + K_A + 24 * (K_B + 2 * K_A)) * C_cut
  set D₀ : ℝ := max 1 (14 * C_par * C_comm)
  have hD₀_ge1 : 1 ≤ D₀ := le_max_left _ _
  have hD₀_pos : 0 < D₀ := zero_lt_one.trans_le hD₀_ge1
  set κ : ℝ := 10 / (1 - (γ : ℝ))
  have hκ_pos : 0 < κ := by positivity
  set B_step : ℝ := 17 * C_par * C_comm * D₀ ^ ((1 + (γ : ℝ)) / (1 - (γ : ℝ)))
  have hB_step_pos : 0 < B_step := by positivity
  obtain ⟨C_abs, hC_abs_pos, habs_iter⟩ :=
    exists_apply_add_le_mul_add_mul_rpow_neg (δ := 1 / 2) (γ := κ)
      (by norm_num) (by norm_num) hκ_pos
  obtain ⟨χ_fin, hχ_fin_norm, hχ_fin_Icc, hχ_fin_one, hχ_fin_zero⟩ :=
    exists_parabolic_cylinder_cutoff_rpow_bound (E := EuclideanSpace ℝ ι) hγ₀ hγ₁.le hat₁ t₀ x₀
      hR₀_half (by positivity : 0 ≤ R₀ / 2) (by linarith : R₀ / 2 < 3 * R₀ / 4) le_rfl
  set r₁ : ℝ := √(R₀ / 4)
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.2 (by positivity)
  have hr₁_le : r₁ ≤ r₀ := Real.sqrt_sq hr₀.le ▸ Real.sqrt_le_sqrt (by linarith)
  set C_cyl : ℝ := (1 / 2) * (C_abs * (B_step * (R₀ / 2) ^ (-κ))) + B_step * (R₀ / 4) ^ (-κ)
  refine ⟨χ_fin, r₁, C_cyl, hr₁_pos, hr₁_le, by positivity, hχ_fin_Icc,
    fun p hpt hpx ↦ ?_, fun p hp ↦ ?_, fun U {K_bdd} hK_bdd hU_bdd hU_pde ↦ ?_⟩
  · refine hχ_fin_one p ?_ ?_
    · have hx : ‖p.1.space - x₀‖ ≤ r₁ :=
        by simpa only [Metric.mem_closedBall, dist_eq_norm] using hpx
      calc ‖p.1.space - x₀‖ ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
        _ = R₀ - 3 * R₀ / 4 := by
            rw [Real.sq_sqrt (by positivity)]
            ring
    · have ht : |p.1.time - t₀| ≤ r₁ := abs_le.2 ⟨by linarith [hpt.1], by linarith [hpt.2]⟩
      calc (p.1.time - t₀) ^ 2 = |p.1.time - t₀| ^ 2 := (sq_abs _).symm
        _ ≤ r₁ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht 2
        _ = R₀ - 3 * R₀ / 4 := by
            rw [Real.sq_sqrt (by positivity)]
            ring
  · refine hχ_fin_zero p ?_
    rcases hp with hpt | hpx
    · refine Or.inr (not_lt.1 fun hlt ↦ ?_)
      have habs : |p.1.time - t₀| < r₀ :=
        lt_of_pow_lt_pow_left₀ 2 hr₀.le (by linarith [sq_abs (p.1.time - t₀)])
      exact hpt ⟨by linarith [(abs_lt.1 habs).1], by linarith [(abs_lt.1 habs).2]⟩
    · refine Or.inl (not_lt.1 fun hlt ↦ ?_)
      have hnorm : ‖p.1.space - x₀‖ < r₀ := lt_of_pow_lt_pow_left₀ 2 hr₀.le (by linarith)
      exact hpx (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hnorm.le)
  · let mulP := (ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂
      (E := EuclideanSpace ℝ ι) (hab := hat₁) hγ₁.le
    let Adm : ℝ → Set (ParabolicC2HolderSpace γ (EuclideanSpace ℝ ι) ℝ hat₁) := fun θ ↦
      {ζ | (∀ p, ζ p ∈ Icc 0 1) ∧ ∀ p : slab (E := EuclideanSpace ℝ ι) a t₁,
        ‖p.1.space - x₀‖ ^ 2 ≤ R₀ - θ → (p.1.time - t₀) ^ 2 ≤ R₀ - θ → ζ p = 1}
    have h_step : ∀ {s r : ℝ} (hs₀ : 0 ≤ s) (hsr : s < r) (hr_top : r ≤ 3 * R₀ / 4)
        (η : ParabolicC2HolderSpace γ (EuclideanSpace ℝ ι) ℝ hat₁),
        ‖η‖ ≤ C_cut * (r - s) ^ (-5 : ℝ) →
        (∀ p : slab (E := EuclideanSpace ℝ ι) a t₁,
          R₀ - (r + s) / 2 ≤ ‖p.1.space - x₀‖ ^ 2 ∨ R₀ - (r + s) / 2 ≤ (p.1.time - t₀) ^ 2 →
            η p = 0) →
        ∀ ζ ∈ Adm s, ‖mulP η U‖ ≤ (1 / 2) * ‖mulP ζ U‖ + B_step * K_bdd * (r - s) ^ (-κ) := by
      intro s r hs₀ hsr hr_top η hη_norm hη_zero ζ hζ
      set w_s := mulP ζ U
      have hprod_eq : mulP η U = mulP η w_s := by
        ext p
        simp only [mulP, w_s, ContinuousLinearMap.compParabolicC2Holder₂_apply,
          ContinuousLinearMap.mul_apply']
        by_cases hp : ‖p.1.space - x₀‖ ^ 2 ≤ R₀ - s ∧ (p.1.time - t₀) ^ 2 ≤ R₀ - s
        · rw [hζ.2 p hp.1 hp.2, one_mul]
        · rw [not_and_or] at hp
          rw [hη_zero p (hp.imp (fun h ↦ by linarith [not_le.mp h])
            (fun h ↦ by linarith [not_le.mp h])), zero_mul, zero_mul]
      rw [hprod_eq]
      have htr_zero : (mulP η w_s).spatialTrace ⟨t₁, right_mem_Icc.2 hat₁.le⟩ = 0 := by
        ext x
        simp only [mulP, spatialTrace_apply, ContinuousLinearMap.compParabolicC2Holder₂_apply,
          ContinuousLinearMap.mul_apply', CkHolderSpace.coe_zero, Pi.zero_apply]
        have ht_ge : R₀ - (r + s) / 2 ≤
            ((slabMk x ⟨t₁, right_mem_Icc.2 hat₁.le⟩).1.time - t₀) ^ 2 := by
          simp only [time_slabMk]
          linarith
        rw [hη_zero (slabMk x ⟨t₁, right_mem_Icc.2 hat₁.le⟩) (Or.inr ht_ge), zero_mul]
      have hsch := hSchauder hat₁ le_rfl a_half b_loc 0 ha_par.lower_bound ha_par.upper_bound
        (fun i j ↦ (norm_halfIdentityHolder_le γ a t₁ i j).trans
          ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans (le_max_left _ _)))
        (fun i ↦ (hb_loc i).trans (le_max_right _ _))
        ((norm_zero (E := HolderSpace γ (slab (E := EuclideanSpace ℝ ι) a t₁) ℝ)).le.trans
          (zero_le_one.trans (le_max_left _ _))) (mulP η w_s)
      rw [htr_zero, norm_zero, add_zero, hP_eq] at hsch
      have hη_P_zero : (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (valueHolderL hγ₁.le η)
          (parabolicOperatorL hγ₁.le A B 0 w_s) = 0 := by
        ext q
        simp only [ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.mul_apply',
          valueHolderL_apply, HolderSpace.zero_apply]
        by_cases hq_in : ‖q.1.space - x₀‖ ^ 2 < R₀ - s ∧ (q.1.time - t₀) ^ 2 < R₀ - s
        · let U_open : Set (slab (E := EuclideanSpace ℝ ι) a t₁) :=
            {p | ‖p.1.space - x₀‖ ^ 2 < R₀ - s ∧ (p.1.time - t₀) ^ 2 < R₀ - s}
          have hU_open : IsOpen U_open :=
            (isOpen_lt (((continuous_space.comp continuous_subtype_val).sub
              continuous_const).norm.pow 2) continuous_const).inter
              (isOpen_lt (((continuous_time.comp continuous_subtype_val).sub
                continuous_const).pow 2) continuous_const)
          have heq_on : EqOn w_s U U_open := fun p hp ↦ by
            simp only [w_s, mulP, ContinuousLinearMap.compParabolicC2Holder₂_apply,
              ContinuousLinearMap.mul_apply', hζ.2 p hp.1.le hp.2.le, one_mul]
          have hws_q : parabolicOperatorL hγ₁.le A B 0 w_s q = 0 := by
            rw [← hP_eq w_s, euclideanBackwardParabolicOperatorL_apply, HolderSpace.zero_apply,
              zero_mul, add_zero, eqOn_timeDerivL_of_eqOn hU_open heq_on hq_in,
              eqOn_spatialSecondFDerivL_of_eqOn hU_open heq_on hq_in,
              eqOn_spatialFDerivL_of_eqOn hU_open heq_on hq_in]
            have hqx : ‖q.1.space - x₀‖ < r₀ :=
              lt_of_pow_lt_pow_left₀ 2 hr₀.le (by linarith [hq_in.1])
            have hqt : |q.1.time - t₀| < r₀ :=
              lt_of_pow_lt_pow_left₀ 2 hr₀.le (by linarith [sq_abs (q.1.time - t₀), hq_in.2])
            have hu0 := hU_pde q ⟨by linarith [(abs_lt.1 hqt).1], by linarith [(abs_lt.1 hqt).2]⟩
              (by simpa only [Metric.mem_ball, dist_eq_norm] using hqx)
            simpa only [euclideanBackwardParabolicOperatorL_apply, HolderSpace.zero_apply, zero_mul,
              add_zero] using hu0
          rw [hws_q, mul_zero]
        · rw [not_and_or] at hq_in
          exact mul_eq_zero_of_left (hη_zero q (hq_in.imp (fun h ↦ by linarith [not_lt.mp h])
            (fun h ↦ by linarith [not_lt.mp h]))) _
      have hcomm := norm_parabolicOperatorL_mul_sub_mul_parabolicOperatorL_le
        hγ₁.le A B 0 η w_s
      rw [hη_P_zero, sub_zero] at hcomm
      have hcoeff_η : ‖timeDerivL η‖ + ‖A‖ * ‖spatialSecondFDerivL η‖ +
          (‖B‖ + 2 * ‖A‖) * ‖spatialFDerivHolderL hγ₁.le η‖ ≤ C_comm * (r - s) ^ (-5 : ℝ) := by
        refine (PaperLib.ParabolicC2HolderSpace.norm_commutator_coeff_le hγ₁.le A B η).trans ?_
        calc (1 + ‖A‖ + 24 * (‖B‖ + 2 * ‖A‖)) * ‖η‖
            ≤ (1 + K_A + 24 * (K_B + 2 * K_A)) * (C_cut * (r - s) ^ (-5 : ℝ)) := by gcongr
          _ = C_comm * (r - s) ^ (-5 : ℝ) := by ring
      have hrs_pos : 0 < r - s := sub_pos.2 hsr
      set ε : ℝ := (D₀⁻¹ * (r - s) ^ (5 : ℝ)) ^ ((1 - (γ : ℝ))⁻¹)
      have hbase_pos : 0 < D₀⁻¹ * (r - s) ^ (5 : ℝ) := by positivity
      have hbase_le1 : D₀⁻¹ * (r - s) ^ (5 : ℝ) ≤ 1 :=
        (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hD₀_ge1)).trans
          (Real.rpow_le_one hrs_pos.le (by linarith) (by norm_num))
      have hinterp := norm_valueHolderL_add_norm_spatialFDerivHolderL_le hγ₁.le w_s
        (Real.rpow_pos_of_pos hbase_pos _)
        (Real.rpow_le_one hbase_pos.le hbase_le1 (inv_nonneg.2 h1γ.le))
      have hval_ws : ‖valueL w_s‖ ≤ K_bdd :=
        (PaperLib.ParabolicC2HolderSpace.norm_valueL_compParabolicC2Holder₂_le_of_mem_Icc
          hγ₁.le hζ.1 U).trans
          ((BoundedContinuousFunction.norm_le hK_bdd).2 fun p ↦
            by simpa only [valueL_apply, Real.norm_eq_abs] using hU_bdd p)
      have hε_1γ : ε ^ (1 - (γ : ℝ)) = D₀⁻¹ * (r - s) ^ (5 : ℝ) := by
        dsimp only [ε]
        rw [← Real.rpow_mul hbase_pos.le, inv_mul_cancel₀ h1γ.ne', Real.rpow_one]
      have hcancel5 : (r - s) ^ (-5 : ℝ) * (r - s) ^ (5 : ℝ) = 1 := by
        rw [← Real.rpow_add hrs_pos, neg_add_cancel, Real.rpow_zero]
      have hcoef1 : C_par * (C_comm * (r - s) ^ (-5 : ℝ)) * (7 * ε ^ (1 - (γ : ℝ))) ≤ 1 / 2 := by
        rw [hε_1γ, show C_par * (C_comm * (r - s) ^ (-5 : ℝ)) * (7 * (D₀⁻¹ * (r - s) ^ (5 : ℝ))) =
          (7 * C_par * C_comm) / D₀ * ((r - s) ^ (-5 : ℝ) * (r - s) ^ (5 : ℝ)) by ring,
          hcancel5, mul_one, div_le_iff₀ hD₀_pos]
        linarith [le_max_right 1 (14 * C_par * C_comm)]
      have hcoef2 : C_par * (C_comm * (r - s) ^ (-5 : ℝ)) * (17 * ε ^ (-(1 + (γ : ℝ)))) =
          B_step * (r - s) ^ (-κ) := by
        have hε_neg : ε ^ (-(1 + (γ : ℝ))) = D₀ ^ ((1 + (γ : ℝ)) / (1 - (γ : ℝ))) *
            (r - s) ^ (-5 * (1 + (γ : ℝ)) / (1 - (γ : ℝ))) := by
          dsimp only [ε]
          rw [← Real.rpow_mul hbase_pos.le, Real.mul_rpow (inv_nonneg.2 hD₀_pos.le) (by positivity),
            Real.inv_rpow hD₀_pos.le, ← Real.rpow_neg hD₀_pos.le, ← Real.rpow_mul hrs_pos.le]
          congr 1
          · congr 1
            ring
          · congr 1
            ring
        have hrs_comb : (r - s) ^ (-5 : ℝ) * (r - s) ^ (-5 * (1 + (γ : ℝ)) / (1 - (γ : ℝ))) =
            (r - s) ^ (-κ) := by
          rw [← Real.rpow_add hrs_pos]
          congr 1
          dsimp only [κ]
          have hne : 1 - (γ : ℝ) ≠ 0 := h1γ.ne'
          field_simp [hne]
          ring
        rw [hε_neg]
        calc C_par * (C_comm * (r - s) ^ (-5 : ℝ)) *
              (17 * (D₀ ^ ((1 + (γ : ℝ)) / (1 - (γ : ℝ))) *
                (r - s) ^ (-5 * (1 + (γ : ℝ)) / (1 - (γ : ℝ)))))
            = B_step * ((r - s) ^ (-5 : ℝ) *
                (r - s) ^ (-5 * (1 + (γ : ℝ)) / (1 - (γ : ℝ)))) := by ring
          _ = B_step * (r - s) ^ (-κ) := by rw [hrs_comb]
      have hs1 : ‖mulP η w_s‖ ≤ C_par * ((C_comm * (r - s) ^ (-5 : ℝ)) *
          (7 * ε ^ (1 - (γ : ℝ)) * ‖w_s‖ + 17 * ε ^ (-(1 + (γ : ℝ))) * K_bdd)) :=
        le_trans hsch (mul_le_mul_of_nonneg_left (le_trans
          (le_trans hcomm (mul_le_mul_of_nonneg_right hcoeff_η (by positivity)))
          (mul_le_mul_of_nonneg_left (le_trans hinterp (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left hval_ws (by positivity)))) (by positivity))) hC_par_pos.le)
      have hs2 : C_par * ((C_comm * (r - s) ^ (-5 : ℝ)) *
          (7 * ε ^ (1 - (γ : ℝ)) * ‖w_s‖ + 17 * ε ^ (-(1 + (γ : ℝ))) * K_bdd)) ≤
          (1 / 2) * ‖w_s‖ + B_step * K_bdd * (r - s) ^ (-κ) := by
        have hdist : C_par * ((C_comm * (r - s) ^ (-5 : ℝ)) *
            (7 * ε ^ (1 - (γ : ℝ)) * ‖w_s‖ + 17 * ε ^ (-(1 + (γ : ℝ))) * K_bdd)) =
            (C_par * (C_comm * (r - s) ^ (-5 : ℝ)) * (7 * ε ^ (1 - (γ : ℝ)))) * ‖w_s‖ +
              (C_par * (C_comm * (r - s) ^ (-5 : ℝ)) * (17 * ε ^ (-(1 + (γ : ℝ))))) * K_bdd := by
          ring
        rw [hdist, hcoef2]
        exact add_le_add (mul_le_mul_of_nonneg_right hcoef1 (norm_nonneg w_s)) (le_of_eq (by ring))
      linarith
    let Φ : ℝ → ℝ := fun θ ↦ sInf ((fun ζ ↦ ‖mulP ζ U‖) '' Adm θ)
    have hconst_mem : ∀ θ,
        ParabolicC2HolderSpace.const (α := γ) (E := EuclideanSpace ℝ ι) (hab := hat₁) 1 ∈ Adm θ :=
      fun _ ↦ ⟨fun p ↦ by
        rw [const_apply]
        exact ⟨zero_le_one, le_rfl⟩, fun p _ _ ↦ const_apply 1 p⟩
    have hAdm_bdd : ∀ θ, BddBelow ((fun ζ ↦ ‖mulP ζ U‖) '' Adm θ) := fun _ ↦
      ⟨0, by
        rintro _ ⟨_, _, rfl⟩
        exact norm_nonneg _⟩
    have hΦ_bdd : ∃ M : ℝ, ∀ θ ∈ Icc 0 (0 + R₀ / 2), Φ θ ≤ M :=
      ⟨‖mulP (ParabolicC2HolderSpace.const 1) U‖, fun θ _ ↦
        csInf_le (hAdm_bdd θ) ⟨ParabolicC2HolderSpace.const 1, hconst_mem θ, rfl⟩⟩
    have hΦ_rec : ∀ s r, 0 ≤ s → s < r → r ≤ 0 + R₀ / 2 →
        Φ r ≤ (1 / 2) * Φ s + 0 + (B_step * K_bdd) * (r - s) ^ (-κ) := by
      intro s r hs₀ hsr hr_half
      obtain ⟨η, hη_norm, hη_Icc, hη_one, hη_zero⟩ :=
        exists_parabolic_cylinder_cutoff_rpow_bound (E := EuclideanSpace ℝ ι) hγ₀ hγ₁.le hat₁ t₀ x₀
          hR₀_half hs₀ hsr (by linarith)
      have hΦr_le : Φ r ≤ ‖mulP η U‖ := csInf_le (hAdm_bdd r) ⟨η, ⟨hη_Icc, hη_one⟩, rfl⟩
      have hlow : 2 * (Φ r - (B_step * K_bdd) * (r - s) ^ (-κ)) ≤ Φ s := by
        refine le_csInf ⟨_, ParabolicC2HolderSpace.const 1, hconst_mem s, rfl⟩ ?_
        rintro _ ⟨ζ, hζ, rfl⟩
        linarith [h_step hs₀ hsr (by linarith) η hη_norm hη_zero ζ hζ]
      linarith
    have hiter := habs_iter (by positivity : 0 < R₀ / 2) le_rfl
      (mul_nonneg hB_step_pos.le hK_bdd) hΦ_bdd hΦ_rec
    rw [zero_add, zero_add] at hiter
    have hfin_low : 2 * (‖mulP χ_fin U‖ - B_step * K_bdd * (3 * R₀ / 4 - R₀ / 2) ^ (-κ)) ≤
        Φ (R₀ / 2) := by
      refine le_csInf ⟨_, ParabolicC2HolderSpace.const 1, hconst_mem (R₀ / 2), rfl⟩ ?_
      rintro _ ⟨ζ, hζ, rfl⟩
      linarith [h_step (by positivity : 0 ≤ R₀ / 2) (by linarith : R₀ / 2 < 3 * R₀ / 4) le_rfl
        χ_fin hχ_fin_norm hχ_fin_zero ζ hζ]
    rw [show 3 * R₀ / 4 - R₀ / 2 = R₀ / 4 by ring] at hfin_low
    have hfin_eq : (1 / 2) * (C_abs * (B_step * K_bdd * (R₀ / 2) ^ (-κ))) +
        B_step * K_bdd * (R₀ / 4) ^ (-κ) = C_cyl * K_bdd := by ring
    linarith

end CylinderCutoffSchauder

end TauCeti.PDE
