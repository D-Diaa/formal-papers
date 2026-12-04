module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P3.WeakStrongDiff
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.List.TFAE

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Partial Derivatives, Gâteaux Differentiability, and Continuous Differentiability Criteria

This module develops multivariable partial-derivative and Gâteaux-differentiability criteria for
maps `f : EuclideanSpace k (Fin d) → E` from finite-dimensional coordinate spaces over `k ∈ {ℝ, ℂ}`
into a Hausdorff locally convex topological vector space `E` over `𝕜 ∈ {ℝ, ℂ}` (with
`[NormedAlgebra k 𝕜]`, covering `(ℝ, ℝ)`, `(ℝ, ℂ)`, and `(ℂ, ℂ)` uniformly).

## Main declarations

- `LocallyConvex.hasFDerivAt_of_continuousOn_partialDerivs`,
  `LocallyConvex.contDiffOn_one_of_continuousOn_partialDerivs`: scalar multivariable `C¹` criterion
  from continuous partial derivatives over `k ∈ {ℝ, ℂ}`.
- `LocallyConvex.weakPartialDeriv`, `LocallyConvex.WeaklyDiffAt.weakFDeriv_eq_sum_weakPartialDeriv`,
  `LocallyConvex.weaklyContDiffOn_of_continuousOn_weakPartialDeriv`: continuous weak partial
  derivatives in `((E')*, σ((E')*, E'))` imply weak continuous differentiability with the coordinate
  expansion `Df(ξ₁, ξ₂) = ∑ i, ξ₂ i • D_i f(ξ₁)`.
- `LocallyConvex.GateauxDiffWithinAlgBidualOn.weaklyDiffInDirOn_single`,
  `LocallyConvex.GateauxDiffWithinAlgBidualOn.weaklyContDiffOn_of_continuousOn_dir`,
  `LocallyConvex.GateauxDiffWithinAlgBidualOn.weaklyContDiffOn_and_eq_weakFDeriv`,
  `LocallyConvex.GateauxDiffWithinAlgBidualOn.lcsContDiffOn_and_eq`:
  Gâteaux differentiability within `(E')*` upgrades to weak `C¹` when the weak directional
  derivative is continuous in `(E')*`, and to strong continuous differentiability in `E` with
  matching strong directional, strong Fréchet, and weak differentials when the directional
  derivatives are `E`-valued and continuous in the basepoint into `E`.
- `LocallyConvex.lcsContDiffOn_tfae`: five-way equivalence characterizing strong continuous
  differentiability on an open subset of `EuclideanSpace k (Fin d)` via the weak differential,
  weak partial derivatives, weak Gâteaux derivatives, and strong Gâteaux derivatives.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators

namespace LocallyConvex

/-! ### Coordinate expansion and scalar multivariable `C¹` criterion -/

section ScalarPartial

variable {k 𝕜 : Type*} [RCLike k] [RCLike 𝕜] [NormedAlgebra k 𝕜]

/-- Coordinate expansion of a vector in `EuclideanSpace k (Fin d)` in the standard basis
`EuclideanSpace.single i 1`. -/
theorem euclideanSpace_eq_sum_single {d : ℕ} (v : EuclideanSpace k (Fin d)) :
    v = ∑ i : Fin d, (v i) • EuclideanSpace.single i (1 : k) := by
  ext j
  simp [Pi.single_apply]

/-- Finite telescoping sum over `Fin d`. -/
private lemma sum_fin_succ_sub {M : Type*} [AddCommGroup M] :
    ∀ {n : ℕ} (F : Fin (n + 1) → M),
      ∑ i : Fin n, (F i.succ - F i.castSucc) = F (Fin.last n) - F 0
  | 0, F => by simp
  | n + 1, F => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_fin_succ_sub (fun j : Fin (n + 1) ↦ F j.castSucc)
    have hsucc : ∀ i : Fin n, i.castSucc.succ = i.succ.castSucc := fun _ ↦ rfl
    simp_rw [hsucc]
    rw [ih]
    change (F (Fin.last n).castSucc - F 0) + (F (Fin.last (n + 1)) - F (Fin.last n).castSucc) =
      F (Fin.last (n + 1)) - F 0
    abel

/-- Scalar multivariable `C¹` criterion over `k ∈ {ℝ, ℂ}`: if `g : EuclideanSpace k (Fin d) → 𝕜`
admits all coordinate partial derivatives on an open set `Ω` and each partial derivative is
continuous on `Ω`, then `g` is `k`-Fréchet differentiable at every `ξ₁ ∈ Ω` with derivative given
by the coordinate sum of its partial derivatives. -/
theorem hasFDerivAt_of_continuousOn_partialDerivs {d : ℕ}
    {g : EuclideanSpace k (Fin d) → 𝕜} {Ω : Set (EuclideanSpace k (Fin d))} (hΩ : IsOpen Ω)
    (hdiff : ∀ i : Fin d, ∀ ξ ∈ Ω,
      DifferentiableAt k (fun t : k ↦ g (ξ + t • EuclideanSpace.single i (1 : k))) 0)
    (hcont : ∀ i : Fin d, ContinuousOn
      (fun ξ ↦ deriv (fun t : k ↦ g (ξ + t • EuclideanSpace.single i (1 : k))) 0) Ω)
    {ξ₁ : EuclideanSpace k (Fin d)} (hξ₁ : ξ₁ ∈ Ω) :
    HasFDerivAt g
      (∑ i : Fin d,
        (EuclideanSpace.proj i : EuclideanSpace k (Fin d) →L[k] k).smulRight
          (deriv (fun t : k ↦ g (ξ₁ + t • EuclideanSpace.single i (1 : k))) 0))
      ξ₁ := by
  let P : Fin d → EuclideanSpace k (Fin d) → 𝕜 := fun i ξ ↦
    deriv (fun t : k ↦ g (ξ + t • EuclideanSpace.single i (1 : k))) 0
  let L : EuclideanSpace k (Fin d) →L[k] 𝕜 :=
    ∑ i : Fin d, (EuclideanSpace.proj i : EuclideanSpace k (Fin d) →L[k] k).smulRight (P i ξ₁)
  change HasFDerivAt g L ξ₁
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  let ε : ℝ := c / ((d : ℝ) + 1)
  have hε : 0 < ε := div_pos hc hd_pos
  have hball : ∀ᶠ z in 𝓝 ξ₁, z ∈ Ω ∧ ∀ i : Fin d, ‖P i z - P i ξ₁‖ ≤ ε := by
    refine Filter.Eventually.and (hΩ.mem_nhds hξ₁) (Filter.eventually_all.mpr fun i ↦ ?_)
    have hci : ContinuousAt (P i) ξ₁ := (hcont i).continuousAt (hΩ.mem_nhds hξ₁)
    exact (Metric.tendsto_nhds.mp hci.tendsto ε hε).mono fun z hz ↦ by
      rw [dist_eq_norm] at hz
      exact hz.le
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp hball
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace k (Fin d)) hδ_pos] with h hh
  have hh_lt : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh
  let w : Fin (d + 1) → EuclideanSpace k (Fin d) := fun j ↦
    ξ₁ + ∑ m : Fin d, if (m : ℕ) < (j : ℕ) then (h m) • EuclideanSpace.single m (1 : k) else 0
  have hw0 : w 0 = ξ₁ := by
    simp [w]
  have hwlast : w (Fin.last d) = ξ₁ + h := by
    dsimp only [w]
    congr 1
    calc ∑ m : Fin d, (if (m : ℕ) < (Fin.last d : ℕ) then
            (h m) • EuclideanSpace.single m (1 : k) else 0)
        = ∑ m : Fin d, (h m) • EuclideanSpace.single m (1 : k) := by
          refine Finset.sum_congr rfl fun m _ ↦ ite_eq_left m.isLt
      _ = h := (euclideanSpace_eq_sum_single h).symm
  have hw_prefix_coord : ∀ (n : ℕ) (m : Fin d),
      (∑ j : Fin d,
        if (j : ℕ) < n then (h j) • EuclideanSpace.single j (1 : k) else 0) m =
      if (m : ℕ) < n then h m else 0 := by
    intro n m
    have h1 : (∑ j : Fin d,
          if (j : ℕ) < n then (h j) • EuclideanSpace.single j (1 : k) else 0) m =
        ∑ j : Fin d,
          (if (j : ℕ) < n then (h j) • EuclideanSpace.single j (1 : k) else 0) m := by
      simp
    rw [h1]
    have hterm : ∀ j : Fin d,
        (if (j : ℕ) < n then (h j) • EuclideanSpace.single j (1 : k) else 0) m =
        if j = m then (if (m : ℕ) < n then h m else 0) else 0 := by
      intro j
      by_cases hjm : j = m
      · subst hjm
        by_cases hlt : (j : ℕ) < n <;> simp [hlt]
      · by_cases hlt : (j : ℕ) < n <;> simp [hlt, hjm, Ne.symm hjm]
    simp_rw [hterm]
    simp
  have hwstep : ∀ i : Fin d,
      w i.succ = w i.castSucc + (h i) • EuclideanSpace.single i (1 : k) := by
    intro i
    dsimp only [w]
    rw [add_assoc]
    congr 1
    ext m
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    rw [hw_prefix_coord (i.succ : ℕ) m, hw_prefix_coord (i.castSucc : ℕ) m]
    simp only [Fin.val_succ, Fin.val_castSucc]
    by_cases hmi : m = i
    · subst hmi
      simp
    · have hneq : (m : ℕ) ≠ (i : ℕ) := fun h' ↦ hmi (Fin.ext h')
      have hiff : (m : ℕ) < (i : ℕ) + 1 ↔ (m : ℕ) < (i : ℕ) := by omega
      simp [hmi, hiff]
  have hL_eval : L h = ∑ i : Fin d, (h i) • P i ξ₁ := by
    simp [L, ContinuousLinearMap.smulRight_apply]
  have htele : g (ξ₁ + h) - g ξ₁ - L h =
      ∑ i : Fin d, (g (w i.succ) - g (w i.castSucc) - (h i) • P i ξ₁) := by
    calc g (ξ₁ + h) - g ξ₁ - L h
        = (g (w (Fin.last d)) - g (w 0)) - ∑ i : Fin d, (h i) • P i ξ₁ := by
          rw [hwlast, hw0, hL_eval]
      _ = (∑ i : Fin d, (g (w i.succ) - g (w i.castSucc))) - ∑ i : Fin d, (h i) • P i ξ₁ := by
          rw [sum_fin_succ_sub (fun j ↦ g (w j))]
      _ = ∑ i : Fin d, (g (w i.succ) - g (w i.castSucc) - (h i) • P i ξ₁) :=
          (Finset.sum_sub_distrib _ _).symm
  have hstep_bound : ∀ i : Fin d,
      ‖g (w i.succ) - g (w i.castSucc) - (h i) • P i ξ₁‖ ≤ ε * ‖h‖ := by
    intro i
    let e : EuclideanSpace k (Fin d) := EuclideanSpace.single i (1 : k)
    let φ : ℝ → 𝕜 := fun s ↦
      g (w i.castSucc + ((s : k) * h i) • e) - ((s : k) * h i) • P i ξ₁
    have hseg_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        w i.castSucc + ((s : k) * h i) • e ∈ Metric.ball ξ₁ δ := by
      intro s hs
      rw [Metric.mem_ball, dist_eq_norm]
      have hcoord : ∀ m : Fin d,
          ‖(w i.castSucc + ((s : k) * h i) • e - ξ₁) m‖ ≤ ‖h m‖ := by
        intro m
        have hdiff_eq : w i.castSucc + ((s : k) * h i) • e - ξ₁ =
            (∑ j : Fin d, if (j : ℕ) < (i.castSucc : ℕ) then
              (h j) • EuclideanSpace.single j (1 : k) else 0) + ((s : k) * h i) • e := by
          dsimp only [w]
          abel
        rw [hdiff_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          hw_prefix_coord (i.castSucc : ℕ) m, Fin.val_castSucc]
        by_cases hmi : m = i
        · subst hmi
          simp only [e, PiLp.single_apply, ↓reduceIte, lt_irrefl, zero_add, mul_one, norm_mul,
            RCLike.norm_ofReal, abs_of_nonneg hs.1]
          exact mul_le_of_le_one_left (norm_nonneg _) hs.2
        · simp only [e, PiLp.single_apply, hmi, ↓reduceIte, mul_zero, add_zero]
          by_cases hlt : (m : ℕ) < (i : ℕ) <;> simp [hlt]
      have hnorm_le : ‖w i.castSucc + ((s : k) * h i) • e - ξ₁‖ ≤ ‖h‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq]
        exact Finset.sum_le_sum fun m _ ↦
          (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hcoord m)
      exact hnorm_le.trans_lt hh_lt
    have hφ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt φ ((h i) • (P i (w i.castSucc + ((s : k) * h i) • e) - P i ξ₁)) s := by
      intro s hs
      set z : EuclideanSpace k (Fin d) := w i.castSucc + ((s : k) * h i) • e
      have hzΩ : z ∈ Ω := (hδ _ (hseg_mem s hs)).1
      let u : ℝ → k := fun t ↦ ((t : k) - (s : k)) * h i
      have hu_deriv : HasDerivAt u (h i) s := by
        have hofReal : HasDerivAt (fun t : ℝ ↦ (t : k)) (1 : k) s := by
          simpa using (RCLike.ofRealCLM (K := k)).hasFDerivAt.hasDerivAt
        simpa [u] using (hofReal.sub_const (s : k)).mul_const (h i)
      have hu0 : u s = 0 := by simp [u]
      have hψ_deriv : HasDerivAt (fun r : k ↦ g (z + r • e)) (P i z) 0 :=
        (hdiff i z hzΩ).hasDerivAt
      have hψ_fderiv : HasFDerivAt (fun r : k ↦ g (z + r • e))
          ((ContinuousLinearMap.id k k).smulRight (P i z)) (u s) := by
        rw [hu0]
        exact hψ_deriv.hasFDerivAt
      have hcomp := (hψ_fderiv.restrictScalars ℝ).comp_hasDerivAt s hu_deriv
      have hcomp_eq : ((fun r : k ↦ g (z + r • e)) ∘ u) =
          fun t : ℝ ↦ g (w i.castSucc + ((t : k) * h i) • e) := by
        funext t
        simp only [Function.comp_apply, z, u]
        congr 1
        rw [add_assoc, ← add_smul]
        congr 2
        ring
      rw [hcomp_eq] at hcomp
      change HasDerivAt (fun t : ℝ ↦ g (w i.castSucc + ((t : k) * h i) • e))
        ((h i) • P i z) s at hcomp
      have hlin : HasDerivAt (fun t : ℝ ↦ ((t : k) * h i) • P i ξ₁) ((h i) • P i ξ₁) s := by
        have hofReal : HasDerivAt (fun t : ℝ ↦ (t : k)) (1 : k) s := by
          simpa using (RCLike.ofRealCLM (K := k)).hasFDerivAt.hasDerivAt
        have hmul : HasDerivAt (fun t : ℝ ↦ (t : k) * h i) (h i) s := by
          simpa using hofReal.mul_const (h i)
        let hl : k →L[ℝ] 𝕜 :=
          ((ContinuousLinearMap.id k k).smulRight (P i ξ₁)).restrictScalars ℝ
        exact hl.hasFDerivAt.comp_hasDerivAt s hmul
      have hsub := hcomp.fun_sub hlin
      simpa [φ, smul_sub] using hsub
    have hφ_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖(h i) • (P i (w i.castSucc + ((s : k) * h i) • e) - P i ξ₁)‖ ≤ ε * ‖h‖ := by
      intro s hs
      have hP_le : ‖P i (w i.castSucc + ((s : k) * h i) • e) - P i ξ₁‖ ≤ ε :=
        (hδ _ (hseg_mem s hs)).2 i
      rw [norm_smul, mul_comm]
      exact mul_le_mul hP_le (PiLp.norm_apply_le h i) (norm_nonneg _) hε.le
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hφ_deriv s hs).hasDerivWithinAt) hφ_bound
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hφ_diff : φ 1 - φ 0 = g (w i.succ) - g (w i.castSucc) - (h i) • P i ξ₁ := by
      simp only [φ, RCLike.ofReal_one, one_mul, RCLike.ofReal_zero, zero_mul, zero_smul, add_zero,
        sub_zero, hwstep i, e]
      abel
    simpa [hφ_diff, Real.norm_eq_abs] using hmvt
  calc ‖g (ξ₁ + h) - g ξ₁ - L h‖
      = ‖∑ i : Fin d, (g (w i.succ) - g (w i.castSucc) - (h i) • P i ξ₁)‖ := by rw [htele]
    _ ≤ ∑ i : Fin d, ‖g (w i.succ) - g (w i.castSucc) - (h i) • P i ξ₁‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, (ε * ‖h‖) := Finset.sum_le_sum fun i _ ↦ hstep_bound i
    _ = (d : ℝ) * (c / ((d : ℝ) + 1)) * ‖h‖ := by simp [ε, mul_assoc]
    _ ≤ c * ‖h‖ := by
      have hratio : (d : ℝ) * (c / ((d : ℝ) + 1)) ≤ c := by
        rw [mul_div_assoc', div_le_iff₀ hd_pos]
        nlinarith
      exact mul_le_mul_of_nonneg_right hratio (norm_nonneg h)

/-- Continuity on a set of a finite sum of continuous functions. -/
private lemma continuousOn_sum_finset {α β ι : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} {t : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact h1.fun_add h2

/-- Scalar multivariable `C¹` criterion on an open set `Ω ⊆ EuclideanSpace k (Fin d)`: if all
coordinate partial derivatives exist and are continuous on `Ω`, then `g` is `ContDiffOn k 1 g Ω`. -/
theorem contDiffOn_one_of_continuousOn_partialDerivs {d : ℕ}
    {g : EuclideanSpace k (Fin d) → 𝕜} {Ω : Set (EuclideanSpace k (Fin d))} (hΩ : IsOpen Ω)
    (hdiff : ∀ i : Fin d, ∀ ξ ∈ Ω,
      DifferentiableAt k (fun t : k ↦ g (ξ + t • EuclideanSpace.single i (1 : k))) 0)
    (hcont : ∀ i : Fin d, ContinuousOn
      (fun ξ ↦ deriv (fun t : k ↦ g (ξ + t • EuclideanSpace.single i (1 : k))) 0) Ω) :
    ContDiffOn k 1 g Ω := by
  have hfderiv : ∀ ξ ∈ Ω, HasFDerivAt g
      (∑ i : Fin d,
        (EuclideanSpace.proj i : EuclideanSpace k (Fin d) →L[k] k).smulRight
          (deriv (fun t : k ↦ g (ξ + t • EuclideanSpace.single i (1 : k))) 0))
      ξ := fun ξ hξ ↦ hasFDerivAt_of_continuousOn_partialDerivs hΩ hdiff hcont hξ
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  refine ⟨fun ξ hξ ↦ (hfderiv ξ hξ).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  change ContDiffOn k 0 (fderiv k g) Ω
  rw [contDiffOn_clm_apply (n := 0)]
  intro v
  rw [contDiffOn_zero]
  have hsum_cont : ContinuousOn
      (fun ξ ↦ ∑ i : Fin d, (v i) •
        deriv (fun t : k ↦ g (ξ + t • EuclideanSpace.single i (1 : k))) 0) Ω :=
    continuousOn_sum_finset Finset.univ fun i _ ↦ continuousOn_const.smul (hcont i)
  refine hsum_cont.congr fun ξ hξ ↦ ?_
  rw [(hfderiv ξ hξ).fderiv]
  simp [ContinuousLinearMap.smulRight_apply]

end ScalarPartial

/-! ### Weak partial derivatives and continuous-partials criterion -/

section WeakPartials

variable {k 𝕜 E : Type*} [RCLike k] [RCLike 𝕜] [NormedAlgebra k 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

variable (k 𝕜) in
/-- The `i`-th weak partial derivative `D_i f(ξ₁) ∈ ((E')*, σ((E')*, E'))` of a map
`f : EuclideanSpace k (Fin d) → E`, defined as the weak directional derivative along the `i`-th
standard basis vector `EuclideanSpace.single i 1`. -/
noncomputable def weakPartialDeriv {d : ℕ} (f : EuclideanSpace k (Fin d) → E) (i : Fin d)
    (ξ₁ : EuclideanSpace k (Fin d)) : WeakAlgBidual 𝕜 E :=
  weakLineDeriv k 𝕜 f ξ₁ (EuclideanSpace.single i (1 : k))

/-- Definitional characterization of `weakPartialDeriv` as `weakLineDeriv` along the `i`-th
standard basis vector. -/
theorem weakPartialDeriv_def {d : ℕ} (f : EuclideanSpace k (Fin d) → E) (i : Fin d)
    (ξ₁ : EuclideanSpace k (Fin d)) :
    weakPartialDeriv k 𝕜 f i ξ₁ = weakLineDeriv k 𝕜 f ξ₁ (EuclideanSpace.single i (1 : k)) :=
  rfl

/-- Coordinate expansion of the weak Fréchet differential in terms of weak partial derivatives. -/
theorem WeaklyDiffAt.weakFDeriv_eq_sum_weakPartialDeriv {d : ℕ}
    {f : EuclideanSpace k (Fin d) → E} {ξ₁ : EuclideanSpace k (Fin d)}
    (hf : WeaklyDiffAt k 𝕜 f ξ₁) (ξ₂ : EuclideanSpace k (Fin d)) :
    weakFDeriv k 𝕜 f ξ₁ ξ₂ = ∑ i : Fin d, (ξ₂ i) • weakPartialDeriv k 𝕜 f i ξ₁ := by
  conv_lhs => rw [euclideanSpace_eq_sum_single ξ₂]
  rw [weakFDeriv_sum_dir]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weakFDeriv_smul_dir, weakPartialDeriv, hf.weakLineDeriv_eq_weakFDeriv]

/-- If `f : EuclideanSpace k (Fin d) → E` admits all weak partial derivatives over an open set `Ω`
and each weak partial derivative is continuous into `((E')*, σ((E')*, E'))`, then `f` is weakly
continuously differentiable over `Ω` and its weak differential satisfies the coordinate formula
`Df(ξ₁, ξ₂) = ∑ i, ξ₂ i • D_i f(ξ₁)`. -/
theorem weaklyContDiffOn_of_continuousOn_weakPartialDeriv {d : ℕ}
    {f : EuclideanSpace k (Fin d) → E} {Ω : Set (EuclideanSpace k (Fin d))} (hΩ : IsOpen Ω)
    (hdiff : ∀ i : Fin d, WeaklyDiffInDirOn k 𝕜 f Ω (EuclideanSpace.single i (1 : k)))
    (hcont : ∀ i : Fin d, ContinuousOn (weakPartialDeriv k 𝕜 f i) Ω) :
    WeaklyContDiffOn k 𝕜 f Ω ∧
      ∀ ξ₁ ∈ Ω, ∀ ξ₂ : EuclideanSpace k (Fin d),
        weakFDeriv k 𝕜 f ξ₁ ξ₂ = ∑ i : Fin d, (ξ₂ i) • weakPartialDeriv k 𝕜 f i ξ₁ := by
  have hwC1 : WeaklyContDiffOn k 𝕜 f Ω := by
    rw [weaklyContDiffOn_iff_forall_contDiffOn hΩ]
    intro φ
    refine contDiffOn_one_of_continuousOn_partialDerivs hΩ
      (fun i ξ hξ ↦ (weaklyDiffInDirAt_iff_forall_differentiableAt.mp (hdiff i ξ hξ)) φ) ?_
    intro i
    have hcont_φ : ContinuousOn (fun ξ ↦ weakPartialDeriv k 𝕜 f i ξ φ) Ω :=
      (WeakAlgBidual.continuousOn_iff.mp (hcont i)) φ
    refine hcont_φ.congr fun ξ hξ ↦ ?_
    exact ((hdiff i ξ hξ).weakLineDeriv_apply φ).symm
  exact ⟨hwC1, fun ξ₁ hξ₁ ξ₂ ↦ (hwC1.1 ξ₁ hξ₁).weakFDeriv_eq_sum_weakPartialDeriv ξ₂⟩

end WeakPartials

/-! ### Gâteaux differentiability within `(E')*` and upgrade to weak / strong `C¹` -/

section Gateaux

variable {k 𝕜 E : Type*} [RCLike k] [RCLike 𝕜] [NormedAlgebra k 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- Gâteaux differentiability over `Ω` within `(E')*` implies weak differentiability in every
coordinate basis direction `EuclideanSpace.single i 1`. -/
theorem GateauxDiffWithinAlgBidualOn.weaklyDiffInDirOn_single {d : ℕ}
    {f : EuclideanSpace k (Fin d) → E} {Ω : Set (EuclideanSpace k (Fin d))}
    (hg : GateauxDiffWithinAlgBidualOn k 𝕜 f Ω) (i : Fin d) :
    WeaklyDiffInDirOn k 𝕜 f Ω (EuclideanSpace.single i (1 : k)) :=
  fun ξ₁ hξ₁ ↦ hg ξ₁ hξ₁ (EuclideanSpace.single i (1 : k))

/-- If `f : EuclideanSpace k (Fin d) → E` is Gâteaux-differentiable over an open set `Ω` within
`(E')*` and its weak directional derivative `ξ₁ ↦ ∂_{ξ₁} f (ξ₂)` is continuous on `Ω` into
`((E')*, σ((E')*, E'))` for each fixed direction `ξ₂`, then `f` is weakly continuously
differentiable over `Ω` and its Gâteaux derivative coincides with its weak Fréchet differential. -/
theorem GateauxDiffWithinAlgBidualOn.weaklyContDiffOn_of_continuousOn_dir {d : ℕ}
    {f : EuclideanSpace k (Fin d) → E} {Ω : Set (EuclideanSpace k (Fin d))} (hΩ : IsOpen Ω)
    (hg : GateauxDiffWithinAlgBidualOn k 𝕜 f Ω)
    (hcont : ∀ ξ₂ : EuclideanSpace k (Fin d),
      ContinuousOn (fun ξ₁ ↦ weakLineDeriv k 𝕜 f ξ₁ ξ₂) Ω) :
    WeaklyContDiffOn k 𝕜 f Ω ∧
      ∀ ξ₁ ∈ Ω, ∀ ξ₂ : EuclideanSpace k (Fin d),
        weakLineDeriv k 𝕜 f ξ₁ ξ₂ = weakFDeriv k 𝕜 f ξ₁ ξ₂ := by
  have hw := (weaklyContDiffOn_of_continuousOn_weakPartialDeriv hΩ
    (fun i ↦ hg.weaklyDiffInDirOn_single i)
    (fun i ↦ hcont (EuclideanSpace.single i (1 : k)))).1
  exact ⟨hw, fun ξ₁ hξ₁ ξ₂ ↦ (hw.1 ξ₁ hξ₁).weakLineDeriv_eq_weakFDeriv ξ₂⟩

/-- If `f : EuclideanSpace k (Fin d) → E` is Gâteaux-differentiable over an open set `Ω` within
`(E')*` and its directional derivative `(ξ₁, ξ₂) ↦ ∂_{ξ₁} f (ξ₂)` is jointly continuous on
`Ω ×ˢ Set.univ` into `((E')*, σ((E')*, E'))`, then `f` is weakly continuously differentiable over
`Ω` and `weakLineDeriv k 𝕜 f ξ₁ ξ₂ = weakFDeriv k 𝕜 f ξ₁ ξ₂` for all `ξ₁ ∈ Ω`, `ξ₂`. -/
theorem GateauxDiffWithinAlgBidualOn.weaklyContDiffOn_and_eq_weakFDeriv {d : ℕ}
    {f : EuclideanSpace k (Fin d) → E} {Ω : Set (EuclideanSpace k (Fin d))} (hΩ : IsOpen Ω)
    (hg : GateauxDiffWithinAlgBidualOn k 𝕜 f Ω)
    (hcont : ContinuousOn
      (fun p : EuclideanSpace k (Fin d) × EuclideanSpace k (Fin d) ↦
        weakLineDeriv k 𝕜 f p.1 p.2)
      (Ω ×ˢ Set.univ)) :
    WeaklyContDiffOn k 𝕜 f Ω ∧
      ∀ ξ₁ ∈ Ω, ∀ ξ₂ : EuclideanSpace k (Fin d),
        weakLineDeriv k 𝕜 f ξ₁ ξ₂ = weakFDeriv k 𝕜 f ξ₁ ξ₂ := by
  refine hg.weaklyContDiffOn_of_continuousOn_dir hΩ fun ξ₂ ↦ ?_
  let g : EuclideanSpace k (Fin d) × EuclideanSpace k (Fin d) → WeakAlgBidual 𝕜 E :=
    fun p ↦ weakLineDeriv k 𝕜 f p.1 p.2
  change ContinuousOn (fun ξ₁ ↦ g (ξ₁, ξ₂)) Ω
  exact hcont.comp (continuousOn_id.prodMk continuousOn_const) fun ξ₁ hξ₁ ↦ ⟨hξ₁, mem_univ ξ₂⟩

/-- Helper linear map assembling a `k`-continuous linear map from partial derivatives in `E`. -/
private noncomputable def assembleCoordCLM {d : ℕ} [Module k E] [IsScalarTower k 𝕜 E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    (g : Fin d → EuclideanSpace k (Fin d) → E) (ξ₁ : EuclideanSpace k (Fin d)) :
    EuclideanSpace k (Fin d) →L[k] E :=
  have : ContinuousSMul k E := IsScalarTower.continuousSMul 𝕜
  ∑ i : Fin d, (EuclideanSpace.proj i : EuclideanSpace k (Fin d) →L[k] k).smulRight (g i ξ₁)

private lemma assembleCoordCLM_apply {d : ℕ} [Module k E] [IsScalarTower k 𝕜 E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    (g : Fin d → EuclideanSpace k (Fin d) → E) (ξ₁ ξ₂ : EuclideanSpace k (Fin d)) :
    assembleCoordCLM (𝕜 := 𝕜) g ξ₁ ξ₂ = ∑ i : Fin d, (ξ₂ i) • g i ξ₁ := by
  have : ContinuousSMul k E := IsScalarTower.continuousSMul 𝕜
  simp [assembleCoordCLM, ContinuousLinearMap.smulRight_apply]

private lemma evalAlgBidual_assembleCoordCLM {d : ℕ} [Module k E] [IsScalarTower k 𝕜 E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    (g : Fin d → EuclideanSpace k (Fin d) → E) (ξ₁ ξ₂ : EuclideanSpace k (Fin d)) :
    evalAlgBidual 𝕜 E (assembleCoordCLM (𝕜 := 𝕜) g ξ₁ ξ₂) =
      ∑ i : Fin d, (ξ₂ i) • evalAlgBidual 𝕜 E (g i ξ₁) := by
  rw [assembleCoordCLM_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext φ
  change φ ((ξ₂ i) • g i ξ₁) = (ξ₂ i) • φ (g i ξ₁)
  exact (φ.restrictScalars k).map_smul (ξ₂ i) (g i ξ₁)

private lemma continuousOn_assembleCoordCLM {d : ℕ} [Module k E] [IsScalarTower k 𝕜 E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    {g : Fin d → EuclideanSpace k (Fin d) → E} {Ω : Set (EuclideanSpace k (Fin d))}
    (hg : ∀ i : Fin d, ContinuousOn (g i) Ω) :
    ContinuousOn
      (fun p : EuclideanSpace k (Fin d) × EuclideanSpace k (Fin d) ↦
        assembleCoordCLM (𝕜 := 𝕜) g p.1 p.2)
      (Ω ×ˢ Set.univ) := by
  have : ContinuousSMul k E := IsScalarTower.continuousSMul 𝕜
  have hsum : ContinuousOn
      (fun p : EuclideanSpace k (Fin d) × EuclideanSpace k (Fin d) ↦
        ∑ i : Fin d, (p.2 i) • g i p.1)
      (Ω ×ˢ Set.univ) := by
    refine continuousOn_sum_finset Finset.univ fun i _ ↦ ?_
    have hcoord : ContinuousOn
        (fun p : EuclideanSpace k (Fin d) × EuclideanSpace k (Fin d) ↦ p.2 i)
        (Ω ×ˢ Set.univ) :=
      ((EuclideanSpace.proj i : EuclideanSpace k (Fin d) →L[k] k).continuous.comp
        continuous_snd).continuousOn
    have hgi : ContinuousOn
        (fun p : EuclideanSpace k (Fin d) × EuclideanSpace k (Fin d) ↦ g i p.1)
        (Ω ×ˢ Set.univ) :=
      (hg i).comp continuousOn_fst fun _ hp ↦ hp.1
    exact hcoord.smul hgi
  refine hsum.congr fun p _ ↦ ?_
  exact assembleCoordCLM_apply (𝕜 := 𝕜) g p.1 p.2

/-- **Gâteaux-to-strong `C¹` upgrade:** if `f : EuclideanSpace k (Fin d) → E` is
Gâteaux-differentiable over an open set `Ω` within `(E')*` and its weak directional derivatives are
realized by `G : EuclideanSpace k (Fin d) → EuclideanSpace k (Fin d) → E` continuous in the
basepoint `ξ₁ ∈ Ω` for each fixed direction `ξ₂` (with respect to the original topology of `E`),
then `f` is strongly continuously differentiable over `Ω`, its directional difference quotients
converge strongly in `E` to `G ξ₁ ξ₂`, and `G ξ₁ ξ₂` agrees with both the strong Fréchet derivative
and the weak differential. -/
theorem GateauxDiffWithinAlgBidualOn.lcsContDiffOn_and_eq {d : ℕ}
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [Module k E] [IsScalarTower k 𝕜 E] [IsScalarTower ℝ k E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T1Space E]
    {f : EuclideanSpace k (Fin d) → E} {Ω : Set (EuclideanSpace k (Fin d))} (hΩ : IsOpen Ω)
    (hg : GateauxDiffWithinAlgBidualOn k 𝕜 f Ω)
    {G : EuclideanSpace k (Fin d) → EuclideanSpace k (Fin d) → E}
    (hG_eq : ∀ ξ₁ ∈ Ω, ∀ ξ₂ : EuclideanSpace k (Fin d),
      evalAlgBidual 𝕜 E (G ξ₁ ξ₂) = weakLineDeriv k 𝕜 f ξ₁ ξ₂)
    (hG_cont : ∀ ξ₂ : EuclideanSpace k (Fin d), ContinuousOn (fun ξ₁ ↦ G ξ₁ ξ₂) Ω) :
    ∃ D : EuclideanSpace k (Fin d) → (EuclideanSpace k (Fin d) →L[k] E),
      (∀ ξ₁ ∈ Ω, HasLcsFDerivAt k f (D ξ₁) ξ₁) ∧
      ContinuousOn
        (fun p : EuclideanSpace k (Fin d) × EuclideanSpace k (Fin d) ↦ D p.1 p.2)
        (Ω ×ˢ Set.univ) ∧
      (∀ ξ₁ ∈ Ω, ∀ ξ₂ : EuclideanSpace k (Fin d), HasLcsLineDerivAt k f (D ξ₁ ξ₂) ξ₁ ξ₂) ∧
      (∀ ξ₁ ∈ Ω, ∀ ξ₂ : EuclideanSpace k (Fin d), G ξ₁ ξ₂ = D ξ₁ ξ₂) ∧
      (∀ ξ₁ ∈ Ω, ∀ ξ₂ : EuclideanSpace k (Fin d),
        evalAlgBidual 𝕜 E (D ξ₁ ξ₂) = weakFDeriv k 𝕜 f ξ₁ ξ₂) := by
  have : SeparatingDual 𝕜 E := separatingDual_of_t1Space 𝕜 E
  have : ContinuousSMul k E := IsScalarTower.continuousSMul 𝕜
  have hweak_cont : ∀ ξ₂ : EuclideanSpace k (Fin d),
      ContinuousOn (fun ξ₁ ↦ weakLineDeriv k 𝕜 f ξ₁ ξ₂) Ω := fun ξ₂ ↦
    ((evalAlgBidual 𝕜 E).continuous.comp_continuousOn (hG_cont ξ₂)).congr fun ξ₁ hξ₁ ↦
      (hG_eq ξ₁ hξ₁ ξ₂).symm
  obtain ⟨hw, hline_eq⟩ := hg.weaklyContDiffOn_of_continuousOn_dir hΩ hweak_cont
  let D : EuclideanSpace k (Fin d) → (EuclideanSpace k (Fin d) →L[k] E) :=
    assembleCoordCLM (𝕜 := 𝕜) (fun i ξ₁ ↦ G ξ₁ (EuclideanSpace.single i (1 : k)))
  have hD_eq : ∀ ξ₁ ∈ Ω, ∀ ξ₂ : EuclideanSpace k (Fin d),
      evalAlgBidual 𝕜 E (D ξ₁ ξ₂) = weakFDeriv k 𝕜 f ξ₁ ξ₂ := by
    intro ξ₁ hξ₁ ξ₂
    rw [evalAlgBidual_assembleCoordCLM, (hw.1 ξ₁ hξ₁).weakFDeriv_eq_sum_weakPartialDeriv]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [weakPartialDeriv, hG_eq ξ₁ hξ₁ (EuclideanSpace.single i (1 : k))]
  have hD_cont : ContinuousOn
      (fun p : EuclideanSpace k (Fin d) × EuclideanSpace k (Fin d) ↦ D p.1 p.2)
      (Ω ×ˢ Set.univ) :=
    continuousOn_assembleCoordCLM (𝕜 := 𝕜) fun i ↦ hG_cont (EuclideanSpace.single i (1 : k))
  have hstrong : ∀ ξ₁ ∈ Ω, HasLcsFDerivAt k f (D ξ₁) ξ₁ := fun ξ₁ hξ₁ ↦
    hasLcsFDerivAt_of_weaklyDiffOn_continuousOn hΩ hw.1 hD_eq hD_cont hξ₁
  refine ⟨D, hstrong, hD_cont,
    fun ξ₁ hξ₁ ξ₂ ↦ (hstrong ξ₁ hξ₁).hasLcsLineDerivAt ξ₂,
    fun ξ₁ hξ₁ ξ₂ ↦ ?_, hD_eq⟩
  apply evalAlgBidual_injective (𝕜 := 𝕜)
  rw [hG_eq ξ₁ hξ₁ ξ₂, hline_eq ξ₁ hξ₁ ξ₂, hD_eq ξ₁ hξ₁ ξ₂]

end Gateaux

/-! ### Equivalent characterizations of continuous differentiability -/

section TFAECharacterization

variable {k 𝕜 E : Type*} [RCLike k] [RCLike 𝕜] [NormedAlgebra k 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [Module k E] [IsScalarTower k 𝕜 E] [IsScalarTower ℝ k E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E]

/-- **Equivalent characterizations of continuous differentiability:** on an open subset `Ω` of
`EuclideanSpace k (Fin d)`, the following five properties of `f : EuclideanSpace k (Fin d) → E`
are equivalent:

1. `f` is strongly continuously differentiable over `Ω` (`LcsContDiffOn k f Ω`).
2. `f` is weakly differentiable over `Ω` and its weak differential is realized by a jointly
   continuous family `D : Ω × k^d → E` of continuous `k`-linear maps.
3. `f` has `E`-valued continuous weak partial derivatives `D_i f : Ω → E` for every `i : Fin d`.
4. `f` is Gâteaux-differentiable over `Ω` within `(E')*` with `E`-valued directional derivatives
   continuous in the basepoint `ξ₁ ∈ Ω` for each fixed direction `ξ₂`.
5. `f` is strongly Gâteaux-differentiable over `Ω` in `E` with directional derivatives continuous
   in the basepoint `ξ₁ ∈ Ω` for each fixed direction `ξ₂`. -/
theorem lcsContDiffOn_tfae {d : ℕ}
    {f : EuclideanSpace k (Fin d) → E} {Ω : Set (EuclideanSpace k (Fin d))} (hΩ : IsOpen Ω) :
    List.TFAE
      [ LcsContDiffOn k f Ω,
        WeaklyDiffOn k 𝕜 f Ω ∧
          ∃ D : EuclideanSpace k (Fin d) → (EuclideanSpace k (Fin d) →L[k] E),
            (∀ ξ ∈ Ω, ∀ v : EuclideanSpace k (Fin d),
              evalAlgBidual 𝕜 E (D ξ v) = weakFDeriv k 𝕜 f ξ v) ∧
            ContinuousOn
              (fun p : EuclideanSpace k (Fin d) × EuclideanSpace k (Fin d) ↦ D p.1 p.2)
              (Ω ×ˢ Set.univ),
        ∀ i : Fin d,
          WeaklyDiffInDirOn k 𝕜 f Ω (EuclideanSpace.single i (1 : k)) ∧
            ∃ g : EuclideanSpace k (Fin d) → E,
              (∀ ξ ∈ Ω, evalAlgBidual 𝕜 E (g ξ) = weakPartialDeriv k 𝕜 f i ξ) ∧
              ContinuousOn g Ω,
        GateauxDiffWithinAlgBidualOn k 𝕜 f Ω ∧
          ∃ G : EuclideanSpace k (Fin d) → EuclideanSpace k (Fin d) → E,
            (∀ ξ₁ ∈ Ω, ∀ ξ₂ : EuclideanSpace k (Fin d),
              evalAlgBidual 𝕜 E (G ξ₁ ξ₂) = weakLineDeriv k 𝕜 f ξ₁ ξ₂) ∧
            ∀ ξ₂ : EuclideanSpace k (Fin d), ContinuousOn (fun ξ₁ ↦ G ξ₁ ξ₂) Ω,
        ∃ G : EuclideanSpace k (Fin d) → EuclideanSpace k (Fin d) → E,
          (∀ ξ₁ ∈ Ω, ∀ ξ₂ : EuclideanSpace k (Fin d),
            HasLcsLineDerivAt k f (G ξ₁ ξ₂) ξ₁ ξ₂) ∧
          ∀ ξ₂ : EuclideanSpace k (Fin d), ContinuousOn (fun ξ₁ ↦ G ξ₁ ξ₂) Ω ] := by
  have : ContinuousSMul k E := IsScalarTower.continuousSMul 𝕜
  tfae_have 1 ↔ 2 := lcsContDiffOn_iff_weaklyDiffOn_continuousOn_evalAlgBidual hΩ
  tfae_have 1 → 5 := by
    rintro ⟨D, hD, hD_cont⟩
    refine ⟨fun ξ₁ ξ₂ ↦ D ξ₁ ξ₂, fun ξ₁ hξ₁ ξ₂ ↦ (hD ξ₁ hξ₁).hasLcsLineDerivAt ξ₂, fun ξ₂ ↦ ?_⟩
    exact hD_cont.comp (continuousOn_id.prodMk continuousOn_const) fun ξ₁ hξ₁ ↦ ⟨hξ₁, mem_univ ξ₂⟩
  tfae_have 5 → 4 := by
    rintro ⟨G, hG, hG_cont⟩
    have hg : GateauxDiffWithinAlgBidualOn k 𝕜 f Ω := fun ξ₁ hξ₁ ξ₂ ↦
      ⟨evalAlgBidual 𝕜 E (G ξ₁ ξ₂), (hG ξ₁ hξ₁ ξ₂).hasWeakLineDerivAt⟩
    refine ⟨hg, G, fun ξ₁ hξ₁ ξ₂ ↦ ?_, hG_cont⟩
    exact ((hG ξ₁ hξ₁ ξ₂).hasWeakLineDerivAt.weakLineDeriv_eq).symm
  tfae_have 4 → 3 := by
    rintro ⟨hg, G, hG_eq, hG_cont⟩ i
    refine ⟨hg.weaklyDiffInDirOn_single i, fun ξ₁ ↦ G ξ₁ (EuclideanSpace.single i (1 : k)),
      fun ξ₁ hξ₁ ↦ hG_eq ξ₁ hξ₁ (EuclideanSpace.single i (1 : k)),
      hG_cont (EuclideanSpace.single i (1 : k))⟩
  tfae_have 3 → 2 := by
    intro h3
    have hdiff : ∀ i : Fin d, WeaklyDiffInDirOn k 𝕜 f Ω (EuclideanSpace.single i (1 : k)) :=
      fun i ↦ (h3 i).1
    choose g hg_eq hg_cont using fun i ↦ (h3 i).2
    have hweak_cont : ∀ i : Fin d, ContinuousOn (weakPartialDeriv k 𝕜 f i) Ω := fun i ↦
      ((evalAlgBidual 𝕜 E).continuous.comp_continuousOn (hg_cont i)).congr fun ξ hξ ↦
        (hg_eq i ξ hξ).symm
    obtain ⟨hw, hsum⟩ := weaklyContDiffOn_of_continuousOn_weakPartialDeriv hΩ hdiff hweak_cont
    let D : EuclideanSpace k (Fin d) → (EuclideanSpace k (Fin d) →L[k] E) :=
      assembleCoordCLM (𝕜 := 𝕜) g
    refine ⟨hw.1, D, fun ξ hξ v ↦ ?_, continuousOn_assembleCoordCLM (𝕜 := 𝕜) hg_cont⟩
    rw [evalAlgBidual_assembleCoordCLM, hsum ξ hξ v]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg ((v i) • ·) (hg_eq i ξ hξ)
  tfae_finish

end TFAECharacterization

end LocallyConvex
