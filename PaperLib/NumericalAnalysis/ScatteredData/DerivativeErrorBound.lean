module

public import PaperLib.NumericalAnalysis.ScatteredData.PowerFunctionBound

import PaperLib.Analysis.PositiveDefinite.Aronszajn
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Derivative Polynomial Reproduction and Smooth-Kernel Native-Space Error Bounds

Local multivariate polynomial reproduction of differential functionals, higher-order Fréchet
regularity of Hilbert and Kolmogorov feature maps, minimum-norm smooth extensions from restricted
reproducing kernel Hilbert spaces, and native-space partial-derivative interpolation error bounds:

1. **Hahn–Banach linear-functional reproduction and local polynomial derivative reproduction
   (`Submodule`, `RadialBasis`)**: reproduction of bounded linear functionals on norming sets
   (`Submodule.exists_linearFunctional_weights_of_isNormingOn`), directional and multi-index
   derivative invariance of `RadialBasis.euclideanPolySubspace`, iterated Markov inequalities on
   Euclidean reference cones, uniform $O(h^{-|\beta|})$ local polynomial derivative reproduction on
   bounded interior-cone domains, and exact derivative matching of `RadialBasis.taylorPolyWithin`.
2. **Smoothness of Hilbert feature maps and restricted RKHS extensions
   (`RKHS`, `Matrix.PosSemidef`)**: $C^m$ regularity of Hilbert feature maps with $C^{2m}$ Gram
   kernels (`RKHS.contDiff_hilbertFeature_of_inner_contDiff`), Kolmogorov feature regularity
   (`Matrix.PosSemidef.contDiff_kolmogorovFeature`), reproducing derivative formulas
   $D^\alpha f(w) = \langle f, D^\alpha \Phi_K(w) \rangle$, and global $C^m(\mathbb{R}^d)$
   minimum-norm extension from compact subsets (`RKHS.exists_smooth_extension_of_restrict_kernel`).
3. **Smooth-kernel native-space derivative interpolation error bounds (`RKHS`)**: simultaneous
   $O(h_{X, \Psi}^{p + 1 - |\beta|})$ and $O(h_{X, \Psi}^{p + 1 - |\beta| - d / 2})$ fill-distance
   error bounds for within-domain partial derivatives $D_\Psi^\beta (s - v)$ ($0 \le |\beta| \le
   p + 1$) on compact convex domains with nonempty interior, first-order Fréchet gradient bounds,
   Gaussian kernel specialization, and a concrete non-vacuity witness on $[0, 1]^d$.

## Main declarations

* `Submodule.exists_linearFunctional_weights_of_isNormingOn`
* `RadialBasis.fderiv_apply_mem_euclideanPolySubspace_sub_one`,
  `RadialBasis.fderiv_apply_mem_euclideanPolySubspace`,
  `RadialBasis.coordinateDeriv_mem_euclideanPolySubspace`,
  `RadialBasis.multiDerivWithin_univ_mem_euclideanPolySubspace`,
  `RadialBasis.exists_multiDerivWithin_le_supNormOn_referenceCone`,
  `RadialBasis.exists_localPolyDerivReproduction_uniform_of_interiorCone`,
  `RadialBasis.exists_localPolyDerivReproduction_of_interiorCone`
* `RadialBasis.taylorPolyWithin_eq_univ`, `RadialBasis.iteratedFDeriv_taylorPolyWithin_self`,
  `RadialBasis.multiDerivWithin_taylorPolyWithin_self`,
  `RadialBasis.multiDerivWithin_univ_taylorPolyWithin_self`
* `RKHS.contDiff_hilbertFeature_of_inner_contDiff`,
  `Matrix.PosSemidef.contDiff_kolmogorovFeature`, `Matrix.PosSemidef.contDiff_rkhs_apply`,
  `Matrix.PosSemidef.coordinateDeriv_rkhs_eq_inner`,
  `Matrix.PosSemidef.multiDerivWithin_univ_rkhs_eq_inner`,
  `RKHS.exists_smooth_extension_of_restrict_kernel`
* `RKHS.exists_multiDerivWithin_sub_le_fillDistance`,
  `RKHS.exists_fderivWithin_norm_sub_le_fillDistance`,
  `RKHS.exists_multiDerivWithin_sub_le_fillDistance_gaussian`,
  `RKHS.exists_multiDerivWithin_sub_le_fillDistance_gaussian_Icc_pi`
-/

public section

open Set Function Filter MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace Topology ContDiff ENNReal

/-! ### 1. Linear-Functional Reproduction and Local Polynomial Derivative Reproduction -/

namespace Submodule

/-- **Hahn–Banach Linear-Functional Reproduction on Norming Sets**: if a finite nonempty node
family `x : ι → Ω` is a norming family for `V ≤ (Ω → ℝ)` on `K ⊆ Ω` with constant `c`, and
`L : V →ₗ[ℝ] ℝ` satisfies `|L p| ≤ B * Shepard.supNormOn K p.1` for all `p : V` (`0 ≤ B`), then
there exist weights `u : ι → ℝ` reproducing `L` from node evaluations with `∑ j, |u j| ≤ c * B`. -/
theorem exists_linearFunctional_weights_of_isNormingOn {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    {V : Submodule ℝ (Ω → ℝ)} {K : Set Ω} {x : ι → Ω} {c B : ℝ}
    (hnorm : V.IsNormingOn K x c) (hB : 0 ≤ B) (L : V →ₗ[ℝ] ℝ)
    (hL : ∀ p : V, |L p| ≤ B * Shepard.supNormOn K p.1) :
    ∃ u : ι → ℝ, (∀ p : V, ∑ j, u j * p.1 (x j) = L p) ∧ ∑ j, |u j| ≤ c * B := by
  classical
  let E := PiLp ⊤ (fun _ : ι ↦ ℝ)
  let T : V →ₗ[ℝ] E :=
    { toFun := fun p ↦ WithLp.toLp ⊤ (fun j ↦ p.1 (x j)), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  have hcB : 0 ≤ c * B := mul_nonneg hnorm.1.le hB
  have hL_le : ∀ p : V, |L p| ≤ (c * B) * ‖T p‖ := fun p ↦ by
    have hsup_le : sSup (Set.range fun j ↦ |p.1 (x j)|) ≤ ‖T p‖ := by
      refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨j, rfl⟩
      have hj := PiLp.norm_apply_le (T p) j
      rwa [PiLp.toLp_apply, Real.norm_eq_abs] at hj
    calc |L p| ≤ B * Shepard.supNormOn K p.1 := hL p
      _ ≤ B * (c * sSup (Set.range fun j ↦ |p.1 (x j)|)) :=
          mul_le_mul_of_nonneg_left (hnorm.2 p.1 p.2).2 hB
      _ ≤ B * (c * ‖T p‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsup_le hnorm.1.le) hB
      _ = (c * B) * ‖T p‖ := by ring
  have hwell : ∀ (p : V) (y : LinearMap.range T), T p = y.1 → L p = L y.2.choose := fun p y hTp ↦ by
    have hsub : T (p - y.2.choose) = 0 := by rw [map_sub, hTp, y.2.choose_spec, sub_self]
    have habs : |L (p - y.2.choose)| ≤ 0 := by simpa [hsub] using hL_le (p - y.2.choose)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by rwa [map_sub] at habs))
  let φ₀ : LinearMap.range T →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ L y.2.choose
      map_add' := fun y₁ y₂ ↦ (hwell (y₁.2.choose + y₂.2.choose) (y₁ + y₂)
        (by rw [map_add, y₁.2.choose_spec, y₂.2.choose_spec]; rfl)).symm.trans (map_add L _ _)
      map_smul' := fun r y ↦ (hwell (r • y.2.choose) (r • y)
        (by rw [map_smul, y.2.choose_spec]; rfl)).symm.trans (map_smul L r _) }
  let φ : StrongDual ℝ (LinearMap.range T) := φ₀.mkContinuous (c * B) fun y ↦ by
    have hy : ‖T y.2.choose‖ = ‖y‖ := by rw [y.2.choose_spec]; rfl
    simpa [φ₀, Real.norm_eq_abs, hy] using hL_le y.2.choose
  obtain ⟨Λ, hΛ_ext, hΛ_norm_eq⟩ := exists_extension_norm_eq (LinearMap.range T) φ
  have hΛ_norm : ‖Λ‖ ≤ c * B := hΛ_norm_eq.trans_le (φ₀.mkContinuous_norm_le hcB _)
  let e : ι → E := fun j ↦ WithLp.toLp ⊤ (Pi.single j 1)
  let u : ι → ℝ := fun j ↦ Λ (e j)
  have hdecomp : ∀ v : ι → ℝ, WithLp.toLp ⊤ v = ∑ j : ι, v j • e j := fun v ↦ by
    apply (WithLp.linearEquiv ⊤ ℝ (ι → ℝ)).injective; ext j; simp [e, Pi.single_apply]
  refine ⟨u, fun p ↦ ?_, ?_⟩
  · have hTp : T p = ∑ j : ι, p.1 (x j) • e j := hdecomp fun j ↦ p.1 (x j)
    have hext : Λ (T p) = L p := by
      rw [hΛ_ext ⟨T p, ⟨p, rfl⟩⟩]; exact (hwell p ⟨T p, ⟨p, rfl⟩⟩ rfl).symm
    calc ∑ j : ι, u j * p.1 (x j)
        = ∑ j : ι, p.1 (x j) * Λ (e j) := Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ = Λ (∑ j : ι, p.1 (x j) • e j) := by simp [map_sum, map_smul]
      _ = L p := by rw [← hTp, hext]
  · let σf : ι → ℝ := fun j ↦ if 0 ≤ u j then 1 else -1
    let σ : E := WithLp.toLp ⊤ σf
    have hσ_norm : ‖σ‖ ≤ 1 := by
      rw [PiLp.norm_eq_ciSup]; refine ciSup_le fun j ↦ ?_
      change |σf j| ≤ 1; dsimp only [σf]; split_ifs <;> norm_num
    have hΛσ : Λ σ = ∑ j : ι, |u j| := by
      rw [show σ = ∑ j : ι, σf j • e j from hdecomp σf, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul]; change σf j * u j = |u j|; dsimp only [σf]
      split_ifs with hu
      · rw [one_mul, abs_of_nonneg hu]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hu)]
    calc ∑ j : ι, |u j| = Λ σ := hΛσ.symm
      _ ≤ ‖Λ σ‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ ‖Λ‖ * ‖σ‖ := Λ.le_opNorm σ
      _ ≤ c * B := by simpa using mul_le_mul hΛ_norm hσ_norm (norm_nonneg σ) hcB

end Submodule

namespace RadialBasis

private lemma fderiv_euclideanMonomial_mem {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ∀ (deg : ℕ) {α : Fin d → ℕ}, ∑ j : Fin d, α j = deg →
      (fun x ↦ fderiv ℝ (euclideanMonomial d α) x v) ∈ euclideanPolySubspace d (deg - 1)
  | 0, α, hα => by
      have hα0 : α = 0 := funext fun j ↦ Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hα.le)
      subst hα0
      have h1 : euclideanMonomial d 0 = fun _ ↦ (1 : ℝ) := funext (euclideanMonomial_zero_index d)
      simpa [h1] using const_mem_euclideanPolySubspace d 0 0
  | n + 1, α, hα => by
      classical
      obtain ⟨i, hi_pos⟩ : ∃ i : Fin d, 0 < α i := by
        by_contra! hall
        have h0 : ∑ j : Fin d, α j = 0 :=
          Finset.sum_eq_zero fun j _ ↦ Nat.eq_zero_of_le_zero (hall j)
        omega
      let β : Fin d → ℕ := Function.update α i (α i - 1)
      have hα_split : α = Pi.single i 1 + β := by
        ext j; by_cases hj : j = i
        · subst hj; simp [β]; omega
        · simp [β, hj]
      have hβ_sum : ∑ j : Fin d, β j = n := by
        have hsum := congrArg (fun f : Fin d → ℕ ↦ ∑ j : Fin d, f j) hα_split
        have hs1 : ∑ j : Fin d, (Pi.single i 1 : Fin d → ℕ) j = 1 := by simp [Pi.single_apply]
        simp only [Pi.add_apply, Finset.sum_add_distrib, hs1] at hsum
        omega
      have hfac : euclideanMonomial d α = (fun y ↦ y i) * euclideanMonomial d β := by
        ext y; rw [hα_split, euclideanMonomial_add_index, euclideanMonomial_single_one]; rfl
      have hlin_mem : (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) ∈ euclideanPolySubspace d 1 := by
        rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) = euclideanMonomial d (Pi.single i 1) from
          funext fun y ↦ (euclideanMonomial_single_one d i y).symm]
        exact euclideanMonomial_mem_euclideanPolySubspace (by simp)
      have hβ_mem : euclideanMonomial d β ∈ euclideanPolySubspace d n :=
        euclideanMonomial_mem_euclideanPolySubspace hβ_sum.le
      have hβ_diff : Differentiable ℝ (euclideanMonomial d β) :=
        (contDiff_euclideanMonomial d β (1 : ℕ)).differentiable one_ne_zero
      have hfd : (fun x ↦ fderiv ℝ (euclideanMonomial d α) x v) =
          (fun x ↦ x i) * (fun x ↦ fderiv ℝ (euclideanMonomial d β) x v) +
            v i • euclideanMonomial d β := by
        ext x
        have hproj_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) x :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
        rw [hfac, fderiv_mul hproj_diff (hβ_diff x)]
        have hp : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) x v = v i :=
          congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L v)
            (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.fderiv
        simp [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hp, mul_comm]
      rw [hfd, Nat.add_sub_cancel]
      refine (euclideanPolySubspace d n).add_mem ?_ ((euclideanPolySubspace d n).smul_mem _ hβ_mem)
      rcases n with _ | m
      · have hβ0 : β = 0 := funext fun j ↦ Nat.eq_zero_of_le_zero
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hβ_sum.le)
        have h1 : euclideanMonomial d β = fun _ ↦ (1 : ℝ) := by
          rw [hβ0]; exact funext (euclideanMonomial_zero_index d)
        have hzero : (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) *
            (fun x ↦ fderiv ℝ (euclideanMonomial d β) x v) = 0 := by ext x; simp [h1]
        rw [hzero]; exact zero_mem _
      · simpa [Nat.add_comm 1 m] using
          mul_mem_euclideanPolySubspace hlin_mem (fderiv_euclideanMonomial_mem v (m + 1) hβ_sum)

/-- Directional differentiation along any vector `v : EuclideanSpace ℝ (Fin d)` maps
`euclideanPolySubspace d p` into `euclideanPolySubspace d (p - 1)`. -/
theorem fderiv_apply_mem_euclideanPolySubspace_sub_one {d p : ℕ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ euclideanPolySubspace d p)
    (v : EuclideanSpace ℝ (Fin d)) :
    (fun x ↦ fderiv ℝ q x v) ∈ euclideanPolySubspace d (p - 1) := by
  rw [euclideanPolySubspace_def] at hq
  induction hq using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨α, rfl⟩ := hu
    exact monotone_euclideanPolySubspace d (Nat.sub_le_sub_right α.2 1)
      (fderiv_euclideanMonomial_mem v (∑ j, α.1 j) rfl)
  | zero =>
    have h0 : (fun x ↦ fderiv ℝ (0 : EuclideanSpace ℝ (Fin d) → ℝ) x v) = 0 := by ext x; simp
    rw [h0]; exact zero_mem _
  | add u₁ u₂ hu₁ hu₂ ih₁ ih₂ =>
    have hd₁ : Differentiable ℝ u₁ := (contDiff_of_mem_euclideanPolySubspace
      (euclideanPolySubspace_def d p ▸ hu₁) (1 : ℕ)).differentiable one_ne_zero
    have hd₂ : Differentiable ℝ u₂ := (contDiff_of_mem_euclideanPolySubspace
      (euclideanPolySubspace_def d p ▸ hu₂) (1 : ℕ)).differentiable one_ne_zero
    have hadd : (fun x ↦ fderiv ℝ (u₁ + u₂) x v) =
        (fun x ↦ fderiv ℝ u₁ x v) + (fun x ↦ fderiv ℝ u₂ x v) := by
      ext x; rw [fderiv_add (hd₁ x) (hd₂ x)]; rfl
    rw [hadd]; exact (euclideanPolySubspace d (p - 1)).add_mem ih₁ ih₂
  | smul c u hu ih =>
    have hd : Differentiable ℝ u := (contDiff_of_mem_euclideanPolySubspace
      (euclideanPolySubspace_def d p ▸ hu) (1 : ℕ)).differentiable one_ne_zero
    have hsmul : (fun x ↦ fderiv ℝ (c • u) x v) = c • (fun x ↦ fderiv ℝ u x v) := by
      ext x; rw [fderiv_const_smul (hd x)]; rfl
    rw [hsmul]; exact (euclideanPolySubspace d (p - 1)).smul_mem c ih

/-- `euclideanPolySubspace d p` is invariant under directional differentiation along any vector
`v : EuclideanSpace ℝ (Fin d)`. -/
theorem fderiv_apply_mem_euclideanPolySubspace {d p : ℕ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ euclideanPolySubspace d p)
    (v : EuclideanSpace ℝ (Fin d)) :
    (fun x ↦ fderiv ℝ q x v) ∈ euclideanPolySubspace d p :=
  monotone_euclideanPolySubspace d (Nat.sub_le p 1)
    (fderiv_apply_mem_euclideanPolySubspace_sub_one hq v)

/-- `euclideanPolySubspace d p` is invariant under iterated coordinate partial derivatives
`TauCeti.coordinateDeriv α`. -/
theorem coordinateDeriv_mem_euclideanPolySubspace {d p : ℕ} (α : List (Fin d))
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ euclideanPolySubspace d p) :
    TauCeti.coordinateDeriv α q ∈ euclideanPolySubspace d p := by
  induction α with
  | nil => rwa [TauCeti.coordinateDeriv_nil]
  | cons j js ih =>
    rw [funext (TauCeti.coordinateDeriv_cons j js q)]
    exact fderiv_apply_mem_euclideanPolySubspace ih (EuclideanSpace.single j 1)

/-- `euclideanPolySubspace d p` is invariant under global multi-index partial derivatives
`multiDerivWithin Set.univ β`. -/
theorem multiDerivWithin_univ_mem_euclideanPolySubspace {d p k : ℕ} (β : MultiIndex d k)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ euclideanPolySubspace d p) :
    (fun x ↦ multiDerivWithin Set.univ β q x) ∈ euclideanPolySubspace d p := by
  have heq : (fun x ↦ multiDerivWithin Set.univ β q x) =
      TauCeti.coordinateDeriv (List.ofFn (multiIndexWord β)) q := funext fun x ↦
    multiDerivWithin_eq_coordinateDeriv uniqueDiffOn_univ β
      (contDiff_of_mem_euclideanPolySubspace hq k) (Set.mem_univ x)
  rw [heq]; exact coordinateDeriv_mem_euclideanPolySubspace _ hq

private lemma fderiv_norm_le_supNormOn_cone {d deg : ℕ} [NeZero d] {θ M : ℝ}
    (hM_nonneg : 0 ≤ M)
    (hM_ref : ∀ q ∈ euclideanPolySubspace d deg,
      ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2,
        ‖fderiv ℝ q u‖ ≤
          M * Shepard.supNormOn (Metric.euclideanCone 0 (EuclideanSpace.single 0 1) θ 1) q)
    (z : EuclideanSpace ℝ (Fin d)) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ = 1)
    {r : ℝ} (hr : 0 < r) {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : q ∈ euclideanPolySubspace d deg)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ Metric.closedBall z (2 * r)) :
    ‖fderiv ℝ q w‖ ≤ (M / r) * Shepard.supNormOn (Metric.euclideanCone z ξ θ r) q := by
  let Q := Metric.coneAxisIsometry 0 ξ
  let qRef : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ q (r • Q u + z)
  have hqRef_mem : qRef ∈ euclideanPolySubspace d deg :=
    comp_linearMap_add_mem_euclideanPolySubspace hq (r • Q.toLinearEquiv.toLinearMap) z
  let A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    r⁻¹ • Q.symm.toLinearIsometry.toContinuousLinearMap
  have hA_norm : ‖A‖ ≤ r⁻¹ := A.opNorm_le_bound (inv_nonneg.mpr hr.le) fun v ↦ by
    simp [A, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ A y - A z
  have hgy : ∀ y, g y = r⁻¹ • Q.symm (y - z) := fun y ↦ by simp [g, A, map_sub, smul_sub]
  have hq_eq : q = qRef ∘ g := by
    ext y; simp [qRef, hgy y, mul_inv_cancel₀ hr.ne', smul_smul]
  have hqRef_diff : DifferentiableAt ℝ qRef (g w) :=
    ((contDiff_of_mem_euclideanPolySubspace hqRef_mem (1 : ℕ)).differentiable one_ne_zero) (g w)
  have hfderiv : fderiv ℝ q w = (fderiv ℝ qRef (g w)).comp A := by
    conv_lhs => rw [hq_eq]
    exact (hqRef_diff.hasFDerivAt.comp w ((A.hasFDerivAt (x := w)).sub_const (A z))).fderiv
  have hgw_mem : g w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right, hgy w, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le), Q.symm.norm_map]
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    exact (mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hr.le)).trans_eq (by field_simp [hr.ne'])
  have hsup_eq : Shepard.supNormOn (Metric.euclideanCone 0 (EuclideanSpace.single 0 1) θ 1) qRef =
      Shepard.supNormOn (Metric.euclideanCone z ξ θ r) q := by
    rw [← Metric.image_euclideanCone_coneAxisIsometry z 0 hξ θ hr, Shepard.supNormOn_def,
      Shepard.supNormOn_def, Set.image_image]
    congr 1; ext u; dsimp only [Q, qRef]; simp [add_comm]
  calc ‖fderiv ℝ q w‖ = ‖(fderiv ℝ qRef (g w)).comp A‖ := by rw [hfderiv]
    _ ≤ ‖fderiv ℝ qRef (g w)‖ * ‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (M * Shepard.supNormOn (Metric.euclideanCone 0 (EuclideanSpace.single 0 1) θ 1) qRef) *
          r⁻¹ := mul_le_mul (hM_ref qRef hqRef_mem (g w) hgw_mem) hA_norm (norm_nonneg _)
          (mul_nonneg hM_nonneg (Shepard.supNormOn_nonneg _ _))
    _ = (M / r) * Shepard.supNormOn (Metric.euclideanCone z ξ θ r) q := by
        rw [hsup_eq, div_eq_mul_inv]; ring

private lemma supNormOn_coordinateDeriv_le_cone {d deg : ℕ} [NeZero d] {θ M : ℝ}
    (hM_nonneg : 0 ≤ M)
    (hM_ref : ∀ q ∈ euclideanPolySubspace d deg,
      ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2,
        ‖fderiv ℝ q u‖ ≤
          M * Shepard.supNormOn (Metric.euclideanCone 0 (EuclideanSpace.single 0 1) θ 1) q)
    (z : EuclideanSpace ℝ (Fin d)) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ = 1)
    {r : ℝ} (hr : 0 < r) (α : List (Fin d))
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ euclideanPolySubspace d deg) :
    Shepard.supNormOn (Metric.euclideanCone z ξ θ r) (TauCeti.coordinateDeriv α q) ≤
      (M / r) ^ α.length * Shepard.supNormOn (Metric.euclideanCone z ξ θ r) q := by
  let K := Metric.euclideanCone z ξ θ r
  have hK_ne : K.Nonempty := ⟨z, Metric.self_mem_euclideanCone z ξ θ hr.le⟩
  induction α with
  | nil => simp
  | cons j js ih =>
    let q' := TauCeti.coordinateDeriv js q
    have hq'_mem : q' ∈ euclideanPolySubspace d deg :=
      coordinateDeriv_mem_euclideanPolySubspace _ hq
    rw [Shepard.supNormOn_def]; refine csSup_le (hK_ne.image _) ?_
    rintro _ ⟨w, hwK, rfl⟩
    have hw_ball : w ∈ Metric.closedBall z (2 * r) := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hwK.1.trans (by linarith)
    have hstep := fderiv_norm_le_supNormOn_cone hM_nonneg hM_ref z hξ hr hq'_mem hw_ball
    have happ : |TauCeti.coordinateDeriv (j :: js) q w| ≤ ‖fderiv ℝ q' w‖ := by
      rw [TauCeti.coordinateDeriv_cons, ← Real.norm_eq_abs]
      simpa using (fderiv ℝ q' w).le_opNorm (EuclideanSpace.single j 1)
    calc |TauCeti.coordinateDeriv (j :: js) q w| ≤ ‖fderiv ℝ q' w‖ := happ
      _ ≤ (M / r) * Shepard.supNormOn K q' := hstep
      _ ≤ (M / r) * ((M / r) ^ js.length * Shepard.supNormOn K q) :=
          mul_le_mul_of_nonneg_left ih (div_nonneg hM_nonneg hr.le)
      _ = (M / r) ^ (j :: js).length * Shepard.supNormOn K q := by
          simp [List.length_cons, pow_succ']; ring

/-- **Iterated Markov inequality on the Euclidean reference cone**: for `d ≥ 1`, `p : ℕ`, and
`θ ∈ (0, π / 2)`, there exists `M₁ > 0` depending only on `(d, p, θ)` such that for every `k : ℕ`,
every `β : MultiIndex d k`, and every `q ∈ euclideanPolySubspace d p`,
`Shepard.supNormOn C₀ (multiDerivWithin Set.univ β q) ≤ M₁ ^ k * Shepard.supNormOn C₀ q` on the
unit reference cone `C₀ = Metric.euclideanCone 0 (EuclideanSpace.single 0 1) θ 1`. -/
theorem exists_multiDerivWithin_le_supNormOn_referenceCone (d p : ℕ) [NeZero d] {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ∃ M₁ > 0, ∀ (k : ℕ) (β : MultiIndex d k), ∀ q ∈ euclideanPolySubspace d p,
      Shepard.supNormOn (Metric.euclideanCone 0 (EuclideanSpace.single 0 1) θ 1)
        (multiDerivWithin Set.univ β q) ≤
          M₁ ^ k *
            Shepard.supNormOn (Metric.euclideanCone 0 (EuclideanSpace.single 0 1) θ 1) q := by
  obtain ⟨M₁, hM₁_pos, hM₁_ref⟩ := exists_fderiv_norm_le_supNormOn_referenceCone d p hθ
  refine ⟨M₁, hM₁_pos, fun k β q hq ↦ ?_⟩
  have heq : multiDerivWithin Set.univ β q =
      TauCeti.coordinateDeriv (List.ofFn (multiIndexWord β)) q := funext fun x ↦
    multiDerivWithin_eq_coordinateDeriv uniqueDiffOn_univ β
      (contDiff_of_mem_euclideanPolySubspace hq k) (Set.mem_univ x)
  rw [heq]
  simpa using supNormOn_coordinateDeriv_le_cone hM₁_pos.le hM₁_ref 0
    (by simp : ‖EuclideanSpace.single (0 : Fin d) (1 : ℝ)‖ = 1) zero_lt_one
    (List.ofFn (multiIndexWord β)) hq

/-- **Domain-Uniform Local Polynomial Derivative Reproduction on Bounded Interior-Cone Domains**:
for `d ≥ 1`, `p k : ℕ`, `0 < R`, and `θ ∈ (0, π / 2)`, there exist constants `h₀ > 0`, `C₂ > 0`,
and `Ck > 0` depending only on `(d, p, k, R, θ)` such that for every bounded domain
`Ω ⊆ EuclideanSpace ℝ (Fin d)` satisfying `Metric.HasInteriorConeCondition R θ Ω`, every finite
nonempty node family `x : ι → EuclideanSpace ℝ (Fin d)` with
`h := Metric.fillDistance (Set.range x) Ω ≤ h₀`, every `z ∈ Ω`, and every `β : MultiIndex d k`,
there exist weights `u : ι → ℝ` reproducing `multiDerivWithin Set.univ β q z` for all
`q ∈ euclideanPolySubspace d p` with `h ^ k * ∑ j, |u j| ≤ Ck` and active support inside
`Metric.ball z (C₂ * h)`. -/
theorem exists_localPolyDerivReproduction_uniform_of_interiorCone (d p k : ℕ) [NeZero d]
    {R : ℝ} (hR : 0 < R) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ∃ h₀ > 0, ∃ C₂ > 0, ∃ Ck > 0,
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))},
        Metric.HasInteriorConeCondition R θ Ω →
        Bornology.IsBounded Ω →
        ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → EuclideanSpace ℝ (Fin d)),
          Metric.fillDistance (Set.range x) Ω ≤ h₀ →
          ∀ z ∈ Ω, ∀ β : MultiIndex d k,
            ∃ u : ι → ℝ,
              (∀ q ∈ euclideanPolySubspace d p,
                ∑ j, u j * q (x j) = multiDerivWithin Set.univ β q z) ∧
              (Metric.fillDistance (Set.range x) Ω) ^ k * ∑ j, |u j| ≤ Ck ∧
              (∀ j, u j ≠ 0 →
                x j ∈ Metric.ball z (C₂ * Metric.fillDistance (Set.range x) Ω)) := by
  obtain ⟨M, hM_pos, hM_ref⟩ := exists_fderiv_norm_le_supNormOn_referenceCone d p hθ
  let C₀ : ℝ := max (2 * M) 1
  have hC₀_ge_one : 1 ≤ C₀ := le_max_right _ _
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀_ge_one
  have hMC₀ : M / C₀ ≤ 1 / 2 := by rw [div_le_iff₀ hC₀_pos]; linarith [le_max_left (2 * M) 1]
  let h₀ : ℝ := R / C₀
  let C₂ : ℝ := 2 * C₀ + 1
  let Ck : ℝ := 2 * (M / C₀) ^ k
  refine ⟨h₀, div_pos hR hC₀_pos, C₂, by positivity, Ck, by positivity, ?_⟩
  intro Ω hΩ hbdd ι _ _ x hh_le z hz β
  classical
  set h := Metric.fillDistance (Set.range x) Ω
  have hh_pos : 0 < h := Metric.fillDistance_pos_of_hasInteriorConeCondition hΩ hbdd ⟨z, hz⟩ x
  set r := C₀ * h
  have hr_pos : 0 < r := mul_pos hC₀_pos hh_pos
  have hr_le_R : r ≤ R :=
    (mul_le_mul_of_nonneg_left hh_le hC₀_pos.le).trans_eq (mul_div_cancel₀ R hC₀_pos.ne')
  have hh_le_r : h ≤ r := by simpa using mul_le_mul_of_nonneg_right hC₀_ge_one hh_pos.le
  obtain ⟨ξ, hξ, hcone_R⟩ := hΩ.2.2 z hz
  let K := Metric.euclideanCone z ξ θ r
  have hK_sub_Ω : K ⊆ Ω := (Metric.euclideanCone_mono_radius z ξ θ hr_le_R).trans hcone_R
  have hz_mem_K : z ∈ K := Metric.self_mem_euclideanCone z ξ θ hr_pos.le
  have hK_ne : K.Nonempty := ⟨z, hz_mem_K⟩
  have hK_comp : IsCompact K := Metric.isCompact_euclideanCone z ξ θ r
  have hexists_near : ∀ w ∈ Ω, ∃ j : ι, ‖x j - w‖ ≤ h := fun w hw ↦ by
    obtain ⟨_, ⟨j, rfl⟩, hy_dist⟩ :=
      (Set.finite_range x).isCompact.exists_infDist_eq_dist (Set.range_nonempty x) w
    refine ⟨j, ?_⟩; rw [norm_sub_rev, ← dist_eq_norm, ← hy_dist]
    exact Metric.le_fillDistance_of_mem hbdd hw
  let S : Finset ι := Finset.univ.filter fun j : ι ↦ ‖x j - z‖ ≤ 2 * r
  have hS_ne : S.Nonempty := by
    obtain ⟨j₀, hj₀⟩ := hexists_near z hz
    exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, by linarith⟩⟩
  have _ : Nonempty S := hS_ne.to_subtype
  have hnorm_K : (euclideanPolySubspace d p).IsNormingOn K (fun j : S ↦ x j.1) 2 := by
    refine ⟨by norm_num, fun q hq ↦ ?_⟩
    have hq_cont : Continuous q := continuous_of_mem_euclideanPolySubspace hq
    have hbdd_K : BddAbove ((fun y ↦ |q y|) '' K) := (hK_comp.image hq_cont.abs).bddAbove
    refine ⟨hbdd_K, ?_⟩
    obtain ⟨wstar, hwstar_K, hwstar_max⟩ := hK_comp.exists_isMaxOn hK_ne hq_cont.abs.continuousOn
    have hsup_eq : Shepard.supNormOn K q = |q wstar| := le_antisymm
      (by rw [Shepard.supNormOn_def]; refine csSup_le (hK_ne.image _) ?_
          rintro _ ⟨y, hy, rfl⟩; exact hwstar_max hy)
      (Shepard.abs_le_supNormOn hbdd_K hwstar_K)
    obtain ⟨jstar, hjstar_dist⟩ := hexists_near wstar (hK_sub_Ω hwstar_K)
    have hwstar_ball : wstar ∈ Metric.closedBall z (2 * r) := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hwstar_K.1.trans (by linarith)
    have hjstar_norm : ‖x jstar - z‖ ≤ 2 * r :=
      (by rw [show x jstar - z = (x jstar - wstar) + (wstar - z) by abel]
          exact (norm_add_le _ _).trans ((add_le_add hjstar_dist hwstar_K.1).trans (by linarith)))
    let jS : S := ⟨jstar, Finset.mem_filter.mpr ⟨Finset.mem_univ jstar, hjstar_norm⟩⟩
    have hjstar_ball : x jstar ∈ Metric.closedBall z (2 * r) := by
      rwa [Metric.mem_closedBall, dist_eq_norm]
    have hq_diff : ∀ y ∈ Metric.closedBall z (2 * r), DifferentiableAt ℝ q y := fun y _ ↦
      ((contDiff_of_mem_euclideanPolySubspace hq (1 : ℕ)).differentiable one_ne_zero) y
    have hmvt := (convex_closedBall z (2 * r)).norm_image_sub_le_of_norm_fderiv_le hq_diff
      (fun w hw ↦ fderiv_norm_le_supNormOn_cone hM_pos.le hM_ref z hξ hr_pos hq hw)
      hjstar_ball hwstar_ball
    rw [Real.norm_eq_abs, norm_sub_rev] at hmvt
    have hdiff_le : |q wstar - q (x jstar)| ≤ (1 / 2) * Shepard.supNormOn K q := by
      calc |q wstar - q (x jstar)| ≤ ((M / r) * Shepard.supNormOn K q) * ‖x jstar - wstar‖ := hmvt
        _ ≤ ((M / r) * Shepard.supNormOn K q) * h := mul_le_mul_of_nonneg_left hjstar_dist
            (mul_nonneg (div_nonneg hM_pos.le hr_pos.le) (Shepard.supNormOn_nonneg _ _))
        _ = (M / C₀) * Shepard.supNormOn K q := by dsimp [r]; field_simp [hC₀_pos.ne', hh_pos.ne']
        _ ≤ (1 / 2) * Shepard.supNormOn K q :=
            mul_le_mul_of_nonneg_right hMC₀ (Shepard.supNormOn_nonneg _ _)
    have hsup_le_node : Shepard.supNormOn K q ≤ 2 * |q (x jstar)| := by
      have htri : |q wstar| ≤ |q (x jstar)| + |q wstar - q (x jstar)| := by
        simpa using abs_add_le (q (x jstar)) (q wstar - q (x jstar))
      rw [← hsup_eq] at htri; linarith
    exact hsup_le_node.trans (mul_le_mul_of_nonneg_left
      (le_csSup (Set.finite_range _).bddAbove ⟨jS, rfl⟩) (by norm_num))
  let L : euclideanPolySubspace d p →ₗ[ℝ] ℝ :=
    { toFun := fun q ↦ multiDerivWithin Set.univ β q.1 z
      map_add' := fun q₁ q₂ ↦ by
        have h₁ := contDiff_of_mem_euclideanPolySubspace q₁.2 k
        have h₂ := contDiff_of_mem_euclideanPolySubspace q₂.2 k
        change multiDerivWithin Set.univ β (q₁.1 + q₂.1) z = _
        have hadd_cd : ContDiff ℝ k (q₁.1 + q₂.1) := h₁.add h₂
        rw [multiDerivWithin_eq_iteratedFDeriv uniqueDiffOn_univ β hadd_cd (Set.mem_univ z),
          multiDerivWithin_eq_iteratedFDeriv uniqueDiffOn_univ β h₁ (Set.mem_univ z),
          multiDerivWithin_eq_iteratedFDeriv uniqueDiffOn_univ β h₂ (Set.mem_univ z),
          iteratedFDeriv_add_apply h₁.contDiffAt h₂.contDiffAt]; rfl
      map_smul' := fun c q ↦ by
        have hq := contDiff_of_mem_euclideanPolySubspace q.2 k
        change multiDerivWithin Set.univ β (c • q.1) z = _
        have hsmul_cd : ContDiff ℝ k (c • q.1) := hq.const_smul c
        rw [multiDerivWithin_eq_iteratedFDeriv uniqueDiffOn_univ β hsmul_cd (Set.mem_univ z),
          multiDerivWithin_eq_iteratedFDeriv uniqueDiffOn_univ β hq (Set.mem_univ z),
          iteratedFDeriv_const_smul_apply hq.contDiffAt]; simp }
  have hL_bound : ∀ q : euclideanPolySubspace d p,
      |L q| ≤ (M / r) ^ k * Shepard.supNormOn K q.1 := fun q ↦ by
    have hcd := coordinateDeriv_mem_euclideanPolySubspace (List.ofFn (multiIndexWord β)) q.2
    have hcont := continuous_of_mem_euclideanPolySubspace hcd
    have heval : L q = TauCeti.coordinateDeriv (List.ofFn (multiIndexWord β)) q.1 z :=
      multiDerivWithin_eq_coordinateDeriv uniqueDiffOn_univ β
        (contDiff_of_mem_euclideanPolySubspace q.2 k) (Set.mem_univ z)
    have hcone := supNormOn_coordinateDeriv_le_cone hM_pos.le hM_ref z hξ hr_pos
      (List.ofFn (multiIndexWord β)) q.2
    rw [List.length_ofFn] at hcone
    exact (heval ▸ Shepard.abs_le_supNormOn (hK_comp.image hcont.abs).bddAbove hz_mem_K).trans hcone
  obtain ⟨uS, huS_repro, huS_l1⟩ :=
    Submodule.exists_linearFunctional_weights_of_isNormingOn hnorm_K (by positivity) L hL_bound
  let u : ι → ℝ := fun j ↦ if hj : j ∈ S then uS ⟨j, hj⟩ else 0
  have hsum_S : ∀ F : S → ℝ, (∑ j : ι, if hj : j ∈ S then F ⟨j, hj⟩ else 0) = ∑ j : S, F j :=
    fun F ↦ by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
      have h2 : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ S),
          (if hj : j ∈ S then F ⟨j, hj⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
      rw [h2, add_zero]
      exact Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Subtype.ext rfl⟩)
        (fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2])
  refine ⟨u, fun q hq ↦ ?_, ?_, fun j huj ↦ ?_⟩
  · calc ∑ j : ι, u j * q (x j)
        = ∑ j : ι, if hj : j ∈ S then uS ⟨j, hj⟩ * q (x j) else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by dsimp [u]; split_ifs <;> simp
      _ = ∑ j : S, uS j * q (x j.1) := hsum_S fun j ↦ uS j * q (x j.1)
      _ = multiDerivWithin Set.univ β q z := huS_repro ⟨q, hq⟩
  · have hl1 : (∑ j : ι, |u j|) = ∑ j : S, |uS j| :=
      (Finset.sum_congr rfl fun j _ ↦ by dsimp [u]; split_ifs <;> simp).trans
        (hsum_S fun j ↦ |uS j|)
    calc h ^ k * ∑ j : ι, |u j| = h ^ k * ∑ j : S, |uS j| := by rw [hl1]
      _ ≤ h ^ k * (2 * (M / r) ^ k) := mul_le_mul_of_nonneg_left huS_l1 (pow_nonneg hh_pos.le k)
      _ = Ck := by
          dsimp [Ck, r]
          rw [show M / (C₀ * h) = (M / C₀) / h from div_mul_eq_div_div M C₀ h, div_pow]
          field_simp [hh_pos.ne']
  · have hjS : j ∈ S := by by_contra hnot; exact huj (by simp [u, hnot])
    have hj_le : ‖x j - z‖ ≤ 2 * r := (Finset.mem_filter.mp hjS).2
    rw [Metric.mem_ball, dist_eq_norm]; dsimp [C₂, r]; linarith

/-- **Local Polynomial Derivative Reproduction on Bounded Interior-Cone Domains**: specialization
of `exists_localPolyDerivReproduction_uniform_of_interiorCone` to a fixed bounded interior-cone
domain `Ω`. -/
theorem exists_localPolyDerivReproduction_of_interiorCone {d : ℕ} [NeZero d] (p k : ℕ) {R θ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Metric.HasInteriorConeCondition R θ Ω)
    (hbdd : Bornology.IsBounded Ω) :
    ∃ h₀ > 0, ∃ C₂ > 0, ∃ Ck > 0,
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → EuclideanSpace ℝ (Fin d)),
        Metric.fillDistance (Set.range x) Ω ≤ h₀ →
        ∀ z ∈ Ω, ∀ β : MultiIndex d k,
          ∃ u : ι → ℝ,
            (∀ q ∈ euclideanPolySubspace d p,
              ∑ j, u j * q (x j) = multiDerivWithin Set.univ β q z) ∧
            (Metric.fillDistance (Set.range x) Ω) ^ k * ∑ j, |u j| ≤ Ck ∧
            (∀ j, u j ≠ 0 →
              x j ∈ Metric.ball z (C₂ * Metric.fillDistance (Set.range x) Ω)) := by
  obtain ⟨h₀, hh₀, C₂, hC₂, Ck, hCk, huni⟩ :=
    exists_localPolyDerivReproduction_uniform_of_interiorCone d p k hΩ.1 hΩ.2.1
  exact ⟨h₀, hh₀, C₂, hC₂, Ck, hCk, fun x hh z hz β ↦ huni hΩ hbdd x hh z hz β⟩

/-! ### 2. Exact Derivative Matching for Multivariate Taylor Polynomials -/

/-- On any `UniqueDiffOn` domain `Ψ`, the within-domain Taylor polynomial `taylorPolyWithin p Ψ y g`
of a globally $C^p$ function `g` at `y ∈ Ψ` agrees globally with `taylorPolyWithin p Set.univ y g`.
-/
theorem taylorPolyWithin_eq_univ {d p : ℕ} {Ψ : Set (EuclideanSpace ℝ (Fin d))}
    (hU : UniqueDiffOn ℝ Ψ) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ p g)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Ψ) :
    taylorPolyWithin p Ψ y g = taylorPolyWithin p Set.univ y g := by
  ext w; simp only [taylorPolyWithin_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : (j : WithTop ℕ∞) ≤ p := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [iteratedFDerivWithin_univ,
    iteratedFDerivWithin_eq_iteratedFDeriv hU (hg.of_le hj_le).contDiffAt hy]

/-- At the expansion center `y ∈ Ψ` of a convex domain `Ψ` with nonempty interior, every iterated
Fréchet derivative of `taylorPolyWithin p Ψ y g` of order `k ≤ p` recovers
`iteratedFDerivWithin ℝ k g Ψ y` whenever `ContDiffOn ℝ p g Ψ`. -/
theorem iteratedFDeriv_taylorPolyWithin_self {d p k : ℕ} (hk : k ≤ p)
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ Ψ) (hint : (interior Ψ).Nonempty)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiffOn ℝ p g Ψ)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Ψ) :
    iteratedFDeriv ℝ k (taylorPolyWithin p Ψ y g) y = iteratedFDerivWithin ℝ k g Ψ y := by
  let E := EuclideanSpace ℝ (Fin d)
  let q : FormalMultilinearSeries ℝ E ℝ := fun j ↦
    if j ≤ p then (j.factorial : ℝ)⁻¹ • iteratedFDerivWithin ℝ j g Ψ y else 0
  have hfps : HasFiniteFPowerSeriesOnBall (taylorPolyWithin p Ψ y g) q y (p + 1) ⊤ := by
    apply HasFiniteFPowerSeriesOnBall.mk' _ ENNReal.zero_lt_top
    · intro w _; rw [taylorPolyWithin_def]
      refine (Finset.sum_congr rfl fun j hj ↦ ?_).symm
      simp [q, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), add_sub_cancel_left]
    · intro j hj; simp [q, show ¬ j ≤ p by omega]
  ext v
  rw [hfps.toHasFPowerSeriesOnBall.iteratedFDeriv_eq_sum_of_completeSpace v]
  simp only [q, hk, ↓reduceIte, _root_.smul_apply, smul_eq_mul]
  have hsymm : ∀ σ : Equiv.Perm (Fin k),
      iteratedFDerivWithin ℝ k g Ψ y (fun r ↦ v (σ r)) = iteratedFDerivWithin ℝ k g Ψ y v :=
    fun σ ↦ iteratedFDerivWithin_perm_eq hconv hint hg (by exact_mod_cast hk) hy v σ
  have hne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  simp_rw [hsymm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- At the expansion center `y ∈ Ψ` of a convex domain `Ψ` with nonempty interior, every global
multi-index partial derivative `multiDerivWithin Set.univ β` of `taylorPolyWithin p Ψ y g` of total
order `k ≤ p` equals `multiDerivWithin Ψ β g y`. -/
theorem multiDerivWithin_taylorPolyWithin_self {d p k : ℕ} (hk : k ≤ p)
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hconv : Convex ℝ Ψ) (hint : (interior Ψ).Nonempty)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiffOn ℝ p g Ψ)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Ψ) (β : MultiIndex d k) :
    multiDerivWithin Set.univ β (taylorPolyWithin p Ψ y g) y = multiDerivWithin Ψ β g y := by
  rw [multiDerivWithin_eq_iteratedFDeriv uniqueDiffOn_univ β
      (contDiff_of_mem_euclideanPolySubspace (taylorPolyWithin_mem_euclideanPolySubspace p Ψ y g) k)
      (Set.mem_univ y),
    iteratedFDeriv_taylorPolyWithin_self hk hconv hint hg hy, multiDerivWithin_def]

/-- Global `Set.univ` specialization of `multiDerivWithin_taylorPolyWithin_self`. -/
theorem multiDerivWithin_univ_taylorPolyWithin_self {d p k : ℕ} (hk : k ≤ p)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ p g)
    (y : EuclideanSpace ℝ (Fin d)) (β : MultiIndex d k) :
    multiDerivWithin Set.univ β (taylorPolyWithin p Set.univ y g) y =
      multiDerivWithin Set.univ β g y :=
  multiDerivWithin_taylorPolyWithin_self hk convex_univ
    ⟨0, by simp⟩ hg.contDiffOn (Set.mem_univ y) β

end RadialBasis

/-! ### 3. Smoothness of Hilbert Feature Maps and Restricted RKHS Extensions -/

namespace RKHS

private lemma hasFDerivAt_of_hasDerivAt_single_continuous {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : EuclideanSpace ℝ (Fin d) → F}
    {Φ_part : Fin d → EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hderiv : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun t : ℝ ↦ Φ (y + t • EuclideanSpace.single i 1)) (Φ_part i y) 0)
    (hcont : ∀ i : Fin d, ContinuousAt (Φ_part i) x) :
    HasFDerivAt Φ (∑ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (Φ_part i x)) x := by
  let E := EuclideanSpace ℝ (Fin d)
  let L : E →L[ℝ] F := ∑ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (Φ_part i x)
  let truncVec : ℕ → E → E := fun k h ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < k), h j • EuclideanSpace.single j (1 : ℝ)
  have htrunc_zero : ∀ h : E, truncVec 0 h = 0 := fun h ↦ by simp [truncVec]
  have htrunc_full : ∀ h : E, truncVec d h = h := fun h ↦ by
    have hfilt : Finset.univ.filter (fun j : Fin d ↦ j.1 < d) = Finset.univ :=
      Finset.filter_eq_self.mpr fun j _ ↦ j.2
    have heq : truncVec d h = ∑ j : Fin d, h j • EuclideanSpace.single j (1 : ℝ) := by
      dsimp only [truncVec]; rw [hfilt]
    rw [heq]; ext j; simp [Pi.single_apply]
  have htrunc_step : ∀ (i : Fin d) (h : E),
      truncVec (i.1 + 1) h = truncVec i.1 h + h i • EuclideanSpace.single i (1 : ℝ) := fun i h ↦ by
    have hfilt : Finset.univ.filter (fun j : Fin d ↦ j.1 < i.1 + 1) =
        insert i (Finset.univ.filter (fun j : Fin d ↦ j.1 < i.1)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).symm.imp Fin.ext id,
        fun hj ↦ hj.elim (fun heq ↦ by subst heq; exact Nat.lt_succ_self _) Nat.lt_succ_of_lt⟩
    dsimp only [truncVec]; rw [hfilt, Finset.sum_insert (by simp), add_comm]
  have hinter_norm : ∀ (i : Fin d) (h : E) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
      ‖truncVec i.1 h + (t * h i) • EuclideanSpace.single i (1 : ℝ)‖ ≤ ‖h‖ := fun i h {t} ht ↦ by
    let w : E := truncVec i.1 h + (t * h i) • EuclideanSpace.single i (1 : ℝ)
    change ‖w‖ ≤ ‖h‖; rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun l _ ↦ ?_)
    have hcoord : ‖w l‖ ≤ ‖h l‖ := by
      have hwl : w l = (if l < i then h l else 0) + (if l = i then t * h i else 0) := by
        change (WithLp.linearEquiv 2 ℝ (Fin d → ℝ) w) l = _
        simp [w, truncVec, map_add, map_sum, map_smul, Pi.single_apply]
      rw [hwl]; by_cases hlt : l < i
      · simp [hlt, show l ≠ i from ne_of_lt hlt]
      · by_cases heq : l = i
        · subst heq; simp only [hlt, ↓reduceIte, zero_add, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg ht.1]
          exact mul_le_of_le_one_left (abs_nonneg _) ht.2
        · simp [hlt, heq]
    exact pow_le_pow_left₀ (norm_nonneg _) hcoord 2
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let η : ℝ := ε / ((d : ℝ) + 1)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  have hnhds : (⋂ i : Fin d, {z : E | dist (Φ_part i z) (Φ_part i x) < η}) ∈ 𝓝 x :=
    Filter.iInter_mem.mpr fun i ↦ (Metric.tendsto_nhds.mp (hcont i)) η hη_pos
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hnhds
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ_pos] with h hh_ball
  have hh_lt : ‖h‖ < δ := by simpa using hh_ball
  have htele : Φ (x + h) - Φ x - L h = ∑ i : Fin d,
      (Φ (x + truncVec (i.1 + 1) h) - Φ (x + truncVec i.1 h) - h i • Φ_part i x) := by
    let term : ℕ → F := fun k ↦ Φ (x + truncVec (k + 1) h) - Φ (x + truncVec k h)
    have hsum_phi : (∑ i : Fin d, term i.1) = Φ (x + h) - Φ x := by
      rw [Fin.sum_univ_eq_sum_range term d]
      dsimp only [term]
      rw [Finset.sum_range_sub (fun k ↦ Φ (x + truncVec k h)) d, htrunc_full h, htrunc_zero h,
        add_zero]
    have hL_apply : L h = ∑ i : Fin d, h i • Φ_part i x := by
      dsimp only [L]; rw [_root_.sum_apply]; rfl
    rw [Finset.sum_sub_distrib, hsum_phi, hL_apply]
  have hstep_le : ∀ i : Fin d,
      ‖Φ (x + truncVec (i.1 + 1) h) - Φ (x + truncVec i.1 h) - h i • Φ_part i x‖ ≤ η * ‖h‖ := by
    intro i
    let y : E := x + truncVec i.1 h
    let c : ℝ := h i
    let γ : ℝ → F := fun t ↦ Φ (y + (t * c) • EuclideanSpace.single i (1 : ℝ)) -
      (t * c) • Φ_part i x
    have hγ_diff : γ 1 - γ 0 =
        Φ (x + truncVec (i.1 + 1) h) - Φ (x + truncVec i.1 h) - h i • Φ_part i x := by
      simp only [γ, y, c, htrunc_step i h, ← add_assoc, one_mul, zero_mul, zero_smul, add_zero,
        sub_zero]
      exact sub_right_comm _ _ _
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ
        (c • (Φ_part i (y + (t * c) • EuclideanSpace.single i (1 : ℝ)) - Φ_part i x)) t := by
      intro t
      let yt : E := y + (t * c) • EuclideanSpace.single i (1 : ℝ)
      have haff : HasDerivAt (fun s : ℝ ↦ (s - t) * c) c t := by
        simpa using ((hasDerivAt_id t).sub_const t).mul_const c
      have h0 : (t - t) * c = 0 := by ring
      have hcomp := (h0 ▸ hderiv i yt).scomp t haff
      change HasDerivAt (fun s : ℝ ↦ Φ (yt + ((s - t) * c) • EuclideanSpace.single i (1 : ℝ)))
        (c • Φ_part i yt) t at hcomp
      have hcomp_eq : (fun s : ℝ ↦ Φ (yt + ((s - t) * c) • EuclideanSpace.single i (1 : ℝ))) =
          fun s : ℝ ↦ Φ (y + (s * c) • EuclideanSpace.single i (1 : ℝ)) := by
        ext s; dsimp only [yt]; rw [add_assoc, ← add_smul]
        exact congrArg (fun r : ℝ ↦ Φ (y + r • EuclideanSpace.single i (1 : ℝ))) (by ring)
      rw [hcomp_eq] at hcomp
      have hlin : HasDerivAt (fun s : ℝ ↦ (s * c) • Φ_part i x) (c • Φ_part i x) t := by
        simpa using ((hasDerivAt_id t).mul_const c).smul_const (Φ_part i x)
      exact (hcomp.sub hlin).congr_deriv (smul_sub c _ _).symm
    have hγ_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖c • (Φ_part i (y + (t * c) • EuclideanSpace.single i (1 : ℝ)) - Φ_part i x)‖ ≤
          η * ‖h‖ := fun t ht ↦ by
      let yt : E := y + (t * c) • EuclideanSpace.single i (1 : ℝ)
      have hyt_dist : yt ∈ Metric.ball x δ := by
        rw [Metric.mem_ball, dist_eq_norm, show yt - x =
          truncVec i.1 h + (t * h i) • EuclideanSpace.single i (1 : ℝ) by dsimp [yt, y, c]; abel]
        exact (hinter_norm i h ht).trans_lt hh_lt
      have hyt_mem : dist (Φ_part i yt) (Φ_part i x) < η :=
        Set.mem_iInter.mp (hδ_ball hyt_dist) i
      rw [dist_eq_norm] at hyt_mem
      have hφ_lt : ‖Φ_part i yt - Φ_part i x‖ ≤ η := hyt_mem.le
      have hc_le : |c| ≤ ‖h‖ := by simpa [c, Real.norm_eq_abs] using PiLp.norm_apply_le h i
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hc_le hφ_lt (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hγ_deriv t).hasDerivWithinAt) hγ_bound
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    simpa [hγ_diff] using hmvt
  rw [htele]
  calc ‖∑ i : Fin d,
        (Φ (x + truncVec (i.1 + 1) h) - Φ (x + truncVec i.1 h) - h i • Φ_part i x)‖
      ≤ ∑ i : Fin d,
          ‖Φ (x + truncVec (i.1 + 1) h) - Φ (x + truncVec i.1 h) - h i • Φ_part i x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, η * ‖h‖ := Finset.sum_le_sum fun i _ ↦ hstep_le i
    _ = (d : ℝ) * (η * ‖h‖) := by simp [nsmul_eq_mul]
    _ ≤ ε * ‖h‖ := by
        have hd_le : (d : ℝ) * η ≤ ε := by
          dsimp [η]; rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
        exact (mul_assoc (d : ℝ) η ‖h‖).symm.trans_le
          (mul_le_mul_of_nonneg_right hd_le (norm_nonneg h))

private lemma slope_add_smul_eq_integral_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf : Differentiable ℝ f) (v : E)
    (hc : Continuous fun z : E ↦ fderiv ℝ f z v) (y : E) {s : ℝ} (hs : s ≠ 0) :
    s⁻¹ * (f (y + s • v) - f y) = ∫ η in (0 : ℝ)..1, fderiv ℝ f (y + (η * s) • v) v := by
  have hderiv : ∀ η ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ ↦ f (y + (τ * s) • v)) (s * fderiv ℝ f (y + (η * s) • v) v) η := by
    intro η _
    have hline : HasDerivAt (fun τ : ℝ ↦ y + (τ * s) • v) (s • v) η := by
      simpa using (((hasDerivAt_id η).mul_const s).smul_const v).const_add y
    refine ((hf _).hasFDerivAt.comp_hasDerivAt η hline).congr_deriv ?_
    rw [map_smul, smul_eq_mul]
  have hint : IntervalIntegrable (fun η : ℝ ↦ s * fderiv ℝ f (y + (η * s) • v) v) volume 0 1 :=
    (show Continuous fun η : ℝ ↦ s * fderiv ℝ f (y + (η * s) • v) v by fun_prop).intervalIntegrable
      0 1
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [one_mul, zero_mul, zero_smul, add_zero, intervalIntegral.integral_const_mul] at heq
  rw [← heq, inv_mul_cancel_left₀ hs]

private lemma continuous_double_unit_integral {d : ℕ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : Continuous (Function.uncurry G)) (i j : Fin d)
    (x y : EuclideanSpace ℝ (Fin d)) :
    Continuous fun p : ℝ × ℝ ↦ ∫ η in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1,
      G (x + (θ * p.1) • EuclideanSpace.single i (1 : ℝ))
        (y + (η * p.2) • EuclideanSpace.single j (1 : ℝ)) := by
  let e_i := EuclideanSpace.single i (1 : ℝ)
  let e_j := EuclideanSpace.single j (1 : ℝ)
  have h1 : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ ↦
      G (x + (q.2 * q.1.1) • e_i) (y + (q.1.2.2 * q.1.2.1) • e_j) := by
    change Continuous (Function.uncurry G ∘ fun q : (ℝ × ℝ × ℝ) × ℝ ↦
      (x + (q.2 * q.1.1) • e_i, y + (q.1.2.2 * q.1.2.1) • e_j))
    fun_prop
  have hF₁ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun q : ℝ × ℝ × ℝ ↦ fun θ : ℝ ↦
      G (x + (θ * q.1) • e_i) (y + (q.2.2 * q.2.1) • e_j)) h1 0 1
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun p : ℝ × ℝ ↦ fun η : ℝ ↦ ∫ θ in (0 : ℝ)..1,
      G (x + (θ * p.1) • e_i) (y + (η * p.2) • e_j))
    (hF₁.comp (by fun_prop : Continuous fun r : (ℝ × ℝ) × ℝ ↦ (r.1.1, r.1.2, r.2))) 0 1

/-- **Smoothness of Hilbert Feature Maps**: if `Φ : EuclideanSpace ℝ (Fin d) → H₀` into a real
Hilbert space `H₀` satisfies `⟪Φ a, Φ b⟫_ℝ = K a b` for all `a, b` where `Function.uncurry K` is
of class $C^{2m}$, then `Φ` is of class $C^m$. -/
theorem contDiff_hilbertFeature_of_inner_contDiff {d m : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    {Φ : EuclideanSpace ℝ (Fin d) → H₀}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hinner : ∀ a b, ⟪Φ a, Φ b⟫_ℝ = K a b)
    (hK : ContDiff ℝ (2 * m : ℕ) (Function.uncurry K)) :
    ContDiff ℝ m Φ := by
  induction m generalizing Φ K with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
    intro a; rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hKc : Continuous (Function.uncurry K) := hK.continuous
    have hd : Tendsto (fun b ↦ K b b) (𝓝 a) (𝓝 (K a a)) :=
      (hKc.comp (continuous_id.prodMk continuous_id)).tendsto a
    have ho : Tendsto (fun b ↦ K b a) (𝓝 a) (𝓝 (K a a)) :=
      (hKc.comp (continuous_id.prodMk (continuous_const (y := a)))).tendsto a
    have hsq : Tendsto (fun b ↦ ‖Φ b - Φ a‖ ^ 2) (𝓝 a) (𝓝 0) := by
      have heq : (fun b ↦ ‖Φ b - Φ a‖ ^ 2) = fun b ↦ K b b - 2 * K b a + K a a := funext fun b ↦ by
        rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          hinner b b, hinner b a, hinner a a]
      rw [heq]; convert (hd.sub (ho.const_mul 2)).add_const (K a a) using 2; ring
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
  | succ m ih =>
    let E := EuclideanSpace ℝ (Fin d)
    let e : Fin d → E := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    let K₂ : Fin d → E → E → ℝ := fun j a b ↦ TauCeti.coordinateDeriv [j] (fun η ↦ K a η) b
    let K₁₂ : Fin d → Fin d → E → E → ℝ :=
      fun i j a b ↦ TauCeti.coordinateDeriv [i] (fun ξ ↦ K₂ j ξ b) a
    have hcd1 : ∀ (j : Fin d) (g : E → ℝ) (z : E),
        TauCeti.coordinateDeriv [j] g z = fderiv ℝ g z (e j) := fun j g z ↦ by
      rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
    have hK₂_cd : ∀ j : Fin d, ContDiff ℝ (2 * m + 1 : ℕ) (Function.uncurry (K₂ j)) := fun j ↦
      hK.coordinateDeriv_snd_of_le [j] (by simp only [List.length_singleton]; norm_cast)
    have hK₁₂_cd : ∀ i j : Fin d, ContDiff ℝ (2 * m : ℕ) (Function.uncurry (K₁₂ i j)) :=
      fun i j ↦ (((hK₂_cd j).comp (contDiff_snd.prodMk contDiff_fst)).coordinateDeriv_snd_of_le [i]
        (by simp only [List.length_singleton]; norm_cast)).comp (contDiff_snd.prodMk contDiff_fst)
    let Δ : Fin d → E → ℝ → H₀ := fun i x t ↦ t⁻¹ • (Φ (x + t • e i) - Φ x)
    have hΔ_inner : ∀ (i : Fin d) (x y : E) {t s : ℝ}, t ≠ 0 → s ≠ 0 →
        ⟪Δ i x t, Δ i y s⟫_ℝ = ∫ η in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1,
          K₁₂ i i (x + (θ * t) • e i) (y + (η * s) • e i) := by
      intro i x y t s ht hs
      have hexp : ⟪Δ i x t, Δ i y s⟫_ℝ =
          t⁻¹ * (s⁻¹ * (K (x + t • e i) (y + s • e i) - K (x + t • e i) y) -
            s⁻¹ * (K x (y + s • e i) - K x y)) := by
        dsimp only [Δ]
        rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
          inner_sub_right, hinner, hinner, hinner, hinner]; ring
      have hKa_diff : ∀ a : E, Differentiable ℝ (K a) := fun a ↦
        ((hK.of_le (by norm_cast; omega : ((1 : ℕ) : WithTop ℕ∞) ≤ (2 * (m + 1) : ℕ))).comp
          (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero
      have hK₂w_diff : ∀ w : E, Differentiable ℝ (fun ξ ↦ K₂ i ξ w) := fun w ↦
        (((hK₂_cd i).of_le (by norm_cast; omega : ((1 : ℕ) : WithTop ℕ∞) ≤ (2 * m + 1 : ℕ))).comp
          (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero
      have hK₂c := (hK₂_cd i).continuous
      have hK₁₂c := (hK₁₂_cd i i).continuous
      have hKa_c : ∀ a : E, Continuous (fun b : E ↦ fderiv ℝ (K a) b (e i)) := fun a ↦ by
        simp_rw [← hcd1 i (K a)]
        change Continuous (Function.uncurry (K₂ i) ∘ fun b : E ↦ (a, b)); fun_prop
      have hK₂w_c : ∀ w : E, Continuous (fun ξ : E ↦ fderiv ℝ (fun u ↦ K₂ i u w) ξ (e i)) :=
        fun w ↦ by
          simp_rw [← hcd1 i (fun u ↦ K₂ i u w)]
          change Continuous (Function.uncurry (K₁₂ i i) ∘ fun ξ : E ↦ (ξ, w)); fun_prop
      have hint1 : IntervalIntegrable
          (fun η : ℝ ↦ K₂ i (x + t • e i) (y + (η * s) • e i)) volume 0 1 :=
        (show Continuous fun η : ℝ ↦ K₂ i (x + t • e i) (y + (η * s) • e i) by
          change Continuous (Function.uncurry (K₂ i) ∘ fun η ↦ (x + t • e i, y + (η * s) • e i))
          fun_prop).intervalIntegrable 0 1
      have hint2 : IntervalIntegrable (fun η : ℝ ↦ K₂ i x (y + (η * s) • e i)) volume 0 1 :=
        (show Continuous fun η : ℝ ↦ K₂ i x (y + (η * s) • e i) by
          change Continuous (Function.uncurry (K₂ i) ∘ fun η ↦ (x, y + (η * s) • e i))
          fun_prop).intervalIntegrable 0 1
      rw [hexp, slope_add_smul_eq_integral_fderiv (hKa_diff _) (e i) (hKa_c _) y hs,
        slope_add_smul_eq_integral_fderiv (hKa_diff _) (e i) (hKa_c _) y hs]
      simp_rw [← hcd1 i (K _)]
      change t⁻¹ * ((∫ η in (0 : ℝ)..1, K₂ i (x + t • e i) (y + (η * s) • e i)) -
        ∫ η in (0 : ℝ)..1, K₂ i x (y + (η * s) • e i)) = _
      rw [← intervalIntegral.integral_sub hint1 hint2, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun η _ ↦ ?_
      rw [slope_add_smul_eq_integral_fderiv (hK₂w_diff _) (e i) (hK₂w_c _) x ht]
      exact intervalIntegral.integral_congr fun θ _ ↦ (hcd1 i (fun u ↦ K₂ i u _) _).symm
    have hexists_lim : ∀ (i : Fin d) (x : E), ∃ u : H₀, Tendsto (Δ i x) (𝓝[≠] 0) (𝓝 u) := by
      intro i x
      have hcauchy : Cauchy (Filter.map (Δ i x) (𝓝[≠] (0 : ℝ))) := by
        rw [Metric.cauchy_iff]; refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
        let I : ℝ × ℝ → ℝ := fun p ↦ ∫ η in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1,
          K₁₂ i i (x + (θ * p.1) • e i) (x + (η * p.2) • e i)
        have hI_cont : Continuous I :=
          continuous_double_unit_integral (hK₁₂_cd i i).continuous i i x x
        let Q : ℝ × ℝ → ℝ := fun p ↦ I (p.1, p.1) - 2 * I p + I (p.2, p.2)
        have hQ_cont : Continuous Q := by fun_prop
        have hQ0 : Q (0, 0) = 0 := by dsimp [Q]; ring
        have hlim_zero : Tendsto Q (𝓝 (0, 0)) (𝓝 0) := by
          simpa only [hQ0] using hQ_cont.tendsto (0, 0)
        obtain ⟨U₁, hU₁, U₂, hU₂, hU_sub⟩ := mem_nhds_prod_iff.mp
          ((Metric.tendsto_nhds.mp hlim_zero) (ε ^ 2) (sq_pos_of_pos hε))
        let V : Set ℝ := (U₁ ∩ U₂) \ {0}
        have hV : V ∈ 𝓝[≠] (0 : ℝ) :=
          Filter.inter_mem (nhdsWithin_le_nhds (Filter.inter_mem hU₁ hU₂)) self_mem_nhdsWithin
        refine ⟨Δ i x '' V, Filter.image_mem_map hV, ?_⟩
        rintro _ ⟨t, ht, rfl⟩ _ ⟨s, hs, rfl⟩
        have hd : dist (Q (t, s)) 0 < ε ^ 2 := hU_sub ⟨ht.1.1, hs.1.2⟩
        rw [Real.dist_eq, sub_zero] at hd
        have hsq_lt : ‖Δ i x t - Δ i x s‖ ^ 2 < ε ^ 2 := by
          rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
            hΔ_inner i x x ht.2 ht.2, hΔ_inner i x x ht.2 hs.2, hΔ_inner i x x hs.2 hs.2]
          exact (le_abs_self (Q (t, s))).trans_lt hd
        rw [dist_eq_norm]; exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq_lt
      exact CompleteSpace.complete hcauchy
    choose Φ_part hΦ_part using hexists_lim
    have hinner_part : ∀ (i : Fin d) (x y : E), ⟪Φ_part i x, Φ_part i y⟫_ℝ = K₁₂ i i x y := by
      intro i x y
      have h1 : Tendsto (fun t : ℝ ↦ ⟪Δ i x t, Δ i y t⟫_ℝ) (𝓝[≠] 0)
          (𝓝 ⟪Φ_part i x, Φ_part i y⟫_ℝ) := (hΦ_part i x).inner (hΦ_part i y)
      have hI_cont := continuous_double_unit_integral (hK₁₂_cd i i).continuous i i x y
      have hdiag : Tendsto (fun t : ℝ ↦ ∫ η in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1,
          K₁₂ i i (x + (θ * t) • e i) (y + (η * t) • e i)) (𝓝[≠] 0) (𝓝 (K₁₂ i i x y)) := by
        simpa [Function.comp_def, e] using
          ((hI_cont.comp (continuous_id.prodMk continuous_id)).tendsto 0).mono_left
            nhdsWithin_le_nhds
      exact tendsto_nhds_unique h1
        (hdiag.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hΔ_inner i x y ht ht).symm))
    have hΦ_part_cd : ∀ i : Fin d, ContDiff ℝ m (Φ_part i) :=
      fun i ↦ ih (hinner_part i) (hK₁₂_cd i i)
    have hderiv_dir : ∀ (i : Fin d) (y : E),
        HasDerivAt (fun t : ℝ ↦ Φ (y + t • e i)) (Φ_part i y) 0 := fun i y ↦ by
      rw [hasDerivAt_iff_tendsto_slope_zero]; simpa [Δ, zero_add] using hΦ_part i y
    let L : E → E →L[ℝ] H₀ :=
      fun x ↦ ∑ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (Φ_part i x)
    have hfderiv_at : ∀ x : E, HasFDerivAt Φ (L x) x := fun x ↦
      hasFDerivAt_of_hasDerivAt_single_continuous hderiv_dir
        fun i ↦ (hΦ_part_cd i).continuous.continuousAt
    have hL_cd : ContDiff ℝ m L := by
      have hLeq : L = fun x : E ↦ ∑ i : Fin d,
          ContinuousLinearMap.smulRightL ℝ E H₀ (EuclideanSpace.proj (𝕜 := ℝ) i) (Φ_part i x) := by
        ext x v; simp [L]
      rw [hLeq]
      exact ContDiff.sum fun i _ ↦
        (ContinuousLinearMap.smulRightL ℝ E H₀ (EuclideanSpace.proj (𝕜 := ℝ) i)).contDiff.comp
          (hΦ_part_cd i)
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun x ↦ (hfderiv_at x).differentiableAt, by simp, ?_⟩
    rwa [show fderiv ℝ Φ = L from funext fun x ↦ (hfderiv_at x).fderiv]

end RKHS

namespace Matrix.PosSemidef

/-- **Smoothness of the Canonical Kolmogorov Feature Map**: for a positive-semidefinite scalar
kernel `K` on `EuclideanSpace ℝ (Fin d)` with `ContDiff ℝ (2 * m : ℕ) (Function.uncurry K)`, its
Kolmogorov feature map `hk.kolmogorovFeature` is of class $C^m$. -/
theorem contDiff_kolmogorovFeature {d m : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : Matrix.PosSemidef K) (hK : ContDiff ℝ (2 * m : ℕ) (Function.uncurry K)) :
    ContDiff ℝ m hk.kolmogorovFeature :=
  RKHS.contDiff_hilbertFeature_of_inner_contDiff hk.inner_kolmogorovFeature hK

/-- Every function `f` in the Kolmogorov reproducing kernel Hilbert space `hk.KolmogorovSpace` of
a $C^{2m}$ positive-semidefinite kernel `K` on `EuclideanSpace ℝ (Fin d)` belongs to
$C^m(\mathbb{R}^d)$. -/
theorem contDiff_rkhs_apply {d m : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : Matrix.PosSemidef K) (hK : ContDiff ℝ (2 * m : ℕ) (Function.uncurry K))
    (f : hk.KolmogorovSpace) :
    let : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin d)) ℝ := hk.rkhs
    ContDiff ℝ m (f : EuclideanSpace ℝ (Fin d) → ℝ) := by
  intro _
  rw [show (f : EuclideanSpace ℝ (Fin d) → ℝ) = innerSL ℝ f ∘ hk.kolmogorovFeature by
    ext w; simp [hk.rkhs_apply, real_inner_comm]]
  exact (innerSL ℝ f).contDiff.comp (hk.contDiff_kolmogorovFeature hK)

/-- **Reproducing Coordinate Derivative Formula**: for `α : List (Fin d)` of length `≤ m` and
`f : hk.KolmogorovSpace` in the native space of a $C^{2m}$ positive-semidefinite kernel `K`,
`TauCeti.coordinateDeriv α f w = ⟪f, TauCeti.coordinateDeriv α hk.kolmogorovFeature w⟫_ℝ`. -/
theorem coordinateDeriv_rkhs_eq_inner {d m : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : Matrix.PosSemidef K) (hK : ContDiff ℝ (2 * m : ℕ) (Function.uncurry K))
    {α : List (Fin d)} (hα : α.length ≤ m) (f : hk.KolmogorovSpace)
    (w : EuclideanSpace ℝ (Fin d)) :
    let : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin d)) ℝ := hk.rkhs
    TauCeti.coordinateDeriv α (f : EuclideanSpace ℝ (Fin d) → ℝ) w =
      ⟪f, TauCeti.coordinateDeriv α hk.kolmogorovFeature w⟫_ℝ := by
  intro _
  have hfeq : (f : EuclideanSpace ℝ (Fin d) → ℝ) = innerSL ℝ f ∘ hk.kolmogorovFeature := by
    ext x; simp [hk.rkhs_apply, real_inner_comm]
  have hΦ : ContDiff ℝ α.length hk.kolmogorovFeature :=
    (hk.contDiff_kolmogorovFeature hK).of_le (by exact_mod_cast hα)
  rw [hfeq, (innerSL ℝ f).coordinateDeriv_comp_left α hΦ w, innerSL_apply_apply]

/-- **Reproducing Multi-Index Derivative Formula**: for `α : RadialBasis.MultiIndex d k` with
`k ≤ m` and `f : hk.KolmogorovSpace` in the native space of a $C^{2m}$ positive-semidefinite
kernel `K`, `RadialBasis.multiDerivWithin Set.univ α f w` equals the inner product of `f` with the
corresponding partial derivative of `hk.kolmogorovFeature`. -/
theorem multiDerivWithin_univ_rkhs_eq_inner {d m k : ℕ} (hk_le : k ≤ m)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : Matrix.PosSemidef K) (hK : ContDiff ℝ (2 * m : ℕ) (Function.uncurry K))
    (α : RadialBasis.MultiIndex d k) (f : hk.KolmogorovSpace)
    (w : EuclideanSpace ℝ (Fin d)) :
    let : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin d)) ℝ := hk.rkhs
    RadialBasis.multiDerivWithin Set.univ α (f : EuclideanSpace ℝ (Fin d) → ℝ) w =
      ⟪f, TauCeti.coordinateDeriv (List.ofFn (RadialBasis.multiIndexWord α))
        hk.kolmogorovFeature w⟫_ℝ := by
  intro _
  have hf_cd : ContDiff ℝ k (f : EuclideanSpace ℝ (Fin d) → ℝ) :=
    (hk.contDiff_rkhs_apply hK f).of_le (by exact_mod_cast hk_le)
  rw [RadialBasis.multiDerivWithin_eq_coordinateDeriv uniqueDiffOn_univ α hf_cd (Set.mem_univ w)]
  exact hk.coordinateDeriv_rkhs_eq_inner hK (by simpa using hk_le) f w

end Matrix.PosSemidef

namespace RKHS

/-- **Minimum-Norm Smooth Extension from Restricted Reproducing Kernel Hilbert Spaces**: let
`Ψ ⊆ EuclideanSpace ℝ (Fin d)` be compact, let `K` be positive semidefinite on
`EuclideanSpace ℝ (Fin d)` with `ContDiff ℝ (2 * m : ℕ) (Function.uncurry K)`, and let `H` be a
real reproducing kernel Hilbert space on `Ψ` with `RKHS.kernel H a b 1 = K a.1 b.1`. Then there
exists `M ≥ 0` such that every `g : H` admits a global extension
`g_ext : EuclideanSpace ℝ (Fin d) → ℝ` of class $C^m$ agreeing with `g` on `Ψ` and satisfying
`|RadialBasis.multiDerivWithin Set.univ α g_ext w| ≤ M * ‖g‖` for every
`α : RadialBasis.MultiIndex d m` and every `w ∈ Ψ`. -/
theorem exists_smooth_extension_of_restrict_kernel {d m : ℕ}
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hcomp : IsCompact Ψ)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : Matrix.PosSemidef K) (hK : ContDiff ℝ (2 * m : ℕ) (Function.uncurry K))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ψ ℝ]
    (hker : ∀ a b : Ψ, RKHS.kernel H a b 1 = K a.1 b.1) :
    ∃ M ≥ 0, ∀ g : H, ∃ g_ext : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ m g_ext ∧
      (∀ y : Ψ, g_ext y.1 = g y) ∧
      ∀ (α : RadialBasis.MultiIndex d m) (w : EuclideanSpace ℝ (Fin d)), w ∈ Ψ →
        |RadialBasis.multiDerivWithin Set.univ α g_ext w| ≤ M * ‖g‖ := by
  let : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin d)) ℝ := hk.rkhs
  let φ : Ψ → EuclideanSpace ℝ (Fin d) := Subtype.val
  let Hres := RKHS.RestrictSpace hk.KolmogorovSpace Ψ
  have hker_eq : RKHS.kernel H = RKHS.kernel Hres := by
    funext a b; apply ContinuousLinearMap.ext_ring
    rw [RKHS.kernel_pullbackSpace, hk.rkhs_kernel_one, hker a b]
  obtain ⟨U, hU_coe⟩ := RKHS.exists_linearIsometryEquiv_coe_eq_iff_kernel_eq.mpr hker_eq
  have hΦ_cd : ContDiff ℝ m hk.kolmogorovFeature := hk.contDiff_kolmogorovFeature hK
  let Φ_deriv : RadialBasis.MultiIndex d m → EuclideanSpace ℝ (Fin d) → hk.KolmogorovSpace :=
    fun α ↦ TauCeti.coordinateDeriv (List.ofFn (RadialBasis.multiIndexWord α)) hk.kolmogorovFeature
  have hΦ_deriv_cont : ∀ α : RadialBasis.MultiIndex d m, Continuous (Φ_deriv α) := fun α ↦
    (hΦ_cd.coordinateDeriv_of_le (m := (0 : ℕ)) (List.ofFn (RadialBasis.multiIndexWord α))
      (by simp)).continuous
  let M : ℝ := sSup (Set.range fun α : RadialBasis.MultiIndex d m ↦
    sSup ((fun w ↦ ‖Φ_deriv α w‖) '' Ψ))
  have hM_nonneg : 0 ≤ M := by
    refine Real.sSup_nonneg ?_; rintro _ ⟨α, rfl⟩
    refine Real.sSup_nonneg ?_; rintro _ ⟨w, -, rfl⟩; exact norm_nonneg _
  refine ⟨M, hM_nonneg, fun g ↦ ?_⟩
  let f₀ : hk.KolmogorovSpace := Quotient.out (U g)
  have hf₀_mk : (Submodule.Quotient.mk f₀ : Hres) = U g := Quotient.out_eq (U g)
  let f : hk.KolmogorovSpace := (RKHS.pullbackKer hk.KolmogorovSpace φ)ᗮ.starProjection f₀
  have hf_norm : ‖f‖ = ‖g‖ := by
    rw [← RKHS.norm_mk_pullbackSpace_eq_norm_starProjection φ f₀, hf₀_mk, U.norm_map]
  refine ⟨(f : EuclideanSpace ℝ (Fin d) → ℝ), hk.contDiff_rkhs_apply hK f, fun y ↦ ?_,
    fun α w hw ↦ ?_⟩
  · calc (f : EuclideanSpace ℝ (Fin d) → ℝ) y.1
        = f₀ (φ y) := RKHS.starProjection_pullbackKer_orthogonal_comp_eq φ f₀ y
      _ = (Submodule.Quotient.mk f₀ : Hres) y := (RKHS.pullbackSpace_mk_apply φ f₀ y).symm
      _ = U g y := by rw [hf₀_mk]
      _ = g y := hU_coe g y
  · have hcs : |RadialBasis.multiDerivWithin Set.univ α (f : EuclideanSpace ℝ (Fin d) → ℝ) w| ≤
        ‖Φ_deriv α w‖ * ‖g‖ := by
      rw [hk.multiDerivWithin_univ_rkhs_eq_inner le_rfl hK α f w, mul_comm, ← hf_norm]
      exact abs_real_inner_le_norm f (Φ_deriv α w)
    have hw_le_M : ‖Φ_deriv α w‖ ≤ M :=
      (le_csSup (hcomp.image (hΦ_deriv_cont α).norm).bddAbove ⟨w, hw, rfl⟩).trans
        (le_csSup (Set.finite_range _).bddAbove ⟨α, rfl⟩)
    exact hcs.trans (mul_le_mul_of_nonneg_right hw_le_M (norm_nonneg g))

/-! ### 4. Smooth-Kernel Native-Space Derivative Interpolation Error Bounds -/

private lemma abs_sum_mul_le_of_active {ι : Type*} [Fintype ι] {u a : ι → ℝ} {L B : ℝ}
    (hB : 0 ≤ B) (hl1 : ∑ j, |u j| ≤ L) (ha : ∀ j, u j ≠ 0 → |a j| ≤ B) :
    |∑ j, u j * a j| ≤ L * B := by
  calc |∑ j, u j * a j| ≤ ∑ j, |u j * a j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |u j| * B := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; by_cases hj : u j = 0
        · simp [hj]
        · exact mul_le_mul_of_nonneg_left (ha j hj) (abs_nonneg _)
    _ = (∑ j, |u j|) * B := (Finset.sum_mul ..).symm
    _ ≤ L * B := mul_le_mul_of_nonneg_right hl1 hB

/-- **Smooth-Kernel Native-Space Derivative Interpolation Error Bounds**: for `d ≥ 1`, `p : ℕ`, a
compact convex set `Ψ ⊆ EuclideanSpace ℝ (Fin d)` with nonempty interior, a positive-semidefinite
kernel `K` on `EuclideanSpace ℝ (Fin d)` of class $C^{2(p+1)}$, and a real reproducing kernel
Hilbert space `H` on `Ψ` with kernel `K|_{Ψ × Ψ}`, there exist `h₀ ∈ (0, 1]` and positive constants
`C : Fin (p + 2) → ℝ` such that for every finite nonempty node family `x : ι → Ψ` with fill
distance `h ≤ h₀`, every `v, s : H` with `s ∈ nodalSubspace H x` and `s (x j) = v (x j)`, and every
`e : EuclideanSpace ℝ (Fin d) → ℝ` agreeing with `s - v` on `Ψ`, `e` is $C^{p+1}$ within `Ψ` and
satisfies both `|multiDerivWithin Ψ β e y| ≤ C k * h ^ (p + 1 - k) * ‖v‖` and
`|multiDerivWithin Ψ β e y| ≤ C k * h ^ (p + 1 - k - d / 2) * ‖v‖` for all `0 ≤ k ≤ p + 1`,
`β : MultiIndex d k`, and `y ∈ Ψ`. -/
theorem exists_multiDerivWithin_sub_le_fillDistance {d : ℕ} [NeZero d] (p : ℕ)
    {Ψ : Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : IsCompact Ψ) (hconv : Convex ℝ Ψ) (hint : (interior Ψ).Nonempty)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_psd : Matrix.PosSemidef K)
    (hK_smooth : ContDiff ℝ (2 * (p + 1) : ℕ) (Function.uncurry K))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ψ ℝ]
    (hK_eq : ∀ a b : Ψ, RKHS.kernel H a b 1 = K a.1 b.1) :
    ∃ h₀ ∈ Set.Ioc (0 : ℝ) 1, ∃ C : Fin (p + 2) → ℝ, (∀ k, 0 < C k) ∧
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → Ψ),
        Metric.fillDistance (Set.range fun j ↦ (x j).1) Ψ ≤ h₀ →
        ∀ {v s : H}, s ∈ RKHS.nodalSubspace H x → (∀ j, s (x j) = v (x j)) →
          ∀ {e : EuclideanSpace ℝ (Fin d) → ℝ}, (∀ y : Ψ, e y.1 = s y - v y) →
            ContDiffOn ℝ (p + 1 : ℕ) e Ψ ∧
            ∀ (k : Fin (p + 2)) (β : RadialBasis.MultiIndex d k.1) (y : Ψ),
              |RadialBasis.multiDerivWithin Ψ β e y.1| ≤
                C k * (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ψ) ^ (p + 1 - k.1) *
                  ‖v‖ ∧
              |RadialBasis.multiDerivWithin Ψ β e y.1| ≤
                C k * (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ψ) ^
                  ((p : ℝ) + 1 - (k.1 : ℝ) - (d : ℝ) / 2) * ‖v‖ := by
  obtain ⟨R, hR, θ, hθ, hcone⟩ := hconv.exists_hasInteriorConeCondition hcomp.isBounded hint
  obtain ⟨M, hM_nonneg, hext⟩ :=
    exists_smooth_extension_of_restrict_kernel hcomp hK_psd hK_smooth hK_eq
  have hrepro_fin : ∀ k : Fin (p + 1), ∃ h₀_k > 0, ∃ C₂_k > 0, ∃ B_k > 0,
      ∀ {n : ℕ} [Nonempty (Fin n)] (x : Fin n → EuclideanSpace ℝ (Fin d)),
        Metric.fillDistance (Set.range x) Ψ ≤ h₀_k →
        ∀ z ∈ Ψ, ∀ β : RadialBasis.MultiIndex d k.1,
          ∃ u : Fin n → ℝ,
            (∀ q ∈ RadialBasis.euclideanPolySubspace d p,
              ∑ j, u j * q (x j) = RadialBasis.multiDerivWithin Set.univ β q z) ∧
            (Metric.fillDistance (Set.range x) Ψ) ^ k.1 * ∑ j, |u j| ≤ B_k ∧
            (∀ j, u j ≠ 0 →
              x j ∈ Metric.ball z (C₂_k * Metric.fillDistance (Set.range x) Ψ)) := fun k ↦ by
    obtain ⟨h₀_k, hh₀_k, C₂_k, hC₂_k, B_k, hB_k, huni⟩ :=
      RadialBasis.exists_localPolyDerivReproduction_uniform_of_interiorCone d p k.1 hR hθ
    exact ⟨h₀_k, hh₀_k, C₂_k, hC₂_k, B_k, hB_k,
      fun {n} _ x hh z hz β ↦ huni hcone hcomp.isBounded x hh z hz β⟩
  choose h₀_k hh₀_k C₂_k hC₂_k B_k hB_k hrepro_k using hrepro_fin
  let h₀ : ℝ := min 1 (Finset.univ.inf' Finset.univ_nonempty h₀_k)
  have hh₀_pos : 0 < h₀ :=
    lt_min zero_lt_one ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hh₀_k k)
  have hh₀_le_one : h₀ ≤ 1 := min_le_left _ _
  let C : Fin (p + 2) → ℝ := fun k ↦
    if hk : k.1 < p + 1 then
      B_k ⟨k.1, hk⟩ *
        (((Real.sqrt d) ^ (p + 1) * (C₂_k ⟨k.1, hk⟩) ^ (p + 1)) / ((p + 1).factorial : ℝ)) * M + 1
    else
      M + 1
  have hC_pos : ∀ k : Fin (p + 2), 0 < C k := fun k ↦ by
    dsimp only [C]; split_ifs with hk
    · have := hB_k ⟨k.1, hk⟩; have := hC₂_k ⟨k.1, hk⟩; positivity
    · positivity
  refine ⟨h₀, ⟨hh₀_pos, hh₀_le_one⟩, C, hC_pos, ?_⟩
  intro ι _ _ x hh_le v s hs hinterp e he
  have hU : UniqueDiffOn ℝ Ψ := uniqueDiffOn_convex hconv hint
  set h := Metric.fillDistance (Set.range fun j ↦ (x j).1) Ψ
  have hh_pos : 0 < h := Metric.fillDistance_pos_of_hasInteriorConeCondition hcone
    hcomp.isBounded (hint.mono interior_subset) (fun j ↦ (x j).1)
  have hh_le_one : h ≤ 1 := hh_le.trans hh₀_le_one
  let g : H := s - v
  have hg_norm_le : ‖g‖ ≤ ‖v‖ := by
    have hpyth := norm_sq_eq_add_norm_sub_sq_of_interpolates hs hinterp
    rw [show ‖g‖ = ‖v - s‖ from norm_sub_rev s v]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg v)).mp (by linarith [sq_nonneg ‖s‖])
  obtain ⟨g_ext, hg_cd, hg_eq, hg_deriv⟩ := hext g
  have he_eqOn : Set.EqOn e g_ext Ψ := fun w hw ↦
    (he ⟨w, hw⟩).trans (by simpa [g] using (hg_eq ⟨w, hw⟩).symm)
  refine ⟨hg_cd.contDiffOn.congr he_eqOn, fun ⟨kv, hkv⟩ β y ↦ ?_⟩
  have hk_le_succ : kv ≤ p + 1 := Nat.le_of_lt_succ hkv
  have he_deriv_eq : RadialBasis.multiDerivWithin Ψ β e y.1 =
      RadialBasis.multiDerivWithin Set.univ β g_ext y.1 := by
    rw [RadialBasis.multiDerivWithin_def, iteratedFDerivWithin_congr he_eqOn y.2 kv,
      ← RadialBasis.multiDerivWithin_def,
      RadialBasis.multiDerivWithin_eq_iteratedFDeriv hU β
        (hg_cd.of_le (by exact_mod_cast hk_le_succ)) y.2,
      ← RadialBasis.multiDerivWithin_eq_iteratedFDeriv uniqueDiffOn_univ β
        (hg_cd.of_le (by exact_mod_cast hk_le_succ)) (Set.mem_univ y.1)]
  have hmain : |RadialBasis.multiDerivWithin Ψ β e y.1| ≤
      C ⟨kv, hkv⟩ * h ^ (p + 1 - kv) * ‖v‖ := by
    rw [he_deriv_eq]
    by_cases hk : kv < p + 1
    · let k' : Fin (p + 1) := ⟨kv, hk⟩
      have hk_le_p : kv ≤ p := Nat.lt_succ_iff.mp hk
      have hh_le_k : h ≤ h₀_k k' :=
        hh_le.trans ((min_le_right _ _).trans (Finset.inf'_le h₀_k (Finset.mem_univ k')))
      let P := RadialBasis.taylorPolyWithin p Ψ y.1 g_ext
      have hP_mem : P ∈ RadialBasis.euclideanPolySubspace d p :=
        RadialBasis.taylorPolyWithin_mem_euclideanPolySubspace p Ψ y.1 g_ext
      have hP_deriv : RadialBasis.multiDerivWithin Set.univ β P y.1 =
          RadialBasis.multiDerivWithin Set.univ β g_ext y.1 := by
        rw [RadialBasis.multiDerivWithin_taylorPolyWithin_self hk_le_p hconv hint
            (hg_cd.of_le (by norm_cast; omega)).contDiffOn y.2 β,
          RadialBasis.multiDerivWithin_eq_iteratedFDeriv hU β
            (hg_cd.of_le (by exact_mod_cast hk_le_succ)) y.2,
          RadialBasis.multiDerivWithin_eq_iteratedFDeriv uniqueDiffOn_univ β
            (hg_cd.of_le (by exact_mod_cast hk_le_succ)) (Set.mem_univ y.1)]
      classical
      let eqv : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
      have _ : Nonempty (Fin (Fintype.card ι)) := Nonempty.map eqv inferInstance
      let xFin : Fin (Fintype.card ι) → EuclideanSpace ℝ (Fin d) := fun l ↦ (x (eqv.symm l)).1
      have hrange_eq : Set.range xFin = Set.range fun j ↦ (x j).1 := by
        ext w
        exact ⟨fun ⟨l, hl⟩ ↦ ⟨eqv.symm l, hl⟩,
          fun ⟨j, hj⟩ ↦ ⟨eqv j, by simpa [xFin] using hj⟩⟩
      obtain ⟨uFin, hu_repro_fin, hu_l1_fin, hu_supp_fin⟩ :=
        hrepro_k k' xFin (by rwa [hrange_eq]) y.1 y.2 β
      rw [hrange_eq] at hu_l1_fin hu_supp_fin
      let u : ι → ℝ := uFin ∘ eqv
      have hu_repro : ∀ q ∈ RadialBasis.euclideanPolySubspace d p,
          ∑ j : ι, u j * q (x j).1 = RadialBasis.multiDerivWithin Set.univ β q y.1 := fun q hq ↦ by
        rw [← hu_repro_fin q hq]
        exact Fintype.sum_equiv eqv _ _ fun j ↦ by simp [u, xFin]
      have hhk_pos : 0 < h ^ kv := pow_pos hh_pos kv
      have hu_sum_le : ∑ j : ι, |u j| ≤ B_k k' / h ^ kv := by
        rw [show (∑ j : ι, |u j|) = ∑ l, |uFin l| from eqv.sum_comp fun l ↦ |uFin l|]
        exact (le_div_iff₀' hhk_pos).mpr hu_l1_fin
      let A : ℝ := (((Real.sqrt d) ^ (p + 1) * (C₂_k k') ^ (p + 1)) / ((p + 1).factorial : ℝ)) *
        h ^ (p + 1) * (M * ‖v‖)
      have hA_nonneg : 0 ≤ A := by have := hC₂_k k'; positivity
      have hP_node_le : ∀ j : ι, u j ≠ 0 → |P (x j).1| ≤ A := fun j huj ↦ by
        have hxj_zero : g_ext (x j).1 = 0 := by rw [hg_eq (x j)]; simp [g, hinterp j]
        have hxj_ball : (x j).1 ∈ Metric.ball y.1 (C₂_k k' * h) := by
          simpa [xFin] using hu_supp_fin (eqv j) huj
        rw [Metric.mem_ball, dist_eq_norm] at hxj_ball
        have hxj_norm : ‖(x j).1 - y.1‖ ≤ C₂_k k' * h := hxj_ball.le
        have hseg_deriv : ∀ α : RadialBasis.MultiIndex d (p + 1), ∀ t ∈ Set.Icc (0 : ℝ) 1,
            |RadialBasis.multiDerivWithin Ψ α g_ext (y.1 + t • ((x j).1 - y.1))| ≤
              M * ‖v‖ := fun α t ht ↦ by
          have hzt : y.1 + t • ((x j).1 - y.1) ∈ Ψ := by
            rw [show y.1 + t • ((x j).1 - y.1) = (1 - t) • y.1 + t • (x j).1 by
              rw [sub_smul, one_smul, smul_sub]; abel]
            exact hconv y.2 (x j).2 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
          rw [RadialBasis.multiDerivWithin_eq_iteratedFDeriv hU α hg_cd hzt,
            ← RadialBasis.multiDerivWithin_eq_iteratedFDeriv uniqueDiffOn_univ α hg_cd
              (Set.mem_univ _)]
          exact (hg_deriv α _ hzt).trans (mul_le_mul_of_nonneg_left hg_norm_le hM_nonneg)
        have htay := RadialBasis.abs_sub_taylorPolyWithin_le (Nat.le_add_left 1 p) hconv hint
          hg_cd.contDiffOn y.2 (x j).2 (mul_nonneg hM_nonneg (norm_nonneg v)) hseg_deriv
        rw [Nat.add_sub_cancel, hxj_zero, zero_sub, abs_neg] at htay
        exact htay.trans ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxj_norm (p + 1))
            (by positivity)) (mul_nonneg hM_nonneg (norm_nonneg v))).trans_eq
            (by dsimp [A]; rw [mul_pow]; ring))
      rw [← hP_deriv, ← hu_repro P hP_mem]
      have hpow_div : h ^ (p + 1) / h ^ kv = h ^ (p + 1 - kv) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk_le_succ, pow_add]
        exact mul_div_cancel_right₀ _ hhk_pos.ne'
      have hC_ge : B_k k' *
          (((Real.sqrt d) ^ (p + 1) * (C₂_k k') ^ (p + 1)) / ((p + 1).factorial : ℝ)) * M ≤
            C ⟨kv, hkv⟩ := by dsimp only [C]; split_ifs; linarith
      calc |∑ j : ι, u j * P (x j).1|
          ≤ (B_k k' / h ^ kv) * A := abs_sum_mul_le_of_active hA_nonneg hu_sum_le hP_node_le
        _ = (B_k k' *
              (((Real.sqrt d) ^ (p + 1) * (C₂_k k') ^ (p + 1)) / ((p + 1).factorial : ℝ)) * M) *
              h ^ (p + 1 - kv) * ‖v‖ := by rw [← hpow_div]; dsimp [A]; ring
        _ ≤ C ⟨kv, hkv⟩ * h ^ (p + 1 - kv) * ‖v‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_ge (pow_nonneg hh_pos.le _)) (norm_nonneg v)
    · have hk_eq : kv = p + 1 := by omega
      subst hk_eq
      have hCk : C ⟨p + 1, hkv⟩ = M + 1 := by dsimp only [C]; split_ifs; rfl
      rw [hCk, Nat.sub_self, pow_zero, mul_one]
      exact ((hg_deriv β y.1 y.2).trans (mul_le_mul_of_nonneg_left hg_norm_le hM_nonneg)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))
  refine ⟨hmain, hmain.trans ?_⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hexp_le : (p : ℝ) + 1 - (kv : ℝ) - (d : ℝ) / 2 ≤ ((p + 1 - kv : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk_le_succ, Nat.cast_add, Nat.cast_one]; linarith
  have hrpow_le : h ^ (p + 1 - kv) ≤ h ^ ((p : ℝ) + 1 - (kv : ℝ) - (d : ℝ) / 2) := by
    rw [← Real.rpow_natCast h (p + 1 - kv)]
    exact Real.rpow_le_rpow_of_exponent_ge hh_pos hh_le_one hexp_le
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hrpow_le (hC_pos ⟨kv, hkv⟩).le) (norm_nonneg v)

/-- **First-Order Fréchet Gradient Error Bound**: under the hypotheses of
`exists_multiDerivWithin_sub_le_fillDistance`, there exist `h₀ ∈ (0, 1]` and `C₁ > 0` such that
`‖fderivWithin ℝ e Ψ y.1‖ ≤ C₁ * h ^ p * ‖v‖` across `Ψ`. -/
theorem exists_fderivWithin_norm_sub_le_fillDistance {d : ℕ} [NeZero d] (p : ℕ)
    {Ψ : Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : IsCompact Ψ) (hconv : Convex ℝ Ψ) (hint : (interior Ψ).Nonempty)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_psd : Matrix.PosSemidef K)
    (hK_smooth : ContDiff ℝ (2 * (p + 1) : ℕ) (Function.uncurry K))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ψ ℝ]
    (hK_eq : ∀ a b : Ψ, RKHS.kernel H a b 1 = K a.1 b.1) :
    ∃ h₀ ∈ Set.Ioc (0 : ℝ) 1, ∃ C₁ > 0,
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → Ψ),
        Metric.fillDistance (Set.range fun j ↦ (x j).1) Ψ ≤ h₀ →
        ∀ {v s : H}, s ∈ RKHS.nodalSubspace H x → (∀ j, s (x j) = v (x j)) →
          ∀ {e : EuclideanSpace ℝ (Fin d) → ℝ}, (∀ y : Ψ, e y.1 = s y - v y) →
            ∀ y : Ψ, ‖fderivWithin ℝ e Ψ y.1‖ ≤
              C₁ * (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ψ) ^ p * ‖v‖ := by
  obtain ⟨h₀, hh₀, C, hC_pos, hmain⟩ :=
    exists_multiDerivWithin_sub_le_fillDistance p hcomp hconv hint hK_psd hK_smooth hK_eq
  let k₁ : Fin (p + 2) := ⟨1, by omega⟩
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  refine ⟨h₀, hh₀, Real.sqrt d * C k₁, mul_pos hsqrt_pos (hC_pos k₁), ?_⟩
  intro ι _ _ x hh_le v s hs hinterp e he y
  have hU : UniqueDiffOn ℝ Ψ := uniqueDiffOn_convex hconv hint
  set h := Metric.fillDistance (Set.range fun j ↦ (x j).1) Ψ
  have hh_nonneg : 0 ≤ h := Metric.fillDistance_nonneg _ _
  have hderiv := (hmain x hh_le hs hinterp he).2 k₁
  refine (fderivWithin ℝ e Ψ y.1).opNorm_le_bound
    (mul_nonneg (mul_nonneg (mul_pos hsqrt_pos (hC_pos k₁)).le (pow_nonneg hh_nonneg p))
      (norm_nonneg v)) fun w ↦ ?_
  have hw_eq : w = ∑ i : Fin d, w i • EuclideanSpace.single i (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  have hcoord : ∀ i : Fin d, |fderivWithin ℝ e Ψ y.1 (EuclideanSpace.single i 1)| ≤
      C k₁ * h ^ p * ‖v‖ := fun i ↦ by
    let βi : RadialBasis.MultiIndex d 1 := ⟨Pi.single i 1, by simp⟩
    have hword : RadialBasis.multiIndexWord βi 0 = i := by
      by_contra hne
      have hcard := RadialBasis.card_filter_multiIndexWord_eq βi i
      have hemp : (Finset.univ.filter fun r : Fin 1 ↦ RadialBasis.multiIndexWord βi r = i) = ∅ := by
        ext r; rw [Fin.eq_zero r]; simp [hne]
      rw [hemp] at hcard; simp [βi] at hcard
    have hm1 : RadialBasis.multiDerivWithin Ψ βi e y.1 =
        fderivWithin ℝ e Ψ y.1 (EuclideanSpace.single i 1) := by
      rw [RadialBasis.multiDerivWithin_def, iteratedFDerivWithin_one_apply (hU y.1 y.2), hword]
    rw [← hm1]
    have hb := (hderiv βi y).1
    rwa [show p + 1 - k₁.1 = p from Nat.add_sub_cancel p 1] at hb
  have hl1 : ∑ i : Fin d, |w i| ≤ Real.sqrt d * ‖w‖ := by
    let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i : Fin d ↦ |w i|)
    let ones : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
    have hcs := real_inner_le_norm u ones
    have hin : ⟪u, ones⟫_ℝ = ∑ i : Fin d, |w i| := by
      simp [u, ones, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rwa [hin, show ‖u‖ = ‖w‖ by simp [u, EuclideanSpace.norm_eq],
      show ‖ones‖ = Real.sqrt d by simp [ones, EuclideanSpace.norm_eq], mul_comm] at hcs
  conv_lhs => rw [hw_eq, map_sum]
  rw [Real.norm_eq_abs, show (∑ i : Fin d, (fderivWithin ℝ e Ψ y.1) (w i •
      EuclideanSpace.single i 1)) = ∑ i : Fin d, w i * fderivWithin ℝ e Ψ y.1
      (EuclideanSpace.single i 1) by simp [map_smul, smul_eq_mul]]
  calc |∑ i : Fin d, w i * fderivWithin ℝ e Ψ y.1 (EuclideanSpace.single i 1)|
      ≤ ∑ i : Fin d, |w i * fderivWithin ℝ e Ψ y.1 (EuclideanSpace.single i 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, |w i| * (C k₁ * h ^ p * ‖v‖) := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hcoord i) (abs_nonneg _)
    _ = (∑ i : Fin d, |w i|) * (C k₁ * h ^ p * ‖v‖) := (Finset.sum_mul ..).symm
    _ ≤ (Real.sqrt d * ‖w‖) * (C k₁ * h ^ p * ‖v‖) := mul_le_mul_of_nonneg_right hl1
        (mul_nonneg (mul_nonneg (hC_pos k₁).le (pow_nonneg hh_nonneg p)) (norm_nonneg v))
    _ = Real.sqrt d * C k₁ * h ^ p * ‖v‖ * ‖w‖ := by ring

/-- **Gaussian Radial Basis Specialization of Native-Space Derivative Error Bounds**: for every
nonzero shape parameter `ε ≠ 0` and every `p : ℕ`, `RadialBasis.gaussianKernel (ε ^ 2)` satisfies
all hypotheses of `exists_multiDerivWithin_sub_le_fillDistance` on any compact convex domain
`Ψ ⊆ EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) with nonempty interior. -/
theorem exists_multiDerivWithin_sub_le_fillDistance_gaussian {d : ℕ} [NeZero d] (p : ℕ)
    {Ψ : Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : IsCompact Ψ) (hconv : Convex ℝ Ψ) (hint : (interior Ψ).Nonempty)
    {ε : ℝ} (hε : ε ≠ 0)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ψ ℝ]
    (hK_eq : ∀ a b : Ψ, RKHS.kernel H a b 1 = RadialBasis.gaussianKernel (ε ^ 2) a.1 b.1) :
    ∃ h₀ ∈ Set.Ioc (0 : ℝ) 1, ∃ C : Fin (p + 2) → ℝ, (∀ k, 0 < C k) ∧
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → Ψ),
        Metric.fillDistance (Set.range fun j ↦ (x j).1) Ψ ≤ h₀ →
        ∀ {v s : H}, s ∈ RKHS.nodalSubspace H x → (∀ j, s (x j) = v (x j)) →
          ∀ {e : EuclideanSpace ℝ (Fin d) → ℝ}, (∀ y : Ψ, e y.1 = s y - v y) →
            ContDiffOn ℝ (p + 1 : ℕ) e Ψ ∧
            ∀ (k : Fin (p + 2)) (β : RadialBasis.MultiIndex d k.1) (y : Ψ),
              |RadialBasis.multiDerivWithin Ψ β e y.1| ≤
                C k * (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ψ) ^ (p + 1 - k.1) *
                  ‖v‖ ∧
              |RadialBasis.multiDerivWithin Ψ β e y.1| ≤
                C k * (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ψ) ^
                  ((p : ℝ) + 1 - (k.1 : ℝ) - (d : ℝ) / 2) * ‖v‖ :=
  exists_multiDerivWithin_sub_le_fillDistance p hcomp hconv hint
    (RadialBasis.posSemidef_gaussianKernel (sq_pos_of_ne_zero hε))
    (RadialBasis.contDiff_uncurry_gaussianKernel (ε ^ 2) (2 * (p + 1) : ℕ)) hK_eq

/-- **Concrete Non-Vacuity Witness on the Unit Hypercube $[0, 1]^d$**: for `d ≥ 1`, `p : ℕ`, and
`ε ≠ 0`, the Kolmogorov native space of `RadialBasis.gaussianKernel (ε ^ 2)` restricted to
`Ψ = [0, 1]^d` is nontrivial (containing `v₀` with `‖v₀‖ = 1`), every finite nonempty node set
`x : ι → Ψ` admits the nodal interpolant `s := (nodalSubspace _ x).starProjection v`, and all
derivative orders `0 ≤ k ≤ p + 1` satisfy the $O(h^{p + 1 - k})$ and $O(h^{p + 1 - k - d / 2})$
error bounds. -/
theorem exists_multiDerivWithin_sub_le_fillDistance_gaussian_Icc_pi (d : ℕ) [NeZero d] (p : ℕ)
    {ε : ℝ} (hε : ε ≠ 0) :
    let Ψ : Set (EuclideanSpace ℝ (Fin d)) :=
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}
    let hk : Matrix.PosSemidef (fun a b : Ψ ↦ RadialBasis.gaussianKernel (ε ^ 2) a.1 b.1) :=
      (RadialBasis.posSemidef_gaussianKernel
        (V := EuclideanSpace ℝ (Fin d)) (sq_pos_of_ne_zero hε)).submatrix Subtype.val
    let _ : RKHS ℝ hk.KolmogorovSpace Ψ ℝ := hk.rkhs
    (∃ v₀ : hk.KolmogorovSpace, ‖v₀‖ = 1) ∧
    ∃ h₀ ∈ Set.Ioc (0 : ℝ) 1, ∃ C : Fin (p + 2) → ℝ, (∀ k, 0 < C k) ∧
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → Ψ),
        Metric.fillDistance (Set.range fun j ↦ (x j).1) Ψ ≤ h₀ →
        ∀ (v : hk.KolmogorovSpace),
          ∃ s ∈ RKHS.nodalSubspace hk.KolmogorovSpace x,
            (∀ j, s (x j) = v (x j)) ∧
            ∀ {e : EuclideanSpace ℝ (Fin d) → ℝ}, (∀ y : Ψ, e y.1 = s y - v y) →
              ContDiffOn ℝ (p + 1 : ℕ) e Ψ ∧
              ∀ (k : Fin (p + 2)) (β : RadialBasis.MultiIndex d k.1) (y : Ψ),
                |RadialBasis.multiDerivWithin Ψ β e y.1| ≤
                  C k * (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ψ) ^ (p + 1 - k.1) *
                    ‖v‖ ∧
                |RadialBasis.multiDerivWithin Ψ β e y.1| ≤
                  C k * (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ψ) ^
                    ((p : ℝ) + 1 - (k.1 : ℝ) - (d : ℝ) / 2) * ‖v‖ := by
  intro Ψ hk _
  refine ⟨?_, ?_⟩
  · let y₀ : Ψ := ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
    refine ⟨hk.kolmogorovFeature y₀, ?_⟩
    have hsq : ‖hk.kolmogorovFeature y₀‖ ^ 2 = 1 := by
      have h := hk.norm_kolmogorovFeature_sq y₀
      simpa only [RCLike.re_to_real, RadialBasis.gaussianKernel_def, sub_self, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero] using h
    rw [← Real.sqrt_sq (norm_nonneg (hk.kolmogorovFeature y₀)), hsq, Real.sqrt_one]
  · obtain ⟨h₀, hh₀, C, hC_pos, hgauss⟩ :=
      exists_multiDerivWithin_sub_le_fillDistance_gaussian p (Metric.isCompact_Icc_pi d)
        (Metric.convex_Icc_pi d) (Metric.nonempty_interior_Icc_pi d) hε
        (H := hk.KolmogorovSpace) (fun a b ↦ hk.rkhs_kernel_one a b)
    refine ⟨h₀, hh₀, C, hC_pos, fun {ι} _ _ x hh_le v ↦ ?_⟩
    have _ : FiniteDimensional ℝ (RKHS.nodalSubspace hk.KolmogorovSpace x) := by
      rw [RKHS.nodalSubspace_def]; exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    have _ : CompleteSpace (RKHS.nodalSubspace hk.KolmogorovSpace x) :=
      FiniteDimensional.completeSpace ℝ _
    let s : hk.KolmogorovSpace := (RKHS.nodalSubspace hk.KolmogorovSpace x).starProjection v
    have hs_mem : s ∈ RKHS.nodalSubspace hk.KolmogorovSpace x :=
      (RKHS.nodalSubspace hk.KolmogorovSpace x).starProjection_apply_mem v
    have hs_interp : ∀ j : ι, s (x j) = v (x j) := fun j ↦ by
      have horth : ⟪RKHS.kerFun hk.KolmogorovSpace (x j) 1, v - s⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (RKHS.nodalSubspace hk.KolmogorovSpace x).starProjection_inner_eq_zero v _
          (RKHS.kerFun_mem_nodalSubspace x j)
      rw [RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one, RKHS.coe_sub, Pi.sub_apply,
        sub_eq_zero] at horth
      exact horth.symm
    exact ⟨s, hs_mem, hs_interp, fun he ↦ hgauss x hh_le hs_mem hs_interp he⟩

end RKHS
