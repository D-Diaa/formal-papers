module

public import PaperLib.Analysis.EllipticCriticalSet.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Diffeomorphism, Boundary-Collar, and Covering Estimates for Critical Sets

This module establishes geometric pushforward identities and Hausdorff measure estimates for
interior, singular, and closure-relative boundary critical sets:

1. **Normed-space singular monotonicity and affine critical-set pushforwards**:
   monotonicity `ellipticSingularSet_mono` of `ellipticSingularSet` with respect to domain
   inclusion, and exact affine rescaling pushforward `image_add_smul_ellipticCriticalSet` on general
   real normed vector spaces.
2. **Diffeomorphism critical-set pushforwards and codimension-two Hausdorff bounds**:
   the differentiability-guarded pushforward identity
   `image_ellipticCriticalSet_inter_of_differentiableAt` and codimension-two Hausdorff measure
   estimate `hausdorffMeasure_ellipticCriticalSet_image_le_of_differentiableAt`, together with the
   unconditional $C^1$-immersion pushforward `image_ellipticCriticalSet_inter_of_contDiffOn` and
   Hausdorff bound `hausdorffMeasure_ellipticCriticalSet_image_le_of_contDiffOn` via the inverse
   function theorem.
3. **Affine Hausdorff scaling, Lipschitz boundary-collar pushforwards, and finite coverings**:
   exact Hausdorff $s$-measure scaling `hausdorffMeasure_add_smul_image` under
   $z \mapsto x_0 + r_0 z$, Lipschitz closure-relative boundary-collar codimension-two estimates
   `hausdorffMeasure_boundaryCriticalSet_image_le` and
   `hausdorffMeasure_boundaryCriticalSet_image_le_of_ball_bound`, and finite-covering Hausdorff
   subadditivity `hausdorffMeasure_inter_le_sum_of_subset_biUnion` on Borel extended metric spaces.

## Main declarations

- `ellipticSingularSet_mono`, `image_add_smul_ellipticCriticalSet`: domain monotonicity of singular
  sets and affine rescaling image identity for critical sets on real normed spaces.
- `image_ellipticCriticalSet_inter_of_differentiableAt`,
  `hausdorffMeasure_ellipticCriticalSet_image_le_of_differentiableAt`: differentiability-guarded
  critical-set pushforward and codimension-two Hausdorff bound.
- `image_ellipticCriticalSet_inter_of_contDiffOn`,
  `hausdorffMeasure_ellipticCriticalSet_image_le_of_contDiffOn`: unconditional $C^1$-immersion
  critical-set pushforward and codimension-two Hausdorff bound without regularity hypotheses on $u$.
- `hausdorffMeasure_add_smul_image`, `hausdorffMeasure_boundaryCriticalSet_image_le`,
  `hausdorffMeasure_boundaryCriticalSet_image_le_of_ball_bound`,
  `hausdorffMeasure_inter_le_sum_of_subset_biUnion`: affine dilation Hausdorff scaling, Lipschitz
  boundary-collar transfers, and finite-covering subadditivity.
-/

@[expose] public section

section NormedSpaceCriticalSetPushforward

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Monotonicity of `ellipticSingularSet u` with respect to domain inclusion $V \subseteq U$ on a
real normed vector space $E$. -/
theorem ellipticSingularSet_mono {u : E → ℝ} {U V : Set E} (hVU : V ⊆ U) :
    ellipticSingularSet u V ⊆ ellipticSingularSet u U := by
  intro x hx
  rw [mem_ellipticSingularSet_iff] at hx ⊢
  exact ⟨hVU hx.1, hx.2⟩

/-- Pushing forward the rescaled critical set $\mathcal{C}(\tilde{u}, V)$ of
$\tilde{u}(z) = c \, u(x_0 + r_0 z) + c_0$ on a real normed space $E$ along
$\Phi(z) = x_0 + r_0 z$ ($r_0 \ne 0$, $c \ne 0$) yields $\mathcal{C}(u, \Phi(V))$. -/
theorem image_add_smul_ellipticCriticalSet (u : E → ℝ) (V : Set E) (x₀ : E)
    {r₀ c : ℝ} (hr₀ : r₀ ≠ 0) (hc : c ≠ 0) (c₀ : ℝ) :
    (fun z ↦ x₀ + r₀ • z) '' ellipticCriticalSet (fun z ↦ c * u (x₀ + r₀ • z) + c₀) V =
      ellipticCriticalSet u ((fun z ↦ x₀ + r₀ • z) '' V) := by
  ext y
  constructor
  · rintro ⟨z, hzC, rfl⟩
    rw [mem_ellipticCriticalSet_comp_add_smul_iff u V x₀ z hr₀ hc c₀] at hzC
    rw [mem_ellipticCriticalSet_iff]
    exact ⟨⟨z, hzC.1, rfl⟩, hzC.2⟩
  · intro hy
    rw [mem_ellipticCriticalSet_iff] at hy
    rcases hy with ⟨⟨z, hzV, rfl⟩, hy0⟩
    refine ⟨z, ?_, rfl⟩
    rw [mem_ellipticCriticalSet_comp_add_smul_iff u V x₀ z hr₀ hc c₀]
    exact ⟨hzV, hy0⟩

end NormedSpaceCriticalSetPushforward

section DifferentiableCriticalSetPushforward

open Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma image_ellipticCriticalSet_inter_eq_of_fderiv_zero_iff
    {G : E → F} {u : F → ℝ} {u₀ : E → ℝ} {U S : Set E} (hSU : S ⊆ U)
    (hiff : ∀ x ∈ S, fderiv ℝ u₀ x = 0 ↔ fderiv ℝ u (G x) = 0) :
    G '' (ellipticCriticalSet u₀ U ∩ S) = ellipticCriticalSet u (G '' U) ∩ (G '' S) := by
  ext y
  constructor
  · rintro ⟨x, ⟨hxC, hxS⟩, rfl⟩
    rw [mem_ellipticCriticalSet_iff] at hxC
    rw [mem_inter_iff, mem_ellipticCriticalSet_iff]
    exact ⟨⟨⟨x, hxC.1, rfl⟩, (hiff x hxS).mp hxC.2⟩, ⟨x, hxS, rfl⟩⟩
  · rintro ⟨hyC, ⟨x, hxS, rfl⟩⟩
    rw [mem_ellipticCriticalSet_iff] at hyC
    refine ⟨x, ⟨?_, hxS⟩, rfl⟩
    rw [mem_ellipticCriticalSet_iff]
    exact ⟨hSU hxS, (hiff x hxS).mpr hyC.2⟩

/-- Critical-set pushforward identity under a differentiable map $G : E \to F$ between real normed
spaces whose differential $DG(x)$ is bijective at every $x \in S \subseteq U$, assuming $U$ is
open, $u$ is differentiable at $G(x)$ for every $x \in S$, and $u_0 = u \circ G$ on $U$. -/
theorem image_ellipticCriticalSet_inter_of_differentiableAt
    {G : E → F} {u : F → ℝ} {u₀ : E → ℝ} {U S : Set E}
    (hU : IsOpen U) (hSU : S ⊆ U) (hG : ∀ x ∈ S, DifferentiableAt ℝ G x)
    (hbij : ∀ x ∈ S, Function.Bijective (fderiv ℝ G x))
    (hu : ∀ x ∈ S, DifferentiableAt ℝ u (G x)) (hu₀ : EqOn u₀ (u ∘ G) U) :
    G '' (ellipticCriticalSet u₀ U ∩ S) = ellipticCriticalSet u (G '' U) ∩ (G '' S) := by
  refine image_ellipticCriticalSet_inter_eq_of_fderiv_zero_iff hSU fun x hxS ↦ ?_
  have hev : u₀ =ᶠ[nhds x] u ∘ G :=
    Filter.eventually_of_mem (hU.mem_nhds (hSU hxS)) fun z hz ↦ hu₀ hz
  rw [hev.fderiv_eq, fderiv_comp x (hu x hxS) (hG x hxS)]
  constructor
  · intro h0
    ext w
    obtain ⟨v, rfl⟩ := (hbij x hxS).2 w
    simpa using DFunLike.congr_fun h0 v
  · intro h0
    rw [h0, ContinuousLinearMap.zero_comp]

end DifferentiableCriticalSetPushforward

section DiffeomorphismCriticalSetBound

open MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal

variable {d : ℕ}

/-- Codimension-two Hausdorff measure bound ($d \ge 2$) for critical sets under an $L$-Lipschitz
map $G : \mathbb{R}^d \to \mathbb{R}^d$ on $S \subseteq U$ with bijective differential on $S$,
assuming $U$ is open, $u$ is differentiable at $G(x)$ for all $x \in S$, and $u_0 = u \circ G$ on
$U$. -/
theorem hausdorffMeasure_ellipticCriticalSet_image_le_of_differentiableAt
    (hd : 2 ≤ d) {L : ℝ≥0} {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {U S : Set (EuclideanSpace ℝ (Fin d))}
    (hLip : LipschitzOnWith L G S) (hU : IsOpen U) (hSU : S ⊆ U)
    (hG : ∀ x ∈ S, DifferentiableAt ℝ G x) (hbij : ∀ x ∈ S, Function.Bijective (fderiv ℝ G x))
    (hu : ∀ x ∈ S, DifferentiableAt ℝ u (G x)) (hu₀ : EqOn u₀ (u ∘ G) U) :
    μH[(d - 2 : ℝ)] (ellipticCriticalSet u (G '' U) ∩ (G '' S)) ≤
      (L : ℝ≥0∞) ^ (d - 2 : ℝ) * μH[(d - 2 : ℝ)] (ellipticCriticalSet u₀ U ∩ S) := by
  have hd_nonneg : 0 ≤ (d - 2 : ℝ) := sub_nonneg.mpr (Nat.ofNat_le_cast.mpr hd)
  rw [← image_ellipticCriticalSet_inter_of_differentiableAt hU hSU hG hbij hu hu₀]
  exact (hLip.mono inter_subset_right).hausdorffMeasure_image_le hd_nonneg

/-- Unconditional $C^1$-immersion critical-set pushforward identity on $\mathbb{R}^d$: if
$G \in C^1(U)$ on an open set $U \supseteq S$ has bijective differential $DG(x)$ at every
$x \in S$ and $u_0 = u \circ G$ on $U$, then
$G(\mathcal{C}(u_0, U) \cap S) = \mathcal{C}(u, G(U)) \cap G(S)$ with no differentiability
hypothesis on $u$. -/
theorem image_ellipticCriticalSet_inter_of_contDiffOn
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {U S : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hSU : S ⊆ U) (hG : ContDiffOn ℝ 1 G U)
    (hbij : ∀ x ∈ S, Function.Bijective (fderiv ℝ G x)) (hu₀ : EqOn u₀ (u ∘ G) U) :
    G '' (ellipticCriticalSet u₀ U ∩ S) = ellipticCriticalSet u (G '' U) ∩ (G '' S) := by
  refine image_ellipticCriticalSet_inter_eq_of_fderiv_zero_iff hSU fun x hxS ↦ ?_
  have hxU : x ∈ U := hSU hxS
  have hev : u₀ =ᶠ[nhds x] u ∘ G :=
    Filter.eventually_of_mem (hU.mem_nhds hxU) fun z hz ↦ hu₀ hz
  have hcd : ContDiffAt ℝ 1 G x := hG.contDiffAt (hU.mem_nhds hxU)
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ G x)
      (LinearMap.ker_eq_bot.mpr (hbij x hxS).1) (LinearMap.range_eq_top.mpr (hbij x hxS).2)
  have hstrict : HasStrictFDerivAt G (e : EuclideanSpace ℝ (Fin d) →L[ℝ] _) x :=
    hcd.hasStrictFDerivAt_fderiv one_ne_zero
  by_cases hdu : DifferentiableAt ℝ u (G x)
  · rw [hev.fderiv_eq, fderiv_comp x hdu hstrict.differentiableAt]
    constructor
    · intro h0
      ext w
      obtain ⟨v, rfl⟩ := (hbij x hxS).2 w
      simpa using DFunLike.congr_fun h0 v
    · intro h0
      rw [h0, ContinuousLinearMap.zero_comp]
  · have hndu₀ : ¬ DifferentiableAt ℝ u₀ x := by
      intro hdu₀
      apply hdu
      have hdu₀' : DifferentiableAt ℝ u₀ (hstrict.localInverse G e x (G x)) := by
        rwa [hstrict.localInverse_apply_image]
      have hcomp := hdu₀'.comp (G x) hstrict.to_localInverse.differentiableAt
      have hev_inv : u₀ ∘ hstrict.localInverse G e x =ᶠ[nhds (G x)] u := by
        filter_upwards [hstrict.localInverse_tendsto (hU.mem_nhds hxU),
          hstrict.eventually_right_inverse] with w hwU hwR
        dsimp only [Function.comp_apply]
        rw [hu₀ hwU, Function.comp_apply, hwR]
      exact hcomp.congr_of_eventuallyEq hev_inv.symm
    rw [fderiv_zero_of_not_differentiableAt hndu₀, fderiv_zero_of_not_differentiableAt hdu]

/-- Unconditional $C^1$-immersion codimension-two Hausdorff measure critical-set bound ($d \ge 2$):
if $G \in C^1(U)$ is $L$-Lipschitz on $S \subseteq U$ with bijective differential on $S$ and
$u_0 = u \circ G$ on open $U$, then
$\mathcal{H}^{d-2}(\mathcal{C}(u, G(U)) \cap G(S)) \le L^{d-2}
\mathcal{H}^{d-2}(\mathcal{C}(u_0, U) \cap S)$ without assuming differentiability of $u$. -/
theorem hausdorffMeasure_ellipticCriticalSet_image_le_of_contDiffOn
    (hd : 2 ≤ d) {L : ℝ≥0} {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {U S : Set (EuclideanSpace ℝ (Fin d))}
    (hLip : LipschitzOnWith L G S) (hU : IsOpen U) (hSU : S ⊆ U) (hG : ContDiffOn ℝ 1 G U)
    (hbij : ∀ x ∈ S, Function.Bijective (fderiv ℝ G x)) (hu₀ : EqOn u₀ (u ∘ G) U) :
    μH[(d - 2 : ℝ)] (ellipticCriticalSet u (G '' U) ∩ (G '' S)) ≤
      (L : ℝ≥0∞) ^ (d - 2 : ℝ) * μH[(d - 2 : ℝ)] (ellipticCriticalSet u₀ U ∩ S) := by
  have hd_nonneg : 0 ≤ (d - 2 : ℝ) := sub_nonneg.mpr (Nat.ofNat_le_cast.mpr hd)
  rw [← image_ellipticCriticalSet_inter_of_contDiffOn hU hSU hG hbij hu₀]
  exact (hLip.mono inter_subset_right).hausdorffMeasure_image_le hd_nonneg

end DiffeomorphismCriticalSetBound

section CollarAndCoveringBounds

open MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise

/-- Exact Hausdorff $s$-measure scaling under affine translation-dilation
$z \mapsto x_0 + r_0 z$ on $\mathbb{R}^d$ ($r_0 > 0$, $s \ge 0$):
$\mathcal{H}^s(\{x_0 + r_0 z : z \in S\}) = r_0^s \, \mathcal{H}^s(S)$. -/
theorem hausdorffMeasure_add_smul_image {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    {r₀ s : ℝ} (hr₀ : 0 < r₀) (hs : 0 ≤ s) (S : Set (EuclideanSpace ℝ (Fin d))) :
    μH[s] ((fun z ↦ x₀ + r₀ • z) '' S) = ENNReal.ofReal (r₀ ^ s) * μH[s] S := by
  have himg : (fun z ↦ x₀ + r₀ • z) '' S =
      (IsometryEquiv.vaddConst x₀) '' (r₀ • S) := by
    ext y
    simp only [mem_image, IsometryEquiv.vaddConst_apply, vadd_eq_add, mem_smul_set]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ ⟨r₀ • z, ⟨z, hz, rfl⟩, by rw [add_comm]; exact hzy⟩,
      fun ⟨_, ⟨z, hz, rfl⟩, hzy⟩ ↦ ⟨z, hz, by rw [add_comm]; exact hzy⟩⟩
  rw [himg, IsometryEquiv.hausdorffMeasure_image, Measure.hausdorffMeasure_smul₀ hs hr₀.ne',
    ENNReal.smul_def, smul_eq_mul, ENNReal.coe_rpow_of_nonneg _ hs,
    Real.nnNorm_of_nonneg hr₀.le, ENNReal.coe_nnreal_eq, NNReal.coe_mk,
    ← ENNReal.ofReal_rpow_of_pos hr₀]

private lemma coe_nnreal_rpow_codim_two {d : ℕ} (hd : 2 ≤ d) (K : ℝ≥0) :
    ((K : ℝ≥0∞) ^ (d - 2 : ℝ)) = ENNReal.ofReal ((K : ℝ) ^ (d - 2)) := by
  rw [show (d - 2 : ℝ) = ((d - 2 : ℕ) : ℝ) by rw [Nat.cast_sub hd]; norm_num,
    ENNReal.rpow_natCast, ENNReal.ofReal_pow (NNReal.coe_nonneg K), ENNReal.ofReal_coe_nnreal]

/-- Closure-relative boundary critical-set Hausdorff codimension-two pushforward estimate along a
$K$-Lipschitz map $G : \mathbb{R}^d \to \mathbb{R}^d$ ($d \ge 2$) on $S \subseteq U$ transferring
closure-relative critical points of $u$ on $\overline{D}$ to interior critical points of
$\tilde{u}$ on $U$. -/
theorem hausdorffMeasure_boundaryCriticalSet_image_le {d : ℕ} (hd : 2 ≤ d)
    {D U S : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u u_tilde : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ≥0}
    (hS : S ⊆ U)
    (hcrit : ∀ x ∈ S, fderivWithin ℝ u (closure D) (G x) = 0 → fderiv ℝ u_tilde x = 0)
    (hLip : LipschitzOnWith K G S) :
    μH[(d - 2 : ℝ)] (boundaryCriticalSet u D ∩ G '' S) ≤
      ENNReal.ofReal ((K : ℝ) ^ (d - 2)) *
        μH[(d - 2 : ℝ)] (ellipticCriticalSet u_tilde U ∩ S) := by
  have hsub_img : boundaryCriticalSet u D ∩ G '' S ⊆
      G '' (ellipticCriticalSet u_tilde U ∩ S) := by
    rintro y ⟨hy_crit, x, hxS, rfl⟩
    rw [mem_boundaryCriticalSet_iff] at hy_crit
    refine ⟨x, ⟨?_, hxS⟩, rfl⟩
    rw [mem_ellipticCriticalSet_iff]
    exact ⟨hS hxS, hcrit x hxS hy_crit.2⟩
  have hd2_nonneg : 0 ≤ (d - 2 : ℝ) := sub_nonneg.mpr (Nat.ofNat_le_cast.mpr hd)
  calc μH[(d - 2 : ℝ)] (boundaryCriticalSet u D ∩ G '' S)
      ≤ μH[(d - 2 : ℝ)] (G '' (ellipticCriticalSet u_tilde U ∩ S)) := measure_mono hsub_img
    _ ≤ (K : ℝ≥0∞) ^ (d - 2 : ℝ) * μH[(d - 2 : ℝ)] (ellipticCriticalSet u_tilde U ∩ S) :=
        (hLip.mono inter_subset_right).hausdorffMeasure_image_le hd2_nonneg
    _ = ENNReal.ofReal ((K : ℝ) ^ (d - 2)) *
          μH[(d - 2 : ℝ)] (ellipticCriticalSet u_tilde U ∩ S) := by
        rw [coe_nnreal_rpow_codim_two hd K]

/-- Local boundary-collar codimension-two Hausdorff measure bound ($d \ge 2$) on
$\mathcal{C}_{\overline{D}}(u) \cap G(S)$ deduced from an interior ball critical-set bound on
$\mathcal{C}(\tilde{u}, B_{4 r_0}(x_0)) \cap B_{r_0}(x_0)$ when $S \subseteq B_{r_0}(x_0)$
($r_0 > 0$) and $G$ is $K$-Lipschitz on $S$. -/
theorem hausdorffMeasure_boundaryCriticalSet_image_le_of_ball_bound {d : ℕ} (hd : 2 ≤ d)
    {D S : Set (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ C : ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u u_tilde : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ≥0}
    (hr₀ : 0 < r₀) (hS_sub : S ⊆ ball x₀ r₀)
    (hcrit : ∀ x ∈ S, fderivWithin ℝ u (closure D) (G x) = 0 → fderiv ℝ u_tilde x = 0)
    (hLip : LipschitzOnWith K G S)
    (hball : μH[(d - 2 : ℝ)] (ellipticCriticalSet u_tilde (ball x₀ (4 * r₀)) ∩ ball x₀ r₀) ≤
      ENNReal.ofReal (C * r₀ ^ (d - 2 : ℝ))) :
    μH[(d - 2 : ℝ)] (boundaryCriticalSet u D ∩ G '' S) ≤
      ENNReal.ofReal (C * ((K : ℝ) ^ (d - 2) * r₀ ^ (d - 2 : ℝ))) := by
  have hS_4 : S ⊆ ball x₀ (4 * r₀) := hS_sub.trans (ball_subset_ball (by linarith))
  have hpush := hausdorffMeasure_boundaryCriticalSet_image_le hd hS_4 hcrit hLip
  have hbound := (measure_mono (inter_subset_inter_right _ hS_sub)).trans hball
  have hrhs : ENNReal.ofReal ((K : ℝ) ^ (d - 2)) * ENNReal.ofReal (C * r₀ ^ (d - 2 : ℝ)) =
      ENNReal.ofReal (C * ((K : ℝ) ^ (d - 2) * r₀ ^ (d - 2 : ℝ))) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg (NNReal.coe_nonneg K) _)]
    ring_nf
  exact hpush.trans ((mul_le_mul_right hbound _).trans_eq hrhs)

/-- Finite-covering Hausdorff $s$-measure subadditivity on a Borel extended metric space $X$:
if $W \subseteq \bigcup_{i \in I} V_i$ for a finite index set $I$, then
$\mathcal{H}^s(E \cap W) \le \sum_{i \in I} \mathcal{H}^s(E \cap V_i)$. -/
theorem hausdorffMeasure_inter_le_sum_of_subset_biUnion {X ι : Type*}
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (s : ℝ) (E : Set X) {W : Set X} (I : Finset ι) (V : ι → Set X) (hcov : W ⊆ ⋃ i ∈ I, V i) :
    μH[s] (E ∩ W) ≤ ∑ i ∈ I, μH[s] (E ∩ V i) := by
  have hsub : E ∩ W ⊆ ⋃ i ∈ I, (E ∩ V i) := fun x ⟨hxE, hxW⟩ ↦ by
    obtain ⟨i, hiI, hxi⟩ := mem_iUnion₂.mp (hcov hxW)
    exact mem_iUnion₂.mpr ⟨i, hiI, hxE, hxi⟩
  exact (measure_mono hsub).trans (measure_biUnion_finset_le I fun i ↦ E ∩ V i)

end CollarAndCoveringBounds
