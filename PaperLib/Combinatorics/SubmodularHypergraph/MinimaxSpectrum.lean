module

public import PaperLib.Analysis.CalculusOfVariations.BorsukGenus
public import PaperLib.Combinatorics.SubmodularHypergraph.VariationalEigenpairs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact

/-!
# Nonsmooth Lusternik–Schnirelmann Minimax Spectrum on `𝒮_{p,μ}`

This file develops the Krasnoselskii-genus Lusternik–Schnirelmann minimax theory for locally
Lipschitz even functionals on the weighted `ℓ_{p,μ}` sphere `𝒮_{p,μ}` (`p ≥ 1`) of a finite
submodular hypergraph via a finite-dimensional tent-partition descent deformation and Lebourg's
mean value theorem, and specializes it to the variational spectrum `{λ_k^{(p)}}_{k = 1}^N` of `△_p`.

## Main declarations

* `SubmodularHypergraph.sphereGenusFamily`, `SubmodularHypergraph.IsSphereLocallyLipschitz`,
  `SubmodularHypergraph.sphereProj`, `SubmodularHypergraph.zeroHomogExt`,
  `SubmodularHypergraph.lsCriticalSet`, `SubmodularHypergraph.lsMinimaxValue`,
  `SubmodularHypergraph.minimaxEigenvalue`.
* `SubmodularHypergraph.subspace_inter_mem_sphereGenusFamily`,
  `SubmodularHypergraph.krasnoselskiiGenus_lsCriticalSet_ge_of_eq`,
  `SubmodularHypergraph.exists_mem_lsCriticalSet_of_minimizingSet`.
* `SubmodularHypergraph.exists_isEigenpair_minimaxEigenvalue`,
  `SubmodularHypergraph.exists_isEigenpair_of_minimizingSet`,
  `SubmodularHypergraph.krasnoselskiiGenus_eigenpairSet_ge_of_eq`,
  `SubmodularHypergraph.minimaxEigenvalue_one_eq_zero`,
  `SubmodularHypergraph.minimaxEigenvalue_two_pos_of_isConnected`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Finset InnerProductSpace Pointwise Topology

namespace SubmodularHypergraph

open PaperLib.Analysis.CalculusOfVariations

/-! ### Krasnoselskii genus family `ℱ_k(𝒮_{p,μ})` and subspace-sphere intersections -/

section GenusFamily

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SubmodularHypergraph V)

/-- The admissible Krasnoselskii minimax family `ℱ_k(𝒮_{p,μ})` of closed symmetric subsets
`A ⊆ G.lpMuSphereEuc p` with Krasnoselskii genus `γ(A) ≥ k`. -/
def sphereGenusFamily (p : ℝ) (k : ℕ) : Set (Set (EuclideanSpace ℝ V)) :=
  {A : Set (EuclideanSpace ℝ V) |
    A ⊆ G.lpMuSphereEuc p ∧ IsClosed A ∧ IsSymmetric A ∧
      (k : ℕ∞) ≤ krasnoselskiiGenus A}

/-- Definitional formula for `SubmodularHypergraph.sphereGenusFamily`. -/
theorem sphereGenusFamily_def (p : ℝ) (k : ℕ) :
    G.sphereGenusFamily p k =
      {A : Set (EuclideanSpace ℝ V) |
        A ⊆ G.lpMuSphereEuc p ∧ IsClosed A ∧ IsSymmetric A ∧
          (k : ℕ∞) ≤ krasnoselskiiGenus A} := rfl

/-- Antitonicity `ℱ_{k₂}(𝒮_{p,μ}) ⊆ ℱ_{k₁}(𝒮_{p,μ})` for `k₁ ≤ k₂`. -/
theorem sphereGenusFamily_anti {p : ℝ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    G.sphereGenusFamily p k₂ ⊆ G.sphereGenusFamily p k₁ :=
  fun _ ⟨hsub, hcl, hsym, hgen⟩ ↦
    ⟨hsub, hcl, hsym, (Nat.cast_le.mpr hk).trans hgen⟩

/-- Every `A ∈ G.sphereGenusFamily p k` (`0 < p`) is compact. -/
theorem isCompact_of_mem_sphereGenusFamily {p : ℝ} (hp : 0 < p) {k : ℕ}
    {A : Set (EuclideanSpace ℝ V)} (hA : A ∈ G.sphereGenusFamily p k) :
    IsCompact A :=
  (G.isCompact_lpMuSphereEuc hp).of_isClosed_subset hA.2.1 hA.1

/-- Every `A ∈ G.sphereGenusFamily p k` with `1 ≤ k` is nonempty. -/
theorem nonempty_of_mem_sphereGenusFamily {p : ℝ} {k : ℕ} (hk : 1 ≤ k)
    {A : Set (EuclideanSpace ℝ V)} (hA : A ∈ G.sphereGenusFamily p k) :
    A.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  rintro rfl
  have hgen := hA.2.2.2
  rw [krasnoselskiiGenus_empty] at hgen
  exact absurd (Nat.cast_le.mp hgen) (by omega)

/-- **Borsuk–Ulam subspace-sphere genus theorem**: for every linear subspace
`W : Submodule ℝ (EuclideanSpace ℝ V)` and `0 < p`, the intersection `(W : Set _) ∩ 𝒮_{p,μ}`
belongs to `G.sphereGenusFamily p (Module.finrank ℝ W)`. -/
theorem subspace_inter_mem_sphereGenusFamily {p : ℝ} (hp : 0 < p)
    (W : Submodule ℝ (EuclideanSpace ℝ V)) :
    ((W : Set (EuclideanSpace ℝ V)) ∩ G.lpMuSphereEuc p) ∈
      G.sphereGenusFamily p (Module.finrank ℝ W) := by
  have hcl_W : IsClosed (W : Set (EuclideanSpace ℝ V)) := Submodule.isClosed_of_finiteDimensional W
  have hcl_S : IsClosed (G.lpMuSphereEuc p) := (G.isCompact_lpMuSphereEuc hp).isClosed
  have hsym_W : IsSymmetric (W : Set (EuclideanSpace ℝ V)) := fun x hx ↦ W.neg_mem hx
  have hsym_S : IsSymmetric (G.lpMuSphereEuc p) := fun x hx ↦ by
    rw [lpMuSphereEuc_def, Set.mem_ofPred_eq] at hx ⊢
    simpa using hx
  refine ⟨Set.inter_subset_right, hcl_W.inter hcl_S, hsym_W.inter hsym_S, ?_⟩
  let U : Set W := {w : W | G.lpMuNorm p w.1.ofLp < 1}
  have hnorm_cont : Continuous (fun w : W ↦ G.lpMuNorm p w.1.ofLp) :=
    (G.continuous_lpMuNorm hp).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  have hU_open : IsOpen U := isOpen_lt hnorm_cont continuous_const
  have hU_symm : IsSymmetric U := fun w hw ↦ by
    have hw' : G.lpMuNorm p w.1.ofLp < 1 := hw
    change G.lpMuNorm p (-w.1).ofLp < 1
    simpa using hw'
  have h0_mem : (0 : W) ∈ U := by
    change G.lpMuNorm p (0 : V → ℝ) < 1
    rw [(G.lpMuNorm_eq_zero_iff hp).mpr rfl]
    exact one_pos
  have hU_bdd : Bornology.IsBounded U := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨√(∑ v : V, ((G.mu v)⁻¹ ^ (1 / p)) ^ 2), fun w hw ↦ ?_⟩
    have hw' : G.lpMuNorm p w.1.ofLp < 1 := hw
    have hpow_le : G.lpMuNormPow p w.1.ofLp ≤ 1 := by
      rw [← G.lpMuNorm_rpow hp]
      exact (Real.rpow_le_rpow (G.lpMuNorm_nonneg p _) hw'.le hp.le).trans_eq (Real.one_rpow p)
    have hcoord : ∀ v : V, |w.1.ofLp v| ≤ (G.mu v)⁻¹ ^ (1 / p) := by
      intro v
      have hterm : G.mu v * |w.1.ofLp v| ^ p ≤ 1 :=
        (Finset.single_le_sum
          (f := fun u : V ↦ G.mu u * |w.1.ofLp u| ^ p)
          (fun u _ ↦ mul_nonneg (G.mu_pos u).le (Real.rpow_nonneg (abs_nonneg _) p))
          (Finset.mem_univ v)).trans hpow_le
      have habsp : |w.1.ofLp v| ^ p ≤ (G.mu v)⁻¹ := by
        have hμ := G.mu_pos v
        calc |w.1.ofLp v| ^ p = (G.mu v)⁻¹ * (G.mu v * |w.1.ofLp v| ^ p) := by field_simp [hμ.ne']
          _ ≤ (G.mu v)⁻¹ * 1 := mul_le_mul_of_nonneg_left hterm (inv_nonneg.mpr hμ.le)
          _ = (G.mu v)⁻¹ := mul_one _
      calc |w.1.ofLp v|
        _ = (|w.1.ofLp v| ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
        _ ≤ (G.mu v)⁻¹ ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) habsp (one_div_nonneg.mpr hp.le)
    have hnorm_w : ‖w‖ = √(‖w.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg w.1)).symm
    rw [hnorm_w, PiLp.norm_sq_eq_of_L2]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun v _ ↦ ?_)
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hcoord v) 2
  have hgen_fr := finrank_le_krasnoselskiiGenus_frontier hU_open hU_bdd hU_symm h0_mem
  have himg_sub :
      Subtype.val '' frontier U ⊆ (W : Set (EuclideanSpace ℝ V)) ∩ G.lpMuSphereEuc p := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨w.2, ?_⟩
    have hcl_le : closure U ⊆ {z : W | G.lpMuNorm p z.1.ofLp ≤ 1} :=
      closure_minimal (fun _ (hz : G.lpMuNorm p _ < 1) ↦ hz.le)
        (isClosed_le hnorm_cont continuous_const)
    have hle1 : G.lpMuNorm p w.1.ofLp ≤ 1 := hcl_le hw.1
    have hge1 : 1 ≤ G.lpMuNorm p w.1.ofLp := by
      have hw2 := hw.2
      rw [hU_open.interior_eq] at hw2
      exact not_lt.mp hw2
    exact le_antisymm hle1 hge1
  exact hgen_fr.trans
    ((krasnoselskiiGenus_le_image continuous_subtype_val.continuousOn
      (fun _ _ ↦ rfl)).trans (krasnoselskiiGenus_mono himg_sub))

/-- For all `0 < p` and `k ≤ Fintype.card V`, `G.sphereGenusFamily p k` contains `𝒮_{p,μ}` itself
and is therefore nonempty. -/
theorem lpMuSphereEuc_mem_sphereGenusFamily {p : ℝ} (hp : 0 < p) {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    G.lpMuSphereEuc p ∈ G.sphereGenusFamily p k := by
  have htop := G.subspace_inter_mem_sphereGenusFamily hp ⊤
  have hcoe : ((⊤ : Submodule ℝ (EuclideanSpace ℝ V)) : Set (EuclideanSpace ℝ V)) =
      Set.univ := rfl
  rw [hcoe, Set.univ_inter, finrank_top, finrank_euclideanSpace] at htop
  exact G.sphereGenusFamily_anti hk htop

end GenusFamily

/-! ### Locally Lipschitz functionals on `𝒮_{p,μ}`, `0`-homogeneous extensions, and deformation -/

section NonsmoothLusternikSchnirelmann

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SubmodularHypergraph V)

omit [Fintype V] [DecidableEq V] in
private theorem continuous_finset_sum_of {X Y ι : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [AddCommMonoid Y] [ContinuousAdd Y] (s : Finset ι)
    {f : ι → X → Y} (hf : ∀ i ∈ s, Continuous (f i)) :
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

/-- Local Lipschitz continuity of `g : EuclideanSpace ℝ V → ℝ` restricted to `G.lpMuSphereEuc p`.
-/
def IsSphereLocallyLipschitz (p : ℝ) (g : EuclideanSpace ℝ V → ℝ) : Prop :=
  ∀ x ∈ G.lpMuSphereEuc p, ∃ U ∈ 𝓝 x, ∃ C ≥ 0,
    ∀ y ∈ G.lpMuSphereEuc p ∩ U, ∀ z ∈ G.lpMuSphereEuc p ∩ U, |g y - g z| ≤ C * ‖y - z‖

/-- Definitional formula for `SubmodularHypergraph.IsSphereLocallyLipschitz`. -/
theorem isSphereLocallyLipschitz_def (p : ℝ) (g : EuclideanSpace ℝ V → ℝ) :
    G.IsSphereLocallyLipschitz p g =
      (∀ x ∈ G.lpMuSphereEuc p, ∃ U ∈ 𝓝 x, ∃ C ≥ 0,
        ∀ y ∈ G.lpMuSphereEuc p ∩ U, ∀ z ∈ G.lpMuSphereEuc p ∩ U, |g y - g z| ≤ C * ‖y - z‖) := rfl

/-- Radial `ℓ_{p,μ}` projection `π_{p,μ}(z) = ‖z‖_{ℓ_p,μ}^{-1} • z` onto `G.lpMuSphereEuc p`. -/
def sphereProj (p : ℝ) (z : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  (G.lpMuNorm p z.ofLp)⁻¹ • z

/-- Definitional formula for `SubmodularHypergraph.sphereProj`. -/
theorem sphereProj_def (p : ℝ) (z : EuclideanSpace ℝ V) :
    G.sphereProj p z = (G.lpMuNorm p z.ofLp)⁻¹ • z := rfl

/-- The `0`-homogeneous extension `ĝ(z) = g(π_{p,μ}(z))` (with `ĝ(0) = 0`) of `g` from `𝒮_{p,μ}` to
`EuclideanSpace ℝ V`. -/
def zeroHomogExt (p : ℝ) (g : EuclideanSpace ℝ V → ℝ) (z : EuclideanSpace ℝ V) : ℝ :=
  if z = 0 then 0 else g (G.sphereProj p z)

/-- Definitional formula for `SubmodularHypergraph.zeroHomogExt`. -/
theorem zeroHomogExt_def (p : ℝ) (g : EuclideanSpace ℝ V → ℝ) (z : EuclideanSpace ℝ V) :
    G.zeroHomogExt p g z = if z = 0 then 0 else g (G.sphereProj p z) := rfl

/-- Oddness of `G.sphereProj p`. -/
@[simp]
theorem sphereProj_neg (p : ℝ) (z : EuclideanSpace ℝ V) :
    G.sphereProj p (-z) = -G.sphereProj p z := by
  simp [sphereProj_def]

/-- Positive `0`-homogeneity of `G.sphereProj p` (`0 < p`, `0 < c`). -/
theorem sphereProj_smul_pos {p c : ℝ} (hp : 0 < p) (hc : 0 < c) (z : EuclideanSpace ℝ V) :
    G.sphereProj p (c • z) = G.sphereProj p z := by
  by_cases hz : z = 0
  · subst hz; simp [sphereProj_def]
  have hz_ofLp : z.ofLp ≠ 0 := fun h ↦ hz (WithLp.ofLp_injective 2 h)
  have hpos := G.lpMuNorm_pos_of_ne_zero hp hz_ofLp
  rw [sphereProj_def, sphereProj_def]
  have hcz : (c • z).ofLp = c • z.ofLp := rfl
  rw [hcz, G.lpMuNorm_smul hp, abs_of_pos hc, mul_inv, smul_smul]
  congr 1; field_simp [hc.ne', hpos.ne']

/-- For `0 < p` and `z ≠ 0`, `G.sphereProj p z ∈ G.lpMuSphereEuc p`. -/
theorem sphereProj_mem_lpMuSphereEuc {p : ℝ} (hp : 0 < p) {z : EuclideanSpace ℝ V} (hz : z ≠ 0) :
    G.sphereProj p z ∈ G.lpMuSphereEuc p := by
  have hz_ofLp : z.ofLp ≠ 0 := fun h ↦ hz (WithLp.ofLp_injective 2 h)
  have hpos := G.lpMuNorm_pos_of_ne_zero hp hz_ofLp
  rw [lpMuSphereEuc_def, Set.mem_ofPred_eq, sphereProj_def]
  change G.lpMuNorm p ((G.lpMuNorm p z.ofLp)⁻¹ • z.ofLp) = 1
  rw [G.lpMuNorm_smul hp, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

/-- On `G.lpMuSphereEuc p`, `G.sphereProj p` is the identity. -/
theorem sphereProj_eq_self {p : ℝ} {x : EuclideanSpace ℝ V} (hx : x ∈ G.lpMuSphereEuc p) :
    G.sphereProj p x = x := by
  have h1 : G.lpMuNorm p x.ofLp = 1 := hx
  rw [sphereProj_def, h1, inv_one, one_smul]

/-- On `G.lpMuSphereEuc p` (`0 < p`), `G.zeroHomogExt p g x = g x`. -/
theorem zeroHomogExt_eq_on_sphere {p : ℝ} (hp : 0 < p) (g : EuclideanSpace ℝ V → ℝ)
    {x : EuclideanSpace ℝ V} (hx : x ∈ G.lpMuSphereEuc p) :
    G.zeroHomogExt p g x = g x := by
  have hx0 : x ≠ 0 := fun h ↦ G.ne_zero_of_mem_lpMuSphere hp hx (by simp [h])
  simp only [zeroHomogExt_def, hx0, ↓reduceIte, G.sphereProj_eq_self hx]

/-- Evenness of `G.zeroHomogExt p g` when `g` is even on `G.lpMuSphereEuc p` (`0 < p`). -/
theorem zeroHomogExt_neg {p : ℝ} (hp : 0 < p) {g : EuclideanSpace ℝ V → ℝ}
    (hg_even : ∀ x ∈ G.lpMuSphereEuc p, g (-x) = g x) (z : EuclideanSpace ℝ V) :
    G.zeroHomogExt p g (-z) = G.zeroHomogExt p g z := by
  by_cases hz : z = 0
  · subst hz; simp [zeroHomogExt_def]
  have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
  simp only [zeroHomogExt_def, hnz, hz, ↓reduceIte, sphereProj_neg,
    hg_even (G.sphereProj p z) (G.sphereProj_mem_lpMuSphereEuc hp hz)]

/-- Continuity of `G.sphereProj p` away from `0` (`0 < p`). -/
theorem continuousOn_sphereProj {p : ℝ} (hp : 0 < p) :
    ContinuousOn (G.sphereProj p) {z : EuclideanSpace ℝ V | z ≠ 0} := by
  intro z hz
  have hz_ofLp : z.ofLp ≠ 0 := fun h ↦ hz (WithLp.ofLp_injective 2 h)
  have hpos := G.lpMuNorm_pos_of_ne_zero hp hz_ofLp
  have hc : ContinuousAt (G.sphereProj p) z :=
    ((((G.continuous_lpMuNorm hp).comp (PiLp.continuous_ofLp 2 _)).continuousAt.inv₀
      hpos.ne').smul continuousAt_id)
  exact hc.continuousWithinAt

/-- Every `g` satisfying `G.IsSphereLocallyLipschitz p g` is continuous on `G.lpMuSphereEuc p`. -/
theorem continuousOn_of_isSphereLocallyLipschitz {p : ℝ} {g : EuclideanSpace ℝ V → ℝ}
    (hg : G.IsSphereLocallyLipschitz p g) :
    ContinuousOn g (G.lpMuSphereEuc p) := by
  intro x hx
  obtain ⟨U, hU, C, hC, hlip⟩ := hg x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  let δ : ℝ := min r (ε / (C + 1))
  have hδ : 0 < δ := lt_min hr (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun y hyS hy_dist ↦ ?_⟩
  have hyU : y ∈ U := hball (Metric.mem_ball.mpr (hy_dist.trans_le (min_le_left _ _)))
  have hxU : x ∈ U := mem_of_mem_nhds hU
  have hle := hlip y ⟨hyS, hyU⟩ x ⟨hx, hxU⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hy_dist
  calc |g y - g x| ≤ C * ‖y - x‖ := hle
    _ ≤ (C + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C + 1) * δ := mul_lt_mul_of_pos_left hy_dist (by positivity)
    _ ≤ (C + 1) * (ε / (C + 1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private theorem abs_lpMuNorm_sub_le {p : ℝ} (hp : 1 ≤ p) (y z : EuclideanSpace ℝ V) :
    |G.lpMuNorm p y.ofLp - G.lpMuNorm p z.ofLp| ≤
      (G.vol Finset.univ) ^ (1 / p) * ‖y - z‖ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have htri : |G.lpMuNorm p y.ofLp - G.lpMuNorm p z.ofLp| ≤ G.lpMuNorm p (y - z).ofLp := by
    rw [abs_sub_le_iff]
    constructor
    · have h1 := G.lpMuNorm_add_le hp z.ofLp (y - z).ofLp
      have heq : z.ofLp + (y - z).ofLp = y.ofLp := by ext v; simp
      rw [heq] at h1; linarith
    · have h2 := G.lpMuNorm_add_le hp y.ofLp (z - y).ofLp
      have heq : y.ofLp + (z - y).ofLp = z.ofLp := by ext v; simp
      have hneg : G.lpMuNorm p (z - y).ofLp = G.lpMuNorm p (y - z).ofLp := by
        rw [← G.lpMuNorm_neg p (y - z).ofLp]
        congr 1; ext v; simp
      rw [heq, hneg] at h2; linarith
  refine htri.trans ?_
  have hpow : G.lpMuNormPow p (y - z).ofLp ≤ G.vol Finset.univ * ‖y - z‖ ^ p := by
    rw [lpMuNormPow_def, vol_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le) (G.mu_pos v).le
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) v
  calc G.lpMuNorm p (y - z).ofLp
    _ ≤ (G.vol Finset.univ * ‖y - z‖ ^ p) ^ (1 / p) := by
      rw [lpMuNorm_def]
      exact Real.rpow_le_rpow (G.lpMuNormPow_nonneg p _) hpow (one_div_nonneg.mpr hp0.le)
    _ = (G.vol Finset.univ) ^ (1 / p) * ‖y - z‖ := by
      rw [Real.mul_rpow (G.vol_nonneg Finset.univ) (Real.rpow_nonneg (norm_nonneg _) p),
        ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- If `1 ≤ p` and `G.IsSphereLocallyLipschitz p g`, then `G.zeroHomogExt p g` is locally Lipschitz
at every `x ≠ 0`. -/
theorem isLocallyLipschitzAt_zeroHomogExt {p : ℝ} (hp : 1 ≤ p) {g : EuclideanSpace ℝ V → ℝ}
    (hg : G.IsSphereLocallyLipschitz p g) {x : EuclideanSpace ℝ V} (hx : x ≠ 0) :
    VariationalAnalysis.IsLocallyLipschitzAt (G.zeroHomogExt p g) x := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hx_ofLp : x.ofLp ≠ 0 := fun h ↦ hx (WithLp.ofLp_injective 2 h)
  have hnx : 0 < G.lpMuNorm p x.ofLp := G.lpMuNorm_pos_of_ne_zero hp0 hx_ofLp
  let x₀ := G.sphereProj p x
  have hx₀_mem : x₀ ∈ G.lpMuSphereEuc p := G.sphereProj_mem_lpMuSphereEuc hp0 hx
  obtain ⟨U, hU, C, hC, hlip⟩ := hg x₀ hx₀_mem
  have hproj_cont : ContinuousAt (G.sphereProj p) x :=
    (G.continuousOn_sphereProj hp0).continuousAt (isOpen_ne.mem_nhds hx)
  let m : ℝ := G.lpMuNorm p x.ofLp / 2
  have hm : 0 < m := half_pos hnx
  have hm_nhds : {z : EuclideanSpace ℝ V | m < G.lpMuNorm p z.ofLp} ∈ 𝓝 x :=
    (((G.continuous_lpMuNorm hp0).comp (PiLp.continuous_ofLp 2 _)).continuousAt).eventually
      (Ioi_mem_nhds (by dsimp [m]; linarith))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem (hproj_cont.preimage_mem_nhds hU) hm_nhds)
      (isOpen_ne.mem_nhds hx))
  let Bnorm : ℝ := ‖x‖ + r
  let Kn : ℝ := (G.vol Finset.univ) ^ (1 / p)
  let Kproj : ℝ := (m + Bnorm * Kn) / m ^ 2
  have hKn_nn : 0 ≤ Kn := Real.rpow_nonneg (G.vol_nonneg Finset.univ) _
  have hB_nn : 0 ≤ Bnorm := by dsimp [Bnorm]; positivity
  have hKp_nn : 0 ≤ Kproj := div_nonneg (by positivity) (sq_nonneg m)
  refine ⟨C * Kproj, mul_nonneg hC hKp_nn, Metric.ball x r, Metric.ball_mem_nhds x hr,
    fun y hy z hz ↦ ?_⟩
  rcases hball hy with ⟨⟨hyU, hym⟩, hy0⟩
  rcases hball hz with ⟨⟨hzU, hzm⟩, hz0⟩
  have hny : 0 < G.lpMuNorm p y.ofLp := hm.trans hym
  have hnz : 0 < G.lpMuNorm p z.ofLp := hm.trans hzm
  have hy_ne : y ≠ 0 := hy0
  have hz_ne : z ≠ 0 := hz0
  simp only [zeroHomogExt_def, hy_ne, hz_ne, ↓reduceIte]
  have hg_le := hlip (G.sphereProj p y) ⟨G.sphereProj_mem_lpMuSphereEuc hp0 hy0, hyU⟩
    (G.sphereProj p z) ⟨G.sphereProj_mem_lpMuSphereEuc hp0 hz0, hzU⟩
  have hy_norm : ‖y‖ ≤ Bnorm := by
    have hd : ‖y - x‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hy
    calc ‖y‖ = ‖(y - x) + x‖ := by abel_nf
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ Bnorm := by dsimp [Bnorm]; linarith
  have hproj_le : ‖G.sphereProj p y - G.sphereProj p z‖ ≤ Kproj * ‖y - z‖ := by
    have hsplit : G.sphereProj p y - G.sphereProj p z =
        (G.lpMuNorm p z.ofLp)⁻¹ • (y - z) +
          ((G.lpMuNorm p z.ofLp - G.lpMuNorm p y.ofLp) /
            (G.lpMuNorm p y.ofLp * G.lpMuNorm p z.ofLp)) • y := by
      rw [sphereProj_def, sphereProj_def]
      ext v
      simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      field_simp [hny.ne', hnz.ne']
      ring
    rw [hsplit]
    have ht1 : ‖(G.lpMuNorm p z.ofLp)⁻¹ • (y - z)‖ ≤ (m / m ^ 2) * ‖y - z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnz]
      have hinv : (G.lpMuNorm p z.ofLp)⁻¹ ≤ m / m ^ 2 := by
        have hmeq : m / m ^ 2 = m⁻¹ := by field_simp [hm.ne']
        rw [hmeq]; exact inv_anti₀ hm hzm.le
      exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
    have ht2 : ‖((G.lpMuNorm p z.ofLp - G.lpMuNorm p y.ofLp) /
        (G.lpMuNorm p y.ofLp * G.lpMuNorm p z.ofLp)) • y‖ ≤
        (Bnorm * Kn / m ^ 2) * ‖y - z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hny hnz)]
      have hnum : |G.lpMuNorm p z.ofLp - G.lpMuNorm p y.ofLp| ≤ Kn * ‖y - z‖ := by
        rw [abs_sub_comm]; exact G.abs_lpMuNorm_sub_le hp y z
      have hden : m ^ 2 ≤ G.lpMuNorm p y.ofLp * G.lpMuNorm p z.ofLp := by
        rw [sq]; exact mul_le_mul hym.le hzm.le hm.le hny.le
      have hq : |G.lpMuNorm p z.ofLp - G.lpMuNorm p y.ofLp| /
          (G.lpMuNorm p y.ofLp * G.lpMuNorm p z.ofLp) ≤ (Kn * ‖y - z‖) / m ^ 2 :=
        div_le_div₀ (mul_nonneg hKn_nn (norm_nonneg _)) hnum (sq_pos_of_pos hm) hden
      calc (|G.lpMuNorm p z.ofLp - G.lpMuNorm p y.ofLp| /
            (G.lpMuNorm p y.ofLp * G.lpMuNorm p z.ofLp)) * ‖y‖
        _ ≤ ((Kn * ‖y - z‖) / m ^ 2) * Bnorm :=
          mul_le_mul hq hy_norm (norm_nonneg _)
            (div_nonneg (mul_nonneg hKn_nn (norm_nonneg _)) (sq_nonneg m))
        _ = (Bnorm * Kn / m ^ 2) * ‖y - z‖ := by ring
    calc ‖(G.lpMuNorm p z.ofLp)⁻¹ • (y - z) +
          ((G.lpMuNorm p z.ofLp - G.lpMuNorm p y.ofLp) /
            (G.lpMuNorm p y.ofLp * G.lpMuNorm p z.ofLp)) • y‖
      _ ≤ ‖(G.lpMuNorm p z.ofLp)⁻¹ • (y - z)‖ +
          ‖((G.lpMuNorm p z.ofLp - G.lpMuNorm p y.ofLp) /
            (G.lpMuNorm p y.ofLp * G.lpMuNorm p z.ofLp)) • y‖ := norm_add_le _ _
      _ ≤ (m / m ^ 2) * ‖y - z‖ + (Bnorm * Kn / m ^ 2) * ‖y - z‖ := add_le_add ht1 ht2
      _ = Kproj * ‖y - z‖ := by dsimp [Kproj]; ring
  exact hg_le.trans ((mul_le_mul_of_nonneg_left hproj_le hC).trans_eq (mul_assoc _ _ _).symm)

omit [DecidableEq V] in
private theorem neg_mem_clarkeGradSubdiff_even {f : EuclideanSpace ℝ V → ℝ}
    (hf_even : ∀ z, f (-z) = f z) {x ζ : EuclideanSpace ℝ V}
    (hζ : ζ ∈ VariationalAnalysis.clarkeGradSubdiff f x) :
    -ζ ∈ VariationalAnalysis.clarkeGradSubdiff f (-x) := by
  rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le] at hζ ⊢
  intro v
  have hdir : VariationalAnalysis.clarkeDirDeriv f (-x) v =
      VariationalAnalysis.clarkeDirDeriv f x (-v) := by
    rw [VariationalAnalysis.clarkeDirDeriv_def, VariationalAnalysis.clarkeDirDeriv_def]
    have hmap : Filter.map (fun p : EuclideanSpace ℝ V × ℝ ↦
        (Homeomorph.neg (EuclideanSpace ℝ V) p.1, id p.2))
        (𝓝 (-x) ×ˢ 𝓝[>] (0 : ℝ)) = 𝓝 x ×ˢ 𝓝[>] (0 : ℝ) := by
      rw [← Filter.prod_map_map_eq, Filter.map_id,
        (Homeomorph.neg (EuclideanSpace ℝ V)).map_nhds_eq]
      simp
    rw [← hmap, ← Filter.limsup_comp]
    refine congrArg (fun q ↦ Filter.limsup q _) (funext fun p ↦ ?_)
    simp only [Function.comp_apply, id_eq]
    change (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal) =
      (((f (-p.1 + p.2 • (-v)) - f (-p.1)) / p.2 : ℝ) : EReal)
    have h1 : f (-p.1 + p.2 • (-v)) = f (p.1 + p.2 • v) := by
      rw [← hf_even (-p.1 + p.2 • (-v))]; congr 1; simp [smul_neg]; abel
    rw [h1, hf_even p.1]
  rw [hdir, inner_neg_left]
  simpa [inner_neg_right] using hζ (-v)

omit [DecidableEq V] in
private theorem exists_local_descent_ball {f : EuclideanSpace ℝ V → ℝ} {x : EuclideanSpace ℝ V}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f x)
    (h0_not : (0 : EuclideanSpace ℝ V) ∉ VariationalAnalysis.clarkeGradSubdiff f x) :
    ∃ (d : EuclideanSpace ℝ V) (r β : ℝ),
      0 < r ∧ 0 < β ∧
      ∀ z ∈ Metric.ball x (2 * r), ∀ ζ ∈ VariationalAnalysis.clarkeGradSubdiff f z,
        ⟪ζ, d⟫_ℝ ≤ -β := by
  have ⟨K, hK_nn, U, hU, hK⟩ := hf
  have hconv := VariationalAnalysis.convex_clarkeGradSubdiff f x
  have hclosed := VariationalAnalysis.isClosed_clarkeGradSubdiff f x
  obtain ⟨L, u, hL_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hconv hclosed h0_not
  rw [map_zero] at hu_lt
  let d : EuclideanSpace ℝ V := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ V)).symm L
  have hL_eq : ∀ z : EuclideanSpace ℝ V, L z = ⟪z, d⟫_ℝ := fun z ↦ by
    rw [real_inner_comm]
    change L z = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ V) d z
    rw [LinearIsometryEquiv.apply_symm_apply]
  let β : ℝ := -u / 2
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  obtain ⟨rU, hrU, hballU⟩ := Metric.mem_nhds_iff.mp hU
  by_contra! hno
  have hex_seq : ∀ n : ℕ, ∃ z ζ : EuclideanSpace ℝ V,
      z ∈ Metric.ball x (min (rU / 2) (1 / ((n : ℝ) + 1))) ∧
      ζ ∈ VariationalAnalysis.clarkeGradSubdiff f z ∧ -β < ⟪ζ, d⟫_ℝ := by
    intro n
    let rn : ℝ := min (rU / 2) (1 / ((n : ℝ) + 1)) / 2
    have hrn : 0 < rn := by dsimp [rn]; positivity
    obtain ⟨z, hz, ζ, hζ, hgt⟩ := hno d rn β hrn hβ_pos
    exact ⟨z, ζ, by simpa [rn, mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hz, hζ, hgt⟩
  choose z seq_ζ hz_ball hζ_mem hζ_gt using hex_seq
  have hz_tend : Filter.Tendsto z Filter.atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt := Metric.mem_ball.mp (hz_ball n)
    refine hlt.trans_le ((min_le_right _ _).trans ?_)
    rw [one_div_le (by positivity) hε]
    have hN' : 1 / ε ≤ (N : ℝ) := hN.le
    exact hN'.trans (by exact_mod_cast (by omega : N ≤ n + 1))
  have hζ_norm : ∀ n : ℕ, ‖seq_ζ n‖ ≤ K := by
    intro n
    have hz_rU : dist (z n) x < rU / 2 :=
      (Metric.mem_ball.mp (hz_ball n)).trans_le (min_le_left _ _)
    have hlip_zn : VariationalAnalysis.IsLocallyLipschitzWithAt K f (z n) := by
      refine ⟨hK_nn, Metric.ball (z n) (rU / 2), Metric.ball_mem_nhds _ (half_pos hrU),
        fun a ha b hb ↦ hK a ?_ b ?_⟩
      · exact hballU (Metric.mem_ball.mpr
          ((dist_triangle a (z n) x).trans_lt (by linarith [Metric.mem_ball.mp ha])))
      · exact hballU (Metric.mem_ball.mpr
          ((dist_triangle b (z n) x).trans_lt (by linarith [Metric.mem_ball.mp hb])))
    exact hlip_zn.norm_le_of_mem_clarkeGradSubdiff (hζ_mem n)
  have hcomp_ball : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ V) K) :=
    isCompact_closedBall 0 K
  obtain ⟨ζ₀, _, φ, hφ_mono, hφ_tend⟩ := hcomp_ball.tendsto_subseq fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hζ_norm n
  have hζ₀_mem : ζ₀ ∈ VariationalAnalysis.clarkeGradSubdiff f x :=
    VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto hf
      (hz_tend.comp hφ_mono.tendsto_atTop)
      hφ_tend (Filter.Eventually.of_forall fun n ↦ hζ_mem (φ n))
  have hin_lim : Filter.Tendsto (fun m ↦ ⟪seq_ζ (φ m), d⟫_ℝ) Filter.atTop (𝓝 ⟪ζ₀, d⟫_ℝ) := by
    have h1 := ((innerSL ℝ d).continuous.tendsto ζ₀).comp hφ_tend
    rw [innerSL_apply_apply, real_inner_comm] at h1
    exact h1.congr fun m ↦ by
      dsimp only [Function.comp_apply]
      rw [innerSL_apply_apply, real_inner_comm]
  have hge : -β ≤ ⟪ζ₀, d⟫_ℝ :=
    ge_of_tendsto hin_lim (Filter.Eventually.of_forall fun m ↦ (hζ_gt (φ m)).le)
  have hlt_u := hL_lt ζ₀ hζ₀_mem
  rw [hL_eq] at hlt_u
  dsimp [β] at hge
  linarith

omit [DecidableEq V] in
private theorem tent_inner_le {ι : Type*} (I : Finset ι) (c : ι → EuclideanSpace ℝ V)
    (d : ι → EuclideanSpace ℝ V) (r β : ι → ℝ) {f : EuclideanSpace ℝ V → ℝ}
    (hf_even : ∀ z, f (-z) = f z)
    (hdesc : ∀ i ∈ I, ∀ z ∈ Metric.ball (c i) (2 * r i),
      ∀ ζ ∈ VariationalAnalysis.clarkeGradSubdiff f z, ⟪ζ, d i⟫_ℝ ≤ -β i)
    {r_min β_min : ℝ} (hr_min : ∀ i ∈ I, r_min ≤ r i) (hβ_min : ∀ i ∈ I, β_min ≤ β i)
    {y z ζ : EuclideanSpace ℝ V} (hzy : ‖z - y‖ < r_min)
    (hζ : ζ ∈ VariationalAnalysis.clarkeGradSubdiff f z) :
    ⟪ζ, (1 / 2 : ℝ) •
        ((∑ i ∈ I, max 0 (r i - ‖y - c i‖) • d i) -
         (∑ i ∈ I, max 0 (r i - ‖-y - c i‖) • d i))⟫_ℝ ≤
      -(β_min / 2) * ∑ i ∈ I, (max 0 (r i - ‖y - c i‖) + max 0 (r i - ‖-y - c i‖)) := by
  classical
  let ψ : ι → EuclideanSpace ℝ V → ℝ := fun i w ↦ max 0 (r i - ‖w - c i‖)
  have hnζ : -ζ ∈ VariationalAnalysis.clarkeGradSubdiff f (-z) :=
    neg_mem_clarkeGradSubdiff_even hf_even hζ
  have hin : ⟪ζ, (1 / 2 : ℝ) • ((∑ i ∈ I, ψ i y • d i) - (∑ i ∈ I, ψ i (-y) • d i))⟫_ℝ =
      (1 / 2 : ℝ) * ∑ i ∈ I, (ψ i y * ⟪ζ, d i⟫_ℝ + ψ i (-y) * ⟪-ζ, d i⟫_ℝ) := by
    rw [real_inner_smul_right, inner_sub_right, inner_sum, inner_sum, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_right, real_inner_smul_right, inner_neg_left]; ring
  have hterm : ∀ i ∈ I,
      ψ i y * ⟪ζ, d i⟫_ℝ + ψ i (-y) * ⟪-ζ, d i⟫_ℝ ≤ -β_min * (ψ i y + ψ i (-y)) := by
    intro i hiI
    have hβi := hβ_min i hiI
    have hri := hr_min i hiI
    have h1 : ψ i y * ⟪ζ, d i⟫_ℝ ≤ -β_min * ψ i y := by
      rcases eq_or_lt_of_le (le_max_left 0 (r i - ‖y - c i‖)) with h0 | hpos
      · change 0 = ψ i y at h0; rw [← h0]; simp
      · have hy_ri : ‖y - c i‖ < r i := by
          by_contra hge
          have h0 : ψ i y = 0 := max_eq_left (by linarith [not_lt.mp hge])
          change 0 < ψ i y at hpos; linarith
        have hz_b : z ∈ Metric.ball (c i) (2 * r i) := by
          rw [Metric.mem_ball, dist_eq_norm]
          calc ‖z - c i‖ = ‖(z - y) + (y - c i)‖ := by abel_nf
            _ ≤ ‖z - y‖ + ‖y - c i‖ := norm_add_le _ _
            _ < r_min + r i := add_lt_add hzy hy_ri
            _ ≤ 2 * r i := by linarith
        have hd_le := hdesc i hiI z hz_b ζ hζ
        have hψ_nn : 0 ≤ ψ i y := le_max_left 0 _
        nlinarith
    have h2 : ψ i (-y) * ⟪-ζ, d i⟫_ℝ ≤ -β_min * ψ i (-y) := by
      rcases eq_or_lt_of_le (le_max_left 0 (r i - ‖-y - c i‖)) with h0 | hpos
      · change 0 = ψ i (-y) at h0; rw [← h0]; simp
      · have hny_ri : ‖-y - c i‖ < r i := by
          by_contra hge
          have h0 : ψ i (-y) = 0 := max_eq_left (by linarith [not_lt.mp hge])
          change 0 < ψ i (-y) at hpos; linarith
        have hnz_b : -z ∈ Metric.ball (c i) (2 * r i) := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hzn : ‖-z - -y‖ = ‖z - y‖ := by rw [← neg_sub, norm_neg]; abel_nf
          calc ‖-z - c i‖ = ‖(-z - -y) + (-y - c i)‖ := by abel_nf
            _ ≤ ‖-z - -y‖ + ‖-y - c i‖ := norm_add_le _ _
            _ < r_min + r i := by rw [hzn]; exact add_lt_add hzy hny_ri
            _ ≤ 2 * r i := by linarith
        have hd_le := hdesc i hiI (-z) hnz_b (-ζ) hnζ
        have hψ_nn : 0 ≤ ψ i (-y) := le_max_left 0 _
        nlinarith
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  change ⟪ζ, (1 / 2 : ℝ) • ((∑ i ∈ I, ψ i y • d i) - (∑ i ∈ I, ψ i (-y) • d i))⟫_ℝ ≤
    -(β_min / 2) * ∑ i ∈ I, (ψ i y + ψ i (-y))
  rw [hin]
  linarith

private theorem zeroHomogExt_step_le {p : ℝ} (hp : 1 ≤ p) {g : EuclideanSpace ℝ V → ℝ}
    (hg_lip : G.IsSphereLocallyLipschitz p g)
    (hg_even : ∀ x ∈ G.lpMuSphereEuc p, g (-x) = g x)
    {ι : Type*} (I : Finset ι) (c : ι → EuclideanSpace ℝ V)
    (d : ι → EuclideanSpace ℝ V) (r β : ι → ℝ)
    (hdesc : ∀ i ∈ I, ∀ z ∈ Metric.ball (c i) (2 * r i),
      ∀ ζ ∈ VariationalAnalysis.clarkeGradSubdiff (G.zeroHomogExt p g) z, ⟪ζ, d i⟫_ℝ ≤ -β i)
    {r_min β_min MW t₀ : ℝ} (hr_min_pos : 0 < r_min) (hβ_min_pos : 0 < β_min)
    (hMW_pos : 0 < MW) (ht₀_pos : 0 < t₀) (ht₀_le : t₀ ≤ r_min / (2 * MW))
    (hr_min : ∀ i ∈ I, r_min ≤ r i) (hβ_min : ∀ i ∈ I, β_min ≤ β i)
    {y : EuclideanSpace ℝ V} (hy : y ∈ G.lpMuSphereEuc p)
    (hseg_ne : ∀ s ∈ Set.Icc (0 : ℝ) t₀,
      y + s • ((1 / 2 : ℝ) •
        ((∑ i ∈ I, max 0 (r i - ‖y - c i‖) • d i) -
          (∑ i ∈ I, max 0 (r i - ‖-y - c i‖) • d i))) ≠ 0)
    (hWy_lt : ‖(1 / 2 : ℝ) •
      ((∑ i ∈ I, max 0 (r i - ‖y - c i‖) • d i) -
        (∑ i ∈ I, max 0 (r i - ‖-y - c i‖) • d i))‖ < MW) :
    g (G.sphereProj p (y + t₀ • ((1 / 2 : ℝ) •
      ((∑ i ∈ I, max 0 (r i - ‖y - c i‖) • d i) -
        (∑ i ∈ I, max 0 (r i - ‖-y - c i‖) • d i))))) - g y ≤
      -(t₀ * β_min / 2) *
        ∑ i ∈ I, (max 0 (r i - ‖y - c i‖) + max 0 (r i - ‖-y - c i‖)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let f := G.zeroHomogExt p g
  have hf_even : ∀ z, f (-z) = f z := G.zeroHomogExt_neg hp0 hg_even
  let Wy : EuclideanSpace ℝ V := (1 / 2 : ℝ) •
    ((∑ i ∈ I, max 0 (r i - ‖y - c i‖) • d i) -
      (∑ i ∈ I, max 0 (r i - ‖-y - c i‖) • d i))
  let ψy : ℝ := ∑ i ∈ I, (max 0 (r i - ‖y - c i‖) + max 0 (r i - ‖-y - c i‖))
  change g (G.sphereProj p (y + t₀ • Wy)) - g y ≤ -(t₀ * β_min / 2) * ψy
  have hy_ne0 : y + t₀ • Wy ≠ 0 := hseg_ne t₀ ⟨ht₀_pos.le, le_rfl⟩
  have hgf_y : g y = f y := (G.zeroHomogExt_eq_on_sphere hp0 g hy).symm
  have hgf_Φ : g (G.sphereProj p (y + t₀ • Wy)) = f (y + t₀ • Wy) := by
    dsimp [f]; simp only [zeroHomogExt_def, hy_ne0, ↓reduceIte]
  rw [hgf_Φ, hgf_y]
  by_cases hWy0 : Wy = 0
  · rw [hWy0, smul_zero, add_zero, sub_self]
    have hy_ne : y ≠ 0 := fun h ↦ G.ne_zero_of_mem_lpMuSphere hp0 hy (by simp [h])
    obtain ⟨ζ, hζ⟩ :=
      (G.isLocallyLipschitzAt_zeroHomogExt hp hg_lip hy_ne).nonempty_clarkeGradSubdiff
    have ht0 := tent_inner_le I c d r β hf_even hdesc hr_min hβ_min
      (by rw [sub_self, norm_zero]; exact hr_min_pos) hζ
    change ⟪ζ, Wy⟫_ℝ ≤ -(β_min / 2) * ψy at ht0
    rw [hWy0, inner_zero_right] at ht0
    have hψ_le0 : ψy ≤ 0 := by nlinarith [hβ_min_pos]
    have hψ_nn0 : 0 ≤ ψy := Finset.sum_nonneg fun i _ ↦
      add_nonneg (le_max_left 0 _) (le_max_left 0 _)
    rw [le_antisymm hψ_le0 hψ_nn0, mul_zero]
  · have hne_end : y ≠ y + t₀ • Wy := fun heq ↦ by
      have h0 : t₀ • Wy = 0 := by
        have := sub_eq_zero.mpr heq.symm; rwa [add_sub_cancel_left] at this
      exact absurd (smul_eq_zero.mp h0) (by simp [ht₀_pos.ne', hWy0])
    have hseg_lip : ∀ z ∈ segment ℝ y (y + t₀ • Wy),
        VariationalAnalysis.IsLocallyLipschitzAt f z := by
      rintro z ⟨a, b, ha, hb, hab, rfl⟩
      have hz_eq : a • y + b • (y + t₀ • Wy) = y + (b * t₀) • Wy := by
        rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul, smul_smul]
      rw [hz_eq]
      exact G.isLocallyLipschitzAt_zeroHomogExt hp hg_lip (hseg_ne (b * t₀)
        ⟨mul_nonneg hb ht₀_pos.le,
          (mul_le_mul_of_nonneg_right (by linarith) ht₀_pos.le).trans_eq (one_mul t₀)⟩)
    obtain ⟨z, ⟨a, b, ha, hb, hab, rfl⟩, ζ, hζ, hmvt⟩ :=
      VariationalAnalysis.exists_mem_openSegment_inner_clarkeGradSubdiff_eq hne_end hseg_lip
    have hzy_norm : ‖(a • y + b • (y + t₀ • Wy)) - y‖ < r_min := by
      have hsub : a • y + b • (y + t₀ • Wy) - y = (b * t₀) • Wy := by
        rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul, add_sub_cancel_left, smul_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hb ht₀_pos)]
      have hb1 : b ≤ 1 := by linarith
      calc (b * t₀) * ‖Wy‖ ≤ t₀ * ‖Wy‖ :=
            mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ht₀_pos.le hb1) (norm_nonneg _)
        _ ≤ t₀ * MW := mul_le_mul_of_nonneg_left hWy_lt.le ht₀_pos.le
        _ ≤ (r_min / (2 * MW)) * MW := mul_le_mul_of_nonneg_right ht₀_le hMW_pos.le
        _ = r_min / 2 := by field_simp [hMW_pos.ne']
        _ < r_min := half_lt_self hr_min_pos
    have ht_le := tent_inner_le I c d r β hf_even hdesc hr_min hβ_min hzy_norm hζ
    change ⟪ζ, Wy⟫_ℝ ≤ -(β_min / 2) * ψy at ht_le
    rw [hmvt, add_sub_cancel_left, real_inner_smul_right]
    nlinarith [ht₀_pos]

/-- **Finite-dimensional odd descent deformation on `𝒮_{p,μ}`**: for any locally Lipschitz even
functional `g` on `𝒮_{p,μ}` (`1 ≤ p`) and any compact symmetric set `M ⊆ 𝒮_{p,μ}` free of Clarke
critical points of `ĝ = G.zeroHomogExt p g`, there exist an open neighborhood `U ⊇ M`, `ε > 0`, and
a continuous odd map `Φ : EuclideanSpace ℝ V → EuclideanSpace ℝ V` mapping `𝒮_{p,μ}` into `𝒮_{p,μ}`
such that `g(Φ y) ≤ g y` for all `y ∈ 𝒮_{p,μ}` and `g(Φ y) ≤ g y - ε` for all `y ∈ 𝒮_{p,μ} ∩ U`. -/
theorem exists_odd_sphere_deformation {p : ℝ} (hp : 1 ≤ p) {g : EuclideanSpace ℝ V → ℝ}
    (hg_lip : G.IsSphereLocallyLipschitz p g)
    (hg_even : ∀ x ∈ G.lpMuSphereEuc p, g (-x) = g x)
    {M : Set (EuclideanSpace ℝ V)} (hM_sub : M ⊆ G.lpMuSphereEuc p) (hM_comp : IsCompact M)
    (hM_not_crit : ∀ x ∈ M,
      (0 : EuclideanSpace ℝ V) ∉ VariationalAnalysis.clarkeGradSubdiff (G.zeroHomogExt p g) x) :
    ∃ (U : Set (EuclideanSpace ℝ V)) (ε : ℝ) (Φ : EuclideanSpace ℝ V → EuclideanSpace ℝ V),
      IsOpen U ∧ M ⊆ U ∧ 0 < ε ∧ ContinuousOn Φ (G.lpMuSphereEuc p) ∧
      (∀ y ∈ G.lpMuSphereEuc p, Φ y ∈ G.lpMuSphereEuc p) ∧
      (∀ y ∈ G.lpMuSphereEuc p, Φ (-y) = -Φ y) ∧
      (∀ y ∈ G.lpMuSphereEuc p, g (Φ y) ≤ g y) ∧
      (∀ y ∈ G.lpMuSphereEuc p ∩ U, g (Φ y) ≤ g y - ε) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases M.eq_empty_or_nonempty with rfl | hM_ne
  · refine ⟨∅, 1, id, isOpen_empty, Set.Subset.rfl, one_pos, continuousOn_id,
      fun _ hy ↦ hy, fun _ _ ↦ rfl, fun _ _ ↦ le_rfl, fun _ h ↦ h.2.elim⟩
  let f := G.zeroHomogExt p g
  have hloc : ∀ x : M, ∃ (d : EuclideanSpace ℝ V) (r β : ℝ),
      0 < r ∧ 0 < β ∧
      ∀ z ∈ Metric.ball x.1 (2 * r), ∀ ζ ∈ VariationalAnalysis.clarkeGradSubdiff f z,
        ⟪ζ, d⟫_ℝ ≤ -β := by
    intro x
    have hx_ne : x.1 ≠ 0 :=
      fun h ↦ G.ne_zero_of_mem_lpMuSphere hp0 (hM_sub x.2) (by simp [h])
    exact exists_local_descent_ball (G.isLocallyLipschitzAt_zeroHomogExt hp hg_lip hx_ne)
      (hM_not_crit x.1 x.2)
  choose d r β hr hβ hdesc using hloc
  obtain ⟨I, hcover⟩ := hM_comp.elim_finite_subcover (fun i : M ↦ Metric.ball i.1 (r i))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr ⟨x, hx⟩)⟩)
  have hI_ne : I.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hM_ne
    obtain ⟨i, hi, _⟩ := Set.mem_iUnion₂.mp (hcover hx₀)
    exact ⟨i, hi⟩
  let ψ : M → EuclideanSpace ℝ V → ℝ := fun i y ↦ max 0 (r i - ‖y - i.1‖)
  have hψ_cont : ∀ i : M, Continuous (ψ i) := fun i ↦
    continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).norm)
  have hψ_nn : ∀ (i : M) (y : EuclideanSpace ℝ V), 0 ≤ ψ i y := fun _ _ ↦ le_max_left 0 _
  let Wraw : EuclideanSpace ℝ V → EuclideanSpace ℝ V := fun y ↦ ∑ i ∈ I, ψ i y • d i
  let W : EuclideanSpace ℝ V → EuclideanSpace ℝ V := fun y ↦ (1 / 2 : ℝ) • (Wraw y - Wraw (-y))
  have hW_cont : Continuous W := by
    have hWr : Continuous Wraw :=
      continuous_finset_sum_of I fun i _ ↦ (hψ_cont i).smul continuous_const
    exact (hWr.sub (hWr.comp continuous_neg)).const_smul (1 / 2 : ℝ)
  have hW_odd : ∀ y, W (-y) = -W y := fun y ↦ by
    simp only [W, neg_neg, smul_sub]
    abel
  let ψsum : EuclideanSpace ℝ V → ℝ := fun y ↦ ∑ i ∈ I, (ψ i y + ψ i (-y))
  have hψsum_cont : Continuous ψsum :=
    continuous_finset_sum_of I fun i _ ↦ (hψ_cont i).add ((hψ_cont i).comp continuous_neg)
  obtain ⟨x_min, hx_min_M, hx_min_le⟩ :=
    hM_comp.exists_isMinOn hM_ne hψsum_cont.continuousOn
  have hψsum_pos_M : 0 < ψsum x_min := by
    obtain ⟨i₀, hi₀I, hi₀_ball⟩ := Set.mem_iUnion₂.mp (hcover hx_min_M)
    have hpos_i₀ : 0 < ψ i₀ x_min := by
      have hd_lt : ‖x_min - i₀.1‖ < r i₀ := by
        simpa [dist_eq_norm] using Metric.mem_ball.mp hi₀_ball
      exact lt_max_of_lt_right (sub_pos.mpr hd_lt)
    exact lt_of_lt_of_le (add_pos_of_pos_of_nonneg hpos_i₀ (hψ_nn i₀ (-x_min)))
      (Finset.single_le_sum (f := fun i : M ↦ ψ i x_min + ψ i (-x_min))
        (fun i _ ↦ add_nonneg (hψ_nn i x_min) (hψ_nn i (-x_min))) hi₀I)
  let μM : ℝ := ψsum x_min / 2
  have hμM_pos : 0 < μM := half_pos hψsum_pos_M
  let U : Set (EuclideanSpace ℝ V) := {y | μM < ψsum y}
  have hU_open : IsOpen U := isOpen_lt continuous_const hψsum_cont
  have hM_sub_U : M ⊆ U := fun x hx ↦ by
    have hle : ψsum x_min ≤ ψsum x := hx_min_le hx
    change μM < ψsum x; dsimp [μM]; linarith
  have hS_comp : IsCompact (G.lpMuSphereEuc p) := G.isCompact_lpMuSphereEuc hp0
  have hS_ne : (G.lpMuSphereEuc p).Nonempty := ⟨x_min, hM_sub hx_min_M⟩
  obtain ⟨y_min, hy_min_S, hy_min_norm⟩ :=
    hS_comp.exists_isMinOn hS_ne continuous_norm.continuousOn
  have hmS_pos : 0 < ‖y_min‖ :=
    norm_pos_iff.mpr fun h ↦ G.ne_zero_of_mem_lpMuSphere hp0 hy_min_S (by simp [h])
  obtain ⟨y_max, hy_max_S, hy_max_W⟩ :=
    hS_comp.exists_isMaxOn hS_ne (continuous_norm.comp hW_cont).continuousOn
  let MW : ℝ := ‖W y_max‖ + 1
  have hMW_pos : 0 < MW := by dsimp [MW]; positivity
  let r_min : ℝ := I.inf' hI_ne r
  have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hr i
  let β_min : ℝ := I.inf' hI_ne β
  have hβ_min_pos : 0 < β_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hβ i
  let t₀ : ℝ := min (‖y_min‖ / (2 * MW)) (r_min / (2 * MW))
  have ht₀_pos : 0 < t₀ :=
    lt_min (div_pos hmS_pos (mul_pos two_pos hMW_pos))
      (div_pos hr_min_pos (mul_pos two_pos hMW_pos))
  let Φ : EuclideanSpace ℝ V → EuclideanSpace ℝ V := fun y ↦ G.sphereProj p (y + t₀ • W y)
  have hseg_ne_zero : ∀ y ∈ G.lpMuSphereEuc p, ∀ s ∈ Set.Icc (0 : ℝ) t₀,
      y + s • W y ≠ 0 := by
    intro y hy s hs hzero
    have hy_ge : ‖y_min‖ ≤ ‖y‖ := hy_min_norm hy
    have hWy_le : ‖W y‖ ≤ ‖W y_max‖ := hy_max_W hy
    have hsW : ‖s • W y‖ < ‖y_min‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      have h1 : s * ‖W y‖ ≤ t₀ * MW := by
        refine mul_le_mul hs.2 ?_ (norm_nonneg _) ht₀_pos.le
        dsimp [MW]; linarith
      have h2 : t₀ * MW ≤ (‖y_min‖ / (2 * MW)) * MW :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hMW_pos.le
      have h3 : (‖y_min‖ / (2 * MW)) * MW = ‖y_min‖ / 2 := by field_simp [hMW_pos.ne']
      linarith
    have hyeq : y = -(s • W y) := eq_neg_of_add_eq_zero_left hzero
    have hnorm_eq : ‖y‖ = ‖s • W y‖ := (congrArg norm hyeq).trans (norm_neg _)
    linarith
  have hstep_bound : ∀ y ∈ G.lpMuSphereEuc p,
      g (Φ y) - g y ≤ -(t₀ * β_min / 2) * ψsum y := fun y hy ↦
    G.zeroHomogExt_step_le hp hg_lip hg_even I Subtype.val d r β (fun i _ ↦ hdesc i)
      hr_min_pos hβ_min_pos hMW_pos ht₀_pos (min_le_right _ _)
      (fun i hi ↦ Finset.inf'_le r hi) (fun i hi ↦ Finset.inf'_le β hi) hy (hseg_ne_zero y hy)
      (by have hle : ‖W y‖ ≤ ‖W y_max‖ := hy_max_W hy; dsimp [MW, W, Wraw, ψ] at hle ⊢; linarith)
  let ε : ℝ := (t₀ * β_min / 2) * μM
  have hε_pos : 0 < ε := mul_pos (div_pos (mul_pos ht₀_pos hβ_min_pos) two_pos) hμM_pos
  refine ⟨U, ε, Φ, hU_open, hM_sub_U, hε_pos, ?_, ?_, ?_, ?_, ?_⟩
  · have hadd_cont : Continuous (fun y : EuclideanSpace ℝ V ↦ y + t₀ • W y) :=
      continuous_id.add (hW_cont.const_smul t₀)
    exact (G.continuousOn_sphereProj hp0).comp hadd_cont.continuousOn
      fun y hy ↦ hseg_ne_zero y hy t₀ ⟨ht₀_pos.le, le_rfl⟩
  · exact fun y hy ↦ G.sphereProj_mem_lpMuSphereEuc hp0
      (hseg_ne_zero y hy t₀ ⟨ht₀_pos.le, le_rfl⟩)
  · intro y _
    dsimp [Φ]
    have hneg_arg : -y + t₀ • W (-y) = -(y + t₀ • W y) := by
      rw [hW_odd, smul_neg]; abel
    rw [hneg_arg, G.sphereProj_neg]
  · intro y hy
    have hb := hstep_bound y hy
    have hnn : 0 ≤ ψsum y := Finset.sum_nonneg fun i _ ↦ add_nonneg (hψ_nn i y) (hψ_nn i (-y))
    have hnp : -(t₀ * β_min / 2) * ψsum y ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [mul_pos ht₀_pos hβ_min_pos]) hnn
    linarith
  · rintro y ⟨hy, hyU⟩
    have hb := hstep_bound y hy
    have hyU' : μM < ψsum y := hyU
    have hcoef_pos : 0 < t₀ * β_min / 2 := div_pos (mul_pos ht₀_pos hβ_min_pos) two_pos
    have hmul : (t₀ * β_min / 2) * μM ≤ (t₀ * β_min / 2) * ψsum y :=
      mul_le_mul_of_nonneg_left hyU'.le hcoef_pos.le
    dsimp [ε]
    linarith

/-- Critical point set `K_c(g) = {x ∈ 𝒮_{p,μ} | g(x) = c ∧ 0 ∈ ∂^C ĝ(x)}` at level `c`. -/
def lsCriticalSet (p : ℝ) (g : EuclideanSpace ℝ V → ℝ) (c : ℝ) : Set (EuclideanSpace ℝ V) :=
  {x ∈ G.lpMuSphereEuc p |
    g x = c ∧ (0 : EuclideanSpace ℝ V) ∈ VariationalAnalysis.clarkeGradSubdiff
      (G.zeroHomogExt p g) x}

/-- Definitional formula for `SubmodularHypergraph.lsCriticalSet`. -/
theorem lsCriticalSet_def (p : ℝ) (g : EuclideanSpace ℝ V → ℝ) (c : ℝ) :
    G.lsCriticalSet p g c =
      {x ∈ G.lpMuSphereEuc p |
        g x = c ∧ (0 : EuclideanSpace ℝ V) ∈ VariationalAnalysis.clarkeGradSubdiff
          (G.zeroHomogExt p g) x} := rfl

/-- The `k`-th Lusternik–Schnirelmann minimax value
`c_k(g) = inf_{A ∈ ℱ_k(𝒮_{p,μ})} sup_{x ∈ A} g(x)`. -/
def lsMinimaxValue (p : ℝ) (g : EuclideanSpace ℝ V → ℝ) (k : ℕ) : ℝ :=
  sInf ((fun A : Set (EuclideanSpace ℝ V) ↦ sSup (g '' A)) '' G.sphereGenusFamily p k)

/-- Definitional formula for `SubmodularHypergraph.lsMinimaxValue`. -/
theorem lsMinimaxValue_def (p : ℝ) (g : EuclideanSpace ℝ V → ℝ) (k : ℕ) :
    G.lsMinimaxValue p g k =
      sInf ((fun A : Set (EuclideanSpace ℝ V) ↦ sSup (g '' A)) '' G.sphereGenusFamily p k) := rfl

private theorem isCompact_lsCriticalSet {p : ℝ} (hp : 1 ≤ p) {g : EuclideanSpace ℝ V → ℝ}
    (hg_lip : G.IsSphereLocallyLipschitz p g) (c : ℝ) :
    IsCompact (G.lsCriticalSet p g c) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine (G.isCompact_lpMuSphereEuc hp0).of_isClosed_subset ?_ fun _ h ↦ h.1
  refine IsSeqClosed.isClosed fun seq x hmem hlim ↦ ?_
  have hxS : x ∈ G.lpMuSphereEuc p :=
    (G.isCompact_lpMuSphereEuc hp0).isClosed.mem_of_tendsto hlim
      (Filter.Eventually.of_forall fun n ↦ (hmem n).1)
  have hx_ne : x ≠ 0 := fun h ↦ G.ne_zero_of_mem_lpMuSphere hp0 hxS (by simp [h])
  have hg_cont := G.continuousOn_of_isSphereLocallyLipschitz hg_lip x hxS
  have hgx_lim : Filter.Tendsto (fun n ↦ g (seq n)) Filter.atTop (𝓝 (g x)) :=
    (hg_cont.tendsto).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hlim, Filter.Eventually.of_forall fun n ↦ (hmem n).1⟩)
  have hgc : g x = c :=
    tendsto_nhds_unique hgx_lim
      (by rw [show (fun n ↦ g (seq n)) = fun _ ↦ c from funext fun n ↦ (hmem n).2.1]
          exact tendsto_const_nhds)
  have h0_mem : (0 : EuclideanSpace ℝ V) ∈
      VariationalAnalysis.clarkeGradSubdiff (G.zeroHomogExt p g) x :=
    VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto
      (G.isLocallyLipschitzAt_zeroHomogExt hp hg_lip hx_ne) hlim tendsto_const_nhds
      (Filter.Eventually.of_forall fun n ↦ (hmem n).2.2)
  exact ⟨hxS, hgc, h0_mem⟩

private theorem isSymmetric_lsCriticalSet {p : ℝ} (hp : 1 ≤ p) {g : EuclideanSpace ℝ V → ℝ}
    (hg_even : ∀ x ∈ G.lpMuSphereEuc p, g (-x) = g x) (c : ℝ) :
    IsSymmetric (G.lsCriticalSet p g c) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rintro x ⟨hxS, hgx, h0⟩
  have hnxS : -x ∈ G.lpMuSphereEuc p := by
    rw [lpMuSphereEuc_def, Set.mem_ofPred_eq] at hxS ⊢; simpa using hxS
  refine ⟨hnxS, (hg_even x hxS).trans hgx, ?_⟩
  simpa using neg_mem_clarkeGradSubdiff_even (G.zeroHomogExt_neg hp0 hg_even) h0

private theorem lsMinimaxValue_bddBelow {p : ℝ} (hp : 1 ≤ p) {g : EuclideanSpace ℝ V → ℝ}
    (hg_lip : G.IsSphereLocallyLipschitz p g) {k : ℕ} (hk : 1 ≤ k) :
    BddBelow ((fun A : Set (EuclideanSpace ℝ V) ↦ sSup (g '' A)) '' G.sphereGenusFamily p k) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases (G.lpMuSphereEuc p).eq_empty_or_nonempty with hemp | hSne
  · refine ⟨0, ?_⟩
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨x, hx⟩ := G.nonempty_of_mem_sphereGenusFamily hk hA
    exact ((Set.eq_empty_iff_forall_notMem.mp hemp) x (hA.1 hx)).elim
  obtain ⟨x_min, hx_min_S, hx_min_le⟩ :=
    (G.isCompact_lpMuSphereEuc hp0).exists_isMinOn hSne
      (G.continuousOn_of_isSphereLocallyLipschitz hg_lip)
  refine ⟨g x_min, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  obtain ⟨x₀, hx₀⟩ := G.nonempty_of_mem_sphereGenusFamily hk hA
  have hbddA : BddAbove (g '' A) :=
    ((G.isCompact_of_mem_sphereGenusFamily hp0 hA).image_of_continuousOn
      ((G.continuousOn_of_isSphereLocallyLipschitz hg_lip).mono hA.1)).bddAbove
  exact (hx_min_le (hA.1 hx₀)).trans (le_csSup hbddA ⟨x₀, hx₀, rfl⟩)

/-- **Monotonicity of Lusternik–Schnirelmann minimax values**: `c_{k₁}(g) ≤ c_{k₂}(g)` for
`1 ≤ k₁ ≤ k₂ ≤ Fintype.card V`. -/
theorem lsMinimaxValue_mono {p : ℝ} (hp : 1 ≤ p) {g : EuclideanSpace ℝ V → ℝ}
    (hg_lip : G.IsSphereLocallyLipschitz p g) {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) (hk₂ : k₂ ≤ Fintype.card V) :
    G.lsMinimaxValue p g k₁ ≤ G.lsMinimaxValue p g k₂ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  exact csInf_le_csInf (G.lsMinimaxValue_bddBelow hp hg_lip hk₁)
    ⟨_, ⟨G.lpMuSphereEuc p, G.lpMuSphereEuc_mem_sphereGenusFamily hp0 hk₂, rfl⟩⟩
    (Set.image_mono (G.sphereGenusFamily_anti hk))

/-- **Nonsmooth Lusternik–Schnirelmann minimax and multiplicity theorem**: for any locally
Lipschitz even functional `g` on `𝒮_{p,μ}` (`1 ≤ p`) and `1 ≤ k`, `1 ≤ r` with
`k + r - 1 ≤ Fintype.card V`, if `c_k(g) = c_{k + r - 1}(g) = c`, then
`(r : ℕ∞) ≤ γ(K_c(g))`. -/
theorem krasnoselskiiGenus_lsCriticalSet_ge_of_eq {p : ℝ} (hp : 1 ≤ p)
    {g : EuclideanSpace ℝ V → ℝ} (hg_lip : G.IsSphereLocallyLipschitz p g)
    (hg_even : ∀ x ∈ G.lpMuSphereEuc p, g (-x) = g x)
    {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hkr : k + r - 1 ≤ Fintype.card V)
    (heq : G.lsMinimaxValue p g k = G.lsMinimaxValue p g (k + r - 1)) :
    (r : ℕ∞) ≤ krasnoselskiiGenus (G.lsCriticalSet p g (G.lsMinimaxValue p g k)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let c := G.lsMinimaxValue p g k
  let Kc := G.lsCriticalSet p g c
  by_contra hlt_gen
  push Not at hlt_gen
  have hKc_comp : IsCompact Kc := G.isCompact_lsCriticalSet hp hg_lip c
  have hKc_sym : IsSymmetric Kc := G.isSymmetric_lsCriticalSet hp hg_even c
  have h0_not_Kc : (0 : EuclideanSpace ℝ V) ∉ Kc :=
    fun h ↦ G.ne_zero_of_mem_lpMuSphere hp0 h.1 rfl
  obtain ⟨δ, hδ_pos, hN_open, hN_sym, _, hN_gen⟩ :=
    exists_isOpen_superset_krasnoselskiiGenus_eq hKc_comp hKc_sym h0_not_Kc
  let Nδ := Metric.thickening δ Kc
  let B := closure Nδ
  let M₀ : Set (EuclideanSpace ℝ V) := {x ∈ G.lpMuSphereEuc p \ Nδ | g x = c}
  have hM₀_closed : IsClosed M₀ := by
    have hcl_diff : IsClosed (G.lpMuSphereEuc p \ Nδ) :=
      (G.isCompact_lpMuSphereEuc hp0).isClosed.sdiff hN_open
    refine IsSeqClosed.isClosed fun seq x hmem hlim ↦ ?_
    have hx_diff : x ∈ G.lpMuSphereEuc p \ Nδ :=
      hcl_diff.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ (hmem n).1)
    have hgx_lim : Filter.Tendsto (fun n ↦ g (seq n)) Filter.atTop (𝓝 (g x)) :=
      ((G.continuousOn_of_isSphereLocallyLipschitz hg_lip x hx_diff.1).tendsto).comp
        (tendsto_nhdsWithin_iff.mpr ⟨hlim, Filter.Eventually.of_forall fun n ↦ (hmem n).1.1⟩)
    have hgc : g x = c := tendsto_nhds_unique hgx_lim
      (by rw [show (fun n ↦ g (seq n)) = fun _ ↦ c from funext fun n ↦ (hmem n).2]
          exact tendsto_const_nhds)
    exact ⟨hx_diff, hgc⟩
  have hM₀_comp : IsCompact M₀ :=
    (G.isCompact_lpMuSphereEuc hp0).of_isClosed_subset hM₀_closed fun _ h ↦ h.1.1
  have hM₀_not_crit : ∀ x ∈ M₀,
      (0 : EuclideanSpace ℝ V) ∉ VariationalAnalysis.clarkeGradSubdiff (G.zeroHomogExt p g) x := by
    intro x hx h0
    have hxKc : x ∈ Kc := ⟨hx.1.1, hx.2, h0⟩
    exact hx.1.2 (Metric.self_subset_thickening hδ_pos Kc hxKc)
  obtain ⟨U, ε₁, Φ, hU_open, hM₀_U, hε₁_pos, hΦ_cont, hΦ_S, hΦ_odd, hΦ_le, hΦ_strict⟩ :=
    G.exists_odd_sphere_deformation hp hg_lip hg_even (M := M₀)
      (fun _ h ↦ h.1.1) hM₀_comp hM₀_not_crit
  let C_rem : Set (EuclideanSpace ℝ V) := (G.lpMuSphereEuc p \ Nδ) \ U
  have hC_comp : IsCompact C_rem :=
    (G.isCompact_lpMuSphereEuc hp0).of_isClosed_subset
      (((G.isCompact_lpMuSphereEuc hp0).isClosed.sdiff hN_open).sdiff hU_open)
      fun _ h ↦ h.1.1
  have hex_gap : ∃ ε₂ > 0, ∀ y ∈ C_rem, |g y - c| > ε₂ := by
    rcases C_rem.eq_empty_or_nonempty with hemp | hCne
    · exact ⟨1, one_pos, fun _ h ↦ (hemp ▸ h).elim⟩
    have hcont_abs : ContinuousOn (fun y ↦ |g y - c|) C_rem :=
      continuous_abs.comp_continuousOn
        (((G.continuousOn_of_isSphereLocallyLipschitz hg_lip).mono
          (fun _ (h : _ ∈ C_rem) ↦ h.1.1)).sub
          continuousOn_const)
    obtain ⟨y₀, hy₀, hy₀_min⟩ := hC_comp.exists_isMinOn hCne hcont_abs
    have hpos_y₀ : 0 < |g y₀ - c| := by
      refine abs_pos.mpr (sub_ne_zero.mpr fun heq_c ↦ ?_)
      exact hy₀.2 (hM₀_U ⟨hy₀.1, heq_c⟩)
    exact ⟨|g y₀ - c| / 2, half_pos hpos_y₀, fun y hy ↦
      (half_lt_self hpos_y₀).trans_le (hy₀_min hy)⟩
  obtain ⟨ε₂, hε₂_pos, hC_gap⟩ := hex_gap
  let η : ℝ := min (ε₁ / 2) ε₂
  have hη_pos : 0 < η := lt_min (half_pos hε₁_pos) hε₂_pos
  have hinf_lt : G.lsMinimaxValue p g (k + r - 1) < c + η := by
    rw [← heq]; dsimp [c]; linarith
  rw [lsMinimaxValue_def] at hinf_lt
  have hne_fam : ((fun A : Set (EuclideanSpace ℝ V) ↦ sSup (g '' A)) ''
      G.sphereGenusFamily p (k + r - 1)).Nonempty :=
    ⟨_, ⟨G.lpMuSphereEuc p, G.lpMuSphereEuc_mem_sphereGenusFamily hp0 hkr, rfl⟩⟩
  obtain ⟨_, ⟨A, hA, rfl⟩, hA_sup_lt⟩ := (csInf_lt_iff
    (G.lsMinimaxValue_bddBelow hp hg_lip (by omega)) hne_fam).mp hinf_lt
  let A' : Set (EuclideanSpace ℝ V) := closure (A \ B)
  have hA'_sub_diff : A' ⊆ A \ Nδ :=
    closure_minimal (fun _ ⟨hxA, hxB⟩ ↦ ⟨hxA, fun hxN ↦ hxB (subset_closure hxN)⟩)
      (hA.2.1.sdiff hN_open)
  have hA'_sub_S : A' ⊆ G.lpMuSphereEuc p := fun x hx ↦ hA.1 (hA'_sub_diff hx).1
  have hA'_sym : IsSymmetric A' := (hA.2.2.1.sdiff hN_sym.closure).closure
  have hA'_gen : (k : ℕ∞) ≤ krasnoselskiiGenus A' := by
    have hsubadd := krasnoselskiiGenus_le_add_diff isClosed_closure hA.2.2.1 hN_sym.closure
      (A := A)
    have hkr_le : ((k + r - 1 : ℕ) : ℕ∞) ≤ krasnoselskiiGenus A' + (r - 1 : ℕ) := by
      have hB_le : krasnoselskiiGenus B ≤ ((r - 1 : ℕ) : ℕ∞) := by
        rw [hN_gen]
        dsimp only [Kc, c] at hlt_gen ⊢
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (hlt_gen.trans_le le_top).ne
        rw [← hm] at hlt_gen ⊢
        exact Nat.cast_le.mpr (by have := Nat.cast_lt.mp hlt_gen; omega)
      exact hA.2.2.2.trans (hsubadd.trans (add_le_add_right hB_le _))
    rcases eq_or_ne (krasnoselskiiGenus A') ⊤ with htopA | hfinA
    · rw [htopA]; exact le_top
    · obtain ⟨m', hm'⟩ := ENat.ne_top_iff_exists.mp hfinA
      rw [← hm'] at hkr_le ⊢
      rw [← Nat.cast_add, Nat.cast_le] at hkr_le
      exact Nat.cast_le.mpr (by omega)
  let A'' : Set (EuclideanSpace ℝ V) := Φ '' A'
  have hA''_comp : IsCompact A'' :=
    ((G.isCompact_lpMuSphereEuc hp0).of_isClosed_subset isClosed_closure
      hA'_sub_S).image_of_continuousOn
      (hΦ_cont.mono hA'_sub_S)
  have hA''_sym : IsSymmetric A'' := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨-y, hA'_sym y hy, hΦ_odd y (hA'_sub_S hy)⟩
  have hA''_gen : (k : ℕ∞) ≤ krasnoselskiiGenus A'' :=
    hA'_gen.trans (krasnoselskiiGenus_le_image (hΦ_cont.mono hA'_sub_S)
      fun y hy ↦ hΦ_odd y (hA'_sub_S hy))
  have hA''_mem : A'' ∈ G.sphereGenusFamily p k :=
    ⟨fun _ ⟨y, hy, h⟩ ↦ h ▸ hΦ_S y (hA'_sub_S hy), hA''_comp.isClosed, hA''_sym, hA''_gen⟩
  have hbddA : BddAbove (g '' A) :=
    ((G.isCompact_of_mem_sphereGenusFamily hp0 hA).image_of_continuousOn
      ((G.continuousOn_of_isSphereLocallyLipschitz hg_lip).mono hA.1)).bddAbove
  have hA''_upper : ∀ z ∈ A'', g z ≤ c - η := by
    rintro _ ⟨y, hyA', rfl⟩
    have hy_diff := hA'_sub_diff hyA'
    have hyS : y ∈ G.lpMuSphereEuc p := hA.1 hy_diff.1
    have hgy_le : g y < c + η :=
      (le_csSup hbddA ⟨y, hy_diff.1, rfl⟩).trans_lt hA_sup_lt
    by_cases hyU : y ∈ U
    · have h1 := hΦ_strict y ⟨hyS, hyU⟩
      have hη1 : η ≤ ε₁ / 2 := min_le_left _ _
      linarith
    · have hyC : y ∈ C_rem := ⟨⟨hyS, hy_diff.2⟩, hyU⟩
      have hgap := hC_gap y hyC
      have hη2 : η ≤ ε₂ := min_le_right _ _
      have hgy_lt : g y < c - ε₂ := by
        rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp (hε₂_pos.trans hgap))) with hneg | hpos
        · rw [abs_of_neg (sub_neg.mpr hneg)] at hgap; linarith
        · rw [abs_of_pos (sub_pos.mpr hpos)] at hgap; linarith
      have h2 := hΦ_le y hyS
      linarith
  obtain ⟨z₀, hz₀⟩ := G.nonempty_of_mem_sphereGenusFamily hk hA''_mem
  have hsup_le : sSup (g '' A'') ≤ c - η :=
    csSup_le ⟨g z₀, z₀, hz₀, rfl⟩ fun _ ⟨z, hz, hr⟩ ↦ hr ▸ hA''_upper z hz
  have hc_le : c ≤ sSup (g '' A'') :=
    csInf_le (G.lsMinimaxValue_bddBelow hp hg_lip hk) ⟨A'', hA''_mem, rfl⟩
  linarith

/-- Every Lusternik–Schnirelmann minimax level `c_k(g)` (`1 ≤ k ≤ Fintype.card V`, `1 ≤ p`) is a
critical value realized by at least one critical point in `G.lsCriticalSet p g (c_k(g))`. -/
theorem exists_mem_lsCriticalSet_lsMinimaxValue {p : ℝ} (hp : 1 ≤ p)
    {g : EuclideanSpace ℝ V → ℝ} (hg_lip : G.IsSphereLocallyLipschitz p g)
    (hg_even : ∀ x ∈ G.lpMuSphereEuc p, g (-x) = g x)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    (G.lsCriticalSet p g (G.lsMinimaxValue p g k)).Nonempty := by
  have hgen := G.krasnoselskiiGenus_lsCriticalSet_ge_of_eq hp hg_lip hg_even hk le_rfl
    (by omega) (by simp)
  rw [Set.nonempty_iff_ne_empty]
  intro hemp
  rw [hemp, krasnoselskiiGenus_empty] at hgen
  exact absurd (Nat.cast_le.mp hgen) (by omega)

/-- **Minimizing-set critical point theorem**: if `A ∈ ℱ_k(𝒮_{p,μ})` (`1 ≤ k ≤ Fintype.card V`,
`1 ≤ p`) attains `sSup (g '' A) = c_k(g)`, then `A` contains at least one critical point of `g`
with critical value `c_k(g)`. -/
theorem exists_mem_lsCriticalSet_of_minimizingSet {p : ℝ} (hp : 1 ≤ p)
    {g : EuclideanSpace ℝ V → ℝ} (hg_lip : G.IsSphereLocallyLipschitz p g)
    (hg_even : ∀ x ∈ G.lpMuSphereEuc p, g (-x) = g x)
    {k : ℕ} (hk : 1 ≤ k) {A : Set (EuclideanSpace ℝ V)}
    (hA : A ∈ G.sphereGenusFamily p k)
    (hmin : sSup (g '' A) = G.lsMinimaxValue p g k) :
    (A ∩ G.lsCriticalSet p g (G.lsMinimaxValue p g k)).Nonempty := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let c := G.lsMinimaxValue p g k
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  let M : Set (EuclideanSpace ℝ V) := {x ∈ A | g x = c}
  have hM_closed : IsClosed M := by
    refine IsSeqClosed.isClosed fun seq x hmem hlim ↦ ?_
    have hxA : x ∈ A := hA.2.1.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ (hmem n).1)
    have hgx_lim : Filter.Tendsto (fun n ↦ g (seq n)) Filter.atTop (𝓝 (g x)) :=
      ((G.continuousOn_of_isSphereLocallyLipschitz hg_lip x (hA.1 hxA)).tendsto).comp
        (tendsto_nhdsWithin_iff.mpr ⟨hlim, Filter.Eventually.of_forall fun n ↦ hA.1 (hmem n).1⟩)
    have hgc : g x = c := tendsto_nhds_unique hgx_lim
      (by rw [show (fun n ↦ g (seq n)) = fun _ ↦ c from funext fun n ↦ (hmem n).2]
          exact tendsto_const_nhds)
    exact ⟨hxA, hgc⟩
  have hM_comp : IsCompact M :=
    (G.isCompact_of_mem_sphereGenusFamily hp0 hA).of_isClosed_subset hM_closed fun _ h ↦ h.1
  have hM_not_crit : ∀ x ∈ M,
      (0 : EuclideanSpace ℝ V) ∉ VariationalAnalysis.clarkeGradSubdiff (G.zeroHomogExt p g) x := by
    intro x hx h0
    have hmem_inter : x ∈ A ∩ G.lsCriticalSet p g c := ⟨hx.1, hA.1 hx.1, hx.2, h0⟩
    rw [hemp] at hmem_inter
    exact hmem_inter
  obtain ⟨U, ε₁, Φ, hU_open, hM_U, hε₁_pos, hΦ_cont, hΦ_S, hΦ_odd, hΦ_le, hΦ_strict⟩ :=
    G.exists_odd_sphere_deformation hp hg_lip hg_even (M := M)
      (fun _ h ↦ hA.1 h.1) hM_comp hM_not_crit
  have hbddA : BddAbove (g '' A) :=
    ((G.isCompact_of_mem_sphereGenusFamily hp0 hA).image_of_continuousOn
      ((G.continuousOn_of_isSphereLocallyLipschitz hg_lip).mono hA.1)).bddAbove
  have hA_le_c : ∀ y ∈ A, g y ≤ c := fun y hy ↦ (le_csSup hbddA ⟨y, hy, rfl⟩).trans_eq hmin
  let C_rem : Set (EuclideanSpace ℝ V) := A \ U
  have hC_comp : IsCompact C_rem :=
    (G.isCompact_of_mem_sphereGenusFamily hp0 hA).of_isClosed_subset
      (hA.2.1.sdiff hU_open) fun _ h ↦ h.1
  have hex_gap : ∃ ε₂ > 0, ∀ y ∈ C_rem, g y ≤ c - ε₂ := by
    rcases C_rem.eq_empty_or_nonempty with hCe | hCne
    · exact ⟨1, one_pos, fun _ h ↦ (hCe ▸ h).elim⟩
    obtain ⟨y₀, hy₀, hy₀_max⟩ := hC_comp.exists_isMaxOn hCne
      ((G.continuousOn_of_isSphereLocallyLipschitz hg_lip).mono fun _ h ↦ hA.1 h.1)
    have hlt_c : g y₀ < c := lt_of_le_of_ne (hA_le_c y₀ hy₀.1)
      (fun heq_c ↦ hy₀.2 (hM_U ⟨hy₀.1, heq_c⟩))
    exact ⟨(c - g y₀) / 2, half_pos (sub_pos.mpr hlt_c), fun y hy ↦ by
      have hle : g y ≤ g y₀ := hy₀_max hy; linarith⟩
  obtain ⟨ε₂, hε₂_pos, hC_le⟩ := hex_gap
  let η : ℝ := min ε₁ ε₂
  have hη_pos : 0 < η := lt_min hε₁_pos hε₂_pos
  let A' : Set (EuclideanSpace ℝ V) := Φ '' A
  have hA'_comp : IsCompact A' :=
    (G.isCompact_of_mem_sphereGenusFamily hp0 hA).image_of_continuousOn (hΦ_cont.mono hA.1)
  have hA'_mem : A' ∈ G.sphereGenusFamily p k :=
    ⟨fun _ ⟨y, hy, h⟩ ↦ h ▸ hΦ_S y (hA.1 hy), hA'_comp.isClosed,
      fun _ ⟨y, hy, h⟩ ↦ ⟨-y, hA.2.2.1 y hy, h ▸ hΦ_odd y (hA.1 hy)⟩,
      hA.2.2.2.trans (krasnoselskiiGenus_le_image (hΦ_cont.mono hA.1)
        fun y hy ↦ hΦ_odd y (hA.1 hy))⟩
  obtain ⟨z₀, hz₀⟩ := G.nonempty_of_mem_sphereGenusFamily hk hA'_mem
  have hsup_le : sSup (g '' A') ≤ c - η := by
    refine csSup_le ⟨g z₀, z₀, hz₀, rfl⟩ ?_
    rintro _ ⟨_, ⟨y, hyA, rfl⟩, rfl⟩
    by_cases hyU : y ∈ U
    · have h1 := hΦ_strict y ⟨hA.1 hyA, hyU⟩
      have h2 := hA_le_c y hyA
      have h3 : η ≤ ε₁ := min_le_left _ _
      linarith
    · have h1 := hΦ_le y (hA.1 hyA)
      have h2 := hC_le y ⟨hyA, hyU⟩
      have h3 : η ≤ ε₂ := min_le_right _ _
      linarith
  have hc_le : c ≤ sSup (g '' A') :=
    csInf_le (G.lsMinimaxValue_bddBelow hp hg_lip hk) ⟨A', hA'_mem, rfl⟩
  linarith

end NonsmoothLusternikSchnirelmann

/-! ### Variational `p`-Laplacian spectrum `{λ_k^{(p)}}_{k = 1}^N` -/

section MinimaxSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SubmodularHypergraph V)

/-- The `k`-th variational minimax eigenvalue
`λ_k^{(p)} = inf_{A ∈ ℱ_k(𝒮_{p,μ})} sup_{x ∈ A} Q_p(x)` of `△_p`. -/
def minimaxEigenvalue (p : ℝ) (k : ℕ) : ℝ :=
  G.lsMinimaxValue p (fun z : EuclideanSpace ℝ V ↦ G.pDirichlet p z.ofLp) k

/-- Definitional formula for `SubmodularHypergraph.minimaxEigenvalue`. -/
theorem minimaxEigenvalue_def (p : ℝ) (k : ℕ) :
    G.minimaxEigenvalue p k =
      G.lsMinimaxValue p (fun z : EuclideanSpace ℝ V ↦ G.pDirichlet p z.ofLp) k := rfl

/-- `Q_p` is locally Lipschitz on `G.lpMuSphereEuc p` for all `1 ≤ p`. -/
theorem isSphereLocallyLipschitz_pDirichlet {p : ℝ} (hp : 1 ≤ p) :
    G.IsSphereLocallyLipschitz p (fun z : EuclideanSpace ℝ V ↦ G.pDirichlet p z.ofLp) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  intro x _
  obtain ⟨K, hK_nn, U, hU, hlip⟩ :=
    VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt
      (G.convexOn_pDirichlet hp)
      ((G.continuous_pDirichlet hp0).comp (PiLp.continuous_ofLp 2 _)).continuousAt
  exact ⟨U, hU, K, hK_nn, fun y hy z hz ↦ hlip y hy.2 z hz.2⟩

private theorem clarkeGradSubdiff_zeroHomogExt_pDirichlet_eq {p : ℝ} (hp : 1 ≤ p)
    {x : EuclideanSpace ℝ V} (hx : x ≠ 0) :
    VariationalAnalysis.clarkeGradSubdiff
        (G.zeroHomogExt p (fun z : EuclideanSpace ℝ V ↦ G.pDirichlet p z.ofLp)) x =
      VariationalAnalysis.clarkeGradSubdiff
        (fun z : EuclideanSpace ℝ V ↦ G.pRayleigh p z.ofLp) x := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let g₀ : EuclideanSpace ℝ V → ℝ := fun z ↦ G.pDirichlet p z.ofLp
  let h : EuclideanSpace ℝ V → ℝ := fun z ↦ G.zeroHomogExt p g₀ z - G.pRayleigh p z.ofLp
  have hh_zero : ∀ᶠ z in 𝓝 x, h z = 0 := by
    filter_upwards [isOpen_ne.mem_nhds hx] with z hz
    have hz_ofLp : z.ofLp ≠ 0 := fun h0 ↦ hz (WithLp.ofLp_injective 2 h0)
    have hnz : 0 < G.lpMuNorm p z.ofLp := G.lpMuNorm_pos_of_ne_zero hp0 hz_ofLp
    have hpow : G.lpMuNorm p z.ofLp ^ p = G.lpMuNormPow p z.ofLp := G.lpMuNorm_rpow hp0 z.ofLp
    dsimp [h, g₀]
    simp only [zeroHomogExt_def, hz, ↓reduceIte, sphereProj_def, pRayleigh_def]
    change G.pDirichlet p ((G.lpMuNorm p z.ofLp)⁻¹ • z.ofLp) -
      G.pDirichlet p z.ofLp / G.lpMuNormPow p z.ofLp = 0
    rw [G.pDirichlet_smul p, abs_inv, abs_of_pos hnz, Real.inv_rpow hnz.le, hpow,
      inv_mul_eq_div, sub_self]
  have hh_strict : HasStrictFDerivAt h (innerSL ℝ (0 : EuclideanSpace ℝ V)) x := by
    rw [map_zero]
    exact (hasStrictFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
      (hh_zero.mono fun _ hz ↦ hz.symm)
  have hfn : G.zeroHomogExt p g₀ = (fun z : EuclideanSpace ℝ V ↦ G.pRayleigh p z.ofLp) + h :=
    funext fun z ↦ by dsimp [h]; ring
  rw [hfn, VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt hh_strict]
  simp

/-- Monotonicity `λ_{k₁}^{(p)} ≤ λ_{k₂}^{(p)}` for `1 ≤ k₁ ≤ k₂ ≤ Fintype.card V` and `1 ≤ p`. -/
theorem minimaxEigenvalue_mono {p : ℝ} (hp : 1 ≤ p) {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) (hk₂ : k₂ ≤ Fintype.card V) :
    G.minimaxEigenvalue p k₁ ≤ G.minimaxEigenvalue p k₂ :=
  G.lsMinimaxValue_mono hp (G.isSphereLocallyLipschitz_pDirichlet hp) hk₁ hk hk₂

/-- Nonnegativity `0 ≤ λ_k^{(p)}` (`1 ≤ p`, `1 ≤ k ≤ Fintype.card V`). -/
theorem minimaxEigenvalue_nonneg {p : ℝ} (hp : 1 ≤ p) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    0 ≤ G.minimaxEigenvalue p k := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [minimaxEigenvalue_def, lsMinimaxValue_def]
  refine le_csInf ⟨_, ⟨G.lpMuSphereEuc p, G.lpMuSphereEuc_mem_sphereGenusFamily hp0 hkn, rfl⟩⟩ ?_
  rintro _ ⟨A, hA, rfl⟩
  obtain ⟨x₀, hx₀⟩ := G.nonempty_of_mem_sphereGenusFamily hk hA
  have hbdd : BddAbove ((fun z : EuclideanSpace ℝ V ↦ G.pDirichlet p z.ofLp) '' A) :=
    ((G.isCompact_of_mem_sphereGenusFamily hp0 hA).image_of_continuousOn
      (((G.continuous_pDirichlet hp0).comp (PiLp.continuous_ofLp 2 _)).continuousOn)).bddAbove
  exact (G.pDirichlet_nonneg p x₀.ofLp).trans (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)

/-- Upper bound predicate: for any `A ∈ ℱ_k(𝒮_{p,μ})` (`1 ≤ p`, `1 ≤ k`),
`λ_k^{(p)} ≤ sSup (Q_p '' A)`. -/
theorem minimaxEigenvalue_le_sSup {p : ℝ} (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k)
    {A : Set (EuclideanSpace ℝ V)} (hA : A ∈ G.sphereGenusFamily p k) :
    G.minimaxEigenvalue p k ≤
      sSup ((fun z : EuclideanSpace ℝ V ↦ G.pDirichlet p z.ofLp) '' A) :=
  csInf_le (G.lsMinimaxValue_bddBelow hp (G.isSphereLocallyLipschitz_pDirichlet hp) hk)
    ⟨A, hA, rfl⟩

private theorem mem_lsCriticalSet_pDirichlet_imp_eigenpair {p c : ℝ} (hp : 1 ≤ p)
    {x : EuclideanSpace ℝ V}
    (hx : x ∈ G.lsCriticalSet p (fun z ↦ G.pDirichlet p z.ofLp) c) :
    x ∈ G.lpMuSphereEuc p ∧ G.pDirichlet p x.ofLp = c ∧
      G.IsRayleighCriticalPoint p x ∧ G.IsSphereCriticalPoint p x ∧
      G.IsEigenpair p c x.ofLp := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases hx with ⟨hxS, hQx, h0⟩
  have hx_ne : x ≠ 0 := fun h ↦ G.ne_zero_of_mem_lpMuSphere hp0 hxS (by simp [h])
  rw [G.clarkeGradSubdiff_zeroHomogExt_pDirichlet_eq hp hx_ne] at h0
  have hRcrit : G.IsRayleighCriticalPoint p x := ⟨hx_ne, h0⟩
  have hQx' : G.pDirichlet p x.ofLp = c := hQx
  have hRc : G.pRayleigh p x.ofLp = c := by
    rw [G.pRayleigh_eq_pDirichlet_of_mem_lpMuSphere hp0 hxS, hQx']
  have heig : G.IsEigenpair p c x.ofLp := by
    by_cases hp1 : p = 1
    · subst hp1
      rw [← hRc]
      exact G.isEigenpair_of_isRayleighCriticalPoint_one hxS hRcrit
    · have hp_gt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
      exact (G.isEigenpair_iff_isRayleighCriticalPoint_of_one_lt hp_gt hxS).mpr ⟨hRcrit, hRc.symm⟩
  have hScrit : G.IsSphereCriticalPoint p x :=
    ((G.isEigenpair_iff_isSphereCriticalPoint hp hxS).mp heig).1
  exact ⟨hxS, hQx, hRcrit, hScrit, heig⟩

/-- **Spectral realization of `λ_k^{(p)}`**: for every `1 ≤ p` and `1 ≤ k ≤ Fintype.card V`,
there exists `x ∈ 𝒮_{p,μ}` realizing `Q_p(x) = λ_k^{(p)}` as a Rayleigh critical point, a sphere
critical point, and a `△_p`-eigenpair `(λ_k^{(p)}, x)`. -/
theorem exists_isEigenpair_minimaxEigenvalue {p : ℝ} (hp : 1 ≤ p) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    ∃ x ∈ G.lpMuSphereEuc p,
      G.pDirichlet p x.ofLp = G.minimaxEigenvalue p k ∧
      G.IsRayleighCriticalPoint p x ∧
      G.IsSphereCriticalPoint p x ∧
      G.IsEigenpair p (G.minimaxEigenvalue p k) x.ofLp := by
  obtain ⟨x, hx⟩ := G.exists_mem_lsCriticalSet_lsMinimaxValue hp
    (G.isSphereLocallyLipschitz_pDirichlet hp) (fun z _ ↦ G.pDirichlet_neg p z.ofLp) hk hkn
  obtain ⟨hxS, hQ, hR, hS, heig⟩ := G.mem_lsCriticalSet_pDirichlet_imp_eigenpair hp hx
  exact ⟨x, hxS, hQ, hR, hS, heig⟩

/-- **Minimizing-set eigenpair realization**: for any `1 ≤ p`, `1 ≤ k`, and
`A ∈ ℱ_k(𝒮_{p,μ})` achieving `sSup (Q_p '' A) = λ_k^{(p)}`, `A` contains a vector `x` such that
`(λ_k^{(p)}, x)` is a `△_p`-eigenpair (and both a Rayleigh and sphere critical point). -/
theorem exists_isEigenpair_of_minimizingSet {p : ℝ} (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k)
    {A : Set (EuclideanSpace ℝ V)} (hA : A ∈ G.sphereGenusFamily p k)
    (hmin : sSup ((fun z : EuclideanSpace ℝ V ↦ G.pDirichlet p z.ofLp) '' A) =
      G.minimaxEigenvalue p k) :
    ∃ x ∈ A,
      G.pDirichlet p x.ofLp = G.minimaxEigenvalue p k ∧
      G.IsRayleighCriticalPoint p x ∧
      G.IsSphereCriticalPoint p x ∧
      G.IsEigenpair p (G.minimaxEigenvalue p k) x.ofLp := by
  obtain ⟨x, hxA, hxC⟩ := G.exists_mem_lsCriticalSet_of_minimizingSet hp
    (G.isSphereLocallyLipschitz_pDirichlet hp) (fun z _ ↦ G.pDirichlet_neg p z.ofLp) hk hA hmin
  obtain ⟨_, hQ, hR, hS, heig⟩ := G.mem_lsCriticalSet_pDirichlet_imp_eigenpair hp hxC
  exact ⟨x, hxA, hQ, hR, hS, heig⟩

/-- **Eigenvalue multiplicity genus lower bound**: if `λ_k^{(p)} = λ_{k + r - 1}^{(p)}` (`1 ≤ p`,
`1 ≤ k`, `1 ≤ r`, `k + r - 1 ≤ Fintype.card V`), then the normalized `λ_k^{(p)}`-eigenvector set has
Krasnoselskii genus at least `r`. -/
theorem krasnoselskiiGenus_eigenpairSet_ge_of_eq {p : ℝ} (hp : 1 ≤ p) {k r : ℕ}
    (hk : 1 ≤ k) (hr : 1 ≤ r) (hkr : k + r - 1 ≤ Fintype.card V)
    (heq : G.minimaxEigenvalue p k = G.minimaxEigenvalue p (k + r - 1)) :
    (r : ℕ∞) ≤ krasnoselskiiGenus
      {x ∈ G.lpMuSphereEuc p |
        G.pDirichlet p x.ofLp = G.minimaxEigenvalue p k ∧
        G.IsEigenpair p (G.minimaxEigenvalue p k) x.ofLp} := by
  have hgen := G.krasnoselskiiGenus_lsCriticalSet_ge_of_eq hp
    (G.isSphereLocallyLipschitz_pDirichlet hp) (fun z _ ↦ G.pDirichlet_neg p z.ofLp)
    hk hr hkr heq
  refine hgen.trans (krasnoselskiiGenus_mono fun x hx ↦ ?_)
  obtain ⟨hxS, hQ, _, _, heig⟩ := G.mem_lsCriticalSet_pDirichlet_imp_eigenpair hp hx
  exact ⟨hxS, hQ, heig⟩

/-- On `[Nonempty V]`, the first minimax eigenvalue is `λ_1^{(p)} = 0` (`1 ≤ p`). -/
theorem minimaxEigenvalue_one_eq_zero [Nonempty V] {p : ℝ} (hp : 1 ≤ p) :
    G.minimaxEigenvalue p 1 = 0 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos
  apply le_antisymm _ (G.minimaxEigenvalue_nonneg hp le_rfl hcard)
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  have hones_ne : ones ≠ 0 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    intro h; have := congrFun (congrArg WithLp.ofLp h) v₀; norm_num at this
  let x₀ : EuclideanSpace ℝ V := G.sphereProj p ones
  have hx₀_S : x₀ ∈ G.lpMuSphereEuc p := G.sphereProj_mem_lpMuSphereEuc hp0 hones_ne
  let A : Set (EuclideanSpace ℝ V) := {x₀, -x₀}
  have hA_mem : A ∈ G.sphereGenusFamily p 1 := by
    refine ⟨?_, isClosed_singleton.union isClosed_singleton, ?_, ?_⟩
    · rintro y (rfl | rfl)
      · exact hx₀_S
      · rw [lpMuSphereEuc_def, Set.mem_ofPred_eq] at hx₀_S ⊢; simpa using hx₀_S
    · rintro y (rfl | rfl)
      · exact Or.inr rfl
      · rw [neg_neg]; exact Or.inl rfl
    · by_contra hlt
      push Not at hlt
      have h0 : krasnoselskiiGenus A ≤ (0 : ℕ) := by
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (hlt.trans_le le_top).ne
        rw [← hm] at hlt ⊢
        exact Nat.cast_le.mpr (by have := Nat.cast_lt.mp hlt; omega)
      obtain ⟨f, _, _, hf_ne⟩ := hasOddNonzeroMap_iff.mp (krasnoselskiiGenus_le_natCast_iff.mp h0)
      exact hf_ne x₀ (Or.inl rfl) (Subsingleton.elim (f x₀) 0)
  have hQ0 : ∀ y ∈ A, G.pDirichlet p y.ofLp = 0 := by
    have hx₀_Q : G.pDirichlet p x₀.ofLp = 0 := by
      dsimp [x₀, sphereProj]
      change G.pDirichlet p ((G.lpMuNorm p ones.ofLp)⁻¹ • (fun _ : V ↦ (1 : ℝ))) = 0
      rw [G.pDirichlet_smul p, G.pDirichlet_const hp0 1, mul_zero]
    rintro y (rfl | rfl)
    · exact hx₀_Q
    · simpa using hx₀_Q
  have himg : (fun z : EuclideanSpace ℝ V ↦ G.pDirichlet p z.ofLp) '' A = {0} := by
    ext r
    simp only [Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨y, hy, hr⟩ ↦ hr.symm.trans (hQ0 y hy),
      fun hr ↦ ⟨x₀, Or.inl rfl, hr ▸ hQ0 x₀ (Or.inl rfl)⟩⟩
  have hle := G.minimaxEigenvalue_le_sSup hp le_rfl hA_mem
  rw [himg, csSup_singleton] at hle
  exact hle

/-- On a connected submodular hypergraph with `[Nontrivial V]`, the second minimax eigenvalue is
strictly positive: `0 < λ_2^{(p)}` (`1 ≤ p`). -/
theorem minimaxEigenvalue_two_pos_of_isConnected [Nontrivial V] (hconn : G.IsConnected)
    {p : ℝ} (hp : 1 ≤ p) :
    0 < G.minimaxEigenvalue p 2 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hnn := G.minimaxEigenvalue_nonneg hp (by omega) hcard
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · exfalso
    have h1 := G.minimaxEigenvalue_one_eq_zero hp
    have heq : G.minimaxEigenvalue p 1 = G.minimaxEigenvalue p (1 + 2 - 1) := by
      simpa [h1] using h0
    have hgen := G.krasnoselskiiGenus_eigenpairSet_ge_of_eq hp le_rfl (by omega : 1 ≤ 2)
      (by simpa using hcard) heq
    rw [h1] at hgen
    let W : Submodule ℝ (EuclideanSpace ℝ V) :=
      Submodule.span ℝ {WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))}
    have hsub : {x ∈ G.lpMuSphereEuc p |
        G.pDirichlet p x.ofLp = 0 ∧ G.IsEigenpair p 0 x.ofLp} ⊆
        (W : Set (EuclideanSpace ℝ V)) \ {0} := by
      rintro x ⟨hxS, _, heig⟩
      obtain ⟨c, hc⟩ := G.eq_const_of_isEigenpair_zero hconn hp heig
      refine ⟨?_, fun hx0 ↦ G.ne_zero_of_mem_lpMuSphere hp0 hxS
        (by rw [Set.mem_singleton_iff.mp hx0]; rfl)⟩
      have hx_eq : x = c • WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ)) := by
        ext v; simp [congrFun hc v]
      rw [hx_eq]
      exact Submodule.smul_mem W c (Submodule.subset_span (Set.mem_singleton _))
    let proj1 : EuclideanSpace ℝ V → (Fin 1 → ℝ) := fun x _ ↦
      ⟪x, WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))⟫_ℝ
    have hgen_le1 :
        krasnoselskiiGenus ((W : Set (EuclideanSpace ℝ V)) \ {0}) ≤ (1 : ℕ) := by
      rw [krasnoselskiiGenus_le_natCast_iff, hasOddNonzeroMap_iff]
      refine ⟨proj1, ?_, fun x _ ↦ ?_, fun x ⟨hxW, hx0⟩ h0_proj ↦ ?_⟩
      · refine (continuous_pi fun _ ↦ ?_).continuousOn
        have hc := (innerSL ℝ (WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ)))).continuous
        exact hc.congr fun z ↦ by rw [innerSL_apply_apply, real_inner_comm]
      · ext i; simp [proj1, inner_neg_left]
      · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxW
        have h00 := congrFun h0_proj 0
        dsimp [proj1] at h00
        rw [real_inner_smul_left] at h00
        have hones_pos : 0 < ⟪WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ)),
            WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))⟫_ℝ :=
          real_inner_self_pos.mpr fun h ↦ by
            obtain ⟨v₀, _, _⟩ := exists_pair_ne V
            have := congrFun (congrArg WithLp.ofLp h) v₀; norm_num at this
        have hc0 : c = 0 := (mul_eq_zero.mp h00).resolve_right hones_pos.ne'
        exact hx0 (by simp [hc0])
    have hle := hgen.trans ((krasnoselskiiGenus_mono hsub).trans hgen_le1)
    exact absurd (Nat.cast_le.mp hle) (by omega)
  · exact hpos

end MinimaxSpectrum

end SubmodularHypergraph

end
