module

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiCone

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import TauCeti.Analysis.Convex.PartitionOfUnity
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Guo--Lakshmikantham Omitted-Direction Cone Compression and Expansion Theorems

This module develops the lower-sphere cone projection along a nonzero cone direction
$e \in K \setminus \{0\}$ and proves the Guo--Lakshmikantham annular cone compression and
expansion fixed-point theorems on `coneAnnulus K r R` in arbitrary real normed vector spaces
under standard Lean axioms.

## Main declarations

- `IsProperConvexCone.coneLowerRayAux`, `IsProperConvexCone.coneLowerRayProjection`: lower-sphere
  ray lift $u + \frac{r - \|u\|}{\|e\|} e$ and radial normalization onto
  $\{x \in K \mid \|x\| = r\}$ for $u \in K_r$.
- `IsProperConvexCone.exists_fixedPoint_coneAnnulus_of_sub_ne_smul_and_smul_ne`,
  `IsProperConvexCone.exists_strict_fixedPoint_coneAnnulus_of_sub_ne_smul_and_smul_ne`:
  Guo--Lakshmikantham annular cone compression fixed-point theorem and its strict open-annulus
  corollary ($u - A u \neq \tau e$ for $\tau \ge 0$ on $\|u\| = r$ and $\mu A u \neq u$ for
  $\mu \in (0, 1]$ on $\|u\| = R$).
- `IsProperConvexCone.exists_fixedPoint_coneAnnulus_of_smul_ne_and_sub_ne_smul`,
  `IsProperConvexCone.exists_strict_fixedPoint_coneAnnulus_of_smul_ne_and_sub_ne_smul`:
  Guo--Lakshmikantham annular cone expansion fixed-point theorem and its strict open-annulus
  corollary ($\mu A u \neq u$ for $\mu \in (0, 1]$ on $\|u\| = r$ and $u - A u \neq \tau e$ for
  $\tau \ge 0$ on $\|u\| = R$).
- `IsProperConvexCone.exists_fixedPoint_coneAnnulus_Ici_compression_witness`,
  `IsProperConvexCone.exists_fixedPoint_coneAnnulus_Ici_expansion_witness`,
  `IsProperConvexCone.not_exists_fixedPoint_coneAnnulus_of_e_eq_zero`: positive one-dimensional
  witnesses on $[0, \infty)$ and sharpness counterexample showing $e \neq 0$ cannot be dropped.
-/

@[expose] public section

namespace IsProperConvexCone

open Filter Metric Set Topology

section LowerRayProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Auxiliary ray translation $u + \frac{r - \|u\|}{\|e\|} e$ lifting points of the truncated
cone ball $K_r$ into the interior of the cone along $e \in K \setminus \{0\}$. -/
noncomputable def coneLowerRayAux (r : ℝ) (e u : E) : E :=
  u + ((r - ‖u‖) / ‖e‖) • e

/-- Definitional equality expanding `coneLowerRayAux r e u`. -/
lemma coneLowerRayAux_def (r : ℝ) (e u : E) :
    coneLowerRayAux r e u = u + ((r - ‖u‖) / ‖e‖) • e :=
  rfl

/-- Evaluation formula for `coneLowerRayAux r e u`. -/
@[simp, grind =]
lemma coneLowerRayAux_apply (r : ℝ) (e u : E) :
    coneLowerRayAux r e u = u + ((r - ‖u‖) / ‖e‖) • e :=
  rfl

/-- Lower-sphere cone projection $\frac{r}{\|w(u)\|} w(u)$ with
$w(u) = u + \frac{r - \|u\|}{\|e\|} e$, mapping $K_r$ continuously onto
$\{x \in K \mid \|x\| = r\}$ and fixing the inner sphere $\{x \in K \mid \|x\| = r\}$. -/
noncomputable def coneLowerRayProjection (r : ℝ) (e u : E) : E :=
  (r / ‖coneLowerRayAux r e u‖) • coneLowerRayAux r e u

/-- Definitional equality expanding `coneLowerRayProjection r e u`. -/
lemma coneLowerRayProjection_def (r : ℝ) (e u : E) :
    coneLowerRayProjection r e u = (r / ‖coneLowerRayAux r e u‖) • coneLowerRayAux r e u :=
  rfl

/-- Evaluation formula for `coneLowerRayProjection r e u`. -/
@[simp, grind =]
lemma coneLowerRayProjection_apply (r : ℝ) (e u : E) :
    coneLowerRayProjection r e u = (r / ‖coneLowerRayAux r e u‖) • coneLowerRayAux r e u :=
  rfl

/-- For $u \in K_r$ and $e \in K$, the auxiliary ray vector `coneLowerRayAux r e u` lies in $K$. -/
lemma coneLowerRayAux_mem_cone {K : Set E} (hK : IsProperConvexCone K) {r : ℝ} {e : E}
    (heK : e ∈ K) {u : E} (hu : u ∈ coneTruncatedBall K r) :
    coneLowerRayAux r e u ∈ K := by
  have hc : 0 ≤ (r - ‖u‖) / ‖e‖ := div_nonneg (sub_nonneg.mpr hu.2) (norm_nonneg e)
  exact hK.add_mem hu.1 (hK.smul_mem hc heK)

/-- For a proper closed convex cone $K$, $r > 0$, $e \in K \setminus \{0\}$, and $u \in K_r$,
the auxiliary ray vector `coneLowerRayAux r e u` is nonzero. -/
lemma coneLowerRayAux_ne_zero {K : Set E} (hK : IsProperConvexCone K) {r : ℝ} (hr : 0 < r)
    {e : E} (heK : e ∈ K) (he0 : e ≠ 0) {u : E} (hu : u ∈ coneTruncatedBall K r) :
    coneLowerRayAux r e u ≠ 0 := by
  intro hw0
  rcases eq_or_lt_of_le hu.2 with hur | hur
  · have hw_eq : coneLowerRayAux r e u = u := by
      rw [coneLowerRayAux_apply, hur, sub_self, zero_div, zero_smul, add_zero]
    rw [hw_eq] at hw0
    rw [hw0, norm_zero] at hur
    exact hr.ne hur
  · have hc_pos : 0 < (r - ‖u‖) / ‖e‖ := div_pos (sub_pos.mpr hur) (norm_pos_iff.mpr he0)
    have hceK : ((r - ‖u‖) / ‖e‖) • e ∈ K := hK.smul_mem hc_pos.le heK
    have hneg : -(((r - ‖u‖) / ‖e‖) • e) = u := by
      rw [neg_eq_iff_add_eq_zero, add_comm]
      exact hw0
    have hce0 : ((r - ‖u‖) / ‖e‖) • e = 0 := hK.eq_zero_of_neg_mem hceK (hneg.symm ▸ hu.1)
    rcases smul_eq_zero.mp hce0 with hc0 | he0'
    · exact hc_pos.ne' hc0
    · exact he0 he0'

/-- For a proper closed convex cone $K$, $r > 0$, $e \in K \setminus \{0\}$, and $u \in K_r$,
the norm of `coneLowerRayAux r e u` is strictly positive. -/
lemma norm_coneLowerRayAux_pos {K : Set E} (hK : IsProperConvexCone K) {r : ℝ} (hr : 0 < r)
    {e : E} (heK : e ∈ K) (he0 : e ≠ 0) {u : E} (hu : u ∈ coneTruncatedBall K r) :
    0 < ‖coneLowerRayAux r e u‖ :=
  norm_pos_iff.mpr (coneLowerRayAux_ne_zero hK hr heK he0 hu)

/-- For $u \in K_r$ and $e \neq 0$, the norm of `coneLowerRayAux r e u` is at most $r$. -/
lemma norm_coneLowerRayAux_le {K : Set E} {r : ℝ} {e : E} (he0 : e ≠ 0) {u : E}
    (hu : u ∈ coneTruncatedBall K r) :
    ‖coneLowerRayAux r e u‖ ≤ r := by
  have hc : 0 ≤ (r - ‖u‖) / ‖e‖ := div_nonneg (sub_nonneg.mpr hu.2) (norm_nonneg e)
  calc ‖coneLowerRayAux r e u‖
    _ = ‖u + ((r - ‖u‖) / ‖e‖) • e‖ := rfl
    _ ≤ ‖u‖ + ‖((r - ‖u‖) / ‖e‖) • e‖ := norm_add_le _ _
    _ = ‖u‖ + ((r - ‖u‖) / ‖e‖) * ‖e‖ := by rw [norm_smul, Real.norm_of_nonneg hc]
    _ = ‖u‖ + (r - ‖u‖) := by rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr he0)]
    _ = r := add_sub_cancel _ _

/-- Global continuity of `coneLowerRayAux r e` on a real normed space $E$. -/
lemma continuous_coneLowerRayAux (r : ℝ) (e : E) : Continuous (coneLowerRayAux r e) := by
  unfold coneLowerRayAux
  fun_prop

/-- Continuity of `coneLowerRayProjection r e` on the truncated cone ball $K_r$ for a proper
closed convex cone $K$, $r > 0$, and $e \in K \setminus \{0\}$. -/
theorem continuousOn_coneLowerRayProjection {K : Set E} (hK : IsProperConvexCone K)
    {r : ℝ} (hr : 0 < r) {e : E} (heK : e ∈ K) (he0 : e ≠ 0) :
    ContinuousOn (coneLowerRayProjection r e) (coneTruncatedBall K r) := by
  have hnorm : Continuous (fun u ↦ ‖coneLowerRayAux r e u‖) :=
    (continuous_coneLowerRayAux r e).norm
  have hdiv : ContinuousOn (fun u ↦ r / ‖coneLowerRayAux r e u‖) (coneTruncatedBall K r) :=
    continuous_const.continuousOn.div hnorm.continuousOn fun u hu ↦
      (norm_coneLowerRayAux_pos hK hr heK he0 hu).ne'
  exact hdiv.smul (continuous_coneLowerRayAux r e).continuousOn

/-- For $u \in K_r$ and $e \in K$, `coneLowerRayProjection r e u` lies in the cone $K$. -/
lemma coneLowerRayProjection_mem_cone {K : Set E} (hK : IsProperConvexCone K) {r : ℝ} (hr : 0 < r)
    {e : E} (heK : e ∈ K) {u : E} (hu : u ∈ coneTruncatedBall K r) :
    coneLowerRayProjection r e u ∈ K := by
  have hc : 0 ≤ r / ‖coneLowerRayAux r e u‖ := div_nonneg hr.le (norm_nonneg _)
  exact hK.smul_mem hc (coneLowerRayAux_mem_cone hK heK hu)

/-- For $u \in K_r$ and $e \in K \setminus \{0\}$, `coneLowerRayProjection r e u` has norm $r$. -/
lemma norm_coneLowerRayProjection {K : Set E} (hK : IsProperConvexCone K) {r : ℝ} (hr : 0 < r)
    {e : E} (heK : e ∈ K) (he0 : e ≠ 0) {u : E} (hu : u ∈ coneTruncatedBall K r) :
    ‖coneLowerRayProjection r e u‖ = r := by
  have hw_pos : 0 < ‖coneLowerRayAux r e u‖ := norm_coneLowerRayAux_pos hK hr heK he0 hu
  rw [coneLowerRayProjection_apply, norm_smul,
    Real.norm_of_nonneg (div_nonneg hr.le hw_pos.le), div_mul_cancel₀ r hw_pos.ne']

/-- On the inner sphere $u \in K$ with $\|u\| = r$ ($r > 0$), `coneLowerRayProjection r e` acts as
the identity: `coneLowerRayProjection r e u = u`. -/
lemma coneLowerRayProjection_of_norm_eq {r : ℝ} (hr : 0 < r) (e : E) {u : E} (hur : ‖u‖ = r) :
    coneLowerRayProjection r e u = u := by
  have hw : coneLowerRayAux r e u = u := by
    rw [coneLowerRayAux_apply, hur, sub_self, zero_div, zero_smul, add_zero]
  rw [coneLowerRayProjection_apply, hw, hur, div_self hr.ne', one_smul]

/-- Exact linear decomposition of `coneLowerRayProjection r e u` into positive multiples of $u$
and $e$. -/
lemma coneLowerRayProjection_eq_add (r : ℝ) (e u : E) :
    coneLowerRayProjection r e u =
      (r / ‖coneLowerRayAux r e u‖) • u +
        ((r * (r - ‖u‖)) / (‖coneLowerRayAux r e u‖ * ‖e‖)) • e := by
  rw [coneLowerRayProjection_apply, coneLowerRayAux_apply, smul_add, smul_smul, div_mul_div_comm]

end LowerRayProjection

section GuoLakshmikanthamCompression

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def compressAuxMap (r : ℝ) (e : E) (A : E → E) (u : E) : E :=
  if ‖u‖ ≤ r then
    (‖coneLowerRayAux r e u‖ / r) • A (coneLowerRayProjection r e u)
  else
    A u

private lemma compressAuxMap_eq_of_le_norm {r : ℝ} (hr : 0 < r) (e : E) (A : E → E) {u : E}
    (hu : r ≤ ‖u‖) : compressAuxMap r e A u = A u := by
  unfold compressAuxMap
  split_ifs with hle
  · have hur : ‖u‖ = r := le_antisymm hle hu
    have hw : coneLowerRayAux r e u = u := by
      rw [coneLowerRayAux_apply, hur, sub_self, zero_div, zero_smul, add_zero]
    rw [coneLowerRayProjection_of_norm_eq hr e hur, hw, hur, div_self hr.ne', one_smul]
  · rfl

private lemma compressAuxMap_continuousOn {K : Set E} (hK : IsProperConvexCone K)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) {A : E → E}
    (hA_cont : ContinuousOn A (coneTruncatedBall K R)) {e : E} (heK : e ∈ K) (he0 : e ≠ 0) :
    ContinuousOn (compressAuxMap r e A) (coneTruncatedBall K R) := by
  let C₁ : Set E := coneTruncatedBall K r
  let C₂ : Set E := coneAnnulus K r R
  have hunion : coneTruncatedBall K R = C₁ ∪ C₂ := by
    ext u
    simp only [C₁, C₂, mem_coneTruncatedBall_iff, mem_union, mem_coneAnnulus_iff]
    constructor
    · rintro ⟨huK, huR⟩
      rcases le_total ‖u‖ r with hur | hur
      · exact Or.inl ⟨huK, hur⟩
      · exact Or.inr ⟨huK, hur, huR⟩
    · rintro (⟨huK, hur⟩ | ⟨huK, -, huR⟩)
      · exact ⟨huK, hur.trans hrR.le⟩
      · exact ⟨huK, huR⟩
  have hC₁_cont : ContinuousOn (compressAuxMap r e A) C₁ := by
    have hproj_maps : MapsTo (coneLowerRayProjection r e) C₁ (coneTruncatedBall K R) := by
      intro u hu
      exact ⟨coneLowerRayProjection_mem_cone hK hr heK hu,
        (norm_coneLowerRayProjection hK hr heK he0 hu).le.trans hrR.le⟩
    have hscale_cont : ContinuousOn (fun u ↦ ‖coneLowerRayAux r e u‖ / r) C₁ :=
      ((continuous_coneLowerRayAux r e).norm.div_const r).continuousOn
    have hcomp_cont : ContinuousOn (fun u ↦ A (coneLowerRayProjection r e u)) C₁ :=
      hA_cont.comp (continuousOn_coneLowerRayProjection hK hr heK he0) hproj_maps
    exact (hscale_cont.smul hcomp_cont).congr fun u hu ↦ by
      simp only [compressAuxMap, ite_eq_left_iff.mpr fun h ↦ absurd hu.2 h]
      rfl
  have hC₂_cont : ContinuousOn (compressAuxMap r e A) C₂ :=
    (hA_cont.mono (coneAnnulus_subset_coneTruncatedBall K r R)).congr fun u hu ↦
      compressAuxMap_eq_of_le_norm hr e A hu.2.1
  rw [hunion]
  exact hC₁_cont.union_of_isClosed hC₂_cont (isClosed_coneTruncatedBall hK r)
    (isClosed_coneAnnulus hK r R)

private lemma compressAuxMap_mapsTo {K : Set E} (hK : IsProperConvexCone K)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) {A : E → E}
    (hA_maps : MapsTo A (coneTruncatedBall K R) K) {e : E} (heK : e ∈ K) (he0 : e ≠ 0) :
    MapsTo (compressAuxMap r e A) (coneTruncatedBall K R) K := by
  intro u hu
  unfold compressAuxMap
  split_ifs with hur
  · have hur_mem : u ∈ coneTruncatedBall K r := ⟨hu.1, hur⟩
    have hv_mem : coneLowerRayProjection r e u ∈ coneTruncatedBall K R :=
      ⟨coneLowerRayProjection_mem_cone hK hr heK hur_mem,
        (norm_coneLowerRayProjection hK hr heK he0 hur_mem).le.trans hrR.le⟩
    exact hK.smul_mem (div_nonneg (norm_nonneg _) hr.le) (hA_maps hv_mem)
  · exact hA_maps hu

private lemma compressAuxMap_isCompact_closure_image {K : Set E} (hK : IsProperConvexCone K)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) {A : E → E}
    (hA_comp : IsCompact (closure (A '' coneTruncatedBall K R)))
    {e : E} (heK : e ∈ K) (he0 : e ≠ 0) :
    IsCompact (closure (compressAuxMap r e A '' coneTruncatedBall K R)) := by
  let K_A : Set E := closure (A '' coneTruncatedBall K R)
  let S_comp : Set E := (fun p : ℝ × E ↦ p.1 • p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ K_A)
  have hS_comp : IsCompact S_comp :=
    (isCompact_Icc.prod hA_comp).image (continuous_fst.smul continuous_snd)
  refine hS_comp.of_isClosed_subset isClosed_closure (closure_minimal ?_ hS_comp.isClosed)
  rintro _ ⟨u, hu, rfl⟩
  unfold compressAuxMap
  split_ifs with hur
  · have hur_mem : u ∈ coneTruncatedBall K r := ⟨hu.1, hur⟩
    have hv_mem : coneLowerRayProjection r e u ∈ coneTruncatedBall K R :=
      ⟨coneLowerRayProjection_mem_cone hK hr heK hur_mem,
        (norm_coneLowerRayProjection hK hr heK he0 hur_mem).le.trans hrR.le⟩
    have hα : ‖coneLowerRayAux r e u‖ / r ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (norm_nonneg _) hr.le,
        (div_le_one hr).mpr (norm_coneLowerRayAux_le he0 hur_mem)⟩
    exact ⟨(‖coneLowerRayAux r e u‖ / r, A (coneLowerRayProjection r e u)),
      ⟨hα, subset_closure (mem_image_of_mem A hv_mem)⟩, rfl⟩
  · refine ⟨(1, A u), ⟨⟨zero_le_one, le_rfl⟩, subset_closure (mem_image_of_mem A hu)⟩, ?_⟩
    simp

/-- **Guo--Lakshmikantham annular cone compression fixed-point theorem**: let $K \subseteq E$ be a
proper closed convex cone in a real normed space $E$, let $0 < r < R$,
let $e \in K \setminus \{0\}$, and let $A : E \to E$ be continuous on $K_R$ with
$A(K_R) \subseteq K$ and $\overline{A(K_R)}$ compact. If
1. $u - A u \neq \tau e$ for all $u \in K$ with $\|u\| = r$ and all $\tau \ge 0$, and
2. $\mu A u \neq u$ for all $u \in K$ with $\|u\| = R$ and all $\mu \in (0, 1]$,

then $A$ has a nonzero fixed point $u \in K_{r, R}$. -/
theorem exists_fixedPoint_coneAnnulus_of_sub_ne_smul_and_smul_ne
    {K : Set E} (hK : IsProperConvexCone K) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {A : E → E} (hA_cont : ContinuousOn A (coneTruncatedBall K R))
    (hA_maps : MapsTo A (coneTruncatedBall K R) K)
    (hA_comp : IsCompact (closure (A '' coneTruncatedBall K R)))
    {e : E} (heK : e ∈ K) (he0 : e ≠ 0)
    (homit_inner : ∀ u ∈ K, ‖u‖ = r → ∀ τ : ℝ, 0 ≤ τ → u - A u ≠ τ • e)
    (hray_outer : ∀ u ∈ K, ‖u‖ = R → ∀ μ ∈ Set.Ioc (0 : ℝ) 1, μ • A u ≠ u) :
    ∃ u ∈ coneAnnulus K r R, A u = u ∧ u ≠ 0 := by
  have hR0 : 0 ≤ R := (hr.trans hrR).le
  let C : Set E := coneTruncatedBall K R
  let A_tilde : E → E := compressAuxMap r e A
  let T : E → E := fun u ↦ TauCeti.radialRetraction R (A_tilde u)
  have hA_tilde_cont : ContinuousOn A_tilde C :=
    compressAuxMap_continuousOn hK hr hrR hA_cont heK he0
  have hA_tilde_maps : MapsTo A_tilde C K :=
    compressAuxMap_mapsTo hK hr hrR hA_maps heK he0
  have hA_tilde_comp : IsCompact (closure (A_tilde '' C)) :=
    compressAuxMap_isCompact_closure_image hK hr hrR hA_comp heK he0
  have hret_cont : Continuous (TauCeti.radialRetraction R : E → E) :=
    (TauCeti.lipschitzWith_radialRetraction hR0).continuous
  have hT_cont : ContinuousOn T C := hret_cont.comp_continuousOn hA_tilde_cont
  have hT_maps : MapsTo T C C := fun u hu ↦
    radialRetraction_mem_coneTruncatedBall hK hR0 (hA_tilde_maps hu)
  have hT_comp : IsCompact (closure (T '' C)) := by
    have himg : T '' C = (TauCeti.radialRetraction R) '' (A_tilde '' C) := by
      ext y; simp [T, Set.mem_image]
    have hcl : IsCompact ((TauCeti.radialRetraction R) '' closure (A_tilde '' C)) :=
      hA_tilde_comp.image hret_cont
    refine hcl.of_isClosed_subset isClosed_closure (closure_minimal ?_ hcl.isClosed)
    rw [himg]
    exact Set.image_mono subset_closure
  obtain ⟨u, huC, hTu⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    (isClosed_coneTruncatedBall hK R) (convex_coneTruncatedBall hK R)
    ⟨0, zero_mem_coneTruncatedBall hK hR0⟩ hT_cont hT_maps hT_comp
  change TauCeti.radialRetraction R (A_tilde u) = u at hTu
  have huR_ne : ‖u‖ ≠ R := by
    intro huR
    have hAt_eq : A_tilde u = A u := compressAuxMap_eq_of_le_norm hr e A (huR ▸ hrR.le)
    let μ : ℝ := min 1 (R / ‖A u‖)
    have hμ0 : 0 ≤ μ := le_min zero_le_one (div_nonneg hR0 (norm_nonneg _))
    have hμ1 : μ ≤ 1 := min_le_left 1 _
    have hμ_eq : μ • A u = u := by
      rw [← TauCeti.radialRetraction_def, ← hAt_eq, hTu]
    have hμ_pos : 0 < μ := by
      rcases eq_or_lt_of_le hμ0 with h0 | hpos
      · exfalso
        rw [← h0, zero_smul] at hμ_eq
        rw [← hμ_eq, norm_zero] at huR
        exact (hr.trans hrR).ne huR
      · exact hpos
    exact hray_outer u huC.1 huR μ ⟨hμ_pos, hμ1⟩ hμ_eq
  have hu_lt_R : ‖u‖ < R := lt_of_le_of_ne huC.2 huR_ne
  have hAt_le_R : ‖A_tilde u‖ ≤ R := by
    by_contra! hgt
    have hnorm_R : ‖u‖ = R := by
      rw [← hTu, TauCeti.norm_radialRetraction hR0, min_eq_right hgt.le]
    exact huR_ne hnorm_R
  have hAt_fix : A_tilde u = u :=
    (TauCeti.radialRetraction_of_norm_le hAt_le_R).symm.trans hTu
  have hur_le : r ≤ ‖u‖ := by
    by_contra! hur_lt
    have hur_mem : u ∈ coneTruncatedBall K r := ⟨huC.1, hur_lt.le⟩
    let w : E := coneLowerRayAux r e u
    let v : E := coneLowerRayProjection r e u
    have hw_pos : 0 < ‖w‖ := norm_coneLowerRayAux_pos hK hr heK he0 hur_mem
    have hvK : v ∈ K := coneLowerRayProjection_mem_cone hK hr heK hur_mem
    have hvr : ‖v‖ = r := norm_coneLowerRayProjection hK hr heK he0 hur_mem
    have hu_eq : u = (‖w‖ / r) • A v := by
      rw [← hAt_fix]
      simp only [A_tilde, compressAuxMap,
        ite_eq_left_iff.mpr fun h ↦ absurd hur_lt.le h, w, v]
    have hAv_eq : (r / ‖w‖) • u = A v := by
      rw [hu_eq, smul_smul, div_mul_div_comm, mul_comm r ‖w‖,
        div_self (mul_ne_zero hw_pos.ne' hr.ne'), one_smul]
    let τ : ℝ := (r * (r - ‖u‖)) / (‖w‖ * ‖e‖)
    have hτ_nonneg : 0 ≤ τ :=
      div_nonneg (mul_nonneg hr.le (sub_nonneg.mpr hur_lt.le))
        (mul_nonneg (norm_nonneg w) (norm_nonneg e))
    have hv_decomp : v - A v = τ • e := by
      have hv_add : v = A v + τ • e := by
        rw [← hAv_eq]
        exact coneLowerRayProjection_eq_add r e u
      exact sub_eq_of_eq_add (by rw [add_comm]; exact hv_add)
    exact homit_inner v hvK hvr τ hτ_nonneg hv_decomp
  have hu_ann : u ∈ coneAnnulus K r R := ⟨huC.1, hur_le, huC.2⟩
  have hAu_eq : A u = u := by
    rw [← compressAuxMap_eq_of_le_norm hr e A hur_le]
    exact hAt_fix
  exact ⟨u, hu_ann, hAu_eq, ne_zero_of_mem_coneAnnulus hr hu_ann⟩

/-- Strict open-annulus corollary of
`exists_fixedPoint_coneAnnulus_of_sub_ne_smul_and_smul_ne`: under the same hypotheses, the fixed
point $u \in K$ satisfies the strict shell inequalities $r < \|u\| < R$. -/
theorem exists_strict_fixedPoint_coneAnnulus_of_sub_ne_smul_and_smul_ne
    {K : Set E} (hK : IsProperConvexCone K) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {A : E → E} (hA_cont : ContinuousOn A (coneTruncatedBall K R))
    (hA_maps : MapsTo A (coneTruncatedBall K R) K)
    (hA_comp : IsCompact (closure (A '' coneTruncatedBall K R)))
    {e : E} (heK : e ∈ K) (he0 : e ≠ 0)
    (homit_inner : ∀ u ∈ K, ‖u‖ = r → ∀ τ : ℝ, 0 ≤ τ → u - A u ≠ τ • e)
    (hray_outer : ∀ u ∈ K, ‖u‖ = R → ∀ μ ∈ Set.Ioc (0 : ℝ) 1, μ • A u ≠ u) :
    ∃ u ∈ K, r < ‖u‖ ∧ ‖u‖ < R ∧ A u = u := by
  obtain ⟨u, hu_ann, hAu, -⟩ := exists_fixedPoint_coneAnnulus_of_sub_ne_smul_and_smul_ne
    hK hr hrR hA_cont hA_maps hA_comp heK he0 homit_inner hray_outer
  have hur_ne : ‖u‖ ≠ r := fun hur ↦
    homit_inner u hu_ann.1 hur 0 le_rfl (by rw [hAu, sub_self, zero_smul])
  have huR_ne : ‖u‖ ≠ R := fun huR ↦
    hray_outer u hu_ann.1 huR 1 ⟨zero_lt_one, le_rfl⟩ (by rw [one_smul, hAu])
  exact ⟨u, hu_ann.1, lt_of_le_of_ne hu_ann.2.1 hur_ne.symm,
    lt_of_le_of_ne hu_ann.2.2 huR_ne, hAu⟩

end GuoLakshmikanthamCompression

section GuoLakshmikanthamExpansion

private lemma isProperConvexCone_inter_submodule {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsProperConvexCone K) (V : Submodule ℝ E)
    [FiniteDimensional ℝ V] :
    IsProperConvexCone (K ∩ (V : Set E)) :=
  ⟨hK.isClosed.inter V.isClosed_of_finiteDimensional, hK.convex.inter V.convex,
    ⟨hK.zero_mem, V.zero_mem⟩,
    fun _ hc _ hx ↦ ⟨hK.smul_mem hc hx.1, V.smul_mem _ hx.2⟩,
    fun _ hx hnx ↦ hK.eq_zero_of_neg_mem hx.1 hnx.1⟩

private noncomputable def hilbertProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (x : H) : H :=
  Classical.choose (exists_norm_eq_iInf_of_complete_convex hC_ne hC_closed.isComplete hC_conv x)

private lemma hilbertProj_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (x : H) :
    hilbertProj hC_ne hC_closed hC_conv x ∈ C :=
  (Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex hC_ne hC_closed.isComplete hC_conv x)).1

private lemma hilbertProj_inner_le_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (x : H) {w : H} (hw : w ∈ C) :
    inner ℝ (x - hilbertProj hC_ne hC_closed hC_conv x)
      (w - hilbertProj hC_ne hC_closed hC_conv x) ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hC_conv
    (hilbertProj_mem hC_ne hC_closed hC_conv x)).mp
    (Classical.choose_spec
      (exists_norm_eq_iInf_of_complete_convex hC_ne hC_closed.isComplete hC_conv x)).2 w hw

private lemma hilbertProj_eq_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {x : H} (hx : x ∈ C) :
    hilbertProj hC_ne hC_closed hC_conv x = x := by
  let y := hilbertProj hC_ne hC_closed hC_conv x
  have hle : inner ℝ (x - y) (x - y) ≤ 0 := hilbertProj_inner_le_zero hC_ne hC_closed hC_conv x hx
  rw [real_inner_self_eq_norm_sq] at hle
  have hnorm0 : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm

private lemma continuous_hilbertProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) :
    Continuous (hilbertProj hC_ne hC_closed hC_conv) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_)
  let y₁ := hilbertProj hC_ne hC_closed hC_conv x₁
  let y₂ := hilbertProj hC_ne hC_closed hC_conv x₂
  have h1 : inner ℝ (x₁ - y₁) (y₂ - y₁) ≤ 0 :=
    hilbertProj_inner_le_zero hC_ne hC_closed hC_conv x₁
      (hilbertProj_mem hC_ne hC_closed hC_conv x₂)
  have h2 : inner ℝ (x₂ - y₂) (y₁ - y₂) ≤ 0 :=
    hilbertProj_inner_le_zero hC_ne hC_closed hC_conv x₂
      (hilbertProj_mem hC_ne hC_closed hC_conv x₁)
  have hsq : ‖y₁ - y₂‖ ^ 2 ≤ ‖x₁ - x₂‖ * ‖y₁ - y₂‖ := by
    calc ‖y₁ - y₂‖ ^ 2
      _ = inner ℝ (y₁ - y₂) (y₁ - y₂) := (real_inner_self_eq_norm_sq _).symm
      _ = inner ℝ (x₁ - x₂) (y₁ - y₂) - inner ℝ (x₁ - y₁) (y₁ - y₂) +
            inner ℝ (x₂ - y₂) (y₁ - y₂) := by
          simp only [inner_sub_left, inner_sub_right]
          ring
      _ = inner ℝ (x₁ - x₂) (y₁ - y₂) + inner ℝ (x₁ - y₁) (y₂ - y₁) +
            inner ℝ (x₂ - y₂) (y₁ - y₂) := by
          have hneg : -inner ℝ (x₁ - y₁) (y₁ - y₂) = inner ℝ (x₁ - y₁) (y₂ - y₁) := by
            rw [← inner_neg_right, neg_sub]
          linarith
      _ ≤ inner ℝ (x₁ - x₂) (y₁ - y₂) := by linarith
      _ ≤ ‖x₁ - x₂‖ * ‖y₁ - y₂‖ := real_inner_le_norm _ _
  have hnorm : ‖y₁ - y₂‖ ≤ ‖x₁ - x₂‖ := by
    rcases eq_or_lt_of_le (norm_nonneg (y₁ - y₂)) with h0 | hpos
    · rw [← h0]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right (by linarith [sq (‖y₁ - y₂‖)]) hpos
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hnorm

private lemma exists_finDim_omitted_expansion_counterexample
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : IsProperConvexCone K) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {A : E → E} (hA_cont : ContinuousOn A (coneTruncatedBall K R))
    (hA_maps : MapsTo A (coneTruncatedBall K R) K)
    (hA_comp : IsCompact (closure (A '' coneTruncatedBall K R)))
    {e : E} (he0 : e ≠ 0)
    (hray_inner : ∀ u ∈ K, ‖u‖ = r → ∀ μ ∈ Set.Ioc (0 : ℝ) 1, μ • A u ≠ u)
    (homit_outer : ∀ u ∈ K, ‖u‖ = R → ∀ τ : ℝ, 0 ≤ τ → u - A u ≠ τ • e)
    (hno_fp : ∀ u ∈ coneAnnulus K r R, A u ≠ u) :
    ∃ (V : Submodule ℝ E) (_ : FiniteDimensional ℝ V) (A_V : E → E),
      e ∈ V ∧
      ContinuousOn A_V (coneTruncatedBall (K ∩ (V : Set E)) R) ∧
      MapsTo A_V (coneTruncatedBall (K ∩ (V : Set E)) R) (K ∩ (V : Set E)) ∧
      (∀ u ∈ coneAnnulus (K ∩ (V : Set E)) r R, A_V u ≠ u) ∧
      (∀ u ∈ K ∩ (V : Set E), ‖u‖ = r → ∀ μ ∈ Set.Ioc (0 : ℝ) 1, μ • A_V u ≠ u) ∧
      (∀ u ∈ K ∩ (V : Set E), ‖u‖ = R → ∀ τ : ℝ, 0 ≤ τ → u - A_V u ≠ τ • e) := by
  classical
  let K_R : Set E := coneTruncatedBall K R
  let K_A : Set E := closure (A '' K_R)
  have hKA_sub_K : K_A ⊆ K := closure_minimal (image_subset_iff.mpr hA_maps) hK.isClosed
  have : CompactSpace K_A := isCompact_iff_compactSpace.mp hA_comp
  obtain ⟨M_A, _, hMA_bound⟩ := hA_comp.isBounded.exists_pos_norm_le
  have hex : ∀ n : ℕ, ∃ (V : Submodule ℝ E) (_ : FiniteDimensional ℝ V) (A_V : E → E),
      e ∈ V ∧
      ContinuousOn A_V (coneTruncatedBall (K ∩ (V : Set E)) R) ∧
      MapsTo A_V (coneTruncatedBall (K ∩ (V : Set E)) R) (K ∩ (V : Set E)) ∧
      ∀ u ∈ coneTruncatedBall (K ∩ (V : Set E)) R, ‖A_V u - A u‖ ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨s, ρ, hρ⟩ := ContinuousMap.exists_partitionOfUnity_dist_finsum_smul_le
      ⟨((↑) : K_A → E), continuous_subtype_val⟩ (ε := 1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
    let S_pts : Set E := (↑) '' (s : Set K_A)
    let T_pts : Set E := insert e S_pts
    have hTfin : T_pts.Finite := (s.finite_toSet.image _).insert e
    let V : Submodule ℝ E := Submodule.span ℝ T_pts
    have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ hTfin
    let P : K_A → E := fun y ↦ ∑ᶠ k : s, ρ k y • ((k : K_A) : E)
    have hPc : Continuous P := by
      simp only [P, finsum_eq_sum_of_fintype]
      fun_prop
    have hP_mem_K : ∀ y : K_A, P y ∈ K := fun y ↦
      convexHull_min (by rintro _ ⟨k, _, hk⟩; exact hk ▸ hKA_sub_K k.2) hK.convex
        (ρ.finsum_smul_mem_convex (g := fun k _ ↦ ((k : K_A) : E)) (mem_univ y)
          (fun k _ ↦ subset_convexHull ℝ S_pts ⟨k, k.2, rfl⟩) (convex_convexHull ℝ S_pts))
    have hP_mem_V : ∀ y : K_A, P y ∈ V := fun y ↦
      convexHull_min
        (by rintro _ ⟨k, hks, hk⟩; exact Submodule.subset_span (Or.inr ⟨k, hks, hk⟩))
        V.convex
        (ρ.finsum_smul_mem_convex (g := fun k _ ↦ ((k : K_A) : E)) (mem_univ y)
          (fun k _ ↦ subset_convexHull ℝ S_pts ⟨k, k.2, rfl⟩) (convex_convexHull ℝ S_pts))
    let C_V : Set E := coneTruncatedBall (K ∩ (V : Set E)) R
    have hsub : C_V ⊆ K_R := fun u hu ↦ ⟨hu.1.1, hu.2⟩
    have hmaps_KA : MapsTo A C_V K_A := fun u hu ↦
      subset_closure (mem_image_of_mem A (hsub hu))
    let f_V : C_V → E := fun u ↦ P ⟨A u.1, hmaps_KA u.2⟩
    have hfV_cont : Continuous f_V :=
      hPc.comp ((continuousOn_iff_continuous_domRestrict.mp (hA_cont.mono hsub)).codRestrict
        fun u ↦ hmaps_KA u.2)
    let A_V : E → E := Function.extend Subtype.val f_V A
    have hAV_eq : ∀ (u : E) (hu : u ∈ C_V), A_V u = P ⟨A u, hmaps_KA hu⟩ := fun u hu ↦
      Subtype.val_injective.extend_apply f_V A ⟨u, hu⟩
    refine ⟨V, inferInstance, A_V, Submodule.subset_span (Or.inl rfl), ?_, ?_, ?_⟩
    · exact continuousOn_iff_continuous_domRestrict.mpr
        (hfV_cont.congr fun u ↦ (hAV_eq u.1 u.2).symm)
    · intro u hu
      rw [hAV_eq u hu]
      exact ⟨hP_mem_K _, hP_mem_V _⟩
    · intro u hu
      rw [hAV_eq u hu, ← dist_eq_norm]
      exact hρ ⟨A u, hmaps_KA hu⟩
  choose V hVfin A_V heV hAV_cont hAV_maps hAV_close using hex
  by_contra! hall
  have hbad : ∀ n : ℕ,
      (∃ u ∈ coneAnnulus (K ∩ (V n : Set E)) r R, A_V n u = u) ∨
      (∃ u ∈ K ∩ (V n : Set E), ‖u‖ = r ∧ ∃ μ ∈ Set.Ioc (0 : ℝ) 1, μ • A_V n u = u) ∨
      (∃ u ∈ K ∩ (V n : Set E), ‖u‖ = R ∧ ∃ τ : ℝ, 0 ≤ τ ∧ u - A_V n u = τ • e) := by
    intro n
    by_contra! hgood
    obtain ⟨u, huKV, huR, τ, hτ0, hτeq⟩ :=
      hall (V n) (hVfin n) (A_V n) (heV n) (hAV_cont n) (hAV_maps n) hgood.1 hgood.2.1
    exact hgood.2.2 u huKV huR τ hτ0 hτeq
  have hfreq123 :
      (∃ᶠ n in atTop, ∃ u ∈ coneAnnulus (K ∩ (V n : Set E)) r R, A_V n u = u) ∨
      (∃ᶠ n in atTop, ∃ u ∈ K ∩ (V n : Set E), ‖u‖ = r ∧ ∃ μ ∈ Set.Ioc (0 : ℝ) 1, μ • A_V n u = u) ∨
      (∃ᶠ n in atTop, ∃ u ∈ K ∩ (V n : Set E), ‖u‖ = R ∧ ∃ τ : ℝ, 0 ≤ τ ∧ u - A_V n u = τ • e) := by
    rw [← frequently_or_distrib, ← frequently_or_distrib]
    exact Frequently.of_forall hbad
  rcases hfreq123 with hf1 | hf2 | hf3
  · obtain ⟨φ, hφ_mono, hφ⟩ := extraction_of_frequently_atTop hf1
    choose u hu_ann hu_fp using hφ
    have hu_KV_ball : ∀ k, u k ∈ coneTruncatedBall (K ∩ (V (φ k) : Set E)) R := fun k ↦
      ⟨(hu_ann k).1, (hu_ann k).2.2⟩
    have hu_KR : ∀ k, u k ∈ K_R := fun k ↦ ⟨(hu_ann k).1.1, (hu_ann k).2.2⟩
    obtain ⟨y, _, ψ, hψ_mono, hAy_lim⟩ :=
      hA_comp.tendsto_subseq fun k ↦ subset_closure (mem_image_of_mem A (hu_KR k))
    have hdiff_lim : Tendsto (fun k ↦ u (ψ k) - A (u (ψ k))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp
          (hφ_mono.comp hψ_mono).tendsto_atTop)
      calc ‖u (ψ k) - A (u (ψ k))‖
        _ = ‖A_V (φ (ψ k)) (u (ψ k)) - A (u (ψ k))‖ := by rw [hu_fp (ψ k)]
        _ ≤ 1 / ((φ (ψ k) : ℝ) + 1) := hAV_close (φ (ψ k)) (u (ψ k)) (hu_KV_ball (ψ k))
    have hu_lim : Tendsto (fun k ↦ u (ψ k)) atTop (𝓝 y) := by
      have hsum := hdiff_lim.add hAy_lim
      simpa using hsum
    have hy_ann : y ∈ coneAnnulus K r R :=
      (isClosed_coneAnnulus hK r R).mem_of_tendsto hu_lim
        (Eventually.of_forall fun k ↦ ⟨(hu_ann (ψ k)).1.1, (hu_ann (ψ k)).2⟩)
    have hAy_eq : A y = y := tendsto_nhds_unique
      ((hA_cont y (coneAnnulus_subset_coneTruncatedBall K r R hy_ann)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Eventually.of_forall fun k ↦ hu_KR (ψ k)⟩)) hAy_lim
    exact hno_fp y hy_ann hAy_eq
  · obtain ⟨φ, hφ_mono, hφ⟩ := extraction_of_frequently_atTop hf2
    choose u hu_KV hur μ hμ_ioc hμ_eq using hφ
    have hu_KV_ball : ∀ k, u k ∈ coneTruncatedBall (K ∩ (V (φ k) : Set E)) R := fun k ↦
      ⟨hu_KV k, (hur k).le.trans hrR.le⟩
    have hu_KR : ∀ k, u k ∈ K_R := fun k ↦ ⟨(hu_KV k).1, (hur k).le.trans hrR.le⟩
    have hμ_mem : ∀ k, μ k ∈ Set.Icc (r / (M_A + 1)) 1 := by
      intro k
      refine ⟨?_, (hμ_ioc k).2⟩
      have hAV_norm : ‖A_V (φ k) (u k)‖ ≤ M_A + 1 := by
        have h1 := hAV_close (φ k) (u k) (hu_KV_ball k)
        have h2 := hMA_bound (A (u k)) (subset_closure (mem_image_of_mem A (hu_KR k)))
        have h3 : 1 / ((φ k : ℝ) + 1) ≤ 1 :=
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (φ k)]) (by positivity)
        linarith [norm_le_insert' (A_V (φ k) (u k)) (A (u k))]
      have hr_le : r ≤ μ k * (M_A + 1) := by
        calc r = ‖u k‖ := (hur k).symm
          _ = ‖μ k • A_V (φ k) (u k)‖ := congrArg norm (hμ_eq k).symm
          _ = μ k * ‖A_V (φ k) (u k)‖ := by
              rw [norm_smul, Real.norm_of_nonneg (hμ_ioc k).1.le]
          _ ≤ μ k * (M_A + 1) := mul_le_mul_of_nonneg_left hAV_norm (hμ_ioc k).1.le
      exact (div_le_iff₀ (by linarith)).mpr hr_le
    obtain ⟨p, hp_mem, ψ, hψ_mono, hp_lim⟩ :=
      (hA_comp.prod isCompact_Icc).tendsto_subseq (x := fun k ↦ (A (u k), μ k)) fun k ↦
        ⟨subset_closure (mem_image_of_mem A (hu_KR k)), hμ_mem k⟩
    have hAy_lim : Tendsto (fun k ↦ A (u (ψ k))) atTop (𝓝 p.1) :=
      (continuous_fst.tendsto p).comp hp_lim
    have hμ_lim : Tendsto (fun k ↦ μ (ψ k)) atTop (𝓝 p.2) :=
      (continuous_snd.tendsto p).comp hp_lim
    have hAV_lim : Tendsto (fun k ↦ A_V (φ (ψ k)) (u (ψ k))) atTop (𝓝 p.1) := by
      have hdiff : Tendsto (fun k ↦ A_V (φ (ψ k)) (u (ψ k)) - A (u (ψ k))) atTop (𝓝 0) :=
        squeeze_zero_norm (fun k ↦ hAV_close (φ (ψ k)) (u (ψ k)) (hu_KV_ball (ψ k)))
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ_mono.comp hψ_mono).tendsto_atTop)
      simpa using hdiff.add hAy_lim
    have hu_lim : Tendsto (fun k ↦ u (ψ k)) atTop (𝓝 (p.2 • p.1)) :=
      (hμ_lim.smul hAV_lim).congr fun k ↦ hμ_eq (ψ k)
    let u₀ : E := p.2 • p.1
    have hu₀_K : u₀ ∈ K := hK.isClosed.mem_of_tendsto hu_lim
      (Eventually.of_forall fun k ↦ (hu_KV (ψ k)).1)
    have hu₀_r : ‖u₀‖ = r := tendsto_nhds_unique
      ((continuous_norm.tendsto u₀).comp hu_lim)
      (tendsto_const_nhds.congr fun k ↦ (hur (ψ k)).symm)
    have hu₀_KR : u₀ ∈ K_R := ⟨hu₀_K, hu₀_r.le.trans hrR.le⟩
    have hAu₀_eq : A u₀ = p.1 := tendsto_nhds_unique
      ((hA_cont u₀ hu₀_KR).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Eventually.of_forall fun k ↦ hu_KR (ψ k)⟩)) hAy_lim
    have hp2_pos : 0 < p.2 := lt_of_lt_of_le (div_pos hr (by linarith)) hp_mem.2.1
    exact hray_inner u₀ hu₀_K hu₀_r p.2 ⟨hp2_pos, hp_mem.2.2⟩ (by rw [hAu₀_eq])
  · obtain ⟨φ, hφ_mono, hφ⟩ := extraction_of_frequently_atTop hf3
    choose u hu_KV huR τ hτ0 hτ_eq using hφ
    have hu_KV_ball : ∀ k, u k ∈ coneTruncatedBall (K ∩ (V (φ k) : Set E)) R := fun k ↦
      ⟨hu_KV k, (huR k).le⟩
    have hu_KR : ∀ k, u k ∈ K_R := fun k ↦ ⟨(hu_KV k).1, (huR k).le⟩
    have hτ_mem : ∀ k, τ k ∈ Set.Icc (0 : ℝ) ((R + M_A + 1) / ‖e‖) := by
      intro k
      refine ⟨hτ0 k, ?_⟩
      have hAV_norm : ‖A_V (φ k) (u k)‖ ≤ M_A + 1 := by
        have h1 := hAV_close (φ k) (u k) (hu_KV_ball k)
        have h2 := hMA_bound (A (u k)) (subset_closure (mem_image_of_mem A (hu_KR k)))
        have h3 : 1 / ((φ k : ℝ) + 1) ≤ 1 :=
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (φ k)]) (by positivity)
        linarith [norm_le_insert' (A_V (φ k) (u k)) (A (u k))]
      have hτe_le : τ k * ‖e‖ ≤ R + M_A + 1 := by
        calc τ k * ‖e‖ = ‖τ k • e‖ := by rw [norm_smul, Real.norm_of_nonneg (hτ0 k)]
          _ = ‖u k - A_V (φ k) (u k)‖ := congrArg norm (hτ_eq k).symm
          _ ≤ ‖u k‖ + ‖A_V (φ k) (u k)‖ := norm_sub_le _ _
          _ ≤ R + (M_A + 1) := by linarith [huR k]
          _ = R + M_A + 1 := by ring
      exact (le_div_iff₀ (norm_pos_iff.mpr he0)).mpr hτe_le
    obtain ⟨p, hp_mem, ψ, hψ_mono, hp_lim⟩ :=
      (hA_comp.prod isCompact_Icc).tendsto_subseq (x := fun k ↦ (A (u k), τ k)) fun k ↦
        ⟨subset_closure (mem_image_of_mem A (hu_KR k)), hτ_mem k⟩
    have hAy_lim : Tendsto (fun k ↦ A (u (ψ k))) atTop (𝓝 p.1) :=
      (continuous_fst.tendsto p).comp hp_lim
    have hτ_lim : Tendsto (fun k ↦ τ (ψ k)) atTop (𝓝 p.2) :=
      (continuous_snd.tendsto p).comp hp_lim
    have hAV_lim : Tendsto (fun k ↦ A_V (φ (ψ k)) (u (ψ k))) atTop (𝓝 p.1) := by
      have hdiff : Tendsto (fun k ↦ A_V (φ (ψ k)) (u (ψ k)) - A (u (ψ k))) atTop (𝓝 0) :=
        squeeze_zero_norm (fun k ↦ hAV_close (φ (ψ k)) (u (ψ k)) (hu_KV_ball (ψ k)))
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ_mono.comp hψ_mono).tendsto_atTop)
      simpa using hdiff.add hAy_lim
    have hu_lim : Tendsto (fun k ↦ u (ψ k)) atTop (𝓝 (p.1 + p.2 • e)) :=
      (hAV_lim.add (hτ_lim.smul_const e)).congr fun k ↦ by
        rw [add_comm]
        exact (sub_eq_iff_eq_add.mp (hτ_eq (ψ k))).symm
    let u₀ : E := p.1 + p.2 • e
    have hu₀_K : u₀ ∈ K := hK.isClosed.mem_of_tendsto hu_lim
      (Eventually.of_forall fun k ↦ (hu_KV (ψ k)).1)
    have hu₀_R : ‖u₀‖ = R := tendsto_nhds_unique
      ((continuous_norm.tendsto u₀).comp hu_lim)
      (tendsto_const_nhds.congr fun k ↦ (huR (ψ k)).symm)
    have hAu₀_eq : A u₀ = p.1 := tendsto_nhds_unique
      ((hA_cont u₀ ⟨hu₀_K, hu₀_R.le⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Eventually.of_forall fun k ↦ hu_KR (ψ k)⟩)) hAy_lim
    exact homit_outer u₀ hu₀_K hu₀_R p.2 hp_mem.2.1 (by rw [hAu₀_eq]; simp [u₀])

private lemma finDim_no_omitted_expansion_counterexample
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : IsProperConvexCone K) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] {A_V : E → E} {e : E}
    (heK : e ∈ K) (he0 : e ≠ 0) (heV : e ∈ V)
    (hAV_cont : ContinuousOn A_V (coneTruncatedBall (K ∩ (V : Set E)) R))
    (hAV_maps : MapsTo A_V (coneTruncatedBall (K ∩ (V : Set E)) R) (K ∩ (V : Set E)))
    (hno_fp : ∀ u ∈ coneAnnulus (K ∩ (V : Set E)) r R, A_V u ≠ u)
    (hray_inner : ∀ u ∈ K ∩ (V : Set E), ‖u‖ = r → ∀ μ ∈ Set.Ioc (0 : ℝ) 1, μ • A_V u ≠ u)
    (homit_outer : ∀ u ∈ K ∩ (V : Set E), ‖u‖ = R → ∀ τ : ℝ, 0 ≤ τ → u - A_V u ≠ τ • e) :
    False := by
  have hKV : IsProperConvexCone (K ∩ (V : Set E)) := isProperConvexCone_inter_submodule hK V
  have hR0 : 0 ≤ R := (hr.trans hrR).le
  have : Nontrivial V := ⟨⟨⟨e, heV⟩, 0, fun h0 ↦ he0 (congrArg Subtype.val h0)⟩⟩
  have hd_pos : 0 < Module.finrank ℝ V := Module.finrank_pos
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
  let H := EuclideanSpace ℝ (Fin (m + 1))
  let L : V ≃L[ℝ] H :=
    ((Module.finBasis ℝ V).equivFun.trans
      (LinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) (finCongr hm))).toContinuousLinearEquiv.trans
      (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm.toContinuousLinearEquiv
  let e_H : H := L ⟨e, heV⟩
  have heH0 : e_H ≠ 0 := fun h0 ↦
    he0 (congrArg Subtype.val (L.injective (h0.trans (map_zero L).symm)))
  let K_H : Set H := L '' (V.subtype ⁻¹' (K ∩ (V : Set E)))
  have hKH_eq_pre : K_H = L.symm ⁻¹' (V.subtype ⁻¹' (K ∩ (V : Set E))) := by
    ext y
    simp only [K_H, mem_image, mem_preimage]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, L.symm_apply_apply]; exact hx,
      fun hy ↦ ⟨L.symm y, hy, L.apply_symm_apply y⟩⟩
  have hKH_closed : IsClosed K_H := by
    rw [hKH_eq_pre]
    exact (hKV.isClosed.preimage continuous_subtype_val).preimage L.symm.continuous
  have hKH_conv : Convex ℝ K_H := (hKV.convex.linear_preimage V.subtype).linear_image L.toLinearMap
  have hKH_zero : (0 : H) ∈ K_H := ⟨0, ⟨hK.zero_mem, V.zero_mem⟩, map_zero L⟩
  have hKH_smul : ∀ {c : ℝ}, 0 ≤ c → ∀ {y : H}, y ∈ K_H → c • y ∈ K_H := by
    rintro c hc y ⟨x, hx, rfl⟩
    exact ⟨c • x, ⟨hK.smul_mem hc hx.1, V.smul_mem c hx.2⟩, map_smul L c x⟩
  have hKH_add : ∀ {y₁ y₂ : H}, y₁ ∈ K_H → y₂ ∈ K_H → y₁ + y₂ ∈ K_H := by
    rintro y₁ y₂ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
    exact ⟨x₁ + x₂, ⟨hK.add_mem hx₁.1 hx₂.1, V.add_mem hx₁.2 hx₂.2⟩, map_add L x₁ x₂⟩
  have heH_K : e_H ∈ K_H := ⟨⟨e, heV⟩, ⟨heK, heV⟩, rfl⟩
  let ν : H → ℝ := fun y ↦ ‖(L.symm y : E)‖
  have hν_cont : Continuous ν :=
    continuous_norm.comp (continuous_subtype_val.comp L.symm.continuous)
  have hν_nonneg : ∀ y, 0 ≤ ν y := fun y ↦ norm_nonneg _
  have hν_eq_zero : ∀ y, ν y = 0 ↔ y = 0 := fun y ↦ by
    simp only [ν, norm_eq_zero, ZeroMemClass.coe_eq_zero, EmbeddingLike.map_eq_zero_iff]
  have hν_smul : ∀ (c : ℝ) (y : H), ν (c • y) = |c| * ν y := fun c y ↦ by
    simp only [ν, map_smul, Submodule.coe_smul, norm_smul, Real.norm_eq_abs]
  let π : H → H := hilbertProj ⟨0, hKH_zero⟩ hKH_closed hKH_conv
  have hπ_mem : ∀ y, π y ∈ K_H := hilbertProj_mem ⟨0, hKH_zero⟩ hKH_closed hKH_conv
  have hπ_eq : ∀ {y}, y ∈ K_H → π y = y := hilbertProj_eq_self ⟨0, hKH_zero⟩ hKH_closed hKH_conv
  have hπ_cont : Continuous π := continuous_hilbertProj ⟨0, hKH_zero⟩ hKH_closed hKH_conv
  let retV : H → V := fun y ↦
    ⟨TauCeti.radialRetraction R (L.symm (π y) : E), by
      rw [TauCeti.radialRetraction_def]
      exact V.smul_mem _ (L.symm (π y)).2⟩
  have hretV_cont : Continuous retV :=
    (((TauCeti.lipschitzWith_radialRetraction hR0).continuous).comp
      (continuous_subtype_val.comp (L.symm.continuous.comp hπ_cont))).subtype_mk _
  have hretV_mem : ∀ y, (retV y : E) ∈ coneTruncatedBall (K ∩ (V : Set E)) R := by
    intro y
    obtain ⟨x, hx, hxy⟩ := hπ_mem y
    have hL : L.symm (π y) = x := by rw [← hxy, L.symm_apply_apply]
    have hx_ret := radialRetraction_mem_coneTruncatedBall hKV hR0 (w := (x : E)) hx
    simpa only [retV, hL] using hx_ret
  let B : H → H := fun y ↦ L ⟨A_V (retV y), (hAV_maps (hretV_mem y)).2⟩
  have hB_cont : Continuous B := by
    have hcomp : ContinuousOn A_V (coneTruncatedBall (K ∩ (V : Set E)) R) := hAV_cont
    have hAV_comp_cont : Continuous (fun y ↦ A_V (retV y)) :=
      hcomp.comp_continuous (continuous_subtype_val.comp hretV_cont) hretV_mem
    exact L.continuous.comp (hAV_comp_cont.subtype_mk _)
  have hB_mem_KH : ∀ y, B y ∈ K_H := fun y ↦
    ⟨⟨A_V (retV y), (hAV_maps (hretV_mem y)).2⟩, hAV_maps (hretV_mem y), rfl⟩
  have hB_eq_of_mem : ∀ {y}, y ∈ K_H → ν y ≤ R →
      (L.symm (B y) : E) = A_V (L.symm y : E) := by
    intro y hy hyR
    have hπy : π y = y := hπ_eq hy
    have hret_eq : (retV y : E) = (L.symm y : E) := by
      simp only [retV, hπy]
      exact TauCeti.radialRetraction_of_norm_le hyR
    simp only [B, L.symm_apply_apply, hret_eq]
  let inv : H → H := fun y ↦ ((r * R) / (ν y) ^ 2) • y
  let F : H → H := fun y ↦
    if ν y ≤ r / 2 then
      -e_H
    else if ν y ≤ r then
      let t₁ := (ν y - r / 2) / (r / 2)
      let w₂ := (R / ν y) • y
      (1 - t₁) • (-e_H) + t₁ • (w₂ - B w₂)
    else if ν y ≤ R then
      inv y - B (inv y)
    else
      let t₂ := min 1 (ν y - R)
      let u := (r / ν y) • y
      u - (1 - t₂) • B u
  have hF_cont : Continuous F := by
    let S₁ : Set H := {y | ν y ≤ r / 2}
    let S₂ : Set H := {y | r / 2 ≤ ν y ∧ ν y ≤ r}
    let S₃ : Set H := {y | r ≤ ν y ∧ ν y ≤ R}
    let S₄ : Set H := {y | R ≤ ν y}
    have hS₁ : IsClosed S₁ := isClosed_le hν_cont continuous_const
    have hS₂ : IsClosed S₂ :=
      (isClosed_le continuous_const hν_cont).inter (isClosed_le hν_cont continuous_const)
    have hS₃ : IsClosed S₃ :=
      (isClosed_le continuous_const hν_cont).inter (isClosed_le hν_cont continuous_const)
    have hS₄ : IsClosed S₄ := isClosed_le continuous_const hν_cont
    have hF_S₁ : ContinuousOn F S₁ :=
      continuousOn_const.congr fun y hy ↦ ite_eq_left_iff.mpr fun h ↦ absurd hy h
    have hF_S₂ : ContinuousOn F S₂ := by
      have hw₂_cont : ContinuousOn (fun y ↦ (R / ν y) • y) S₂ :=
        (continuous_const.continuousOn.div hν_cont.continuousOn fun y hy ↦ by
          linarith [hy.1]).smul continuousOn_id
      have ht₁_cont : ContinuousOn (fun y ↦ (ν y - r / 2) / (r / 2)) S₂ :=
        ((hν_cont.sub continuous_const).div_const (r / 2)).continuousOn
      have hg₂ : ContinuousOn (fun y ↦
          (1 - (ν y - r / 2) / (r / 2)) • (-e_H) +
            ((ν y - r / 2) / (r / 2)) • ((R / ν y) • y - B ((R / ν y) • y))) S₂ :=
        ((continuousOn_const.sub ht₁_cont).smul continuousOn_const).add
          (ht₁_cont.smul (hw₂_cont.sub (hB_cont.comp_continuousOn hw₂_cont)))
      refine hg₂.congr fun y hy ↦ ?_
      rcases eq_or_lt_of_le hy.1 with hhalf | hgt
      · simp only [F, hhalf, sub_self, zero_div, sub_zero, one_smul, zero_smul, add_zero]
        exact ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h
      · simp only [F, ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge,
          ite_eq_left_iff.mpr fun h ↦ absurd hy.2 h]
    have hF_S₃ : ContinuousOn F S₃ := by
      have hinv_cont : ContinuousOn inv S₃ :=
        (continuous_const.continuousOn.div (hν_cont.pow 2).continuousOn fun y hy ↦
          pow_ne_zero 2 (by linarith [hy.1])).smul continuousOn_id
      have hg₃ : ContinuousOn (fun y ↦ inv y - B (inv y)) S₃ :=
        hinv_cont.sub (hB_cont.comp_continuousOn hinv_cont)
      refine hg₃.congr fun y hy ↦ ?_
      rcases eq_or_lt_of_le hy.1 with hr_eq | hr_gt
      · have hnot1 : ¬ ν y ≤ r / 2 := by linarith
        have hw₂_r : (R / r) • y = inv y := by
          simp only [inv, ← hr_eq]
          congr 1
          field_simp [hr.ne']
        simp only [F, ite_eq_right hnot1, ← hr_eq]
        rw [ite_eq_left le_rfl]
        have ht1 : (r - r / 2) / (r / 2) = 1 := by field_simp [hr.ne']; ring
        rw [ht1, sub_self, zero_smul, zero_add, one_smul, hw₂_r]
      · have hnot1 : ¬ ν y ≤ r / 2 := by linarith
        simp only [F, ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hr_gt.not_ge,
          ite_eq_left_iff.mpr fun h ↦ absurd hy.2 h]
    have hF_S₄ : ContinuousOn F S₄ := by
      have hu_cont : ContinuousOn (fun y ↦ (r / ν y) • y) S₄ :=
        (continuous_const.continuousOn.div hν_cont.continuousOn fun y (hy : R ≤ ν y) ↦ by
          linarith).smul continuousOn_id
      have ht₂_cont : ContinuousOn (fun y ↦ min 1 (ν y - R)) S₄ :=
        (continuous_const.min (hν_cont.sub continuous_const)).continuousOn
      have hg₄ : ContinuousOn (fun y ↦
          (r / ν y) • y - (1 - min 1 (ν y - R)) • B ((r / ν y) • y)) S₄ :=
        hu_cont.sub ((continuousOn_const.sub ht₂_cont).smul (hB_cont.comp_continuousOn hu_cont))
      refine hg₄.congr fun y (hy : R ≤ ν y) ↦ ?_
      rcases eq_or_lt_of_le hy with hR_eq | hR_gt
      · have hu_R : (r / R) • y = inv y := by
          simp only [inv, ← hR_eq]
          congr 1
          field_simp [(hr.trans hrR).ne']
        simp only [F, ← hR_eq]
        rw [ite_eq_right (by linarith), ite_eq_right (by linarith),
          ite_eq_left le_rfl, sub_self, min_eq_right zero_le_one, sub_zero, one_smul, hu_R]
      · have hnot1 : ¬ ν y ≤ r / 2 := by linarith
        have hnot2 : ¬ ν y ≤ r := by linarith
        simp only [F, ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot2,
          ite_eq_right_iff.mpr fun h ↦ absurd h hR_gt.not_ge]
    have huniv : (Set.univ : Set H) = S₁ ∪ (S₂ ∪ (S₃ ∪ S₄)) := by
      ext y
      simp only [S₁, S₂, S₃, S₄, mem_univ, mem_union, mem_ofPred_eq, true_iff]
      rcases le_total (ν y) (r / 2) with h1 | h1
      · exact Or.inl h1
      · rcases le_total (ν y) r with h2 | h2
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · rcases le_total (ν y) R with h3 | h3
          · exact Or.inr (Or.inr (Or.inl ⟨h2, h3⟩))
          · exact Or.inr (Or.inr (Or.inr h3))
    rw [← continuousOn_univ, huniv]
    exact hF_S₁.union_of_isClosed
      (hF_S₂.union_of_isClosed (hF_S₃.union_of_isClosed hF_S₄ hS₃ hS₄) hS₂ (hS₃.union hS₄))
      hS₁ (hS₂.union (hS₃.union hS₄))
  have hF_ne_zero : ∀ y : H, F y ≠ 0 := by
    intro y
    unfold F
    split_ifs with h1 h2 h3
    · exact neg_ne_zero.mpr heH0
    · intro h0
      have ht₁_pos : 0 < (ν y - r / 2) / (r / 2) :=
        div_pos (sub_pos.mpr (not_le.mp h1)) (half_pos hr)
      have ht₁_le : (ν y - r / 2) / (r / 2) ≤ 1 :=
        (div_le_one (half_pos hr)).mpr (by linarith)
      let t₁ := (ν y - r / 2) / (r / 2)
      let w₂ := (R / ν y) • y
      have hw₂_ν : ν w₂ = R := by
        rw [hν_smul, abs_of_pos (div_pos (hr.trans hrR) (by linarith [not_le.mp h1])),
          div_mul_cancel₀ R (by linarith [not_le.mp h1])]
      have hcomb : t₁ • (w₂ - B w₂) = (1 - t₁) • e_H := by
        have h' : t₁ • (w₂ - B w₂) + -((1 - t₁) • e_H) = 0 := by
          rw [← smul_neg, add_comm]
          exact h0
        exact sub_eq_zero.mp (by rwa [sub_eq_add_neg])
      let τ := (1 - t₁) / t₁
      have hτ0 : 0 ≤ τ := div_nonneg (sub_nonneg.mpr ht₁_le) ht₁_pos.le
      have hw₂_sub : w₂ - B w₂ = τ • e_H := by
        calc w₂ - B w₂ = (t₁⁻¹ * t₁) • (w₂ - B w₂) := by
              rw [inv_mul_cancel₀ ht₁_pos.ne', one_smul]
          _ = t₁⁻¹ • (t₁ • (w₂ - B w₂)) := mul_smul _ _ _
          _ = t₁⁻¹ • ((1 - t₁) • e_H) := by rw [hcomb]
          _ = (t₁⁻¹ * (1 - t₁)) • e_H := smul_smul _ _ _
          _ = τ • e_H := by simp only [τ, div_eq_inv_mul]
      have hw₂_KH : w₂ ∈ K_H := by
        have hadd : w₂ = B w₂ + τ • e_H := by
          rw [add_comm]
          exact sub_eq_iff_eq_add.mp hw₂_sub
        rw [hadd]
        exact hKH_add (hB_mem_KH w₂) (hKH_smul hτ0 heH_K)
      have hw₂_KV : (L.symm w₂ : E) ∈ K ∩ (V : Set E) := by
        obtain ⟨x, hx, hxy⟩ := hw₂_KH
        have hL : L.symm w₂ = x := by rw [← hxy, L.symm_apply_apply]
        rwa [hL]
      have hEqE : (L.symm w₂ : E) - A_V (L.symm w₂ : E) = τ • e := by
        have h1' := congrArg (fun z : H ↦ (L.symm z : E)) hw₂_sub
        simp only [map_sub, map_smul, Submodule.coe_sub, Submodule.coe_smul,
          hB_eq_of_mem hw₂_KH hw₂_ν.le] at h1'
        simpa only [e_H, L.symm_apply_apply] using h1'
      exact homit_outer (L.symm w₂ : E) hw₂_KV hw₂_ν τ hτ0 hEqE
    · intro h0
      have hinv_eq : inv y = B (inv y) := sub_eq_zero.mp h0
      have hinv_KH : inv y ∈ K_H := hinv_eq ▸ hB_mem_KH (inv y)
      have hinv_KV : (L.symm (inv y) : E) ∈ K ∩ (V : Set E) := by
        obtain ⟨x, hx, hxy⟩ := hinv_KH
        have hL : L.symm (inv y) = x := by rw [← hxy, L.symm_apply_apply]
        rwa [hL]
      have hνy_pos : 0 < ν y := by linarith [not_le.mp h2]
      have hinv_ν : ν (inv y) = (r * R) / ν y := by
        rw [hν_smul, abs_of_pos (div_pos (mul_pos hr (hr.trans hrR)) (sq_pos_of_pos hνy_pos))]
        field_simp [hνy_pos.ne']
      have hinv_r : r ≤ ν (inv y) := by
        rw [hinv_ν]
        exact (le_div_iff₀ hνy_pos).mpr (mul_le_mul_of_nonneg_left h3 hr.le)
      have hinv_R : ν (inv y) ≤ R := by
        rw [hinv_ν]
        have hr_lt_ν : r < ν y := not_le.mp h2
        exact (div_le_iff₀ hνy_pos).mpr (by nlinarith [hr.trans hrR])
      have hEqE : A_V (L.symm (inv y) : E) = (L.symm (inv y) : E) := by
        rw [← hB_eq_of_mem hinv_KH hinv_R, ← hinv_eq]
      exact hno_fp (L.symm (inv y) : E) ⟨hinv_KV, hinv_r, hinv_R⟩ hEqE
    · intro h0
      let t₂ := min 1 (ν y - R)
      let u := (r / ν y) • y
      have hν_pos : 0 < ν y := by linarith [not_le.mp h3]
      have hu_ν : ν u = r := by
        rw [hν_smul, abs_of_pos (div_pos hr hν_pos), div_mul_cancel₀ r hν_pos.ne']
      have hu_ne : u ≠ 0 := fun hu0 ↦ by
        rw [hu0, (hν_eq_zero 0).mpr rfl] at hu_ν
        exact hr.ne hu_ν
      have hu_eq : u = (1 - t₂) • B u := sub_eq_zero.mp h0
      have ht₂_le1 : t₂ ≤ 1 := min_le_left 1 _
      have ht₂_lt1 : t₂ < 1 := by
        rcases eq_or_lt_of_le ht₂_le1 with heq | hlt
        · exfalso
          rw [heq, sub_self, zero_smul] at hu_eq
          exact hu_ne hu_eq
        · exact hlt
      have hμ_pos : 0 < 1 - t₂ := sub_pos.mpr ht₂_lt1
      have hμ_le1 : 1 - t₂ ≤ 1 := by
        have ht₂0 : 0 ≤ t₂ := le_min zero_le_one (sub_nonneg.mpr (not_le.mp h3).le)
        linarith
      have hu_KH : u ∈ K_H := hu_eq ▸ hKH_smul hμ_pos.le (hB_mem_KH u)
      have hu_KV : (L.symm u : E) ∈ K ∩ (V : Set E) := by
        obtain ⟨x, hx, hxy⟩ := hu_KH
        have hL : L.symm u = x := by rw [← hxy, L.symm_apply_apply]
        rwa [hL]
      have hEqE : (1 - t₂) • A_V (L.symm u : E) = (L.symm u : E) := by
        rw [← hB_eq_of_mem hu_KH (hu_ν.le.trans hrR.le)]
        have h1' := congrArg (fun z : H ↦ (L.symm z : E)) hu_eq
        simpa only [map_smul, Submodule.coe_smul] using h1'.symm
      exact hray_inner (L.symm u : E) hu_KV hu_ν (1 - t₂) ⟨hμ_pos, hμ_le1⟩ hEqE
  obtain ⟨c_min, hc_min_pos, hc_min_bound⟩ :=
    (isCompact_sphere (0 : H) 1).exists_isMinOn (NormedSpace.sphere_nonempty.mpr zero_le_one)
      hν_cont.continuousOn
  have hc_min_ne : c_min ≠ 0 := fun h0 ↦ by
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hc_min_pos
    exact zero_ne_one hc_min_pos
  have hc_min_gt : 0 < ν c_min :=
    lt_of_le_of_ne (hν_nonneg c_min) (Ne.symm ((hν_eq_zero c_min).not.mpr hc_min_ne))
  have hν_lower : ∀ z : H, ν c_min * ‖z‖ ≤ ν z := by
    intro z
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [ν]
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hz_sph : (1 / ‖z‖) • z ∈ sphere (0 : H) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hz_pos.ne']
      have hle : ν c_min ≤ ν ((1 / ‖z‖) • z) := hc_min_bound hz_sph
      rw [hν_smul, abs_of_pos (by positivity), one_div, inv_mul_eq_div,
        le_div_iff₀ hz_pos] at hle
      exact hle
  let h_scale : H → H := fun z ↦ if z = 0 then 0 else ((R + 1) * ‖z‖ / ν z) • z
  have hh_cont : Continuous h_scale := by
    rw [continuous_iff_continuousAt]
    intro z
    rcases eq_or_ne z 0 with rfl | hz0
    · have hh0 : h_scale 0 = 0 := by simp [h_scale]
      rw [ContinuousAt, hh0, tendsto_zero_iff_norm_tendsto_zero]
      have hlim : Tendsto (fun w : H ↦ ((R + 1) / ν c_min) * ‖w‖) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul (continuous_norm.tendsto (0 : H)))
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun w ↦ ?_) hlim
      simp only [h_scale]
      split_ifs with hw0
      · simp [hw0]
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        have hνw_pos : 0 < ν w := lt_of_lt_of_le (mul_pos hc_min_gt hw_pos) (hν_lower w)
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have hdiv_le : ‖w‖ / ν w ≤ 1 / ν c_min := by
          rw [div_le_div_iff₀ hνw_pos hc_min_gt]
          nlinarith [hν_lower w]
        calc ((R + 1) * ‖w‖ / ν w) * ‖w‖
          _ = ((R + 1) * (‖w‖ / ν w)) * ‖w‖ := by ring
          _ ≤ ((R + 1) * (1 / ν c_min)) * ‖w‖ := by gcongr
          _ = ((R + 1) / ν c_min) * ‖w‖ := by ring
    · have hev : h_scale =ᶠ[𝓝 z] fun w ↦ ((R + 1) * ‖w‖ / ν w) • w :=
        Eventually.mono (isOpen_ne.mem_nhds hz0) fun w hw ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h hw
      refine ContinuousAt.congr ?_ hev.symm
      have hνz0 : ν z ≠ 0 := fun h0 ↦ hz0 ((hν_eq_zero z).mp h0)
      exact (((continuous_const.mul continuous_norm).continuousAt.div
        hν_cont.continuousAt hνz0).smul continuousAt_id)
  let ρ : C(closedBall (0 : H) 1, sphere (0 : H) 1) :=
    { toFun := fun z ↦ ⟨(1 / ‖F (h_scale z)‖) • F (h_scale z), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (hF_ne_zero (h_scale z)))]⟩
      continuous_toFun := by
        have hcomp : Continuous (fun z : closedBall (0 : H) 1 ↦ F (h_scale z)) :=
          hF_cont.comp (hh_cont.comp continuous_subtype_val)
        refine ((continuous_const.div hcomp.norm fun z ↦
          norm_ne_zero_iff.mpr (hF_ne_zero _)).smul hcomp).subtype_mk _ }
  let eD : TopCat.disk.{0} (m + 1) ≃ₜ closedBall (0 : H) 1 := Homeomorph.ulift
  let eS : TopCat.diskBoundary.{0} (m + 1) ≃ₜ sphere (0 : H) 1 := Homeomorph.ulift
  let retr : C(TopCat.disk.{0} (m + 1), TopCat.diskBoundary.{0} (m + 1)) :=
    (eS.symm : C(sphere (0 : H) 1, TopCat.diskBoundary.{0} (m + 1))).comp (ρ.comp eD)
  refine (TauCeti.noRetraction_diskBoundary (m + 1)).false
    ⟨TopCat.diskBoundaryInclusion (m + 1), TopCat.ofHom retr, ?_⟩
  ext s
  change eS.symm (ρ (eD (TopCat.diskBoundaryInclusion (m + 1) s))) = s
  rw [eS.symm_apply_eq]
  have hs_eq : (eD (TopCat.diskBoundaryInclusion (m + 1) s) : H) = eS s := rfl
  have hs_norm : ‖(eS s : H)‖ = 1 := mem_sphere_zero_iff_norm.mp (eS s).2
  have hs0 : (eS s : H) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hs_norm; exact zero_ne_one hs_norm
  have hνs_pos : 0 < ν (eS s : H) :=
    lt_of_lt_of_le (by rw [hs_norm, mul_one]; exact hc_min_gt) (hν_lower _)
  have hh_s : h_scale (eS s : H) = ((R + 1) / ν (eS s : H)) • (eS s : H) := by
    simp only [h_scale, ite_eq_right_iff.mpr fun h ↦ absurd h hs0, hs_norm, mul_one]
  have hν_hs : ν (h_scale (eS s : H)) = R + 1 := by
    rw [hh_s, hν_smul, abs_of_pos (div_pos (by linarith) hνs_pos),
      div_mul_cancel₀ _ hνs_pos.ne']
  have hF_hs : F (h_scale (eS s : H)) = (r / ν (eS s : H)) • (eS s : H) := by
    dsimp only [F]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
      hν_hs, add_sub_cancel_left, min_self, sub_self,
      zero_smul, sub_zero, hh_s, smul_smul]
    congr 1
    field_simp [(by linarith : R + 1 ≠ 0)]
  apply Subtype.ext
  change (1 / ‖F (h_scale (eD (TopCat.diskBoundaryInclusion (m + 1) s)))‖) •
    F (h_scale (eD (TopCat.diskBoundaryInclusion (m + 1) s))) = (eS s : H)
  rw [hs_eq, hF_hs, norm_smul,
    Real.norm_of_nonneg (div_nonneg hr.le hνs_pos.le), hs_norm,
    mul_one, smul_smul, one_div_mul_cancel (div_pos hr hνs_pos).ne', one_smul]

/-- **Guo--Lakshmikantham annular cone expansion fixed-point theorem**: let $K \subseteq E$ be a
proper closed convex cone in a real normed space $E$, let $0 < r < R$, let
$e \in K \setminus \{0\}$, and let $A : E \to E$ be continuous on $K_R$ with
$A(K_R) \subseteq K$ and $\overline{A(K_R)}$ compact. If
1. $\mu A u \neq u$ for all $u \in K$ with $\|u\| = r$ and all $\mu \in (0, 1]$, and
2. $u - A u \neq \tau e$ for all $u \in K$ with $\|u\| = R$ and all $\tau \ge 0$,

then $A$ has a nonzero fixed point $u \in K_{r, R}$. -/
theorem exists_fixedPoint_coneAnnulus_of_smul_ne_and_sub_ne_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : IsProperConvexCone K) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {A : E → E} (hA_cont : ContinuousOn A (coneTruncatedBall K R))
    (hA_maps : MapsTo A (coneTruncatedBall K R) K)
    (hA_comp : IsCompact (closure (A '' coneTruncatedBall K R)))
    {e : E} (heK : e ∈ K) (he0 : e ≠ 0)
    (hray_inner : ∀ u ∈ K, ‖u‖ = r → ∀ μ ∈ Set.Ioc (0 : ℝ) 1, μ • A u ≠ u)
    (homit_outer : ∀ u ∈ K, ‖u‖ = R → ∀ τ : ℝ, 0 ≤ τ → u - A u ≠ τ • e) :
    ∃ u ∈ coneAnnulus K r R, A u = u ∧ u ≠ 0 := by
  by_contra! hno_fp
  have hno_fp' : ∀ u ∈ coneAnnulus K r R, A u ≠ u := fun u hu hAu ↦
    ne_zero_of_mem_coneAnnulus hr hu (hno_fp u hu hAu)
  obtain ⟨V, hVfin, A_V, heV, hAV_cont, hAV_maps, hAV_nofp, hAV_inner, hAV_outer⟩ :=
    exists_finDim_omitted_expansion_counterexample hK hr hrR hA_cont hA_maps hA_comp
      he0 hray_inner homit_outer hno_fp'
  exact finDim_no_omitted_expansion_counterexample hK hr hrR V heK he0 heV
    hAV_cont hAV_maps hAV_nofp hAV_inner hAV_outer

/-- Strict open-annulus corollary of
`exists_fixedPoint_coneAnnulus_of_smul_ne_and_sub_ne_smul`: under the same hypotheses, the fixed
point $u \in K$ satisfies the strict shell inequalities $r < \|u\| < R$. -/
theorem exists_strict_fixedPoint_coneAnnulus_of_smul_ne_and_sub_ne_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : IsProperConvexCone K) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {A : E → E} (hA_cont : ContinuousOn A (coneTruncatedBall K R))
    (hA_maps : MapsTo A (coneTruncatedBall K R) K)
    (hA_comp : IsCompact (closure (A '' coneTruncatedBall K R)))
    {e : E} (heK : e ∈ K) (he0 : e ≠ 0)
    (hray_inner : ∀ u ∈ K, ‖u‖ = r → ∀ μ ∈ Set.Ioc (0 : ℝ) 1, μ • A u ≠ u)
    (homit_outer : ∀ u ∈ K, ‖u‖ = R → ∀ τ : ℝ, 0 ≤ τ → u - A u ≠ τ • e) :
    ∃ u ∈ K, r < ‖u‖ ∧ ‖u‖ < R ∧ A u = u := by
  obtain ⟨u, hu_ann, hAu, -⟩ := exists_fixedPoint_coneAnnulus_of_smul_ne_and_sub_ne_smul
    hK hr hrR hA_cont hA_maps hA_comp heK he0 hray_inner homit_outer
  have hur_ne : ‖u‖ ≠ r := fun hur ↦
    hray_inner u hu_ann.1 hur 1 ⟨zero_lt_one, le_rfl⟩ (by rw [one_smul, hAu])
  have huR_ne : ‖u‖ ≠ R := fun huR ↦
    homit_outer u hu_ann.1 huR 0 le_rfl (by rw [hAu, sub_self, zero_smul])
  exact ⟨u, hu_ann.1, lt_of_le_of_ne hu_ann.2.1 hur_ne.symm,
    lt_of_le_of_ne hu_ann.2.2 huR_ne, hAu⟩

end GuoLakshmikanthamExpansion

section WitnessesAndSharpness

/-- Positive one-dimensional non-vacuity witness for the Guo--Lakshmikantham cone compression
theorem on $K = [0, \infty) \subseteq \mathbb{R}$ with $r = 1$, $R = 3$, $e = 1$, and
$A(x) = 2$. -/
theorem exists_fixedPoint_coneAnnulus_Ici_compression_witness :
    ∃ u ∈ coneAnnulus (Set.Ici (0 : ℝ)) 1 3, (fun _ : ℝ ↦ (2 : ℝ)) u = u ∧ u ≠ 0 := by
  refine exists_fixedPoint_coneAnnulus_of_sub_ne_smul_and_smul_ne
    isProperConvexCone_Ici zero_lt_one (by norm_num : (1 : ℝ) < 3)
    continuousOn_const (fun _ _ ↦ by norm_num) ?_
    (e := (1 : ℝ)) (by norm_num) one_ne_zero ?_ ?_
  · exact isCompact_singleton.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.image_subset_iff.mpr fun _ _ ↦ rfl) isClosed_singleton)
  · intro u hu hur τ hτ heq
    rw [Real.norm_eq_abs, abs_of_nonneg hu] at hur
    simp only [hur, smul_eq_mul, mul_one] at heq
    linarith
  · intro u hu huR μ hμ heq
    rw [Real.norm_eq_abs, abs_of_nonneg hu] at huR
    simp only [huR, smul_eq_mul] at heq
    linarith [hμ.2]

/-- Positive one-dimensional non-vacuity witness for the Guo--Lakshmikantham cone expansion
theorem on $K = [0, \infty) \subseteq \mathbb{R}$ with $r = 1$, $R = 3$, $e = 1$, and
$A(x) = x^2 / 2$. -/
theorem exists_fixedPoint_coneAnnulus_Ici_expansion_witness :
    ∃ u ∈ coneAnnulus (Set.Ici (0 : ℝ)) 1 3, (fun x : ℝ ↦ x ^ 2 / 2) u = u ∧ u ≠ 0 := by
  have hA_cont : Continuous (fun x : ℝ ↦ x ^ 2 / 2) := (continuous_pow 2).div_const 2
  refine exists_fixedPoint_coneAnnulus_of_smul_ne_and_sub_ne_smul
    isProperConvexCone_Ici zero_lt_one (by norm_num : (1 : ℝ) < 3)
    hA_cont.continuousOn (fun _ _ ↦ Set.mem_Ici.mpr (by positivity)) ?_
    (e := (1 : ℝ)) (by norm_num) one_ne_zero ?_ ?_
  · exact ((isCompact_Icc (a := (-3 : ℝ)) (b := 3)).image hA_cont).of_isClosed_subset
      isClosed_closure (closure_minimal (Set.image_subset_iff.mpr fun x hx ↦
        ⟨x, abs_le.mp (Real.norm_eq_abs x ▸ hx.2), rfl⟩)
      ((isCompact_Icc (a := (-3 : ℝ)) (b := 3)).image hA_cont).isClosed)
  · intro u hu hur μ hμ heq
    rw [Real.norm_eq_abs, abs_of_nonneg hu] at hur
    simp only [hur, smul_eq_mul] at heq
    linarith [hμ.2]
  · intro u hu huR τ hτ heq
    rw [Real.norm_eq_abs, abs_of_nonneg hu] at huR
    simp only [huR, smul_eq_mul, mul_one] at heq
    linarith

/-- Sharpness counterexample showing that the hypothesis $e \neq 0$ cannot be omitted from either
Guo--Lakshmikantham theorem: on $K = [0, \infty) \subseteq \mathbb{R}$ with $r = 1$, $R = 2$,
$e = 0$, and $A(x) = 0$, every other hypothesis of both theorems holds, yet $A$ has no nonzero
fixed point in $K_{1, 2}$. -/
theorem not_exists_fixedPoint_coneAnnulus_of_e_eq_zero :
    (∀ u ∈ Set.Ici (0 : ℝ), ‖u‖ = 1 → ∀ τ : ℝ, 0 ≤ τ → u - (fun _ : ℝ ↦ (0 : ℝ)) u ≠ τ • (0 : ℝ)) ∧
    (∀ u ∈ Set.Ici (0 : ℝ), ‖u‖ = 2 → ∀ μ ∈ Set.Ioc (0 : ℝ) 1, μ • (fun _ : ℝ ↦ (0 : ℝ)) u ≠ u) ∧
    (∀ u ∈ Set.Ici (0 : ℝ), ‖u‖ = 1 → ∀ μ ∈ Set.Ioc (0 : ℝ) 1, μ • (fun _ : ℝ ↦ (0 : ℝ)) u ≠ u) ∧
    (∀ u ∈ Set.Ici (0 : ℝ), ‖u‖ = 2 → ∀ τ : ℝ, 0 ≤ τ → u - (fun _ : ℝ ↦ (0 : ℝ)) u ≠ τ • (0 : ℝ)) ∧
    ¬ ∃ u ∈ coneAnnulus (Set.Ici (0 : ℝ)) 1 2, (fun _ : ℝ ↦ (0 : ℝ)) u = u ∧ u ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u _ hur _ _ heq
    simp only [sub_zero, smul_zero] at heq
    rw [heq, norm_zero] at hur
    exact zero_ne_one hur
  · intro u _ huR _ _ heq
    simp only [smul_zero] at heq
    rw [← heq, norm_zero] at huR
    norm_num at huR
  · intro u _ hur _ _ heq
    simp only [smul_zero] at heq
    rw [← heq, norm_zero] at hur
    exact zero_ne_one hur
  · intro u _ huR _ _ heq
    simp only [sub_zero, smul_zero] at heq
    rw [heq, norm_zero] at huR
    norm_num at huR
  · rintro ⟨u, -, hAu, hu0⟩
    exact hu0 hAu.symm

end WitnessesAndSharpness

end IsProperConvexCone
