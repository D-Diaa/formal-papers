module

public import PaperLib.Analysis.Variational.Constrained.Transport
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Topology.Dimension.OpenNullhomotopy
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Open Neighborhoods and Local Second-Order Deformation on $S_\mu$

Open $\nu$-neighborhood helpers in pseudometric spaces and the Fang--Ghoussoub single-patch
parametric second-order deformation theorem (following Fang--Ghoussoub 1994 and
Borthwick--Chang--Jeanjean--Soave 2024) on the Hilbert constraint manifold
$S_\mu = \{u \in E \mid \|\iota u\|_H^2 = \mu\}$ induced by $\iota : E \to_L H$:

1. **Open $\nu$-neighborhoods (`ConstrainedVariational.openNbhd`)**:
   $N_\nu(K) = \bigcup_{y \in K} B(y, \nu)$ in any pseudometric space (avoiding the empty-set
   default of `Metric.infDist`), together with membership, emptiness, monotonicity, openness,
   `Metric.infDist` agreement on nonempty subsets, and closed-neighborhood separation from a
   disjoint closed set (`ConstrainedVariational.exists_radius_closure_openNbhd_disjoint`).
2. **Local parametric second-order deformation
   (`ConstrainedVariational.exists_local_secondOrderDeformation`)**:
   given a compact set $K_1 \subseteq D \subseteq \mathbb{R}^n$ mapped by a continuous map
   $f : D \to S_\mu$ into $B(u_0, \delta_3 / 2)$ where $D^2\phi(u_0)$ is uniformly
   $\beta$-negative definite on an $(n + 1)$-dimensional tangent subspace $W \le T_{u_0} S_\mu$,
   open-in-closed Euclidean sphere nullhomotopy yields a continuous descent direction field on
   transported tangent subspaces $T_{f(x)} W$, and radial geodesic exponentiation scaled by a
   distance cutoff gives a homotopy $\eta : [0, t_{\max}] \times D \to S_\mu$ fixing $t = 0$ and
   $D \setminus N_\nu(K_1)$, non-increasing $\phi$, achieving quadratic descent
   $\phi(\eta(t, x)) < \phi(f(x)) - (\beta / 24) t^2$ on $K_1$, and satisfying
   $\|\eta(t, x) - f(x)\| \le 3 t$.

## Main declarations

- `ConstrainedVariational.openNbhd`, `ConstrainedVariational.openNbhd_def`,
  `ConstrainedVariational.mem_openNbhd_iff`, `ConstrainedVariational.openNbhd_empty`,
  `ConstrainedVariational.openNbhd_mono`, `ConstrainedVariational.subset_openNbhd`,
  `ConstrainedVariational.isOpen_openNbhd`,
  `ConstrainedVariational.openNbhd_eq_setOf_infDist_lt`,
  `ConstrainedVariational.exists_radius_closure_openNbhd_disjoint`.
- `ConstrainedVariational.exists_local_secondOrderDeformation`.
-/

public section

open Filter Function Metric Set Topology
open scoped InnerProductSpace Topology
open PaperLib.ConstrainedVariational

namespace ConstrainedVariational

/-! ### Open neighborhoods in pseudometric spaces -/

section OpenNeighborhood

/-- The open $\nu$-neighborhood $N_\nu(K) = \bigcup_{y \in K} B(y, \nu)$ of a subset $K$ in a
pseudometric space, avoiding the empty-set default of `Metric.infDist`. -/
def openNbhd {X : Type*} [PseudoMetricSpace X] (K : Set X) (ν : ℝ) : Set X :=
  ⋃ y ∈ K, Metric.ball y ν

/-- Definitional equality expanding `ConstrainedVariational.openNbhd`. -/
theorem openNbhd_def {X : Type*} [PseudoMetricSpace X] (K : Set X) (ν : ℝ) :
    openNbhd K ν = ⋃ y ∈ K, Metric.ball y ν := by rfl

/-- Membership characterization for `ConstrainedVariational.openNbhd`. -/
@[simp, grind =]
theorem mem_openNbhd_iff {X : Type*} [PseudoMetricSpace X] {K : Set X} {ν : ℝ} {x : X} :
    x ∈ openNbhd K ν ↔ ∃ y ∈ K, dist x y < ν := by
  simp [openNbhd_def, Metric.mem_ball]

/-- The open $\nu$-neighborhood of the empty set is empty. -/
@[simp]
theorem openNbhd_empty {X : Type*} [PseudoMetricSpace X] (ν : ℝ) :
    openNbhd (∅ : Set X) ν = ∅ := by
  ext x; simp

/-- Monotonicity of `ConstrainedVariational.openNbhd` in both the set and the radius. -/
theorem openNbhd_mono {X : Type*} [PseudoMetricSpace X] {K₁ K₂ : Set X} {ν₁ ν₂ : ℝ}
    (hK : K₁ ⊆ K₂) (hν : ν₁ ≤ ν₂) :
    openNbhd K₁ ν₁ ⊆ openNbhd K₂ ν₂ := fun _ hx ↦ by
  obtain ⟨y, hyK, hyd⟩ := mem_openNbhd_iff.mp hx
  exact mem_openNbhd_iff.mpr ⟨y, hK hyK, hyd.trans_le hν⟩

/-- Any subset $K$ is contained in its open $\nu$-neighborhood $N_\nu(K)$ when $\nu > 0$. -/
theorem subset_openNbhd {X : Type*} [PseudoMetricSpace X] {K : Set X} {ν : ℝ} (hν : 0 < ν) :
    K ⊆ openNbhd K ν := fun x hx ↦
  mem_openNbhd_iff.mpr ⟨x, hx, by simpa using hν⟩

/-- The open $\nu$-neighborhood `ConstrainedVariational.openNbhd K ν` is an open set. -/
theorem isOpen_openNbhd {X : Type*} [PseudoMetricSpace X] (K : Set X) (ν : ℝ) :
    IsOpen (openNbhd K ν) :=
  isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball

/-- For a nonempty set $K$, `ConstrainedVariational.openNbhd K ν` agrees with
$\{x \mid \mathrm{dist}(x, K) < \nu\}$. -/
theorem openNbhd_eq_setOf_infDist_lt {X : Type*} [PseudoMetricSpace X] {K : Set X}
    (hK : K.Nonempty) (ν : ℝ) :
    openNbhd K ν = {x | Metric.infDist x K < ν} := by
  ext x
  rw [mem_openNbhd_iff, Set.mem_ofPred_eq, Metric.infDist_lt_iff hK]

/-- In a pseudometric space, any nonempty compact set $K$ disjoint from a closed set $F$ admits
a radius $\nu_0 > 0$ such that $\overline{N_{\nu_0}(K)}$ is disjoint from $F$. -/
theorem exists_radius_closure_openNbhd_disjoint {X : Type*} [PseudoMetricSpace X]
    {K F : Set X} (hK_ne : K.Nonempty) (hK : IsCompact K) (hF : IsClosed F)
    (hdisj : Disjoint K F) :
    ∃ ν₀ > 0, ∀ x ∈ closure (openNbhd K ν₀), x ∉ F := by
  by_cases hF_empty : F = ∅
  · refine ⟨1, zero_lt_one, fun x _ hxF ↦ ?_⟩
    simp [hF_empty] at hxF
  · have hF_ne : F.Nonempty := Set.nonempty_iff_ne_empty.mpr hF_empty
    obtain ⟨y₀, hy₀K, hy₀_min⟩ :=
      hK.exists_isMinOn hK_ne (Metric.continuous_infDist_pt F).continuousOn
    have hy₀_notF : y₀ ∉ F := Set.disjoint_left.mp hdisj hy₀K
    have hd_pos : 0 < Metric.infDist y₀ F :=
      (hF.notMem_iff_infDist_pos hF_ne).mp hy₀_notF
    refine ⟨Metric.infDist y₀ F / 2, half_pos hd_pos, fun x hx_cl hxF ↦ ?_⟩
    have hsub : openNbhd K (Metric.infDist y₀ F / 2) ⊆
        {z | Metric.infDist z K ≤ Metric.infDist y₀ F / 2} := fun z hz ↦ by
      obtain ⟨y, hyK, hzy⟩ := mem_openNbhd_iff.mp hz
      exact (Metric.infDist_le_dist_of_mem hyK).trans hzy.le
    have hclosed : IsClosed {z | Metric.infDist z K ≤ Metric.infDist y₀ F / 2} :=
      isClosed_le (Metric.continuous_infDist_pt K) continuous_const
    have hx_dist : Metric.infDist x K ≤ Metric.infDist y₀ F / 2 :=
      closure_minimal hsub hclosed hx_cl
    obtain ⟨y, hyK, hyx⟩ := hK.exists_infDist_eq_dist hK_ne x
    have hy_le : Metric.infDist y F ≤ dist y x := Metric.infDist_le_dist_of_mem hxF
    have hmin : Metric.infDist y₀ F ≤ Metric.infDist y F := hy₀_min hyK
    rw [dist_comm] at hy_le
    linarith

end OpenNeighborhood

/-! ### Local parametric second-order deformation -/

section LocalSecondOrderDeformation

private lemma norm_sum_smul_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} {w : Fin m → E} (hw : Orthonormal ℝ w)
    (v : EuclideanSpace ℝ (Fin m)) :
    ‖∑ i : Fin m, v i • w i‖ = ‖v‖ := by
  have hsq : ‖∑ i : Fin m, v i • w i‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    simp_rw [inner_smul_left, inner_smul_right, Real.norm_eq_abs, sq_abs]
    have hinner : ∀ j : Fin m, ⟪w i, w j⟫_ℝ = if i = j then 1 else 0 := by
      intro j
      by_cases hij : i = j
      · subst hij; simp [hw.1 i]
      · simp [hij, hw.2 hij]
    simp [hinner, sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma exists_continuousOn_descentDir {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsClosed C) (hC_ne : C.Nonempty)
    {U : C → EuclideanSpace ℝ (Fin (n + 1))} (hU : Continuous U)
    {β t_max : ℝ} (hβ : 0 < β) :
    ∃ V : ℝ × C → EuclideanSpace ℝ (Fin (n + 1)),
      ContinuousOn V (Set.Icc 0 t_max ×ˢ Set.univ) ∧
      (∀ x : C, V (0, x) = 0) ∧
      (∀ s ∈ Set.Icc 0 t_max, ∀ x : C, ‖V (s, x)‖ = s) ∧
      (∀ s ∈ Set.Ioo 0 t_max, ∀ x : C, ⟪U x, V (s, x)⟫_ℝ < (β / 24) * s ^ 2) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨x₀, hx₀⟩ := hC_ne
    let x₀C : C := ⟨x₀, hx₀⟩
    have hsub : ∀ x : C, x = x₀C := fun x ↦ Subtype.ext (Subsingleton.elim x.1 x₀)
    let w₀ : EuclideanSpace ℝ (Fin 1) :=
      if U x₀C = 0 then EuclideanSpace.single 0 1 else -(‖U x₀C‖⁻¹ • U x₀C)
    have hw₀_norm : ‖w₀‖ = 1 := by
      dsimp only [w₀]
      split_ifs with h0
      · rw [EuclideanSpace.norm_eq]; simp
      · have hpos : 0 < ‖U x₀C‖ := norm_pos_iff.mpr h0
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
          inv_mul_cancel₀ hpos.ne']
    refine ⟨fun p ↦ p.1 • w₀, (continuous_fst.smul continuous_const).continuousOn,
      fun _ ↦ zero_smul ℝ w₀, fun s hs _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, hw₀_norm, mul_one],
      fun s hs x ↦ ?_⟩
    have hs_pos : 0 < s := hs.1
    have hinner_le : ⟪U x, s • w₀⟫_ℝ ≤ 0 := by
      rw [hsub x, inner_smul_right]
      refine mul_nonpos_of_nonneg_of_nonpos hs_pos.le ?_
      dsimp only [w₀]
      split_ifs with h0
      · simp [h0]
      · rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
        have hpos : 0 < ‖U x₀C‖ := norm_pos_iff.mpr h0
        have hval : -(‖U x₀C‖⁻¹ * ‖U x₀C‖ ^ 2) = -‖U x₀C‖ := by field_simp [hpos.ne']
        rw [hval]
        linarith
    exact hinner_le.trans_lt (by positivity)
  · let D₁ : Set (EuclideanSpace ℝ (Fin n)) := Subtype.val '' {x : C | U x ≠ 0}
    have hD₁C : D₁ ⊆ C := by rintro _ ⟨x, _, rfl⟩; exact x.2
    have hD₁_pre : (Subtype.val : C → EuclideanSpace ℝ (Fin n)) ⁻¹' D₁ = {x : C | U x ≠ 0} := by
      ext x; simp [D₁]
    have hD₁_open : IsOpen ((Subtype.val : C → EuclideanSpace ℝ (Fin n)) ⁻¹' D₁) := by
      rw [hD₁_pre]
      exact isOpen_ne.preimage hU
    let wHat : D₁ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := fun x ↦
      have hxC : x.1 ∈ C := hD₁C x.2
      have hne : U ⟨x.1, hxC⟩ ≠ 0 := by
        obtain ⟨y, hy, hyx⟩ := x.2
        have heq : (⟨x.1, hxC⟩ : C) = y := Subtype.ext hyx.symm
        simpa [heq] using hy
      ⟨-(‖U ⟨x.1, hxC⟩‖⁻¹ • U ⟨x.1, hxC⟩), mem_sphere_zero_iff_norm.mpr <| by
        have hpos : 0 < ‖U ⟨x.1, hxC⟩‖ := norm_pos_iff.mpr hne
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
          inv_mul_cancel₀ hpos.ne']⟩
    have hwHat_cont : Continuous wHat := by
      have hU' : Continuous (fun x : D₁ ↦ U ⟨x.1, hD₁C x.2⟩) :=
        hU.comp (continuous_subtype_val.subtype_mk fun x ↦ hD₁C x.2)
      have hne' : ∀ x : D₁, ‖U ⟨x.1, hD₁C x.2⟩‖ ≠ 0 := fun x ↦ by
        obtain ⟨y, hy, hyx⟩ := x.2
        have heq : (⟨x.1, hD₁C x.2⟩ : C) = y := Subtype.ext hyx.symm
        exact norm_ne_zero_iff.mpr (by simpa [heq] using hy)
      exact ((hU'.norm.inv₀ hne').smul hU').neg.subtype_mk _
    obtain ⟨cVec, ⟨H⟩⟩ := open_in_closed_euclideanSpace_nullhomotopic_sphere
      hn hC hD₁C hD₁_open ⟨wHat, hwHat_cont⟩
    let r : C → ℝ := fun x ↦ (12 / β) * ‖U x‖
    have hr_cont : Continuous r := continuous_const.mul hU.norm
    let V : ℝ × C → EuclideanSpace ℝ (Fin (n + 1)) := fun p ↦
      if hx : U p.2 = 0 then p.1 • cVec.1
      else p.1 • (H (Set.projIcc (0 : ℝ) 1 zero_le_one ((p.1 - 2 * r p.2) / r p.2),
        ⟨p.2.1, ⟨p.2, hx, rfl⟩⟩)).1
    have hV_norm_dir : ∀ p : ℝ × C,
        ∃ dir : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, V p = p.1 • dir.1 :=
      fun p ↦ by
        dsimp only [V]
        split_ifs with hx
        · exact ⟨cVec, rfl⟩
        · exact ⟨_, rfl⟩
    refine ⟨V, continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr ?_),
      fun x ↦ ?_, fun s hs x ↦ ?_, fun s hs x ↦ ?_⟩
    · rintro ⟨⟨s₀, x₀⟩, hs₀⟩
      by_cases hx₀ : U x₀ = 0
      · rcases eq_or_lt_of_le hs₀.1.1 with rfl | hs₀_pos
        · refine Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {p} hp ↦ ?_⟩
          obtain ⟨d0, hd0⟩ := hV_norm_dir (0, x₀)
          obtain ⟨d, hd⟩ := hV_norm_dir p.1
          change dist (V p.1) (V (0, x₀)) < ε
          rw [hd0, zero_smul, dist_zero_right, hd, norm_smul, Real.norm_eq_abs,
            mem_sphere_zero_iff_norm.mp d.2, mul_one, abs_of_nonneg p.2.1.1]
          change dist p.1 (0, x₀) < ε at hp
          rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero] at hp
          exact (le_abs_self p.1.1).trans_lt hp.1
        · let W_nhd : Set (Set.Icc 0 t_max ×ˢ (Set.univ : Set C)) := {p | 3 * r p.1.2 < p.1.1}
          have hW_open : IsOpen W_nhd := isOpen_lt
            (continuous_const.mul (hr_cont.comp (continuous_snd.comp continuous_subtype_val)))
            (continuous_fst.comp continuous_subtype_val)
          have hW_eq : ∀ p ∈ W_nhd, V p.1 = p.1.1 • cVec.1 := fun ⟨⟨s, x⟩, _⟩ hp ↦ by
            change 3 * r x < s at hp; dsimp only [V]
            split_ifs with hx
            · rfl
            · have hrx_pos : 0 < r x := mul_pos (by positivity) (norm_pos_iff.mpr hx)
              have hproj1 : Set.projIcc (0 : ℝ) 1 zero_le_one ((s - 2 * r x) / r x) = 1 :=
                Subtype.ext (congrArg Subtype.val
                  (Set.projIcc_of_right_le zero_le_one ((le_div_iff₀ hrx_pos).mpr (by linarith))))
              rw [hproj1, H.apply_one]; rfl
          exact ((continuous_fst.comp continuous_subtype_val).smul
            continuous_const).continuousAt.congr (Filter.eventually_of_mem
              (hW_open.mem_nhds (by change 3 * r x₀ < s₀; simp [r, hx₀, hs₀_pos]))
              fun p hp ↦ (hW_eq p hp).symm)
      · let U_nhd : Set (Set.Icc 0 t_max ×ˢ (Set.univ : Set C)) := {p | U p.1.2 ≠ 0}
        have hU_open : IsOpen U_nhd :=
          isOpen_ne.preimage (hU.comp (continuous_snd.comp continuous_subtype_val))
        have hr_pos_nhd : ∀ p : U_nhd, r p.1.1.2 ≠ 0 :=
          fun p ↦ (mul_pos (by positivity) (norm_pos_iff.mpr p.2)).ne'
        let g_nhd : U_nhd → EuclideanSpace ℝ (Fin (n + 1)) := fun p ↦
          p.1.1.1 • (H (Set.projIcc (0 : ℝ) 1 zero_le_one
            ((p.1.1.1 - 2 * r p.1.1.2) / r p.1.1.2), ⟨p.1.1.2.1, ⟨p.1.1.2, p.2, rfl⟩⟩)).1
        have hg_cont : Continuous g_nhd := by
          have hs_c : Continuous (fun p : U_nhd ↦ p.1.1.1) :=
            continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
          have hx_c : Continuous (fun p : U_nhd ↦ p.1.1.2) :=
            continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
          have harg : Continuous (fun p : U_nhd ↦ Set.projIcc (0 : ℝ) 1 zero_le_one
              ((p.1.1.1 - 2 * r p.1.1.2) / r p.1.1.2)) :=
            continuous_projIcc.comp
              ((hs_c.sub (continuous_const.mul (hr_cont.comp hx_c))).div (hr_cont.comp hx_c)
                hr_pos_nhd)
          exact hs_c.smul (continuous_subtype_val.comp
            (H.continuous.comp (harg.prodMk ((continuous_subtype_val.comp hx_c).subtype_mk _))))
        exact (hU_open.isOpenEmbedding_subtypeVal.continuousAt_iff
          (g := fun p : Set.Icc 0 t_max ×ˢ (Set.univ : Set C) ↦ V p.1)
          (x := ⟨⟨(s₀, x₀), hs₀⟩, hx₀⟩)).mp <| hg_cont.continuousAt.congr
          (Filter.eventually_of_mem univ_mem fun p _ ↦ by
            change g_nhd p = V p.1.1; dsimp only [V, g_nhd]
            split_ifs with h; · exact absurd h p.2
            · rfl)
    · obtain ⟨dir, hdir⟩ := hV_norm_dir (0, x)
      simp [hdir]
    · obtain ⟨dir, hdir⟩ := hV_norm_dir (s, x)
      rw [hdir, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1,
        mem_sphere_zero_iff_norm.mp dir.2, mul_one]
    · have hs_pos : 0 < s := hs.1
      by_cases hx : U x = 0
      · have hzero : ⟪U x, V (s, x)⟫_ℝ = 0 := by rw [hx, inner_zero_left]
        rw [hzero]
        positivity
      · have hrx_pos : 0 < r x := mul_pos (by positivity) (norm_pos_iff.mpr hx)
        by_cases hle : s ≤ 2 * r x
        · have hle0 : (s - 2 * r x) / r x ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) hrx_pos.le
          have hVeq : V (s, x) = s • (-(‖U x‖⁻¹ • U x)) := by
            dsimp only [V]
            have hproj0 : Set.projIcc (0 : ℝ) 1 zero_le_one ((s - 2 * r x) / r x) = 0 :=
              Subtype.ext (congrArg Subtype.val (Set.projIcc_of_le_left zero_le_one hle0))
            rw [dite_eq_right (fun h ↦ absurd h hx), hproj0, H.apply_zero]
            rfl
          rw [hVeq, inner_smul_right, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
          have hpos : 0 < ‖U x‖ := norm_pos_iff.mpr hx
          have hval : s * -(‖U x‖⁻¹ * ‖U x‖ ^ 2) = -(s * ‖U x‖) := by
            field_simp [hpos.ne']
          rw [hval]
          have h1 : -(s * ‖U x‖) ≤ 0 := neg_nonpos.mpr (mul_nonneg hs_pos.le hpos.le)
          exact h1.trans_lt (by positivity)
        · push Not at hle
          have hUx_lt : ‖U x‖ < (β / 24) * s := by
            have hr_eq : ‖U x‖ = (β / 12) * r x := by
              dsimp only [r]; field_simp [hβ.ne']
            have hrx_lt : r x < s / 2 := by linarith
            calc ‖U x‖ = (β / 12) * r x := hr_eq
              _ < (β / 12) * (s / 2) := by gcongr
              _ = (β / 24) * s := by ring
          obtain ⟨dir, hdir⟩ := hV_norm_dir (s, x)
          have hdir_norm : ‖dir.1‖ = 1 := mem_sphere_zero_iff_norm.mp dir.2
          calc ⟪U x, V (s, x)⟫_ℝ = ⟪U x, s • dir.1⟫_ℝ := by rw [hdir]
            _ ≤ ‖U x‖ * ‖s • dir.1‖ := real_inner_le_norm _ _
            _ = ‖U x‖ * s := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hdir_norm, mul_one]
            _ < ((β / 24) * s) * s := mul_lt_mul_of_pos_right hUx_lt hs_pos
            _ = (β / 24) * s ^ 2 := by ring

private lemma continuous_expMap_comp {X E H : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : E →L[ℝ] H) (μ : ℝ) {f g : X → E} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ expMap ι μ (f x) (g x)) := by
  have h : (fun x ↦ expMap ι μ (f x) (g x)) =
      (fun q : ℝ × E × E ↦ geodesic ι μ q.1 q.2.1 q.2.2) ∘ (fun x ↦ (1, (f x, g x))) := by
    ext x
    exact expMap_def ι μ (f x) (g x)
  rw [h]
  exact (continuous_geodesic ι μ).comp (continuous_const.prodMk (hf.prodMk hg))

private lemma continuousOn_eta_aux
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : E →L[ℝ] H) (μ : ℝ)
    {n : ℕ} {D C : Set (EuclideanSpace ℝ (Fin n))} (hC_closed : IsClosed C)
    {K₁ : Set (EuclideanSpace ℝ (Fin n))} {ν t_max : ℝ} (htmax_pos : 0 < t_max)
    {f : D → E} (hf_cont : Continuous f)
    {lift : C → EuclideanSpace ℝ (Fin (n + 1)) → E}
    (hlift_cont : Continuous (fun p : C × EuclideanSpace ℝ (Fin (n + 1)) ↦ lift p.1 p.2))
    {V : ℝ × C → EuclideanSpace ℝ (Fin (n + 1))}
    (hV_cont : ContinuousOn V (Set.Icc 0 t_max ×ˢ Set.univ))
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cont : Continuous g)
    (hg_range : ∀ y, 0 ≤ g y ∧ g y ≤ 1)
    (hsub : ∀ x : D, x.1 ∈ openNbhd K₁ ν → x.1 ∈ C)
    (η : ℝ × D → E)
    (hη_pos : ∀ p : ℝ × D, ∀ hx : p.2.1 ∈ C,
      η p = expMap ι μ (f p.2) (lift ⟨p.2.1, hx⟩ (V (p.1 * g p.2.1, ⟨p.2.1, hx⟩))))
    (hη_neg : ∀ p : ℝ × D, p.2.1 ∉ openNbhd K₁ ν → η p = f p.2) :
    ContinuousOn η (Set.Icc 0 t_max ×ˢ Set.univ) := by
  let A₁ : Set (ℝ × D) := Set.Icc 0 t_max ×ˢ {x : D | x.1 ∈ C}
  let A₂ : Set (ℝ × D) := Set.Icc 0 t_max ×ˢ {x : D | x.1 ∉ openNbhd K₁ ν}
  have hA₁_closed : IsClosed A₁ :=
    isClosed_Icc.prod (hC_closed.preimage continuous_subtype_val)
  have hA₂_closed : IsClosed A₂ :=
    isClosed_Icc.prod ((isOpen_openNbhd K₁ ν).isClosed_compl.preimage continuous_subtype_val)
  have hcov : Set.Icc 0 t_max ×ˢ (Set.univ : Set D) ⊆ A₁ ∪ A₂ := by
    rintro ⟨t, x⟩ ⟨ht, _⟩
    by_cases hx : x.1 ∈ C
    · exact Or.inl ⟨ht, hx⟩
    · exact Or.inr ⟨ht, fun hmem ↦ hx (hsub x hmem)⟩
  have hη_A₁ : ContinuousOn η A₁ := by
    have hxC : Continuous (fun p : A₁ ↦ (⟨p.1.2.1, p.2.2⟩ : C)) :=
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _
    have hs_mem : ∀ p : A₁, (p.1.1 * g p.1.2.1, (⟨p.1.2.1, p.2.2⟩ : C)) ∈
        Set.Icc 0 t_max ×ˢ (Set.univ : Set C) := fun p ↦ by
      refine ⟨⟨mul_nonneg p.2.1.1 (hg_range _).1, ?_⟩, mem_univ _⟩
      calc p.1.1 * g p.1.2.1 ≤ t_max * 1 :=
            mul_le_mul p.2.1.2 (hg_range _).2 (hg_range _).1 htmax_pos.le
        _ = t_max := mul_one _
    have hpair : Continuous (fun p : A₁ ↦ (p.1.1 * g p.1.2.1, (⟨p.1.2.1, p.2.2⟩ : C))) :=
      ((continuous_fst.comp continuous_subtype_val).mul
        (hg_cont.comp (continuous_subtype_val.comp
          (continuous_snd.comp continuous_subtype_val)))).prodMk hxC
    have hV_A₁ : Continuous (fun p : A₁ ↦ V (p.1.1 * g p.1.2.1, ⟨p.1.2.1, p.2.2⟩)) :=
      hV_cont.comp_continuous hpair hs_mem
    have hlift_A₁ : Continuous (fun p : A₁ ↦
        lift ⟨p.1.2.1, p.2.2⟩ (V (p.1.1 * g p.1.2.1, ⟨p.1.2.1, p.2.2⟩))) :=
      hlift_cont.comp (hxC.prodMk hV_A₁)
    have hf_A₁ : Continuous (fun p : A₁ ↦ f p.1.2) :=
      hf_cont.comp (continuous_snd.comp continuous_subtype_val)
    have hexp : Continuous (fun p : A₁ ↦
        expMap ι μ (f p.1.2)
          (lift ⟨p.1.2.1, p.2.2⟩ (V (p.1.1 * g p.1.2.1, ⟨p.1.2.1, p.2.2⟩)))) :=
      continuous_expMap_comp ι μ hf_A₁ hlift_A₁
    have hη_A₁_dom : A₁.domRestrict η = fun p : A₁ ↦
        expMap ι μ (f p.1.2)
          (lift ⟨p.1.2.1, p.2.2⟩ (V (p.1.1 * g p.1.2.1, ⟨p.1.2.1, p.2.2⟩))) := by
      ext p
      exact hη_pos p.1 p.2.2
    rw [continuousOn_iff_continuous_domRestrict, hη_A₁_dom]
    exact hexp
  have hη_A₂ : ContinuousOn η A₂ :=
    (hf_cont.comp continuous_snd).continuousOn.congr fun p hp ↦ hη_neg p hp.2
  exact (hη_A₁.union_of_isClosed hη_A₂ hA₁_closed hA₂_closed).mono hcov

/-- Local parametric second-order descent deformation on a closed domain
$D \subseteq \mathbb{R}^n$: given a compact subset $K_1 \subseteq D$ mapped by $f : D \to S_\mu$
into $B(u_0, \delta_3 / 2)$ where $D^2\phi(u_0)$ is uniformly $\beta$-negative definite on an
$(n + 1)$-dimensional subspace $W \le T_{u_0} S_\mu$, there exists $\nu_0 > 0$ such that for all
$\nu \in (0, \nu_0)$ and $t_0 \in (0, t_{\max})$ there is a homotopy
$\eta : [0, t_{\max}] \times D \to S_\mu$ equal to $f$ at $t = 0$ and outside $N_\nu(K_1)$,
non-increasing $\phi$ on $[0, t_{\max}) \times D$, dropping $\phi$ by at least
$(\beta / 24) t^2$ on $[t_0, t_{\max}) \times K_1$, and moving points by at most $3 t$. -/
theorem exists_local_secondOrderDeformation
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : E →L[ℝ] H) (hι_inj : Function.Injective ι) (hι_norm : ‖ι‖ ≤ 1)
    {n : ℕ} {R μ α β M K : ℝ}
    (hR : 1 < R) (hμ : 0 < μ) (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioo 0 1)
    (hM : 0 < M) (hK_ge : 1 ≤ K)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hHol : ∀ u₁ ∈ Metric.ball 0 R, ∀ u₂ ∈ Metric.ball 0 R,
      ‖fderiv ℝ φ u₁ - fderiv ℝ φ u₂‖ ≤ M * ‖u₁ - u₂‖ ^ α ∧
      ‖fderiv ℝ (fderiv ℝ φ) u₁ - fderiv ℝ (fderiv ℝ φ) u₂‖ ≤ M * ‖u₁ - u₂‖ ^ α)
    (hK : ∀ u ∈ Metric.ball 0 R ∩ constraintManifold ι μ,
      ‖covariantHessian ι φ u‖ ≤ K ∧ ‖fderiv ℝ φ u‖ ≤ K)
    {u₀ : E} (hu₀ : u₀ ∈ Metric.ball 0 (R - 1) ∩ constraintManifold ι μ)
    {W : Submodule ℝ E} [FiniteDimensional ℝ W] (hW_dim : Module.finrank ℝ W = n + 1)
    (hW_le : W ≤ tangentSubspace ι u₀)
    (hW_neg : ∀ w ∈ W, w ≠ 0 → covariantHessian ι φ u₀ w w < -β * ‖w‖ ^ 2)
    {D K₁ : Set (EuclideanSpace ℝ (Fin n))} (hD : IsClosed D)
    (hK₁_sub : K₁ ⊆ D) (hK₁ : IsCompact K₁)
    {f : D → E} (hf_cont : Continuous f) (hf_mem : ∀ x : D, f x ∈ constraintManifold ι μ)
    (hf_ball : ∀ x : D, x.1 ∈ K₁ → f x ∈ Metric.ball u₀ (delta3 φ n R μ α β M K / 2)) :
    ∃ ν₀ > 0, ∀ ν ∈ Set.Ioo 0 ν₀,
      ∀ t₀ ∈ Set.Ioo 0 (maxTravelTime 1 1 1 R μ
          (delta3 φ n R μ α β M K / 2) (delta3 φ n R μ α β M K)),
      ∃ η : ℝ × D → E,
        ContinuousOn η (Set.Icc 0 (maxTravelTime 1 1 1 R μ
          (delta3 φ n R μ α β M K / 2) (delta3 φ n R μ α β M K)) ×ˢ Set.univ) ∧
        (∀ t ∈ Set.Icc 0 (maxTravelTime 1 1 1 R μ
            (delta3 φ n R μ α β M K / 2) (delta3 φ n R μ α β M K)), ∀ x : D,
          η (t, x) ∈ constraintManifold ι μ) ∧
        (∀ t ∈ Set.Icc 0 (maxTravelTime 1 1 1 R μ
            (delta3 φ n R μ α β M K / 2) (delta3 φ n R μ α β M K)), ∀ x : D,
          (t = 0 ∨ x.1 ∉ openNbhd K₁ ν) → η (t, x) = f x) ∧
        (∀ t ∈ Set.Ico 0 (maxTravelTime 1 1 1 R μ
            (delta3 φ n R μ α β M K / 2) (delta3 φ n R μ α β M K)), ∀ x : D,
          φ (η (t, x)) ≤ φ (f x)) ∧
        (∀ t ∈ Set.Ico t₀ (maxTravelTime 1 1 1 R μ
            (delta3 φ n R μ α β M K / 2) (delta3 φ n R μ α β M K)), ∀ x : D, x.1 ∈ K₁ →
          φ (η (t, x)) < φ (f x) - (β / 24) * t ^ 2) ∧
        (∀ t ∈ Set.Icc 0 (maxTravelTime 1 1 1 R μ
            (delta3 φ n R μ α β M K / 2) (delta3 φ n R μ α β M K)), ∀ x : D,
          ‖η (t, x) - f x‖ ≤ 3 * t) := by
  classical
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge
  set δ₃ : ℝ := delta3 φ n R μ α β M K
  have hδ₃_pos : 0 < δ₃ := delta3_pos φ n hR hμ hβ.1 hM hK_pos
  set t_max : ℝ := maxTravelTime 1 1 1 R μ (δ₃ / 2) δ₃
  have htmax_pos : 0 < t_max :=
    maxTravelTime_pos zero_lt_one zero_lt_one zero_lt_one (by linarith) hμ (by linarith)
  have hδ₃_le_d0 : δ₃ ≤ delta0 μ :=
    (delta3_le_delta2 φ n R μ α β M K).trans (delta2_le_delta0 φ R μ α β M K)
  by_cases hK₁_empty : K₁ = ∅
  · refine ⟨1, zero_lt_one, fun ν _ t₀ _ ↦ ⟨fun p ↦ f p.2,
      (hf_cont.comp continuous_snd).continuousOn, fun _ _ x ↦ hf_mem x,
      fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ le_rfl, fun _ _ x hx ↦ ?_, fun t ht x ↦ ?_⟩⟩
    · simp [hK₁_empty] at hx
    · simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) ht.1
  · have hK₁_ne : K₁.Nonempty := Set.nonempty_iff_ne_empty.mpr hK₁_empty
    let F_bad : Set (EuclideanSpace ℝ (Fin n)) :=
      Subtype.val '' {x : D | f x ∉ Metric.ball u₀ (δ₃ / 2)}
    have hF_bad_closed : IsClosed F_bad := by
      have hsub_closed : IsClosed {x : D | f x ∉ Metric.ball u₀ (δ₃ / 2)} :=
        (Metric.isOpen_ball.preimage hf_cont).isClosed_compl
      exact hD.isClosedEmbedding_subtypeVal.isClosedMap _ hsub_closed
    have hdisj : Disjoint K₁ F_bad := by
      rw [Set.disjoint_left]
      rintro y hyK ⟨x, hxbad, hxy⟩
      have heq : x = ⟨y, hK₁_sub hyK⟩ := Subtype.ext hxy
      exact hxbad (heq ▸ hf_ball ⟨y, hK₁_sub hyK⟩ hyK)
    obtain ⟨ν₀, hν₀_pos, hν₀_disj⟩ :=
      exists_radius_closure_openNbhd_disjoint hK₁_ne hK₁ hF_bad_closed hdisj
    refine ⟨ν₀, hν₀_pos, fun ν hν t₀ ht₀ ↦ ?_⟩
    let C : Set (EuclideanSpace ℝ (Fin n)) := closure (openNbhd K₁ ν) ∩ D
    have hC_closed : IsClosed C := isClosed_closure.inter hD
    have hC_ne : C.Nonempty := by
      obtain ⟨y, hy⟩ := hK₁_ne
      exact ⟨y, subset_closure (subset_openNbhd hν.1 hy), hK₁_sub hy⟩
    have hC_ball : ∀ x : D, x.1 ∈ C → f x ∈ Metric.ball u₀ (δ₃ / 2) := fun x hxC ↦ by
      have hx_cl : x.1 ∈ closure (openNbhd K₁ ν₀) :=
        closure_mono (openNbhd_mono Subset.rfl hν.2.le) hxC.1
      by_contra hnot
      exact hν₀_disj x.1 hx_cl ⟨x, hnot, rfl⟩
    have hC_d0 : ∀ x : D, x.1 ∈ C → f x ∈ Metric.ball u₀ (delta0 μ) ∩ constraintManifold ι μ :=
      fun x hxC ↦ ⟨Metric.ball_subset_ball (by linarith) (hC_ball x hxC), hf_mem x⟩
    have hC_ne_neg : ∀ x : D, x.1 ∈ C → f x ≠ -u₀ := fun x hxC ↦ by
      have hd0 := hC_d0 x hxC
      intro heq
      have hdist : ‖f x - u₀‖ < delta0 μ := by simpa [Metric.mem_ball, dist_eq_norm] using hd0.1
      have hle : delta0 μ ≤ Real.sqrt μ := min_le_right _ _
      have hnorm_u₀ : Real.sqrt μ ≤ ‖u₀‖ := sqrt_le_norm_of_mem_constraintManifold hι_norm hu₀.2
      have h2 : ‖f x - u₀‖ = 2 * ‖u₀‖ := by
        rw [heq, show -u₀ - u₀ = (-2 : ℝ) • u₀ by module, norm_smul, Real.norm_eq_abs]; norm_num
      linarith [Real.sqrt_pos.mpr hμ]
    have hC_norm_R : ∀ x : D, x.1 ∈ C → ‖f x‖ ≤ R := fun x hxC ↦ by
      have hu₀_lt : ‖u₀‖ < R - 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu₀.1
      have hdist : ‖f x - u₀‖ < 1 :=
        (show ‖f x - u₀‖ < delta0 μ by
          simpa [Metric.mem_ball, dist_eq_norm] using (hC_d0 x hxC).1).trans_le (min_le_left _ _)
      exact ((norm_add_le (f x - u₀) u₀).trans_eq' (by rw [sub_add_cancel])).trans (by linarith)
    obtain ⟨e⟩ : Nonempty (OrthonormalBasis (Fin (n + 1)) ℝ W) :=
      ⟨(stdOrthonormalBasis ℝ W).reindex (finCongr hW_dim)⟩
    let incl : C → D := fun x ↦ ⟨x.1, x.2.2⟩
    have hincl_cont : Continuous incl := continuous_subtype_val.subtype_mk fun x ↦ x.2.2
    let fC : C → E := fun x ↦ f (incl x)
    have hfC_cont : Continuous fC := hf_cont.comp hincl_cont
    have hfC_dom : ∀ x : C, fC x ∈ {u | u ∈ constraintManifold ι μ ∧ u ≠ -u₀} :=
      fun x ↦ ⟨hf_mem (incl x), hC_ne_neg (incl x) x.2⟩
    have hT_cont : Continuous (fun x : C ↦ radialParallelTransport ι μ u₀ (fC x)) :=
      (continuousOn_radialParallelTransport hι_inj hμ hu₀.2).comp_continuous hfC_cont hfC_dom
    have hf'_cont : Continuous (fun x : C ↦ fderiv ℝ φ (fC x)) :=
      (hφ.continuous_fderiv (by norm_num)).comp hfC_cont
    let U : C → EuclideanSpace ℝ (Fin (n + 1)) := fun x ↦ WithLp.toLp 2 fun i : Fin (n + 1) ↦
      fderiv ℝ φ (fC x) (radialParallelTransport ι μ u₀ (fC x) (e i : E))
    have hU_cont : Continuous U := (PiLp.continuous_toLp 2 _).comp <|
      continuous_pi fun i ↦ hf'_cont.clm_apply (hT_cont.clm_apply continuous_const)
    let lift : C → EuclideanSpace ℝ (Fin (n + 1)) → E := fun x v ↦
      ∑ i : Fin (n + 1), v i • radialParallelTransport ι μ u₀ (fC x) (e i : E)
    have hlift_cont : Continuous (fun p : C × EuclideanSpace ℝ (Fin (n + 1)) ↦ lift p.1 p.2) := by
      have hterm : ∀ i : Fin (n + 1), Continuous (fun p : C × EuclideanSpace ℝ (Fin (n + 1)) ↦
          p.2 i • radialParallelTransport ι μ u₀ (fC p.1) (e i : E)) := fun i ↦
        ((PiLp.continuous_apply 2 _ i).comp continuous_snd).smul
          ((hT_cont.comp continuous_fst).clm_apply continuous_const)
      change Continuous (fun p : C × EuclideanSpace ℝ (Fin (n + 1)) ↦
        ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))),
          p.2 i • radialParallelTransport ι μ u₀ (fC p.1) (e i : E))
      exact Finset.induction_on (Finset.univ : Finset (Fin (n + 1)))
        (by simp [continuous_const]) (fun i s his ih ↦ by
          simp_rw [Finset.sum_insert his]
          exact (hterm i).add ih)
    have hlift_mem : ∀ x : C, ∀ v, lift x v ∈ transportedSubspace ι μ u₀ (fC x) W := fun x v ↦
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        ((mem_transportedSubspace_iff ι μ u₀ (fC x) W _).mpr ⟨(e i : E), (e i).2, rfl⟩)
    have hlift_norm : ∀ x : C, ∀ v, ‖lift x v‖ = ‖v‖ := fun x v ↦ by
      refine norm_sum_smul_orthonormal ?_ v
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · dsimp only
        rw [norm_radialParallelTransport hμ hu₀.2 (fC x) (hW_le (e i).2)]
        exact e.orthonormal.1 i
      · dsimp only
        rw [inner_radialParallelTransport hμ hu₀.2 (fC x) (hW_le (e i).2) (hW_le (e j).2)]
        exact e.orthonormal.2 hij
    have hlift_fderiv : ∀ x : C, ∀ v, fderiv ℝ φ (fC x) (lift x v) = ⟪U x, v⟫_ℝ := fun x v ↦ by
      dsimp only [lift]
      rw [map_sum, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_comm]
    obtain ⟨V, hV_cont, hV_zero, hV_norm, hV_inner⟩ :=
      exists_continuousOn_descentDir hC_closed hC_ne hU_cont hβ.1
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ max 0 (1 - Metric.infDist y K₁ / ν)
    have hg_cont : Continuous g :=
      continuous_const.max (continuous_const.sub ((Metric.continuous_infDist_pt K₁).div_const ν))
    have hg_range : ∀ y, 0 ≤ g y ∧ g y ≤ 1 := fun y ↦ by
      refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
      have hnn : 0 ≤ Metric.infDist y K₁ / ν := div_nonneg Metric.infDist_nonneg hν.1.le
      linarith
    have hg_one : ∀ y ∈ K₁, g y = 1 := fun y hy ↦ by
      simp [g, Metric.infDist_zero_of_mem hy]
    have hg_zero : ∀ y, y ∉ openNbhd K₁ ν → g y = 0 := fun y hy ↦ by
      have hge : ν ≤ Metric.infDist y K₁ := by
        by_contra hlt
        push Not at hlt
        rw [openNbhd_eq_setOf_infDist_lt hK₁_ne] at hy
        exact hy hlt
      have hdiv : 1 ≤ Metric.infDist y K₁ / ν := (one_le_div hν.1).mpr hge
      dsimp only [g]
      rw [max_eq_left (by linarith)]
    let η : ℝ × D → E := fun p ↦
      if hx : p.2.1 ∈ C then
        expMap ι μ (f p.2) (lift ⟨p.2.1, hx⟩ (V (p.1 * g p.2.1, ⟨p.2.1, hx⟩)))
      else f p.2
    have hη_cont : ContinuousOn η (Set.Icc 0 t_max ×ˢ Set.univ) :=
      continuousOn_eta_aux ι μ hC_closed htmax_pos hf_cont hlift_cont hV_cont hg_cont hg_range
        (fun x hx ↦ ⟨subset_closure hx, x.2⟩) η
        (fun p hx ↦ by dsimp only [η]; split_ifs; rfl)
        (fun p hp ↦ by
          dsimp only [η]
          split_ifs with hx
          · have hzero : lift ⟨p.2.1, hx⟩ 0 = 0 := by simp [lift]
            rw [hg_zero p.2.1 hp, mul_zero, hV_zero ⟨p.2.1, hx⟩, hzero, expMap_zero]
          · rfl)
    refine ⟨η, hη_cont, fun t _ x ↦ ?_, fun t _ x hx ↦ ?_, fun t ht x ↦ ?_,
      fun t ht x hxK₁ ↦ ?_, fun t ht x ↦ ?_⟩
    · dsimp only [η]
      split_ifs with hx
      · refine expMap_mem_constraintManifold hμ (hf_mem x) ?_
        have hne := hC_ne_neg x hx
        exact transportedSubspace_le_tangentSubspace hι_inj hμ hu₀.2 (hf_mem x) hne hW_le
          (hlift_mem ⟨x.1, hx⟩ _)
      · exact hf_mem x
    · dsimp only [η]
      split_ifs with hxC
      · have hs0 : t * g x.1 = 0 := by
          rcases hx with rfl | hx_out
          · simp
          · simp [hg_zero x.1 hx_out]
        rw [hs0, hV_zero ⟨x.1, hxC⟩]
        have hzero : lift ⟨x.1, hxC⟩ 0 = 0 := by simp [lift]
        rw [hzero, expMap_zero]
      · rfl
    · dsimp only [η]
      split_ifs with hxC
      · set s : ℝ := t * g x.1
        rcases eq_or_lt_of_le (mul_nonneg ht.1 (hg_range x.1).1) with hs0 | hs_pos
        · have hs0' : s = 0 := hs0.symm
          rw [hs0', hV_zero ⟨x.1, hxC⟩]
          have hzero : lift ⟨x.1, hxC⟩ 0 = 0 := by simp [lift]
          rw [hzero, expMap_zero]
        · have hs_lt : s < t_max := by
            calc s = t * g x.1 := rfl
              _ ≤ t * 1 := mul_le_mul_of_nonneg_left (hg_range x.1).2 ht.1
              _ = t := mul_one t
              _ < t_max := ht.2
          have hv_norm : ‖lift ⟨x.1, hxC⟩ (V (s, ⟨x.1, hxC⟩))‖ = s := by
            rw [hlift_norm, hV_norm s ⟨hs_pos.le, hs_lt.le⟩ ⟨x.1, hxC⟩]
          have htaylor := covariantHessian_taylor_bound hι_inj hι_norm hR hμ hα hβ hM hK_ge hφ
            hHol hK hu₀ hW_dim hW_le hW_neg ⟨hC_ball x hxC, hf_mem x⟩
            (hlift_mem ⟨x.1, hxC⟩ _) (by rw [hv_norm]; exact hs_pos)
            (by rw [hv_norm]; exact hs_lt)
          rw [hv_norm, hlift_fderiv ⟨x.1, hxC⟩ _] at htaylor
          have hlin := hV_inner s ⟨hs_pos, hs_lt⟩ ⟨x.1, hxC⟩
          have hdesc : φ (expMap ι μ (f x) (lift ⟨x.1, hxC⟩ (V (s, ⟨x.1, hxC⟩)))) <
              φ (f x) - (β / 24) * s ^ 2 := by linarith
          have hnn : 0 ≤ (β / 24) * s ^ 2 := by positivity [hβ.1]
          linarith
      · exact le_rfl
    · have hxC : x.1 ∈ C := ⟨subset_closure (subset_openNbhd hν.1 hxK₁), x.2⟩
      have hg1 : g x.1 = 1 := hg_one x.1 hxK₁
      have ht_pos : 0 < t := lt_of_lt_of_le ht₀.1 ht.1
      have hη_eq : η (t, x) = expMap ι μ (f x) (lift ⟨x.1, hxC⟩ (V (t, ⟨x.1, hxC⟩))) := by
        dsimp only [η]
        split_ifs
        rw [hg1, mul_one]
      rw [hη_eq]
      have hv_norm : ‖lift ⟨x.1, hxC⟩ (V (t, ⟨x.1, hxC⟩))‖ = t := by
        rw [hlift_norm, hV_norm t ⟨ht_pos.le, ht.2.le⟩ ⟨x.1, hxC⟩]
      have htaylor := covariantHessian_taylor_bound hι_inj hι_norm hR hμ hα hβ hM hK_ge hφ
        hHol hK hu₀ hW_dim hW_le hW_neg ⟨hC_ball x hxC, hf_mem x⟩
        (hlift_mem ⟨x.1, hxC⟩ _) (by rw [hv_norm]; exact ht_pos) (by rw [hv_norm]; exact ht.2)
      rw [hv_norm, hlift_fderiv ⟨x.1, hxC⟩ _] at htaylor
      have hlin := hV_inner t ⟨ht_pos, ht.2⟩ ⟨x.1, hxC⟩
      linarith
    · dsimp only [η]
      split_ifs with hxC
      · set s : ℝ := t * g x.1
        have hs_le_t : s ≤ t := by
          calc s = t * g x.1 := rfl
            _ ≤ t * 1 := mul_le_mul_of_nonneg_left (hg_range x.1).2 ht.1
            _ = t := mul_one t
        rcases eq_or_lt_of_le (mul_nonneg ht.1 (hg_range x.1).1) with hs0 | hs_pos
        · have hs0' : s = 0 := hs0.symm
          rw [hs0', hV_zero ⟨x.1, hxC⟩]
          have hzero : lift ⟨x.1, hxC⟩ 0 = 0 := by simp [lift]
          rw [hzero, expMap_zero, sub_self, norm_zero]
          exact mul_nonneg (by norm_num) ht.1
        · let v : E := lift ⟨x.1, hxC⟩ (V (s, ⟨x.1, hxC⟩))
          let w : E := s⁻¹ • v
          have hv_norm : ‖v‖ = s := by
            rw [hlift_norm, hV_norm s ⟨hs_pos.le, hs_le_t.trans ht.2⟩ ⟨x.1, hxC⟩]
          have hw_norm : ‖w‖ = 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos), hv_norm,
              inv_mul_cancel₀ hs_pos.ne']
          have hsw : s • w = v := by
            simp only [w, smul_smul]
            rw [mul_inv_cancel₀ hs_pos.ne', one_smul]
          rw [show lift ⟨x.1, hxC⟩ (V (s, ⟨x.1, hxC⟩)) = s • w from hsw.symm]
          have hs_le_mu : (1 : ℝ) ^ 2 * 1 ^ 2 * R * s ≤ 2 * 1 * μ := by
            have h1 : s ≤ 2 * μ / R := by
              have hmax : maxTravelTime 1 1 1 R μ (δ₃ / 2) δ₃ ≤ 2 * μ / R :=
                (maxTravelTime_le_mul_div 1 1 1 R μ (δ₃ / 2) δ₃).trans_eq (by ring)
              exact (hs_le_t.trans ht.2).trans hmax
            have h2 := (le_div_iff₀ (by linarith : 0 < R)).mp h1
            linarith
          have hdisp := norm_expMap_sub_le_mul hι_norm hμ
            (hC_norm_R x hxC) hw_norm.le hs_pos.le hs_le_mu
          linarith
      · rw [sub_self, norm_zero]
        exact mul_nonneg (by norm_num) ht.1

end LocalSecondOrderDeformation

end ConstrainedVariational
