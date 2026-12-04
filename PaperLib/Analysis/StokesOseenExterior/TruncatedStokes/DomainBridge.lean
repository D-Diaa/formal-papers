module

public import PaperLib.Analysis.StokesOseenExterior.BoundaryHierarchy
public import PaperLib.Analysis.StokesOseenExterior.SpatialOperators
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.Connected.PathConnected
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Truncated Exterior Domain Geometry, Rotated $C^{1,1}$ Charts, and Partitions of Unity

This module establishes the geometric infrastructure for a truncated connected exterior $C^{1,1}$
domain $\Omega_R = \Omega \cap B(0, R) \subset \mathbb{R}^3$ ($\Omega^c \subset B(0, R)$):

1. **Coordinate isometry `tsEuc3ToProd`**: canonical linear isometry equivalence
   $\mathbb{R}^3 \simeq_{\ell^2} \mathbb{R} \times \mathbb{R}^2$ aligning the third coordinate
   `verticalCoord` with the first factor of `TauCeti`'s `WithLp 2 (ℝ × E)` convention, together
   with Lebesgue measure preservation.
2. **Truncated domain geometry**: strict obstacle inclusion $\Omega^c \subset B(0, r_1)$
   ($0 < r_1 < R$), open spherical shell inclusion, topological connectedness of $\Omega_R$,
   disjoint frontier decomposition $\partial\Omega_R = \partial\Omega \cup \partial B(0, R)$,
   uniform $C^{1,1}$ boundary regularity `HasCkHolderBoundary 1 1 r₀ M ΩR`, and Lipschitz domain
   membership `(tsEuc3ToProd '' ΩR).IsLipschitzDomainWith L`.
3. **Zero-slope rotated $C^{1,1}$ charts and finite smooth partition of unity**: for any
   prescribed slope bound $\varepsilon > 0$, every boundary point $z \in \partial\Omega_R$ admits
   a rotated rigid frame and globally $C^{1,1}$ compactly supported graph profile $\psi$ with
   $\psi(0) = 0$, $D\psi(0) = 0$, $\|D\psi\|_\infty \le \varepsilon$, and a uniform Lipschitz bound
   on $D\psi$ independent of $\varepsilon$; patching these charts yields a finite smooth partition
   of unity on $\overline{\Omega_R}$.
-/

public section

noncomputable section

namespace TauCeti.PDE

open _root_.MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace

/-! ### Canonical Isometry between `Euclid3` and `WithLp 2 (ℝ × ℝ²)` -/

section CoordinateIsometry

/-- The 2D tangential Euclidean space $\mathbb{R}^2$. -/
abbrev Euc2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Linear isometry equivalence $\mathbb{R}^3 \simeq \mathbb{R} \times \mathbb{R}^2$ placing the
vertical coordinate $x_2$ first and the tangential coordinates $(x_0, x_1)$ second, matching
`TauCeti`'s `WithLp 2 (ℝ × E)` convention. -/
@[expose] def tsEuc3ToProd : Euclid3 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × Euc2) where
  toFun x := WithLp.toLp 2 (verticalCoord x, tangentialCoord x)
  invFun y := @euclideanSplitJoin 3 y.snd y.fst
  left_inv x := euclideanSplitJoin_tangentialCoord_verticalCoord x
  right_inv y := by
    apply (WithLp.ext_iff _).2
    have h1 : verticalCoord (@euclideanSplitJoin 3 y.snd y.fst) = y.fst :=
      verticalCoord_euclideanSplitJoin (n := 3) (by omega) y.snd y.fst
    have h2 : tangentialCoord (@euclideanSplitJoin 3 y.snd y.fst) = y.snd :=
      tangentialCoord_euclideanSplitJoin (n := 3) y.snd y.fst
    exact Prod.ext h1 h2
  map_add' x y := by
    apply (WithLp.ext_iff _).2
    refine Prod.ext (verticalCoord_add x y) ?_
    ext i
    simp [tangentialCoord_apply]
  map_smul' c x := by
    apply (WithLp.ext_iff _).2
    refine Prod.ext ?_ ?_
    · change verticalCoord (c • x) = c • verticalCoord x
      simp
    · change tangentialCoord (c • x) = c • tangentialCoord x
      ext i
      simp [tangentialCoord_apply]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    have hsq := norm_sq_euclideanSplitJoin (n := 3) (by omega)
      (tangentialCoord x) (verticalCoord x)
    rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at hsq
    change ‖verticalCoord x‖ ^ 2 + ‖tangentialCoord x‖ ^ 2 = ‖x‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs]
    linarith

@[simp]
lemma euclid3ToProd_fst (x : Euclid3) : (tsEuc3ToProd x).fst = verticalCoord x := rfl

@[simp]
lemma euclid3ToProd_snd (x : Euclid3) : (tsEuc3ToProd x).snd = tangentialCoord x := rfl

@[simp]
lemma tsEuc3ToProd_symm_apply (y : WithLp 2 (ℝ × Euc2)) :
    tsEuc3ToProd.symm y = @euclideanSplitJoin 3 y.snd y.fst := rfl

/-- `tsEuc3ToProd` preserves 3D Lebesgue measure. -/
theorem measurePreserving_euclid3ToProd :
    MeasurePreserving tsEuc3ToProd (volume : Measure Euclid3)
      (volume : Measure (WithLp 2 (ℝ × Euc2))) :=
  tsEuc3ToProd.measurePreserving

/-- `tsEuc3ToProd.symm` preserves 3D Lebesgue measure. -/
theorem measurePreserving_euclid3ToProd_symm :
    MeasurePreserving tsEuc3ToProd.symm (volume : Measure (WithLp 2 (ℝ × Euc2)))
      (volume : Measure Euclid3) :=
  tsEuc3ToProd.symm.measurePreserving

/-- `tsEuc3ToProd` maps `boundaryCylinder 3 r₀ M` onto `normalCylinder ((2 * M + 2) * r₀) r₀`. -/
lemma mem_normalCylinder_euclid3ToProd_iff {r₀ M : ℝ} {y : Euclid3} :
    tsEuc3ToProd y ∈ normalCylinder ((2 * M + 2) * r₀) r₀ ↔ y ∈ boundaryCylinder 3 r₀ M := by
  rw [mem_normalCylinder, mem_boundaryCylinder]
  simp only [euclid3ToProd_fst, euclid3ToProd_snd, abs_lt]
  tauto

end CoordinateIsometry

/-! ### Truncated Exterior Domain Geometry -/

section TruncatedGeometry

/-- Since $\Omega^c \subset B(0, R)$ is compact, there exists a strict inner radius $r_1 \in (0, R)$
with $\Omega^c \subset B(0, r_1)$. -/
theorem exists_compl_subset_ball_lt {Ω : Set Euclid3} {R : ℝ}
    (hΩ : IsExteriorOpenSet Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ < R ∧ Ωᶜ ⊆ ball 0 r₁ := by
  have hcomp : IsCompact Ωᶜ := hΩ.isCompact_compl
  have hne : Ωᶜ.Nonempty := hΩ.compl_nonempty
  obtain ⟨x₀, hx₀, hmax⟩ := hcomp.exists_isMaxOn hne continuous_norm.continuousOn
  have hx₀R : ‖x₀‖ < R := mem_ball_zero_iff.mp (hcompl hx₀)
  refine ⟨(‖x₀‖ + R) / 2, by linarith [norm_nonneg x₀], by linarith, fun x hx ↦ ?_⟩
  rw [mem_ball_zero_iff]
  have hle : ‖x‖ ≤ ‖x₀‖ := hmax hx
  linarith

/-- Every point outside $\overline{B}(0, r_1)$ with $\|x\| < R$ lies in $\Omega_R$. -/
theorem ts_sphShell_sub_truncDom {Ω : Set Euclid3} {r₁ R : ℝ}
    (hcompl : Ωᶜ ⊆ ball 0 r₁) :
    sphericalShell 3 r₁ R ⊆ truncatedDomain Ω R := fun x hx ↦ by
  rw [mem_sphericalShell] at hx
  rw [mem_truncatedDomain]
  refine ⟨?_, hx.2⟩
  by_contra hnot
  have hlt : ‖x‖ < r₁ := mem_ball_zero_iff.mp (hcompl hnot)
  linarith [hx.1]

/-- For $0 < r_1 < R$, the open spherical shell $\{r_1 < \|x\| < R\} \subset \mathbb{R}^3$ is
connected. -/
theorem ts_isConn_sphericalShell3 {r₁ R : ℝ} (hr₁ : 0 < r₁) (hlt : r₁ < R) :
    IsConnected (sphericalShell 3 r₁ R) := by
  have hne : (sphericalShell 3 r₁ R).Nonempty :=
    sphericalShell_nonempty_of_lt (by omega) hr₁.le hlt
  refine ⟨hne, ?_⟩
  have hcompl_conn : IsPreconnected ((closedBall (0 : Euclid3) r₁)ᶜ) :=
    (isConnected_compl_closedBall3 r₁).isPreconnected
  let f : Euclid3 → Euclid3 := fun x ↦
    (((r₁ + R) / 2) / ‖x‖) • x
  have hf_cont : ContinuousOn f (closedBall (0 : Euclid3) r₁)ᶜ := by
    refine ContinuousOn.smul (continuousOn_const.div continuous_norm.continuousOn fun x hx ↦ ?_)
      continuousOn_id
    have hgt : r₁ < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hx
    exact (hr₁.trans hgt).ne'
  have hmid_pos : 0 < (r₁ + R) / 2 := by linarith
  have hS_conn : IsPreconnected (f '' (closedBall (0 : Euclid3) r₁)ᶜ) :=
    hcompl_conn.image f hf_cont
  have hS_sub : f '' (closedBall (0 : Euclid3) r₁)ᶜ ⊆ sphericalShell 3 r₁ R := by
    rintro _ ⟨x, hx, rfl⟩
    have hgt : r₁ < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hx
    have hpos : 0 < ‖x‖ := hr₁.trans hgt
    rw [mem_sphericalShell, norm_smul, Real.norm_of_nonneg (div_pos hmid_pos hpos).le,
      div_mul_cancel₀ _ hpos.ne']
    constructor <;> linarith
  intro U V hU hV hsub hU_ne hV_ne
  by_contra hdisj
  rw [not_nonempty_iff_eq_empty] at hdisj
  have hradial : ∀ x ∈ sphericalShell 3 r₁ R,
      (x ∈ U ↔ f x ∈ U) ∧ (x ∈ V ↔ f x ∈ V) := by
    intro x hx
    have hx' := mem_sphericalShell.mp hx
    have hx_pos : 0 < ‖x‖ := hr₁.trans hx'.1
    let g : ℝ → Euclid3 := fun t ↦ (t / ‖x‖) • x
    have hg_cont : Continuous g :=
      (continuous_id.div_const ‖x‖).smul continuous_const
    have hg_maps : g '' Ioo r₁ R ⊆ sphericalShell 3 r₁ R := by
      rintro _ ⟨t, ht, rfl⟩
      rw [mem_sphericalShell, norm_smul, Real.norm_of_nonneg (div_pos (hr₁.trans ht.1) hx_pos).le,
        div_mul_cancel₀ _ hx_pos.ne']
      exact ht
    have hI_conn : IsPreconnected (g '' Ioo r₁ R) := isPreconnected_Ioo.image g hg_cont.continuousOn
    have hx_mem : x ∈ g '' Ioo r₁ R := ⟨‖x‖, ⟨hx'.1, hx'.2⟩, by simp [g, hx_pos.ne']⟩
    have hfx_mem : f x ∈ g '' Ioo r₁ R := ⟨(r₁ + R) / 2, ⟨by linarith, by linarith⟩, rfl⟩
    have hsub_g : g '' Ioo r₁ R ⊆ U ∪ V := hg_maps.trans hsub
    have hdisj_g : (g '' Ioo r₁ R ∩ (U ∩ V)) = ∅ :=
      eq_empty_of_subset (inter_subset_inter_left _ hg_maps) hdisj
    have hcases : (g '' Ioo r₁ R ∩ U).Nonempty → (g '' Ioo r₁ R ∩ V).Nonempty → False := by
      intro h1 h2
      have := hI_conn U V hU hV hsub_g h1 h2
      rw [hdisj_g] at this
      exact Set.not_nonempty_empty this
    constructor
    · constructor
      · intro hxU
        rcases hsub_g hfx_mem with hfxU | hfxV
        · exact hfxU
        · exact (hcases ⟨x, hx_mem, hxU⟩ ⟨f x, hfx_mem, hfxV⟩).elim
      · intro hfxU
        rcases hsub_g hx_mem with hxU | hxV
        · exact hxU
        · exact (hcases ⟨f x, hfx_mem, hfxU⟩ ⟨x, hx_mem, hxV⟩).elim
    · constructor
      · intro hxV
        rcases hsub_g hfx_mem with hfxU | hfxV
        · exact (hcases ⟨f x, hfx_mem, hfxU⟩ ⟨x, hx_mem, hxV⟩).elim
        · exact hfxV
      · intro hfxV
        rcases hsub_g hx_mem with hxU | hxV
        · exact (hcases ⟨x, hx_mem, hxU⟩ ⟨f x, hfx_mem, hfxV⟩).elim
        · exact hxV
  obtain ⟨u, huS, huU⟩ := hU_ne
  obtain ⟨v, hvS, hvV⟩ := hV_ne
  have hfu_mem : f u ∈ f '' (closedBall (0 : Euclid3) r₁)ᶜ :=
    ⟨u, sphericalShell_subset_compl_closedBall 3 r₁ R huS, rfl⟩
  have hfv_mem : f v ∈ f '' (closedBall (0 : Euclid3) r₁)ᶜ :=
    ⟨v, sphericalShell_subset_compl_closedBall 3 r₁ R hvS, rfl⟩
  have hne_inter := hS_conn U V hU hV (hS_sub.trans hsub)
    ⟨f u, hfu_mem, (hradial u huS).1.mp huU⟩
    ⟨f v, hfv_mem, (hradial v hvS).2.mp hvV⟩
  have hsub_empty : f '' (closedBall (0 : Euclid3) r₁)ᶜ ∩ (U ∩ V) ⊆
      sphericalShell 3 r₁ R ∩ (U ∩ V) := inter_subset_inter_left _ hS_sub
  rw [hdisj] at hsub_empty
  exact Set.not_nonempty_empty (hne_inter.mono hsub_empty)

/-- The truncated exterior domain $\Omega_R = \Omega \cap B(0, R)$ is connected whenever $\Omega$ is
a connected exterior open set with $\Omega^c \subset B(0, R)$. -/
theorem ts_isConn_truncatedDomain {Ω : Set Euclid3} {R : ℝ}
    (hΩ : IsExteriorOpenSet Ω) (hconn : IsConnected Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) :
    IsConnected (truncatedDomain Ω R) := by
  obtain ⟨r₁, hr₁_pos, hr₁_lt, hr₁_sub⟩ := exists_compl_subset_ball_lt hΩ hR hcompl
  have hshell_sub : sphericalShell 3 r₁ R ⊆ truncatedDomain Ω R :=
    ts_sphShell_sub_truncDom hr₁_sub
  have hshell_conn : IsConnected (sphericalShell 3 r₁ R) :=
    ts_isConn_sphericalShell3 hr₁_pos hr₁_lt
  refine ⟨hshell_conn.nonempty.mono hshell_sub, ?_⟩
  intro U V hU hV hsub hU_ne hV_ne
  by_contra hdisj
  rw [not_nonempty_iff_eq_empty] at hdisj
  have hshell_disj : sphericalShell 3 r₁ R ∩ (U ∩ V) = ∅ :=
    eq_empty_of_subset (inter_subset_inter_left _ hshell_sub) hdisj
  have hshell_either : sphericalShell 3 r₁ R ⊆ U ∨ sphericalShell 3 r₁ R ⊆ V := by
    by_contra hneither
    rw [not_or, not_subset, not_subset] at hneither
    obtain ⟨⟨x₁, hx₁, hx₁nU⟩, ⟨x₂, hx₂, hx₂nV⟩⟩ := hneither
    have hx₁V : x₁ ∈ V := (hsub (hshell_sub hx₁)).resolve_left hx₁nU
    have hx₂U : x₂ ∈ U := (hsub (hshell_sub hx₂)).resolve_right hx₂nV
    have hne := hshell_conn.isPreconnected U V hU hV (hshell_sub.trans hsub)
      ⟨x₂, hx₂, hx₂U⟩ ⟨x₁, hx₁, hx₁V⟩
    rw [hshell_disj] at hne
    exact Set.not_nonempty_empty hne
  have hcompl_sub_Ω : (closedBall (0 : Euclid3) r₁)ᶜ ⊆ Ω := fun x hx ↦ by
    by_contra hnot
    exact hx (ball_subset_closedBall (hr₁_sub hnot))
  have hΩ_cover : Ω = truncatedDomain Ω R ∪ (closedBall (0 : Euclid3) r₁)ᶜ := by
    ext x
    simp only [mem_union, mem_truncatedDomain, mem_compl_iff, mem_closedBall_zero_iff, not_le]
    constructor
    · intro hxΩ
      by_cases hlt : ‖x‖ < R
      · exact Or.inl ⟨hxΩ, hlt⟩
      · exact Or.inr (by linarith)
    · rintro (⟨hxΩ, _⟩ | hxgt)
      · exact hxΩ
      · exact hcompl_sub_Ω (by simpa [mem_closedBall_zero_iff] using hxgt)
  have hU_open : IsOpen (U ∩ truncatedDomain Ω R) := hU.inter (isOpen_truncatedDomain hΩ.isOpen R)
  have hV_open : IsOpen (V ∩ truncatedDomain Ω R) := hV.inter (isOpen_truncatedDomain hΩ.isOpen R)
  rcases hshell_either with hshell_U | hshell_V
  · let U' := (U ∩ truncatedDomain Ω R) ∪ (closedBall (0 : Euclid3) r₁)ᶜ
    let V' := V ∩ truncatedDomain Ω R
    have hU'_open : IsOpen U' := hU_open.union isClosed_closedBall.isOpen_compl
    have hΩ_sub : Ω ⊆ U' ∪ V' := by
      intro x hx
      rw [hΩ_cover] at hx
      rcases hx with hxR | hxout
      · rcases hsub hxR with hxU | hxV
        · exact Or.inl (Or.inl ⟨hxU, hxR⟩)
        · exact Or.inr ⟨hxV, hxR⟩
      · exact Or.inl (Or.inr hxout)
    have hU'_ne : (Ω ∩ U').Nonempty := by
      obtain ⟨x, hxR, hxU⟩ := hU_ne
      exact ⟨x, (mem_truncatedDomain.mp hxR).1, Or.inl ⟨hxU, hxR⟩⟩
    have hV'_ne : (Ω ∩ V').Nonempty := by
      obtain ⟨x, hxR, hxV⟩ := hV_ne
      exact ⟨x, (mem_truncatedDomain.mp hxR).1, hxV, hxR⟩
    obtain ⟨x, -, hxU', hxV'⟩ := hconn.isPreconnected U' V' hU'_open hV_open hΩ_sub hU'_ne hV'_ne
    rcases hxU' with ⟨hxU, hxR⟩ | hxout
    · have hmem : x ∈ truncatedDomain Ω R ∩ (U ∩ V) := ⟨hxR, hxU, hxV'.1⟩
      rw [hdisj] at hmem; exact hmem
    · have hxshell : x ∈ sphericalShell 3 r₁ R :=
        mem_sphericalShell.mpr ⟨by simpa [mem_closedBall_zero_iff] using hxout,
          (mem_truncatedDomain.mp hxV'.2).2⟩
      have hmem : x ∈ truncatedDomain Ω R ∩ (U ∩ V) := ⟨hxV'.2, hshell_U hxshell, hxV'.1⟩
      rw [hdisj] at hmem; exact hmem
  · let U' := U ∩ truncatedDomain Ω R
    let V' := (V ∩ truncatedDomain Ω R) ∪ (closedBall (0 : Euclid3) r₁)ᶜ
    have hV'_open : IsOpen V' := hV_open.union isClosed_closedBall.isOpen_compl
    have hΩ_sub : Ω ⊆ U' ∪ V' := by
      intro x hx
      rw [hΩ_cover] at hx
      rcases hx with hxR | hxout
      · rcases hsub hxR with hxU | hxV
        · exact Or.inl ⟨hxU, hxR⟩
        · exact Or.inr (Or.inl ⟨hxV, hxR⟩)
      · exact Or.inr (Or.inr hxout)
    have hU'_ne : (Ω ∩ U').Nonempty := by
      obtain ⟨x, hxR, hxU⟩ := hU_ne
      exact ⟨x, (mem_truncatedDomain.mp hxR).1, hxU, hxR⟩
    have hV'_ne : (Ω ∩ V').Nonempty := by
      obtain ⟨x, hxR, hxV⟩ := hV_ne
      exact ⟨x, (mem_truncatedDomain.mp hxR).1, Or.inl ⟨hxV, hxR⟩⟩
    obtain ⟨x, -, hxU', hxV'⟩ := hconn.isPreconnected U' V' hU_open hV'_open hΩ_sub hU'_ne hV'_ne
    rcases hxV' with ⟨hxV, hxR⟩ | hxout
    · have hmem : x ∈ truncatedDomain Ω R ∩ (U ∩ V) := ⟨hxR, hxU'.1, hxV⟩
      rw [hdisj] at hmem; exact hmem
    · have hxshell : x ∈ sphericalShell 3 r₁ R :=
        mem_sphericalShell.mpr ⟨by simpa [mem_closedBall_zero_iff] using hxout,
          (mem_truncatedDomain.mp hxU'.2).2⟩
      have hmem : x ∈ truncatedDomain Ω R ∩ (U ∩ V) := ⟨hxU'.2, hxU'.1, hshell_V hxshell⟩
      rw [hdisj] at hmem; exact hmem

/-- The frontier of $\Omega_R = \Omega \cap B(0, R)$ decomposes as the disjoint union
$\partial \Omega \cup \partial B(0, R)$. -/
theorem frontier_truncatedDomain {Ω : Set Euclid3} {R : ℝ}
    (hΩ : IsExteriorOpenSet Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) :
    frontier (truncatedDomain Ω R) = frontier Ω ∪ sphere 0 R := by
  obtain ⟨r₁, hr₁_pos, hr₁_lt, hr₁_sub⟩ := exists_compl_subset_ball_lt hΩ hR hcompl
  have hfront_sub : frontier Ω ⊆ ball 0 r₁ := fun x hx ↦ by
    have hnot : x ∉ Ω := by
      have h2 := hx.2
      rwa [hΩ.isOpen.interior_eq] at h2
    exact hr₁_sub hnot
  have hcl_sub : closure (truncatedDomain Ω R) ⊆ closure Ω ∩ closedBall 0 R := by
    refine subset_inter (closure_mono (truncatedDomain_subset Ω R)) ?_
    exact (closure_mono (truncatedDomain_subset_ball Ω R)).trans closure_ball_subset_closedBall
  ext x
  simp only [mem_union, mem_sphere_zero_iff_norm]
  constructor
  · intro hx
    have hxcl : x ∈ closure Ω ∩ closedBall 0 R := hcl_sub hx.1
    have hxnot : x ∉ truncatedDomain Ω R := by
      have h2 := hx.2
      rwa [(isOpen_truncatedDomain hΩ.isOpen R).interior_eq] at h2
    by_cases hxΩ : x ∈ Ω
    · right
      have hle : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hxcl.2
      have hge : R ≤ ‖x‖ := by
        by_contra hlt
        exact hxnot (mem_truncatedDomain.mpr ⟨hxΩ, not_le.mp hlt⟩)
      linarith
    · left
      exact ⟨hxcl.1, by rwa [hΩ.isOpen.interior_eq]⟩
  · rintro (hxΩ | hxS)
    · have hx_ball : x ∈ ball (0 : Euclid3) R :=
        ball_subset_ball hr₁_lt.le (hfront_sub hxΩ)
      have hxnot : x ∉ truncatedDomain Ω R := fun h ↦ by
        have h2 := hxΩ.2
        rw [hΩ.isOpen.interior_eq] at h2
        exact h2 (mem_truncatedDomain.mp h).1
      refine ⟨?_, by rwa [(isOpen_truncatedDomain hΩ.isOpen R).interior_eq]⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hε' : 0 < min ε (R - ‖x‖) := lt_min hε (sub_pos.mpr (mem_ball_zero_iff.mp hx_ball))
      obtain ⟨y, hyΩ, hxy⟩ := Metric.mem_closure_iff.mp hxΩ.1 _ hε'
      refine ⟨y, mem_truncatedDomain.mpr ⟨hyΩ, ?_⟩, hxy.trans_le (min_le_left _ _)⟩
      have hdy : ‖y‖ - ‖x‖ ≤ dist x y := by
        rw [dist_comm, dist_eq_norm]
        exact norm_sub_norm_le y x
      have : dist x y < R - ‖x‖ := hxy.trans_le (min_le_right _ _)
      linarith
    · have hxnot : x ∉ truncatedDomain Ω R := fun h ↦ by linarith [(mem_truncatedDomain.mp h).2]
      refine ⟨?_, by rwa [(isOpen_truncatedDomain hΩ.isOpen R).interior_eq]⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ := min (ε / 2) ((R - r₁) / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hr₁_lt))
      let y : Euclid3 := ((R - δ) / R) • x
      have hy_norm : ‖y‖ = R - δ := by
        have hpos : 0 < (R - δ) / R :=
          div_pos (by linarith [min_le_right (ε / 2) ((R - r₁) / 2)]) hR
        rw [norm_smul, Real.norm_of_nonneg hpos.le, hxS, div_mul_cancel₀ _ hR.ne']
      have hy_shell : y ∈ sphericalShell 3 r₁ R := by
        rw [mem_sphericalShell, hy_norm]
        constructor <;> linarith [min_le_right (ε / 2) ((R - r₁) / 2)]
      refine ⟨y, ts_sphShell_sub_truncDom hr₁_sub hy_shell, ?_⟩
      have hsub_y : x - y = (δ / R) • x := by
        have h1 : (1 : ℝ) - (R - δ) / R = δ / R := by field_simp [hR.ne']; ring
        dsimp only [y]
        rw [← h1, sub_smul, one_smul]
      rw [dist_eq_norm, hsub_y, norm_smul, Real.norm_of_nonneg (div_pos hδ_pos hR).le, hxS,
        div_mul_cancel₀ _ hR.ne']
      linarith [min_le_left (ε / 2) ((R - r₁) / 2)]

/-- Shrinking the cylinder radius and increasing the derivative bound preserves
`BoundaryGraphChart.MatchesCylinder` when the domain matches locally on a ball. -/
private lemma matchesCylinder_of_local_eq {C : BoundaryGraphChart 3}
    {r₀ r₀' M M' : ℝ} {Ω₁ Ω₂ : Set Euclid3}
    (hr_le : (2 * M' + 2) * r₀' ≤ (2 * M + 2) * r₀) (hr₀'_le : r₀' ≤ r₀)
    (hmatch : C.MatchesCylinder r₀ M Ω₁)
    (hagree_dom : ∀ y ∈ boundaryCylinder 3 r₀' M', C.fromCoord y ∈ Ω₂ ↔ C.fromCoord y ∈ Ω₁)
    (hagree_fr : ∀ y ∈ boundaryCylinder 3 r₀' M',
      C.fromCoord y ∈ frontier Ω₂ ↔ C.fromCoord y ∈ frontier Ω₁) :
    C.MatchesCylinder r₀' M' Ω₂ := by
  have hcyl_sub : boundaryCylinder 3 r₀' M' ⊆ boundaryCylinder 3 r₀ M := fun y hy ↦ by
    rw [mem_boundaryCylinder] at hy ⊢
    exact ⟨hy.1.trans_le hr₀'_le, hy.2.trans_le hr_le⟩
  rcases BoundaryGraphChart.matchesCylinder_iff.mp hmatch with ⟨h1, h2⟩
  rw [BoundaryGraphChart.matchesCylinder_iff]
  constructor
  · ext y
    simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
    constructor
    · rintro ⟨hmem, hy⟩
      have h1y := Set.ext_iff.mp h1 y
      simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq] at h1y
      exact ⟨hy, (h1y.mp ⟨(hagree_dom y hy).mp hmem, hcyl_sub hy⟩).2⟩
    · rintro ⟨hy, hlt⟩
      have h1y := Set.ext_iff.mp h1 y
      simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq] at h1y
      exact ⟨(hagree_dom y hy).mpr (h1y.mpr ⟨hcyl_sub hy, hlt⟩).1, hy⟩
  · ext y
    simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
    constructor
    · rintro ⟨hmem, hy⟩
      have h2y := Set.ext_iff.mp h2 y
      simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq] at h2y
      exact ⟨hy, (h2y.mp ⟨(hagree_fr y hy).mp hmem, hcyl_sub hy⟩).2⟩
    · rintro ⟨hy, heq⟩
      have h2y := Set.ext_iff.mp h2 y
      simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq] at h2y
      exact ⟨(hagree_fr y hy).mpr (h2y.mpr ⟨hcyl_sub hy, heq⟩).1, hy⟩

/-- Every truncated exterior $C^{1,1}$ domain $\Omega_R = \Omega \cap B(0, R)$ ($\Omega^c \subset
B(0, R)$) has a uniformly $C^{1,1}$ boundary. -/
theorem hasCkHolderBoundary_truncatedDomain {Ω : Set Euclid3} {R : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) :
    ∃ r₀ M : ℝ, HasCkHolderBoundary 1 1 r₀ M (truncatedDomain Ω R) := by
  obtain ⟨r₁, hr₁_pos, hr₁_lt, hr₁_sub⟩ :=
    exists_compl_subset_ball_lt hΩ.isExteriorOpenSet hR hcompl
  obtain ⟨rΩ, MΩ, hckΩ⟩ := hΩ.hasCkHolderBoundary
  obtain ⟨rB, MB, hckB⟩ := exists_hasCkHolderBoundary_ball3 (x₀ := (0 : Euclid3))
    le_rfl zero_le_one le_rfl hR
  rcases hasCkHolderBoundary_iff.mp hckΩ with ⟨_, _, _, _, hrΩ, hMΩ, hopenΩ, hchartsΩ⟩
  rcases hasCkHolderBoundary_iff.mp hckB with ⟨_, _, _, _, hrB, hMB, _, hchartsB⟩
  let M : ℝ := max MΩ MB
  have hM_pos : 0 < M := lt_of_lt_of_le hMΩ (le_max_left _ _)
  have hMΩ_le : MΩ ≤ M := le_max_left _ _
  have hMB_le : MB ≤ M := le_max_right _ _
  let r₀ : ℝ := min (min (rΩ * (2 * MΩ + 2) / (2 * M + 2)) (rB * (2 * MB + 2) / (2 * M + 2)))
    ((R - r₁) / (2 * (2 * M + 3)))
  have hr₀_pos : 0 < r₀ := by
    refine lt_min (lt_min ?_ ?_) ?_
    · positivity
    · positivity
    · exact div_pos (sub_pos.mpr hr₁_lt) (by positivity)
  have hnorm_cyl : ∀ y ∈ boundaryCylinder 3 r₀ M, ‖y‖ < (R - r₁) / 2 := by
    intro y hy
    rw [mem_boundaryCylinder] at hy
    have hsq := norm_sq_euclideanSplitJoin (n := 3) (by omega)
      (tangentialCoord y) (verticalCoord y)
    rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at hsq
    have hle : ‖y‖ ≤ ‖tangentialCoord y‖ + |verticalCoord y| := by
      rw [← sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (abs_nonneg _)), hsq]
      nlinarith [sq_abs (verticalCoord y), norm_nonneg (tangentialCoord y),
        abs_nonneg (verticalCoord y)]
    have hr₀_bound : r₀ ≤ (R - r₁) / (2 * (2 * M + 3)) := min_le_right _ _
    have hpos_denom : 0 < 2 * M + 3 := by linarith
    have hprod : (2 * M + 3) * r₀ ≤ (R - r₁) / 2 := by
      have := mul_le_mul_of_nonneg_left hr₀_bound hpos_denom.le
      have heq : (2 * M + 3) * ((R - r₁) / (2 * (2 * M + 3))) = (R - r₁) / 2 := by
        field_simp [hpos_denom.ne']
      linarith
    linarith [hy.1, hy.2]
  have hfront_eq := frontier_truncatedDomain hΩ.isExteriorOpenSet hR hcompl
  have hfrontΩ_sub : frontier Ω ⊆ ball 0 r₁ := fun x hx ↦ by
    have h2 := hx.2
    rw [hopenΩ.interior_eq] at h2
    exact hr₁_sub h2
  refine ⟨r₀, M, hasCkHolderBoundary_iff.mpr
    ⟨by omega, le_rfl, zero_le_one, le_rfl, hr₀_pos, hM_pos,
      isOpen_truncatedDomain hopenΩ R, fun z hz ↦ ?_⟩⟩
  rw [hfront_eq] at hz
  rcases hz with hzΩ | hzS
  · obtain ⟨C, hcent, h0, hcd, hbd, hhold, hmatch⟩ := hchartsΩ z hzΩ
    have hr₀_rΩ : r₀ ≤ rΩ := by
      have h1 : r₀ ≤ rΩ * (2 * MΩ + 2) / (2 * M + 2) := (min_le_left _ _).trans (min_le_left _ _)
      have h2 : rΩ * (2 * MΩ + 2) / (2 * M + 2) ≤ rΩ := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      exact h1.trans h2
    have hprod_le : (2 * M + 2) * r₀ ≤ (2 * MΩ + 2) * rΩ := by
      have h1 : r₀ ≤ rΩ * (2 * MΩ + 2) / (2 * M + 2) := (min_le_left _ _).trans (min_le_left _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * M + 2)
      rw [mul_div_cancel₀ _ (by positivity : (2 * M + 2 : ℝ) ≠ 0)] at h2
      linarith
    have hfrom_ball : ∀ y ∈ boundaryCylinder 3 r₀ M, C.fromCoord y ∈ ball (0 : Euclid3) R := by
      intro y hy
      rw [mem_ball_zero_iff, BoundaryGraphChart.fromCoord_apply, hcent]
      have hz_lt : ‖z‖ < r₁ := mem_ball_zero_iff.mp (hfrontΩ_sub hzΩ)
      have hrot : ‖C.rotation.symm y‖ = ‖y‖ := C.rotation.symm.norm_map y
      have hy_lt := hnorm_cyl y hy
      calc ‖z + C.rotation.symm y‖ ≤ ‖z‖ + ‖C.rotation.symm y‖ := norm_add_le _ _
        _ = ‖z‖ + ‖y‖ := by rw [hrot]
        _ < r₁ + (R - r₁) / 2 := by linarith
        _ < R := by linarith
    refine ⟨C, hcent, h0, hcd, fun m hm x ↦ (hbd m hm x).trans hMΩ_le,
      fun hγ a b ↦ (hhold hγ a b).trans (mul_le_mul_of_nonneg_right hMΩ_le (by positivity)), ?_⟩
    refine matchesCylinder_of_local_eq hprod_le hr₀_rΩ hmatch
      (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · simp only [mem_truncatedDomain, mem_ball_zero_iff.mp (hfrom_ball y hy), and_true]
    · rw [hfront_eq]
      simp only [mem_union, mem_sphere_zero_iff_norm]
      have hlt : ‖C.fromCoord y‖ < R := mem_ball_zero_iff.mp (hfrom_ball y hy)
      exact ⟨fun h ↦ h.resolve_right hlt.ne, Or.inl⟩
  · have hzB : z ∈ frontier (ball (0 : Euclid3) R) := by
      rwa [frontier_ball 0 hR.ne']
    obtain ⟨C, hcent, h0, hcd, hbd, hhold, hmatch⟩ := hchartsB z hzB
    have hr₀_rB : r₀ ≤ rB := by
      have h1 : r₀ ≤ rB * (2 * MB + 2) / (2 * M + 2) := (min_le_left _ _).trans (min_le_right _ _)
      have h2 : rB * (2 * MB + 2) / (2 * M + 2) ≤ rB := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      exact h1.trans h2
    have hprod_le : (2 * M + 2) * r₀ ≤ (2 * MB + 2) * rB := by
      have h1 : r₀ ≤ rB * (2 * MB + 2) / (2 * M + 2) := (min_le_left _ _).trans (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * M + 2)
      rw [mul_div_cancel₀ _ (by positivity : (2 * M + 2 : ℝ) ≠ 0)] at h2
      linarith
    have hfrom_gt : ∀ y ∈ boundaryCylinder 3 r₀ M, r₁ < ‖C.fromCoord y‖ := by
      intro y hy
      rw [BoundaryGraphChart.fromCoord_apply, hcent]
      have hz_eq : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hzS
      have hrot : ‖C.rotation.symm y‖ = ‖y‖ := C.rotation.symm.norm_map y
      have hy_lt := hnorm_cyl y hy
      have hrev := norm_sub_norm_le z (-(C.rotation.symm y))
      rw [sub_neg_eq_add, norm_neg] at hrev
      linarith
    refine ⟨C, hcent, h0, hcd, fun m hm x ↦ (hbd m hm x).trans hMB_le,
      fun hγ a b ↦ (hhold hγ a b).trans (mul_le_mul_of_nonneg_right hMB_le (by positivity)), ?_⟩
    refine matchesCylinder_of_local_eq hprod_le hr₀_rB hmatch
      (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · have hgt := hfrom_gt y hy
      have hmemΩ : C.fromCoord y ∈ Ω := by
        by_contra hnot
        have hlt := mem_ball_zero_iff.mp (hr₁_sub hnot)
        linarith
      simp only [mem_truncatedDomain, hmemΩ, true_and, mem_ball_zero_iff]
    · rw [hfront_eq, frontier_ball 0 hR.ne']
      have hgt := hfrom_gt y hy
      have hnot_frΩ : C.fromCoord y ∉ frontier Ω := fun h ↦
        (lt_asymm hgt (mem_ball_zero_iff.mp (hfrontΩ_sub h)))
      simp [hnot_frΩ]

/-- Transporting `HasLipschitzBoundary r₀ M D` via `tsEuc3ToProd` yields `TauCeti`'s
`IsLipschitzDomainWith` predicate. -/
theorem isLipschitzDomainWith_image_euclid3ToProd {D : Set Euclid3} {r₀ M : ℝ}
    (hL : HasLipschitzBoundary r₀ M D) :
    (tsEuc3ToProd '' D).IsLipschitzDomainWith (Real.toNNReal M) := by
  rcases hasLipschitzBoundary_iff.mp hL with ⟨_, hr₀, hM, hopen, hcharts⟩
  refine (Set.isLipschitzDomainWith_iff ..).mpr ⟨tsEuc3ToProd.toHomeomorph.isOpenMap D hopen,
    fun x hx ↦ ?_⟩
  have hfr : tsEuc3ToProd.symm x ∈ frontier D := by
    have hpre : frontier (tsEuc3ToProd '' D) = tsEuc3ToProd '' frontier D := by
      simpa using (tsEuc3ToProd.toHomeomorph.image_frontier D).symm
    rw [hpre] at hx
    rcases hx with ⟨z, hz, rfl⟩
    simpa using hz
  obtain ⟨C, hcent, h0, hlip, hmatch⟩ := hcharts (tsEuc3ToProd.symm x) hfr
  let eAff : WithLp 2 (ℝ × Euc2) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × Euc2) :=
    tsEuc3ToProd.symm.toAffineIsometryEquiv.trans
      ((AffineIsometryEquiv.vaddConst ℝ (-C.center)).trans
        (C.rotation.toAffineIsometryEquiv.trans tsEuc3ToProd.toAffineIsometryEquiv))
  have he_apply : ∀ w, eAff w = tsEuc3ToProd (C.toCoord (tsEuc3ToProd.symm w)) := by
    intro w
    simp [eAff, BoundaryGraphChart.toCoord_apply, vadd_eq_add, sub_eq_add_neg]
  have he_symm_apply : ∀ z, eAff.symm z = tsEuc3ToProd (C.fromCoord (tsEuc3ToProd.symm z)) := by
    intro z
    apply eAff.injective
    rw [AffineIsometryEquiv.apply_symm_apply, he_apply, LinearIsometryEquiv.symm_apply_apply,
      BoundaryGraphChart.toCoord_fromCoord, LinearIsometryEquiv.apply_symm_apply]
  have hex : eAff x = 0 := by
    rw [he_apply, ← hcent]
    simp [BoundaryGraphChart.toCoord_apply]
  refine (Set.isLipschitzDomainAtWith_iff ..).mpr
    ⟨eAff, C.profile, (2 * M + 2) * r₀, r₀, hex, ?_⟩
  rw [Set.isLipschitzChartWith_iff]
  refine ⟨by positivity, hr₀, h0, ?_, fun z hz ↦ ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM.le] using hlip a b
  · rw [he_symm_apply, tsEuc3ToProd.injective.mem_set_image]
    have hcyl : tsEuc3ToProd.symm z ∈ boundaryCylinder 3 r₀ M := by
      rwa [← mem_normalCylinder_euclid3ToProd_iff, LinearIsometryEquiv.apply_symm_apply]
    rcases BoundaryGraphChart.matchesCylinder_iff.mp hmatch with ⟨h1, _⟩
    have h1z := Set.ext_iff.mp h1 (tsEuc3ToProd.symm z)
    simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq, hcyl, and_true, true_and] at h1z
    simpa [tsEuc3ToProd_symm_apply] using h1z

end TruncatedGeometry

end TauCeti.PDE
