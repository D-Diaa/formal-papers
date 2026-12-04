module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Connected.PathConnected
public import PaperLib.Topology.JordanCurve.Enclosure
public import PaperLib.Topology.SurfaceMappingClass.BrickGraph
public import TauCeti.Topology.JordanCurve.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Subpath
import PaperLib.Topology.JordanCurve.ThetaCurve.Basic
import PaperLib.Topology.JordanCurve.ThetaCurve.Crosscut
import PaperLib.Topology.Path.Arc
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone
import TauCeti.Topology.JordanCurve.Path

/-!
# Injective Paths, Annular Crosscut Decomposition, and Half-Annulus Models

Provides the planar cut-and-glue infrastructure for the 2D Annulus Theorem:
1. Membership, closedness, and compactness lemmas for `openAnnulus` and `closedAnnulus`.
2. `exists_injective_path_of_isOpen_isConnected`: any two distinct points in an open connected
   subset of `ℂ` are joined by an injective path inside that subset.
3. `exists_annular_quad_decomposition`: double crosscut decomposition of a nested Jordan annulus
   `TauCeti.jordanAnnulus C₁ C₂` into two Jordan domains `filledHull J⁺` and `filledHull J⁻`
   meeting along two disjoint cross-arcs.
4. `exists_homeomorph_prodI_filledHull_fourSides`, `upperHalfAnnulusHomeomorph`, and
   `lowerHalfAnnulusHomeomorph` for gluing the two half-annuli.
-/

public section

noncomputable section

open Bornology Complex Function Metric Real Set TauCeti Topology
open scoped unitInterval

namespace TopologicalSpace

theorem mem_openAnnulus {r₁ r₂ : ℝ} {z : ℂ} :
    z ∈ openAnnulus r₁ r₂ ↔ r₁ < ‖z‖ ∧ ‖z‖ < r₂ := mem_openAnnulus_iff

theorem mem_closedAnnulus {r₁ r₂ : ℝ} {z : ℂ} :
    z ∈ closedAnnulus r₁ r₂ ↔ r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂ := mem_closedAnnulus_iff

theorem isClosed_closedAnnulus (r₁ r₂ : ℝ) : IsClosed (closedAnnulus r₁ r₂) := by
  have : closedAnnulus r₁ r₂ = {z : ℂ | r₁ ≤ ‖z‖} ∩ {z : ℂ | ‖z‖ ≤ r₂} := by
    ext z; simp [mem_closedAnnulus_iff]
  rw [this]
  exact (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

theorem isCompact_closedAnnulus (r₁ r₂ : ℝ) : IsCompact (closedAnnulus r₁ r₂) := by
  have : closedAnnulus r₁ r₂ = closedBall (0 : ℂ) r₂ ∩ {z : ℂ | r₁ ≤ ‖z‖} := by
    ext z; simp [mem_closedAnnulus_iff, and_comm]
  rw [this]
  exact (isCompact_closedBall (0 : ℂ) r₂).inter_right (isClosed_le continuous_const continuous_norm)

/-! ### Section 1: Injective paths in open connected subsets of `ℂ` -/

section InjectivePaths

private lemma path_trans_inj {X : Type*} [TopologicalSpace X] {a b c : X}
    {γ₁ : Path a b} {γ₂ : Path b c} (h₁ : Injective γ₁) (h₂ : Injective γ₂)
    (hmeet : range γ₁ ∩ range γ₂ ⊆ {b}) : Injective (γ₁.trans γ₂) := by
  intro s t hst
  rw [Path.trans_apply, Path.trans_apply] at hst
  split_ifs at hst with hs ht ht
  · have h : (2 : ℝ) * s = 2 * t := congrArg Subtype.val (h₁ hst)
    exact Subtype.ext (by linarith)
  · have hb : γ₁ ⟨2 * s, ⟨by linarith [s.2.1], by linarith⟩⟩ = b :=
      hmeet ⟨mem_range_self _, hst ▸ mem_range_self _⟩
    have hs1 : (2 : ℝ) * s = 1 := congrArg Subtype.val (h₁ (hb.trans γ₁.target.symm))
    have ht0 : 2 * (t : ℝ) - 1 = 0 :=
      congrArg Subtype.val (h₂ (hst.symm.trans (hb.trans γ₂.source.symm)))
    exact Subtype.ext (by linarith)
  · have hb : γ₁ ⟨2 * t, ⟨by linarith [t.2.1], by linarith⟩⟩ = b :=
      hmeet ⟨mem_range_self _, hst.symm ▸ mem_range_self _⟩
    have ht1 : (2 : ℝ) * t = 1 := congrArg Subtype.val (h₁ (hb.trans γ₁.target.symm))
    have hs0 : 2 * (s : ℝ) - 1 = 0 :=
      congrArg Subtype.val (h₂ (hst.trans (hb.trans γ₂.source.symm)))
    exact Subtype.ext (by linarith)
  · have h : 2 * (s : ℝ) - 1 = 2 * (t : ℝ) - 1 := congrArg Subtype.val (h₂ hst)
    exact Subtype.ext (by linarith)

private lemma mem_injReachable_of_mem_ball {U : Set ℂ} {p w z : ℂ} {r : ℝ}
    (hball : ball w r ⊆ U) (hz : z ∈ ball w r)
    (hw : w = p ∨ ∃ γ : Path p w, Injective γ ∧ range γ ⊆ U) :
    z = p ∨ ∃ γ : Path p z, Injective γ ∧ range γ ⊆ U := by
  by_cases hzp : z = p
  · exact Or.inl hzp
  right
  have hw_ball : w ∈ ball w r := mem_ball_self (pos_of_mem_ball hz)
  have hseg_sub : range (Path.segment w z) ⊆ U := by
    rw [Path.range_segment]
    exact ((convex_ball w r).segment_subset hw_ball hz).trans hball
  rcases hw with rfl | ⟨γ, hγ_inj, hγ_sub⟩
  · exact ⟨Path.segment w z, Path.segment_injective_of_ne (Ne.symm hzp), hseg_sub⟩
  by_cases hzw : z = w
  · exact ⟨γ.cast rfl hzw, hγ_inj, by simpa using hγ_sub⟩
  let seg : Path w z := Path.segment w z
  have hseg_inj : Injective seg := Path.segment_injective_of_ne (Ne.symm hzw)
  let A : Set I := {t : I | seg t ∈ range γ}
  have hA_closed : IsClosed A :=
    (isCompact_range γ.continuous).isClosed.preimage seg.continuous
  have hA_ne : A.Nonempty := ⟨0, by rw [mem_ofPred_eq, seg.source]; exact γ.target_mem_range⟩
  obtain ⟨t₀, ht₀A, ht₀_max⟩ := hA_closed.isCompact.exists_isMaxOn hA_ne continuousOn_id
  obtain ⟨u₀, hu₀⟩ := ht₀A
  by_cases ht1 : t₀ = 1
  · have hgu : γ u₀ = z := hu₀.trans (ht1 ▸ seg.target)
    have hu0 : (0 : I) ≠ u₀ := fun h ↦ hzp (hgu.symm.trans (h ▸ γ.source))
    refine ⟨(γ.subpath 0 u₀).cast γ.source.symm hgu.symm,
      (Path.injective_subpath_iff hγ_inj 0 u₀).mpr hu0, ?_⟩
    rw [Path.cast_coe, Path.range_subpath]
    exact (image_subset_range _ _).trans hγ_sub
  by_cases hu0 : u₀ = 0
  · have hst0 : seg t₀ = p := hu₀.symm.trans (hu0 ▸ γ.source)
    refine ⟨(seg.subpath t₀ 1).cast hst0.symm seg.target.symm,
      (Path.injective_subpath_iff hseg_inj t₀ 1).mpr ht1, ?_⟩
    rw [Path.cast_coe, Path.range_subpath]
    exact (image_subset_range _ _).trans hseg_sub
  let γ₁ : Path p (seg t₀) := (γ.subpath 0 u₀).cast γ.source.symm hu₀.symm
  let γ₂ : Path (seg t₀) z := (seg.subpath t₀ 1).cast rfl seg.target.symm
  have hγ₁_inj : Injective γ₁ := (Path.injective_subpath_iff hγ_inj 0 u₀).mpr (Ne.symm hu0)
  have hγ₂_inj : Injective γ₂ := (Path.injective_subpath_iff hseg_inj t₀ 1).mpr ht1
  have hmeet : range γ₁ ∩ range γ₂ ⊆ {seg t₀} := by
    rintro x ⟨hx₁, hx₂⟩
    have hxγ : x ∈ range γ := by
      rw [Path.cast_coe, Path.range_subpath] at hx₁; exact image_subset_range _ _ hx₁
    rw [Path.cast_coe, Path.range_subpath, uIcc_of_le (show t₀ ≤ (1 : I) from t₀.2.2)] at hx₂
    obtain ⟨t, htIcc, rfl⟩ := hx₂
    have hteq : t = t₀ := le_antisymm (ht₀_max hxγ) htIcc.1
    simp [hteq]
  refine ⟨γ₁.trans γ₂, path_trans_inj hγ₁_inj hγ₂_inj hmeet, ?_⟩
  rw [Path.trans_range]
  refine union_subset ?_ ?_
  · rw [Path.cast_coe, Path.range_subpath]; exact (image_subset_range _ _).trans hγ_sub
  · rw [Path.cast_coe, Path.range_subpath]; exact (image_subset_range _ _).trans hseg_sub

/-- Any two distinct points `p ≠ q` in an open connected subset `U ⊆ ℂ` are joined by an
injective path lying entirely in `U`. -/
theorem exists_injective_path_of_isOpen_isConnected {U : Set ℂ}
    (hU : IsOpen U) (hconn : IsConnected U) {p q : ℂ} (hp : p ∈ U) (hq : q ∈ U) (hpq : p ≠ q) :
    ∃ γ : Path p q, Injective γ ∧ range γ ⊆ U := by
  let S : Set ℂ := {w ∈ U | w = p ∨ ∃ γ : Path p w, Injective γ ∧ range γ ⊆ U}
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]; intro w hw
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU w hw.1
    exact ⟨r, hr, fun z hz ↦ ⟨hball hz, mem_injReachable_of_mem_ball hball hz hw.2⟩⟩
  have hcompl_open : IsOpen (U \ S) := by
    rw [Metric.isOpen_iff]; intro w hw
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU w hw.1
    refine ⟨r / 2, half_pos hr, fun z hz ↦ ⟨hball (Metric.ball_subset_ball (by linarith) hz),
      fun hzS ↦ hw.2 ⟨hw.1, mem_injReachable_of_mem_ball (r := r / 2) ?_ ?_ hzS.2⟩⟩⟩
    · intro u hu; apply hball
      have h1 : dist u w ≤ dist u z + dist z w := dist_triangle u z w
      rw [mem_ball] at hu hz ⊢; linarith
    · rw [mem_ball, dist_comm]; exact mem_ball.mp hz
  have hsub : U ⊆ S ∪ (U \ S) := fun x hx ↦ by
    by_cases hxS : x ∈ S
    · exact Or.inl hxS
    · exact Or.inr ⟨hx, hxS⟩
  have hUS : (U ∩ S).Nonempty := ⟨p, hp, hp, Or.inl rfl⟩
  have hU_sub_S : U ⊆ S := by
    by_contra hnot
    obtain ⟨w, hwU, hwS⟩ := not_subset.mp hnot
    obtain ⟨x, -, hxS, -, hxnotS⟩ :=
      hconn.isPreconnected S (U \ S) hS_open hcompl_open hsub hUS ⟨w, hwU, hwU, hwS⟩
    exact hxnotS hxS
  exact (hU_sub_S hq).2.resolve_left hpq.symm

end InjectivePaths

/-! ### Section 2: Splitting Jordan curves, bridging arcs, and Janiszewski connectedness -/

section AnnularArcs

private lemma exists_two_arcs_of_isJordanCurve {C : Set ℂ} (hC : IsJordanCurve C)
    {a b : ℂ} (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b) :
    ∃ (p₁ p₂ : Path a b), Injective p₁ ∧ Injective p₂ ∧
      range p₁ ∪ range p₂ = C ∧ range p₁ ∩ range p₂ = {a, b} := by
  obtain ⟨e⟩ := isJordanCurve_iff.mp hC
  let u : Circle := e ⟨a, ha⟩
  let v : Circle := e ⟨b, hb⟩
  have huv : u ≠ v := fun h ↦ hab (congrArg Subtype.val (e.injective h))
  let f : Circle → ℂ := Subtype.val ∘ e.symm
  have hf_cont : Continuous f := continuous_subtype_val.comp e.symm.continuous
  have hf_inj : Injective f := Subtype.val_injective.comp e.symm.injective
  have hfu : f u = a := congrArg Subtype.val (e.symm_apply_apply ⟨a, ha⟩)
  have hfv : f v = b := congrArg Subtype.val (e.symm_apply_apply ⟨b, hb⟩)
  let p₁ : Path a b := ((Circle.path u v).map hf_cont).cast hfu.symm hfv.symm
  let p₂ : Path a b := ((Circle.path v u).symm.map hf_cont).cast hfu.symm hfv.symm
  have hr₁ : range p₁ = f '' range (Circle.path u v) := by
    rw [Path.cast_coe, Path.map_coe, range_comp]
  have hr₂ : range p₂ = f '' range (Circle.path v u) := by
    rw [Path.cast_coe, Path.map_coe, range_comp, Path.symm_range]
  refine ⟨p₁, p₂,
    Path.injective_map_of_injective (Circle.path_injective_of_ne huv) hf_cont hf_inj,
    Path.injective_map_of_injective
      ((Path.injective_symm_iff _).mpr (Circle.path_injective_of_ne huv.symm)) hf_cont hf_inj,
    ?_, ?_⟩
  · rw [hr₁, hr₂, ← image_union, Circle.range_path_union_range_path huv, image_univ]
    ext z; simp only [mem_range, f, comp_apply]
    constructor
    · rintro ⟨w, rfl⟩; exact (e.symm w).2
    · intro hz; exact ⟨e ⟨z, hz⟩, congrArg Subtype.val (e.symm_apply_apply ⟨z, hz⟩)⟩
  · rw [hr₁, hr₂, ← image_inter hf_inj, Circle.range_path_inter_range_path huv,
      image_pair, hfu, hfv]

private lemma exists_arc_from_collars {V : Set ℂ} (hV_open : IsOpen V) (hV_conn : IsConnected V)
    {a₁ x₁ x₂ a₂ : ℂ} (ρ₁ : Path a₁ x₁) (ρ₂ : Path x₂ a₂)
    (hρ₁_inj : Injective ρ₁) (hρ₂_inj : Injective ρ₂)
    (hρ₁_V : ρ₁ '' Ioc (0 : I) 1 ⊆ V) (hρ₂_V : ρ₂ '' Ico (0 : I) 1 ⊆ V)
    (ha₁_not : a₁ ∉ V) (ha₂_not : a₂ ∉ V) (hdisj : Disjoint (range ρ₁) (range ρ₂)) :
    ∃ α : Path a₁ a₂, Injective α ∧ α '' Ioo (0 : I) 1 ⊆ V := by
  have hx₁V : x₁ ∈ V := hρ₁_V ⟨1, ⟨zero_lt_one, le_rfl⟩, ρ₁.target⟩
  have hx₂V : x₂ ∈ V := hρ₂_V ⟨0, ⟨le_rfl, zero_lt_one⟩, ρ₂.source⟩
  have hxne : x₁ ≠ x₂ := fun h ↦
    disjoint_left.mp hdisj ρ₁.target_mem_range (h ▸ ρ₂.source_mem_range)
  obtain ⟨γ₀, hγ₀_inj, hγ₀_V⟩ :=
    exists_injective_path_of_isOpen_isConnected hV_open hV_conn hx₁V hx₂V hxne
  let A₁ : Set I := {t : I | γ₀ t ∈ range ρ₁}
  have hA₁_cl : IsClosed A₁ := (isCompact_range ρ₁.continuous).isClosed.preimage γ₀.continuous
  have hA₁_ne : A₁.Nonempty := ⟨0, by rw [mem_ofPred_eq, γ₀.source]; exact ρ₁.target_mem_range⟩
  obtain ⟨t₁, ht₁A, ht₁_max⟩ := hA₁_cl.isCompact.exists_isMaxOn hA₁_ne continuousOn_id
  obtain ⟨u₁, hu₁⟩ := ht₁A
  have hu₁_pos : (0 : I) < u₁ := lt_of_le_of_ne (show (0 : I) ≤ u₁ from u₁.2.1) fun h0 ↦
    ha₁_not (hγ₀_V ⟨t₁, hu₁.symm.trans (h0 ▸ ρ₁.source)⟩)
  let A₂ : Set I := {t : I | t₁ ≤ t ∧ γ₀ t ∈ range ρ₂}
  have hA₂_cl : IsClosed A₂ :=
    isClosed_Ici.inter ((isCompact_range ρ₂.continuous).isClosed.preimage γ₀.continuous)
  have hA₂_ne : A₂.Nonempty :=
    ⟨1, show t₁ ≤ (1 : I) from t₁.2.2, by rw [γ₀.target]; exact ρ₂.source_mem_range⟩
  obtain ⟨t₂, ht₂A, ht₂_min⟩ := hA₂_cl.isCompact.exists_isMinOn hA₂_ne continuousOn_id
  obtain ⟨u₂, hu₂⟩ := ht₂A.2
  have ht₁₂ : t₁ < t₂ := lt_of_le_of_ne ht₂A.1 fun h ↦
    disjoint_left.mp hdisj ⟨u₁, hu₁⟩ ⟨u₂, hu₂.trans (congrArg γ₀ h.symm)⟩
  have hu₂_lt1 : u₂ < (1 : I) := lt_of_le_of_ne (show u₂ ≤ (1 : I) from u₂.2.2) fun h1 ↦
    ha₂_not (hγ₀_V ⟨t₂, hu₂.symm.trans (h1 ▸ ρ₂.target)⟩)
  let α₁ : Path a₁ (γ₀ t₁) := (ρ₁.subpath 0 u₁).cast ρ₁.source.symm hu₁.symm
  let α₂ : Path (γ₀ t₁) (γ₀ t₂) := γ₀.subpath t₁ t₂
  let α₃ : Path (γ₀ t₂) a₂ := (ρ₂.subpath u₂ 1).cast hu₂.symm ρ₂.target.symm
  have hα₁_inj : Injective α₁ := (Path.injective_subpath_iff hρ₁_inj 0 u₁).mpr hu₁_pos.ne
  have hα₂_inj : Injective α₂ := (Path.injective_subpath_iff hγ₀_inj t₁ t₂).mpr ht₁₂.ne
  have hα₃_inj : Injective α₃ := (Path.injective_subpath_iff hρ₂_inj u₂ 1).mpr hu₂_lt1.ne
  have hmeet₁₂ : range α₁ ∩ range α₂ ⊆ {γ₀ t₁} := by
    rintro z ⟨hz₁, hz₂⟩
    have hzρ₁ : z ∈ range ρ₁ := by
      rw [Path.cast_coe, Path.range_subpath] at hz₁; exact image_subset_range _ _ hz₁
    rw [Path.range_subpath, uIcc_of_le ht₁₂.le] at hz₂
    obtain ⟨t, htIcc, rfl⟩ := hz₂
    have hteq : t = t₁ := le_antisymm (ht₁_max hzρ₁) htIcc.1
    simp [hteq]
  let α₁₂ : Path a₁ (γ₀ t₂) := α₁.trans α₂
  have hα₁₂_inj : Injective α₁₂ := path_trans_inj hα₁_inj hα₂_inj hmeet₁₂
  have hmeet₁₂₃ : range α₁₂ ∩ range α₃ ⊆ {γ₀ t₂} := by
    rintro z ⟨hz₁₂, hz₃⟩
    have hzρ₂ : z ∈ range ρ₂ := by
      rw [Path.cast_coe, Path.range_subpath] at hz₃; exact image_subset_range _ _ hz₃
    rw [Path.trans_range] at hz₁₂
    rcases hz₁₂ with hz₁ | hz₂
    · have hzρ₁ : z ∈ range ρ₁ := by
        rw [Path.cast_coe, Path.range_subpath] at hz₁; exact image_subset_range _ _ hz₁
      exact (disjoint_left.mp hdisj hzρ₁ hzρ₂).elim
    · rw [Path.range_subpath, uIcc_of_le ht₁₂.le] at hz₂
      obtain ⟨t, htIcc, rfl⟩ := hz₂
      have hteq : t = t₂ := le_antisymm htIcc.2 (ht₂_min ⟨htIcc.1, hzρ₂⟩)
      simp [hteq]
  refine ⟨α₁₂.trans α₃, path_trans_inj hα₁₂_inj hα₃_inj hmeet₁₂₃, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  rw [Path.trans_apply]
  split_ifs with hs₁
  · rw [Path.trans_apply]
    split_ifs with hs₂
    · have hmem : α₁ ⟨2 * (2 * (s : ℝ)), ⟨by linarith [s.2.1], by linarith⟩⟩ ∈
          ρ₁ '' Ioc (0 : I) 1 := by
        refine ⟨Icc.convexComb 0 u₁ ⟨2 * (2 * (s : ℝ)), ⟨by linarith [s.2.1], by linarith⟩⟩,
          ⟨?_, (Icc.convexComb 0 u₁ _).2.2⟩, rfl⟩
        change (0 : ℝ) < (1 - (2 * (2 * (s : ℝ)))) * (0 : ℝ) + (2 * (2 * (s : ℝ))) * (u₁ : ℝ)
        have hs0 : (0 : ℝ) < s := hs.1
        have hu10 : (0 : ℝ) < u₁ := hu₁_pos
        nlinarith
      exact hρ₁_V hmem
    · exact hγ₀_V (mem_range_self _)
  · have hmem : α₃ ⟨2 * (s : ℝ) - 1, ⟨by linarith, by linarith [s.2.2]⟩⟩ ∈
        ρ₂ '' Ico (0 : I) 1 := by
      refine ⟨Icc.convexComb u₂ 1 ⟨2 * (s : ℝ) - 1, ⟨by linarith, by linarith [s.2.2]⟩⟩,
        ⟨(Icc.convexComb u₂ 1 _).2.1, ?_⟩, rfl⟩
      change (1 - (2 * (s : ℝ) - 1)) * (u₂ : ℝ) + (2 * (s : ℝ) - 1) * (1 : ℝ) < 1
      have hs1' : (s : ℝ) < 1 := hs.2
      have hu2' : (u₂ : ℝ) < 1 := hu₂_lt1
      nlinarith
    exact hρ₂_V hmem

private lemma exists_outward_collar {C : Set ℂ} (hC : IsJordanCurve C)
    (V : Set ℂ) {a : ℂ} (ha : a ∈ C) (ha_nhds : ∃ r > 0, ball a r ∩ jordanOutside C ⊆ V) :
    ∃ (x : ℂ) (ρ : Path a x), Injective ρ ∧ ρ '' Ioc (0 : I) 1 ⊆ V := by
  obtain ⟨e, heS, -, heD⟩ := hC.exists_homeomorph_image_sphere
  obtain ⟨u, huS, hua⟩ : a ∈ e '' sphere 0 1 := heS.symm ▸ ha
  have hunorm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp huS
  obtain ⟨r, hr, hball⟩ := ha_nhds
  have hcont : ContinuousAt (fun t : ℝ ↦ e ((1 + t) • u)) 0 :=
    (e.continuous.comp ((continuous_const.add continuous_id).smul continuous_const)).continuousAt
  have h0 : e ((1 + (0 : ℝ)) • u) = a := by simpa using hua
  obtain ⟨δ, hδ, hδball⟩ := Metric.continuousAt_iff.mp hcont r hr
  set ε := δ / 2 with hε_def
  have hε : 0 < ε := half_pos hδ
  let ρ : Path a (e ((1 + ε) • u)) :=
    { toFun := fun t ↦ e ((1 + ε * (t : ℝ)) • u)
      continuous_toFun :=
        e.continuous.comp ((continuous_const.add (continuous_const.mul continuous_subtype_val)).smul
          continuous_const)
      source' := by simp [hua]
      target' := by simp }
  refine ⟨e ((1 + ε) • u), ρ, ?_, ?_⟩
  · intro s t hst
    have h2 : ((1 + ε * (s : ℝ)) - (1 + ε * (t : ℝ))) • u = 0 := by
      rw [sub_smul]; exact sub_eq_zero.mpr (e.injective hst)
    have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hunorm; norm_num at hunorm
    have h3 : (1 + ε * (s : ℝ)) - (1 + ε * (t : ℝ)) = 0 := (smul_eq_zero.mp h2).resolve_right hu0
    exact Subtype.ext (by nlinarith)
  · rintro _ ⟨t, ht, rfl⟩
    apply hball; refine ⟨?_, ?_⟩
    · change dist (e ((1 + ε * (t : ℝ)) • u)) a < r
      rw [← h0]; apply hδball
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hε.le t.2.1)]
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      nlinarith [hε_def]
    · rw [mem_jordanOutside_iff, ← heD]
      change e ((1 + ε * (t : ℝ)) • u) ∉ e '' closedBall 0 1
      rw [e.injective.mem_set_image, mem_closedBall_zero_iff, norm_smul, hunorm, mul_one,
        Real.norm_of_nonneg (by nlinarith [t.2.1])]
      have ht0 : (0 : ℝ) < t := ht.1
      nlinarith

private lemma exists_inward_collar {C : Set ℂ} (hC : IsJordanCurve C)
    (V : Set ℂ) {a : ℂ} (ha : a ∈ C) (ha_nhds : ∃ r > 0, ball a r ∩ jordanInside C ⊆ V) :
    ∃ (x : ℂ) (ρ : Path x a), Injective ρ ∧ ρ '' Ico (0 : I) 1 ⊆ V := by
  obtain ⟨e, heS, heB, -⟩ := hC.exists_homeomorph_image_sphere
  obtain ⟨u, huS, hua⟩ : a ∈ e '' sphere 0 1 := heS.symm ▸ ha
  have hunorm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp huS
  obtain ⟨r, hr, hball⟩ := ha_nhds
  have hcont : ContinuousAt (fun t : ℝ ↦ e ((1 - t) • u)) 0 :=
    (e.continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)).continuousAt
  have h0 : e ((1 - (0 : ℝ)) • u) = a := by simpa using hua
  obtain ⟨δ, hδ, hδball⟩ := Metric.continuousAt_iff.mp hcont r hr
  set ε := min (δ / 2) (1 / 2)
  have hε0 : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hε1 : ε ≤ 1 / 2 := min_le_right _ _
  have hεδ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  let ρ : Path (e ((1 - ε) • u)) a :=
    { toFun := fun t ↦ e ((1 - ε * (1 - (t : ℝ))) • u)
      continuous_toFun :=
        e.continuous.comp ((continuous_const.sub (continuous_const.mul
          (continuous_const.sub continuous_subtype_val))).smul continuous_const)
      source' := by simp
      target' := by simp [hua] }
  refine ⟨e ((1 - ε) • u), ρ, ?_, ?_⟩
  · intro s t hst
    have h2 : ((1 - ε * (1 - (s : ℝ))) - (1 - ε * (1 - (t : ℝ)))) • u = 0 := by
      rw [sub_smul]; exact sub_eq_zero.mpr (e.injective hst)
    have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hunorm; norm_num at hunorm
    have h3 : (1 - ε * (1 - (s : ℝ))) - (1 - ε * (1 - (t : ℝ))) = 0 :=
      (smul_eq_zero.mp h2).resolve_right hu0
    exact Subtype.ext (by nlinarith)
  · rintro _ ⟨t, ht, rfl⟩
    apply hball; refine ⟨?_, ?_⟩
    · change dist (e ((1 - ε * (1 - (t : ℝ))) • u)) a < r
      rw [← h0]; apply hδball
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hε0.le (sub_nonneg.mpr t.2.2))]
      have ht0 : (0 : ℝ) ≤ t := t.2.1
      nlinarith
    · rw [jordanInside_def, ← heB]
      change e ((1 - ε * (1 - (t : ℝ))) • u) ∈ e '' ball 0 1
      rw [e.injective.mem_set_image, mem_ball_zero_iff, norm_smul, hunorm, mul_one,
        Real.norm_of_nonneg (by nlinarith [t.2.1, t.2.2])]
      have ht1 : (t : ℝ) < 1 := ht.2
      nlinarith

private lemma exists_cross_arc_in_open_connected {C₁ C₂ : Set ℂ}
    (hC₁ : IsJordanCurve C₁) (hC₂ : IsJordanCurve C₂) (hEnc : JordanStrictlyEncloses C₁ C₂)
    {V : Set ℂ} (hV_open : IsOpen V) (hV_conn : IsConnected V)
    (hV_sub : V ⊆ jordanAnnulus C₁ C₂)
    {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ C₁) (ha₂ : a₂ ∈ C₂)
    (ha₁_nhds : ∃ r > 0, ball a₁ r ∩ jordanOutside C₁ ⊆ V)
    (ha₂_nhds : ∃ r > 0, ball a₂ r ∩ jordanInside C₂ ⊆ V) :
    ∃ α : Path a₁ a₂, Injective α ∧ α '' Ioo (0 : I) 1 ⊆ V := by
  have ha12 : a₁ ≠ a₂ := hEnc.disjoint.ne_of_mem ha₁ ha₂
  obtain ⟨r₁, hr₁, hb₁⟩ := ha₁_nhds
  obtain ⟨r₂, hr₂, hb₂⟩ := ha₂_nhds
  set d := dist a₁ a₂
  have hd : 0 < d := dist_pos.mpr ha12
  let r₁' := min r₁ (d / 3)
  let r₂' := min r₂ (d / 3)
  obtain ⟨x₁, ρ₁, hρ₁_inj, hρ₁_V⟩ := exists_outward_collar hC₁ (V ∩ ball a₁ r₁') ha₁
    ⟨r₁', lt_min hr₁ (by positivity), fun z ⟨hzb, hzo⟩ ↦
      ⟨hb₁ ⟨Metric.ball_subset_ball (min_le_left _ _) hzb, hzo⟩, hzb⟩⟩
  obtain ⟨x₂, ρ₂, hρ₂_inj, hρ₂_V⟩ := exists_inward_collar hC₂ (V ∩ ball a₂ r₂') ha₂
    ⟨r₂', lt_min hr₂ (by positivity), fun z ⟨hzb, hzi⟩ ↦
      ⟨hb₂ ⟨Metric.ball_subset_ball (min_le_left _ _) hzb, hzi⟩, hzb⟩⟩
  have hdisj : Disjoint (range ρ₁) (range ρ₂) := by
    rw [disjoint_left]; rintro z ⟨t₁, rfl⟩ ⟨t₂, ht₂⟩
    have hz₁ : dist (ρ₁ t₁) a₁ < d / 3 := by
      rcases eq_or_lt_of_le (show (0 : I) ≤ t₁ from t₁.2.1) with h0 | h0
      · rw [← h0, ρ₁.source, dist_self]; positivity
      · exact (mem_ball.mp (hρ₁_V ⟨t₁, ⟨h0, show t₁ ≤ (1 : I) from t₁.2.2⟩, rfl⟩).2).trans_le
          (min_le_right _ _)
    have hz₂ : dist (ρ₁ t₁) a₂ < d / 3 := by
      rcases eq_or_lt_of_le (show t₂ ≤ (1 : I) from t₂.2.2) with h1 | h1
      · rw [← ht₂, h1, ρ₂.target, dist_self]; positivity
      · rw [← ht₂]
        exact (mem_ball.mp (hρ₂_V ⟨t₂, ⟨show (0 : I) ≤ t₂ from t₂.2.1, h1⟩, rfl⟩).2).trans_le
          (min_le_right _ _)
    have htri := dist_triangle a₁ (ρ₁ t₁) a₂
    rw [dist_comm a₁ (ρ₁ t₁)] at htri; linarith
  exact exists_arc_from_collars hV_open hV_conn ρ₁ ρ₂ hρ₁_inj hρ₂_inj
    (fun z hz ↦ (hρ₁_V hz).1) (fun z hz ↦ (hρ₂_V hz).1)
    (fun h ↦ (mem_jordanAnnulus_iff.mp (hV_sub h)).2 (subset_filledHull ha₁))
    (fun h ↦ (mem_jordanInside_iff.mp (mem_jordanAnnulus_iff.mp (hV_sub h)).1).2 ha₂) hdisj

private lemma isConnected_jordanAnnulus_sdiff_arc {C₁ C₂ : Set ℂ}
    (hC₁ : IsJordanCurve C₁) (hC₂ : IsJordanCurve C₂) (hEnc : JordanStrictlyEncloses C₁ C₂)
    {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ C₁) (ha₂ : a₂ ∈ C₂)
    {α : Path a₁ a₂} (hα_inj : Injective α) (hα_ann : α '' Ioo (0 : I) 1 ⊆ jordanAnnulus C₁ C₂) :
    IsConnected (jordanAnnulus C₁ C₂ \ range α) := by
  have hH₁_in₂ : filledHull C₁ ⊆ jordanInside C₂ := hEnc.filledHull_subset_jordanInside hC₁ hC₂
  have hα_inter_H₁ : filledHull C₁ ∩ range α = {a₁} := by
    ext z; constructor
    · rintro ⟨hzH, t, rfl⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) t.2 with rfl | rfl | ht
      · exact α.source
      · rw [α.target] at hzH; exact ((mem_jordanInside_iff.mp (hH₁_in₂ hzH)).2 ha₂).elim
      · exact ((mem_jordanAnnulus_iff.mp (hα_ann ⟨t, ht, rfl⟩)).2 hzH).elim
    · rintro rfl; exact ⟨subset_filledHull ha₁, α.source_mem_range⟩
  have hα_inter_C₂ : (filledHull C₁ ∪ range α) ∩ C₂ = {a₂} := by
    ext z; constructor
    · rintro ⟨hzH | ⟨t, rfl⟩, hzC₂⟩
      · exact ((mem_jordanInside_iff.mp (hH₁_in₂ hzH)).2 hzC₂).elim
      · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) t.2 with rfl | rfl | ht
        · rw [α.source] at hzC₂; exact (disjoint_left.mp hEnc.disjoint ha₁ hzC₂).elim
        · exact α.target
        · exact ((mem_jordanInside_iff.mp (mem_jordanAnnulus_iff.mp
            (hα_ann ⟨t, ht, rfl⟩)).1).2 hzC₂).elim
    · rintro rfl; exact ⟨Or.inr α.target_mem_range, ha₂⟩
  have hne : (jordanAnnulus C₁ C₂ \ range α).Nonempty := by
    obtain ⟨b₁, hb₁, hba⟩ : ∃ b₁ ∈ C₁, b₁ ≠ a₁ := by
      by_contra h; push Not at h
      exact hC₁.not_subsingleton fun x hx y hy ↦ (h x hx).trans (h y hy).symm
    have hb₁_notα : b₁ ∉ range α := fun h ↦
      hba (mem_singleton_iff.mp (hα_inter_H₁ ▸ ⟨subset_filledHull hb₁, h⟩))
    have hopen : IsOpen (jordanInside C₂ \ range α) :=
      hC₂.isClosed.isOpen_jordanInside.sdiff (isCompact_range α.continuous).isClosed
    have hb₁_mem : b₁ ∈ jordanInside C₂ \ range α :=
      ⟨jordanStrictlyEncloses_iff.mp hEnc hb₁, hb₁_notα⟩
    have hb₁_fr : b₁ ∈ closure (jordanOutside C₁) :=
      frontier_subset_closure (hC₁.frontier_jordanOutside.symm ▸ hb₁)
    obtain ⟨u, hu_mem, hu_out⟩ := mem_closure_iff.mp hb₁_fr _ hopen hb₁_mem
    exact ⟨u, mem_jordanAnnulus_iff.mpr ⟨hu_mem.1, mem_jordanOutside_iff.mp hu_out⟩, hu_mem.2⟩
  refine ⟨hne, isPreconnected_of_forall_pair fun z hz w hw ↦ ?_⟩
  have hzA := mem_jordanAnnulus_iff.mp hz.1
  have hwA := mem_jordanAnnulus_iff.mp hw.1
  have hS_sep : w ∈ connectedComponentIn (filledHull C₁)ᶜ z := by
    rw [← jordanOutside_def]
    exact hC₁.isConnected_jordanOutside.isPreconnected.subset_connectedComponentIn
      (mem_jordanOutside_iff.mpr hzA.2) subset_rfl (mem_jordanOutside_iff.mpr hwA.2)
  have hT_sep : w ∈ connectedComponentIn (range α)ᶜ z :=
    (α.isConnected_compl_range_of_injective hα_inj).isPreconnected.subset_connectedComponentIn
      hz.2 subset_rfl hw.2
  have hST_sep : w ∈ connectedComponentIn (filledHull C₁ ∪ range α)ᶜ z :=
    janiszewski hC₁.isClosed.isClosed_filledHull (isCompact_range α.continuous).isClosed
      (isBounded_filledHull.mpr hC₁.isCompact.isBounded) (isCompact_range α.continuous).isBounded
      (hα_inter_H₁ ▸ isPreconnected_singleton) hS_sep hT_sep
  have hC₂_sep : w ∈ connectedComponentIn C₂ᶜ z :=
    (hC₂.connectedComponentIn_compl_eq_jordanInside hzA.1).symm ▸ hwA.1
  have hAll_sep : w ∈ connectedComponentIn ((filledHull C₁ ∪ range α) ∪ C₂)ᶜ z :=
    janiszewski (hC₁.isClosed.isClosed_filledHull.union (isCompact_range α.continuous).isClosed)
      hC₂.isClosed ((isBounded_filledHull.mpr hC₁.isCompact.isBounded).union
        (isCompact_range α.continuous).isBounded)
      hC₂.isCompact.isBounded (hα_inter_C₂ ▸ isPreconnected_singleton) hST_sep hC₂_sep
  refine ⟨connectedComponentIn ((filledHull C₁ ∪ range α) ∪ C₂)ᶜ z, fun u hu ↦ ?_,
    mem_connectedComponentIn fun hu ↦ hu.elim (fun h ↦ h.elim hzA.2 hz.2)
      (mem_jordanInside_iff.mp hzA.1).2,
    hAll_sep, isPreconnected_connectedComponentIn⟩
  have hu_compl := connectedComponentIn_subset ((filledHull C₁ ∪ range α) ∪ C₂)ᶜ z hu
  have hu_in₂ : u ∈ jordanInside C₂ := by
    rw [← hC₂.connectedComponentIn_compl_eq_jordanInside hzA.1]
    exact connectedComponentIn_mono z (compl_subset_compl.mpr subset_union_right) hu
  exact ⟨mem_jordanAnnulus_iff.mpr ⟨hu_in₂, fun h ↦ hu_compl (Or.inl (Or.inl h))⟩,
    fun h ↦ hu_compl (Or.inl (Or.inr h))⟩

end AnnularArcs

/-! ### Section 3: Double crosscut decomposition of a Jordan annulus -/

section DoubleCrosscut

/-- Double crosscut decomposition of a nested Jordan annulus into two closed Jordan domains
meeting along two disjoint cross-arcs `α` and `β`. -/
theorem exists_annular_quad_decomposition {C₁ C₂ : Set ℂ}
    (hC₁ : IsJordanCurve C₁) (hC₂ : IsJordanCurve C₂) (hEnc : JordanStrictlyEncloses C₁ C₂) :
    ∃ (a₁ b₁ a₂ b₂ : ℂ) (α : Path a₁ a₂) (β : Path b₁ b₂)
      (c₁p c₁m : Path a₁ b₁) (c₂p c₂m : Path a₂ b₂),
      Injective α ∧ Injective β ∧ Injective c₁p ∧ Injective c₁m ∧ Injective c₂p ∧ Injective c₂m ∧
      range c₁p ∪ range c₁m = C₁ ∧ range c₁p ∩ range c₁m = {a₁, b₁} ∧
      range c₂p ∪ range c₂m = C₂ ∧ range c₂p ∩ range c₂m = {a₂, b₂} ∧
      Disjoint (range α) (range β) ∧
      range α ∩ C₁ = {a₁} ∧ range α ∩ C₂ = {a₂} ∧
      range β ∩ C₁ = {b₁} ∧ range β ∩ C₂ = {b₂} ∧
      IsJordanCurve (range c₁p ∪ range c₂p ∪ range α ∪ range β) ∧
      IsJordanCurve (range c₁m ∪ range c₂m ∪ range α ∪ range β) ∧
      closure (jordanAnnulus C₁ C₂) =
        filledHull (range c₁p ∪ range c₂p ∪ range α ∪ range β) ∪
          filledHull (range c₁m ∪ range c₂m ∪ range α ∪ range β) ∧
      filledHull (range c₁p ∪ range c₂p ∪ range α ∪ range β) ∩
        filledHull (range c₁m ∪ range c₂m ∪ range α ∪ range β) = range α ∪ range β := by
  have hEnc' : C₁ ⊆ jordanInside C₂ := jordanStrictlyEncloses_iff.mp hEnc
  have hH₁_in₂ : filledHull C₁ ⊆ jordanInside C₂ := hEnc.filledHull_subset_jordanInside hC₁ hC₂
  obtain ⟨a₁, ha₁⟩ := hC₁.nonempty
  obtain ⟨a₂, ha₂⟩ := hC₂.nonempty
  have hAnn_open : IsOpen (jordanAnnulus C₁ C₂) := hC₁.isOpen_jordanAnnulus hC₂
  have hAnn_conn : IsConnected (jordanAnnulus C₁ C₂) := hEnc.isConnected_jordanAnnulus hC₁ hC₂
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.mp hC₂.isClosed.isOpen_jordanInside a₁ (hEnc' ha₁)
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.isOpen_iff.mp hC₁.isClosed.isOpen_jordanOutside a₂
    (mem_jordanOutside_iff.mpr fun h ↦ (mem_jordanInside_iff.mp (hH₁_in₂ h)).2 ha₂)
  obtain ⟨α, hα_inj, hα_ann⟩ := exists_cross_arc_in_open_connected hC₁ hC₂ hEnc hAnn_open hAnn_conn
    subset_rfl ha₁ ha₂
    ⟨r₁, hr₁, fun z ⟨hzb, hzo⟩ ↦ mem_jordanAnnulus_iff.mpr ⟨hb₁ hzb, mem_jordanOutside_iff.mp hzo⟩⟩
    ⟨r₂, hr₂, fun z ⟨hzb, hzi⟩ ↦
      mem_jordanAnnulus_iff.mpr ⟨hzi, mem_jordanOutside_iff.mp (hb₂ hzb)⟩⟩
  have hαC₁ : range α ∩ C₁ = {a₁} := by
    ext z; constructor
    · rintro ⟨⟨t, rfl⟩, hzC₁⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) t.2 with rfl | rfl | ht
      · exact α.source
      · rw [α.target] at hzC₁; exact (disjoint_left.mp hEnc.disjoint hzC₁ ha₂).elim
      · exact ((mem_jordanAnnulus_iff.mp (hα_ann ⟨t, ht, rfl⟩)).2 (subset_filledHull hzC₁)).elim
    · rintro rfl; exact ⟨α.source_mem_range, ha₁⟩
  have hαC₂ : range α ∩ C₂ = {a₂} := by
    ext z; constructor
    · rintro ⟨⟨t, rfl⟩, hzC₂⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) t.2 with rfl | rfl | ht
      · rw [α.source] at hzC₂; exact (disjoint_left.mp hEnc.disjoint ha₁ hzC₂).elim
      · exact α.target
      · exact ((mem_jordanInside_iff.mp (mem_jordanAnnulus_iff.mp
          (hα_ann ⟨t, ht, rfl⟩)).1).2 hzC₂).elim
    · rintro rfl; exact ⟨α.target_mem_range, ha₂⟩
  obtain ⟨b₁, hb₁C, hb₁ne⟩ : ∃ b₁ ∈ C₁, b₁ ≠ a₁ := by
    by_contra h; push Not at h
    exact hC₁.not_subsingleton fun x hx y hy ↦ (h x hx).trans (h y hy).symm
  obtain ⟨b₂, hb₂C, hb₂ne⟩ : ∃ b₂ ∈ C₂, b₂ ≠ a₂ := by
    by_contra h; push Not at h
    exact hC₂.not_subsingleton fun x hx y hy ↦ (h x hx).trans (h y hy).symm
  have hb₁_notα : b₁ ∉ range α := fun h ↦ hb₁ne (mem_singleton_iff.mp (hαC₁ ▸ ⟨h, hb₁C⟩))
  have hb₂_notα : b₂ ∉ range α := fun h ↦ hb₂ne (mem_singleton_iff.mp (hαC₂ ▸ ⟨h, hb₂C⟩))
  let V₂ : Set ℂ := jordanAnnulus C₁ C₂ \ range α
  have hV₂_open : IsOpen V₂ := hAnn_open.sdiff (isCompact_range α.continuous).isClosed
  have hV₂_conn : IsConnected V₂ := isConnected_jordanAnnulus_sdiff_arc hC₁ hC₂ hEnc ha₁ ha₂
    hα_inj hα_ann
  obtain ⟨s₁, hs₁, hsb₁⟩ := Metric.isOpen_iff.mp
    (hC₂.isClosed.isOpen_jordanInside.sdiff (isCompact_range α.continuous).isClosed) b₁
    ⟨hEnc' hb₁C, hb₁_notα⟩
  obtain ⟨s₂, hs₂, hsb₂⟩ := Metric.isOpen_iff.mp
    (hC₁.isClosed.isOpen_jordanOutside.sdiff (isCompact_range α.continuous).isClosed) b₂
    ⟨mem_jordanOutside_iff.mpr fun h ↦ (mem_jordanInside_iff.mp (hH₁_in₂ h)).2 hb₂C, hb₂_notα⟩
  obtain ⟨β, hβ_inj, hβ_V₂⟩ := exists_cross_arc_in_open_connected hC₁ hC₂ hEnc hV₂_open hV₂_conn
    sdiff_subset hb₁C hb₂C
    ⟨s₁, hs₁, fun z ⟨hzb, hzo⟩ ↦ ⟨mem_jordanAnnulus_iff.mpr ⟨(hsb₁ hzb).1,
      mem_jordanOutside_iff.mp hzo⟩, (hsb₁ hzb).2⟩⟩
    ⟨s₂, hs₂, fun z ⟨hzb, hzi⟩ ↦ ⟨mem_jordanAnnulus_iff.mpr ⟨hzi,
      mem_jordanOutside_iff.mp (hsb₂ hzb).1⟩, (hsb₂ hzb).2⟩⟩
  have hβ_ann : β '' Ioo (0 : I) 1 ⊆ jordanAnnulus C₁ C₂ := hβ_V₂.trans sdiff_subset
  have hβC₁ : range β ∩ C₁ = {b₁} := by
    ext z; constructor
    · rintro ⟨⟨t, rfl⟩, hzC₁⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) t.2 with rfl | rfl | ht
      · exact β.source
      · rw [β.target] at hzC₁; exact (disjoint_left.mp hEnc.disjoint hzC₁ hb₂C).elim
      · exact ((mem_jordanAnnulus_iff.mp (hβ_ann ⟨t, ht, rfl⟩)).2 (subset_filledHull hzC₁)).elim
    · rintro rfl; exact ⟨β.source_mem_range, hb₁C⟩
  have hβC₂ : range β ∩ C₂ = {b₂} := by
    ext z; constructor
    · rintro ⟨⟨t, rfl⟩, hzC₂⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) t.2 with rfl | rfl | ht
      · rw [β.source] at hzC₂; exact (disjoint_left.mp hEnc.disjoint hb₁C hzC₂).elim
      · exact β.target
      · exact ((mem_jordanInside_iff.mp (mem_jordanAnnulus_iff.mp
          (hβ_ann ⟨t, ht, rfl⟩)).1).2 hzC₂).elim
    · rintro rfl; exact ⟨β.target_mem_range, hb₂C⟩
  have hαβ_disj : Disjoint (range α) (range β) := by
    rw [disjoint_right]; rintro z ⟨t, rfl⟩ hzα
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) t.2 with rfl | rfl | ht
    · exact hb₁_notα (β.source ▸ hzα)
    · exact hb₂_notα (β.target ▸ hzα)
    · exact (hβ_V₂ ⟨t, ht, rfl⟩).2 hzα
  obtain ⟨c₁p, c₁m, hc₁p_inj, hc₁m_inj, hc₁_u, hc₁_i⟩ :=
    exists_two_arcs_of_isJordanCurve hC₁ ha₁ hb₁C hb₁ne.symm
  obtain ⟨c₂a, c₂b, hc₂a_inj, hc₂b_inj, hc₂_u, hc₂_i⟩ :=
    exists_two_arcs_of_isJordanCurve hC₂ ha₂ hb₂C hb₂ne.symm
  have hc₁p_sub : range c₁p ⊆ C₁ := hc₁_u ▸ subset_union_left
  have hc₁m_sub : range c₁m ⊆ C₁ := hc₁_u ▸ subset_union_right
  have hc₂a_sub : range c₂a ⊆ C₂ := hc₂_u ▸ subset_union_left
  have hc₂b_sub : range c₂b ⊆ C₂ := hc₂_u ▸ subset_union_right
  let γ₁ : Path a₂ b₂ := (α.symm.trans c₁p).trans β
  have hγ₁_range : range γ₁ = range α ∪ range c₁p ∪ range β := by
    simp [γ₁, Path.trans_range, Path.symm_range]
  have hγ₁_inj : Injective γ₁ := by
    have h₁ : Injective (α.symm.trans c₁p) := path_trans_inj
      ((Path.injective_symm_iff α).mpr hα_inj) hc₁p_inj fun z ⟨hzα, hzc⟩ ↦ by
        rw [Path.symm_range] at hzα; exact hαC₁ ▸ ⟨hzα, hc₁p_sub hzc⟩
    refine path_trans_inj h₁ hβ_inj fun z ⟨hz₁, hzβ⟩ ↦ ?_
    rw [Path.trans_range, Path.symm_range] at hz₁
    rcases hz₁ with hzα | hzc
    · exact (disjoint_left.mp hαβ_disj hzα hzβ).elim
    · exact hβC₁ ▸ ⟨hzβ, hc₁p_sub hzc⟩
  have hγ₁_Ioo : γ₁ '' Ioo (0 : I) 1 ⊆ jordanInside C₂ := by
    rintro z ⟨t, ht, rfl⟩
    have hz_mem : γ₁ t ∈ range α ∪ range c₁p ∪ range β := hγ₁_range ▸ mem_range_self t
    have hnot : γ₁ t ∉ ({a₂, b₂} : Set ℂ) := by
      rw [Path.apply_mem_endpoints_iff hγ₁_inj]; rintro (rfl | rfl)
      · exact lt_irrefl (0 : I) ht.1
      · exact lt_irrefl (1 : I) ht.2
    rcases hz_mem with (⟨s, hs⟩ | hzc) | ⟨s, hs⟩
    · rw [← hs] at hnot ⊢
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) s.2 with rfl | rfl | hs'
      · rw [α.source]; exact hEnc' ha₁
      · rw [α.target] at hnot; exact (hnot (Or.inl rfl)).elim
      · exact (mem_jordanAnnulus_iff.mp (hα_ann ⟨s, hs', rfl⟩)).1
    · exact hEnc' (hc₁p_sub hzc)
    · rw [← hs] at hnot ⊢
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) s.2 with rfl | rfl | hs'
      · rw [β.source]; exact hEnc' hb₁C
      · rw [β.target] at hnot; exact (hnot (Or.inr rfl)).elim
      · exact (mem_jordanAnnulus_iff.mp (hβ_ann ⟨s, hs', rfl⟩)).1
  have hγ₁_inter_C₂ : range γ₁ ∩ C₂ = {a₂, b₂} := by
    ext z; constructor
    · rintro ⟨⟨t, rfl⟩, hzC₂⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) t.2 with rfl | rfl | ht
      · exact Or.inl γ₁.source
      · exact Or.inr γ₁.target
      · exact ((mem_jordanInside_iff.mp (hγ₁_Ioo ⟨t, ht, rfl⟩)).2 hzC₂).elim
    · rintro (rfl | rfl)
      · exact ⟨γ₁.source_mem_range, ha₂⟩
      · exact ⟨γ₁.target_mem_range, hb₂C⟩
  have htriad₁ : IsThetaTriad c₂a γ₁ c₂b := by
    rw [isThetaTriad_iff]
    refine ⟨hc₂a_inj, hγ₁_inj, hc₂b_inj, ?_, ?_, hc₂_i⟩
    · ext z; constructor
      · rintro ⟨hza, hzγ⟩; exact hγ₁_inter_C₂ ▸ ⟨hzγ, hc₂a_sub hza⟩
      · rintro (rfl | rfl)
        · exact ⟨c₂a.source_mem_range, γ₁.source_mem_range⟩
        · exact ⟨c₂a.target_mem_range, γ₁.target_mem_range⟩
    · ext z; constructor
      · rintro ⟨hzγ, hzb⟩; exact hγ₁_inter_C₂ ▸ ⟨hzγ, hc₂b_sub hzb⟩
      · rintro (rfl | rfl)
        · exact ⟨γ₁.source_mem_range, c₂b.source_mem_range⟩
        · exact ⟨γ₁.target_mem_range, c₂b.target_mem_range⟩
  have hcross₁ : γ₁ '' Ioo (0 : I) 1 ⊆
      filledHull (range c₂a ∪ range c₂b) \ (range c₂a ∪ range c₂b) := by
    rw [hc₂_u, ← jordanInside_def]; exact hγ₁_Ioo
  have hinside₁ := htriad₁.inside_eq_union_of_crosscut hcross₁
  have hdisj₁ := htriad₁.disjoint_inside_of_crosscut hcross₁
  have hc₁m_Ioo_sub : c₁m '' Ioo (0 : I) 1 ⊆
      (filledHull (range c₂a ∪ range γ₁) \ (range c₂a ∪ range γ₁)) ∪
        (filledHull (range c₂b ∪ range γ₁) \ (range c₂b ∪ range γ₁)) := by
    rintro _ ⟨t, ht, rfl⟩
    have hmem : c₁m t ∈ filledHull (range c₂a ∪ range c₂b) \ (range c₂a ∪ range c₂b) := by
      rw [hc₂_u, ← jordanInside_def]; exact hEnc' (hc₁m_sub (mem_range_self t))
    rw [hinside₁] at hmem
    refine hmem.resolve_right fun hγ ↦ ?_
    have hnot : c₁m t ∉ ({a₁, b₁} : Set ℂ) := by
      rw [Path.apply_mem_endpoints_iff hc₁m_inj]; rintro (rfl | rfl)
      · exact lt_irrefl (0 : I) ht.1
      · exact lt_irrefl (1 : I) ht.2
    have hmemγ : c₁m t ∈ range α ∪ range c₁p ∪ range β := hγ₁_range ▸ image_subset_range _ _ hγ
    rcases hmemγ with (hzα | hzc) | hzβ
    · exact hnot (Or.inl (mem_singleton_iff.mp (hαC₁ ▸ ⟨hzα, hc₁m_sub (mem_range_self t)⟩)))
    · exact hnot (hc₁_i ▸ ⟨hzc, mem_range_self t⟩)
    · exact hnot (Or.inr (mem_singleton_iff.mp (hβC₁ ▸ ⟨hzβ, hc₁m_sub (mem_range_self t)⟩)))
  have hc₁m_conn : IsConnected (c₁m '' Ioo (0 : I) 1) :=
    ⟨⟨c₁m ⟨1 / 2, by norm_num⟩, ⟨⟨1 / 2, by norm_num⟩,
      ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩, rfl⟩⟩,
      isPreconnected_Ioo.image c₁m c₁m.continuous.continuousOn⟩
  have hopen_a : IsOpen (filledHull (range c₂a ∪ range γ₁) \ (range c₂a ∪ range γ₁)) :=
    htriad₁.isJordanCurve_union_left.isClosed.isOpen_filledHull_sdiff
  have hopen_b : IsOpen (filledHull (range c₂b ∪ range γ₁) \ (range c₂b ∪ range γ₁)) :=
    htriad₁.symm₂₃.isJordanCurve_union_mid.isClosed.isOpen_filledHull_sdiff
  have hside : c₁m '' Ioo (0 : I) 1 ⊆
        filledHull (range c₂a ∪ range γ₁) \ (range c₂a ∪ range γ₁) ∨
      c₁m '' Ioo (0 : I) 1 ⊆
        filledHull (range c₂b ∪ range γ₁) \ (range c₂b ∪ range γ₁) := by
    by_contra hnot; push Not at hnot
    obtain ⟨x, hx, hxa⟩ := not_subset.mp hnot.1
    obtain ⟨y, hy, hyb⟩ := not_subset.mp hnot.2
    obtain ⟨z, -, hza, hzb⟩ := hc₁m_conn.isPreconnected _ _ hopen_a hopen_b hc₁m_Ioo_sub
      ⟨y, hy, (hc₁m_Ioo_sub hy).resolve_right hyb⟩ ⟨x, hx, (hc₁m_Ioo_sub hx).resolve_left hxa⟩
    exact disjoint_left.mp hdisj₁ hza hzb
  have hordered : ∃ (c₂p c₂m : Path a₂ b₂),
      Injective c₂p ∧ Injective c₂m ∧ range c₂p ∪ range c₂m = C₂ ∧
      range c₂p ∩ range c₂m = {a₂, b₂} ∧ IsThetaTriad c₂p γ₁ c₂m ∧
      c₁m '' Ioo (0 : I) 1 ⊆ filledHull (range c₂m ∪ range γ₁) \ (range c₂m ∪ range γ₁) := by
    rcases hside with h | h
    · exact ⟨c₂b, c₂a, hc₂b_inj, hc₂a_inj, union_comm _ _ ▸ hc₂_u, inter_comm _ _ ▸ hc₂_i,
        htriad₁.symm₁₃, h⟩
    · exact ⟨c₂a, c₂b, hc₂a_inj, hc₂b_inj, hc₂_u, hc₂_i, htriad₁, h⟩
  obtain ⟨c₂p, c₂m, hc₂p_inj, hc₂m_inj, hc₂u', hc₂i', htriad₁', hc₁m_in_m⟩ := hordered
  have hcross₁' : γ₁ '' Ioo (0 : I) 1 ⊆
      filledHull (range c₂p ∪ range c₂m) \ (range c₂p ∪ range c₂m) := by
    rw [hc₂u', ← jordanInside_def]; exact hγ₁_Ioo
  have hFH₁ := htriad₁'.filledHull_eq_union_of_crosscut hcross₁'
  have hdisj₁' := htriad₁'.disjoint_inside_of_crosscut hcross₁'
  have hc₂p_sub' : range c₂p ⊆ C₂ := hc₂u' ▸ subset_union_left
  have hc₂m_sub' : range c₂m ⊆ C₂ := hc₂u' ▸ subset_union_right
  let δ₂ : Path a₁ b₁ := (α.trans c₂m).trans β.symm
  have hδ₂_range : range δ₂ = range α ∪ range c₂m ∪ range β := by
    simp [δ₂, Path.trans_range, Path.symm_range]
  have hδ₂_inj : Injective δ₂ := by
    have h₁ : Injective (α.trans c₂m) := path_trans_inj hα_inj hc₂m_inj fun z ⟨hzα, hzc⟩ ↦
      hαC₂ ▸ ⟨hzα, hc₂m_sub' hzc⟩
    refine path_trans_inj h₁ ((Path.injective_symm_iff β).mpr hβ_inj) fun z ⟨hz₁, hzβ⟩ ↦ ?_
    rw [Path.symm_range] at hzβ; rw [Path.trans_range] at hz₁
    rcases hz₁ with hzα | hzc
    · exact (disjoint_left.mp hαβ_disj hzα hzβ).elim
    · exact hβC₂ ▸ ⟨hzβ, hc₂m_sub' hzc⟩
  have hδ₂_inter_C₁ : range δ₂ ∩ C₁ = {a₁, b₁} := by
    ext z; constructor
    · rintro ⟨hzδ, hzC₁⟩
      rw [hδ₂_range] at hzδ
      rcases hzδ with (hzα | hzc) | hzβ
      · exact Or.inl (mem_singleton_iff.mp (hαC₁ ▸ ⟨hzα, hzC₁⟩))
      · exact (disjoint_left.mp hEnc.disjoint hzC₁ (hc₂m_sub' hzc)).elim
      · exact Or.inr (mem_singleton_iff.mp (hβC₁ ▸ ⟨hzβ, hzC₁⟩))
    · rintro (rfl | rfl)
      · exact ⟨δ₂.source_mem_range, ha₁⟩
      · exact ⟨δ₂.target_mem_range, hb₁C⟩
  have htriad₂ : IsThetaTriad c₁p c₁m δ₂ := by
    rw [isThetaTriad_iff]
    refine ⟨hc₁p_inj, hc₁m_inj, hδ₂_inj, hc₁_i, ?_, ?_⟩
    · ext z; constructor
      · rintro ⟨hzm, hzδ⟩; exact hδ₂_inter_C₁ ▸ ⟨hzδ, hc₁m_sub hzm⟩
      · rintro (rfl | rfl)
        · exact ⟨c₁m.source_mem_range, δ₂.source_mem_range⟩
        · exact ⟨c₁m.target_mem_range, δ₂.target_mem_range⟩
    · ext z; constructor
      · rintro ⟨hzp, hzδ⟩; exact hδ₂_inter_C₁ ▸ ⟨hzδ, hc₁p_sub hzp⟩
      · rintro (rfl | rfl)
        · exact ⟨c₁p.source_mem_range, δ₂.source_mem_range⟩
        · exact ⟨c₁p.target_mem_range, δ₂.target_mem_range⟩
  have hcurve_eq : range c₂m ∪ range γ₁ = range c₁p ∪ range δ₂ := by
    rw [hγ₁_range, hδ₂_range]; ext z; simp only [mem_union]; tauto
  have hcross₂ : c₁m '' Ioo (0 : I) 1 ⊆
      filledHull (range c₁p ∪ range δ₂) \ (range c₁p ∪ range δ₂) := by
    rwa [← hcurve_eq]
  have hFH₂ := htriad₂.filledHull_eq_union_of_crosscut hcross₂
  have hdisj₂ := htriad₂.disjoint_inside_of_crosscut hcross₂
  set Jp := range c₁p ∪ range c₂p ∪ range α ∪ range β
  set Jm := range c₁m ∪ range c₂m ∪ range α ∪ range β
  have hJp_eq : range c₂p ∪ range γ₁ = Jp := by
    rw [hγ₁_range]; ext z; simp only [Jp, mem_union]; tauto
  have hJm_eq : range δ₂ ∪ range c₁m = Jm := by
    rw [hδ₂_range]; ext z; simp only [Jm, mem_union]; tauto
  have hJp_J : IsJordanCurve Jp := hJp_eq ▸ htriad₁'.isJordanCurve_union_left
  have hJm_J : IsJordanCurve Jm := hJm_eq ▸ htriad₂.symm₂₃.isJordanCurve_union_mid
  have hJp_sub : filledHull Jp ⊆ filledHull C₂ := by
    rw [← hc₂u', hFH₁, hJp_eq]; exact subset_union_left
  have hJm_sub_mid : filledHull Jm ⊆ filledHull (range c₂m ∪ range γ₁) := by
    rw [hcurve_eq, hFH₂, hJm_eq]; exact subset_union_right
  have hJm_sub : filledHull Jm ⊆ filledHull C₂ := by
    refine hJm_sub_mid.trans ?_; rw [← hc₂u', hFH₁]; exact subset_union_right
  have hmiss_arc : ∀ z ∈ jordanInside C₁, z ∉ range α ∧ z ∉ range β := fun z hzI₁ ↦ by
    have hz1 := mem_jordanInside_iff.mp hzI₁
    constructor
    · rintro ⟨t, rfl⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) t.2 with rfl | rfl | ht
      · rw [α.source] at hz1; exact hz1.2 ha₁
      · rw [α.target] at hz1; exact (mem_jordanInside_iff.mp (hH₁_in₂ hz1.1)).2 ha₂
      · exact (mem_jordanAnnulus_iff.mp (hα_ann ⟨t, ht, rfl⟩)).2 hz1.1
    · rintro ⟨t, rfl⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) t.2 with rfl | rfl | ht
      · rw [β.source] at hz1; exact hz1.2 hb₁C
      · rw [β.target] at hz1; exact (mem_jordanInside_iff.mp (hH₁_in₂ hz1.1)).2 hb₂C
      · exact (mem_jordanAnnulus_iff.mp (hβ_ann ⟨t, ht, rfl⟩)).2 hz1.1
  have hJp_miss_I₁ : Disjoint (filledHull Jp) (jordanInside C₁) := by
    rw [disjoint_left]; intro z hzJp hzI₁
    have hz1 := mem_jordanInside_iff.mp hzI₁
    have hz_in_mid : z ∈ filledHull (range c₂m ∪ range γ₁) \ (range c₂m ∪ range γ₁) := by
      have h1 : filledHull C₁ \ C₁ ⊆
          filledHull (range c₁p ∪ range δ₂) \ (range c₁p ∪ range δ₂) := by
        rw [← hc₁_u]
        exact (htriad₂.inside_sdiff_range_eq_union_of_crosscut hcross₂ ▸
          subset_union_left).trans sdiff_subset
      exact hcurve_eq ▸ h1 hz1
    by_cases hzJ : z ∈ Jp
    · rcases hzJ with ((h | h) | h) | h
      · exact hz1.2 (hc₁p_sub h)
      · exact (mem_jordanInside_iff.mp (hH₁_in₂ hz1.1)).2 (hc₂p_sub' h)
      · exact (hmiss_arc z hzI₁).1 h
      · exact (hmiss_arc z hzI₁).2 h
    · exact disjoint_left.mp hdisj₁' (by rw [hJp_eq]; exact ⟨hzJp, hzJ⟩) hz_in_mid
  have hJm_miss_I₁ : Disjoint (filledHull Jm) (jordanInside C₁) := by
    rw [disjoint_left]; intro z hzJm hzI₁
    have hz1 := mem_jordanInside_iff.mp hzI₁
    by_cases hzJ : z ∈ Jm
    · rcases hzJ with ((h | h) | h) | h
      · exact hz1.2 (hc₁m_sub h)
      · exact (mem_jordanInside_iff.mp (hH₁_in₂ hz1.1)).2 (hc₂m_sub' h)
      · exact (hmiss_arc z hzI₁).1 h
      · exact (hmiss_arc z hzI₁).2 h
    · exact disjoint_left.mp hdisj₂ (by rw [hc₁_u]; exact hz1) (by rw [hJm_eq]; exact ⟨hzJm, hzJ⟩)
  refine ⟨a₁, b₁, a₂, b₂, α, β, c₁p, c₁m, c₂p, c₂m,
    hα_inj, hβ_inj, hc₁p_inj, hc₁m_inj, hc₂p_inj, hc₂m_inj,
    hc₁_u, hc₁_i, hc₂u', hc₂i', hαβ_disj, hαC₁, hαC₂, hβC₁, hβC₂, hJp_J, hJm_J, ?_, ?_⟩
  · rw [hEnc.closure_jordanAnnulus hC₁ hC₂]
    refine Subset.antisymm (fun z ⟨hzH₂, hznI₁⟩ ↦ ?_)
      (union_subset (subset_sdiff.mpr ⟨hJp_sub, hJp_miss_I₁⟩)
        (subset_sdiff.mpr ⟨hJm_sub, hJm_miss_I₁⟩))
    rw [← hc₂u', hFH₁, hJp_eq, hcurve_eq, hFH₂, hc₁_u, hJm_eq] at hzH₂
    rcases hzH₂ with hzJp | (hzH₁ | hzJm)
    · exact Or.inl hzJp
    · have hzC₁ : z ∈ C₁ := by_contra fun h ↦ hznI₁ (mem_jordanInside_iff.mpr ⟨hzH₁, h⟩)
      rw [← hc₁_u] at hzC₁
      rcases hzC₁ with hp | hm
      · exact Or.inl (subset_filledHull (Or.inl (Or.inl (Or.inl hp))))
      · exact Or.inr (subset_filledHull (Or.inl (Or.inl (Or.inl hm))))
    · exact Or.inr hzJm
  · refine Subset.antisymm (fun z ⟨hzJp, hzJm⟩ ↦ ?_) (union_subset
      (fun z hz ↦ ⟨subset_filledHull (Or.inl (Or.inr hz)),
        subset_filledHull (Or.inl (Or.inr hz))⟩)
      (fun z hz ↦ ⟨subset_filledHull (Or.inr hz), subset_filledHull (Or.inr hz)⟩))
    have hz_in_Jp : z ∉ filledHull Jp \ Jp := by
      intro h
      have h' : z ∈ filledHull (range c₂p ∪ range γ₁) \ (range c₂p ∪ range γ₁) := by
        rwa [hJp_eq]
      have hsub1 : filledHull (range c₂p ∪ range γ₁) \ (range c₂p ∪ range γ₁) ⊆
          (filledHull (range c₂p ∪ range c₂m) \ (range c₂p ∪ range c₂m)) \ range γ₁ := by
        rw [htriad₁'.inside_sdiff_range_eq_union_of_crosscut hcross₁']; exact subset_union_left
      have hsub2 := hsub1 h'
      have hnot_bd : z ∉ range c₂m ∪ range γ₁ := by
        rintro (h2m | hγ)
        · exact hsub2.1.2 (Or.inr h2m)
        · exact hsub2.2 hγ
      exact disjoint_left.mp hdisj₁' h' ⟨hJm_sub_mid hzJm, hnot_bd⟩
    have hz_in_Jm : z ∉ filledHull Jm \ Jm := by
      intro h
      have h' : z ∈ filledHull (range δ₂ ∪ range c₁m) \ (range δ₂ ∪ range c₁m) := by
        rwa [hJm_eq]
      have hz_in_mid : z ∈ filledHull (range c₂m ∪ range γ₁) \ (range c₂m ∪ range γ₁) := by
        have h1 : filledHull (range δ₂ ∪ range c₁m) \ (range δ₂ ∪ range c₁m) ⊆
            (filledHull (range c₁p ∪ range δ₂) \ (range c₁p ∪ range δ₂)) \ range c₁m := by
          rw [htriad₂.inside_sdiff_range_eq_union_of_crosscut hcross₂]; exact subset_union_right
        exact hcurve_eq ▸ (h1 h').1
      have hsub2 : filledHull (range c₂m ∪ range γ₁) \ (range c₂m ∪ range γ₁) ⊆
          (filledHull (range c₂p ∪ range c₂m) \ (range c₂p ∪ range c₂m)) \ range γ₁ := by
        rw [htriad₁'.inside_sdiff_range_eq_union_of_crosscut hcross₁']; exact subset_union_right
      have h2 := hsub2 hz_in_mid
      have hnot_bd : z ∉ range c₂p ∪ range γ₁ := by
        rintro (h2p | hγ)
        · exact h2.1.2 (Or.inl h2p)
        · exact h2.2 hγ
      exact disjoint_left.mp hdisj₁' ⟨by rwa [hJp_eq], hnot_bd⟩ hz_in_mid
    have hzJp' : z ∈ Jp := by_contra fun h ↦ hz_in_Jp ⟨hzJp, h⟩
    have hzJm' : z ∈ Jm := by_contra fun h ↦ hz_in_Jm ⟨hzJm, h⟩
    rcases hzJp' with ((h1p | h2p) | hα) | hβ
    · rcases hzJm' with ((h1m | h2m) | hα) | hβ
      · have hz12 : z ∈ ({a₁, b₁} : Set ℂ) := hc₁_i ▸ ⟨h1p, h1m⟩
        rcases hz12 with rfl | rfl
        · exact Or.inl α.source_mem_range
        · exact Or.inr β.source_mem_range
      · exact (disjoint_left.mp hEnc.disjoint (hc₁p_sub h1p) (hc₂m_sub' h2m)).elim
      · exact Or.inl hα
      · exact Or.inr hβ
    · rcases hzJm' with ((h1m | h2m) | hα) | hβ
      · exact (disjoint_left.mp hEnc.disjoint (hc₁m_sub h1m) (hc₂p_sub' h2p)).elim
      · have hz12 : z ∈ ({a₂, b₂} : Set ℂ) := hc₂i' ▸ ⟨h2p, h2m⟩
        rcases hz12 with rfl | rfl
        · exact Or.inl α.target_mem_range
        · exact Or.inr β.target_mem_range
      · exact Or.inl hα
      · exact Or.inr hβ
    · exact Or.inl hα
    · exact Or.inr hβ

end DoubleCrosscut

/-! ### Section 4: Square and half-annulus models -/

section SquareAndHalfAnnulusModels

private def unitSquareBoundary : Set (I × I) :=
  {p : I × I | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1}

private def sqCoord (p : I × I) : ℂ :=
  ((2 * (p.1 : ℝ) - 1 : ℝ) : ℂ) + ((2 * (p.2 : ℝ) - 1 : ℝ) : ℂ) * Complex.I

private lemma sqCoord_re (p : I × I) : (sqCoord p).re = 2 * (p.1 : ℝ) - 1 := by simp [sqCoord]

private lemma sqCoord_im (p : I × I) : (sqCoord p).im = 2 * (p.2 : ℝ) - 1 := by simp [sqCoord]

private lemma continuous_sqCoord : Continuous sqCoord :=
  (Complex.continuous_ofReal.comp
    ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
      continuous_const)).add
    ((Complex.continuous_ofReal.comp
      ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
        continuous_const)).mul continuous_const)

private def sqMax (p : I × I) : ℝ := max |(sqCoord p).re| |(sqCoord p).im|

private lemma sqMax_nonneg (p : I × I) : 0 ≤ sqMax p := le_max_of_le_left (abs_nonneg _)

private lemma continuous_sqMax : Continuous sqMax :=
  (Complex.continuous_re.comp continuous_sqCoord).abs.max
    (Complex.continuous_im.comp continuous_sqCoord).abs

private def sqToBallFun (p : I × I) : ℂ :=
  if sqCoord p = 0 then 0 else (sqMax p / ‖sqCoord p‖) • sqCoord p

private lemma norm_sqToBallFun (p : I × I) : ‖sqToBallFun p‖ = sqMax p := by
  dsimp only [sqToBallFun]
  split_ifs with h
  · rw [norm_zero, sqMax, h]; simp
  · have hnn : 0 ≤ sqMax p / ‖sqCoord p‖ := div_nonneg (sqMax_nonneg p) (norm_nonneg _)
    rw [norm_smul, Real.norm_of_nonneg hnn, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]

private lemma sqToBallFun_mem (p : I × I) : sqToBallFun p ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_sqToBallFun, sqMax, sqCoord_re, sqCoord_im]
  exact max_le (abs_le.mpr ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩)
    (abs_le.mpr ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩)

private lemma continuous_sqToBallFun : Continuous sqToBallFun := by
  rw [continuous_iff_continuousAt]; intro p
  by_cases hz : sqCoord p = 0
  · rw [Metric.continuousAt_iff]; intro ε hε
    have hp0 : sqToBallFun p = 0 := by simp [sqToBallFun, hz]
    have hm0 : sqMax p = 0 := by simp [sqMax, hz]
    obtain ⟨δ, hδ, hδm⟩ := Metric.continuousAt_iff.mp continuous_sqMax.continuousAt ε hε
    refine ⟨δ, hδ, fun q hq ↦ ?_⟩
    rw [hp0, dist_zero_right, norm_sqToBallFun]
    have h1 := hδm hq
    rwa [Real.dist_eq, hm0, sub_zero, abs_of_nonneg (sqMax_nonneg q)] at h1
  · have hEq : sqToBallFun =ᶠ[𝓝 p] fun q ↦ (sqMax q / ‖sqCoord q‖) • sqCoord q := by
      filter_upwards [(isOpen_ne.preimage continuous_sqCoord).mem_nhds hz] with q hq
      dsimp only [sqToBallFun]; rw [ite_eq_right_iff]; intro h0; exact (hq h0).elim
    exact ((continuous_sqMax.continuousAt.div (continuous_norm.comp continuous_sqCoord).continuousAt
      (norm_ne_zero_iff.mpr hz)).smul continuous_sqCoord.continuousAt).congr hEq.symm

private def unitSquareHomeomorphClosedBall : (I × I) ≃ₜ closedBall (0 : ℂ) 1 := by
  let f : I × I → closedBall (0 : ℂ) 1 := fun p ↦ ⟨sqToBallFun p, sqToBallFun_mem p⟩
  have hbij : Bijective f := by
    constructor
    · intro p₁ p₂ h
      have heq : sqToBallFun p₁ = sqToBallFun p₂ := congrArg Subtype.val h
      have hm : sqMax p₁ = sqMax p₂ := by rw [← norm_sqToBallFun, ← norm_sqToBallFun, heq]
      have hcoord : sqCoord p₁ = sqCoord p₂ := by
        by_cases h1 : sqCoord p₁ = 0
        · have hm2 : sqMax p₂ = 0 := hm.symm.trans (by simp [sqMax, h1])
          have h2 : sqCoord p₂ = 0 := by
            apply Complex.ext
            · exact abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hm2.le) (abs_nonneg _))
            · exact abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hm2.le) (abs_nonneg _))
          exact h1.trans h2.symm
        · have hm1 : 0 < sqMax p₁ := lt_of_le_of_ne (sqMax_nonneg p₁) fun h0 ↦
            h1 (Complex.ext
              (abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans h0.symm.le) (abs_nonneg _)))
              (abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans h0.symm.le) (abs_nonneg _))))
          have h2 : sqCoord p₂ ≠ 0 := fun h0 ↦ by
            have : sqMax p₁ = 0 := hm.trans (by simp [sqMax, h0]); linarith
          dsimp only [sqToBallFun] at heq
          rw [ite_eq_right_iff.mpr fun h0 ↦ (h1 h0).elim,
            ite_eq_right_iff.mpr fun h0 ↦ (h2 h0).elim, hm] at heq
          set r := ‖sqCoord p₁‖ / ‖sqCoord p₂‖
          have hscale : sqCoord p₁ = r • sqCoord p₂ := by
            have := congrArg ((‖sqCoord p₁‖ / sqMax p₂) • ·) heq
            simp only [smul_smul] at this
            have hL : ‖sqCoord p₁‖ / sqMax p₂ * (sqMax p₂ / ‖sqCoord p₁‖) = 1 := by
              field_simp [(hm ▸ hm1).ne', (norm_pos_iff.mpr h1).ne']
            have hR : ‖sqCoord p₁‖ / sqMax p₂ * (sqMax p₂ / ‖sqCoord p₂‖) = r := by
              dsimp [r]; field_simp [(hm ▸ hm1).ne', (norm_pos_iff.mpr h2).ne']
            rwa [hL, hR, one_smul] at this
          have hmax_sc : sqMax p₁ = r * sqMax p₂ := by
            have hnn : 0 ≤ r := div_nonneg (norm_nonneg _) (norm_nonneg _)
            rw [sqMax, hscale, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
              abs_mul, abs_mul, abs_of_nonneg hnn, ← mul_max_of_nonneg _ _ hnn]; rfl
          have hrat : r = 1 := by nlinarith [hm, hmax_sc, hm1]
          rw [hscale, hrat, one_smul]
      have hre := congrArg Complex.re hcoord
      have him := congrArg Complex.im hcoord
      rw [sqCoord_re, sqCoord_re] at hre; rw [sqCoord_im, sqCoord_im] at him
      exact Prod.ext (Subtype.ext (by linarith)) (Subtype.ext (by linarith))
    · intro w
      by_cases hw : (w : ℂ) = 0
      · refine ⟨(⟨1 / 2, by norm_num⟩, ⟨1 / 2, by norm_num⟩), Subtype.ext ?_⟩
        rw [hw]; simp [f, sqToBallFun, sqCoord]
      · set m := max |(w : ℂ).re| |(w : ℂ).im|
        have hm : 0 < m := lt_of_le_of_ne (le_max_of_le_left (abs_nonneg _)) fun h0 ↦
          hw (Complex.ext
            (abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans h0.symm.le) (abs_nonneg _)))
            (abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans h0.symm.le) (abs_nonneg _))))
        set c := ‖(w : ℂ)‖ / m
        have hc : 0 < c := div_pos (norm_pos_iff.mpr hw) hm
        have hw1 : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
        have hx1 : |c * (w : ℂ).re| ≤ 1 := by
          rw [abs_mul, abs_of_pos hc, show c * |(w : ℂ).re| = ‖(w : ℂ)‖ * (|(w : ℂ).re| / m) by
            dsimp [c]; ring]
          calc ‖(w : ℂ)‖ * (|(w : ℂ).re| / m) ≤ 1 * 1 :=
                mul_le_mul hw1 ((div_le_one hm).mpr (le_max_left _ _))
                  (div_nonneg (abs_nonneg _) hm.le) zero_le_one
            _ = 1 := one_mul 1
        have hy1 : |c * (w : ℂ).im| ≤ 1 := by
          rw [abs_mul, abs_of_pos hc, show c * |(w : ℂ).im| = ‖(w : ℂ)‖ * (|(w : ℂ).im| / m) by
            dsimp [c]; ring]
          calc ‖(w : ℂ)‖ * (|(w : ℂ).im| / m) ≤ 1 * 1 :=
                mul_le_mul hw1 ((div_le_one hm).mpr (le_max_right _ _))
                  (div_nonneg (abs_nonneg _) hm.le) zero_le_one
            _ = 1 := one_mul 1
        let p : I × I := (⟨(c * (w : ℂ).re + 1) / 2,
            ⟨by linarith [(abs_le.mp hx1).1], by linarith [(abs_le.mp hx1).2]⟩⟩,
          ⟨(c * (w : ℂ).im + 1) / 2,
            ⟨by linarith [(abs_le.mp hy1).1], by linarith [(abs_le.mp hy1).2]⟩⟩)
        have hcp : sqCoord p = c • (w : ℂ) := by
          apply Complex.ext
          · rw [sqCoord_re, Complex.real_smul, Complex.re_ofReal_mul]; dsimp [p]; ring
          · rw [sqCoord_im, Complex.real_smul, Complex.im_ofReal_mul]; dsimp [p]; ring
        have hmp : sqMax p = ‖(w : ℂ)‖ := by
          rw [sqMax, hcp, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
            abs_mul, abs_mul, abs_of_pos hc, ← mul_max_of_nonneg _ _ hc.le]
          dsimp [c, m]; exact div_mul_cancel₀ _ hm.ne'
        refine ⟨p, Subtype.ext ?_⟩
        change sqToBallFun p = w.1
        dsimp only [sqToBallFun]
        rw [ite_eq_right_iff.mpr fun h0 ↦ (smul_ne_zero hc.ne' hw (hcp ▸ h0)).elim,
          hcp, hmp, norm_smul, Real.norm_of_nonneg hc.le, smul_smul,
          show ‖(w : ℂ)‖ / (c * ‖(w : ℂ)‖) * c = 1 by
            field_simp [hc.ne', (norm_pos_iff.mpr hw).ne'], one_smul]
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)
    (continuous_sqToBallFun.subtype_mk sqToBallFun_mem)

private lemma norm_unitSquareHomeomorphClosedBall_eq_one_iff (p : I × I) :
    ‖(unitSquareHomeomorphClosedBall p : ℂ)‖ = 1 ↔ p ∈ unitSquareBoundary := by
  have hnorm : ‖(unitSquareHomeomorphClosedBall p : ℂ)‖ =
      max |2 * (p.1 : ℝ) - 1| |2 * (p.2 : ℝ) - 1| := by
    change ‖sqToBallFun p‖ = _; rw [norm_sqToBallFun, sqMax, sqCoord_re, sqCoord_im]
  rw [hnorm, unitSquareBoundary, mem_ofPred_eq]
  have h1 : |2 * (p.1 : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩
  have h2 : |2 * (p.2 : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩
  have ha (x : I) : |2 * (x : ℝ) - 1| = 1 ↔ x = 0 ∨ x = 1 := by
    rw [abs_eq zero_le_one]; constructor
    · rintro (h | h)
      · exact Or.inr (Subtype.ext (show (x : ℝ) = 1 by linarith))
      · exact Or.inl (Subtype.ext (show (x : ℝ) = 0 by linarith))
    · rintro (rfl | rfl) <;> norm_num
  constructor
  · intro hm
    rcases max_cases |2 * (p.1 : ℝ) - 1| |2 * (p.2 : ℝ) - 1| with ⟨h, _⟩ | ⟨h, _⟩
    · rcases (ha p.1).mp (h ▸ hm) with h0 | h1'
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1')
    · rcases (ha p.2).mp (h ▸ hm) with h0 | h1'
      · exact Or.inr (Or.inr (Or.inl h0))
      · exact Or.inr (Or.inr (Or.inr h1'))
  · rintro (h | h | h | h)
    · exact le_antisymm (max_le h1 h2) (le_max_of_le_left ((ha p.1).mpr (Or.inl h)).ge)
    · exact le_antisymm (max_le h1 h2) (le_max_of_le_left ((ha p.1).mpr (Or.inr h)).ge)
    · exact le_antisymm (max_le h1 h2) (le_max_of_le_right ((ha p.2).mpr (Or.inl h)).ge)
    · exact le_antisymm (max_le h1 h2) (le_max_of_le_right ((ha p.2).mpr (Or.inr h)).ge)

/-- Schoenflies parametrization of the filled hull of a four-sided Jordan curve from the unit
square `I × I`, matching prescribed parametrizations on all four boundary edges. -/
theorem exists_homeomorph_prodI_filledHull_fourSides
    {a₁ b₁ a₂ b₂ : ℂ} {bot : Path a₁ b₁} {top : Path a₂ b₂}
    {lft : Path a₁ a₂} {rgt : Path b₁ b₂}
    (hbot : Injective bot) (htop : Injective top) (hlft : Injective lft) (hrgt : Injective rgt)
    (hbl : range bot ∩ range lft = {a₁}) (hbr : range bot ∩ range rgt = {b₁})
    (htl : range top ∩ range lft = {a₂}) (htr : range top ∩ range rgt = {b₂})
    (hbt : Disjoint (range bot) (range top)) (hlr : Disjoint (range lft) (range rgt))
    (hJ : IsJordanCurve (range bot ∪ range top ∪ range lft ∪ range rgt)) :
    ∃ G : (I × I) ≃ₜ filledHull (range bot ∪ range top ∪ range lft ∪ range rgt),
      (∀ s : I, (G (s, 0) : ℂ) = bot s) ∧ (∀ s : I, (G (s, 1) : ℂ) = top s) ∧
      (∀ t : I, (G (0, t) : ℂ) = lft t) ∧ (∀ t : I, (G (1, t) : ℂ) = rgt t) := by
  set J := range bot ∪ range top ∪ range lft ∪ range rgt
  let bdyFun : I × I → ℂ := fun p ↦
    if p.2 = 0 then bot p.1 else if p.2 = 1 then top p.1
    else if p.1 = 0 then lft p.2 else rgt p.2
  have hbdy_bot : ∀ s : I, bdyFun (s, 0) = bot s := fun s ↦ by simp [bdyFun]
  have hbdy_top : ∀ s : I, bdyFun (s, 1) = top s := fun s ↦ by simp [bdyFun]
  have hbdy_lft : ∀ t : I, bdyFun (0, t) = lft t := fun t ↦ by
    dsimp only [bdyFun]; split_ifs with h0 h1
    · subst h0; simp
    · subst h1; simp
    · rfl
    · exact absurd rfl (by assumption)
  have hbdy_rgt : ∀ t : I, bdyFun (1, t) = rgt t := fun t ↦ by
    dsimp only [bdyFun]; split_ifs with h0 h1 h2
    · subst h0; simp
    · subst h1; simp
    · exact absurd h2.symm (zero_ne_one' I)
    · rfl
  have hbdy_mem : ∀ p ∈ unitSquareBoundary, bdyFun p ∈ J := by
    rintro ⟨s, t⟩ (rfl | rfl | rfl | rfl)
    · rw [hbdy_lft]; exact Or.inl (Or.inr (mem_range_self t))
    · rw [hbdy_rgt]; exact Or.inr (mem_range_self t)
    · rw [hbdy_bot]; exact Or.inl (Or.inl (Or.inl (mem_range_self s)))
    · rw [hbdy_top]; exact Or.inl (Or.inl (Or.inr (mem_range_self s)))
  have hbdy_cont : ContinuousOn bdyFun unitSquareBoundary := by
    have hcov : unitSquareBoundary =
        ({p : I × I | p.2 = 0} ∪ {p | p.2 = 1}) ∪ ({p | p.1 = 0} ∪ {p | p.1 = 1}) := by
      ext ⟨s, t⟩; simp [unitSquareBoundary]; tauto
    rw [hcov]
    have hc1 : ContinuousOn bdyFun {p : I × I | p.2 = 0} :=
      (bot.continuous.comp continuous_fst).continuousOn.congr fun p hp ↦ by
        have hp' : p = (p.1, 0) := Prod.ext rfl hp; rw [hp', hbdy_bot]; rfl
    have hc2 : ContinuousOn bdyFun {p : I × I | p.2 = 1} :=
      (top.continuous.comp continuous_fst).continuousOn.congr fun p hp ↦ by
        have hp' : p = (p.1, 1) := Prod.ext rfl hp; rw [hp', hbdy_top]; rfl
    have hc3 : ContinuousOn bdyFun {p : I × I | p.1 = 0} :=
      (lft.continuous.comp continuous_snd).continuousOn.congr fun p hp ↦ by
        have hp' : p = (0, p.2) := Prod.ext hp rfl; rw [hp', hbdy_lft]; rfl
    have hc4 : ContinuousOn bdyFun {p : I × I | p.1 = 1} :=
      (rgt.continuous.comp continuous_snd).continuousOn.congr fun p hp ↦ by
        have hp' : p = (1, p.2) := Prod.ext hp rfl; rw [hp', hbdy_rgt]; rfl
    have hcl1 : IsClosed {p : I × I | p.2 = 0} := isClosed_eq continuous_snd continuous_const
    have hcl2 : IsClosed {p : I × I | p.2 = 1} := isClosed_eq continuous_snd continuous_const
    have hcl3 : IsClosed {p : I × I | p.1 = 0} := isClosed_eq continuous_fst continuous_const
    have hcl4 : IsClosed {p : I × I | p.1 = 1} := isClosed_eq continuous_fst continuous_const
    exact (hc1.union_of_isClosed hc2 hcl1 hcl2).union_of_isClosed
      (hc3.union_of_isClosed hc4 hcl3 hcl4) (hcl1.union hcl2) (hcl3.union hcl4)
  have hbdy_inj : InjOn bdyFun unitSquareBoundary := by
    intro ⟨s₁, t₁⟩ h₁ ⟨s₂, t₂⟩ h₂ heq
    have c_bl : ∀ s t : I, bot s = lft t → (s, (0 : I)) = (0, t) := fun s t h ↦ by
      have ha : bot s = a₁ := mem_singleton_iff.mp (hbl ▸ ⟨mem_range_self s, h ▸ mem_range_self t⟩)
      exact Prod.ext (hbot (ha.trans bot.source.symm))
        (hlft (h.symm.trans (ha.trans lft.source.symm))).symm
    have c_br : ∀ s t : I, bot s = rgt t → (s, (0 : I)) = (1, t) := fun s t h ↦ by
      have hb : bot s = b₁ := mem_singleton_iff.mp (hbr ▸ ⟨mem_range_self s, h ▸ mem_range_self t⟩)
      exact Prod.ext (hbot (hb.trans bot.target.symm))
        (hrgt (h.symm.trans (hb.trans rgt.source.symm))).symm
    have c_tl : ∀ s t : I, top s = lft t → (s, (1 : I)) = (0, t) := fun s t h ↦ by
      have ha : top s = a₂ := mem_singleton_iff.mp (htl ▸ ⟨mem_range_self s, h ▸ mem_range_self t⟩)
      exact Prod.ext (htop (ha.trans top.source.symm))
        (hlft (h.symm.trans (ha.trans lft.target.symm))).symm
    have c_tr : ∀ s t : I, top s = rgt t → (s, (1 : I)) = (1, t) := fun s t h ↦ by
      have hb : top s = b₂ := mem_singleton_iff.mp (htr ▸ ⟨mem_range_self s, h ▸ mem_range_self t⟩)
      exact Prod.ext (htop (hb.trans top.target.symm))
        (hrgt (h.symm.trans (hb.trans rgt.target.symm))).symm
    rcases h₁ with rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl
    · rw [hbdy_lft, hbdy_lft] at heq; exact Prod.ext rfl (hlft heq)
    · rw [hbdy_lft, hbdy_rgt] at heq
      exact (disjoint_left.mp hlr ⟨t₁, rfl⟩ ⟨t₂, heq.symm⟩).elim
    · rw [hbdy_lft, hbdy_bot] at heq; exact (c_bl s₂ t₁ heq.symm).symm
    · rw [hbdy_lft, hbdy_top] at heq; exact (c_tl s₂ t₁ heq.symm).symm
    · rw [hbdy_rgt, hbdy_lft] at heq
      exact (disjoint_left.mp hlr ⟨t₂, heq.symm⟩ ⟨t₁, rfl⟩).elim
    · rw [hbdy_rgt, hbdy_rgt] at heq; exact Prod.ext rfl (hrgt heq)
    · rw [hbdy_rgt, hbdy_bot] at heq; exact (c_br s₂ t₁ heq.symm).symm
    · rw [hbdy_rgt, hbdy_top] at heq; exact (c_tr s₂ t₁ heq.symm).symm
    · rw [hbdy_bot, hbdy_lft] at heq; exact c_bl s₁ t₂ heq
    · rw [hbdy_bot, hbdy_rgt] at heq; exact c_br s₁ t₂ heq
    · rw [hbdy_bot, hbdy_bot] at heq; exact Prod.ext (hbot heq) rfl
    · rw [hbdy_bot, hbdy_top] at heq
      exact (disjoint_left.mp hbt ⟨s₁, rfl⟩ ⟨s₂, heq.symm⟩).elim
    · rw [hbdy_top, hbdy_lft] at heq; exact c_tl s₁ t₂ heq
    · rw [hbdy_top, hbdy_rgt] at heq; exact c_tr s₁ t₂ heq
    · rw [hbdy_top, hbdy_bot] at heq
      exact (disjoint_left.mp hbt ⟨s₂, heq.symm⟩ ⟨s₁, rfl⟩).elim
    · rw [hbdy_top, hbdy_top] at heq; exact Prod.ext (htop heq) rfl
  have hbdy_surj : SurjOn bdyFun unitSquareBoundary J := by
    rintro z (((⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩)
    · exact ⟨(s, 0), Or.inr (Or.inr (Or.inl rfl)), hbdy_bot s⟩
    · exact ⟨(s, 1), Or.inr (Or.inr (Or.inr rfl)), hbdy_top s⟩
    · exact ⟨(0, t), Or.inl rfl, hbdy_lft t⟩
    · exact ⟨(1, t), Or.inr (Or.inl rfl), hbdy_rgt t⟩
  have hcl_bdy : IsClosed unitSquareBoundary := by
    have : unitSquareBoundary =
        {p : I × I | p.1 = 0} ∪ {p | p.1 = 1} ∪ {p | p.2 = 0} ∪ {p | p.2 = 1} := by
      ext p; simp [unitSquareBoundary]; tauto
    rw [this]
    exact (((isClosed_eq continuous_fst continuous_const).union
      (isClosed_eq continuous_fst continuous_const)).union
      (isClosed_eq continuous_snd continuous_const)).union
      (isClosed_eq continuous_snd continuous_const)
  let _ : CompactSpace unitSquareBoundary := isCompact_iff_compactSpace.mp hcl_bdy.isCompact
  have hbij : BijOn bdyFun unitSquareBoundary J := ⟨hbdy_mem, hbdy_inj, hbdy_surj⟩
  let B : unitSquareBoundary ≃ₜ J := Continuous.homeoOfEquivCompactToT2 (f := hbij.equiv bdyFun)
    (hbdy_cont.mapsToRestrict hbij.mapsTo)
  obtain ⟨e, heS, -, heD⟩ := hJ.exists_homeomorph_image_sphere
  let eS : sphere (0 : ℂ) 1 ≃ₜ J := (e.image (sphere 0 1)).trans (Homeomorph.setCongr heS)
  let eD : closedBall (0 : ℂ) 1 ≃ₜ filledHull J :=
    (e.image (closedBall 0 1)).trans (Homeomorph.setCongr heD)
  let QS : unitSquareBoundary ≃ₜ sphere (0 : ℂ) 1 :=
    { toFun := fun p ↦ ⟨(unitSquareHomeomorphClosedBall p.1 : ℂ),
        mem_sphere_zero_iff_norm.mpr ((norm_unitSquareHomeomorphClosedBall_eq_one_iff p.1).mpr p.2)⟩
      invFun := fun u ↦ ⟨unitSquareHomeomorphClosedBall.symm ⟨u.1, sphere_subset_closedBall u.2⟩,
        (norm_unitSquareHomeomorphClosedBall_eq_one_iff _).mp (by
          simp [mem_sphere_zero_iff_norm.mp u.2])⟩
      left_inv := fun p ↦ Subtype.ext (unitSquareHomeomorphClosedBall.symm_apply_apply p.1)
      right_inv := fun u ↦ by
        apply Subtype.ext
        exact congrArg (Subtype.val : closedBall (0 : ℂ) 1 → ℂ)
          (unitSquareHomeomorphClosedBall.apply_symm_apply ⟨u.1, sphere_subset_closedBall u.2⟩)
      continuous_toFun :=
        (continuous_subtype_val.comp
          (unitSquareHomeomorphClosedBall.continuous.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun :=
        (unitSquareHomeomorphClosedBall.symm.continuous.comp
          (continuous_subtype_val.subtype_mk fun u : sphere (0 : ℂ) 1 ↦
            sphere_subset_closedBall u.2)).subtype_mk _ }
  let τ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 := (QS.symm.trans B).trans eS.symm
  let coneD : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
    { toFun := fun w ↦ ⟨τ.sphereCone w.1, by
        rw [mem_closedBall_zero_iff, τ.norm_sphereCone_apply]
        exact mem_closedBall_zero_iff.mp w.2⟩
      invFun := fun w ↦ ⟨τ.sphereCone.symm w.1, by
        rw [mem_closedBall_zero_iff, τ.sphereCone_symm, τ.symm.norm_sphereCone_apply]
        exact mem_closedBall_zero_iff.mp w.2⟩
      left_inv := fun w ↦ Subtype.ext (τ.sphereCone.symm_apply_apply w.1)
      right_inv := fun w ↦ Subtype.ext (τ.sphereCone.apply_symm_apply w.1)
      continuous_toFun := (τ.sphereCone.continuous.comp continuous_subtype_val).subtype_mk
        fun w ↦ by
          dsimp only [comp_apply]
          rw [mem_closedBall_zero_iff, τ.norm_sphereCone_apply]
          exact mem_closedBall_zero_iff.mp w.2
      continuous_invFun := (τ.sphereCone.symm.continuous.comp continuous_subtype_val).subtype_mk
        fun w ↦ by
          dsimp only [comp_apply]
          rw [mem_closedBall_zero_iff, τ.sphereCone_symm, τ.symm.norm_sphereCone_apply]
          exact mem_closedBall_zero_iff.mp w.2 }
  let G : (I × I) ≃ₜ filledHull J := (unitSquareHomeomorphClosedBall.trans coneD).trans eD
  have hG_bdy : ∀ (p : I × I) (hp : p ∈ unitSquareBoundary), (G p : ℂ) = bdyFun p := fun p hp ↦ by
    change e (coneD (unitSquareHomeomorphClosedBall p) : ℂ) = bdyFun p
    have h1 : (coneD (unitSquareHomeomorphClosedBall p) : ℂ) = (τ (QS ⟨p, hp⟩) : ℂ) :=
      τ.sphereCone_apply_coe (QS ⟨p, hp⟩)
    rw [h1]
    exact congrArg Subtype.val (show eS (τ (QS ⟨p, hp⟩)) = B ⟨p, hp⟩ by simp [τ])
  exact ⟨G,
    fun s ↦ (hG_bdy (s, 0) (Or.inr (Or.inr (Or.inl rfl)))).trans (hbdy_bot s),
    fun s ↦ (hG_bdy (s, 1) (Or.inr (Or.inr (Or.inr rfl)))).trans (hbdy_top s),
    fun t ↦ (hG_bdy (0, t) (Or.inl rfl)).trans (hbdy_lft t),
    fun t ↦ (hG_bdy (1, t) (Or.inr (Or.inl rfl))).trans (hbdy_rgt t)⟩

/-- Upper closed half-annulus `{z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧ 0 ≤ z.im}`. -/
def upperHalfAnnulus : Set ℂ := {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧ 0 ≤ z.im}

/-- Lower closed half-annulus `{z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧ z.im ≤ 0}`. -/
def lowerHalfAnnulus : Set ℂ := {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧ z.im ≤ 0}

@[simp] theorem mem_upperHalfAnnulus {z : ℂ} :
    z ∈ upperHalfAnnulus ↔ 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧ 0 ≤ z.im := Iff.rfl

@[simp] theorem mem_lowerHalfAnnulus {z : ℂ} :
    z ∈ lowerHalfAnnulus ↔ 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧ z.im ≤ 0 := Iff.rfl

private lemma polarUpper_apply_mem (p : I × I) :
    ((1 + (p.2 : ℝ) : ℝ) : ℂ) * Complex.exp ((π * (p.1 : ℝ) : ℝ) * Complex.I) ∈
      upperHalfAnnulus := by
  have hr : 0 ≤ 1 + (p.2 : ℝ) := by linarith [p.2.2.1]
  have hn : ‖((1 + (p.2 : ℝ) : ℝ) : ℂ) * Complex.exp ((π * (p.1 : ℝ) : ℝ) * Complex.I)‖ =
      1 + (p.2 : ℝ) := by
    rw [norm_mul, Complex.norm_of_nonneg hr, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨by linarith [p.2.2.1, hn], by linarith [p.2.2.2, hn], ?_⟩
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, mul_one, add_zero, zero_add]
  exact mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le p.1.2.1)
    (mul_le_of_le_one_right Real.pi_pos.le p.1.2.2))

/-- Polar homeomorphism `(s, t) ↦ (1 + t) * exp (π * s * I)` from `I × I` onto
`upperHalfAnnulus`. -/
def upperHalfAnnulusHomeomorph : (I × I) ≃ₜ upperHalfAnnulus := by
  let f : I × I → upperHalfAnnulus := fun p ↦
    ⟨((1 + (p.2 : ℝ) : ℝ) : ℂ) * Complex.exp ((π * (p.1 : ℝ) : ℝ) * Complex.I),
      polarUpper_apply_mem p⟩
  let g : upperHalfAnnulus → I × I := fun z ↦
    (⟨Real.arccos ((z : ℂ).re / ‖(z : ℂ)‖) / π,
      ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
        (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)⟩⟩,
      ⟨‖(z : ℂ)‖ - 1, ⟨by linarith [z.2.1], by linarith [z.2.2.1]⟩⟩)
  have hleft : LeftInverse g f := fun p ↦ by
    have hr : 0 < 1 + (p.2 : ℝ) := by linarith [p.2.2.1]
    have hn : ‖(f p : ℂ)‖ = 1 + (p.2 : ℝ) := by
      dsimp only [f]; rw [norm_mul, Complex.norm_of_nonneg hr.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hre : (f p : ℂ).re = (1 + (p.2 : ℝ)) * Real.cos (π * (p.1 : ℝ)) := by
      dsimp only [f]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    apply Prod.ext <;> apply Subtype.ext
    · change Real.arccos ((f p : ℂ).re / ‖(f p : ℂ)‖) / π = (p.1 : ℝ)
      rw [hre, hn, mul_div_cancel_left₀ _ hr.ne',
        Real.arccos_cos (mul_nonneg Real.pi_pos.le p.1.2.1)
          (mul_le_of_le_one_right Real.pi_pos.le p.1.2.2),
        mul_div_cancel_left₀ _ Real.pi_pos.ne']
    · change ‖(f p : ℂ)‖ - 1 = (p.2 : ℝ); rw [hn]; ring
  have hright : RightInverse g f := fun z ↦ Subtype.ext <| by
    have hn : 0 < ‖(z : ℂ)‖ := by linarith [z.2.1]
    have hc_le : |(z : ℂ).re / ‖(z : ℂ)‖| ≤ 1 := by
      rw [abs_div, abs_of_pos hn, div_le_one hn]; exact Complex.abs_re_le_norm z.1
    set θ := Real.arccos ((z : ℂ).re / ‖(z : ℂ)‖)
    have hcos : Real.cos θ = (z : ℂ).re / ‖(z : ℂ)‖ :=
      Real.cos_arccos (abs_le.mp hc_le).1 (abs_le.mp hc_le).2
    have hsin_sq : Real.sin θ ^ 2 = ((z : ℂ).im / ‖(z : ℂ)‖) ^ 2 := by
      have hpyth : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = ‖(z : ℂ)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hsc := Real.sin_sq_add_cos_sq θ
      rw [hcos] at hsc; field_simp [hn.ne'] at hsc ⊢; linarith
    have hsin : Real.sin θ = (z : ℂ).im / ‖(z : ℂ)‖ :=
      (sq_eq_sq₀ (Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _))
        (div_nonneg z.2.2.2 hn.le)).mp hsin_sq
    change ((1 + (‖(z : ℂ)‖ - 1) : ℝ) : ℂ) *
      Complex.exp ((π * (θ / π) : ℝ) * Complex.I) = (z : ℂ)
    rw [show 1 + (‖(z : ℂ)‖ - 1) = ‖(z : ℂ)‖ by ring, mul_div_cancel₀ _ Real.pi_pos.ne',
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      exact mul_div_cancel₀ _ hn.ne'
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_add]
      exact mul_div_cancel₀ _ hn.ne'
  exact Continuous.homeoOfEquivCompactToT2 (f := ⟨f, g, hleft, hright⟩) <|
    ((Complex.continuous_ofReal.comp
      (continuous_const.add (continuous_subtype_val.comp continuous_snd))).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).mul
          continuous_const))).subtype_mk polarUpper_apply_mem

/-- Polar homeomorphism `(s, t) ↦ (1 + t) * exp (-π * s * I)` from `I × I` onto
`lowerHalfAnnulus`. -/
def lowerHalfAnnulusHomeomorph : (I × I) ≃ₜ lowerHalfAnnulus :=
  upperHalfAnnulusHomeomorph.trans
    { toFun := fun z ↦ ⟨starRingEnd ℂ z.1, by simpa [lowerHalfAnnulus, upperHalfAnnulus] using z.2⟩
      invFun := fun z ↦ ⟨starRingEnd ℂ z.1, by simpa [lowerHalfAnnulus, upperHalfAnnulus] using z.2⟩
      left_inv := fun z ↦ Subtype.ext (Complex.conj_conj z.1)
      right_inv := fun z ↦ Subtype.ext (Complex.conj_conj z.1)
      continuous_toFun := (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk
        fun z ↦ by dsimp only [comp_apply]; simpa [lowerHalfAnnulus, upperHalfAnnulus] using z.2
      continuous_invFun := (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk
        fun z ↦ by dsimp only [comp_apply]; simpa [lowerHalfAnnulus, upperHalfAnnulus] using z.2 }

theorem coe_upperHalfAnnulusHomeomorph (p : I × I) :
    (upperHalfAnnulusHomeomorph p : ℂ) =
      ((1 + (p.2 : ℝ) : ℝ) : ℂ) * Complex.exp ((π * (p.1 : ℝ) : ℝ) * Complex.I) := by
  rfl

theorem coe_lowerHalfAnnulusHomeomorph (p : I × I) :
    (lowerHalfAnnulusHomeomorph p : ℂ) =
      ((1 + (p.2 : ℝ) : ℝ) : ℂ) * Complex.exp ((-(π * (p.1 : ℝ)) : ℝ) * Complex.I) := by
  have h1 : (lowerHalfAnnulusHomeomorph p : ℂ) =
      (starRingEnd ℂ) (upperHalfAnnulusHomeomorph p : ℂ) := rfl
  rw [h1, coe_upperHalfAnnulusHomeomorph, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 2; push_cast; ring

end SquareAndHalfAnnulusModels

end TopologicalSpace
