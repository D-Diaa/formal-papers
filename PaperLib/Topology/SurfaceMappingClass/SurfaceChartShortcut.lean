module

public import PaperLib.Topology.SurfaceMappingClass.SurfaceInteriorJordan

import PaperLib.Topology.SurfaceMappingClass.PlanarShortcut
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Chart Jordan Curve Shortcutting Against Patch Edges

Given a `SurfaceDiskPatch` `P` on a Hausdorff space `S` and a coordinate chart
`φ : V ≃ₜ ball (0 : ℂ) 3`, this module shortcuts a circle `sphere (0 : ℂ) r` (`1 < r < 2`,
avoiding all chart images of `P.graph.verts`) against finitely many pairwise-disjoint closed
subarcs of the edges of `P` covering a closed annulus around `sphere (0 : ℂ) r`.

The resulting Jordan curve `J_ℂ ⊆ ball (0 : ℂ) 2 \ closedBall (0 : ℂ) 1` encloses
`closedBall (0 : ℂ) 1`, meets `P.graph.locus` in a finite disjoint union of closed connected
subarcs of edges of `P` avoiding `P.graph.verts`, and is never contained in `P.graph.locus`.

## Main Results

- `Homeomorph.MappingClassGroup.SurfaceDiskPatch.exists_split_crosscut_list`
- `Homeomorph.MappingClassGroup.SurfaceDiskPatch.exists_chart_shortcut_jordan`
-/

public section

open Function Metric Set Topology
open scoped unitInterval

namespace Homeomorph.MappingClassGroup

/-- Any two distinct points `c₁ ≠ c₂` on `Circle` satisfy `c₁ * Circle.exp θ = c₂` for some
`θ ∈ Ioo 0 (2π)`. -/
theorem circle_exp_surj_Ioo {c₁ c₂ : Circle} (hne : c₁ ≠ c₂) :
    ∃ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), c₁ * Circle.exp θ = c₂ := by
  let w : ℂ := ((c₁⁻¹ * c₂ : Circle) : ℂ)
  have hw_norm : ‖w‖ = 1 := Circle.norm_coe _
  have hw_ne0 : w ≠ 0 := by intro h; simp [h] at hw_norm
  have hw_ne1 : w ≠ 1 := fun h ↦ hne (by
    have h1 : c₁⁻¹ * c₂ = 1 := Subtype.ext h
    have h2 := congrArg (c₁ * ·) h1
    simpa [mul_inv_cancel_left] using h2.symm)
  let a : ℝ := Complex.arg w
  have ha_ge : -Real.pi < a := Complex.neg_pi_lt_arg w
  have ha_le : a ≤ Real.pi := Complex.arg_le_pi w
  have hexp_a : Complex.exp ((a : ℂ) * Complex.I) = w := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw_norm, Complex.ofReal_one, one_mul] at h
    exact h
  let θ : ℝ := if 0 < a then a else a + 2 * Real.pi
  have hθ_mem : θ ∈ Ioo (0 : ℝ) (2 * Real.pi) := by
    dsimp [θ]; split_ifs with ha
    · exact ⟨ha, by linarith [Real.pi_pos]⟩
    · push Not at ha
      refine ⟨by linarith, ?_⟩
      have ha_ne0 : a ≠ 0 := fun h0 ↦ hw_ne1 (by
        rw [← hexp_a, h0, Complex.ofReal_zero, zero_mul, Complex.exp_zero])
      linarith [lt_of_le_of_ne ha ha_ne0]
  have hθ_exp : Circle.exp θ = c₁⁻¹ * c₂ := by
    apply Subtype.ext
    change Complex.exp ((θ : ℂ) * Complex.I) = w
    dsimp [θ]; split_ifs with ha
    · exact hexp_a
    · rw [Complex.ofReal_add, add_mul, Complex.exp_add, hexp_a]
      have : ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I := by push_cast; ring
      rw [this, Complex.exp_two_pi_mul_I, mul_one]
  exact ⟨θ, hθ_mem, by rw [hθ_exp, mul_inv_cancel_left]⟩

/-- For any `θ ∈ Ioo 0 (2π)`, `Circle.exp θ ≠ 1`. -/
theorem circle_exp_ne_one_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    Circle.exp θ ≠ 1 := by
  intro hexp
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (congrArg Subtype.val hexp)
  have hreal : θ = k * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, sub_zero,
      Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at this
    linarith
  have h1 : (1 : ℤ) ≤ k := Int.cast_pos.mp (by nlinarith [Real.pi_pos, hθ.1] : (0 : ℝ) < k)
  have h2 : k < 1 :=
    Int.cast_lt.mp (by push_cast; nlinarith [Real.pi_pos, hθ.2] : (k : ℝ) < (1 : ℤ))
  omega

/-- The complement of a singleton in `Circle` is connected. -/
theorem isConnected_circle_sdiff_singleton (c₀ : Circle) :
    IsConnected (({c₀} : Set Circle)ᶜ) := by
  let g : ℝ → Circle := fun θ ↦ c₀ * Circle.exp θ
  have hg_img : g '' Ioo (0 : ℝ) (2 * Real.pi) = ({c₀} : Set Circle)ᶜ := by
    ext c; constructor
    · rintro ⟨θ, hθ, rfl⟩ hEq
      have hexp : Circle.exp θ = 1 :=
        mul_left_cancel (show c₀ * Circle.exp θ = c₀ * 1 by rw [mul_one]; exact hEq)
      exact circle_exp_ne_one_of_mem_Ioo hθ hexp
    · intro hc
      obtain ⟨θ, hθ, hEq⟩ := circle_exp_surj_Ioo (Ne.symm hc)
      exact ⟨θ, hθ, hEq⟩
  have hIoo_conn : IsConnected (Ioo (0 : ℝ) (2 * Real.pi)) :=
    ⟨⟨Real.pi, Real.pi_pos, by linarith [Real.pi_pos]⟩, isPreconnected_Ioo⟩
  exact hg_img ▸ hIoo_conn.image g (continuous_const.mul Circle.exp.continuous).continuousOn

/-- Every point of a topological circle `J_S` (`Circle ≃ₜ J_S`) lies in the closure of
`J_S \ {w₀}` for any `w₀ : S`. -/
theorem subset_closure_circle_sdiff_singleton {S : Type*} [TopologicalSpace S] {J_S : Set S}
    (eJS : Circle ≃ₜ J_S) (w₀ : S) : J_S ⊆ closure (J_S \ {w₀}) := by
  intro x hx
  by_cases hxw : x = w₀
  · subst hxw
    rw [_root_.mem_closure_iff]
    intro U hU hxwU
    let c₀ := eJS.symm ⟨x, hx⟩
    have hpre : IsOpen ((fun θ : ℝ ↦ (eJS (c₀ * Circle.exp θ) : S)) ⁻¹' U) :=
      hU.preimage ((continuous_subtype_val.comp eJS.continuous).comp
        (continuous_const.mul Circle.exp.continuous))
    have h0_mem : (0 : ℝ) ∈ (fun θ : ℝ ↦ (eJS (c₀ * Circle.exp θ) : S)) ⁻¹' U := by
      change (eJS (c₀ * Circle.exp 0) : S) ∈ U
      simp only [Circle.exp_zero, mul_one, c₀]; rw [eJS.apply_symm_apply]; exact hxwU
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hpre 0 h0_mem
    let θ := min (ε / 2) Real.pi
    have hθ_pos : 0 < θ := lt_min (half_pos hε_pos) Real.pi_pos
    have hθ_ball : θ ∈ ball (0 : ℝ) ε := by
      rw [mem_ball_zero_iff, Real.norm_of_nonneg hθ_pos.le]
      linarith [min_le_left (ε / 2) Real.pi]
    have hθ_lt : θ < 2 * Real.pi := by linarith [min_le_right (ε / 2) Real.pi, Real.pi_pos]
    have hne_c : c₀ * Circle.exp θ ≠ c₀ := fun hEq ↦
      circle_exp_ne_one_of_mem_Ioo ⟨hθ_pos, hθ_lt⟩
        (mul_left_cancel (show c₀ * Circle.exp θ = c₀ * 1 by rw [mul_one]; exact hEq))
    refine ⟨(eJS (c₀ * Circle.exp θ) : S), hε_sub hθ_ball, (eJS _).2, fun hEq ↦ hne_c ?_⟩
    exact eJS.injective (Subtype.ext (by
      change (eJS (c₀ * Circle.exp θ) : S) = (eJS c₀ : S)
      rw [hEq]; exact (congrArg Subtype.val (eJS.apply_symm_apply ⟨x, hx⟩)).symm))
  · exact subset_closure ⟨hx, hxw⟩

/-- Pulling a preconnected set `s ⊆ t` back to the subtype `t` preserves preconnectedness. -/
theorem isPreconnected_subtype_preimage {X : Type*} [TopologicalSpace X] {t s : Set X}
    (hst : s ⊆ t) (hs : IsPreconnected s) :
    IsPreconnected ((Subtype.val : t → X) ⁻¹' s) := by
  intro U V hU hV hcov hneU hneV
  rw [isOpen_induced_iff] at hU hV
  obtain ⟨U₀, hU₀, rfl⟩ := hU
  obtain ⟨V₀, hV₀, rfl⟩ := hV
  have hcov₀ : s ⊆ U₀ ∪ V₀ := fun x hx ↦ hcov (show (⟨x, hst hx⟩ : t) ∈ _ from hx)
  obtain ⟨⟨x₁, hx₁t⟩, hx₁s, hx₁U⟩ := hneU
  obtain ⟨⟨x₂, hx₂t⟩, hx₂s, hx₂V⟩ := hneV
  obtain ⟨y, hys, hyU, hyV⟩ := hs U₀ V₀ hU₀ hV₀ hcov₀ ⟨x₁, hx₁s, hx₁U⟩ ⟨x₂, hx₂s, hx₂V⟩
  exact ⟨⟨y, hst hys⟩, hys, hyU, hyV⟩

/-- Splitting a `SurfaceDiskPatch` along a finite list of pairwise-disjoint simple crosscuts
whose open interiors all lie in the union of cell interiors of `P`. -/
theorem SurfaceDiskPatch.exists_split_crosscut_list {S : Type*} [TopologicalSpace S] [T2Space S]
    (P : SurfaceDiskPatch S) {m : ℕ} (a b : Fin m → S) (β : ∀ i : Fin m, Path (a i) (b i))
    (haV : ∀ i, a i ∈ P.graph.verts) (hbV : ∀ i, b i ∈ P.graph.verts) (hab : ∀ i, a i ≠ b i)
    (hβ_inj : ∀ i, Injective (β i))
    (hβ_int : ∀ i, β i '' Ioo (0 : I) 1 ⊆ ⋃ C ∈ P.cells, interior C)
    (hβ_disj : Pairwise fun i j ↦ Disjoint (β i '' Ioo (0 : I) 1) (β j '' Ioo (0 : I) 1)) :
    ∃ P' : SurfaceDiskPatch S,
      P'.carrier = P.carrier ∧
      P'.graph.verts = P.graph.verts ∧
      P'.graph.locus = P.graph.locus ∪ ⋃ i : Fin m, range (β i) ∧
      (∀ e ∈ P'.graph.edges, e ∈ P.graph.edges ∨ ∃ i : Fin m, e = range (β i)) ∧
      (⋃ C ∈ P'.cells, interior C) =
        (⋃ C ∈ P.cells, interior C) \ ⋃ i : Fin m, range (β i) := by
  have hstep : ∀ n : ℕ, n ≤ m →
      ∃ Pn : SurfaceDiskPatch S,
        Pn.carrier = P.carrier ∧
        Pn.graph.verts = P.graph.verts ∧
        Pn.graph.locus = P.graph.locus ∪ ⋃ (i : Fin m) (_ : i.1 < n), range (β i) ∧
        (∀ e ∈ Pn.graph.edges, e ∈ P.graph.edges ∨ ∃ i : Fin m, e = range (β i)) ∧
        (⋃ C ∈ Pn.cells, interior C) =
          (⋃ C ∈ P.cells, interior C) \ ⋃ (i : Fin m) (_ : i.1 < n), range (β i) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨P, rfl, rfl, by simp, fun e he ↦ Or.inl he, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨Pk, hcar_k, hverts_k, hloc_k, hedges_k, hint_k⟩ := ih (Nat.le_of_succ_le hk)
      let ik : Fin m := ⟨k, hk⟩
      have hβk_in : β ik '' Ioo (0 : I) 1 ⊆ ⋃ C ∈ Pk.cells, interior C := by
        rw [hint_k]
        rintro _ ⟨t, ht, rfl⟩
        refine ⟨hβ_int ik ⟨t, ht, rfl⟩, fun hmem ↦ ?_⟩
        obtain ⟨j, hj_lt, s, hs⟩ := mem_iUnion₂.mp hmem
        have hjne : j ≠ ik := fun h ↦ by subst h; exact Nat.lt_irrefl k hj_lt
        have hs0 : (0 : ℝ) < s.1 := lt_of_le_of_ne s.2.1 fun h0 ↦ by
          have : s = 0 := Subtype.ext h0.symm; rw [this, (β j).source] at hs
          obtain ⟨C, hC, hxt⟩ := mem_iUnion₂.mp (hβ_int ik ⟨t, ht, rfl⟩)
          obtain ⟨-, -, -, -, -, -, hdC⟩ := P.cell_disk C hC
          exact disjoint_left.mp hdC hxt (hs ▸ P.graph.verts_subset_locus (haV j))
        have hs1 : s.1 < 1 := lt_of_le_of_ne s.2.2 fun h1 ↦ by
          have : s = 1 := Subtype.ext h1; rw [this, (β j).target] at hs
          obtain ⟨C, hC, hxt⟩ := mem_iUnion₂.mp (hβ_int ik ⟨t, ht, rfl⟩)
          obtain ⟨-, -, -, -, -, -, hdC⟩ := P.cell_disk C hC
          exact disjoint_left.mp hdC hxt (hs ▸ P.graph.verts_subset_locus (hbV j))
        exact disjoint_left.mp (hβ_disj hjne) ⟨s, ⟨hs0, hs1⟩, hs⟩ ⟨t, ht, rfl⟩
      obtain ⟨Pk', hcar', hloc', hverts', hedges', hint'⟩ :=
        Pk.exists_split_crosscut_in_union (hverts_k.symm ▸ haV ik) (hverts_k.symm ▸ hbV ik)
          (hab ik) (β ik) (hβ_inj ik) hβk_in
      have hun_eq : (⋃ (i : Fin m) (_ : i.1 < k + 1), range (β i)) =
          (⋃ (i : Fin m) (_ : i.1 < k), range (β i)) ∪ range (β ik) := by
        ext x; simp only [mem_iUnion, mem_union, exists_prop]
        constructor
        · rintro ⟨i, hi, hx⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hEq
          · exact Or.inl ⟨i, hlt, hx⟩
          · have hi_eq : i = ik := Fin.ext hEq
            exact Or.inr (hi_eq ▸ hx)
        · rintro (⟨i, hi, hx⟩ | hx)
          · exact ⟨i, Nat.lt_succ_of_lt hi, hx⟩
          · exact ⟨ik, Nat.lt_succ_self k, hx⟩
      refine ⟨Pk', hcar'.trans hcar_k, hverts'.trans hverts_k, ?_, ?_, ?_⟩
      · rw [hloc', hloc_k, hun_eq, union_assoc]
      · intro e he
        have hm : e ∈ (Pk'.graph.edges : Set (Set S)) := he
        rw [hedges'] at hm
        rcases hm with rfl | hek
        · exact Or.inr ⟨ik, rfl⟩
        · exact hedges_k e hek
      · rw [hint', hint_k, hun_eq, Set.sdiff_sdiff]
  obtain ⟨P', hcar, hverts, hloc, hedges, hint⟩ := hstep m le_rfl
  have hun_all : (⋃ (i : Fin m) (_ : i.1 < m), range (β i)) = ⋃ i : Fin m, range (β i) := by
    ext x; simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨i, _, hx⟩ ↦ ⟨i, hx⟩, fun ⟨i, hx⟩ ↦ ⟨i, i.2, hx⟩⟩
  rw [hun_all] at hloc hint
  exact ⟨P', hcar, hverts, hloc, hedges, hint⟩

/-- A closed Jordan curve `J_S = φ⁻¹(J_ℂ)` inside a coordinate chart `φ : V ≃ₜ ball (0 : ℂ) 3`
cannot be contained in the range of a single injective path `γ : I → S`. -/
private lemma not_jordan_subset_range_path {S : Type*} [TopologicalSpace S] [T2Space S]
    {V : Set S} (φ : V ≃ₜ ball (0 : ℂ) 3) {J : Set ℂ} (hJ : TauCeti.IsJordanCurve J)
    (hJ_ball : J ⊆ ball (0 : ℂ) 3) {a b : S} {γ : Path a b} (hγ_inj : Injective γ) :
    ¬ ((fun z : ball (0 : ℂ) 3 ↦ (φ.symm z : S)) '' {z | (z : ℂ) ∈ J} ⊆ range γ) := by
  intro hsub
  obtain ⟨eJ⟩ := TauCeti.isJordanCurve_iff.mp hJ
  let emb : ball (0 : ℂ) 3 → S := fun z ↦ (φ.symm z : S)
  have hemb_cont : Continuous emb := continuous_subtype_val.comp φ.symm.continuous
  have hemb_inj : Injective emb := fun z₁ z₂ h ↦ φ.symm.injective (Subtype.ext h)
  have hγ_homeo : I ≃ₜ range γ :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (fun t ↦ ⟨γ t, mem_range_self t⟩)
      ⟨fun t₁ t₂ h ↦ hγ_inj (congrArg Subtype.val h), fun ⟨_, t, ht⟩ ↦ ⟨t, Subtype.ext ht⟩⟩)
      (γ.continuous.subtype_mk _)
  let g : Circle → range γ := fun c ↦
    let w : ℂ := (eJ.symm c : ℂ)
    ⟨emb ⟨w, hJ_ball (eJ.symm c).2⟩, hsub ⟨⟨w, hJ_ball (eJ.symm c).2⟩, (eJ.symm c).2, rfl⟩⟩
  have hg_cont : Continuous g := Continuous.subtype_mk
    (hemb_cont.comp (Continuous.subtype_mk (continuous_subtype_val.comp eJ.symm.continuous) _)) _
  let f : Circle → ℝ := fun c ↦ (hγ_homeo.symm (g c) : ℝ)
  have hf_cont : Continuous f := continuous_subtype_val.comp (hγ_homeo.symm.continuous.comp hg_cont)
  have hf_inj : Injective f := fun c₁ c₂ h ↦ by
    have h1 : g c₁ = g c₂ := hγ_homeo.symm.injective (Subtype.ext h)
    have h1' : emb ⟨(eJ.symm c₁ : ℂ), hJ_ball (eJ.symm c₁).2⟩ =
        emb ⟨(eJ.symm c₂ : ℂ), hJ_ball (eJ.symm c₂).2⟩ :=
      congrArg (Subtype.val : range γ → S) h1
    have h2 : (eJ.symm c₁ : ℂ) = (eJ.symm c₂ : ℂ) :=
      congrArg (Subtype.val : ball (0 : ℂ) 3 → ℂ) (hemb_inj h1')
    exact eJ.symm.injective (Subtype.ext h2)
  have hne : (univ : Set Circle).Nonempty := ⟨1, mem_univ _⟩
  obtain ⟨c₁, -, hc₁_min⟩ := isCompact_univ.exists_isMinOn hne hf_cont.continuousOn
  obtain ⟨c₂, -, hc₂_max⟩ := isCompact_univ.exists_isMaxOn hne hf_cont.continuousOn
  have hc₁₂ : c₁ ≠ c₂ := fun hEq ↦ by
    have hconst : ∀ c : Circle, f c = f c₁ := fun c ↦
      le_antisymm (hEq ▸ hc₂_max (mem_univ c)) (hc₁_min (mem_univ c))
    have hne1 : (1 : Circle) ≠ -1 := by
      intro h; have := congrArg (Subtype.val : Circle → ℂ) h; norm_num at this
    exact hne1 (hf_inj ((hconst 1).trans (hconst (-1)).symm))
  have hlt : f c₁ < f c₂ := lt_of_le_of_ne (hc₁_min (mem_univ c₂)) (fun h ↦ hc₁₂ (hf_inj h))
  obtain ⟨θ₀, ⟨hθ₀_pos, hθ₀_lt⟩, hθ₀_eq⟩ := circle_exp_surj_Ioo hc₁₂
  let h : ℝ → ℝ := fun θ ↦ f (c₁ * Circle.exp θ)
  have hh_cont : Continuous h := hf_cont.comp (continuous_const.mul Circle.exp.continuous)
  have hh0 : h 0 = f c₁ := by simp [h]
  have hhθ₀ : h θ₀ = f c₂ := by simp [h, hθ₀_eq]
  have hh2pi : h (2 * Real.pi) = f c₁ := by
    have : Circle.exp (2 * Real.pi) = 1 := by
      apply Subtype.ext; change Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1
      push_cast; exact Complex.exp_two_pi_mul_I
    simp [h, this]
  let m : ℝ := (f c₁ + f c₂) / 2
  have hm_lt1 : f c₁ < m := by dsimp [m]; linarith
  have hm_lt2 : m < f c₂ := by dsimp [m]; linarith
  obtain ⟨s₁, hs₁_mem, hs₁_eq⟩ := intermediate_value_Icc hθ₀_pos.le hh_cont.continuousOn
    (show m ∈ Icc (h 0) (h θ₀) from ⟨by rw [hh0]; exact hm_lt1.le, by rw [hhθ₀]; exact hm_lt2.le⟩)
  obtain ⟨s₂, hs₂_mem, hs₂_eq⟩ := intermediate_value_Icc' hθ₀_lt.le hh_cont.continuousOn
    (show m ∈ Icc (h (2 * Real.pi)) (h θ₀) from
      ⟨by rw [hh2pi]; exact hm_lt1.le, by rw [hhθ₀]; exact hm_lt2.le⟩)
  have hs₁_lt : s₁ < θ₀ :=
    lt_of_le_of_ne hs₁_mem.2 fun hEq ↦ hm_lt2.ne (hs₁_eq.symm.trans (hEq ▸ hhθ₀))
  have hs₂_gt : θ₀ < s₂ :=
    lt_of_le_of_ne hs₂_mem.1 fun hEq ↦ hm_lt2.ne (hs₂_eq.symm.trans (hEq ▸ hhθ₀))
  have hs₁_pos : 0 < s₁ :=
    lt_of_le_of_ne hs₁_mem.1 fun hEq ↦ hm_lt1.ne' (hs₁_eq.symm.trans (hEq ▸ hh0))
  have hs₂_lt : s₂ < 2 * Real.pi :=
    lt_of_le_of_ne hs₂_mem.2 fun hEq ↦ hm_lt1.ne' (hs₂_eq.symm.trans (hEq ▸ hh2pi))
  have hc_eq : Circle.exp s₁ = Circle.exp s₂ :=
    mul_left_cancel (hf_inj (hs₁_eq.trans hs₂_eq.symm))
  have hdiff_exp : Circle.exp (s₂ - s₁) = 1 := by
    apply Subtype.ext
    change Complex.exp (((s₂ - s₁ : ℝ) : ℂ) * Complex.I) = 1
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub,
      show Complex.exp ((s₂ : ℂ) * Complex.I) = Complex.exp ((s₁ : ℂ) * Complex.I) from
        congrArg Subtype.val hc_eq.symm, div_self (Complex.exp_ne_zero _)]
  exact circle_exp_ne_one_of_mem_Ioo ⟨by linarith, by linarith⟩ hdiff_exp

/-- Shortcutting a circle in `ball (0 : ℂ) 2 \ closedBall (0 : ℂ) 1` against the edges of a
`SurfaceDiskPatch` inside a chart `φ : V ≃ₜ ball (0 : ℂ) 3`. Returns a Jordan curve `J_ℂ`
enclosing `closedBall (0 : ℂ) 1` inside `ball (0 : ℂ) 2` and a finite pairwise-disjoint family
of subarcs `α_i` of distinct edges of `P` whose intersections with `J_ℂ` are preconnected and
whose images exhaust `J_S ∩ P.graph.locus`. -/
theorem SurfaceDiskPatch.exists_chart_shortcut_jordan {S : Type*} [TopologicalSpace S] [T2Space S]
    (P : SurfaceDiskPatch S) {V : Set S} (hV_open : IsOpen V) (φ : V ≃ₜ ball (0 : ℂ) 3) :
    let ψ : ball (0 : ℂ) 3 → S := fun z ↦ (φ.symm z : S)
    ∃ (J_ℂ : Set ℂ) (M : ℕ) (src dst : Fin M → ℂ) (α : ∀ i : Fin M, Path (src i) (dst i))
      (parentEdge : Fin M → Set S),
      TauCeti.IsJordanCurve J_ℂ ∧
      closedBall (0 : ℂ) 1 ⊆ TauCeti.jordanInside J_ℂ ∧
      TauCeti.filledHull J_ℂ ⊆ ball (0 : ℂ) 2 ∧
      J_ℂ ⊆ ball (0 : ℂ) 3 ∧
      (∀ i, Injective (α i)) ∧
      (∀ i, range (α i) ⊆ ball (0 : ℂ) 3) ∧
      (Pairwise fun i j ↦ Disjoint (range (α i)) (range (α j))) ∧
      (∀ i, parentEdge i ∈ P.graph.edges) ∧
      (∀ i, ψ '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ range (α i)} ⊆
        parentEdge i \ (P.graph.verts : Set S)) ∧
      (∀ i, IsPreconnected (J_ℂ ∩ range (α i))) ∧
      (ψ '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ J_ℂ}) ∩ P.graph.locus =
        (⋃ i : Fin M, ψ '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ J_ℂ ∩ range (α i)}) ∧
      ¬ (ψ '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ J_ℂ} ⊆ P.graph.locus) := by
  classical
  intro ψ
  have hψ_cont : Continuous ψ := continuous_subtype_val.comp φ.symm.continuous
  have hψ_inj : Injective ψ := fun z₁ z₂ h ↦ φ.symm.injective (Subtype.ext h)
  have hψ_open : IsOpenMap ψ :=
    (hV_open.isOpenEmbedding_subtypeVal.isOpenMap).comp φ.symm.isOpenMap
  -- Step 1: Choose an open annulus `r₁ < ‖z‖ < r₂` inside `Ioo 1 2` avoiding all norms of
  -- `φ(P.graph.verts ∩ V)`.
  let W_V : Finset ℂ :=
    (P.graph.verts.filter (· ∈ V)).attach.image fun x ↦
      (φ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩ : ℂ)
  have hW_mem : ∀ w : ℂ, w ∈ W_V ↔ ∃ v ∈ P.graph.verts, ∃ hv : v ∈ V, (φ ⟨v, hv⟩ : ℂ) = w := by
    intro w; simp only [W_V, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_filter]
    constructor
    · rintro ⟨v, ⟨hvP, hvV⟩, rfl⟩; exact ⟨v, hvP, hvV, rfl⟩
    · rintro ⟨v, hvP, hvV, rfl⟩; exact ⟨v, ⟨hvP, hvV⟩, rfl⟩
  obtain ⟨r₁, r, r₂, hr₁_gt, hr₁_lt, hr_lt, hr₂_lt, havoid_rad⟩ :=
    exists_annulus_avoid_finset (W_V.image fun w ↦ ‖w‖)
  let K_ℂ : Set ℂ := closedBall (0 : ℂ) ((r + r₂) / 2) \ ball (0 : ℂ) ((r₁ + r) / 2)
  let W_ℂ : Set ℂ := ball (0 : ℂ) r₂ \ closedBall (0 : ℂ) r₁
  have hKW_ℂ : K_ℂ ⊆ W_ℂ := fun z ⟨h1, h2⟩ ↦ by
    rw [mem_closedBall_zero_iff] at h1; rw [mem_ball_zero_iff, not_lt] at h2
    exact ⟨mem_ball_zero_iff.mpr (by linarith), fun h ↦ by linarith [mem_closedBall_zero_iff.mp h]⟩
  have hW_ball3 : W_ℂ ⊆ ball (0 : ℂ) 3 := fun z hz ↦
    mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hz.1])
  have hW_ann : W_ℂ ⊆ ball (0 : ℂ) 2 \ closedBall (0 : ℂ) 1 := fun z ⟨h1, h2⟩ ↦ by
    rw [mem_ball_zero_iff] at h1; rw [mem_closedBall_zero_iff, not_le] at h2
    exact ⟨mem_ball_zero_iff.mpr (by linarith), fun h ↦ by linarith [mem_closedBall_zero_iff.mp h]⟩
  have hW_avoid_W : Disjoint W_ℂ (W_V : Set ℂ) := by
    rw [disjoint_left]; intro w ⟨h1, h2⟩ hw
    rw [mem_ball_zero_iff] at h1; rw [mem_closedBall_zero_iff, not_le] at h2
    exact havoid_rad ‖w‖ (Finset.mem_image_of_mem _ hw) ⟨h2.le, h1.le⟩
  let K_S : Set S := ψ '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ K_ℂ}
  let W_S : Set S := ψ '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ W_ℂ}
  have hK_S_cl : IsClosed K_S := by
    have hcomp_K : IsCompact K_ℂ :=
      (isCompact_closedBall (0 : ℂ) ((r + r₂) / 2)).diff isOpen_ball
    have himg : (Subtype.val : ball (0 : ℂ) 3 → ℂ) '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ K_ℂ} =
        K_ℂ := by
      ext w; constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · intro hw; exact ⟨⟨w, hW_ball3 (hKW_ℂ hw)⟩, hw, rfl⟩
    have hcomp_sub : IsCompact {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ K_ℂ} :=
      Topology.IsInducing.subtypeVal.isCompact_iff.mpr (by rw [himg]; exact hcomp_K)
    exact (hcomp_sub.image hψ_cont).isClosed
  have hW_S_open : IsOpen W_S :=
    hψ_open _ ((isOpen_ball.sdiff isClosed_closedBall).preimage continuous_subtype_val)
  have hKW_S : K_S ⊆ W_S := image_mono fun _ hz ↦ hKW_ℂ hz
  have hW_S_avoid_V : Disjoint W_S (P.graph.verts : Set S) := by
    rw [disjoint_left]; rintro _ ⟨z, hzW, rfl⟩ hv
    have hvV : ψ z ∈ V := (φ.symm z).2
    have hmemW : (z : ℂ) ∈ W_V := (hW_mem (z : ℂ)).mpr ⟨ψ z, hv, hvV, by
      have : (⟨ψ z, hvV⟩ : V) = φ.symm z := Subtype.ext rfl
      rw [this, φ.apply_symm_apply]⟩
    exact disjoint_left.mp hW_avoid_W hzW hmemW
  -- Step 2: Cover `e ∩ K_S` inside `W_S` by finitely many pairwise-disjoint closed subarcs of
  -- every edge `e ∈ P.graph.edges`, and lift them to `W_ℂ ⊆ ℂ`.
  have hedge_cover : ∀ e ∈ P.graph.edges,
      ∃ (n : ℕ) (src dst : Fin n → ℂ) (α : ∀ j : Fin n, Path (src j) (dst j)),
        (∀ j, Injective (α j)) ∧
        (∀ j, range (α j) ⊆ W_ℂ) ∧
        Pairwise (fun j₁ j₂ ↦ Disjoint (range (α j₁)) (range (α j₂))) ∧
        (∀ j, ψ '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ range (α j)} ⊆ e \ (P.graph.verts : Set S)) ∧
        (∀ z : ball (0 : ℂ) 3, (z : ℂ) ∈ K_ℂ → ψ z ∈ e → ∃ j : Fin n, (z : ℂ) ∈ range (α j)) := by
    intro e he
    obtain ⟨u, _, v, _, _, γ, hγ_inj, rfl, _⟩ := P.graph.edge_arc e he
    obtain ⟨n, a, b, hab, hIcc_disj, hIcc_W, hpre_K⟩ :=
      exists_disjoint_subarcs_covering_compact γ.continuous hK_S_cl hW_S_open hKW_S
    let pI : Fin n → I → I := fun j t ↦
      ⟨(1 - t.1) * (a j).1 + t.1 * (b j).1,
        by nlinarith [t.2.1, t.2.2, (a j).2.1, (b j).2.1],
        by nlinarith [t.2.1, t.2.2, (a j).2.2, (b j).2.2]⟩
    have hpI_mem : ∀ (j : Fin n) (t : I), pI j t ∈ Icc (a j) (b j) := fun j t ↦ by
      have hlt : (a j).1 < (b j).1 := hab j
      exact ⟨show (a j).1 ≤ (1 - t.1) * (a j).1 + t.1 * (b j).1 by nlinarith [t.2.1, t.2.2],
        show (1 - t.1) * (a j).1 + t.1 * (b j).1 ≤ (b j).1 by nlinarith [t.2.1, t.2.2]⟩
    have hparam_W : ∀ (j : Fin n) (t : I), γ (pI j t) ∈ W_S := fun j t ↦
      hIcc_W j ⟨pI j t, hpI_mem j t, rfl⟩
    have hW_sub_V : W_S ⊆ V := by rintro _ ⟨z, _, rfl⟩; exact (φ.symm z).2
    have hpI_cont : ∀ j, Continuous (pI j) := fun j ↦ Continuous.subtype_mk
      (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)) _
    have hpI_inj : ∀ j, Injective (pI j) := fun j t₁ t₂ h ↦ Subtype.ext (by
      have h1 := congrArg Subtype.val h
      change (1 - t₁.1) * (a j).1 + t₁.1 * (b j).1 =
        (1 - t₂.1) * (a j).1 + t₂.1 * (b j).1 at h1
      have hlt : (a j).1 < (b j).1 := hab j
      nlinarith)
    let src : Fin n → ℂ := fun j ↦
      (φ ⟨γ (a j), hW_sub_V (hIcc_W j ⟨a j, left_mem_Icc.mpr (hab j).le, rfl⟩)⟩ : ℂ)
    let dst : Fin n → ℂ := fun j ↦
      (φ ⟨γ (b j), hW_sub_V (hIcc_W j ⟨b j, right_mem_Icc.mpr (hab j).le, rfl⟩)⟩ : ℂ)
    let α : ∀ j : Fin n, Path (src j) (dst j) := fun j ↦
      { toFun := fun t ↦ (φ ⟨γ (pI j t), hW_sub_V (hparam_W j t)⟩ : ℂ)
        continuous_toFun := continuous_subtype_val.comp
          (φ.continuous.comp ((γ.continuous.comp (hpI_cont j)).subtype_mk _))
        source' := by
          have hp0 : pI j 0 = a j := Subtype.ext (by simp [pI])
          change (φ ⟨γ (pI j 0), _⟩ : ℂ) = (φ ⟨γ (a j), _⟩ : ℂ)
          congr 2; exact Subtype.ext (congrArg γ hp0)
        target' := by
          have hp1 : pI j 1 = b j := Subtype.ext (by simp [pI])
          change (φ ⟨γ (pI j 1), _⟩ : ℂ) = (φ ⟨γ (b j), _⟩ : ℂ)
          congr 2; exact Subtype.ext (congrArg γ hp1) }
    have hα_range : ∀ j, range (α j) =
        {w : ℂ | ∃ t ∈ Icc (a j) (b j), ∃ hv : γ t ∈ V, (φ ⟨γ t, hv⟩ : ℂ) = w} := fun j ↦ by
      ext w; constructor
      · rintro ⟨t, rfl⟩
        exact ⟨pI j t, hpI_mem j t, hW_sub_V (hparam_W j t), rfl⟩
      · rintro ⟨t, ⟨hta, htb⟩, hv, rfl⟩
        have hta' : (a j).1 ≤ t.1 := hta
        have htb' : t.1 ≤ (b j).1 := htb
        have hlt : (a j).1 < (b j).1 := hab j
        have hpos : 0 < (b j).1 - (a j).1 := sub_pos.mpr hlt
        let s : I := ⟨(t.1 - (a j).1) / ((b j).1 - (a j).1),
          div_nonneg (sub_nonneg.mpr hta') hpos.le,
          (div_le_one hpos).mpr (sub_le_sub_right htb' _)⟩
        refine ⟨s, ?_⟩
        have hps : pI j s = t := Subtype.ext (by
          dsimp [pI, s]
          have hne : (b j).1 - (a j).1 ≠ 0 := hpos.ne'
          field_simp; ring)
        change (φ ⟨γ (pI j s), _⟩ : ℂ) = (φ ⟨γ t, hv⟩ : ℂ)
        congr 2; exact Subtype.ext (congrArg γ hps)
    refine ⟨n, src, dst, α, ?_, ?_, ?_, ?_, ?_⟩
    · intro j t₁ t₂ hEq
      have h1 : γ (pI j t₁) = γ (pI j t₂) :=
        congrArg Subtype.val (φ.injective (Subtype.ext hEq))
      exact hpI_inj j (hγ_inj h1)
    · rintro j _ ⟨t, rfl⟩
      obtain ⟨z, hzW, hzEq⟩ := hparam_W j t
      have hEq : φ ⟨γ (pI j t), hW_sub_V (hparam_W j t)⟩ = z := by
        have : (⟨γ (pI j t), hW_sub_V (hparam_W j t)⟩ : V) = φ.symm z := Subtype.ext hzEq.symm
        rw [this, φ.apply_symm_apply]
      change (φ ⟨γ (pI j t), _⟩ : ℂ) ∈ W_ℂ
      rw [hEq]; exact hzW
    · intro j₁ j₂ hne
      rw [disjoint_left]; rintro _ ⟨t₁, rfl⟩ ⟨t₂, hEq⟩
      have h1 : pI j₁ t₁ = pI j₂ t₂ :=
        hγ_inj (congrArg Subtype.val (φ.injective (Subtype.ext hEq.symm)))
      exact disjoint_left.mp (hIcc_disj hne) (hpI_mem j₁ t₁) (h1 ▸ hpI_mem j₂ t₂)
    · rintro j _ ⟨z, ⟨t, ht⟩, rfl⟩
      have hEq : ψ z = γ (pI j t) := by
        have hz : z = φ ⟨γ (pI j t), hW_sub_V (hparam_W j t)⟩ := Subtype.ext ht.symm
        rw [hz]; exact congrArg Subtype.val (φ.symm_apply_apply _)
      rw [hEq]
      exact ⟨mem_range_self _, fun hv ↦ disjoint_left.mp hW_S_avoid_V (hparam_W j t) hv⟩
    · intro z hzK ⟨t, ht⟩
      have htK : t ∈ γ ⁻¹' K_S := ⟨z, hzK, ht.symm⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hpre_K htK)
      refine ⟨j, ?_⟩
      rw [hα_range j]
      refine ⟨t, hj, ht ▸ (φ.symm z).2, ?_⟩
      have : (⟨γ t, ht ▸ (φ.symm z).2⟩ : V) = φ.symm z := Subtype.ext ht
      rw [this, φ.apply_symm_apply]
  -- Collect all subarcs across all edges `e ∈ P.graph.edges` into `Fin M`.
  choose en esrc edst eα heα_inj heα_W heα_disj heα_sub heα_cov using hedge_cover
  let idxType := Σ e : P.graph.edges, Fin (en e.1 e.2)
  let eqIdx : Fin (Fintype.card idxType) ≃ idxType := (Fintype.equivFin idxType).symm
  let M : ℕ := Fintype.card idxType
  let src : Fin M → ℂ := fun i ↦ esrc (eqIdx i).1.1 (eqIdx i).1.2 (eqIdx i).2
  let dst : Fin M → ℂ := fun i ↦ edst (eqIdx i).1.1 (eqIdx i).1.2 (eqIdx i).2
  let α : ∀ i : Fin M, Path (src i) (dst i) := fun i ↦ eα (eqIdx i).1.1 (eqIdx i).1.2 (eqIdx i).2
  let parentEdge : Fin M → Set S := fun i ↦ (eqIdx i).1.1
  have hα_inj : ∀ i, Injective (α i) := fun i ↦ heα_inj (eqIdx i).1.1 (eqIdx i).1.2 (eqIdx i).2
  have hα_W : ∀ i, range (α i) ⊆ W_ℂ := fun i ↦ heα_W (eqIdx i).1.1 (eqIdx i).1.2 (eqIdx i).2
  have hα_ne0 : ∀ i, (0 : ℂ) ∉ range (α i) := fun i h0 ↦
    (hW_ann (hα_W i h0)).2 (mem_closedBall_self zero_le_one)
  have hα_sub_edge : ∀ i,
      ψ '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ range (α i)} ⊆
        parentEdge i \ (P.graph.verts : Set S) := fun i ↦
    heα_sub (eqIdx i).1.1 (eqIdx i).1.2 (eqIdx i).2
  have hα_disj : Pairwise fun i j ↦ Disjoint (range (α i)) (range (α j)) := by
    intro i j hij
    by_cases hE : (eqIdx i).1 = (eqIdx j).1
    · rcases hi : eqIdx i with ⟨⟨e₁, he₁⟩, k₁⟩
      rcases hj : eqIdx j with ⟨⟨e₂, he₂⟩, k₂⟩
      rw [hi, hj] at hE
      have he_eq : e₁ = e₂ := congrArg Subtype.val hE
      subst he_eq
      have hk_ne : k₁ ≠ k₂ := fun h2 ↦ hij (eqIdx.injective (by rw [hi, hj, h2]))
      change Disjoint (range (eα (eqIdx i).1.1 (eqIdx i).1.2 (eqIdx i).2))
        (range (eα (eqIdx j).1.1 (eqIdx j).1.2 (eqIdx j).2))
      rw [hi, hj]
      exact heα_disj e₁ he₁ hk_ne
    · rw [disjoint_left]; intro w hwi hwj
      have hw3 : w ∈ ball (0 : ℂ) 3 := hW_ball3 (hα_W i hwi)
      have hmi := hα_sub_edge i ⟨⟨w, hw3⟩, hwi, rfl⟩
      have hmj := hα_sub_edge j ⟨⟨w, hw3⟩, hwj, rfl⟩
      have hne_e : parentEdge i ≠ parentEdge j := fun h ↦ hE (Subtype.ext h)
      have hv := P.graph.edge_disj _ (eqIdx i).1.2 _ (eqIdx j).1.2 hne_e ⟨hmi.1, hmj.1⟩
      exact hmi.2 hv
  -- Step 3: Shortcut `sphere (0 : ℂ) r` against all `M` disjoint arcs `α_i`.
  have hsph := TauCeti.isJordanCurve_sphere (c := (0 : ℂ)) (r := r) (by linarith)
  have h0_in : (0 : ℂ) ∈ TauCeti.jordanInside (sphere (0 : ℂ) r) := by
    rw [TauCeti.mem_jordanInside_iff, TauCeti.filledHull_sphere 0 (by linarith)]
    exact ⟨mem_closedBall_self (by linarith), fun h ↦ by
      have := mem_sphere_zero_iff_norm.mp h; simp at this; linarith⟩
  obtain ⟨J_ℂ, hJ, hJ_sub, h0_inJ, hJ_pre⟩ :=
    exists_jordanCurve_shortcut_arcs hsph h0_in src dst α hα_inj hα_ne0 hα_disj
  have hJ_W : J_ℂ ⊆ W_ℂ := by
    intro z hz
    rcases hJ_sub hz with hsp | hαm
    · rw [mem_sphere_zero_iff_norm] at hsp
      exact ⟨mem_ball_zero_iff.mpr (by linarith),
        fun h ↦ by linarith [mem_closedBall_zero_iff.mp h]⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hαm; exact hα_W i hi
  have hJ_ann : J_ℂ ⊆ ball (0 : ℂ) 2 \ closedBall (0 : ℂ) 1 := hJ_W.trans hW_ann
  have hcb1_in : closedBall (0 : ℂ) 1 ⊆ TauCeti.jordanInside J_ℂ := by
    have hdisj : Disjoint (closedBall (0 : ℂ) 1) J_ℂ :=
      disjoint_left.mpr fun z hz1 hzJ ↦ (hJ_ann hzJ).2 hz1
    have hcov : closedBall (0 : ℂ) 1 ⊆ TauCeti.jordanInside J_ℂ ∪ TauCeti.jordanOutside J_ℂ := by
      intro z hz
      by_cases hf : z ∈ TauCeti.filledHull J_ℂ
      · exact Or.inl (TauCeti.mem_jordanInside_iff.mpr ⟨hf, disjoint_left.mp hdisj hz⟩)
      · exact Or.inr (TauCeti.mem_jordanOutside_iff.mpr hf)
    by_contra hnot
    obtain ⟨z, hz1, hzn⟩ := not_subset.mp hnot
    have hzout : z ∈ TauCeti.jordanOutside J_ℂ := (hcov hz1).resolve_left hzn
    obtain ⟨w, -, hw1, hw2⟩ := (convex_closedBall (0 : ℂ) 1).isPreconnected
      (TauCeti.jordanInside J_ℂ) (TauCeti.jordanOutside J_ℂ)
      hJ.isOpen_jordanInside hJ.isOpen_jordanOutside hcov
      ⟨0, mem_closedBall_self zero_le_one, h0_inJ⟩ ⟨z, hz1, hzout⟩
    exact (TauCeti.mem_jordanOutside_iff.mp hw2) (TauCeti.jordanInside_subset_filledHull J_ℂ hw1)
  have hfill_ball2 : TauCeti.filledHull J_ℂ ⊆ ball (0 : ℂ) 2 := by
    have hJ_cb : J_ℂ ⊆ closedBall (0 : ℂ) r₂ := fun z hz ↦ ball_subset_closedBall (hJ_W hz).1
    have hsph2 := TauCeti.isJordanCurve_sphere (c := (0 : ℂ)) (r := r₂) (by linarith)
    have hcb_eq : (closedBall (0 : ℂ) r₂)ᶜ = TauCeti.jordanOutside (sphere (0 : ℂ) r₂) := by
      rw [← TauCeti.filledHull_sphere 0 (by linarith)]
      ext z; exact TauCeti.mem_jordanOutside_iff.symm
    have hcb_self : TauCeti.filledHull (closedBall (0 : ℂ) r₂) = closedBall (0 : ℂ) r₂ :=
      TauCeti.filledHull_eq_self (hcb_eq ▸ hsph2.isConnected_jordanOutside.isPreconnected)
        (hcb_eq ▸ hsph2.not_isBounded_jordanOutside)
    exact (hcb_self ▸ TauCeti.filledHull_mono hJ_cb).trans (closedBall_subset_ball hr₂_lt)
  have hJ_ball3 : J_ℂ ⊆ ball (0 : ℂ) 3 := hJ_W.trans hW_ball3
  let J_S : Set S := ψ '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ J_ℂ}
  have hJ_inter_loc : J_S ∩ P.graph.locus =
      ⋃ i : Fin M, ψ '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ J_ℂ ∩ range (α i)} := by
    ext x; simp only [mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨⟨z, hzJ, rfl⟩, hxloc⟩
      rcases hJ_sub hzJ with hsp | hαm
      · rw [P.graph.locus_def] at hxloc
        obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hxloc
        have hzK : (z : ℂ) ∈ K_ℂ := by
          rw [mem_sphere_zero_iff_norm] at hsp
          exact ⟨mem_closedBall_zero_iff.mpr (by linarith),
            fun h ↦ by linarith [mem_ball_zero_iff.mp h]⟩
        obtain ⟨j, hj⟩ := heα_cov e he z hzK hxe
        let idx : Fin M := eqIdx.symm ⟨⟨e, he⟩, j⟩
        have hEqIdx : eqIdx idx = ⟨⟨e, he⟩, j⟩ := eqIdx.apply_symm_apply _
        refine ⟨idx, z, ⟨hzJ, ?_⟩, rfl⟩
        change (z : ℂ) ∈ range (eα (eqIdx idx).1.1 (eqIdx idx).1.2 (eqIdx idx).2)
        rw [hEqIdx]; exact hj
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hαm
        exact ⟨i, z, ⟨hzJ, hi⟩, rfl⟩
    · rintro ⟨i, z, ⟨hzJ, hzα⟩, rfl⟩
      refine ⟨⟨z, hzJ, rfl⟩, ?_⟩
      have hme := (hα_sub_edge i ⟨z, hzα, rfl⟩).1
      exact P.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨parentEdge i, (eqIdx i).1.2, hme⟩
  have hJS_not_sub : ¬ J_S ⊆ P.graph.locus := by
    intro hsub
    obtain ⟨eJ⟩ := TauCeti.isJordanCurve_iff.mp hJ
    let g : Circle → J_S := fun c ↦
      ⟨ψ ⟨(eJ.symm c : ℂ), hJ_ball3 (eJ.symm c).2⟩,
        ⟨⟨(eJ.symm c : ℂ), hJ_ball3 (eJ.symm c).2⟩, (eJ.symm c).2, rfl⟩⟩
    have hg_cont : Continuous g := Continuous.subtype_mk
      (hψ_cont.comp (Continuous.subtype_mk (continuous_subtype_val.comp eJ.symm.continuous) _)) _
    have hJS_conn : IsConnected J_S := by
      have h := isConnected_univ.image (fun c : Circle ↦ (g c : S))
        (continuous_subtype_val.comp hg_cont).continuousOn
      have hEq : (fun c : Circle ↦ (g c : S)) '' univ = J_S := by
        ext x; constructor
        · rintro ⟨c, -, rfl⟩; exact (g c).2
        · rintro ⟨z, hzJ, rfl⟩
          refine ⟨eJ ⟨z.1, hzJ⟩, mem_univ _, ?_⟩
          change ψ ⟨(eJ.symm (eJ ⟨z.1, hzJ⟩) : ℂ), _⟩ = ψ z
          congr 1; apply Subtype.ext
          exact congrArg (Subtype.val : J_ℂ → ℂ) (eJ.symm_apply_apply _)
      rwa [hEq] at h
    have hcov : J_S ⊆ ⋃ i : Fin M, ψ '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ J_ℂ ∩ range (α i)} := by
      rw [← hJ_inter_loc]; exact fun x hx ↦ ⟨hx, hsub hx⟩
    obtain ⟨x₀, hx₀⟩ := hJS_conn.nonempty
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hcov hx₀)
    let F : Fin M → Set S := fun i ↦ ψ '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ J_ℂ ∩ range (α i)}
    have hF_cl : ∀ i, IsClosed (F i) := fun i ↦ by
      have hcomp_ℂ : IsCompact (J_ℂ ∩ range (α i)) :=
        hJ.isCompact.inter_right (isCompact_range (α i).continuous).isClosed
      have himg : (Subtype.val : ball (0 : ℂ) 3 → ℂ) ''
          {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ J_ℂ ∩ range (α i)} = J_ℂ ∩ range (α i) := by
        ext w; constructor
        · rintro ⟨z, hz, rfl⟩; exact hz
        · intro hw; exact ⟨⟨w, hJ_ball3 hw.1⟩, hw, rfl⟩
      exact ((Topology.IsInducing.subtypeVal.isCompact_iff.mpr
        (by rw [himg]; exact hcomp_ℂ)).image hψ_cont).isClosed
    have hF_disj : Pairwise fun i j ↦ Disjoint (F i) (F j) := fun i j hij ↦ by
      dsimp only; rw [disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
      have : (z₁ : ℂ) = (z₂ : ℂ) := congrArg Subtype.val (hψ_inj hEq.symm)
      exact disjoint_left.mp (hα_disj hij) hz₁.2 (this ▸ hz₂.2)
    have hsub_i₀ : J_S ⊆ F i₀ := by
      let U₂ : Set S := ⋃ i ∈ (Finset.univ : Finset (Fin M)).erase i₀, F i
      have hU₂_cl : IsClosed U₂ :=
        (Finset.finite_toSet _).isClosed_biUnion fun i _ ↦ hF_cl i
      have hdisj : Disjoint (F i₀) U₂ := by
        rw [disjoint_left]; intro x hx1 hx2
        obtain ⟨i, hi_er, hxi⟩ := mem_iUnion₂.mp hx2
        exact disjoint_left.mp (hF_disj (Finset.mem_erase.mp hi_er).1) hxi hx1
      have hcov2 : J_S ⊆ F i₀ ∪ U₂ := fun x hx ↦ by
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
        by_cases hEq : i = i₀
        · exact Or.inl (hEq ▸ hi)
        · exact Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_erase.mpr ⟨hEq, Finset.mem_univ _⟩, hi⟩)
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp hJS_conn.isPreconnected
          (F i₀) U₂ (hF_cl i₀) hU₂_cl hcov2 (by
            rw [Set.eq_empty_iff_forall_notMem]
            intro x hx; exact disjoint_left.mp hdisj hx.2.1 hx.2.2) with h1 | h2
      · exact h1
      · exact (disjoint_left.mp hdisj hi₀ (h2 hx₀)).elim
    have hsub_e : J_S ⊆ parentEdge i₀ := by
      have h1 : F i₀ ⊆ ψ '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ range (α i₀)} :=
        image_mono fun _ h ↦ h.2
      exact hsub_i₀.trans (h1.trans ((hα_sub_edge i₀).trans sdiff_subset))
    obtain ⟨_, _, _, _, _, γ, hγ_inj, hγ_r, _⟩ := P.graph.edge_arc _ (eqIdx i₀).1.2
    exact not_jordan_subset_range_path φ hJ hJ_ball3 hγ_inj (hγ_r ▸ hsub_e)
  exact ⟨J_ℂ, M, src, dst, α, parentEdge, hJ, hcb1_in, hfill_ball2, hJ_ball3, hα_inj,
    fun i ↦ (hα_W i).trans hW_ball3, hα_disj, fun i ↦ (eqIdx i).1.2, hα_sub_edge, hJ_pre,
    hJ_inter_loc, hJS_not_sub⟩

end Homeomorph.MappingClassGroup
