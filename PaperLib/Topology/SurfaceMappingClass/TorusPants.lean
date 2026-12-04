module

public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Basic
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Examples
public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.PantsGraph

import PaperLib.Topology.JordanCurve.Enclosure
import PaperLib.Topology.SurfaceMappingClass.AnnulusTheorem
import PaperLib.Topology.SurfaceMappingClass.BigonElimination
import PaperLib.Topology.SurfaceMappingClass.TorusBigon
import Mathlib.Topology.Compactness.Compact

/-!
# Classification of Essential Curves and Pants-Graph Connectivity on the Two-Torus

Under standard Lean axioms, classification of essential simple closed curves on `Circle × Circle`
up to ambient
isotopy, maximality of singletons among disjoint curve systems on `Circle × Circle`, and
unconditional connectivity of the Hatcher--Thurston pants graph `pantsGraph (Circle × Circle)`.

## Main declarations

- `TopologicalSpace.exists_primitiveSlope_ambientIsotopic_torusLinearCurve`
- `TopologicalSpace.surjective_torusLinearCurveClass`
- `TopologicalSpace.card_le_one_of_isDisjointCurveSystem_torus`
- `TopologicalSpace.connected_pantsGraph_torus_pure`
-/

public section

noncomputable section

open Complex Metric Real Set TauCeti Topology
open scoped unitInterval

namespace TopologicalSpace

/-! ### Section 1: Innermost Bottom Return Arc Selection -/

section InnermostReturnArc

/-- Single descent step for `exists_innermost_bottom_return_arc`: if a bottom-return bigon
`α ∪ β` meets `S_lift` in its interior, extract a strictly narrower sub-bigon `α' ∪ β'`
with `a < a' < b' < b` and `0 ∉ jordanInside (α' ∪ β')`. -/
private lemma descend_bottom_bigon {C : Set (Circle × Circle)} {θ₁ η a b c d : ℝ}
    {k_max m : ℤ} {F : Set Circle} (e : Circle ≃ₜ C) (ψ : C(Circle, ℝ))
    (hψ : ∀ u, Circle.exp (ψ u) = (e u).1.2)
    (hF_fin : F.Finite) (hη : 0 < η) (hη_lt : η < π / 2)
    (hcol : C ∩ ((Set.univ : Set Circle) ×ˢ (Circle.exp '' Icc (θ₁ - η) (θ₁ + η))) =
      F ×ˢ (Circle.exp '' Icc (θ₁ - η) (θ₁ + η)))
    (hlift_zero : ∀ m' : ℤ, (0 : ℂ) ∈
      jordanInside (Set.range fun v : Circle ↦ expCyl ((e v).1.1, ψ v - m' * (2 * π))))
    (hab : a < b) (hba : b < a + 2 * π) (hcd : c < d) (hdc : d < c + 2 * π)
    (hint : ∀ θ ∈ Ioo c d,
      Real.exp (θ₁ + k_max * (2 * π)) <
        ‖expCyl ((e (Circle.exp θ)).1.1, ψ (Circle.exp θ) - m * (2 * π))‖ ∧
      ‖expCyl ((e (Circle.exp θ)).1.1, ψ (Circle.exp θ) - m * (2 * π))‖ <
        Real.exp (θ₁ + k_max * (2 * π) + 2 * π - η / 2))
    (hend :
      (expCyl ((e (Circle.exp c)).1.1, ψ (Circle.exp c) - m * (2 * π)) =
          Real.exp (θ₁ + k_max * (2 * π)) • (Circle.exp a : ℂ) ∧
        expCyl ((e (Circle.exp d)).1.1, ψ (Circle.exp d) - m * (2 * π)) =
          Real.exp (θ₁ + k_max * (2 * π)) • (Circle.exp b : ℂ)) ∨
      (expCyl ((e (Circle.exp c)).1.1, ψ (Circle.exp c) - m * (2 * π)) =
          Real.exp (θ₁ + k_max * (2 * π)) • (Circle.exp b : ℂ) ∧
        expCyl ((e (Circle.exp d)).1.1, ψ (Circle.exp d) - m * (2 * π)) =
          Real.exp (θ₁ + k_max * (2 * π)) • (Circle.exp a : ℂ)))
    (h0not : (0 : ℂ) ∉ jordanInside
      ((fun v : Circle ↦ expCyl ((e v).1.1, ψ v - m * (2 * π))) '' (Circle.exp '' Icc c d) ∪
        (fun θ : ℝ ↦
          Real.exp (θ₁ + k_max * (2 * π)) • (Circle.exp θ : ℂ)) '' Icc a b))
    {w : ℂ}
    (hwS : w ∈ openAnnulus (Real.exp (θ₁ + k_max * (2 * π) - η / 2))
      (Real.exp (θ₁ + k_max * (2 * π) + 2 * π - η / 2)) ∩ torusPlaneCover ⁻¹' C)
    (hw_in : w ∈ jordanInside
      ((fun v : Circle ↦ expCyl ((e v).1.1, ψ v - m * (2 * π))) '' (Circle.exp '' Icc c d) ∪
        (fun θ : ℝ ↦
          Real.exp (θ₁ + k_max * (2 * π)) • (Circle.exp θ : ℂ)) '' Icc a b)) :
    let y := θ₁ + k_max * (2 * π)
    let r₀ := Real.exp y
    let r_hi := Real.exp (y + 2 * π - η / 2)
    let liftC (m' : ℤ) (v : Circle) : ℂ := expCyl ((e v).1.1, ψ v - m' * (2 * π))
    ∃ a' b' c' d' m',
      a < a' ∧ a' < b' ∧ b' < b ∧ c' < d' ∧ d' < c' + 2 * π ∧
      (∀ θ ∈ Ioo c' d',
        r₀ < ‖liftC m' (Circle.exp θ)‖ ∧ ‖liftC m' (Circle.exp θ)‖ < r_hi) ∧
      ((liftC m' (Circle.exp c') = r₀ • (Circle.exp a' : ℂ) ∧
          liftC m' (Circle.exp d') = r₀ • (Circle.exp b' : ℂ)) ∨
        (liftC m' (Circle.exp c') = r₀ • (Circle.exp b' : ℂ) ∧
          liftC m' (Circle.exp d') = r₀ • (Circle.exp a' : ℂ))) ∧
      (0 : ℂ) ∉ jordanInside (liftC m' '' (Circle.exp '' Icc c' d') ∪
        (fun θ : ℝ ↦ r₀ • (Circle.exp θ : ℂ)) '' Icc a' b') := by
  let y : ℝ := θ₁ + k_max * (2 * π)
  let r₀ : ℝ := Real.exp y
  let r_lo : ℝ := Real.exp (y - η / 2)
  let r_hi : ℝ := Real.exp (y + 2 * π - η / 2)
  let U_strip : Set ℂ := openAnnulus r_lo r_hi
  let β : Set ℂ := (fun θ : ℝ ↦ r₀ • (Circle.exp θ : ℂ)) '' Icc a b
  let liftC (m' : ℤ) (v : Circle) : ℂ := expCyl ((e v).1.1, ψ v - m' * (2 * π))
  have hpi : 0 < 2 * π := by positivity
  have hr₀_pos : 0 < r₀ := Real.exp_pos y
  have hr₀_hi : r₀ < r_hi := Real.exp_lt_exp.mpr (by linarith [Real.pi_pos])
  have hEmb : IsOpenEmbedding (U_strip.domRestrict torusPlaneCover) := by
    have hEq : U_strip =
        openAnnulus (Real.exp (y - η / 2)) (Real.exp ((y - η / 2) + 2 * π)) := by
      dsimp [U_strip, r_lo, r_hi]; congr 2; ring
    rw [hEq]; exact isOpenEmbedding_torusPlaneCover_openAnnulus (y - η / 2)
  have hU_inj : Set.InjOn torusPlaneCover U_strip := fun z₁ h₁ z₂ h₂ heq ↦
    congrArg Subtype.val (hEmb.injective
      (show U_strip.domRestrict torusPlaneCover ⟨z₁, h₁⟩ =
        U_strip.domRestrict torusPlaneCover ⟨z₂, h₂⟩ from heq))
  have hlift_cont (m' : ℤ) : Continuous (liftC m') :=
    continuous_expCyl.comp
      ((continuous_fst.comp (continuous_subtype_val.comp e.continuous)).prodMk
        (ψ.continuous.sub continuous_const))
  have hlift_cov (m' : ℤ) (v : Circle) : torusPlaneCover (liftC m' v) = (e v).1 := by
    dsimp [liftC]; rw [torusPlaneCover_expCyl, torusCover_def]
    refine Prod.ext rfl ?_
    rw [show ψ v - (m' : ℝ) * (2 * π) = ψ v + ((-m' : ℤ) : ℝ) * (2 * π) by
          push_cast; ring,
      Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hψ v]
  have hlift_inj (m' : ℤ) : Function.Injective (liftC m') := fun v₁ v₂ h ↦
    e.injective (Subtype.ext (by rw [← hlift_cov m' v₁, ← hlift_cov m' v₂, h]))
  have hend_l : (liftC m (Circle.exp c) = r₀ • (Circle.exp a : ℂ) ∧
        liftC m (Circle.exp d) = r₀ • (Circle.exp b : ℂ)) ∨
      (liftC m (Circle.exp c) = r₀ • (Circle.exp b : ℂ) ∧
        liftC m (Circle.exp d) = r₀ • (Circle.exp a : ℂ)) := hend
  have hc_ψ : ψ (Circle.exp c) = θ₁ + ((k_max + m : ℤ) : ℝ) * (2 * π) := by
    have hn : ‖liftC m (Circle.exp c)‖ = r₀ := by
      rcases hend_l with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rw [h1, norm_smul, Real.norm_of_nonneg hr₀_pos.le, Circle.norm_coe, mul_one]
    dsimp [liftC, r₀, y] at hn; rw [norm_expCyl] at hn
    have hlog := Real.exp_injective hn; push_cast; linarith
  have hd_ψ : ψ (Circle.exp d) = θ₁ + ((k_max + m : ℤ) : ℝ) * (2 * π) := by
    have hn : ‖liftC m (Circle.exp d)‖ = r₀ := by
      rcases hend_l with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
        rw [h2, norm_smul, Real.norm_of_nonneg hr₀_pos.le, Circle.norm_coe, mul_one]
    dsimp [liftC, r₀, y] at hn; rw [norm_expCyl] at hn
    have hlog := Real.exp_injective hn; push_cast; linarith
  obtain ⟨γ_α, -, hγ_inj, hγ_rng, hγ_int⟩ :=
    exists_liftC_arc_path (hlift_cont m) (hlift_inj m) hcd hdc hint
  obtain ⟨-, hJ, hfill, hin, -⟩ :=
    bigon_props_of_not_mem_jordanInside hr₀_pos hr₀_hi hab hba hend_l γ_α hγ_inj hγ_int
      (by rwa [hγ_rng])
  have hw_in₁ : w ∈ jordanInside (Set.range γ_α ∪ β) := by rwa [hγ_rng]
  have hw_ann : w ∈ openAnnulus r₀ r_hi := hin hw_in₁
  have hw_ne0 : w ≠ 0 := norm_pos_iff.mp (hr₀_pos.trans (mem_openAnnulus_iff.mp hw_ann).1)
  let vw : Circle := e.symm ⟨torusPlaneCover w, hwS.2⟩
  have hvw_cov : (e vw).1 = torusPlaneCover w :=
    congrArg Subtype.val (e.apply_symm_apply ⟨torusPlaneCover w, hwS.2⟩)
  have hvw_exp : Circle.exp (ψ vw) = Circle.exp (Real.log ‖w‖) := by
    rw [hψ vw, hvw_cov, torusPlaneCover_of_ne_zero hw_ne0]
  obtain ⟨m', hm'⟩ := Circle.exp_eq_exp.mp hvw_exp
  have hlift_vw : liftC m' vw = w := by
    apply hU_inj
    · change expCyl ((e vw).1.1, ψ vw - m' * (2 * π)) ∈ U_strip
      rw [mem_openAnnulus_iff, norm_expCyl]
      have hlog : ψ vw - m' * (2 * π) = Real.log ‖w‖ := by linarith
      rw [hlog, Real.exp_log (norm_pos_iff.mpr hw_ne0)]
      exact mem_openAnnulus_iff.mp hwS.1
    · exact hwS.1
    · rw [hlift_cov m' vw, hvw_cov]
  let V : Set Circle := liftC m' ⁻¹' jordanInside (Set.range γ_α ∪ β)
  have hV_open : IsOpen V := hJ.isOpen_jordanInside.preimage (hlift_cont m')
  have hvw_V : vw ∈ V := show liftC m' vw ∈ jordanInside (Set.range γ_α ∪ β) by
    rw [hlift_vw]; exact hw_in₁
  have hV_ne_univ : ∃ v_out : Circle, v_out ∉ V := by
    by_contra hall; push Not at hall
    have hsub : Set.range (liftC m') ⊆ jordanInside (Set.range γ_α ∪ β) := by
      rintro _ ⟨v, rfl⟩; exact hall v
    have hJ_m' : IsJordanCurve (Set.range (liftC m')) := by
      let f : Circle → Set.range (liftC m') := fun u ↦ ⟨liftC m' u, ⟨u, rfl⟩⟩
      have hf_bij : Function.Bijective f :=
        ⟨fun _ _ h ↦ hlift_inj m' (congrArg Subtype.val h),
          fun ⟨_, u, rfl⟩ ↦ ⟨u, rfl⟩⟩
      exact isJordanCurve_iff.mpr
        ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)
          ((hlift_cont m').subtype_mk _)).symm⟩
    have hEnc : JordanStrictlyEncloses (Set.range (liftC m')) (Set.range γ_α ∪ β) :=
      jordanStrictlyEncloses_iff.mpr hsub
    exact h0not (hγ_rng ▸ hEnc.filledHull_subset_jordanInside hJ_m' hJ
      (jordanInside_subset_filledHull _ (hlift_zero m')))
  obtain ⟨v_out, hv_out⟩ := hV_ne_univ
  obtain ⟨c', d', hc'd', hd'c', -, hI'_sub, hc'_out, hd'_out⟩ :=
    exists_openArc_component_circle hV_open hvw_V hv_out
  have hend_in_β : ∀ θ₀ : ℝ, Circle.exp θ₀ ∉ V → θ₀ ∈ closure (Ioo c' d') →
      liftC m' (Circle.exp θ₀) ∈ β \ {liftC m (Circle.exp c), liftC m (Circle.exp d)} := by
    intro θ₀ hθ₀_out hθ₀_cl
    have hcl_in : liftC m' (Circle.exp θ₀) ∈ filledHull (Set.range γ_α ∪ β) := by
      rw [← hJ.closure_jordanInside]
      have h1 : (liftC m' ∘ Circle.exp) θ₀ ∈
          closure ((liftC m' ∘ Circle.exp) '' Ioo c' d') :=
        mem_closure_image ((hlift_cont m').comp Circle.exp.continuous).continuousAt hθ₀_cl
      exact closure_mono (by rintro _ ⟨t, ht, rfl⟩; exact hI'_sub ⟨t, ht, rfl⟩) h1
    have hfr : liftC m' (Circle.exp θ₀) ∈ Set.range γ_α ∪ β := by
      by_contra hnot; exact hθ₀_out (mem_jordanInside_iff.mpr ⟨hcl_in, hnot⟩)
    have hnot_α : liftC m' (Circle.exp θ₀) ∉ Set.range γ_α := by
      intro hα_mem
      rw [hγ_rng] at hα_mem
      obtain ⟨_, ⟨φ, hφ_Icc, rfl⟩, heq⟩ := hα_mem
      have he_eq : Circle.exp φ = Circle.exp θ₀ :=
        e.injective (Subtype.ext (by rw [← hlift_cov m, ← hlift_cov m', heq]))
      have hm_eq : m = m' := by
        have h1 := congrArg norm heq; dsimp [liftC] at h1
        rw [norm_expCyl, norm_expCyl] at h1
        have h2 := Real.exp_injective h1; rw [he_eq] at h2
        exact_mod_cast mul_right_cancel₀ hpi.ne' (show ((m : ℤ) : ℝ) * (2 * π) =
          ((m' : ℤ) : ℝ) * (2 * π) by linarith)
      subst hm_eq
      by_cases hφ_oo : φ ∈ Ioo c d
      · have hO_open : IsOpen (Circle.exp '' Ioo c d) :=
          Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap _ isOpen_Ioo
        have hdisj_O : Disjoint (Circle.exp '' Ioo c d) V := by
          rw [Set.disjoint_left]; rintro _ ⟨t, ht, rfl⟩ hvV
          have hmem_α : liftC m (Circle.exp t) ∈ Set.range γ_α :=
            hγ_rng ▸ ⟨Circle.exp t, ⟨t, Ioo_subset_Icc_self ht, rfl⟩, rfl⟩
          exact Set.disjoint_left.mp (disjoint_jordanInside_self _) hvV (Or.inl hmem_α)
        have hclV : Circle.exp θ₀ ∈ closure V :=
          closure_mono hI'_sub (mem_closure_image Circle.exp.continuous.continuousAt hθ₀_cl)
        obtain ⟨v, hvO, hvV⟩ :=
          mem_closure_iff.mp hclV _ hO_open (he_eq ▸ ⟨φ, hφ_oo, rfl⟩)
        exact Set.disjoint_left.mp hdisj_O hvO hvV
      · have hψφ : ψ (Circle.exp φ) = θ₁ + ((k_max + m : ℤ) : ℝ) * (2 * π) := by
          rcases eq_or_lt_of_le hφ_Icc.1 with rfl | h1
          · exact hc_ψ
          · rcases eq_or_lt_of_le hφ_Icc.2 with rfl | h2
            · exact hd_ψ
            · exact (hφ_oo ⟨h1, h2⟩).elim
        obtain ⟨-, O, τ, hO_open, hφ_O, hτ_cont, hτ_eq, hO_eq⟩ :=
          collar_nhd_vertical e ψ hψ hF_fin hcol (k := k_max + m)
            (s₀ := θ₁) ⟨by linarith, by linarith⟩ hψφ
        have hcl_cd : Circle.exp φ ∈ closure (Circle.exp '' Ioo c d) := by
          refine mem_closure_image Circle.exp.continuous.continuousAt ?_
          rw [closure_Ioo hcd.ne]; exact hφ_Icc
        obtain ⟨v₁, hv₁O, hv₁cd⟩ := mem_closure_iff.mp hcl_cd O hO_open hφ_O
        obtain ⟨s₁, hs₁_oo, rfl⟩ := hO_eq ▸ hv₁O
        have hs₁_gt : θ₁ < s₁ := by
          obtain ⟨t₁, ht₁, ht₁eq⟩ := hv₁cd
          have h1 := (hint t₁ ht₁).1; rw [ht₁eq] at h1
          rw [norm_expCyl, (hτ_eq s₁ (Ioo_subset_Icc_self hs₁_oo)).2] at h1
          have h2 := Real.exp_lt_exp.mp h1; push_cast at h2; linarith
        have hO_upper : τ '' Ioo θ₁ (θ₁ + η) ⊆ Circle.exp '' Ioo c d :=
          collar_arc_subset_openArc (isConnected_Ioo (by linarith))
            (hτ_cont.mono fun s hs ↦ ⟨by linarith [hs.1], hs.2.le⟩)
            (fun s hs ↦ by
              rw [(hτ_eq s ⟨by linarith [hs.1], hs.2.le⟩).2]; linarith [hs.1])
            hc_ψ hd_ψ ⟨hs₁_gt, hs₁_oo.2⟩ hv₁cd
        have hdisj_O : Disjoint O V := by
          rw [Set.disjoint_left]; intro v hvO hvV
          obtain ⟨s, hs_oo, rfl⟩ := hO_eq ▸ hvO
          rcases le_or_gt s θ₁ with hle | hgt
          · have h1 := (mem_openAnnulus_iff.mp (hin hvV)).1
            dsimp [liftC, r₀, y] at h1
            rw [norm_expCyl, (hτ_eq s (Ioo_subset_Icc_self hs_oo)).2] at h1
            have h2 := Real.exp_lt_exp.mp h1; push_cast at h2; linarith
          · have hmem_α : liftC m (τ s) ∈ Set.range γ_α :=
              hγ_rng ▸ ⟨τ s, Set.image_mono Ioo_subset_Icc_self
                (hO_upper ⟨s, ⟨hgt, hs_oo.2⟩, rfl⟩), rfl⟩
            exact Set.disjoint_left.mp (disjoint_jordanInside_self _) hvV (Or.inl hmem_α)
        have hclV : Circle.exp θ₀ ∈ closure V :=
          closure_mono hI'_sub (mem_closure_image Circle.exp.continuous.continuousAt hθ₀_cl)
        obtain ⟨v, hvO, hvV⟩ := mem_closure_iff.mp hclV O hO_open (he_eq ▸ hφ_O)
        exact Set.disjoint_left.mp hdisj_O hvO hvV
    refine ⟨hfr.resolve_left hnot_α, fun hpair ↦ hnot_α ?_⟩
    rcases mem_insert_iff.mp hpair with h1 | h2
    · rw [h1]; exact ⟨0, γ_α.source⟩
    · rw [mem_singleton_iff.mp h2]; exact ⟨1, γ_α.target⟩
  have hc'_β := hend_in_β c' hc'_out (by rw [closure_Ioo hc'd'.ne]; exact ⟨le_rfl, hc'd'.le⟩)
  have hd'_β := hend_in_β d' hd'_out (by rw [closure_Ioo hc'd'.ne]; exact ⟨hc'd'.le, le_rfl⟩)
  have hc'_norm : ‖liftC m' (Circle.exp c')‖ = r₀ := by
    obtain ⟨θ, -, hθeq⟩ := hc'_β.1
    rw [← hθeq, norm_smul, Real.norm_of_nonneg hr₀_pos.le, Circle.norm_coe, mul_one]
  have hd'_strict : d' < c' + 2 * π := by
    refine lt_of_le_of_ne hd'c' fun heq ↦ ?_
    have hψc' : ψ (Circle.exp c') = θ₁ + ((k_max + m' : ℤ) : ℝ) * (2 * π) := by
      dsimp [liftC, r₀, y] at hc'_norm; rw [norm_expCyl] at hc'_norm
      have hlog := Real.exp_injective hc'_norm; push_cast; linarith
    obtain ⟨-, -, τ, -, -, -, hτ_eq, -⟩ :=
      collar_nhd_vertical e ψ hψ hF_fin hcol (k := k_max + m')
        (s₀ := θ₁) ⟨by linarith, by linarith⟩ hψc'
    have hv_low_ne : τ (θ₁ - η / 2) ≠ Circle.exp c' := fun h ↦ by
      have := congrArg ψ h
      rw [(hτ_eq (θ₁ - η / 2) ⟨by linarith, by linarith⟩).2, hψc'] at this; linarith
    have hv_low_notV : τ (θ₁ - η / 2) ∉ V := fun hvV ↦ by
      have h1 := (mem_openAnnulus_iff.mp (hin hvV)).1
      dsimp [liftC, r₀, y] at h1
      rw [norm_expCyl, (hτ_eq (θ₁ - η / 2) ⟨by linarith, by linarith⟩).2] at h1
      have h2 := Real.exp_lt_exp.mp h1; push_cast at h2; linarith
    exact hv_low_notV (hI'_sub (heq ▸ mem_exp_Ioo_of_ne hv_low_ne))
  obtain ⟨θc', hθc'_Icc, hθc'_eq⟩ := hc'_β.1
  obtain ⟨θd', hθd'_Icc, hθd'_eq⟩ := hd'_β.1
  have hθc'_oo : θc' ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hθc'_Icc.1 fun h ↦ hc'_β.2 (by
      rcases hend_l with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact mem_insert_iff.mpr (Or.inl (by rw [h1, ← hθc'_eq, h]))
      · exact mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr (by rw [h2, ← hθc'_eq, h])))),
     lt_of_le_of_ne hθc'_Icc.2 fun h ↦ hc'_β.2 (by
      rcases hend_l with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr (by rw [h2, ← hθc'_eq, h])))
      · exact mem_insert_iff.mpr (Or.inl (by rw [h1, ← hθc'_eq, h])))⟩
  have hθd'_oo : θd' ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hθd'_Icc.1 fun h ↦ hd'_β.2 (by
      rcases hend_l with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact mem_insert_iff.mpr (Or.inl (by rw [h1, ← hθd'_eq, h]))
      · exact mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr (by rw [h2, ← hθd'_eq, h])))),
     lt_of_le_of_ne hθd'_Icc.2 fun h ↦ hd'_β.2 (by
      rcases hend_l with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr (by rw [h2, ← hθd'_eq, h])))
      · exact mem_insert_iff.mpr (Or.inl (by rw [h1, ← hθd'_eq, h])))⟩
  have hθcd'_ne : θc' ≠ θd' := fun h ↦ by
    have heq : liftC m' (Circle.exp c') = liftC m' (Circle.exp d') := by
      rw [← hθc'_eq, ← hθd'_eq, h]
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp (hlift_inj m' heq)
    rcases lt_trichotomy k 0 with hlt | rfl | hgt
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    · simp at hk; linarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith
  let a' : ℝ := min θc' θd'
  let b' : ℝ := max θc' θd'
  have ha'b' : a' < b' := by
    rcases lt_or_gt_of_ne hθcd'_ne with h | h
    · simp [a', b', min_eq_left h.le, max_eq_right h.le, h]
    · simp [a', b', min_eq_right h.le, max_eq_left h.le, h]
  have ha_lt_a' : a < a' := lt_min hθc'_oo.1 hθd'_oo.1
  have hb'_lt_b : b' < b := max_lt hθc'_oo.2 hθd'_oo.2
  have hint' : ∀ θ ∈ Ioo c' d',
      r₀ < ‖liftC m' (Circle.exp θ)‖ ∧ ‖liftC m' (Circle.exp θ)‖ < r_hi :=
    fun θ hθ ↦ mem_openAnnulus_iff.mp (hin (hI'_sub ⟨θ, hθ, rfl⟩))
  have hend' :
      (liftC m' (Circle.exp c') = r₀ • (Circle.exp a' : ℂ) ∧
        liftC m' (Circle.exp d') = r₀ • (Circle.exp b' : ℂ)) ∨
      (liftC m' (Circle.exp c') = r₀ • (Circle.exp b' : ℂ) ∧
        liftC m' (Circle.exp d') = r₀ • (Circle.exp a' : ℂ)) := by
    rcases le_total θc' θd' with hle | hge
    · left; exact ⟨by dsimp [a']; rw [min_eq_left hle]; exact hθc'_eq.symm,
        by dsimp [b']; rw [max_eq_right hle]; exact hθd'_eq.symm⟩
    · right; exact ⟨by dsimp [b']; rw [max_eq_left hge]; exact hθc'_eq.symm,
        by dsimp [a']; rw [min_eq_right hge]; exact hθd'_eq.symm⟩
  let α' : Set ℂ := liftC m' '' (Circle.exp '' Icc c' d')
  let β' : Set ℂ := (fun θ : ℝ ↦ r₀ • (Circle.exp θ : ℂ)) '' Icc a' b'
  have hβ'_sub : β' ⊆ β := Set.image_mono (Icc_subset_Icc ha_lt_a'.le hb'_lt_b.le)
  have hsub_fill : α' ∪ β' ⊆ filledHull (Set.range γ_α ∪ β) := by
    rintro z (⟨_, ⟨θ, hθ, rfl⟩, rfl⟩ | hzβ')
    · by_cases h1 : θ = c'
      · rw [h1]; exact subset_filledHull (Or.inr hc'_β.1)
      · by_cases h2 : θ = d'
        · rw [h2]; exact subset_filledHull (Or.inr hd'_β.1)
        · exact jordanInside_subset_filledHull _
            (hI'_sub ⟨θ, ⟨lt_of_le_of_ne hθ.1 (Ne.symm h1),
              lt_of_le_of_ne hθ.2 h2⟩, rfl⟩)
    · exact subset_filledHull (Or.inr (hβ'_sub hzβ'))
  obtain ⟨γ_α', -, hγ_α'_inj, hγ_α'_rng, hγ_α'_int⟩ :=
    exists_liftC_arc_path (hlift_cont m') (hlift_inj m') hc'd' hd'_strict hint'
  have hJ' : IsJordanCurve (α' ∪ β') := by
    rw [show α' = Set.range γ_α' from hγ_α'_rng.symm]
    exact (isJordanCurve_bottom_bigon hr₀_pos ha'b' (by linarith) hend' γ_α' hγ_α'_inj
      hγ_α'_int).2
  have h0not' : (0 : ℂ) ∉ jordanInside (α' ∪ β') := by
    have hout_disj : Disjoint (jordanOutside (Set.range γ_α ∪ β)) (α' ∪ β') :=
      Set.disjoint_left.mpr fun z hzO hz' ↦ (mem_jordanOutside_iff.mp hzO) (hsub_fill hz')
    rcases hJ'.subset_jordanInside_or_jordanOutside
        hJ.isConnected_jordanOutside.isPreconnected hout_disj with hinO | houtO
    · exact (hJ.not_isBounded_jordanOutside (hJ'.isBounded_jordanInside.subset hinO)).elim
    · have h0_out₁ : (0 : ℂ) ∈ jordanOutside (Set.range γ_α ∪ β) :=
        mem_jordanOutside_iff.mpr fun h ↦ h0not (hγ_rng ▸ mem_jordanInside_iff.mpr
          ⟨h, fun h0m ↦ by
            have := (hfill (subset_filledHull h0m)).1; rw [norm_zero] at this; linarith⟩)
      exact fun h0in ↦ Set.disjoint_left.mp (disjoint_jordanInside_jordanOutside _)
        h0in (houtO h0_out₁)
  exact ⟨a', b', c', d', m', ha_lt_a', ha'b', hb'_lt_b, hc'd', hd'_strict,
    hint', hend', h0not'⟩

/-- **Innermost bottom return arc selection**: given `C` with nonzero horizontal degree, zero
vertical degree, and a nonempty uniform collar `HasUniformCollar C θ₁ F`, produces an integer
level `k_max`, a bottom return arc `γ_α` in `closedAnnulus r₀ r_hi`, and its zero-winding
circular arc `β` on `sphere 0 r₀` disjoint from `S_lift` on its interior and free of `F` on
`Ioo a b`. -/
private lemma exists_innermost_bottom_return_arc {C : Set (Circle × Circle)} {θ₁ η : ℝ}
    {F : Set Circle} (e : Circle ≃ₜ C)
    (hg₁ : (⟨fun u ↦ (e u).1.1,
      continuous_fst.comp (continuous_subtype_val.comp e.continuous)⟩ :
      C(Circle, Circle)).circleDegree ≠ 0)
    (hg₂ : (⟨fun u ↦ (e u).1.2,
      continuous_snd.comp (continuous_subtype_val.comp e.continuous)⟩ :
      C(Circle, Circle)).circleDegree = 0)
    (hF_fin : F.Finite) (hF_ne : F.Nonempty) (hη : 0 < η) (hη_lt : η < π / 2)
    (hcol : C ∩ ((Set.univ : Set Circle) ×ˢ (Circle.exp '' Icc (θ₁ - η) (θ₁ + η))) =
      F ×ˢ (Circle.exp '' Icc (θ₁ - η) (θ₁ + η))) :
    ∃ (k_max : ℤ) (a b c d : ℝ) (m₀ : ℤ) (ψ : C(Circle, ℝ))
      (γ_α : Path (Real.exp (θ₁ + k_max * (2 * π)) • (Circle.exp a : ℂ))
        (Real.exp (θ₁ + k_max * (2 * π)) • (Circle.exp b : ℂ))),
      let y := θ₁ + k_max * (2 * π)
      let r₀ := Real.exp y
      let r_lo := Real.exp (y - η / 2)
      let r_hi := Real.exp (y + 2 * π - η / 2)
      let U_strip := openAnnulus r_lo r_hi
      let S_lift := U_strip ∩ torusPlaneCover ⁻¹' C
      let β := (fun θ : ℝ ↦ r₀ • (Circle.exp θ : ℂ)) '' Icc a b
      let liftC : Circle → ℂ := fun v ↦ expCyl ((e v).1.1, ψ v - m₀ * (2 * π))
      (∀ v : Circle, Circle.exp (ψ v) = (e v).1.2) ∧
      a < b ∧ b < a + 2 * π ∧
      c < d ∧ d < c + 2 * π ∧
      Function.Injective γ_α ∧
      Set.range γ_α = liftC '' (Circle.exp '' Icc c d) ∧
      (∀ t : I, t ≠ 0 → t ≠ 1 → r₀ < ‖γ_α t‖ ∧ ‖γ_α t‖ < r_hi) ∧
      (∀ θ ∈ Ioo c d,
        r₀ < ‖liftC (Circle.exp θ)‖ ∧ ‖liftC (Circle.exp θ)‖ < r_hi) ∧
      ((liftC (Circle.exp c) = r₀ • (Circle.exp a : ℂ) ∧
          liftC (Circle.exp d) = r₀ • (Circle.exp b : ℂ)) ∨
        (liftC (Circle.exp c) = r₀ • (Circle.exp b : ℂ) ∧
          liftC (Circle.exp d) = r₀ • (Circle.exp a : ℂ))) ∧
      IsJordanCurve (Set.range γ_α ∪ β) ∧
      filledHull (Set.range γ_α ∪ β) ⊆ {z : ℂ | r₀ ≤ ‖z‖ ∧ ‖z‖ < r_hi} ∧
      Disjoint S_lift (jordanInside (Set.range γ_α ∪ β)) ∧
      (∀ θ ∈ Ioo a b, Circle.exp θ ∉ F) ∧
      Circle.exp a ∈ F ∧ Circle.exp b ∈ F := by
  classical
  let g₁ : C(Circle, Circle) :=
    ⟨fun u ↦ (e u).1.1, continuous_fst.comp (continuous_subtype_val.comp e.continuous)⟩
  let g₂ : C(Circle, Circle) :=
    ⟨fun u ↦ (e u).1.2, continuous_snd.comp (continuous_subtype_val.comp e.continuous)⟩
  obtain ⟨ψ, hψ⟩ := exists_lift_of_circleDegree_eq_zero g₂ hg₂
  have hpi : 0 < 2 * π := by positivity
  obtain ⟨v_max, -, hv_max⟩ :=
    isCompact_univ.exists_isMaxOn ⟨1, mem_univ _⟩ ψ.continuous.continuousOn
  let K_lvl : Set ℤ := {k : ℤ | ∃ v : Circle, ψ v = θ₁ + k * (2 * π)}
  have hK_ne : K_lvl.Nonempty := by
    obtain ⟨uF, huF⟩ := hF_ne
    have hmem : (uF, Circle.exp θ₁) ∈ C := by
      have h1 : (uF, Circle.exp θ₁) ∈ F ×ˢ (Circle.exp '' Icc (θ₁ - η) (θ₁ + η)) :=
        ⟨huF, θ₁, ⟨by linarith, by linarith⟩, rfl⟩
      rw [← hcol] at h1; exact h1.1
    let v := e.symm ⟨(uF, Circle.exp θ₁), hmem⟩
    have hexp : Circle.exp (ψ v) = Circle.exp θ₁ := by
      rw [hψ v]
      exact congrArg (fun x : C ↦ x.1.2) (e.apply_symm_apply ⟨(uF, Circle.exp θ₁), hmem⟩)
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp hexp
    exact ⟨k, v, hk⟩
  have hK_bdd : BddAbove K_lvl := by
    refine ⟨⌈(ψ v_max - θ₁) / (2 * π)⌉, ?_⟩
    rintro k ⟨v, hv⟩
    have hvle : ψ v ≤ ψ v_max := hv_max (mem_univ v)
    have hle : (k : ℝ) ≤ (ψ v_max - θ₁) / (2 * π) := (le_div_iff₀ hpi).mpr (by linarith)
    exact_mod_cast hle.trans (Int.le_ceil _)
  obtain ⟨k_max, hk_max_mem, hk_max_ge⟩ := Int.exists_greatest_of_bdd hK_bdd hK_ne
  let y : ℝ := θ₁ + k_max * (2 * π)
  let r₀ : ℝ := Real.exp y
  let r_lo : ℝ := Real.exp (y - η / 2)
  let r_hi : ℝ := Real.exp (y + 2 * π - η / 2)
  let U_strip : Set ℂ := openAnnulus r_lo r_hi
  let S_lift : Set ℂ := U_strip ∩ torusPlaneCover ⁻¹' C
  have hr₀_pos : 0 < r₀ := Real.exp_pos y
  have hr₀_hi : r₀ < r_hi := Real.exp_lt_exp.mpr (by linarith [Real.pi_pos])
  let liftC (m : ℤ) (v : Circle) : ℂ := expCyl (g₁ v, ψ v - m * (2 * π))
  have hliftC_cont (m : ℤ) : Continuous (liftC m) :=
    continuous_expCyl.comp (g₁.continuous.prodMk (ψ.continuous.sub continuous_const))
  have hliftC_cov (m : ℤ) (v : Circle) : torusPlaneCover (liftC m v) = (e v).1 := by
    dsimp [liftC]; rw [torusPlaneCover_expCyl, torusCover_def]
    refine Prod.ext rfl ?_
    rw [show ψ v - (m : ℝ) * (2 * π) = ψ v + ((-m : ℤ) : ℝ) * (2 * π) by
          push_cast; ring,
      Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hψ v]; rfl
  have hliftC_inj (m : ℤ) : Function.Injective (liftC m) := fun v₁ v₂ h ↦
    e.injective (Subtype.ext (by rw [← hliftC_cov m v₁, ← hliftC_cov m v₂, h]))
  have hliftC_zero_in (m : ℤ) : (0 : ℂ) ∈ jordanInside (Set.range (liftC m)) := by
    let γm : Path (liftC m 1) (liftC m 1) :=
      { toFun := fun t ↦ liftC m (Circle.expLoop t)
        continuous_toFun := (hliftC_cont m).comp Circle.expLoop.continuous
        source' := by simp
        target' := by simp }
    have hγm_rng : Set.range γm = Set.range (liftC m) := by
      ext z; simp only [mem_range]
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨Circle.expLoop t, ht⟩, fun ⟨u, hu⟩ ↦ by
        obtain ⟨t, rfl⟩ := unitToCircle_surjective u
        refine ⟨t, ?_⟩
        change liftC m (Circle.expLoop t) = z
        rw [Circle.expLoop_apply, ← unitToCircle_apply]; exact hu⟩
    have hJ_m : IsJordanCurve (Set.range (liftC m)) := by
      let f : Circle → Set.range (liftC m) := fun u ↦ ⟨liftC m u, ⟨u, rfl⟩⟩
      have hf_bij : Function.Bijective f :=
        ⟨fun _ _ h ↦ hliftC_inj m (congrArg Subtype.val h),
          fun ⟨_, u, rfl⟩ ↦ ⟨u, rfl⟩⟩
      exact isJordanCurve_iff.mpr
        ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)
          ((hliftC_cont m).subtype_mk _)).symm⟩
    let u₀ : Path (g₁ 1) (g₁ 1) := Circle.expLoop.map g₁.continuous
    rw [← hγm_rng]
    exact mem_jordanInside_of_degree_ne_zero γm (hγm_rng.symm ▸ hJ_m)
      (fun t ↦ expCyl_ne_zero _) u₀
      (fun t ↦
        (expCyl_div_norm (g₁ (Circle.expLoop t), ψ (Circle.expLoop t) - m * (2 * π))).symm)
      (by simpa [u₀, ← ContinuousMap.circleDegree_def] using hg₁)
  have hψ_lt_top : ∀ v : Circle, ψ v < y + 2 * π - η / 2 := by
    intro v
    have hlt_2pi : ψ v < y + 2 * π := by
      by_contra hge; push Not at hge
      obtain ⟨v₀, hv₀⟩ := hk_max_mem
      have hconn : IsPreconnected (Set.range ψ) := by
        rw [← Set.image_univ]; exact isPreconnected_univ.image ψ ψ.continuous.continuousOn
      have hord : Set.OrdConnected (Set.range ψ) := isPreconnected_iff_ordConnected.mp hconn
      obtain ⟨w, hw⟩ :=
        hord.out ⟨v₀, hv₀⟩ ⟨v, rfl⟩ ⟨by dsimp [y]; linarith, hge⟩
      have hk1 : k_max + 1 ∈ K_lvl := ⟨w, by rw [hw]; dsimp [y]; push_cast; ring⟩
      linarith [hk_max_ge (k_max + 1) hk1]
    by_contra hge; push Not at hge
    let s₀ : ℝ := ψ v - (k_max + 1 : ℤ) * (2 * π)
    have hs₀ : s₀ ∈ Ioo (θ₁ - η) (θ₁ + η) := by
      dsimp [s₀, y] at *; push_cast at *; constructor <;> linarith
    obtain ⟨-, -, τ, -, -, -, hτ, -⟩ :=
      collar_nhd_vertical e ψ hψ hF_fin hcol (k := k_max + 1) hs₀ (by dsimp [s₀]; ring)
    have hhit := (hτ θ₁ ⟨by linarith, by linarith⟩).2
    linarith [hk_max_ge (k_max + 1) ⟨τ θ₁, hhit⟩]
  obtain ⟨v_hit, hv_hit⟩ := hk_max_mem
  obtain ⟨-, -, τ_hit, -, -, -, hτ_hit, -⟩ :=
    collar_nhd_vertical e ψ hψ hF_fin hcol (k := k_max)
      (s₀ := θ₁) ⟨by linarith, by linarith⟩ hv_hit
  have hv_above : y < ψ (τ_hit (θ₁ + η / 2)) := by
    rw [(hτ_hit (θ₁ + η / 2) ⟨by linarith, by linarith⟩).2]; dsimp [y]; linarith
  have hv_below : ψ (τ_hit (θ₁ - η / 2)) < y := by
    rw [(hτ_hit (θ₁ - η / 2) ⟨by linarith, by linarith⟩).2]; dsimp [y]; linarith
  have hV0_open : IsOpen {v : Circle | y < ψ v} := isOpen_lt continuous_const ψ.continuous
  obtain ⟨c₀, d₀, hc₀d₀, hd₀c₀, -, hI₀_sub, hc₀_out, hd₀_out⟩ :=
    exists_openArc_component_circle hV0_open hv_above (not_lt.mpr hv_below.le)
  have hd₀_strict : d₀ < c₀ + 2 * π := by
    refine lt_of_le_of_ne hd₀c₀ fun heq ↦ ?_
    by_cases h1 : τ_hit (θ₁ - η / 2) = Circle.exp c₀
    · have hne2 : τ_hit (θ₁ - η / 4) ≠ Circle.exp c₀ := fun h2 ↦ by
        have := congrArg ψ (h2.trans h1.symm)
        rw [(hτ_hit (θ₁ - η / 4) ⟨by linarith, by linarith⟩).2,
          (hτ_hit (θ₁ - η / 2) ⟨by linarith, by linarith⟩).2] at this
        linarith
      have hgt : y < ψ (τ_hit (θ₁ - η / 4)) := hI₀_sub (heq ▸ mem_exp_Ioo_of_ne hne2)
      rw [(hτ_hit (θ₁ - η / 4) ⟨by linarith, by linarith⟩).2] at hgt
      dsimp [y] at hgt; linarith
    · exact not_lt.mpr hv_below.le (hI₀_sub (heq ▸ mem_exp_Ioo_of_ne h1))
  have hEnd_ψ : ∀ φ₀ ∈ ({c₀, d₀} : Set ℝ), ψ (Circle.exp φ₀) = y := by
    have hsub : (ψ ∘ Circle.exp) '' Ioo c₀ d₀ ⊆ Ici y := by
      rintro _ ⟨t, ht, rfl⟩; exact (hI₀_sub ⟨t, ht, rfl⟩).le
    have hcl_ge : ∀ φ₀ ∈ closure (Ioo c₀ d₀), y ≤ ψ (Circle.exp φ₀) :=
      fun φ₀ hcl ↦ (isClosed_Ici.closure_subset_iff.mpr hsub)
        (mem_closure_image (ψ.continuous.comp Circle.exp.continuous).continuousAt hcl)
    rintro φ₀ (rfl | rfl)
    · exact le_antisymm (not_lt.mp hc₀_out)
        (hcl_ge φ₀ (by rw [closure_Ioo hc₀d₀.ne]; exact ⟨le_rfl, hc₀d₀.le⟩))
    · exact le_antisymm (not_lt.mp hd₀_out)
        (hcl_ge φ₀ (by rw [closure_Ioo hc₀d₀.ne]; exact ⟨hc₀d₀.le, le_rfl⟩))
  have hc₀_ψ : ψ (Circle.exp c₀) = y := hEnd_ψ c₀ (Or.inl rfl)
  have hd₀_ψ : ψ (Circle.exp d₀) = y := hEnd_ψ d₀ (Or.inr rfl)
  let F_sph : Set ℂ := expCyl '' (F ×ˢ {y})
  have hF_sph_fin : F_sph.Finite := (hF_fin.prod (Set.finite_singleton y)).image expCyl
  have hF_of_sph : ∀ θ_e : ℝ, torusPlaneCover (r₀ • (Circle.exp θ_e : ℂ)) ∈ C →
      Circle.exp θ_e ∈ F := by
    intro θ_e hmemC
    rw [(expCyl_def (Circle.exp θ_e, y)).symm, torusPlaneCover_expCyl, torusCover_def] at hmemC
    have h2 : (Circle.exp θ_e, Circle.exp θ₁) ∈ C := by
      simpa [y, Circle.exp_add, Circle.exp_int_mul_two_pi] using hmemC
    have h3 : (Circle.exp θ_e, Circle.exp θ₁) ∈
        C ∩ (Set.univ ×ˢ (Circle.exp '' Icc (θ₁ - η) (θ₁ + η))) :=
      ⟨h2, ⟨mem_univ _, θ₁, ⟨by linarith, by linarith⟩, rfl⟩⟩
    rw [hcol] at h3; exact h3.1
  let Good (a b c d : ℝ) (m : ℤ) : Prop :=
    a < b ∧ b < a + 2 * π ∧ c < d ∧ d < c + 2 * π ∧
    (∀ θ ∈ Ioo c d, r₀ < ‖liftC m (Circle.exp θ)‖ ∧
      ‖liftC m (Circle.exp θ)‖ < r_hi) ∧
    ((liftC m (Circle.exp c) = r₀ • (Circle.exp a : ℂ) ∧
        liftC m (Circle.exp d) = r₀ • (Circle.exp b : ℂ)) ∨
      (liftC m (Circle.exp c) = r₀ • (Circle.exp b : ℂ) ∧
        liftC m (Circle.exp d) = r₀ • (Circle.exp a : ℂ))) ∧
    (0 : ℂ) ∉ jordanInside (liftC m '' (Circle.exp '' Icc c d) ∪
      (fun θ : ℝ ↦ r₀ • (Circle.exp θ : ℂ)) '' Icc a b)
  have hInd : ∀ n : ℕ, ∀ (a b c d : ℝ) (m : ℤ),
      Good a b c d m →
      (((fun θ : ℝ ↦ r₀ • (Circle.exp θ : ℂ)) '' Icc a b) ∩ F_sph).ncard ≤ n →
      ∃ a' b' c' d' m', Good a' b' c' d' m' ∧
        Disjoint S_lift (jordanInside (liftC m' '' (Circle.exp '' Icc c' d') ∪
          (fun θ : ℝ ↦ r₀ • (Circle.exp θ : ℂ)) '' Icc a' b')) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b c d m hG hcard
      rcases hG with ⟨hab, hba, hcd, hdc, hint, hend, h0not⟩
      let α : Set ℂ := liftC m '' (Circle.exp '' Icc c d)
      let β : Set ℂ := (fun θ : ℝ ↦ r₀ • (Circle.exp θ : ℂ)) '' Icc a b
      by_cases hdisj : Disjoint S_lift (jordanInside (α ∪ β))
      · exact ⟨a, b, c, d, m, ⟨hab, hba, hcd, hdc, hint, hend, h0not⟩, hdisj⟩
      · rw [Set.not_disjoint_iff] at hdisj
        obtain ⟨w, hwS, hw_in⟩ := hdisj
        obtain ⟨a', b', c', d', m', ha_lt_a', ha'b', hb'_lt_b, hc'd', hd'_strict,
          hint', hend', h0not'⟩ :=
          descend_bottom_bigon e ψ hψ hF_fin hη hη_lt hcol hliftC_zero_in
            hab hba hcd hdc hint hend h0not hwS hw_in
        let β' : Set ℂ := (fun θ : ℝ ↦ r₀ • (Circle.exp θ : ℂ)) '' Icc a' b'
        have hβ'_sub : β' ⊆ β := Set.image_mono (Icc_subset_Icc ha_lt_a'.le hb'_lt_b.le)
        have ha_in_Fsph : r₀ • (Circle.exp a : ℂ) ∈ β ∩ F_sph := by
          have ha_F : Circle.exp a ∈ F := hF_of_sph a <| by
            rcases hend with ⟨h1, _⟩ | ⟨_, h2⟩
            · rw [← h1, hliftC_cov]; exact (e _).2
            · rw [← h2, hliftC_cov]; exact (e _).2
          exact ⟨⟨a, ⟨le_rfl, hab.le⟩, rfl⟩,
            ⟨(Circle.exp a, y), ⟨ha_F, rfl⟩, expCyl_def (Circle.exp a, y)⟩⟩
        have ha_not_β' : r₀ • (Circle.exp a : ℂ) ∉ β' := by
          rintro ⟨θ, hθ, heq⟩
          obtain ⟨k, hk⟩ :=
            Circle.exp_eq_exp.mp (Subtype.ext (smul_right_injective ℂ hr₀_pos.ne' heq))
          rcases lt_trichotomy k 0 with hlt | rfl | hgt
          · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
            nlinarith [hθ.1, hθ.2]
          · simp at hk; linarith [hθ.1]
          · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
            nlinarith [hθ.1, hθ.2]
        have hlt_card : (β' ∩ F_sph).ncard < (β ∩ F_sph).ncard :=
          Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
            ⟨inter_subset_inter_left F_sph hβ'_sub,
             fun heq ↦ ha_not_β' (heq ▸ ha_in_Fsph).1⟩)
            (hF_sph_fin.subset inter_subset_right)
        exact ih _ (lt_of_lt_of_le hlt_card hcard) a' b' c' d' m'
          ⟨ha'b', by linarith, hc'd', hd'_strict, hint', hend', h0not'⟩ le_rfl
  have h0_int : ∀ θ ∈ Ioo c₀ d₀,
      r₀ < ‖liftC 0 (Circle.exp θ)‖ ∧ ‖liftC 0 (Circle.exp θ)‖ < r_hi := by
    intro θ hθ
    have h1 := hI₀_sub ⟨θ, hθ, rfl⟩
    have h2 := hψ_lt_top (Circle.exp θ)
    dsimp [liftC, r₀, r_hi]; rw [norm_expCyl]; simp only [Int.cast_zero, zero_mul, sub_zero]
    exact ⟨Real.exp_lt_exp.mpr h1, Real.exp_lt_exp.mpr h2⟩
  have h0_c_n : ‖liftC 0 (Circle.exp c₀)‖ = r₀ := by
    dsimp [liftC, r₀]; rw [norm_expCyl]; simp [hc₀_ψ]
  have h0_d_n : ‖liftC 0 (Circle.exp d₀)‖ = r₀ := by
    dsimp [liftC, r₀]; rw [norm_expCyl]; simp [hd₀_ψ]
  obtain ⟨γ₀, hpq₀, hγ₀_inj, hγ₀_rng, hγ₀_int⟩ :=
    exists_liftC_arc_path (hliftC_cont 0) (hliftC_inj 0) hc₀d₀ hd₀_strict h0_int
  obtain ⟨a₀, b₀, ha₀b₀, hb₀a₀, h0_end, h0not₀⟩ :=
    exists_circularArc_not_mem_jordanInside hr₀_pos h0_c_n h0_d_n hpq₀ γ₀
      hγ₀_inj hγ₀_int
  obtain ⟨a, b, c, d, m₀, ⟨hab, hba, hcd, hdc, hint, hend, h0not⟩, hdisjS⟩ :=
    hInd _ a₀ b₀ c₀ d₀ 0 ⟨ha₀b₀, hb₀a₀, hc₀d₀, hd₀_strict, h0_int, h0_end,
      by rwa [← hγ₀_rng]⟩ le_rfl
  obtain ⟨γ_raw, -, hγ_raw_inj, hγ_raw_rng, hγ_raw_int⟩ :=
    exists_liftC_arc_path (hliftC_cont m₀) (hliftC_inj m₀) hcd hdc hint
  let γ_α : Path (r₀ • (Circle.exp a : ℂ)) (r₀ • (Circle.exp b : ℂ)) :=
    if h : liftC m₀ (Circle.exp c) = r₀ • (Circle.exp a : ℂ) ∧
        liftC m₀ (Circle.exp d) = r₀ • (Circle.exp b : ℂ) then
      γ_raw.cast h.1.symm h.2.symm
    else
      have h' := hend.resolve_left h
      γ_raw.symm.cast h'.2.symm h'.1.symm
  have hγ_α_inj : Function.Injective γ_α := by
    dsimp only [γ_α]; split_ifs with h
    · exact hγ_raw_inj
    · intro s t hst; exact unitInterval.symm_bijective.1 (hγ_raw_inj hst)
  have hγ_α_rng : Set.range γ_α = liftC m₀ '' (Circle.exp '' Icc c d) := by
    dsimp only [γ_α]; split_ifs with h
    · exact hγ_raw_rng
    · exact (Path.symm_range (γ := γ_raw)).trans hγ_raw_rng
  have hγ_α_int : ∀ t : I, t ≠ 0 → t ≠ 1 →
      r₀ < ‖γ_α t‖ ∧ ‖γ_α t‖ < r_hi := by
    intro t ht0 ht1; dsimp only [γ_α]; split_ifs with h
    · exact hγ_raw_int t ht0 ht1
    · exact hγ_raw_int (unitInterval.symm t)
        (fun h0 ↦ ht1 (by
          have : 1 - (t : ℝ) = 0 := congrArg Subtype.val h0
          exact Subtype.ext (by change (t : ℝ) = 1; linarith)))
        (fun h1 ↦ ht0 (by
          have : 1 - (t : ℝ) = 1 := congrArg Subtype.val h1
          exact Subtype.ext (by change (t : ℝ) = 0; linarith)))
  obtain ⟨hmeet_f, hJ_f, hfill_f, hin_f, -⟩ :=
    bigon_props_of_not_mem_jordanInside hr₀_pos hr₀_hi hab hba (Or.inl ⟨rfl, rfl⟩)
      γ_α hγ_α_inj hγ_α_int (by rwa [hγ_α_rng])
  have hdisjS' : Disjoint S_lift (jordanInside (Set.range γ_α ∪
      (fun θ : ℝ ↦ r₀ • (Circle.exp θ : ℂ)) '' Icc a b)) := by rwa [hγ_α_rng]
  have hF_oo : ∀ θ ∈ Ioo a b, Circle.exp θ ∉ F :=
    polar_box_no_crossing_openArc hη hη_lt hcol hba γ_α hmeet_f hJ_f hin_f hdisjS'
  have hEndF : ∀ θ_e : ℝ,
      r₀ • (Circle.exp θ_e : ℂ) ∈ Set.range γ_α → Circle.exp θ_e ∈ F := by
    intro θ_e ⟨t, ht⟩
    refine hF_of_sph θ_e ?_
    obtain ⟨v, -, hv_eq⟩ : γ_α t ∈ liftC m₀ '' (Circle.exp '' Icc c d) :=
      hγ_α_rng ▸ ⟨t, rfl⟩
    rw [← ht, ← hv_eq, hliftC_cov]; exact (e v).2
  exact ⟨k_max, a, b, c, d, m₀, ψ, γ_α, hψ, hab, hba, hcd, hdc, hγ_α_inj, hγ_α_rng,
    hγ_α_int, hint, hend, hJ_f, hfill_f, hdisjS', hF_oo,
    hEndF a ⟨0, γ_α.source⟩, hEndF b ⟨1, γ_α.target⟩⟩

end InnermostReturnArc

/-! ### Section 2: Bigon Elimination Step and Strong Induction on Crossing Count -/

section BigonReduction

/-- **Bigon elimination step**: whenever `C` has nonzero horizontal degree, zero vertical degree,
and a nonempty uniform collar `HasUniformCollar C θ₁ F`, there is an ambiently isotopic curve
`C'` with `HasUniformCollar C' θ₁ F'` and `F'.ncard < F.ncard`. -/
private lemma exists_bigon_reduction_step {C : Set (Circle × Circle)} {θ₁ : ℝ}
    {F : Set Circle}
    (e : Circle ≃ₜ C)
    (hg₁ : (⟨fun u ↦ (e u).1.1,
      continuous_fst.comp (continuous_subtype_val.comp e.continuous)⟩ :
      C(Circle, Circle)).circleDegree ≠ 0)
    (hg₂ : (⟨fun u ↦ (e u).1.2,
      continuous_snd.comp (continuous_subtype_val.comp e.continuous)⟩ :
      C(Circle, Circle)).circleDegree = 0)
    (hcol : HasUniformCollar C θ₁ F) (hF_ne : F.Nonempty) :
    ∃ (C' : Set (Circle × Circle)) (F' : Set Circle),
      IsAmbientlyIsotopicSet C C' ∧ HasUniformCollar C' θ₁ F' ∧ F'.ncard < F.ncard := by
  classical
  obtain ⟨hF_fin, η, hη, hη_lt, hcol_eq⟩ := hasUniformCollar_iff.mp hcol
  obtain ⟨k_max, a, b, c, d, m₀, ψ, γ_α, hψ, hab, hba, hcd, hdc, hγ_inj, hγ_rng, hγ_int,
    hint, hend, hJ, hfill, hdisjS_lift, hF_oo, haF, _⟩ :=
    exists_innermost_bottom_return_arc e hg₁ hg₂ hF_fin hF_ne hη hη_lt hcol_eq
  let y : ℝ := θ₁ + k_max * (2 * π)
  let r₀ : ℝ := Real.exp y
  let r_lo : ℝ := Real.exp (y - η / 2)
  let r_bigon : ℝ := Real.exp (y - η / 4)
  let r_hi : ℝ := Real.exp (y + 2 * π - η / 2)
  let U_strip : Set ℂ := openAnnulus r_lo r_hi
  let S_lift : Set ℂ := U_strip ∩ torusPlaneCover ⁻¹' C
  let β : Set ℂ := (fun θ : ℝ ↦ r₀ • (Circle.exp θ : ℂ)) '' Icc a b
  let liftC : Circle → ℂ := fun v ↦ expCyl ((e v).1.1, ψ v - m₀ * (2 * π))
  have hr_lo_pos : 0 < r_lo := Real.exp_pos _
  have hr_bigon_pos : 0 < r_bigon := Real.exp_pos _
  have hr_lo_bigon : r_lo < r_bigon := Real.exp_lt_exp.mpr (by linarith)
  have hr_bigon_r₀ : r_bigon < r₀ := Real.exp_lt_exp.mpr (by linarith)
  have hr₀_pos : 0 < r₀ := Real.exp_pos _
  have hr₀_hi : r₀ < r_hi := Real.exp_lt_exp.mpr (by linarith [Real.pi_pos])
  have hU_open : IsOpen U_strip :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have h0U : (0 : ℂ) ∉ U_strip := fun h ↦ by
    have := (mem_openAnnulus_iff.mp h).1; rw [norm_zero] at this; linarith
  have hEmb : IsOpenEmbedding (U_strip.domRestrict torusPlaneCover) := by
    have hEq : U_strip =
        openAnnulus (Real.exp (y - η / 2)) (Real.exp ((y - η / 2) + 2 * π)) := by
      dsimp [U_strip, r_lo, r_hi]; congr 2; ring
    rw [hEq]; exact isOpenEmbedding_torusPlaneCover_openAnnulus (y - η / 2)
  have hU_inj : Set.InjOn torusPlaneCover U_strip := fun z₁ h₁ z₂ h₂ heq ↦
    congrArg Subtype.val (hEmb.injective
      (show U_strip.domRestrict torusPlaneCover ⟨z₁, h₁⟩ =
        U_strip.domRestrict torusPlaneCover ⟨z₂, h₂⟩ from heq))
  have hliftC_cov : ∀ v : Circle, torusPlaneCover (liftC v) = (e v).1 := fun v ↦ by
    dsimp [liftC]; rw [torusPlaneCover_expCyl, torusCover_def]
    refine Prod.ext rfl ?_
    rw [show ψ v - (m₀ : ℝ) * (2 * π) = ψ v + ((-m₀ : ℤ) : ℝ) * (2 * π) by
          push_cast; ring,
      Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hψ v]
  have hend_l : (liftC (Circle.exp c) = r₀ • (Circle.exp a : ℂ) ∧
        liftC (Circle.exp d) = r₀ • (Circle.exp b : ℂ)) ∨
      (liftC (Circle.exp c) = r₀ • (Circle.exp b : ℂ) ∧
        liftC (Circle.exp d) = r₀ • (Circle.exp a : ℂ)) := hend
  have hc_ψ : ψ (Circle.exp c) = θ₁ + ((k_max + m₀ : ℤ) : ℝ) * (2 * π) := by
    have hn : ‖liftC (Circle.exp c)‖ = r₀ := by
      rcases hend_l with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rw [h1, norm_smul, Real.norm_of_nonneg hr₀_pos.le, Circle.norm_coe, mul_one]
    dsimp [liftC, r₀, y] at hn; rw [norm_expCyl] at hn
    have hlog := Real.exp_injective hn; push_cast; linarith
  have hd_ψ : ψ (Circle.exp d) = θ₁ + ((k_max + m₀ : ℤ) : ℝ) * (2 * π) := by
    have hn : ‖liftC (Circle.exp d)‖ = r₀ := by
      rcases hend_l with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
        rw [h2, norm_smul, Real.norm_of_nonneg hr₀_pos.le, Circle.norm_coe, mul_one]
    dsimp [liftC, r₀, y] at hn; rw [norm_expCyl] at hn
    have hlog := Real.exp_injective hn; push_cast; linarith
  let leg_p : Set ℂ := (fun r : ℝ ↦ r • (Circle.exp a : ℂ)) '' Icc r_bigon r₀
  let leg_q : Set ℂ := (fun r : ℝ ↦ r • (Circle.exp b : ℂ)) '' Icc r_bigon r₀
  let α_ext : Set ℂ := leg_p ∪ Set.range γ_α ∪ leg_q
  let β_ext : Set ℂ := (fun θ : ℝ ↦ r_bigon • (Circle.exp θ : ℂ)) '' Icc a b
  let C_collar : Set ℂ :=
    {z : ℂ | r_bigon ≤ ‖z‖ ∧ ‖z‖ ≤ r₀ ∧
      ∃ θ ∈ Icc a b, z = ‖z‖ • (Circle.exp θ : ℂ)}
  obtain ⟨hpq', hinter_ext, hα_cl, hβ_cl, hα_conn, hβ_conn, hJ_ext, hfill_ext⟩ :=
    filledHull_ext_subset_union_collar hr_bigon_pos hr_bigon_r₀ hr₀_hi hab hba
      γ_α hγ_inj hγ_int hJ hfill
  have hfill_ext_U : filledHull (α_ext ∪ β_ext) ⊆ U_strip := fun z hz ↦ by
    rw [mem_openAnnulus_iff]
    rcases hfill_ext hz with h1 | h2
    · exact ⟨hr_lo_bigon.trans (hr_bigon_r₀.trans_le (hfill h1).1), (hfill h1).2⟩
    · exact ⟨hr_lo_bigon.trans_le h2.1, h2.2.1.trans_lt hr₀_hi⟩
  have hcollar_above_in_α : ∀ (θ_e : ℝ), (θ_e = a ∨ θ_e = b) → ∀ s ∈ Ioo y (y + η),
      expCyl (Circle.exp θ_e, s) ∈ Set.range γ_α := by
    intro θ_e hθe s hs
    have hEnd_ex : ∃ φ : ℝ,
        (φ = c ∨ φ = d) ∧ liftC (Circle.exp φ) = r₀ • (Circle.exp θ_e : ℂ) := by
      rcases hθe with rfl | rfl <;> rcases hend_l with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨c, Or.inl rfl, h1⟩
      · exact ⟨d, Or.inr rfl, h2⟩
      · exact ⟨d, Or.inr rfl, h2⟩
      · exact ⟨c, Or.inl rfl, h1⟩
    obtain ⟨φ, hφ_cd, hφ_eq⟩ := hEnd_ex
    have hψφ : ψ (Circle.exp φ) = θ₁ + ((k_max + m₀ : ℤ) : ℝ) * (2 * π) := by
      rcases hφ_cd with rfl | rfl <;> assumption
    have he1_φ : (e (Circle.exp φ)).1.1 = Circle.exp θ_e := by
      have h1 := hliftC_cov (Circle.exp φ)
      rw [hφ_eq, (expCyl_def (Circle.exp θ_e, y)).symm, torusPlaneCover_expCyl,
        torusCover_def] at h1
      exact (congrArg Prod.fst h1).symm
    obtain ⟨-, O, τ, hO_open, hφ_O, hτ_cont, hτ_eq, hO_eq⟩ :=
      collar_nhd_vertical e ψ hψ hF_fin hcol_eq (k := k_max + m₀)
        (s₀ := θ₁) ⟨by linarith, by linarith⟩ hψφ
    have hcl_cd : Circle.exp φ ∈ closure (Circle.exp '' Ioo c d) := by
      refine mem_closure_image Circle.exp.continuous.continuousAt ?_
      rw [closure_Ioo hcd.ne]
      rcases hφ_cd with rfl | rfl
      · exact ⟨le_rfl, hcd.le⟩
      · exact ⟨hcd.le, le_rfl⟩
    obtain ⟨v₁, hv₁O, hv₁cd⟩ := mem_closure_iff.mp hcl_cd O hO_open hφ_O
    obtain ⟨s₁, hs₁_oo, rfl⟩ := hO_eq ▸ hv₁O
    have hs₁_gt : θ₁ < s₁ := by
      obtain ⟨t₁, ht₁, ht₁eq⟩ := hv₁cd
      have h1 := (hint t₁ ht₁).1; rw [ht₁eq] at h1
      dsimp [liftC, r₀, y] at h1
      rw [norm_expCyl, (hτ_eq s₁ (Ioo_subset_Icc_self hs₁_oo)).2] at h1
      have h2 := Real.exp_lt_exp.mp h1; push_cast at h2; linarith
    have hO_upper : τ '' Ioo θ₁ (θ₁ + η) ⊆ Circle.exp '' Ioo c d :=
      collar_arc_subset_openArc (isConnected_Ioo (by linarith))
        (hτ_cont.mono fun t ht ↦ ⟨by linarith [ht.1], ht.2.le⟩)
        (fun t ht ↦ by rw [(hτ_eq t ⟨by linarith [ht.1], ht.2.le⟩).2]; linarith [ht.1])
        hc_ψ hd_ψ ⟨hs₁_gt, hs₁_oo.2⟩ hv₁cd
    let s' : ℝ := s - k_max * (2 * π)
    have hs'_oo : s' ∈ Ioo θ₁ (θ₁ + η) := by
      dsimp [s', y] at *; constructor <;> linarith [hs.1, hs.2]
    have hliftC_eq : liftC (τ s') = expCyl (Circle.exp θ_e, s) := by
      have h1 := hτ_eq s' ⟨by linarith [hs'_oo.1], hs'_oo.2.le⟩
      dsimp [liftC]; rw [h1.1, he1_φ, h1.2]
      congr 1; exact Prod.ext rfl (by dsimp [s']; push_cast; ring)
    rw [hγ_rng, ← hliftC_eq]
    exact ⟨τ s', Set.image_mono Ioo_subset_Icc_self (hO_upper ⟨s', hs'_oo, rfl⟩), rfl⟩
  have hC_cl_sdiff :
      closure (S_lift \ α_ext) ∩ filledHull (α_ext ∪ β_ext) ⊆
        {r_bigon • (Circle.exp a : ℂ), r_bigon • (Circle.exp b : ℂ)} := by
    intro z ⟨hz_cl, hz_fill⟩
    have hz_U : z ∈ U_strip := hfill_ext_U hz_fill
    have hz_S_lift : z ∈ S_lift := by
      have hC_closed : IsClosed C := by
        have hcomp : IsCompact (Set.range (fun u ↦ (e u).1)) :=
          isCompact_range (continuous_subtype_val.comp e.continuous)
        have hEq : Set.range (fun u ↦ (e u).1) = C := by
          ext x; exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ (e u).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩,
            congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩⟩
        rw [← hEq]; exact hcomp.isClosed
      refine ⟨hz_U, ?_⟩
      by_contra hnotC
      have hW_open : IsOpen (U_strip ∩ torusPlaneCover ⁻¹' Cᶜ) :=
        (continuousOn_torusPlaneCover h0U).isOpen_inter_preimage hU_open hC_closed.isOpen_compl
      obtain ⟨w, hwW, hwS⟩ := mem_closure_iff.mp hz_cl _ hW_open ⟨hz_U, hnotC⟩
      exact hwW.2 hwS.1.2
    have hF_of_cyl : ∀ (u : Circle) (s : ℝ),
        s - k_max * (2 * π) ∈ Icc (θ₁ - η) (θ₁ + η) →
        torusPlaneCover (expCyl (u, s)) ∈ C → u ∈ F := by
      intro u s hs_col h2
      rw [torusPlaneCover_expCyl, torusCover_def] at h2
      have hexp_s : Circle.exp s = Circle.exp (s - k_max * (2 * π)) := by
        rw [show s - (k_max : ℝ) * (2 * π) = s + ((-k_max : ℤ) : ℝ) * (2 * π) by
          push_cast; ring, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
      rw [hexp_s] at h2
      have h4 : (u, Circle.exp (s - k_max * (2 * π))) ∈
          C ∩ (Set.univ ×ˢ (Circle.exp '' Icc (θ₁ - η) (θ₁ + η))) :=
        ⟨h2, ⟨mem_univ _, _, hs_col, rfl⟩⟩
      rw [hcol_eq] at h4; exact h4.1
    have hz_αext : z ∈ α_ext := by
      rcases hfill_ext hz_fill with hF | hCol
      · have hnot_in : z ∉ jordanInside (Set.range γ_α ∪ β) :=
          Set.disjoint_left.mp hdisjS_lift hz_S_lift
        have hmem_bd : z ∈ Set.range γ_α ∪ β := by
          by_contra hnot; exact hnot_in (mem_jordanInside_iff.mpr ⟨hF, hnot⟩)
        rcases hmem_bd with hα | ⟨θ, hθ, rfl⟩
        · exact Or.inl (Or.inr hα)
        · have hθF : Circle.exp θ ∈ F := hF_of_cyl (Circle.exp θ) y
            (by dsimp [y]; constructor <;> linarith)
            (by rw [expCyl_def]; exact hz_S_lift.2)
          have hnot_oo : θ ∉ Ioo a b := fun hoo ↦ hF_oo θ hoo hθF
          rcases eq_or_lt_of_le hθ.1 with rfl | h1
          · exact Or.inl (Or.inr ⟨0, γ_α.source⟩)
          · rcases eq_or_lt_of_le hθ.2 with rfl | h2
            · exact Or.inl (Or.inr ⟨1, γ_α.target⟩)
            · exact (hnot_oo ⟨h1, h2⟩).elim
      · obtain ⟨hz1, hz2, θ, hθ, hz_eq⟩ := hCol
        have hlog_Icc : Real.log ‖z‖ - k_max * (2 * π) ∈ Icc (θ₁ - η) (θ₁ + η) := by
          have h1 : y - η / 4 ≤ Real.log ‖z‖ := by
            rw [← Real.log_exp (y - η / 4)]; exact Real.log_le_log hr_bigon_pos hz1
          have h2 : Real.log ‖z‖ ≤ y := by
            rw [← Real.log_exp y]; exact Real.log_le_log (hr_bigon_pos.trans_le hz1) hz2
          dsimp [y] at h1 h2; constructor <;> linarith
        have hθF : Circle.exp θ ∈ F := hF_of_cyl (Circle.exp θ) (Real.log ‖z‖) hlog_Icc (by
          rw [expCyl_def, Real.exp_log (hr_bigon_pos.trans_le hz1), ← hz_eq]
          exact hz_S_lift.2)
        have hnot_oo : θ ∉ Ioo a b := fun hoo ↦ hF_oo θ hoo hθF
        rcases eq_or_lt_of_le hθ.1 with rfl | h1
        · exact Or.inl (Or.inl ⟨‖z‖, ⟨hz1, hz2⟩, hz_eq.symm⟩)
        · rcases eq_or_lt_of_le hθ.2 with rfl | h2
          · exact Or.inr ⟨‖z‖, ⟨hz1, hz2⟩, hz_eq.symm⟩
          · exact (hnot_oo ⟨h1, h2⟩).elim
    by_contra hnot_pq
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot_pq
    have hlocal : ∃ W_z : Set ℂ, IsOpen W_z ∧ z ∈ W_z ∧ W_z ∩ S_lift ⊆ α_ext := by
      have hleg_nhd : ∀ (θ_e : ℝ), (θ_e = a ∨ θ_e = b) →
          z ∈ (fun r : ℝ ↦ r • (Circle.exp θ_e : ℂ)) '' Ioc r_bigon r₀ →
          ∃ W_z : Set ℂ, IsOpen W_z ∧ z ∈ W_z ∧ W_z ∩ S_lift ⊆ α_ext := by
        intro θ_e hθe ⟨r, hr, hreq⟩
        let W_u : Set Circle := (F \ {Circle.exp θ_e})ᶜ
        have hWu_open : IsOpen W_u := (hF_fin.sdiff).isClosed.isOpen_compl
        let W_z : Set ℂ := expCyl '' (W_u ×ˢ Ioo (y - η / 4) (y + η / 2))
        refine ⟨W_z, isOpen_image_expCyl (hWu_open.prod isOpen_Ioo), ?_, ?_⟩
        · refine ⟨(Circle.exp θ_e, Real.log r), ⟨fun h ↦ h.2 rfl, ?_, ?_⟩, ?_⟩
          · rw [← Real.log_exp (y - η / 4)]; exact Real.log_lt_log hr_bigon_pos hr.1
          · have : Real.log r ≤ y := by
              rw [← Real.log_exp y]; exact Real.log_le_log (hr_bigon_pos.trans hr.1) hr.2
            linarith
          · rw [expCyl_def, Real.exp_log (hr_bigon_pos.trans hr.1)]; exact hreq
        · rintro _ ⟨⟨⟨u, s⟩, ⟨huW, hs⟩, rfl⟩, hSw⟩
          have huF : u ∈ F := hF_of_cyl u s
            (by dsimp [y] at hs; constructor <;> linarith [hs.1, hs.2]) hSw.2
          have hu_eq : u = Circle.exp θ_e := by by_contra hne; exact huW ⟨huF, hne⟩
          subst hu_eq
          rcases le_or_gt s y with hle | hgt
          · have hmem_r : Real.exp s ∈ Icc r_bigon r₀ :=
              ⟨(Real.exp_lt_exp.mpr hs.1).le, Real.exp_le_exp.mpr hle⟩
            rcases hθe with rfl | rfl
            · exact Or.inl (Or.inl
                ⟨Real.exp s, hmem_r, (expCyl_def (Circle.exp θ_e, s)).symm⟩)
            · exact Or.inr ⟨Real.exp s, hmem_r, (expCyl_def (Circle.exp θ_e, s)).symm⟩
          · exact Or.inl (Or.inr (hcollar_above_in_α θ_e hθe s ⟨hgt, by linarith [hs.2]⟩))
      rcases hz_αext with (⟨r, hr, hreq⟩ | hzα) | ⟨r, hr, hreq⟩
      · exact hleg_nhd a (Or.inl rfl)
          ⟨r, ⟨lt_of_le_of_ne hr.1 fun h ↦
            hnot_pq.1 (by rw [← hreq, ← h]), hr.2⟩, hreq⟩
      · by_cases hzp : z = r₀ • (Circle.exp a : ℂ)
        · exact hleg_nhd a (Or.inl rfl) ⟨r₀, ⟨hr_bigon_r₀, le_rfl⟩, hzp.symm⟩
        · by_cases hzq : z = r₀ • (Circle.exp b : ℂ)
          · exact hleg_nhd b (Or.inr rfl) ⟨r₀, ⟨hr_bigon_r₀, le_rfl⟩, hzq.symm⟩
          · have hK_comp : IsCompact ((Circle.exp '' Ioo c d)ᶜ : Set Circle) :=
              (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap _
                isOpen_Ioo).isClosed_compl.isCompact
            let C_rest : Set (Circle × Circle) :=
              (fun v : Circle ↦ (e v).1) '' (Circle.exp '' Ioo c d)ᶜ
            have hC_rest_cl : IsClosed C_rest :=
              (hK_comp.image (continuous_subtype_val.comp e.continuous)).isClosed
            obtain ⟨_, ⟨θ, hθ_Icc, rfl⟩, rfl⟩ := hγ_rng ▸ hzα
            have hθ_oo : θ ∈ Ioo c d := by
              refine ⟨lt_of_le_of_ne hθ_Icc.1 fun htc ↦ ?_,
                lt_of_le_of_ne hθ_Icc.2 fun htd ↦ ?_⟩
              · subst htc; rcases hend_l with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hzp h1
                · exact hzq h1
              · subst htd; rcases hend_l with ⟨_, h2⟩ | ⟨_, h2⟩
                · exact hzq h2
                · exact hzp h2
            have hz_not_rest : torusPlaneCover (liftC (Circle.exp θ)) ∉ C_rest := by
              rintro ⟨v', hv'_out, hv'_eq⟩
              rw [hliftC_cov] at hv'_eq
              exact hv'_out (e.injective (Subtype.ext hv'_eq) ▸ ⟨θ, hθ_oo, rfl⟩)
            let W_z : Set ℂ := U_strip ∩ torusPlaneCover ⁻¹' C_restᶜ
            refine ⟨W_z, (continuousOn_torusPlaneCover h0U).isOpen_inter_preimage hU_open
              hC_rest_cl.isOpen_compl, ⟨hz_U, hz_not_rest⟩, ?_⟩
            rintro w ⟨⟨hwU, hw_not_rest⟩, hwS⟩
            let vw : Circle := e.symm ⟨torusPlaneCover w, hwS.2⟩
            have hvw_eq : (e vw).1 = torusPlaneCover w :=
              congrArg Subtype.val (e.apply_symm_apply ⟨torusPlaneCover w, hwS.2⟩)
            have hvw_oo : vw ∈ Circle.exp '' Ioo c d := by
              by_contra hnot; exact hw_not_rest ⟨vw, hnot, hvw_eq⟩
            have hliftCvw_U : liftC vw ∈ U_strip := by
              obtain ⟨t, ht, hteq⟩ := hvw_oo
              have h1 := hint t ht; rw [hteq] at h1
              exact ⟨(hr_lo_bigon.trans hr_bigon_r₀).trans h1.1, h1.2⟩
            have hw_eq : w = liftC vw := hU_inj hwU hliftCvw_U (by rw [hliftC_cov, hvw_eq])
            rw [hw_eq]
            exact Or.inl (Or.inr
              (hγ_rng ▸ ⟨vw, Set.image_mono Ioo_subset_Icc_self hvw_oo, rfl⟩))
      · exact hleg_nhd b (Or.inr rfl)
          ⟨r, ⟨lt_of_le_of_ne hr.1 fun h ↦
            hnot_pq.2 (by rw [← hreq, ← h]), hr.2⟩, hreq⟩
    obtain ⟨W_z, hWz_open, hz_Wz, hWz_sub⟩ := hlocal
    obtain ⟨w, hwW, hw_diff⟩ := mem_closure_iff.mp hz_cl W_z hWz_open hz_Wz
    exact hw_diff.2 (hWz_sub ⟨hwW, hw_diff.1⟩)
  let L : Set ℂ := closedAnnulus (Real.exp (y - η / 8)) (Real.exp (y + η / 8))
  have hL_cl : IsClosed L :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hL_disj : Disjoint L β_ext := by
    rw [Set.disjoint_left]; rintro _ hzL ⟨θ, -, rfl⟩
    have h1 := (mem_closedAnnulus_iff.mp hzL).1
    rw [norm_smul, Real.norm_of_nonneg hr_bigon_pos.le, Circle.norm_coe, mul_one] at h1
    exact not_lt.mpr h1 (Real.exp_lt_exp.mpr (by linarith))
  obtain ⟨K, Φ, hK_comp, hKU, hΦ_supp, -, -, hΦ_L⟩ :=
    exists_ambientIsotopy_complex_bigon_eliminate hU_open hJ_ext hfill_ext_U hpq' hinter_ext
      hα_cl hβ_cl hα_conn hβ_conn hC_cl_sdiff hL_cl hL_disj
  let Ψ := pushAmbientIsotopyOn hU_open hEmb hK_comp hKU Φ hΦ_supp
  let C' : Set (Circle × Circle) := Ψ.finalHomeomorph '' C
  let F' : Set Circle := F \ {Circle.exp a, Circle.exp b}
  have hΦ_K_img : Φ.finalHomeomorph '' K = K := by
    ext w; constructor
    · rintro ⟨z, hzK, rfl⟩; by_contra hnot
      have hfix : Φ.finalHomeomorph (Φ.finalHomeomorph z) = Φ.finalHomeomorph z := by
        rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
        exact hΦ_supp 1 _ hnot
      exact hnot ((Φ.finalHomeomorph.injective hfix).symm ▸ hzK)
    · intro hwK
      refine ⟨Φ.finalHomeomorph.symm w, ?_, Φ.finalHomeomorph.apply_symm_apply w⟩
      by_contra hnot
      have hfix : Φ.finalHomeomorph (Φ.finalHomeomorph.symm w) = Φ.finalHomeomorph.symm w := by
        rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
        exact hΦ_supp 1 _ hnot
      rw [Φ.finalHomeomorph.apply_symm_apply] at hfix
      exact hnot (hfix ▸ hwK)
  have hC'_iff_L : ∀ z ∈ L, torusPlaneCover z ∈ C' ↔ z ∈ (S_lift \ α_ext) ∩ L := by
    intro z hzL
    have hz_U : z ∈ U_strip := by
      rw [mem_openAnnulus_iff]
      have h1 := mem_closedAnnulus_iff.mp hzL
      exact ⟨(Real.exp_lt_exp.mpr (by linarith)).trans_le h1.1,
        h1.2.trans_lt (Real.exp_lt_exp.mpr (by linarith [Real.pi_pos]))⟩
    rw [← hΦ_L]; constructor
    · rintro ⟨x, hxC, hΨx⟩
      refine ⟨?_, hzL⟩
      by_cases hxK : x ∈ torusPlaneCover '' K
      · obtain ⟨w, hwK, rfl⟩ := hxK
        have hwS : w ∈ S_lift := ⟨hKU hwK, hxC⟩
        have hΨw : Ψ.finalHomeomorph (torusPlaneCover w) =
            torusPlaneCover (Φ.finalHomeomorph w) := by
          simp only [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
          exact pushAmbientIsotopyOn_apply_of_mem hU_open hEmb hK_comp hKU Φ hΦ_supp 1 (hKU hwK)
        rw [hΨw] at hΨx
        have hΦw_U : Φ.finalHomeomorph w ∈ U_strip := hKU (hΦ_K_img ▸ ⟨w, hwK, rfl⟩)
        exact ⟨w, hwS, hU_inj hΦw_U hz_U hΨx⟩
      · have hfix : Ψ.finalHomeomorph x = x := by
          simp only [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
          exact pushAmbientIsotopyOn_apply_of_notMem hU_open hEmb hK_comp hKU Φ hΦ_supp 1 hxK
        rw [hfix] at hΨx
        have hzK : z ∉ K := fun h ↦ hxK ⟨z, h, hΨx.symm⟩
        have hΦz : Φ.finalHomeomorph z = z := by
          rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
          exact hΦ_supp 1 z hzK
        exact ⟨z, ⟨hz_U, show torusPlaneCover z ∈ C by rwa [← hΨx]⟩, hΦz⟩
    · rintro ⟨⟨w, hwS, rfl⟩, -⟩
      refine ⟨torusPlaneCover w, hwS.2, ?_⟩
      simp only [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
      exact pushAmbientIsotopyOn_apply_of_mem hU_open hEmb hK_comp hKU Φ hΦ_supp 1 hwS.1
  have hαext_L : ∀ (u : Circle) (s : ℝ), s ∈ Icc (y - η / 8) (y + η / 8) →
      (expCyl (u, s) ∈ α_ext ↔ u = Circle.exp a ∨ u = Circle.exp b) := by
    intro u s hs
    constructor
    · intro hmem
      rcases hmem with (⟨r, hr, heq⟩ | hα) | ⟨r, hr, heq⟩
      · left
        dsimp only at heq
        have hr_pos : 0 < r := hr_bigon_pos.trans_le hr.1
        have h1 : expCyl (u, s) / (‖expCyl (u, s)‖ : ℂ) = (Circle.exp a : ℂ) := by
          rw [← heq, norm_smul, Real.norm_of_nonneg hr_pos.le, Circle.norm_coe, mul_one,
            Complex.real_smul, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
        rw [expCyl_div_norm] at h1; exact Subtype.ext h1
      · obtain ⟨v, hv_Icc, hv_eq⟩ := hγ_rng ▸ hα
        have hs_ge : y ≤ s := by
          obtain ⟨t, ht⟩ := hα
          have h1 : r₀ ≤ ‖γ_α t‖ := by
            by_cases h0 : t = 0
            · rw [h0, γ_α.source, norm_smul, Real.norm_of_nonneg hr₀_pos.le,
                Circle.norm_coe, mul_one]
            · by_cases h1' : t = 1
              · rw [h1', γ_α.target, norm_smul, Real.norm_of_nonneg hr₀_pos.le,
                  Circle.norm_coe, mul_one]
              · exact (hγ_int t h0 h1').1.le
          rw [ht, norm_expCyl] at h1; exact Real.exp_le_exp.mp h1
        have h_sph_eq : expCyl (u, y) ∈ Set.range γ_α →
            u = Circle.exp a ∨ u = Circle.exp b := by
          rintro ⟨t, ht⟩
          by_cases h0 : t = 0
          · left; have h1 : r₀ • (u : ℂ) = r₀ • (Circle.exp a : ℂ) :=
              (expCyl_def (u, y)).symm.trans (ht.symm.trans (h0 ▸ γ_α.source))
            exact Subtype.ext (smul_right_injective ℂ hr₀_pos.ne' h1)
          · by_cases h1' : t = 1
            · right; have h1 : r₀ • (u : ℂ) = r₀ • (Circle.exp b : ℂ) :=
                (expCyl_def (u, y)).symm.trans (ht.symm.trans (h1' ▸ γ_α.target))
              exact Subtype.ext (smul_right_injective ℂ hr₀_pos.ne' h1)
            · exfalso; have := (hγ_int t h0 h1').1; rw [ht, norm_expCyl] at this
              exact lt_irrefl _ this
        by_cases hsy : s = y
        · exact h_sph_eq (hsy ▸ hα)
        · have hs_gt : y < s := lt_of_le_of_ne hs_ge (Ne.symm hsy)
          let s_loc : ℝ := s - k_max * (2 * π)
          have hψv : ψ v = s_loc + ((k_max + m₀ : ℤ) : ℝ) * (2 * π) := by
            have hn := congrArg norm hv_eq; dsimp [liftC] at hn
            rw [norm_expCyl, norm_expCyl] at hn
            have hlog := Real.exp_injective hn; dsimp [s_loc]; push_cast; linarith
          have he1_v : (e v).1.1 = u := by
            have h1 := congrArg (fun z : ℂ ↦ z / (‖z‖ : ℂ)) hv_eq
            dsimp [liftC] at h1; rw [expCyl_div_norm, expCyl_div_norm] at h1
            exact Subtype.ext h1
          have hs_loc_oo : s_loc ∈ Ioo (θ₁ - η) (θ₁ + η) := by
            dsimp [s_loc, y] at *; constructor <;> linarith [hs.1, hs.2]
          obtain ⟨-, -, τ, -, -, hτ_cont, hτ_eq, -⟩ :=
            collar_nhd_vertical e ψ hψ hF_fin hcol_eq (k := k_max + m₀) hs_loc_oo hψv
          have hτ_sloc : τ s_loc = v := by
            apply e.injective; apply Subtype.ext
            rw [(hτ_eq s_loc (Ioo_subset_Icc_self hs_loc_oo)).1]
            have h2 := hψ v
            rw [hψv, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one] at h2
            exact Prod.ext rfl h2
          have hv_oo : v ∈ Circle.exp '' Ioo c d := by
            obtain ⟨t, ht, rfl⟩ := hv_Icc
            refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun htc ↦ ?_,
              lt_of_le_of_ne ht.2 fun htd ↦ ?_⟩, rfl⟩
            · rw [← htc, hc_ψ] at hψv; dsimp [s_loc, y] at hψv; linarith
            · rw [htd, hd_ψ] at hψv; dsimp [s_loc, y] at hψv; linarith
          have hIoc_sub : τ '' Ioc θ₁ s_loc ⊆ Circle.exp '' Ioo c d :=
            collar_arc_subset_openArc (isConnected_Ioc (by dsimp [s_loc, y] at *; linarith))
              (hτ_cont.mono fun t ht ↦ ⟨by linarith [ht.1],
                by dsimp [s_loc, y] at *; linarith [ht.2, hs.2]⟩)
              (fun t ht ↦ by
                rw [(hτ_eq t ⟨by linarith [ht.1],
                  by dsimp [s_loc, y] at *; linarith [ht.2, hs.2]⟩).2]; linarith [ht.1])
              hc_ψ hd_ψ ⟨by dsimp [s_loc, y] at *; linarith, le_rfl⟩ (hτ_sloc.symm ▸ hv_oo)
          have hτ_bot_in : τ θ₁ ∈ Circle.exp '' Icc c d := by
            have hcl : τ θ₁ ∈ closure (τ '' Ioc θ₁ s_loc) := by
              rw [_root_.mem_closure_iff]
              intro U hU hτU
              have hnhd : τ ⁻¹' U ∈ 𝓝[Icc (θ₁ - η) (θ₁ + η)] θ₁ :=
                (hτ_cont θ₁ ⟨by linarith, by linarith⟩) (hU.mem_nhds hτU)
              rw [Metric.mem_nhdsWithin_iff] at hnhd
              obtain ⟨δ, hδ, hδ_sub⟩ := hnhd
              let t := θ₁ + min (δ / 2) ((s_loc - θ₁) / 2)
              have hmin_pos : 0 < min (δ / 2) ((s_loc - θ₁) / 2) :=
                lt_min (half_pos hδ) (by dsimp [s_loc, y] at *; linarith)
              have ht_Ioc : t ∈ Ioc θ₁ s_loc := ⟨by dsimp [t]; linarith,
                by dsimp [t]; linarith [min_le_right (δ / 2) ((s_loc - θ₁) / 2)]⟩
              have ht_Icc : t ∈ Icc (θ₁ - η) (θ₁ + η) :=
                ⟨by linarith [ht_Ioc.1], by dsimp [s_loc, y] at *; linarith [ht_Ioc.2, hs.2]⟩
              have ht_ball : t ∈ Metric.ball θ₁ δ := by
                rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by dsimp [t]; linarith)]
                dsimp [t]; linarith [min_le_left (δ / 2) ((s_loc - θ₁) / 2)]
              exact ⟨τ t, hδ_sub ⟨ht_ball, ht_Icc⟩, ⟨t, ht_Ioc, rfl⟩⟩
            exact (isCompact_Icc.image Circle.exp.continuous).isClosed.closure_subset_iff.mpr
              (hIoc_sub.trans (Set.image_mono Ioo_subset_Icc_self)) hcl
          have hliftC_bot : liftC (τ θ₁) = expCyl (u, y) := by
            have h1 := hτ_eq θ₁ ⟨by linarith, by linarith⟩
            dsimp [liftC]; rw [h1.1, he1_v, h1.2]
            congr 1; exact Prod.ext rfl (by dsimp [y]; push_cast; ring)
          exact h_sph_eq (hγ_rng ▸ ⟨τ θ₁, hτ_bot_in, hliftC_bot⟩)
      · right
        dsimp only at heq
        have hr_pos : 0 < r := hr_bigon_pos.trans_le hr.1
        have h1 : expCyl (u, s) / (‖expCyl (u, s)‖ : ℂ) = (Circle.exp b : ℂ) := by
          rw [← heq, norm_smul, Real.norm_of_nonneg hr_pos.le, Circle.norm_coe, mul_one,
            Complex.real_smul, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
        rw [expCyl_div_norm] at h1; exact Subtype.ext h1
    · rintro (rfl | rfl)
      · rcases le_or_gt s y with hle | hgt
        · exact Or.inl (Or.inl ⟨Real.exp s,
            ⟨Real.exp_le_exp.mpr (by linarith [hs.1]), Real.exp_le_exp.mpr hle⟩,
            (expCyl_def (Circle.exp a, s)).symm⟩)
        · exact Or.inl (Or.inr
            (hcollar_above_in_α a (Or.inl rfl) s ⟨hgt, by linarith [hs.2]⟩))
      · rcases le_or_gt s y with hle | hgt
        · exact Or.inr ⟨Real.exp s,
            ⟨Real.exp_le_exp.mpr (by linarith [hs.1]), Real.exp_le_exp.mpr hle⟩,
            (expCyl_def (Circle.exp b, s)).symm⟩
        · exact Or.inl (Or.inr
            (hcollar_above_in_α b (Or.inr rfl) s ⟨hgt, by linarith [hs.2]⟩))
  refine ⟨C', F', ⟨Ψ, rfl⟩, ?_, ?_⟩
  · refine hasUniformCollar_iff.mpr ⟨hF_fin.sdiff, η / 8, by positivity, by linarith, ?_⟩
    ext ⟨u, v⟩; simp only [mem_inter_iff, mem_prod, mem_univ, true_and]
    constructor
    · rintro ⟨hC', θ, hθ, rfl⟩
      refine ⟨?_, θ, hθ, rfl⟩
      let s : ℝ := θ + k_max * (2 * π)
      have hsL : s ∈ Icc (y - η / 8) (y + η / 8) := by
        dsimp [s, y]; constructor <;> linarith [hθ.1, hθ.2]
      have hzL : expCyl (u, s) ∈ L := by
        rw [mem_closedAnnulus_iff, norm_expCyl]
        exact ⟨Real.exp_le_exp.mpr hsL.1, Real.exp_le_exp.mpr hsL.2⟩
      have hcov : torusPlaneCover (expCyl (u, s)) = (u, Circle.exp θ) := by
        rw [torusPlaneCover_expCyl, torusCover_def]
        refine Prod.ext rfl ?_
        dsimp [s]; rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
      have hdiff := (hC'_iff_L (expCyl (u, s)) hzL).mp (hcov.symm ▸ hC')
      have huF : u ∈ F := by
        have h2 : (u, Circle.exp θ) ∈ C := hcov ▸ hdiff.1.1.2
        have h3 : (u, Circle.exp θ) ∈
            C ∩ ((Set.univ : Set Circle) ×ˢ (Circle.exp '' Icc (θ₁ - η) (θ₁ + η))) :=
          ⟨h2, ⟨mem_univ _, θ, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, rfl⟩⟩
        rw [hcol_eq] at h3; exact h3.1
      exact ⟨huF, fun hpair ↦ hdiff.1.2 ((hαext_L u s hsL).mpr hpair)⟩
    · rintro ⟨⟨huF, hu_not⟩, θ, hθ, rfl⟩
      refine ⟨?_, θ, hθ, rfl⟩
      let s : ℝ := θ + k_max * (2 * π)
      have hsL : s ∈ Icc (y - η / 8) (y + η / 8) := by
        dsimp [s, y]; constructor <;> linarith [hθ.1, hθ.2]
      have hzL : expCyl (u, s) ∈ L := by
        rw [mem_closedAnnulus_iff, norm_expCyl]
        exact ⟨Real.exp_le_exp.mpr hsL.1, Real.exp_le_exp.mpr hsL.2⟩
      have hcov : torusPlaneCover (expCyl (u, s)) = (u, Circle.exp θ) := by
        rw [torusPlaneCover_expCyl, torusCover_def]
        refine Prod.ext rfl ?_
        dsimp [s]; rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
      rw [← hcov, hC'_iff_L (expCyl (u, s)) hzL]
      have hzU : expCyl (u, s) ∈ U_strip := by
        rw [mem_openAnnulus_iff, norm_expCyl]
        exact ⟨Real.exp_lt_exp.mpr (by linarith [hsL.1]),
          Real.exp_lt_exp.mpr (by linarith [hsL.2, Real.pi_pos])⟩
      have hC_mem : (u, Circle.exp θ) ∈ C := by
        have h3 : (u, Circle.exp θ) ∈ F ×ˢ (Circle.exp '' Icc (θ₁ - η) (θ₁ + η)) :=
          ⟨huF, θ, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, rfl⟩
        rw [← hcol_eq] at h3; exact h3.1
      exact ⟨⟨⟨hzU, show torusPlaneCover (expCyl (u, s)) ∈ C by rwa [hcov]⟩,
        fun hα ↦ hu_not ((hαext_L u s hsL).mp hα)⟩, hzL⟩
  · exact Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
      ⟨sdiff_subset, fun heq ↦ (heq ▸ haF).2 (Or.inl rfl)⟩) hF_fin

/-- Strong induction on `F.ncard`: any essential simple closed curve on `Circle × Circle` with
nonzero horizontal degree, zero vertical degree, and `HasUniformCollar C θ₁ F` is ambiently
isotopic to `torusMeridianCurve`. -/
private lemma isAmbientlyIsotopicSet_torusMeridianCurve_of_uniformCollar :
    ∀ (n : ℕ) (C : Set (Circle × Circle)) (θ₁ : ℝ) (F : Set Circle),
      IsEssentialSimpleClosedCurve C →
      (∃ e : Circle ≃ₜ C,
        (⟨fun u ↦ (e u).1.1,
          continuous_fst.comp (continuous_subtype_val.comp e.continuous)⟩ :
          C(Circle, Circle)).circleDegree ≠ 0 ∧
        (⟨fun u ↦ (e u).1.2,
          continuous_snd.comp (continuous_subtype_val.comp e.continuous)⟩ :
          C(Circle, Circle)).circleDegree = 0) →
      HasUniformCollar C θ₁ F → F.ncard ≤ n →
      IsAmbientlyIsotopicSet C torusMeridianCurve := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro C θ₁ F hC ⟨e, hg₁, hg₂⟩ hcol hcard
    by_cases hF_ne : F.Nonempty
    · obtain ⟨C', F', hIso, hcol', hlt⟩ :=
        exists_bigon_reduction_step e hg₁ hg₂ hcol hF_ne
      obtain ⟨e', hg₁', hg₂'⟩ := exists_homeo_circleDegree_of_ambientIsotopic hIso e
      have hC' : IsEssentialSimpleClosedCurve C' := by
        obtain ⟨Φ, rfl⟩ := hIso; exact hC.image Φ.finalHomeomorph
      exact hIso.trans (ih F'.ncard (lt_of_lt_of_le hlt hcard) C' θ₁ F' hC'
        ⟨e', hg₁'.symm ▸ hg₁, hg₂'.trans hg₂⟩ hcol' le_rfl)
    · rw [Set.not_nonempty_iff_eq_empty] at hF_ne
      obtain ⟨-, η, hη, -, hcol_eq⟩ := hasUniformCollar_iff.mp hcol
      have hdisj : Disjoint C ((Set.univ : Set Circle) ×ˢ {Circle.exp θ₁}) := by
        rw [Set.disjoint_left]; rintro ⟨u, v⟩ hC_mem ⟨-, rfl⟩
        have h1 : (u, Circle.exp θ₁) ∈
            C ∩ ((Set.univ : Set Circle) ×ˢ (Circle.exp '' Icc (θ₁ - η) (θ₁ + η))) :=
          ⟨hC_mem, ⟨mem_univ _, θ₁, ⟨by linarith, by linarith⟩, rfl⟩⟩
        rw [hcol_eq, hF_ne, empty_prod] at h1; exact h1
      exact isAmbientlyIsotopicSet_torusMeridianCurve_of_disjoint hC hdisj

end BigonReduction

/-! ### Section 3: Main Classification and Pants-Graph Connectivity Theorems -/

section MainTheorems

/-- **Classification of essential simple closed curves on the two-torus**: every essential simple
closed curve on `Circle × Circle` is ambiently isotopic to `torusLinearCurve v` for some
primitive integer slope `v : PrimitiveSlope`. -/
theorem exists_primitiveSlope_ambientIsotopic_torusLinearCurve
    {C : Set (Circle × Circle)} (hC : IsEssentialSimpleClosedCurve C) :
    ∃ v : PrimitiveSlope, IsAmbientlyIsotopicSet C (torusLinearCurve v) := by
  obtain ⟨v, A, e₁, hA_mer, hg₁, hg₂⟩ := exists_gl_slope_zero_of_isEssential hC
  obtain ⟨C₁', θ₁, F, hIso1, hcol⟩ := exists_tamed_brick_curve e₁ hg₁ hg₂
  obtain ⟨e₁', hg₁', hg₂'⟩ := exists_homeo_circleDegree_of_ambientIsotopic hIso1 e₁
  have hC₁ : IsEssentialSimpleClosedCurve (A⁻¹.torusHomeomorph '' C) :=
    hC.image A⁻¹.torusHomeomorph
  have hC₁' : IsEssentialSimpleClosedCurve C₁' := by
    obtain ⟨Φ, rfl⟩ := hIso1; exact hC₁.image Φ.finalHomeomorph
  have hIso_mer : IsAmbientlyIsotopicSet (A⁻¹.torusHomeomorph '' C) torusMeridianCurve :=
    hIso1.trans (isAmbientlyIsotopicSet_torusMeridianCurve_of_uniformCollar F.ncard
      C₁' θ₁ F hC₁' ⟨e₁', hg₁'.symm ▸ hg₁, hg₂'.trans hg₂⟩ hcol le_rfl)
  refine ⟨v, ?_⟩
  have hpush := hIso_mer.image A.torusHomeomorph
  have hleft : A.torusHomeomorph '' (A⁻¹.torusHomeomorph '' C) = C := by
    rw [← Set.image_comp]; ext x; simp only [mem_image, Function.comp_apply]
    have hcomp :
        ∀ y : Circle × Circle, A.torusHomeomorph (A⁻¹.torusHomeomorph y) = y := fun y ↦ by
      have h1 : (A * A⁻¹).torusHomeomorph y = A.torusHomeomorph (A⁻¹.torusHomeomorph y) := by
        rw [Matrix.GeneralLinearGroup.torusHomeomorph_mul]; rfl
      rw [← h1, mul_inv_cancel, Matrix.GeneralLinearGroup.torusHomeomorph_one]; rfl
    exact ⟨fun ⟨y, hy, hyeq⟩ ↦ by rw [hcomp y] at hyeq; exact hyeq ▸ hy,
      fun hx ↦ ⟨x, hx, hcomp x⟩⟩
  rwa [hleft, hA_mer] at hpush

/-- Every ambient-isotopy class of essential simple closed curves on `Circle × Circle` is
represented by a primitive-slope linear torus curve. -/
theorem surjective_torusLinearCurveClass : Function.Surjective torusLinearCurveClass := by
  intro α
  obtain ⟨C, hC, rfl⟩ := EssentialCurveClass.mk_surjective α
  obtain ⟨v, hIso⟩ := exists_primitiveSlope_ambientIsotopic_torusLinearCurve hC
  exact ⟨v, (torusLinearCurveClass_def v).trans
    (EssentialCurveClass.mk_eq_mk_iff.mpr hIso.symm)⟩

/-- **Singleton maximality on the two-torus**: every disjoint curve system on `Circle × Circle`
has cardinality at most `1`. -/
theorem card_le_one_of_isDisjointCurveSystem_torus
    {P : Finset (EssentialCurveClass (Circle × Circle))} (hP : IsDisjointCurveSystem P) :
    P.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro α hα β hβ
  by_contra hne
  obtain ⟨rep, hrep, hdisj⟩ := hP
  obtain ⟨hCα, hmα⟩ := hrep ⟨α, hα⟩
  obtain ⟨hCβ, hmβ⟩ := hrep ⟨β, hβ⟩
  obtain ⟨v, Φ, hΦ⟩ := exists_primitiveSlope_ambientIsotopic_torusLinearCurve hCα
  let A : GL (Fin 2) ℤ :=
    Matrix.GeneralLinearGroup.mk''
      !![v.1.1, -Int.gcdB v.1.1 v.1.2; v.1.2, Int.gcdA v.1.1 v.1.2] <| by
        have h := Int.gcd_eq_gcd_ab v.1.1 v.1.2; rw [v.2, Nat.cast_one] at h
        rw [Matrix.det_fin_two_of,
          show v.1.1 * Int.gcdA v.1.1 v.1.2 - (-Int.gcdB v.1.1 v.1.2) * v.1.2 = 1 by linarith]
        exact isUnit_one
  have hA_mer : A.torusHomeomorph '' torusMeridianCurve = torusLinearCurve v := by
    ext z; simp only [mem_image, mem_torusMeridianCurve_iff, mem_torusLinearCurve_iff]
    exact ⟨fun ⟨⟨a, _⟩, hb, hz⟩ ↦ ⟨a, by
        subst hb; rw [← hz, Matrix.GeneralLinearGroup.torusHomeomorph_apply]; simp [A]⟩,
      fun ⟨a, hz⟩ ↦ ⟨(a, 1), rfl, by
        rw [← hz, Matrix.GeneralLinearGroup.torusHomeomorph_apply]; simp [A]⟩⟩
  let h : (Circle × Circle) ≃ₜ (Circle × Circle) :=
    Φ.finalHomeomorph.trans A⁻¹.torusHomeomorph
  have hhα : h '' rep ⟨α, hα⟩ = torusMeridianCurve := by
    rw [show (h : Circle × Circle → Circle × Circle) =
      A⁻¹.torusHomeomorph ∘ Φ.finalHomeomorph from rfl, Set.image_comp, hΦ, ← hA_mer,
      ← Set.image_comp]
    ext x; simp only [mem_image, Function.comp_apply]
    have hcomp :
        ∀ y : Circle × Circle, A⁻¹.torusHomeomorph (A.torusHomeomorph y) = y := fun y ↦ by
      have h1 : (A⁻¹ * A).torusHomeomorph y = A⁻¹.torusHomeomorph (A.torusHomeomorph y) := by
        rw [Matrix.GeneralLinearGroup.torusHomeomorph_mul]; rfl
      rw [← h1, inv_mul_cancel, Matrix.GeneralLinearGroup.torusHomeomorph_one]; rfl
    exact ⟨fun ⟨y, hy, hyeq⟩ ↦ by rw [hcomp y] at hyeq; exact hyeq ▸ hy,
      fun hx ↦ ⟨x, hx, hcomp x⟩⟩
  have hdisj_h :
      Disjoint (h '' rep ⟨β, hβ⟩) ((Set.univ : Set Circle) ×ˢ {(1 : Circle)}) := by
    have hmer : ((Set.univ : Set Circle) ×ˢ {(1 : Circle)}) = torusMeridianCurve := by
      ext ⟨u, w⟩; simp [mem_torusMeridianCurve_iff]
    rw [hmer, ← hhα]
    exact Set.disjoint_image_of_injective h.injective
      (hdisj (fun heq ↦ hne (congrArg Subtype.val heq).symm))
  have hIso_h : IsAmbientlyIsotopicSet (h '' rep ⟨β, hβ⟩) (h '' rep ⟨α, hα⟩) := by
    rw [hhα]
    exact isAmbientlyIsotopicSet_torusMeridianCurve_of_disjoint (hCβ.image h) hdisj_h
  have hIso_back : IsAmbientlyIsotopicSet (rep ⟨β, hβ⟩) (rep ⟨α, hα⟩) := by
    have h1 := hIso_h.image h.symm
    simpa [Set.image_image] using h1
  exact hne (hmα.symm.trans ((EssentialCurveClass.mk_eq_mk_iff.mpr hIso_back.symm).trans hmβ))

/-- **Unconditional connectivity of the Hatcher--Thurston pants graph of the two-torus**:
`pantsGraph (Circle × Circle)` is connected under standard Lean axioms. -/
theorem connected_pantsGraph_torus_pure : (pantsGraph (Circle × Circle)).Connected := by
  let toPants (v : PrimitiveSlope) : PantsDecomposition (Circle × Circle) :=
    ⟨{torusLinearCurveClass v}, isDisjointCurveSystem_singleton _, fun Q hQ hsub ↦
      (Finset.eq_of_subset_of_card_le hsub
        (by simpa using card_le_one_of_isDisjointCurveSystem_torus hQ)).symm⟩
  have hsurj :
      ∀ P : PantsDecomposition (Circle × Circle), ∃ v : PrimitiveSlope, P = toPants v := by
    intro P
    have hle : P.1.card ≤ 1 := card_le_one_of_isDisjointCurveSystem_torus P.2.1
    have hne : P.1.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have heq := P.2.2 {torusMeridianClass} (isDisjointCurveSystem_singleton _)
        (by rw [hempty]; exact Finset.empty_subset _)
      exact Finset.singleton_ne_empty torusMeridianClass (heq.trans hempty)
    obtain ⟨α, hα⟩ := Finset.card_eq_one.mp (le_antisymm hle (Finset.card_pos.mpr hne))
    obtain ⟨v, rfl⟩ := surjective_torusLinearCurveClass α
    exact ⟨v, Subtype.ext hα⟩
  have hmap_adj : ∀ {u w : PrimitiveSlope},
      fareyGraph.Adj u w → (pantsGraph (Circle × Circle)).Adj (toPants u) (toPants w) := by
    intro u w hadj
    have hgi : geomIntersectionNum (torusLinearCurveClass u) (torusLinearCurveClass w) = 1 :=
      geomIntersectionNum_torusLinearCurveClass_eq_one hadj
    have hne : torusLinearCurveClass u ≠ torusLinearCurveClass w := by
      intro heq
      let A : GL (Fin 2) ℤ :=
        Matrix.GeneralLinearGroup.mk''
          !![u.1.1, -Int.gcdB u.1.1 u.1.2; u.1.2, Int.gcdA u.1.1 u.1.2] <| by
            have h := Int.gcd_eq_gcd_ab u.1.1 u.1.2; rw [u.2, Nat.cast_one] at h
            rw [Matrix.det_fin_two_of,
              show u.1.1 * Int.gcdA u.1.1 u.1.2 - (-Int.gcdB u.1.1 u.1.2) * u.1.2 = 1 by
                linarith]
            exact isUnit_one
      have hu : EssentialCurveClass.congr A.torusHomeomorph torusMeridianClass =
          torusLinearCurveClass u :=
        torusLinearCurveClass_eq_congr A (by simp [A]) (by simp [A])
      have hself :
          geomIntersectionNum (torusLinearCurveClass u) (torusLinearCurveClass u) = 0 := by
        rw [← hu, geomIntersectionNum_congr]; exact geomIntersectionNum_torusMeridian_self
      rw [← heq, hself] at hgi; exact zero_ne_one hgi
    rw [pantsGraph_adj]; left
    rw [isPantsSMove_iff]
    refine ⟨torusLinearCurveClass u, Finset.mem_singleton_self _,
      torusLinearCurveClass w, Finset.mem_singleton_self _, hne, fun γ ↦ ?_, hgi⟩
    change (γ ∈ ({torusLinearCurveClass u} : Finset _) ∧ γ ≠ torusLinearCurveClass u) ↔
      (γ ∈ ({torusLinearCurveClass w} : Finset _) ∧ γ ≠ torusLinearCurveClass w)
    simp
  refine @SimpleGraph.Connected.mk _ _ (fun P Q ↦ ?_) ⟨toPants ⟨(1, 0), by decide⟩⟩
  obtain ⟨u, rfl⟩ := hsurj P
  obtain ⟨w, rfl⟩ := hsurj Q
  obtain ⟨walk⟩ := connected_fareyGraph u w
  exact ⟨walk.map ⟨toPants, fun h ↦ hmap_adj h⟩⟩

end MainTheorems

end TopologicalSpace

end
