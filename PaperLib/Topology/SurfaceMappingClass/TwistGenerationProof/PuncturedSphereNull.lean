module

public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.PuncturedSpherePi1

import PaperLib.AlgebraicTopology.Sphere.Degree
import PaperLib.Topology.Homeomorph.Gluing
import PaperLib.Topology.SurfaceMappingClass.AlexanderSeam
import PaperLib.Topology.SurfaceMappingClass.AnnulusTheorem
import PaperLib.Topology.SurfaceMappingClass.BaseCases
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Topology.Compactification.OnePoint.Sphere
import TauCeti.Analysis.InnerProductSpace.Sphere.Stereographic
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import TauCeti.Topology.Homotopy.AmbientIsotopyConj
import TauCeti.Topology.Homotopy.Isotopy.Alexander

/-!
# Point-Pushing Cancellation on the Punctured Sphere

Proves `TopologicalSpace.exists_ambientIsotopy_fix_point_of_nullhomotopic_trace`: lifting an
ambient isotopy of `OnePoint ℂ` fixing a finite set `F` pointwise and having null-homotopic trace
at `p ∉ F` in `Fᶜ` to an ambient isotopy with the same final homeomorphism that fixes
`insert p F` pointwise for all `t ∈ I`.

## Main declarations

- `TopologicalSpace.exists_ambientIsotopy_fix_point_of_nullhomotopic_trace`
-/

public section

noncomputable section

open Filter Metric Real Set Topology Complex Function
open scoped OnePoint unitInterval InnerProductSpace

namespace TopologicalSpace

/-! ### 1. Point-Pushing Loop Cancellation on `ℂ \ S` -/

section PointPushCancel

private def mkAmbientIsotopy {X : Type*} [TopologicalSpace X] (F G : I × X → X)
    (hF : Continuous F) (hG : Continuous G)
    (hGF : ∀ t x, G (t, F (t, x)) = x) (hFG : ∀ t x, F (t, G (t, x)) = x)
    (h0 : ∀ x, F (0, x) = x) : TauCeti.AmbientIsotopy X where
  toFun := F; continuous_toFun := hF; map_zero_left' := h0
  isHomeomorph_total' :=
    ({ toFun := fun p : I × X ↦ (p.1, F p), invFun := fun p : I × X ↦ (p.1, G p)
       left_inv := fun ⟨t, x⟩ ↦ Prod.ext rfl (hGF t x)
       right_inv := fun ⟨t, x⟩ ↦ Prod.ext rfl (hFG t x)
       continuous_toFun := continuous_fst.prodMk hF
       continuous_invFun := continuous_fst.prodMk hG } : (I × X) ≃ₜ (I × X)).isHomeomorph

private def pushSliceLoopOnePoint (c v : C(I, ℂ)) {r : ℝ} (hr : 0 < r)
    (hv : ∀ t : I, ‖v t‖ < r) (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
    {L : C(I × OnePoint ℂ, OnePoint ℂ) //
      (∀ t : I, IsHomeomorph fun x => L (t, x)) ∧
      (∀ x : OnePoint ℂ, L (0, x) = x) ∧
      (∀ x : OnePoint ℂ, L (1, x) = x) ∧
      (∀ t : I, L (t, OnePoint.infty) = OnePoint.infty) ∧
      (∀ (t : I) (z : ℂ), r ≤ dist z (c t) → L (t, (z : OnePoint ℂ)) = (z : OnePoint ℂ)) ∧
      (∀ t : I, L (t, (c t : OnePoint ℂ)) = ((c t + v t : ℂ) : OnePoint ℂ))} := by
  let fℂ : I × ℂ → ℂ := fun p => p.2 + max (1 - ‖p.2 - c p.1‖ / r) 0 • v p.1
  have hfℂ_cont : Continuous fℂ := by unfold fℂ; fun_prop
  have hfℂ_eq (t : I) (z : ℂ) : fℂ (t, z) = Homeomorph.normedBallPush (c t) hr (hv t) z := by
    simp [fℂ, Homeomorph.normedBallPush_apply]
  let Lfun : I × OnePoint ℂ → OnePoint ℂ := fun p =>
    OnePoint.elim p.2 OnePoint.infty fun z => (fℂ (p.1, z) : OnePoint ℂ)
  have hL_cont : Continuous Lfun := by
    obtain ⟨Rc, hRc⟩ := (isCompact_range c.continuous).isBounded.subset_closedBall (0 : ℂ)
    let M : ℝ := max Rc 0 + r + 1
    have hfℂ_fix : ∀ (t : I) (z : ℂ), M ≤ ‖z‖ → fℂ (t, z) = z := fun t z hz => by
      have hct : ‖c t‖ ≤ Rc := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hRc ⟨t, rfl⟩
      have hdist : r ≤ dist z (c t) := by
        rw [dist_eq_norm]
        have h1 : ‖z‖ - ‖c t‖ ≤ ‖z - c t‖ := by linarith [norm_sub_norm_le z (c t)]
        have : r ≤ ‖z‖ - ‖c t‖ := by linarith [le_max_left Rc 0]
        linarith
      rw [hfℂ_eq]
      exact Homeomorph.normedBallPush_of_le_dist hr (hv t) hdist
    rw [continuous_iff_continuousAt]; rintro ⟨t₀, w₀⟩
    induction w₀ using OnePoint.rec with
    | coe z₀ =>
      have hemb : IsOpenEmbedding (Prod.map (id : I → I) ((↑) : ℂ → OnePoint ℂ)) :=
        IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
      refine (hemb.continuousAt_iff (x := (t₀, z₀))).mp ?_
      rw [show Lfun ∘ Prod.map (id : I → I) ((↑) : ℂ → OnePoint ℂ) =
          fun p : I × ℂ => (fℂ p : OnePoint ℂ) from funext fun ⟨_, _⟩ => rfl]
      exact (OnePoint.continuous_coe.comp hfℂ_cont).continuousAt
    | infty =>
      have hV : ((↑) : ℂ → OnePoint ℂ) '' (closedBall (0 : ℂ) M)ᶜ ∪ {OnePoint.infty} ∈
          𝓝 (OnePoint.infty : OnePoint ℂ) :=
        OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨isClosed_closedBall, isCompact_closedBall 0 M⟩
      refine continuous_snd.continuousAt.congr ?_
      filter_upwards [prod_mem_nhds Filter.univ_mem hV] with ⟨t, x⟩ ⟨_, hx⟩
      induction x using OnePoint.rec with
      | infty => rfl
      | coe z =>
        have hzM : M < ‖z‖ := by
          rcases hx with ⟨z', hz', heq⟩ | hinf
          · rw [OnePoint.coe_injective heq] at hz'
            simpa [Metric.mem_closedBall, dist_zero_right] using hz'
          · exact absurd hinf (OnePoint.coe_ne_infty z)
        exact (congrArg ((↑) : ℂ → OnePoint ℂ) (hfℂ_fix t z hzM.le)).symm
  let L : C(I × OnePoint ℂ, OnePoint ℂ) := ⟨Lfun, hL_cont⟩
  have hslice : ∀ t : I, IsHomeomorph fun x => L (t, x) := fun t => by
    let heqv : OnePoint ℂ ≃ OnePoint ℂ :=
      { toFun := fun x => L (t, x)
        invFun := fun x => OnePoint.elim x OnePoint.infty fun z =>
          ((Homeomorph.normedBallPush (c t) hr (hv t)).symm z : OnePoint ℂ)
        left_inv := fun x => by
          induction x using OnePoint.rec with
          | infty => rfl
          | coe z =>
            change OnePoint.elim (fℂ (t, z) : OnePoint ℂ) OnePoint.infty _ = _
            rw [OnePoint.elim_some, hfℂ_eq, Homeomorph.symm_apply_apply]
        right_inv := fun x => by
          induction x using OnePoint.rec with
          | infty => rfl
          | coe z =>
            change L (t, ((Homeomorph.normedBallPush (c t) hr (hv t)).symm z : OnePoint ℂ)) = _
            change (fℂ (t, (Homeomorph.normedBallPush (c t) hr (hv t)).symm z) : OnePoint ℂ) = _
            rw [hfℂ_eq, Homeomorph.apply_symm_apply] }
    have hcont : Continuous ⇑heqv := by
      change Continuous (fun x => L (t, x))
      exact L.continuous.comp (continuous_const.prodMk continuous_id)
    exact (Continuous.homeoOfEquivCompactToT2 (f := heqv) hcont).isHomeomorph
  refine ⟨L, hslice, fun x => ?_, fun x => ?_, fun _ => rfl, fun t z hz => ?_, fun t => ?_⟩
  · induction x using OnePoint.rec with
    | infty => rfl
    | coe z => change (fℂ (0, z) : OnePoint ℂ) = _; simp [fℂ, hv0]
  · induction x using OnePoint.rec with
    | infty => rfl
    | coe z => change (fℂ (1, z) : OnePoint ℂ) = _; simp [fℂ, hv1]
  · change (fℂ (t, z) : OnePoint ℂ) = _
    rw [hfℂ_eq, Homeomorph.normedBallPush_of_le_dist hr (hv t) hz]
  · change (fℂ (t, c t) : OnePoint ℂ) = _
    rw [hfℂ_eq, Homeomorph.normedBallPush_center]

private def compLoopAmbientIsotopy (Φ : TauCeti.AmbientIsotopy (OnePoint ℂ))
    (L : C(I × OnePoint ℂ, OnePoint ℂ))
    (hslice : ∀ t : I, IsHomeomorph fun x => L (t, x))
    (h0 : ∀ x, L (0, x) = x) (h1 : ∀ x, L (1, x) = x) :
    {Ψ : TauCeti.AmbientIsotopy (OnePoint ℂ) //
      Ψ.finalHomeomorph = Φ.finalHomeomorph ∧
      ∀ (t : I) (x : OnePoint ℂ), Ψ.toContinuousMap (t, x) = L (t, Φ.toContinuousMap (t, x))} := by
  let Ftot : I × OnePoint ℂ → I × OnePoint ℂ := fun p => (p.1, L (p.1, Φ.toContinuousMap p))
  have hF_cont : Continuous Ftot :=
    continuous_fst.prodMk (L.continuous.comp (continuous_fst.prodMk Φ.continuous))
  have hF_bij : Function.Bijective Ftot := by
    constructor
    · rintro ⟨t₁, x₁⟩ ⟨t₂, x₂⟩ h
      obtain ⟨rfl, hx⟩ := Prod.ext_iff.mp h
      exact Prod.ext rfl ((Φ.isHomeomorph_apply t₁).injective ((hslice t₁).injective hx))
    · rintro ⟨t, y⟩
      obtain ⟨w, hw⟩ := (hslice t).surjective y
      obtain ⟨x, hx⟩ := (Φ.isHomeomorph_apply t).surjective w
      exact ⟨(t, x), Prod.ext rfl (by simp [Ftot, hx, hw])⟩
  have hF_homeo : IsHomeomorph Ftot :=
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ftot hF_bij) hF_cont).isHomeomorph
  let Ψ : TauCeti.AmbientIsotopy (OnePoint ℂ) :=
    { toFun := fun p => L (p.1, Φ.toContinuousMap p)
      continuous_toFun := L.continuous.comp (continuous_fst.prodMk Φ.continuous)
      isHomeomorph_total' := hF_homeo
      map_zero_left' := fun x => by simp [h0] }
  refine ⟨Ψ, Homeomorph.ext fun x => ?_, fun t x => rfl⟩
  rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
    TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
  exact h1 (Φ.toContinuousMap (1, x))

private theorem exists_ambientIsotopy_fix_point_of_nullhomotopic_trace_complex
    (S : Finset ℂ) {p : ℂ} (hpS : p ∉ S)
    (Φ : TauCeti.AmbientIsotopy (OnePoint ℂ))
    (hΦ_inf : ∀ t : I, Φ.toContinuousMap (t, OnePoint.infty) = OnePoint.infty)
    (hΦ_S : ∀ t : I, ∀ s ∈ S, Φ.toContinuousMap (t, (s : OnePoint ℂ)) = (s : OnePoint ℂ))
    (hΦ_p : Φ.finalHomeomorph (p : OnePoint ℂ) = (p : OnePoint ℂ))
    (hnull : Path.Homotopic
      ({ toFun := fun t => ⟨(OnePoint.ne_infty_iff_exists.mp (fun h => OnePoint.coe_ne_infty p
            ((Φ.isHomeomorph_apply t).injective (h.trans (hΦ_inf t).symm)))).choose,
          fun hs => by
            have hspec := (OnePoint.ne_infty_iff_exists.mp (fun h => OnePoint.coe_ne_infty p
              ((Φ.isHomeomorph_apply t).injective (h.trans (hΦ_inf t).symm)))).choose_spec
            have heq := (Φ.isHomeomorph_apply t).injective
              (hspec.symm.trans (hΦ_S t _ (Finset.mem_coe.mp hs)).symm)
            exact hpS (OnePoint.coe_injective heq ▸ Finset.mem_coe.mp hs)⟩
         continuous_toFun := by
           refine Continuous.subtype_mk ?_ _
           rw [OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff]
           have hcomp : ((↑) : ℂ → OnePoint ℂ) ∘ (fun t : I =>
               (OnePoint.ne_infty_iff_exists.mp (fun h => OnePoint.coe_ne_infty p
                 ((Φ.isHomeomorph_apply t).injective (h.trans (hΦ_inf t).symm)))).choose) =
               fun t => Φ.toContinuousMap (t, (p : OnePoint ℂ)) :=
             funext fun t => (OnePoint.ne_infty_iff_exists.mp (fun h => OnePoint.coe_ne_infty p
               ((Φ.isHomeomorph_apply t).injective (h.trans (hΦ_inf t).symm)))).choose_spec
           rw [hcomp]
           exact Φ.continuous.comp (continuous_id.prodMk continuous_const)
         source' := Subtype.ext (OnePoint.coe_injective (by
           have hspec := (OnePoint.ne_infty_iff_exists.mp (fun h => OnePoint.coe_ne_infty p
             ((Φ.isHomeomorph_apply 0).injective (h.trans (hΦ_inf 0).symm)))).choose_spec
           rw [hspec, Φ.map_zero_left]))
         target' := Subtype.ext (OnePoint.coe_injective (by
           have hspec := (OnePoint.ne_infty_iff_exists.mp (fun h => OnePoint.coe_ne_infty p
             ((Φ.isHomeomorph_apply 1).injective (h.trans (hΦ_inf 1).symm)))).choose_spec
           rw [hspec, ← TauCeti.AmbientIsotopy.final_apply,
             ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, hΦ_p])) } :
        Path (⟨p, Finset.mem_coe.not.mpr hpS⟩ : ↥((S : Set ℂ)ᶜ)) _)
      (Path.refl _)) :
    ∃ Ψ : TauCeti.AmbientIsotopy (OnePoint ℂ),
      Ψ.finalHomeomorph = Φ.finalHomeomorph ∧
      (∀ t : I, Ψ.toContinuousMap (t, OnePoint.infty) = OnePoint.infty) ∧
      (∀ t : I, ∀ s ∈ S, Ψ.toContinuousMap (t, (s : OnePoint ℂ)) = (s : OnePoint ℂ)) ∧
      (∀ t : I, Ψ.toContinuousMap (t, (p : OnePoint ℂ)) = (p : OnePoint ℂ)) := by
  obtain ⟨H⟩ := hnull
  let Hc : C(I × I, ℂ) := ⟨fun q => (H q : ℂ), continuous_subtype_val.comp H.continuous⟩
  have hH_src : ∀ t : I, (Hc (0, t) : OnePoint ℂ) = Φ.toContinuousMap (t, (p : OnePoint ℂ)) :=
    fun t => by
      have h0 : (H (0, t) : ℂ) = (OnePoint.ne_infty_iff_exists.mp (fun h => OnePoint.coe_ne_infty p
          ((Φ.isHomeomorph_apply t).injective (h.trans (hΦ_inf t).symm)))).choose :=
        congrArg Subtype.val (H.apply_zero t)
      change ((H (0, t) : ℂ) : OnePoint ℂ) = _
      rw [h0]
      exact (OnePoint.ne_infty_iff_exists.mp (fun h => OnePoint.coe_ne_infty p
        ((Φ.isHomeomorph_apply t).injective (h.trans (hΦ_inf t).symm)))).choose_spec
  have hH_tgt : ∀ t : I, Hc (1, t) = p := fun t => by
    change (H (1, t) : ℂ) = p
    have h1 : H (1, t) = Path.refl (⟨p, Finset.mem_coe.not.mpr hpS⟩ : ↥((S : Set ℂ)ᶜ)) t :=
      H.apply_one t
    rw [h1]; rfl
  have hH_0 : ∀ s : I, Hc (s, 0) = p := fun s => by
    change (H (s, 0) : ℂ) = p
    rw [H.source s]
  have hH_1 : ∀ s : I, Hc (s, 1) = p := fun s => by
    change (H (s, 1) : ℂ) = p
    rw [H.target s]
  have hS_dist : ∃ r : ℝ, 0 < r ∧ ∀ (q : I × I), ∀ s ∈ S, r ≤ dist s (Hc q) := by
    by_cases hSne : S.Nonempty
    · have hK : IsCompact ((univ : Set (I × I)) ×ˢ (S : Set ℂ)) :=
        isCompact_univ.prod S.finite_toSet.isCompact
      have hne : ((univ : Set (I × I)) ×ˢ (S : Set ℂ)).Nonempty :=
        ⟨((0, 0), hSne.choose), ⟨trivial, hSne.choose_spec⟩⟩
      obtain ⟨⟨q₀, s₀⟩, hqs₀, hmin⟩ := hK.exists_isMinOn hne
        ((continuous_snd.dist (Hc.continuous.comp continuous_fst))).continuousOn
      have hpos : 0 < dist s₀ (Hc q₀) := dist_pos.mpr fun h =>
        (H q₀).2 (Finset.mem_coe.mpr (by simpa [Hc, h] using hqs₀.2))
      exact ⟨dist s₀ (Hc q₀), hpos, fun q s hs => by simpa using hmin (Set.mk_mem_prod trivial hs)⟩
    · exact ⟨1, one_pos, fun _ s hs => absurd ⟨s, hs⟩ hSne⟩
  obtain ⟨r, hr_pos, hr_dist⟩ := hS_dist
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous Hc.continuous) r hr_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ_pos
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_lt : 1 / (N : ℝ) < δ := by simpa [N] using hN₀
  let slice (k : ℕ) : C(I, ℂ) :=
    { toFun := fun t => Hc (⟨min 1 ((k : ℝ) / N), le_min zero_le_one (by positivity),
        min_le_left _ _⟩, t)
      continuous_toFun := Hc.continuous.comp
        (Continuous.prodMk (Continuous.subtype_mk continuous_const _) continuous_id) }
  have hstep : ∀ (k : ℕ), ∃ Ψ : TauCeti.AmbientIsotopy (OnePoint ℂ),
      Ψ.finalHomeomorph = Φ.finalHomeomorph ∧
      (∀ t : I, Ψ.toContinuousMap (t, OnePoint.infty) = OnePoint.infty) ∧
      (∀ t : I, ∀ s ∈ S, Ψ.toContinuousMap (t, (s : OnePoint ℂ)) = (s : OnePoint ℂ)) ∧
      (∀ t : I, Ψ.toContinuousMap (t, (p : OnePoint ℂ)) = (slice k t : OnePoint ℂ)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨Φ, rfl, hΦ_inf, hΦ_S, fun t => ?_⟩
      have hs0 : slice 0 t = Hc (0, t) := by
        dsimp [slice]; congr 1; apply Prod.ext
        · apply Subtype.ext; simp
        · rfl
      rw [hs0, hH_src t]
    | succ k ih =>
      obtain ⟨Ψk, hfin, hinf, hS, hp_tr⟩ := ih
      let v : C(I, ℂ) :=
        { toFun := fun t => slice (k + 1) t - slice k t
          continuous_toFun := (slice (k + 1)).continuous.sub (slice k).continuous }
      have hv_lt : ∀ t : I, ‖v t‖ < r := fun t => by
        rw [show v t = slice (k + 1) t - slice k t from rfl, ← Complex.dist_eq]
        refine hδ ?_
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨?_, by simp [hδ_pos]⟩
        rw [Subtype.dist_eq, Real.dist_eq]
        have hdiff : |min 1 (((k + 1 : ℕ) : ℝ) / N) - min 1 ((k : ℝ) / N)| ≤ 1 / (N : ℝ) := by
          have hk1 : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N := by
            apply div_le_div_of_nonneg_right _ hN_pos.le; norm_cast; omega
          have hsub : ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / (N : ℝ) := by
            push_cast; ring
          rw [abs_of_nonneg (sub_nonneg.mpr (min_le_min le_rfl hk1))]
          rcases le_total (((k + 1 : ℕ) : ℝ) / N) 1 with h1 | h1 <;>
            rcases le_total ((k : ℝ) / N) 1 with h2 | h2
          · rw [min_eq_right h1, min_eq_right h2, hsub]
          · exfalso; linarith [div_pos one_pos hN_pos]
          · rw [min_eq_left h1, min_eq_right h2]; linarith
          · rw [min_eq_left h1, min_eq_left h2, sub_self]; positivity
        exact hdiff.trans_lt hN_lt
      have hv0 : v 0 = 0 := by simp [v, slice, hH_0]
      have hv1 : v 1 = 0 := by simp [v, slice, hH_1]
      obtain ⟨L, hslice, hL0, hL1, hLinf, hLS, hLp⟩ :=
        pushSliceLoopOnePoint (slice k) v hr_pos hv_lt hv0 hv1
      obtain ⟨Ψ', hΨ'_fin, hΨ'_apply⟩ := compLoopAmbientIsotopy Ψk L hslice hL0 hL1
      refine ⟨Ψ', hΨ'_fin.trans hfin, fun t => by rw [hΨ'_apply, hinf, hLinf],
        fun t s hs => by
          rw [hΨ'_apply, hS t s hs]
          exact hLS t s (hr_dist _ s hs),
        fun t => by
          rw [hΨ'_apply, hp_tr, hLp]
          simp [v]⟩
  obtain ⟨ΨN, hfin, hinf, hS, hp_tr⟩ := hstep N
  refine ⟨ΨN, hfin, hinf, hS, fun t => ?_⟩
  rw [hp_tr t]
  have hsN : slice N t = Hc (1, t) := by
    dsimp [slice]; congr 1
    refine Prod.ext (Subtype.ext ?_) rfl
    change min 1 ((N : ℝ) / N) = 1
    rw [div_self hN_pos.ne', min_self]
  rw [hsN, hH_tgt t]

end PointPushCancel

/-! ### 2. `F = ∅` Reduction Fixing `∞` and General Point-Pushing Cancellation -/

section FixPointNullhomotopic

private def onePointTranslateFun (w : ℂ) (p : I × OnePoint ℂ) : OnePoint ℂ :=
  OnePoint.elim p.2 ∞ fun z ↦ ((z + (p.1 : ℝ) • w : ℂ) : OnePoint ℂ)

private lemma continuous_onePointTranslateFun (w : ℂ) : Continuous (onePointTranslateFun w) := by
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, x₀⟩
  induction x₀ using OnePoint.rec with
  | infty =>
    rw [ContinuousAt, show onePointTranslateFun w (t₀, ∞) = ∞ from rfl]
    refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mpr fun K ⟨_, hKc⟩ ↦ ?_
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : ℂ)
    let K' : Set ℂ := closedBall (0 : ℂ) (max R 0 + ‖w‖ + 1)
    have hK'_nhds : ((↑) : ℂ → OnePoint ℂ) '' K'ᶜ ∪ {∞} ∈ 𝓝 (∞ : OnePoint ℂ) :=
      OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨isClosed_closedBall, isCompact_closedBall _ _⟩
    refine Filter.mem_of_superset (prod_mem_nhds Filter.univ_mem hK'_nhds) ?_
    rintro ⟨t, x⟩ ⟨_, hx⟩
    induction x using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe z =>
      left
      have hzK' : z ∉ K' := by
        rcases hx with ⟨z', hz', heq⟩ | hinf
        · rwa [OnePoint.coe_injective heq] at hz'
        · exact absurd hinf (OnePoint.coe_ne_infty z)
      have hz_gt : max R 0 + ‖w‖ + 1 < ‖z‖ := by
        simpa [K', Metric.mem_closedBall, dist_zero_right] using hzK'
      refine ⟨z + (t : ℝ) • w, fun hmem ↦ ?_, rfl⟩
      have hle : ‖z + (t : ℝ) • w‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
      have htri : ‖z‖ ≤ ‖z + (t : ℝ) • w‖ + ‖(t : ℝ) • w‖ := by
        simpa using norm_sub_le (z + (t : ℝ) • w) ((t : ℝ) • w)
      have htw : ‖(t : ℝ) • w‖ ≤ ‖w‖ := by
        rw [norm_smul, Real.norm_of_nonneg t.2.1]; exact mul_le_of_le_one_left (norm_nonneg w) t.2.2
      linarith [le_max_left R 0]
  | coe z₀ =>
    refine ((IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe).continuousAt_iff
      (x := (t₀, z₀))).mp ?_
    rw [show onePointTranslateFun w ∘ Prod.map (id : I → I) ((↑) : ℂ → OnePoint ℂ) =
        fun p : I × ℂ ↦ ((p.2 + (p.1 : ℝ) • w : ℂ) : OnePoint ℂ) from funext fun ⟨_, _⟩ ↦ rfl]
    exact (OnePoint.continuous_coe.comp (continuous_snd.add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const))).continuousAt

private def onePointTranslateIsotopy (w : ℂ) : TauCeti.AmbientIsotopy (OnePoint ℂ) :=
  mkAmbientIsotopy (onePointTranslateFun w) (onePointTranslateFun (-w))
    (continuous_onePointTranslateFun w) (continuous_onePointTranslateFun (-w))
    (fun t x ↦ by induction x using OnePoint.rec with
      | infty => rfl
      | coe z => change ((z + (t : ℝ) • w + (t : ℝ) • (-w) : ℂ) : OnePoint ℂ) = _; simp [smul_neg])
    (fun t x ↦ by induction x using OnePoint.rec with
      | infty => rfl
      | coe z => change ((z + (t : ℝ) • (-w) + (t : ℝ) • w : ℂ) : OnePoint ℂ) = _; simp [smul_neg])
    (fun x ↦ by induction x using OnePoint.rec with
      | infty => rfl
      | coe z => change ((z + ((0 : I) : ℝ) • w : ℂ) : OnePoint ℂ) = _; simp)

private def collarBump (r : ℝ) : I :=
  ⟨max 0 (min (2 * r - 1) (2 - r)), le_max_left _ _,
    max_le zero_le_one (by
      rcases le_total r 1 with h | h
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith))⟩

private def unitCircleOfNeZero (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨‖z‖⁻¹ • z, by
    simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
      mem_sphere_zero_iff_norm]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩

private def mulI (a b : I) : I :=
  ⟨(a : ℝ) * (b : ℝ), mul_nonneg a.2.1 b.2.1,
    (mul_le_mul_of_nonneg_right a.2.2 b.2.1).trans (by simpa using b.2.2)⟩

private def collarCircleFun (Φ : TauCeti.AmbientIsotopy Circle) (p : I × ℂ) : ℂ :=
  if hz : p.2 = 0 then 0
  else ‖p.2‖ • (Φ.toContinuousMap (mulI p.1 (collarBump ‖p.2‖), unitCircleOfNeZero p.2 hz) : ℂ)

private lemma collarCircleFun_eq_self_of_outside (Φ : TauCeti.AmbientIsotopy Circle) (t : I)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 2 ∨ 2 ≤ ‖z‖) : collarCircleFun Φ (t, z) = z := by
  dsimp only [collarCircleFun]; split_ifs with hz0
  · exact hz0.symm
  · have hb : collarBump ‖z‖ = 0 := Subtype.ext <| by
      dsimp [collarBump]; rcases hz with h | h
      · exact max_eq_left ((min_le_left _ _).trans (by linarith))
      · exact max_eq_left ((min_le_right _ _).trans (by linarith))
    rw [show mulI t (collarBump ‖z‖) = 0 from Subtype.ext (by simp [mulI, hb]), Φ.map_zero_left]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hz0) z

private lemma collarCircleFun_comp_apply (Φ Ψ : TauCeti.AmbientIsotopy Circle)
    (hinv : ∀ (s : I) (u : Circle), Ψ.toContinuousMap (s, Φ.toContinuousMap (s, u)) = u)
    (t : I) (z : ℂ) : collarCircleFun Ψ (t, collarCircleFun Φ (t, z)) = z := by
  by_cases hz0 : z = 0
  · subst hz0; simp [collarCircleFun]
  · have hnorm : ‖collarCircleFun Φ (t, z)‖ = ‖z‖ := by
      dsimp only [collarCircleFun]; rw [dite_eq_right hz0]
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), Circle.norm_coe, mul_one]
    have hne : collarCircleFun Φ (t, z) ≠ 0 :=
      norm_ne_zero_iff.mp (hnorm ▸ norm_ne_zero_iff.mpr hz0)
    have hnorm_pos : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
    set w := collarCircleFun Φ (t, z)
    set u := unitCircleOfNeZero z hz0; set s := mulI t (collarBump ‖z‖)
    have hw : w = ‖z‖ • (Φ.toContinuousMap (s, u) : ℂ) := by
      dsimp only [w, collarCircleFun, u, s]; rw [dite_eq_right hz0]
    have hu' : unitCircleOfNeZero w hne = Φ.toContinuousMap (s, u) :=
      Subtype.ext (by change ‖w‖⁻¹ • w = _; rw [hnorm, hw, inv_smul_smul₀ hnorm_pos])
    rw [show collarCircleFun Ψ (t, w) =
        ‖w‖ • (Ψ.toContinuousMap (mulI t (collarBump ‖w‖), unitCircleOfNeZero w hne) : ℂ) by
      unfold collarCircleFun; exact dite_eq_right hne, hnorm, hu', hinv s u]
    exact smul_inv_smul₀ hnorm_pos z

private lemma continuous_collarCircleFun (Φ : TauCeti.AmbientIsotopy Circle) :
    Continuous (collarCircleFun Φ) := by
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, z₀⟩
  by_cases hz0 : z₀ = 0
  · subst hz0; refine continuous_snd.continuousAt.congr ?_
    filter_upwards [prod_mem_nhds Filter.univ_mem
      ((isOpen_ball : IsOpen (ball (0 : ℂ) (1 / 2))).mem_nhds
        (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)))] with ⟨t, z⟩ ⟨_, hz⟩
    exact (collarCircleFun_eq_self_of_outside Φ t (Or.inl (mem_ball_zero_iff.mp hz).le)).symm
  · have hne_open : IsOpen ((univ : Set I) ×ˢ ({0}ᶜ : Set ℂ)) :=
      isOpen_univ.prod isClosed_singleton.isOpen_compl
    have hcb : Continuous collarBump :=
      (continuous_const.max (((continuous_const.mul continuous_id).sub continuous_const).min
        (continuous_const.sub continuous_id))).subtype_mk _
    have hs_cont : Continuous (fun p : I × ℂ ↦ mulI p.1 (collarBump ‖p.2‖)) :=
      ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp
        (hcb.comp (continuous_norm.comp continuous_snd)))).subtype_mk _
    have hu_at : ContinuousAt (fun p : I × ℂ ↦
        if h : p.2 = 0 then (1 : Circle) else unitCircleOfNeZero p.2 h) (t₀, z₀) := by
      refine (Topology.IsEmbedding.subtypeVal :
        Topology.IsEmbedding (Subtype.val : Circle → ℂ)).isInducing.continuousAt_iff.mpr ?_
      have hsub : ContinuousAt (fun p : I × ℂ ↦ ‖p.2‖⁻¹ • p.2) (t₀, z₀) :=
        ((continuousAt_snd.norm).inv₀ (norm_ne_zero_iff.mpr hz0)).smul continuousAt_snd
      refine hsub.congr ?_
      filter_upwards [hne_open.mem_nhds ⟨trivial, hz0⟩] with ⟨t, z⟩ ⟨_, (hz : z ≠ 0)⟩
      have hd : (if h : z = 0 then (1 : Circle) else unitCircleOfNeZero z h) =
          unitCircleOfNeZero z hz := dite_eq_right hz
      exact (congrArg Subtype.val hd).symm.trans rfl
    refine ((continuous_norm.comp continuous_snd).continuousAt.smul
      (continuous_subtype_val.continuousAt.comp
        (Φ.continuous.continuousAt.comp (hs_cont.continuousAt.prodMk hu_at)))).congr ?_
    filter_upwards [hne_open.mem_nhds ⟨trivial, hz0⟩] with ⟨t, z⟩ ⟨_, (hz : z ≠ 0)⟩
    change ‖z‖ • (Φ.toContinuousMap (mulI t (collarBump ‖z‖),
      if h : z = 0 then (1 : Circle) else unitCircleOfNeZero z h) : ℂ) = collarCircleFun Φ (t, z)
    rw [dite_eq_right hz]; dsimp only [collarCircleFun]; rw [dite_eq_right hz]

private def collarCircleIsotopy (Φ : TauCeti.AmbientIsotopy Circle) : TauCeti.AmbientIsotopy ℂ :=
  mkAmbientIsotopy (collarCircleFun Φ) (collarCircleFun Φ.symm)
    (continuous_collarCircleFun Φ) (continuous_collarCircleFun Φ.symm)
    (collarCircleFun_comp_apply Φ Φ.symm Φ.symm_apply_apply_slice)
    (collarCircleFun_comp_apply Φ.symm Φ Φ.apply_symm_apply_slice)
    (fun z ↦ by
      dsimp only [collarCircleFun]; split_ifs with hz
      · exact hz.symm
      · rw [show mulI 0 (collarBump ‖z‖) = 0 from Subtype.ext (by simp [mulI]), Φ.map_zero_left]
        exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) z)

private lemma collarCircleIsotopy_apply (Φ : TauCeti.AmbientIsotopy Circle) (t : I) (z : ℂ) :
    (collarCircleIsotopy Φ).toContinuousMap (t, z) = collarCircleFun Φ (t, z) := rfl

private def onePointDiskIn : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' closedBall 0 1

private def onePointDiskOut : Set (OnePoint ℂ) :=
  insert ∞ (((↑) : ℂ → OnePoint ℂ) '' {z : ℂ | 1 ≤ ‖z‖})

private lemma onePointDiskOut_eq_compl_ball :
    onePointDiskOut = (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1)ᶜ := by
  ext x; induction x using OnePoint.rec <;> simp [onePointDiskOut, not_lt]

private lemma onePointDiskIn_union_out : onePointDiskIn ∪ onePointDiskOut = univ := by
  ext x; induction x using OnePoint.rec <;>
    [simp [onePointDiskOut]; simpa [onePointDiskIn, onePointDiskOut] using le_total ‖_‖ 1]

private lemma onePointDiskIn_inter_out :
    onePointDiskIn ∩ onePointDiskOut = ((↑) : ℂ → OnePoint ℂ) '' sphere (0 : ℂ) 1 := by
  ext x; induction x using OnePoint.rec <;>
    [simp [onePointDiskIn]; simpa [onePointDiskIn, onePointDiskOut] using
      ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩]

private def diskInHomeo : closedBall (0 : ℂ) 1 ≃ₜ onePointDiskIn :=
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  Continuous.homeoOfEquivCompactToT2
    (f :=
      { toFun := fun z ↦ ⟨(z.1 : OnePoint ℂ), mem_image_of_mem _ z.2⟩
        invFun := fun x ↦ ⟨x.2.choose, x.2.choose_spec.1⟩
        left_inv := fun z ↦
          Subtype.ext (OnePoint.coe_injective (mem_image_of_mem _ z.2).choose_spec.2)
        right_inv := fun x ↦ Subtype.ext x.2.choose_spec.2 })
    ((OnePoint.continuous_coe.comp continuous_subtype_val).subtype_mk _)

private def diskOutFun (z : closedBall (0 : ℂ) 1) : onePointDiskOut :=
  if hz : z.1 = 0 then ⟨∞, mem_insert _ _⟩
  else ⟨((z.1⁻¹ : ℂ) : OnePoint ℂ), Or.inr ⟨z.1⁻¹, by
    rw [mem_ofPred_eq, norm_inv]
    exact (one_le_inv₀ (norm_pos_iff.mpr hz)).mpr (mem_closedBall_zero_iff.mp z.2), rfl⟩⟩

private def diskOutHomeo : closedBall (0 : ℂ) 1 ≃ₜ onePointDiskOut := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let invF : onePointDiskOut → closedBall (0 : ℂ) 1 := fun ⟨x, hx⟩ ↦
    match x, hx with
    | ∞, _ => ⟨0, mem_closedBall_self zero_le_one⟩
    | (w : ℂ), hx => ⟨w⁻¹, by
        have hw : 1 ≤ ‖w‖ := by simpa [onePointDiskOut] using hx
        rw [mem_closedBall_zero_iff, norm_inv]; exact inv_le_one_of_one_le₀ hw⟩
  let eqv : closedBall (0 : ℂ) 1 ≃ onePointDiskOut :=
    { toFun := diskOutFun, invFun := invF
      left_inv := fun z ↦ by
        dsimp only [diskOutFun]; split_ifs with hz
        · exact Subtype.ext hz.symm
        · exact Subtype.ext (inv_inv z.1)
      right_inv := fun ⟨x, hx⟩ ↦ by
        induction x using OnePoint.rec with
        | infty => simp [invF, diskOutFun]
        | coe w =>
          have hw : 1 ≤ ‖w‖ := by simpa [onePointDiskOut] using hx
          have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
          dsimp only [invF, diskOutFun]; rw [dite_eq_right (inv_ne_zero hw0)]
          exact Subtype.ext (congrArg ((↑) : ℂ → OnePoint ℂ) (inv_inv w)) }
  refine Continuous.homeoOfEquivCompactToT2 (f := eqv) ?_
  rw [continuous_iff_continuousAt]; intro z₀
  have hsub : Topology.IsEmbedding (Subtype.val : onePointDiskOut → OnePoint ℂ) :=
    Topology.IsEmbedding.subtypeVal
  refine hsub.isInducing.continuousAt_iff.mpr ?_
  by_cases hz0 : z₀.1 = 0
  · rw [ContinuousAt, Function.comp_apply,
      show (eqv z₀ : OnePoint ℂ) = ∞ by simp [eqv, diskOutFun, hz0]]
    refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mpr fun K ⟨_, hKc⟩ ↦ ?_
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : ℂ)
    let δ : ℝ := (max R 0 + 1)⁻¹
    have hδ : 0 < δ := inv_pos.mpr (by linarith [le_max_right R 0])
    refine Filter.mem_of_superset
      (((Metric.isOpen_ball : IsOpen (Metric.ball (0 : ℂ) δ)).preimage
        continuous_subtype_val).mem_nhds
        (by simp [hz0, hδ])) fun z hz ↦ ?_
    by_cases hzz : z.1 = 0
    · exact Or.inr (by simp [eqv, diskOutFun, hzz])
    · left; refine ⟨z.1⁻¹, fun hK ↦ ?_, by simp [eqv, diskOutFun, hzz]⟩
      have hle : ‖z.1⁻¹‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hK
      have hlt : ‖z.1‖ < (max R 0 + 1)⁻¹ := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hgt : max R 0 + 1 < ‖z.1‖⁻¹ := by
        rwa [lt_inv_comm₀ (by linarith [le_max_right R 0]) (norm_pos_iff.mpr hzz)]
      rw [norm_inv] at hle; linarith [le_max_left R 0]
  · refine (OnePoint.continuous_coe.continuousAt.comp
      (continuous_subtype_val.continuousAt.inv₀ hz0)).congr ?_
    filter_upwards [(isClosed_singleton.isOpen_compl.preimage
      continuous_subtype_val).mem_nhds hz0] with z (hz : z.1 ≠ 0)
    change ((z.1⁻¹ : ℂ) : OnePoint ℂ) = (diskOutFun z : OnePoint ℂ)
    dsimp only [diskOutFun]; split_ifs with h0
    · exact absurd h0 hz
    · rfl

private def univProdSubtypeHomeo {X : Type*} [TopologicalSpace X] (A : Set X) :
    ((univ : Set I) ×ˢ A : Set (I × X)) ≃ₜ (I × A) where
  toFun q := (q.1.1, ⟨q.1.2, q.2.2⟩); invFun q := ⟨(q.1, q.2.1), ⟨trivial, q.2.2⟩⟩
  left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

private def glueClosedAmbientIsotopy {X : Type*} [TopologicalSpace X]
    {A₁ A₂ : Set X} (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂) (hcov : A₁ ∪ A₂ = univ)
    (Φ₁ : TauCeti.AmbientIsotopy A₁) (Φ₂ : TauCeti.AmbientIsotopy A₂)
    (hfix₁ : ∀ (t : I) (x : A₁), (x : X) ∈ A₂ → Φ₁.toContinuousMap (t, x) = x)
    (hfix₂ : ∀ (t : I) (x : A₂), (x : X) ∈ A₁ → Φ₂.toContinuousMap (t, x) = x) :
    { Φ : TauCeti.AmbientIsotopy X //
      (∀ x : A₁, Φ.finalHomeomorph x = Φ₁.finalHomeomorph x) ∧
      (∀ x : A₂, Φ.finalHomeomorph x = Φ₂.finalHomeomorph x) ∧
      (∀ (t : I) (x : A₁), Φ.toContinuousMap (t, x) = Φ₁.toContinuousMap (t, x)) ∧
      (∀ (t : I) (x : A₂), Φ.toContinuousMap (t, x) = Φ₂.toContinuousMap (t, x)) } := by
  let F₁ : Set (I × X) := univ ×ˢ A₁; let F₂ : Set (I × X) := univ ×ˢ A₂
  have hF₁ : IsClosed F₁ := isClosed_univ.prod hA₁; have hF₂ : IsClosed F₂ := isClosed_univ.prod hA₂
  have hFcov : F₁ ∪ F₂ = univ := by rw [← prod_union, hcov, univ_prod_univ]
  let e₁ : F₁ ≃ₜ F₁ :=
    ((univProdSubtypeHomeo A₁).trans Φ₁.totalHomeomorph).trans (univProdSubtypeHomeo A₁).symm
  let e₂ : F₂ ≃ₜ F₂ :=
    ((univProdSubtypeHomeo A₂).trans Φ₂.totalHomeomorph).trans (univProdSubtypeHomeo A₂).symm
  have he₁ (q : F₁) :
      (e₁ q : I × X) = (q.1.1, (Φ₁.toContinuousMap (q.1.1, ⟨q.1.2, q.2.2⟩) : X)) := by
    simp [e₁, univProdSubtypeHomeo, TauCeti.AmbientIsotopy.totalHomeomorph_apply]
  have he₂ (q : F₂) :
      (e₂ q : I × X) = (q.1.1, (Φ₂.toContinuousMap (q.1.1, ⟨q.1.2, q.2.2⟩) : X)) := by
    simp [e₂, univProdSubtypeHomeo, TauCeti.AmbientIsotopy.totalHomeomorph_apply]
  have h_fwd : ∀ p (hp₁ : p ∈ F₁) (hp₂ : p ∈ F₂), (e₁ ⟨p, hp₁⟩ : I × X) = (e₂ ⟨p, hp₂⟩ : I × X) :=
    fun ⟨t, x⟩ hp₁ hp₂ ↦ by rw [he₁, he₂, hfix₁ t ⟨x, hp₁.2⟩ hp₂.2, hfix₂ t ⟨x, hp₂.2⟩ hp₁.2]
  have h_bwd : ∀ p (hp₁ : p ∈ F₁) (hp₂ : p ∈ F₂),
      (e₁.symm ⟨p, hp₁⟩ : I × X) = (e₂.symm ⟨p, hp₂⟩ : I × X) := fun ⟨t, x⟩ hp₁ hp₂ ↦ by
    have h1 : e₁ ⟨(t, x), hp₁⟩ = ⟨(t, x), hp₁⟩ :=
      Subtype.ext (by rw [he₁, hfix₁ t ⟨x, hp₁.2⟩ hp₂.2])
    have h2 : e₂ ⟨(t, x), hp₂⟩ = ⟨(t, x), hp₂⟩ :=
      Subtype.ext (by rw [he₂, hfix₂ t ⟨x, hp₂.2⟩ hp₁.2])
    rw [e₁.symm_apply_eq.mpr h1.symm, e₂.symm_apply_eq.mpr h2.symm]
  let tot := Homeomorph.glueClosedUnion hF₁ hF₂ hFcov hF₁ hF₂ hFcov e₁ e₂ h_fwd h_bwd
  have htot_fst (p : I × X) : (tot p).1 = p.1 := by
    rcases (mem_union _ _ _).mp (hFcov.symm ▸ mem_univ p) with hp | hp
    · rw [Homeomorph.glueClosedUnion_apply_left hF₁ hF₂ hFcov hF₁ hF₂ hFcov
        e₁ e₂ h_fwd h_bwd hp, he₁]
    · rw [Homeomorph.glueClosedUnion_apply_right hF₁ hF₂ hFcov hF₁ hF₂ hFcov
        e₁ e₂ h_fwd h_bwd hp, he₂]
  let Φ : TauCeti.AmbientIsotopy X :=
    { toFun := fun p ↦ (tot p).2, continuous_toFun := continuous_snd.comp tot.continuous
      isHomeomorph_total' := by
        rw [show (fun p : I × X ↦ (p.1, (tot p).2)) = tot from
          funext fun p ↦ Prod.ext (htot_fst p).symm rfl]
        exact tot.isHomeomorph
      map_zero_left' := fun x ↦ by
        rcases (mem_union _ _ _).mp (hFcov.symm ▸ mem_univ ((0 : I), x)) with hp | hp
        · rw [Homeomorph.glueClosedUnion_apply_left _ _ _ _ _ _ e₁ e₂ h_fwd h_bwd hp, he₁]
          exact congrArg Subtype.val (Φ₁.map_zero_left ⟨x, hp.2⟩)
        · rw [Homeomorph.glueClosedUnion_apply_right _ _ _ _ _ _ e₁ e₂ h_fwd h_bwd hp, he₂]
          exact congrArg Subtype.val (Φ₂.map_zero_left ⟨x, hp.2⟩) }
  refine ⟨Φ, fun x ↦ ?_, fun x ↦ ?_, fun t x ↦ ?_, fun t x ↦ ?_⟩
  · rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    change (tot (1, x.1)).2 = _
    rw [Homeomorph.glueClosedUnion_apply_left hF₁ hF₂ hFcov hF₁ hF₂ hFcov e₁ e₂ h_fwd h_bwd
      (show ((1 : I), x.1) ∈ F₁ from ⟨trivial, x.2⟩), he₁]
  · rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    change (tot (1, x.1)).2 = _
    rw [Homeomorph.glueClosedUnion_apply_right hF₁ hF₂ hFcov hF₁ hF₂ hFcov e₁ e₂ h_fwd h_bwd
      (show ((1 : I), x.1) ∈ F₂ from ⟨trivial, x.2⟩), he₂]
  · change (tot (t, x.1)).2 = _
    rw [Homeomorph.glueClosedUnion_apply_left hF₁ hF₂ hFcov hF₁ hF₂ hFcov e₁ e₂ h_fwd h_bwd
      (show (t, x.1) ∈ F₁ from ⟨trivial, x.2⟩), he₁]
  · change (tot (t, x.1)).2 = _
    rw [Homeomorph.glueClosedUnion_apply_right hF₁ hF₂ hFcov hF₁ hF₂ hFcov e₁ e₂ h_fwd h_bwd
      (show (t, x.1) ∈ F₂ from ⟨trivial, x.2⟩), he₂]

private def restrictToComplex (g : OnePoint ℂ ≃ₜ OnePoint ℂ) (hinf : g ∞ = ∞) : ℂ ≃ₜ ℂ := by
  have hne (z : ℂ) : g (z : OnePoint ℂ) ≠ ∞ :=
    fun h ↦ OnePoint.coe_ne_infty z (g.injective (h.trans hinf.symm))
  have hsymm_ne (z : ℂ) : g.symm (z : OnePoint ℂ) ≠ ∞ := fun h ↦
    OnePoint.coe_ne_infty z (g.symm.injective (h.trans (g.symm_apply_eq.mpr hinf.symm).symm))
  let toF (z : ℂ) : ℂ := (OnePoint.ne_infty_iff_exists.mp (hne z)).choose
  let invF (z : ℂ) : ℂ := (OnePoint.ne_infty_iff_exists.mp (hsymm_ne z)).choose
  have htoF (z : ℂ) : ((toF z : ℂ) : OnePoint ℂ) = g (z : OnePoint ℂ) :=
    (OnePoint.ne_infty_iff_exists.mp (hne z)).choose_spec
  have hinvF (z : ℂ) : ((invF z : ℂ) : OnePoint ℂ) = g.symm (z : OnePoint ℂ) :=
    (OnePoint.ne_infty_iff_exists.mp (hsymm_ne z)).choose_spec
  exact
    { toFun := toF, invFun := invF
      left_inv := fun z ↦ OnePoint.coe_injective (by rw [hinvF, htoF, g.symm_apply_apply])
      right_inv := fun z ↦ OnePoint.coe_injective (by rw [htoF, hinvF, g.apply_symm_apply])
      continuous_toFun := OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr <| by
        rw [show ((↑) : ℂ → OnePoint ℂ) ∘ toF = g ∘ ((↑) : ℂ → OnePoint ℂ) from funext htoF]
        exact g.continuous.comp OnePoint.continuous_coe
      continuous_invFun := OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr <| by
        rw [show ((↑) : ℂ → OnePoint ℂ) ∘ invF = g.symm ∘ ((↑) : ℂ → OnePoint ℂ) from funext hinvF]
        exact g.symm.continuous.comp OnePoint.continuous_coe }

private lemma coe_restrictToComplex (g : OnePoint ℂ ≃ₜ OnePoint ℂ) (hinf : g ∞ = ∞) (z : ℂ) :
    ((restrictToComplex g hinf z : ℂ) : OnePoint ℂ) = g (z : OnePoint ℂ) :=
  (OnePoint.ne_infty_iff_exists.mp
    (fun h ↦ OnePoint.coe_ne_infty z (g.injective (h.trans hinf.symm)))).choose_spec

private def restrictToCircle (g₀ : ℂ ≃ₜ ℂ)
    (hsph : g₀ '' sphere (0 : ℂ) 1 = sphere (0 : ℂ) 1) : Circle ≃ₜ Circle :=
  (Circle.homeomorphSphere.trans ((g₀.image (sphere 0 1)).trans (Homeomorph.setCongr hsph))).trans
    Circle.homeomorphSphere.symm

private lemma onePointConj_notMem_isotopyIdentitySubgroup :
    Complex.conjCLE.toHomeomorph.onePointCongr ∉
      Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) := by
  intro hmem
  let E := EuclideanSpace ℝ (Fin 3)
  let v : E := EuclideanSpace.single 2 1
  have hv1 : ‖v‖ = 1 := by simpa [v] using EuclideanSpace.orthonormal_single.norm_eq_one (2 : Fin 3)
  have hfin : Module.finrank ℝ E = 2 + 1 := by simp [E]
  let _ : Fact (Module.finrank ℝ E = 2 + 1) := ⟨hfin⟩
  let e₀ : E := EuclideanSpace.single 0 1
  let e₁ : E := EuclideanSpace.single 1 1
  have he₀_orth : e₀ ∈ (ℝ ∙ v)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact EuclideanSpace.orthonormal_single.inner_eq_zero (by decide)
  have he₁_orth : e₁ ∈ (ℝ ∙ v)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact EuclideanSpace.orthonormal_single.inner_eq_zero (by decide)
  let b_orth : Fin 2 → (ℝ ∙ v)ᗮ := ![⟨e₀, he₀_orth⟩, ⟨e₁, he₁_orth⟩]
  have hb_on : Orthonormal ℝ b_orth := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simp only [b_orth, Matrix.cons_val_zero, Fin.zero_eta, Fin.isValue, ↓reduceIte,
        inner_self_eq_norm_sq_to_K, ← Submodule.norm_coe, RCLike.ofReal_real_eq_id, id_eq,
        sq_eq_one_iff]
      exact Or.inl (EuclideanSpace.orthonormal_single.norm_eq_one (0 : Fin 3))
    · simp only [b_orth, e₀, e₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, Submodule.coe_inner, zero_ne_one, ↓reduceIte]
      exact EuclideanSpace.orthonormal_single.inner_eq_zero (by decide)
    · simp only [b_orth, e₀, e₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.mk_one, Fin.zero_eta, Fin.isValue, Submodule.coe_inner, one_ne_zero, ↓reduceIte]
      exact EuclideanSpace.orthonormal_single.inner_eq_zero (by decide)
    · simp only [b_orth, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_one, Fin.isValue,
        ↓reduceIte, inner_self_eq_norm_sq_to_K, ← Submodule.norm_coe, RCLike.ofReal_real_eq_id,
        id_eq, sq_eq_one_iff]
      exact Or.inl (EuclideanSpace.orthonormal_single.norm_eq_one (1 : Fin 3))
  have hfin_orth : Module.finrank ℝ (ℝ ∙ v)ᗮ = 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
    have hspan : Module.finrank ℝ (ℝ ∙ v) = 1 :=
      finrank_span_singleton (fun h0 => by simp [h0] at hv1)
    omega
  let ob : OrthonormalBasis (Fin 2) ℝ (ℝ ∙ v)ᗮ :=
    OrthonormalBasis.mk hb_on (by
      have hli : LinearIndependent ℝ b_orth := hb_on.linearIndependent
      have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (ℝ ∙ v)ᗮ := by simp [hfin_orth]
      simpa only [coe_basisOfLinearIndependentOfCardEqFinrank] using
        (basisOfLinearIndependentOfCardEqFinrank hli hcard).span_eq.ge)
  let ι : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ := Complex.isometryOfOrthonormal ob
  have hι1 : (ι 1 : E) = e₀ := by
    have h := Complex.isometryOfOrthonormal_apply ob 1
    simpa [ι, b_orth, ob, OrthonormalBasis.coe_mk] using congrArg Subtype.val h
  have hιI : (ι Complex.I : E) = e₁ := by
    have h := Complex.isometryOfOrthonormal_apply ob Complex.I
    simpa [ι, b_orth, ob, OrthonormalBasis.coe_mk] using congrArg Subtype.val h
  let K : OnePoint ℂ ≃ₜ sphere (0 : E) 1 :=
    ι.toHomeomorph.onePointCongr.trans (onePointHyperplaneHomeoUnitSphere hv1)
  let refl_e₁ : E ≃ₗᵢ[ℝ] E := (ℝ ∙ e₁)ᗮ.reflection
  have hrefl_v : refl_e₁ v = v := by
    apply (Submodule.reflection_eq_self_iff v).mpr
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact EuclideanSpace.orthonormal_single.inner_eq_zero (by decide)
  have hrefl_e₀ : refl_e₁ e₀ = e₀ := by
    apply (Submodule.reflection_eq_self_iff e₀).mpr
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact EuclideanSpace.orthonormal_single.inner_eq_zero (by decide)
  have hrefl_e₁ : refl_e₁ e₁ = -e₁ :=
    Submodule.reflection_orthogonalComplement_singleton_eq_neg e₁
  have hι_conj (z : ℂ) : (ι (starRingEnd ℂ z) : E) = refl_e₁ (ι z) := by
    have hz_decomp : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    have hz_conj : starRingEnd ℂ z = z.re • (1 : ℂ) - z.im • Complex.I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    conv_lhs => rw [hz_conj]
    conv_rhs => rw [hz_decomp]
    simp only [map_add, map_neg, map_smul, Submodule.coe_add, Submodule.coe_neg,
      Submodule.coe_smul_of_tower, hι1, hιI, hrefl_e₀, hrefl_e₁, smul_neg, sub_eq_add_neg]
  let R_sph : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 :=
    { toFun := refl_e₁.toLinearIsometry.unitSphereMap
      invFun := refl_e₁.toLinearIsometry.unitSphereMap
      left_inv := fun x => Subtype.ext (by simp [refl_e₁])
      right_inv := fun x => Subtype.ext (by simp [refl_e₁])
      continuous_toFun := refl_e₁.toLinearIsometry.continuous_unitSphereMap
      continuous_invFun := refl_e₁.toLinearIsometry.continuous_unitSphereMap }
  have hR_coe (y : sphere (0 : E) 1) : (R_sph y : E) = refl_e₁ (y : E) :=
    LinearIsometry.coe_unitSphereMap_apply refl_e₁.toLinearIsometry y
  have hconj_eq : K.symm.trans (Complex.conjCLE.toHomeomorph.onePointCongr.trans K) = R_sph := by
    ext1 x
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.onePointCongr_apply]
    obtain ⟨q, rfl⟩ := K.surjective x
    rw [K.symm_apply_apply]
    induction q using OnePoint.rec with
    | infty =>
      apply Subtype.ext
      simp [K, R_sph, TauCeti.coe_onePointHyperplaneHomeoUnitSphere_infty, hrefl_v]
    | coe z =>
      apply Subtype.ext
      have hL : (K (Complex.conjCLE.toHomeomorph.onePointCongr (z : OnePoint ℂ)) : E) =
          ((onePointHyperplaneHomeoUnitSphere hv1 ((ι (Complex.conjCLE z) : (ℝ ∙ v)ᗮ) :
            OnePoint (ℝ ∙ v)ᗮ) : sphere (0 : E) 1) : E) := rfl
      have hR : (R_sph (K (z : OnePoint ℂ)) : E) =
          refl_e₁ ((onePointHyperplaneHomeoUnitSphere hv1 ((ι z : (ℝ ∙ v)ᗮ) :
            OnePoint (ℝ ∙ v)ᗮ) : sphere (0 : E) 1) : E) := hR_coe _
      change (K (Complex.conjCLE.toHomeomorph.onePointCongr (z : OnePoint ℂ)) : E) = _
      rw [hL, hR, TauCeti.coe_onePointHyperplaneHomeoUnitSphere_coe,
        TauCeti.coe_onePointHyperplaneHomeoUnitSphere_coe]
      have hrefl_norm : ‖(ι (Complex.conjCLE z) : (ℝ ∙ v)ᗮ)‖ = ‖(ι z : (ℝ ∙ v)ᗮ)‖ := by
        rw [ι.norm_map, ι.norm_map]; simp
      rw [hrefl_norm]
      simp only [map_smul, map_add, hrefl_v]
      have hι_conj' : (ι (Complex.conjCLE z) : E) = refl_e₁ (ι z) := by
        rw [Complex.conjCLE_apply]; exact hι_conj z
      rw [hι_conj']
  have hmemS : K.symm.trans (Complex.conjCLE.toHomeomorph.onePointCongr.trans K) ∈
      Homeomorph.isotopyIdentitySubgroup (sphere (0 : E) 1) := by
    obtain ⟨Φ, hΦ⟩ := Homeomorph.mem_isotopyIdentitySubgroup_iff.mp hmem
    refine Homeomorph.mem_isotopyIdentitySubgroup_iff.mpr ⟨Φ.transport K, ?_⟩
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_transport, hΦ]
    ext x; rfl
  have hhom : ContinuousMap.Homotopic
      (⟨refl_e₁.toLinearIsometry.unitSphereMap, refl_e₁.toLinearIsometry.continuous_unitSphereMap⟩ :
        C(sphere (0 : E) 1, sphere (0 : E) 1)) (ContinuousMap.id _) := by
    have h1 := Homeomorph.homotopic_id_of_mem_isotopyIdentitySubgroup hmemS
    rw [hconj_eq] at h1
    exact h1.symm
  have hdeg : (⟨refl_e₁.toLinearIsometry.unitSphereMap,
      refl_e₁.toLinearIsometry.continuous_unitSphereMap⟩ :
      C(sphere (0 : E) 1, sphere (0 : E) 1)).sphereDegree = 1 :=
    hhom.sphereDegree_eq.trans ContinuousMap.sphereDegree_id
  have hdeg_neg : (⟨refl_e₁.toLinearIsometry.unitSphereMap,
      refl_e₁.toLinearIsometry.continuous_unitSphereMap⟩ :
      C(sphere (0 : E) 1, sphere (0 : E) 1)).sphereDegree = -1 :=
    ContinuousMap.sphereDegree_reflection (v := e₁) (fun h0 => by
      have := congrArg (fun y : E => y 1) h0; simp [e₁] at this)
  omega

private lemma mem_isotopyFixInfty_of_fix_sphere_zero_infty
    (g : OnePoint ℂ ≃ₜ OnePoint ℂ) (hinf : g ∞ = ∞)
    (hzero : g ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ))
    (hsphere : ∀ z ∈ sphere (0 : ℂ) 1, g (z : OnePoint ℂ) = (z : OnePoint ℂ)) :
    ∃ Φ : TauCeti.AmbientIsotopy (OnePoint ℂ),
      Φ.finalHomeomorph = g ∧ ∀ t : I, Φ.toContinuousMap (t, ∞) = ∞ := by
  have hg_ball_sub : ∀ (h : OnePoint ℂ ≃ₜ OnePoint ℂ),
      h ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) →
      (∀ z ∈ sphere (0 : ℂ) 1, h (z : OnePoint ℂ) = (z : OnePoint ℂ)) →
      h '' (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) ⊆
        ((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1 := fun h hh0 hhs ↦ by
    let B : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1
    let O : Set (OnePoint ℂ) := onePointDiskInᶜ
    have hB_conn : IsPreconnected (h '' B) :=
      (((convex_ball (0 : ℂ) 1).isPreconnected.image _ OnePoint.continuous_coe.continuousOn).image
        _ h.continuous.continuousOn)
    have hcov : h '' B ⊆ B ∪ O := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      by_cases hin : h (z : OnePoint ℂ) ∈ onePointDiskIn
      · rcases hin with ⟨w, hw, heq⟩; rw [mem_closedBall_zero_iff] at hw
        rcases eq_or_lt_of_le hw with hw1 | hw1
        · exfalso; have hzw : z = w := OnePoint.coe_injective
            (h.injective (heq.symm.trans (hhs w (mem_sphere_zero_iff_norm.mpr hw1)).symm))
          rw [mem_ball_zero_iff, hzw, hw1] at hz; exact lt_irrefl _ hz
        · exact Or.inl ⟨w, mem_ball_zero_iff.mpr hw1, heq⟩
      · exact Or.inr hin
    have hdisj : ¬ (h '' B ∩ (B ∩ O)).Nonempty := fun ⟨_, _, ⟨z, hz, rfl⟩, hxO⟩ ↦
      hxO ⟨z, ball_subset_closedBall hz, rfl⟩
    have hmeetB : (h '' B ∩ B).Nonempty :=
      ⟨((0 : ℂ) : OnePoint ℂ), ⟨((0 : ℂ) : OnePoint ℂ), ⟨0, mem_ball_self zero_lt_one, rfl⟩, hh0⟩,
        ⟨0, mem_ball_self zero_lt_one, rfl⟩⟩
    intro y hy; rcases hcov hy with hyB | hyO
    · exact hyB
    · exact (hdisj (hB_conn B O (OnePoint.isOpen_image_coe.mpr isOpen_ball)
        ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed.isOpen_compl
        hcov hmeetB ⟨y, hy, hyO⟩)).elim
  have hball_eq : g '' (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) =
      ((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1 :=
    Subset.antisymm (hg_ball_sub g hzero hsphere) fun y hy ↦
      ⟨g.symm y, hg_ball_sub g.symm (g.symm_apply_eq.mpr hzero.symm)
        (fun z hz ↦ g.symm_apply_eq.mpr (hsphere z hz).symm) ⟨y, hy, rfl⟩, g.apply_symm_apply y⟩
  have hout_eq : g '' onePointDiskOut = onePointDiskOut := by
    rw [onePointDiskOut_eq_compl_ball, Homeomorph.image_compl, hball_eq]
  have hin_eq : g '' onePointDiskIn = onePointDiskIn := by
    have heq : onePointDiskIn = (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) ∪
        (((↑) : ℂ → OnePoint ℂ) '' sphere (0 : ℂ) 1) := by
      rw [← image_union, ball_union_sphere]; rfl
    have hsph_eq : g '' (((↑) : ℂ → OnePoint ℂ) '' sphere (0 : ℂ) 1) =
        ((↑) : ℂ → OnePoint ℂ) '' sphere (0 : ℂ) 1 := by
      ext x; refine ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ ⟨z, hz, h ▸ (hsphere z hz).symm⟩,
        fun ⟨z, hz, h⟩ ↦ ⟨(z : OnePoint ℂ), ⟨z, hz, rfl⟩, h ▸ hsphere z hz⟩⟩
    rw [heq, image_union, hball_eq, hsph_eq]
  let gIn := (g.image onePointDiskIn).trans (Homeomorph.setCongr hin_eq)
  let gOut := (g.image onePointDiskOut).trans (Homeomorph.setCongr hout_eq)
  let fIn := (diskInHomeo.trans gIn).trans diskInHomeo.symm
  let fOut := (diskOutHomeo.trans gOut).trans diskOutHomeo.symm
  have hdiskIn_coe (z : closedBall (0 : ℂ) 1) :
      (diskInHomeo z : OnePoint ℂ) = (z.1 : OnePoint ℂ) := rfl
  have hdiskOut_coe (z : closedBall (0 : ℂ) 1) :
      (diskOutHomeo z : OnePoint ℂ) = (diskOutFun z : OnePoint ℂ) := rfl
  have hfIn_fix : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → fIn z = z := fun z hz ↦ by
    apply diskInHomeo.injective
    dsimp only [fIn, gIn]
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, diskInHomeo.apply_symm_apply]
    apply Subtype.ext
    change g (diskInHomeo z : OnePoint ℂ) = (diskInHomeo z : OnePoint ℂ)
    rw [hdiskIn_coe]; exact hsphere z.1 (mem_sphere_zero_iff_norm.mpr hz)
  have hfOut_fix : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → fOut z = z := fun z hz ↦ by
    apply diskOutHomeo.injective
    dsimp only [fOut, gOut]
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, diskOutHomeo.apply_symm_apply]
    apply Subtype.ext
    change g (diskOutHomeo z : OnePoint ℂ) = (diskOutHomeo z : OnePoint ℂ)
    rw [hdiskOut_coe]
    have hz0 : z.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
    simp only [diskOutFun, dite_eq_right hz0]
    exact hsphere z.1⁻¹ (by rw [mem_sphere_zero_iff_norm, norm_inv, hz, inv_one])
  have hfOut_zero : fOut ⟨0, mem_closedBall_self zero_le_one⟩ =
      ⟨0, mem_closedBall_self zero_le_one⟩ := by
    apply diskOutHomeo.injective
    dsimp only [fOut, gOut]
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, diskOutHomeo.apply_symm_apply]
    apply Subtype.ext
    change g (diskOutHomeo ⟨0, mem_closedBall_self zero_le_one⟩ : OnePoint ℂ) =
      (diskOutHomeo ⟨0, mem_closedBall_self zero_le_one⟩ : OnePoint ℂ)
    rw [hdiskOut_coe]; simp [diskOutFun, hinf]
  let ΦIn := (fIn.alexanderIsotopyClosedBall hfIn_fix).transport diskInHomeo
  let ΦOut := (fOut.alexanderIsotopyClosedBall hfOut_fix).transport diskOutHomeo
  have hΦIn_fix : ∀ (t : I) (x : onePointDiskIn), (x : OnePoint ℂ) ∈ onePointDiskOut →
      ΦIn.toContinuousMap (t, x) = x := fun t x hxout ↦ by
    obtain ⟨z, hz, hzx⟩ : (x : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' sphere (0 : ℂ) 1 :=
      onePointDiskIn_inter_out ▸ ⟨x.2, hxout⟩
    have hdx : diskInHomeo.symm x = ⟨z, sphere_subset_closedBall hz⟩ :=
      diskInHomeo.injective (by
        rw [diskInHomeo.apply_symm_apply]; apply Subtype.ext; rw [hdiskIn_coe]; exact hzx.symm)
    rw [TauCeti.AmbientIsotopy.transport_apply, hdx,
      fIn.alexanderIsotopyClosedBall_apply_of_norm_eq_one hfIn_fix t _
        (mem_sphere_zero_iff_norm.mp hz), ← hdx, diskInHomeo.apply_symm_apply]
  have hΦOut_fix : ∀ (t : I) (x : onePointDiskOut), (x : OnePoint ℂ) ∈ onePointDiskIn →
      ΦOut.toContinuousMap (t, x) = x := fun t x hxin ↦ by
    obtain ⟨z, hz, hzx⟩ : (x : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' sphere (0 : ℂ) 1 :=
      onePointDiskIn_inter_out ▸ ⟨hxin, x.2⟩
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; exact one_ne_zero)
    have hzinv : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz1, inv_one]
    have hdx : diskOutHomeo.symm x = ⟨z⁻¹, by rw [mem_closedBall_zero_iff, hzinv]⟩ :=
      diskOutHomeo.injective (by
        rw [diskOutHomeo.apply_symm_apply]
        apply Subtype.ext; rw [hdiskOut_coe]
        simp only [diskOutFun, dite_eq_right (inv_ne_zero hz0), inv_inv]; exact hzx.symm)
    rw [TauCeti.AmbientIsotopy.transport_apply, hdx,
      fOut.alexanderIsotopyClosedBall_apply_of_norm_eq_one hfOut_fix t _ hzinv,
      ← hdx, diskOutHomeo.apply_symm_apply]
  have hclosedIn : IsClosed onePointDiskIn :=
    ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed
  have hclosedOut : IsClosed onePointDiskOut :=
    onePointDiskOut_eq_compl_ball ▸ (OnePoint.isOpen_image_coe.mpr isOpen_ball).isClosed_compl
  obtain ⟨Φ, hΦ_in, hΦ_out, -, hΦ_apply_out⟩ := glueClosedAmbientIsotopy
    hclosedIn hclosedOut onePointDiskIn_union_out ΦIn ΦOut hΦIn_fix hΦOut_fix
  have hΦIn_fin : ΦIn.finalHomeomorph = gIn :=
    (TauCeti.AmbientIsotopy.finalHomeomorph_transport _ _).trans (Homeomorph.ext fun z => by
      simp [fIn, TauCeti.AmbientIsotopy.finalHomeomorph_apply])
  have hΦOut_fin : ΦOut.finalHomeomorph = gOut :=
    (TauCeti.AmbientIsotopy.finalHomeomorph_transport _ _).trans (Homeomorph.ext fun z => by
      simp [fOut, TauCeti.AmbientIsotopy.finalHomeomorph_apply])
  refine ⟨Φ, Homeomorph.ext fun x ↦ ?_, fun t ↦ ?_⟩
  · rcases (mem_union _ _ _).mp (onePointDiskIn_union_out.symm ▸ mem_univ x) with hx | hx
    · rw [hΦ_in ⟨x, hx⟩, hΦIn_fin]; rfl
    · rw [hΦ_out ⟨x, hx⟩, hΦOut_fin]; rfl
  · have hinf_out : (∞ : OnePoint ℂ) ∈ onePointDiskOut := mem_insert _ _
    have hdx_inf : diskOutHomeo.symm ⟨∞, hinf_out⟩ = ⟨0, mem_closedBall_self zero_le_one⟩ :=
      diskOutHomeo.injective (Subtype.ext (by
        rw [diskOutHomeo.apply_symm_apply, hdiskOut_coe]; simp [diskOutFun]))
    rw [hΦ_apply_out t ⟨∞, hinf_out⟩, TauCeti.AmbientIsotopy.transport_apply, hdx_inf]
    have h0_fix : (fOut.alexanderIsotopyClosedBall hfOut_fix).toContinuousMap
        (t, ⟨0, mem_closedBall_self zero_le_one⟩) = ⟨0, mem_closedBall_self zero_le_one⟩ := by
      have hsmul := fOut.coe_alexanderIsotopyClosedBall_smul hfOut_fix t
        ⟨0, mem_closedBall_self zero_le_one⟩
      have h0 : ((fOut.alexanderIsotopyClosedBall hfOut_fix).toContinuousMap
          (t, ⟨0, mem_closedBall_self zero_le_one⟩) : ℂ) = 0 := by
        simpa [hfOut_zero] using hsmul
      exact Subtype.ext h0
    rw [h0_fix, ← hdx_inf, diskOutHomeo.apply_symm_apply]

lemma mem_isotopyFixInfty_of_fix_infty_orient_one
    (g : OnePoint ℂ ≃ₜ OnePoint ℂ) (hinf : g ∞ = ∞)
    (horient_g : g ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ)) :
    ∃ Φ : TauCeti.AmbientIsotopy (OnePoint ℂ),
      Φ.finalHomeomorph = g ∧ ∀ t : I, Φ.toContinuousMap (t, ∞) = ∞ := by
  let g₀ := restrictToComplex g hinf
  let Φ₂ := onePointTranslateIsotopy (-g₀ 0)
  let g₂ : OnePoint ℂ ≃ₜ OnePoint ℂ := Φ₂.finalHomeomorph * g
  have hΦ₂_inf : ∀ t : I, Φ₂.toContinuousMap (t, ∞) = ∞ := fun _ => rfl
  have hg₂_inf : g₂ ∞ = ∞ := by
    change Φ₂.finalHomeomorph (g ∞) = ∞
    rw [hinf, TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    rfl
  have hg₂_zero : g₂ ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    change Φ₂.finalHomeomorph (g ((0 : ℂ) : OnePoint ℂ)) = ((0 : ℂ) : OnePoint ℂ)
    rw [← coe_restrictToComplex g hinf 0, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
      TauCeti.AmbientIsotopy.final_apply]
    change ((g₀ 0 + ((1 : I) : ℝ) • (-g₀ 0) : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ); simp
  let g₂₀ := restrictToComplex g₂ hg₂_inf
  have hg₂₀_zero : g₂₀ 0 = 0 := OnePoint.coe_injective <|
    (coe_restrictToComplex g₂ hg₂_inf 0).trans hg₂_zero
  let C : Set ℂ := g₂₀ '' sphere (0 : ℂ) 1
  have hC : TauCeti.IsJordanCurve C :=
    (TauCeti.isJordanCurve_sphere (0 : ℂ) zero_lt_one).image_homeomorph g₂₀
  obtain ⟨zMin, hzMinC, hzMin⟩ :=
    hC.isCompact.exists_isMinOn hC.nonempty continuous_norm.continuousOn
  obtain ⟨zMax, _, hzMax⟩ := hC.isCompact.exists_isMaxOn hC.nonempty continuous_norm.continuousOn
  have hzMin_pos : 0 < ‖zMin‖ := norm_pos_iff.mpr fun h0 ↦ by
    rcases hzMinC with ⟨w, hw, hw0⟩
    have hw_eq : w = 0 := g₂₀.injective (hw0.trans (h0.trans hg₂₀_zero.symm))
    rw [mem_sphere_zero_iff_norm, hw_eq, norm_zero] at hw; exact zero_ne_one hw
  let r₁ : ℝ := min (1 / 2) (‖zMin‖ / 2); let r₂ : ℝ := max 2 (‖zMax‖ + 1)
  have hr₁_pos : 0 < r₁ := lt_min (by norm_num) (half_pos hzMin_pos)
  have hC_sub : C ⊆ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂} := fun z hz ↦
    ⟨lt_of_lt_of_le ((min_le_right _ _).trans_lt (half_lt_self hzMin_pos)) (hzMin hz),
     lt_of_le_of_lt (hzMax hz) (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))⟩
  have h0_in : (0 : ℂ) ∈ TauCeti.jordanInside C := by
    rw [← hg₂₀_zero, TauCeti.mem_jordanInside_image_homeomorph_iff]
    exact TauCeti.zero_mem_jordanInside_unitSphere
  obtain ⟨Hℂ, hHℂ_fix, hHℂ_img⟩ :=
    TopologicalSpace.exists_ambientIsotopy_complex_sphere_eq_of_subset_openAnnulus
      (r₀ := 1) hr₁_pos ((min_le_left _ _).trans_lt (by norm_num))
      (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) hC hC_sub h0_in
  let Φ₃ := (extendBoundedComplexIsotopy Hℂ (fun t z hz ↦ hHℂ_fix t z (Or.inr hz))).symm
  let g₃ : OnePoint ℂ ≃ₜ OnePoint ℂ := Φ₃.finalHomeomorph * g₂
  have hΦ₃_inf : ∀ t : I, Φ₃.toContinuousMap (t, ∞) = ∞ := fun t =>
    ((extendBoundedComplexIsotopy Hℂ (fun t z hz ↦ hHℂ_fix t z (Or.inr hz))).isHomeomorph_apply
      t).injective <| by
      dsimp [Φ₃]; rw [TauCeti.AmbientIsotopy.apply_symm_apply_slice]
  have hg₃_inf : g₃ ∞ = ∞ := by
    change Φ₃.finalHomeomorph (g₂ ∞) = ∞; rw [hg₂_inf]
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply, hΦ₃_inf]
  have hh₃_coe (z : ℂ) : Φ₃.finalHomeomorph (z : OnePoint ℂ) =
      (Hℂ.finalHomeomorph.symm z : OnePoint ℂ) := by
    dsimp only [Φ₃]; rw [TauCeti.AmbientIsotopy.finalHomeomorph_symm]
    exact (Homeomorph.symm_apply_eq _).mpr <| by
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
        extendBoundedComplexIsotopy_apply_coe, ← TauCeti.AmbientIsotopy.final_apply,
        ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, Hℂ.finalHomeomorph.apply_symm_apply]
  have hg₃_zero : g₃ ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    change Φ₃.finalHomeomorph (g₂ ((0 : ℂ) : OnePoint ℂ)) = ((0 : ℂ) : OnePoint ℂ)
    rw [hg₂_zero, hh₃_coe]
    have hH0 : Hℂ.finalHomeomorph 0 = 0 := by
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
      exact hHℂ_fix 1 0 (Or.inl (by simp [hr₁_pos.le]))
    rw [Hℂ.finalHomeomorph.symm_apply_eq.mpr hH0.symm]
  have hg₃₀_eq : restrictToComplex g₃ hg₃_inf = g₂₀.trans Hℂ.finalHomeomorph.symm :=
    Homeomorph.ext fun z ↦ OnePoint.coe_injective <| by
      rw [coe_restrictToComplex, Homeomorph.trans_apply]
      change Φ₃.finalHomeomorph (g₂ (z : OnePoint ℂ)) =
        (Hℂ.finalHomeomorph.symm (g₂₀ z) : OnePoint ℂ)
      rw [← coe_restrictToComplex g₂ hg₂_inf z, hh₃_coe]
  have hg₃_sph : restrictToComplex g₃ hg₃_inf '' sphere (0 : ℂ) 1 = sphere (0 : ℂ) 1 := by
    have h1 : (g₂₀.trans Hℂ.finalHomeomorph.symm '' sphere (0 : ℂ) 1) =
        Hℂ.finalHomeomorph.symm '' C := by
      ext w; simp [C]
    rw [hg₃₀_eq, h1, ← hHℂ_img]
    ext w
    refine ⟨?_, fun hw => ⟨Hℂ.finalHomeomorph w, ⟨w, hw, rfl⟩,
      Hℂ.finalHomeomorph.symm_apply_apply w⟩⟩
    rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
    rwa [Hℂ.finalHomeomorph.symm_apply_apply]
  let hS := restrictToCircle (restrictToComplex g₃ hg₃_inf) hg₃_sph
  have hg₃_mem : g₃ ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) :=
    mul_mem (Homeomorph.mem_isotopyIdentitySubgroup_iff.mpr ⟨Φ₃, rfl⟩)
      (mul_mem (Homeomorph.mem_isotopyIdentitySubgroup_iff.mpr ⟨Φ₂, rfl⟩) horient_g)
  have horient_hS : Homeomorph.circleOrientationHom hS = 1 := by
    rcases Int.units_eq_one_or (Homeomorph.circleOrientationHom hS) with h1 | hm1
    · exact h1
    · exfalso
      let onePointConj : OnePoint ℂ ≃ₜ OnePoint ℂ := Complex.conjCLE.toHomeomorph.onePointCongr
      let g₃' : OnePoint ℂ ≃ₜ OnePoint ℂ := onePointConj * g₃
      have hg₃'_inf : g₃' ∞ = ∞ := by
        change onePointConj (g₃ ∞) = ∞; rw [hg₃_inf]; rfl
      have hg₃'_zero : g₃' ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
        change onePointConj (g₃ ((0 : ℂ) : OnePoint ℂ)) = ((0 : ℂ) : OnePoint ℂ)
        rw [hg₃_zero]
        exact OnePoint.coe_eq_coe.mpr (by simp)
      have hg₃'₀_eq : restrictToComplex g₃' hg₃'_inf =
          (restrictToComplex g₃ hg₃_inf).trans Complex.conjCLE.toHomeomorph :=
        Homeomorph.ext fun z => OnePoint.coe_injective <| by
          rw [coe_restrictToComplex, Homeomorph.trans_apply]
          change onePointConj (g₃ (z : OnePoint ℂ)) = _
          rw [← coe_restrictToComplex g₃ hg₃_inf z]
          rfl
      have hg₃'_sph : restrictToComplex g₃' hg₃'_inf '' sphere (0 : ℂ) 1 = sphere (0 : ℂ) 1 := by
        have hcomp : ((restrictToComplex g₃ hg₃_inf).trans Complex.conjCLE.toHomeomorph ''
            sphere (0 : ℂ) 1) =
            Complex.conjCLE.toHomeomorph '' (restrictToComplex g₃ hg₃_inf '' sphere (0 : ℂ) 1) := by
          ext w; simp
        rw [hg₃'₀_eq, hcomp, hg₃_sph]
        ext w; refine ⟨fun ⟨z, hz, hzw⟩ => ?_, fun hw => ⟨starRingEnd ℂ w, by simpa using hw, ?_⟩⟩
        · subst hzw; simpa using hz
        · change starRingEnd ℂ (starRingEnd ℂ w) = w; simp
      let hS' := restrictToCircle (restrictToComplex g₃' hg₃'_inf) hg₃'_sph
      have hhS'_coe (u : Circle) : (hS' u : ℂ) = restrictToComplex g₃' hg₃'_inf (u : ℂ) := by
        rw [show hS' u = Circle.homeomorphSphere.symm ((Homeomorph.setCongr hg₃'_sph)
            (((restrictToComplex g₃' hg₃'_inf).image (sphere 0 1))
              (Circle.homeomorphSphere u))) from rfl,
          Circle.coe_homeomorphSphere_symm_apply]
        change restrictToComplex g₃' hg₃'_inf (Circle.homeomorphSphere u : ℂ) = _
        exact congrArg (restrictToComplex g₃' hg₃'_inf) (Circle.coe_homeomorphSphere_apply u)
      have hhS_coe (u : Circle) : (hS u : ℂ) = restrictToComplex g₃ hg₃_inf (u : ℂ) := by
        rw [show hS u = Circle.homeomorphSphere.symm ((Homeomorph.setCongr hg₃_sph)
            (((restrictToComplex g₃ hg₃_inf).image (sphere 0 1))
              (Circle.homeomorphSphere u))) from rfl,
          Circle.coe_homeomorphSphere_symm_apply]
        change restrictToComplex g₃ hg₃_inf (Circle.homeomorphSphere u : ℂ) = _
        exact congrArg (restrictToComplex g₃ hg₃_inf) (Circle.coe_homeomorphSphere_apply u)
      have hhS'_eq : hS' = Circle.conjHomeomorph * hS := by
        ext1 u
        apply Subtype.ext
        rw [Homeomorph.mul_apply, Circle.coe_conjHomeomorph_apply, hhS'_coe, hg₃'₀_eq,
          Homeomorph.trans_apply, ← hhS_coe]; rfl
      have horient_hS' : Homeomorph.circleOrientationHom hS' = 1 := by
        rw [hhS'_eq, map_mul, Homeomorph.circleOrientationHom_conjHomeomorph, hm1]; decide
      obtain ⟨Φ_S', hΦS'⟩ := Homeomorph.exists_ambientIsotopy_circle_of_circleOrientationHom_eq_one
        hS'.symm (by rw [show hS'.symm = hS'⁻¹ from rfl, map_inv, horient_hS', inv_one])
      let Φ₄' := extendBoundedComplexIsotopy (collarCircleIsotopy Φ_S')
        (fun t z hz ↦ (collarCircleIsotopy_apply Φ_S' t z).trans
          (collarCircleFun_eq_self_of_outside Φ_S' t (Or.inr hz)))
      let g₄' : OnePoint ℂ ≃ₜ OnePoint ℂ := Φ₄'.finalHomeomorph * g₃'
      have hg₄'_inf : g₄' ∞ = ∞ := by
        change Φ₄'.finalHomeomorph (g₃' ∞) = ∞
        rw [hg₃'_inf, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
          TauCeti.AmbientIsotopy.final_apply]; rfl
      have hg₄'_zero : g₄' ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
        change Φ₄'.finalHomeomorph (g₃' ((0 : ℂ) : OnePoint ℂ)) = ((0 : ℂ) : OnePoint ℂ)
        rw [hg₃'_zero, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
          TauCeti.AmbientIsotopy.final_apply]
        dsimp only [Φ₄']
        rw [extendBoundedComplexIsotopy_apply_coe, collarCircleIsotopy_apply]
        exact congrArg ((↑) : ℂ → OnePoint ℂ)
          (collarCircleFun_eq_self_of_outside Φ_S' 1 (Or.inl (by norm_num)))
      have hg₄'_sph : ∀ z ∈ sphere (0 : ℂ) 1, g₄' (z : OnePoint ℂ) = (z : OnePoint ℂ) :=
        fun z hz => by
          change Φ₄'.finalHomeomorph (g₃' (z : OnePoint ℂ)) = (z : OnePoint ℂ)
          rw [← coe_restrictToComplex g₃' hg₃'_inf z, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
            TauCeti.AmbientIsotopy.final_apply]
          dsimp only [Φ₄']
          rw [extendBoundedComplexIsotopy_apply_coe, collarCircleIsotopy_apply]
          let u : Circle := ⟨z, by simpa [Submonoid.unitSphere] using hz⟩
          have hu : restrictToComplex g₃' hg₃'_inf z = (hS' u : ℂ) := (hhS'_coe u).symm
          rw [hu]
          have hval : collarCircleFun Φ_S' (1, (hS' u : ℂ)) = (hS'.symm (hS' u) : ℂ) := by
            unfold collarCircleFun
            rw [dite_eq_right (Circle.coe_ne_zero (hS' u)), Circle.norm_coe, one_smul,
              show mulI 1 (collarBump 1) = 1 from Subtype.ext (by norm_num [mulI, collarBump]),
              show unitCircleOfNeZero (hS' u : ℂ) (Circle.coe_ne_zero (hS' u)) = hS' u from
                Subtype.ext (by simp [unitCircleOfNeZero]),
              ← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply,
              hΦS']
          rw [hval, hS'.symm_apply_apply]
      obtain ⟨Φ₅', hΦ₅'_fin, -⟩ :=
        mem_isotopyFixInfty_of_fix_sphere_zero_infty g₄' hg₄'_inf hg₄'_zero hg₄'_sph
      have hg₄'_mem : g₄' ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) :=
        Homeomorph.mem_isotopyIdentitySubgroup_iff.mpr ⟨Φ₅', hΦ₅'_fin⟩
      have hg₃'_mem : g₃' ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) := by
        have hmul : g₃' = Φ₄'.finalHomeomorph⁻¹ * g₄' := by dsimp [g₄']; group
        rw [hmul]
        exact mul_mem (inv_mem (Homeomorph.mem_isotopyIdentitySubgroup_iff.mpr ⟨Φ₄', rfl⟩)) hg₄'_mem
      have hconj_mem : onePointConj ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) := by
        have hmul : onePointConj = g₃' * g₃⁻¹ := by dsimp [g₃']; group
        rw [hmul]
        exact mul_mem hg₃'_mem (inv_mem hg₃_mem)
      exact onePointConj_notMem_isotopyIdentitySubgroup hconj_mem
  obtain ⟨Φ_S, hΦS⟩ := Homeomorph.exists_ambientIsotopy_circle_of_circleOrientationHom_eq_one
    hS.symm (by rw [show hS.symm = hS⁻¹ from rfl, map_inv, horient_hS, inv_one])
  let Φ₄ := extendBoundedComplexIsotopy (collarCircleIsotopy Φ_S)
    (fun t z hz ↦ (collarCircleIsotopy_apply Φ_S t z).trans
      (collarCircleFun_eq_self_of_outside Φ_S t (Or.inr hz)))
  have hΦ₄_inf : ∀ t : I, Φ₄.toContinuousMap (t, ∞) = ∞ := fun _ => rfl
  let g₄ : OnePoint ℂ ≃ₜ OnePoint ℂ := Φ₄.finalHomeomorph * g₃
  have hg₄_inf : g₄ ∞ = ∞ := by
    change Φ₄.finalHomeomorph (g₃ ∞) = ∞; rw [hg₃_inf]
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]; rfl
  have hg₄_zero : g₄ ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    change Φ₄.finalHomeomorph (g₃ ((0 : ℂ) : OnePoint ℂ)) = ((0 : ℂ) : OnePoint ℂ)
    rw [hg₃_zero, TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    dsimp only [Φ₄]
    rw [extendBoundedComplexIsotopy_apply_coe, collarCircleIsotopy_apply]
    exact congrArg ((↑) : ℂ → OnePoint ℂ)
      (collarCircleFun_eq_self_of_outside Φ_S 1 (Or.inl (by norm_num)))
  have hhS_coe (u : Circle) : (hS u : ℂ) = restrictToComplex g₃ hg₃_inf (u : ℂ) := by
    rw [show hS u = Circle.homeomorphSphere.symm ((Homeomorph.setCongr hg₃_sph)
        (((restrictToComplex g₃ hg₃_inf).image (sphere 0 1))
          (Circle.homeomorphSphere u))) from rfl,
      Circle.coe_homeomorphSphere_symm_apply]
    change restrictToComplex g₃ hg₃_inf (Circle.homeomorphSphere u : ℂ) = _
    exact congrArg (restrictToComplex g₃ hg₃_inf) (Circle.coe_homeomorphSphere_apply u)
  have hg₄_sph : ∀ z ∈ sphere (0 : ℂ) 1, g₄ (z : OnePoint ℂ) = (z : OnePoint ℂ) := fun z hz ↦ by
    change Φ₄.finalHomeomorph (g₃ (z : OnePoint ℂ)) = (z : OnePoint ℂ)
    rw [← coe_restrictToComplex g₃ hg₃_inf z, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
      TauCeti.AmbientIsotopy.final_apply]
    dsimp only [Φ₄]
    rw [extendBoundedComplexIsotopy_apply_coe, collarCircleIsotopy_apply]
    let u : Circle := ⟨z, by simpa [Submonoid.unitSphere] using hz⟩
    have hu : restrictToComplex g₃ hg₃_inf z = (hS u : ℂ) := (hhS_coe u).symm
    rw [hu]
    have hval : collarCircleFun Φ_S (1, (hS u : ℂ)) = (hS.symm (hS u) : ℂ) := by
      unfold collarCircleFun
      rw [dite_eq_right (Circle.coe_ne_zero (hS u)), Circle.norm_coe, one_smul,
        show mulI 1 (collarBump 1) = 1 from Subtype.ext (by norm_num [mulI, collarBump]),
        show unitCircleOfNeZero (hS u : ℂ) (Circle.coe_ne_zero (hS u)) = hS u from
          Subtype.ext (by simp [unitCircleOfNeZero]),
        ← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, hΦS]
    rw [hval, hS.symm_apply_apply]
  obtain ⟨Φ₅, hΦ₅_fin, hΦ₅_inf⟩ :=
    mem_isotopyFixInfty_of_fix_sphere_zero_infty g₄ hg₄_inf hg₄_zero hg₄_sph
  let Φtot := Φ₅.trans ((Φ₂.trans Φ₃).trans Φ₄).symm
  refine ⟨Φtot, ?_, fun t => ?_⟩
  · ext x
    dsimp only [Φtot]
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_trans, TauCeti.AmbientIsotopy.finalHomeomorph_symm,
      hΦ₅_fin, Homeomorph.trans_apply,
      TauCeti.AmbientIsotopy.finalHomeomorph_trans, TauCeti.AmbientIsotopy.finalHomeomorph_trans]
    simp only [Homeomorph.symm_trans_apply, g₄, g₃, g₂, Homeomorph.mul_apply,
      Homeomorph.symm_apply_apply]
  · have h_trans_inf : ∀ t : I, ((Φ₂.trans Φ₃).trans Φ₄).toContinuousMap (t, ∞) = ∞ := fun t => by
      rw [TauCeti.AmbientIsotopy.trans_apply, TauCeti.AmbientIsotopy.trans_apply,
        hΦ₂_inf t, hΦ₃_inf t, hΦ₄_inf t]
    have h_symm_inf : ((Φ₂.trans Φ₃).trans Φ₄).symm.toContinuousMap (t, ∞) = ∞ :=
      (((Φ₂.trans Φ₃).trans Φ₄).isHomeomorph_apply t).injective <| by
        rw [TauCeti.AmbientIsotopy.apply_symm_apply_slice, h_trans_inf t]
    rw [TauCeti.AmbientIsotopy.trans_apply, hΦ₅_inf t, h_symm_inf]

private def mobiusToInfty (a : OnePoint ℂ) :
    {μ : OnePoint ℂ ≃ₜ OnePoint ℂ // μ ∞ = a} := by
  induction a using OnePoint.rec with
  | infty => exact ⟨Homeomorph.refl _, rfl⟩
  | coe z =>
    let g : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero !![z, 1; 1, 0] (by simp)
    exact ⟨Homeomorph.smul g, by
      change g • (∞ : OnePoint ℂ) = (z : OnePoint ℂ)
      rw [OnePoint.smul_infty_eq_ite]
      simp [g, Matrix.GeneralLinearGroup.mkOfDetNeZero]⟩

/-- Lifting an ambient isotopy of `OnePoint ℂ` fixing finite `F` pointwise and having
null-homotopic trace at `p ∉ F` in `Fᶜ` to an ambient isotopy with the same final homeomorphism
fixing `p` and every point of `F` pointwise for all `t ∈ I`. -/
theorem exists_ambientIsotopy_fix_point_of_nullhomotopic_trace
    (F : Finset (OnePoint ℂ)) {p : OnePoint ℂ} (hpF : p ∉ F)
    (H : TauCeti.AmbientIsotopy (OnePoint ℂ))
    (hHF : ∀ (t : I) (x : OnePoint ℂ), x ∈ F → H.toContinuousMap (t, x) = x)
    (hHp : H.finalHomeomorph p = p)
    (hnull : Path.Homotopic
      ({ toFun := fun t => ⟨H.toContinuousMap (t, p), fun hx => by
            have := (H.isHomeomorph_apply t).injective (hHF t _ (Finset.mem_coe.mp hx)).symm
            exact hpF (this ▸ Finset.mem_coe.mp hx)⟩
         continuous_toFun :=
           (H.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
         source' := Subtype.ext (H.map_zero_left p)
         target' := Subtype.ext (by
           dsimp only
           rw [← TauCeti.AmbientIsotopy.final_apply,
             ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, hHp]) } :
        Path (⟨p, Finset.mem_coe.not.mpr hpF⟩ : ↥((F : Set (OnePoint ℂ))ᶜ)) _)
      (Path.refl _)) :
    ∃ H' : TauCeti.AmbientIsotopy (OnePoint ℂ),
      H'.finalHomeomorph = H.finalHomeomorph ∧
      ∀ (t : I) (x : OnePoint ℂ), (x = p ∨ x ∈ F) → H'.toContinuousMap (t, x) = x := by
  classical
  by_cases hFe : F = ∅
  · subst hFe
    obtain ⟨μ, hμ⟩ := mobiusToInfty p
    let g₁ : OnePoint ℂ ≃ₜ OnePoint ℂ := μ.trans (H.finalHomeomorph.trans μ.symm)
    have hg₁_inf : g₁ ∞ = ∞ := by
      dsimp [g₁]
      rw [hμ, hHp, Homeomorph.symm_apply_eq]
      exact hμ.symm
    have hg₁_mem : g₁ ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ) := by
      refine Homeomorph.mem_isotopyIdentitySubgroup_iff.mpr ⟨H.conj μ.symm, ?_⟩
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_conj]
      ext x; simp [g₁]
    obtain ⟨Φ₁, hΦ₁_fin, hΦ₁_inf⟩ :=
      mem_isotopyFixInfty_of_fix_infty_orient_one g₁ hg₁_inf hg₁_mem
    refine ⟨Φ₁.conj μ, ?_, fun t x hx => ?_⟩
    · rw [TauCeti.AmbientIsotopy.finalHomeomorph_conj, hΦ₁_fin]
      ext x; simp [g₁]
    · rcases hx with rfl | hxF
      · rw [TauCeti.AmbientIsotopy.conj_apply, ← hμ, μ.symm_apply_apply, hΦ₁_inf t]
      · exact absurd hxF (Finset.notMem_empty _)
  · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hFe
    obtain ⟨μ, hμ⟩ := mobiusToInfty a
    let H₁ := H.conj μ.symm
    have hH₁_fin : H₁.finalHomeomorph = μ.trans (H.finalHomeomorph.trans μ.symm) := by
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_conj]; ext x; simp
    have hH₁_inf : ∀ t : I, H₁.toContinuousMap (t, ∞) = ∞ := fun t => by
      rw [TauCeti.AmbientIsotopy.conj_apply, Homeomorph.symm_symm, hμ, hHF t a ha,
        Homeomorph.symm_apply_eq]; exact hμ.symm
    let Fa := F.erase a
    have hFa_ne : ∀ x ∈ Fa, μ.symm x ≠ ∞ := fun x hx hinf => by
      have hxa : x = a := (μ.apply_symm_apply x).symm.trans (hinf ▸ hμ)
      exact (Finset.mem_erase.mp hx).1 hxa
    let S : Finset ℂ := Fa.attach.image fun x =>
      (OnePoint.ne_infty_iff_exists.mp (hFa_ne x.1 x.2)).choose
    have hp_ne : μ.symm p ≠ ∞ := fun hinf => by
      have hpa : p = a := (μ.apply_symm_apply p).symm.trans (hinf ▸ hμ)
      exact hpF (hpa ▸ ha)
    let p₀ : ℂ := (OnePoint.ne_infty_iff_exists.mp hp_ne).choose
    have hp₀_eq : (p₀ : OnePoint ℂ) = μ.symm p :=
      (OnePoint.ne_infty_iff_exists.mp hp_ne).choose_spec
    have hp₀S : p₀ ∉ S := by
      intro hpS
      obtain ⟨⟨x, hx⟩, -, hxp⟩ := Finset.mem_image.mp hpS
      have hspec := (OnePoint.ne_infty_iff_exists.mp (hFa_ne x hx)).choose_spec
      have heq : μ.symm p = μ.symm x := hp₀_eq.symm.trans (congrArg ((↑) : ℂ → OnePoint ℂ) hxp.symm
        |>.trans hspec)
      exact hpF (μ.symm.injective heq ▸ Finset.mem_of_mem_erase hx)
    have hH₁_S : ∀ t : I, ∀ s ∈ S, H₁.toContinuousMap (t, (s : OnePoint ℂ)) = (s : OnePoint ℂ) :=
      fun t s hs => by
        obtain ⟨⟨x, hx⟩, -, rfl⟩ := Finset.mem_image.mp hs
        have hspec := (OnePoint.ne_infty_iff_exists.mp (hFa_ne x hx)).choose_spec
        rw [hspec, TauCeti.AmbientIsotopy.conj_apply, Homeomorph.symm_symm, μ.apply_symm_apply,
          hHF t x (Finset.mem_of_mem_erase hx)]
    have hH₁_p₀ : H₁.finalHomeomorph (p₀ : OnePoint ℂ) = (p₀ : OnePoint ℂ) := by
      rw [hp₀_eq, hH₁_fin, Homeomorph.trans_apply, Homeomorph.trans_apply, μ.apply_symm_apply, hHp]
    have h_not_mem (x : ↥((F : Set (OnePoint ℂ))ᶜ)) : μ.symm x.1 ≠ ∞ := fun hinf =>
      x.2 (((μ.apply_symm_apply x.1).symm.trans (hinf ▸ hμ)) ▸ ha)
    let eFC : ↥((F : Set (OnePoint ℂ))ᶜ) ≃ₜ ↥((S : Set ℂ)ᶜ) :=
      { toFun := fun x => ⟨(OnePoint.ne_infty_iff_exists.mp (h_not_mem x)).choose, fun hs => by
          obtain ⟨⟨y, hy⟩, -, hys⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
          have hspecx := (OnePoint.ne_infty_iff_exists.mp (h_not_mem x)).choose_spec
          have hspecy := (OnePoint.ne_infty_iff_exists.mp (hFa_ne y hy)).choose_spec
          have heq : μ.symm x.1 = μ.symm y := hspecx.symm.trans
            ((congrArg ((↑) : ℂ → OnePoint ℂ) hys.symm).trans hspecy)
          exact x.2 (μ.symm.injective heq ▸ Finset.mem_of_mem_erase hy)⟩
        invFun := fun z => ⟨μ (z.1 : OnePoint ℂ), fun hx => by
          have hz_ne_a : μ (z.1 : OnePoint ℂ) ≠ a := fun h => by
            have hinf := μ.injective (h.trans hμ.symm)
            exact OnePoint.coe_ne_infty z.1 hinf
          have hmem_Fa : μ (z.1 : OnePoint ℂ) ∈ Fa := Finset.mem_erase.mpr ⟨hz_ne_a, hx⟩
          refine z.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨_, hmem_Fa⟩, Finset.mem_attach _ _,
            OnePoint.coe_injective ?_⟩))
          rw [(OnePoint.ne_infty_iff_exists.mp (hFa_ne _ hmem_Fa)).choose_spec,
            μ.symm_apply_apply]⟩
        left_inv := fun x => Subtype.ext <| by
          have hspec := (OnePoint.ne_infty_iff_exists.mp (h_not_mem x)).choose_spec
          dsimp only
          rw [hspec, μ.apply_symm_apply]
        right_inv := fun z => Subtype.ext <| OnePoint.coe_injective <| by
          have h_ne : μ.symm (μ (z.1 : OnePoint ℂ)) ≠ ∞ := by
            rw [μ.symm_apply_apply]; exact OnePoint.coe_ne_infty z.1
          have hspec := (OnePoint.ne_infty_iff_exists.mp h_ne).choose_spec
          rw [hspec, μ.symm_apply_apply]
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          rw [OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff]
          have hcomp : ((↑) : ℂ → OnePoint ℂ) ∘ (fun x : ↥((F : Set (OnePoint ℂ))ᶜ) =>
              (OnePoint.ne_infty_iff_exists.mp (h_not_mem x)).choose) = fun x => μ.symm x.1 :=
            funext fun x => (OnePoint.ne_infty_iff_exists.mp (h_not_mem x)).choose_spec
          rw [hcomp]
          exact μ.symm.continuous.comp continuous_subtype_val
        continuous_invFun := Continuous.subtype_mk
          (μ.continuous.comp (OnePoint.continuous_coe.comp continuous_subtype_val)) _ }
    let γ₀ : Path (⟨p, Finset.mem_coe.not.mpr hpF⟩ : ↥((F : Set (OnePoint ℂ))ᶜ))
        ⟨p, Finset.mem_coe.not.mpr hpF⟩ :=
      { toFun := fun t => ⟨H.toContinuousMap (t, p), fun hx => by
            have := (H.isHomeomorph_apply t).injective (hHF t _ (Finset.mem_coe.mp hx)).symm
            exact hpF (this ▸ Finset.mem_coe.mp hx)⟩
        continuous_toFun :=
          (H.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
        source' := Subtype.ext (H.map_zero_left p)
        target' := Subtype.ext (by
          dsimp only
          rw [← TauCeti.AmbientIsotopy.final_apply,
            ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, hHp]) }
    have hnull' : Path.Homotopic
        ({ toFun := fun t => ⟨(OnePoint.ne_infty_iff_exists.mp (fun h => OnePoint.coe_ne_infty p₀
              ((H₁.isHomeomorph_apply t).injective (h.trans (hH₁_inf t).symm)))).choose,
            fun hs => by
              have hspec := (OnePoint.ne_infty_iff_exists.mp (fun h => OnePoint.coe_ne_infty p₀
                ((H₁.isHomeomorph_apply t).injective (h.trans (hH₁_inf t).symm)))).choose_spec
              have heq := (H₁.isHomeomorph_apply t).injective
                (hspec.symm.trans (hH₁_S t _ (Finset.mem_coe.mp hs)).symm)
              exact hp₀S (OnePoint.coe_injective heq ▸ Finset.mem_coe.mp hs)⟩
           continuous_toFun := by
             refine Continuous.subtype_mk ?_ _
             rw [OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff]
             have hcomp : ((↑) : ℂ → OnePoint ℂ) ∘ (fun t : I =>
                 (OnePoint.ne_infty_iff_exists.mp (fun h => OnePoint.coe_ne_infty p₀
                   ((H₁.isHomeomorph_apply t).injective (h.trans (hH₁_inf t).symm)))).choose) =
                 fun t => H₁.toContinuousMap (t, (p₀ : OnePoint ℂ)) :=
               funext fun t => (OnePoint.ne_infty_iff_exists.mp (fun h => OnePoint.coe_ne_infty p₀
                 ((H₁.isHomeomorph_apply t).injective (h.trans (hH₁_inf t).symm)))).choose_spec
             rw [hcomp]
             exact H₁.continuous.comp (continuous_id.prodMk continuous_const)
           source' := Subtype.ext (OnePoint.coe_injective (by
             have hspec := (OnePoint.ne_infty_iff_exists.mp (fun h => OnePoint.coe_ne_infty p₀
               ((H₁.isHomeomorph_apply 0).injective (h.trans (hH₁_inf 0).symm)))).choose_spec
             rw [hspec, H₁.map_zero_left]))
           target' := Subtype.ext (OnePoint.coe_injective (by
             have hspec := (OnePoint.ne_infty_iff_exists.mp (fun h => OnePoint.coe_ne_infty p₀
               ((H₁.isHomeomorph_apply 1).injective (h.trans (hH₁_inf 1).symm)))).choose_spec
             rw [hspec, ← TauCeti.AmbientIsotopy.final_apply,
               ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, hH₁_p₀])) } :
          Path (⟨p₀, Finset.mem_coe.not.mpr hp₀S⟩ : ↥((S : Set ℂ)ᶜ)) _)
        (Path.refl _) := by
      have he_p : eFC ⟨p, Finset.mem_coe.not.mpr hpF⟩ = ⟨p₀, Finset.mem_coe.not.mpr hp₀S⟩ := by
        apply Subtype.ext; apply OnePoint.coe_injective
        rw [hp₀_eq]
        exact (OnePoint.ne_infty_iff_exists.mp
          (h_not_mem ⟨p, Finset.mem_coe.not.mpr hpF⟩)).choose_spec
      have hmap : ((γ₀.map eFC.continuous).cast he_p he_p).Homotopic
          (((Path.refl (⟨p, Finset.mem_coe.not.mpr hpF⟩ :
            ↥((F : Set (OnePoint ℂ))ᶜ))).map eFC.continuous).cast he_p he_p) :=
        (hnull.map (eFC : C(↥((F : Set (OnePoint ℂ))ᶜ), ↥((S : Set ℂ)ᶜ)))).pathCast he_p he_p
      have hrefl : ((Path.refl (⟨p, Finset.mem_coe.not.mpr hpF⟩ :
          ↥((F : Set (OnePoint ℂ))ᶜ))).map eFC.continuous).cast he_p he_p =
          Path.refl (⟨p₀, Finset.mem_coe.not.mpr hp₀S⟩ : ↥((S : Set ℂ)ᶜ)) := by
        ext t; rfl
      rw [hrefl] at hmap
      have hpath_eq :
          ({ toFun := fun t => ⟨(OnePoint.ne_infty_iff_exists.mp (fun h => OnePoint.coe_ne_infty p₀
                ((H₁.isHomeomorph_apply t).injective (h.trans (hH₁_inf t).symm)))).choose,
              fun hs => by
                have hspec := (OnePoint.ne_infty_iff_exists.mp (fun h => OnePoint.coe_ne_infty p₀
                  ((H₁.isHomeomorph_apply t).injective (h.trans (hH₁_inf t).symm)))).choose_spec
                have heq := (H₁.isHomeomorph_apply t).injective
                  (hspec.symm.trans (hH₁_S t _ (Finset.mem_coe.mp hs)).symm)
                exact hp₀S (OnePoint.coe_injective heq ▸ Finset.mem_coe.mp hs)⟩
             continuous_toFun := by
               refine Continuous.subtype_mk ?_ _
               rw [OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff]
               have hcomp : ((↑) : ℂ → OnePoint ℂ) ∘ (fun t : I =>
                   (OnePoint.ne_infty_iff_exists.mp (fun h => OnePoint.coe_ne_infty p₀
                     ((H₁.isHomeomorph_apply t).injective (h.trans (hH₁_inf t).symm)))).choose) =
                   fun t => H₁.toContinuousMap (t, (p₀ : OnePoint ℂ)) :=
                 funext fun t => (OnePoint.ne_infty_iff_exists.mp (fun h => OnePoint.coe_ne_infty p₀
                   ((H₁.isHomeomorph_apply t).injective (h.trans (hH₁_inf t).symm)))).choose_spec
               rw [hcomp]
               exact H₁.continuous.comp (continuous_id.prodMk continuous_const)
             source' := Subtype.ext (OnePoint.coe_injective (by
               have hspec := (OnePoint.ne_infty_iff_exists.mp (fun h => OnePoint.coe_ne_infty p₀
                 ((H₁.isHomeomorph_apply 0).injective (h.trans (hH₁_inf 0).symm)))).choose_spec
               rw [hspec, H₁.map_zero_left]))
             target' := Subtype.ext (OnePoint.coe_injective (by
               have hspec := (OnePoint.ne_infty_iff_exists.mp (fun h => OnePoint.coe_ne_infty p₀
                 ((H₁.isHomeomorph_apply 1).injective (h.trans (hH₁_inf 1).symm)))).choose_spec
               rw [hspec, ← TauCeti.AmbientIsotopy.final_apply,
                 ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, hH₁_p₀])) } :
            Path (⟨p₀, Finset.mem_coe.not.mpr hp₀S⟩ : ↥((S : Set ℂ)ᶜ))
              ⟨p₀, Finset.mem_coe.not.mpr hp₀S⟩) =
          ((γ₀.map eFC.continuous).cast he_p he_p) := by
        ext t; apply OnePoint.coe_injective
        have hL : ((OnePoint.ne_infty_iff_exists.mp (fun h => OnePoint.coe_ne_infty p₀
            ((H₁.isHomeomorph_apply t).injective (h.trans (hH₁_inf t).symm)))).choose :
            OnePoint ℂ) = H₁.toContinuousMap (t, (p₀ : OnePoint ℂ)) :=
          (OnePoint.ne_infty_iff_exists.mp (fun h => OnePoint.coe_ne_infty p₀
            ((H₁.isHomeomorph_apply t).injective (h.trans (hH₁_inf t).symm)))).choose_spec
        have hR : ((eFC (γ₀ t) : ↥((S : Set ℂ)ᶜ)) : OnePoint ℂ) =
            μ.symm (H.toContinuousMap (t, p)) :=
          (OnePoint.ne_infty_iff_exists.mp (h_not_mem (γ₀ t))).choose_spec
        have hmid : H₁.toContinuousMap (t, (p₀ : OnePoint ℂ)) =
            μ.symm (H.toContinuousMap (t, p)) := by
          rw [TauCeti.AmbientIsotopy.conj_apply, Homeomorph.symm_symm, hp₀_eq, μ.apply_symm_apply]
        exact hL.trans (hmid.trans hR.symm)
      rw [hpath_eq]
      exact hmap
    obtain ⟨Ψ, hΨ_fin, hΨ_inf, hΨ_S, hΨ_p₀⟩ :=
      exists_ambientIsotopy_fix_point_of_nullhomotopic_trace_complex S hp₀S H₁ hH₁_inf hH₁_S
        hH₁_p₀ hnull'
    refine ⟨Ψ.conj μ, ?_, fun t x hx => ?_⟩
    · rw [TauCeti.AmbientIsotopy.finalHomeomorph_conj, hΨ_fin, hH₁_fin]
      ext x; simp
    · rcases hx with rfl | hxF
      · rw [TauCeti.AmbientIsotopy.conj_apply, ← hp₀_eq, hΨ_p₀ t, hp₀_eq, μ.apply_symm_apply]
      · by_cases hxa : x = a
        · subst hxa; rw [TauCeti.AmbientIsotopy.conj_apply, ← hμ, μ.symm_apply_apply, hΨ_inf t]
        · have hxFa : x ∈ Fa := Finset.mem_erase.mpr ⟨hxa, hxF⟩
          let s : ℂ := (OnePoint.ne_infty_iff_exists.mp (hFa_ne x hxFa)).choose
          have hsS : s ∈ S := Finset.mem_image.mpr ⟨⟨x, hxFa⟩, Finset.mem_attach _ _, rfl⟩
          have hs_eq : (s : OnePoint ℂ) = μ.symm x :=
            (OnePoint.ne_infty_iff_exists.mp (hFa_ne x hxFa)).choose_spec
          rw [TauCeti.AmbientIsotopy.conj_apply, ← hs_eq, hΨ_S t s hsS, hs_eq, μ.apply_symm_apply]

end FixPointNullhomotopic

end TopologicalSpace
