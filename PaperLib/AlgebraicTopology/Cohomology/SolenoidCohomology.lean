module

public import PaperLib.AlgebraicTopology.Cohomology.Bruschlinsky
public import PaperLib.Topology.Connected.Solenoid
public import TauCeti.Topology.Circle.Degree

import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.UniformSpace.Compact

/-!
# Lifting Properties and Degree-1 Cohomology of Sequence Solenoids

This module develops covering-like lifting properties for `TopologicalSpace.circleProj d` on
`TopologicalSpace.SequenceSolenoid d` and computes the degree-1 circle homotopy group
`Additive (ContinuousMap.Homotopic.Quotient (SequenceSolenoid d) Circle)` and degree-1
Alexander--Spanier cohomology `ASCohomology (SequenceSolenoid d) 1` in terms of the sequence
rational subgroup `dyadicSequenceSubgroup d ≤ ℚ`, specializing to `PadicSolenoid p` and `ℚ` for
`AdelicSolenoid`.
-/

public section

open Real Set Topology
open scoped unitInterval

/-! ### 1. Unique, Simply-Connected, and Homotopy Lifting along `circleProj` -/

namespace TopologicalSpace

namespace SequenceSolenoid

/-- Two continuous maps from a connected space `W` into `SequenceSolenoid d` (`∀ n, 1 ≤ d n`) that
agree after postcomposing with `circleProj d` and agree at one point `w₀` are equal. -/
theorem eq_of_circleProj_comp_eq {W : Type*} [TopologicalSpace W] [ConnectedSpace W]
    {d : ℕ → ℕ} (hd : ∀ n, 1 ≤ d n) {f g : C(W, SequenceSolenoid d)} {w₀ : W}
    (hproj : ∀ w, circleProj d (f w) = circleProj d (g w)) (h0 : f w₀ = g w₀) : f = g := by
  have hmem : ∀ w : W, f w - g w ∈ solenoidFiber d := fun w ↦ by
    rw [mem_solenoidFiber_iff]
    apply AddCircle.injective_toCircle one_ne_zero
    have heq : AddCircle.toCircle ((f w - g w).1 0) =
        circleProj d (f w) * (circleProj d (g w))⁻¹ := by
      simp [circleProj_apply, sub_eq_add_neg, AddCircle.toCircle_add, AddCircle.toCircle_neg]
    rw [heq, hproj w, mul_inv_cancel, AddCircle.toCircle_zero]
  let α : W → solenoidFiber d := fun w ↦ ⟨f w - g w, hmem w⟩
  have hα_cont : Continuous α := (f.continuous.sub g.continuous).subtype_mk hmem
  have : TotallyDisconnectedSpace (solenoidFiber d) := totallyDisconnectedSpace_solenoidFiber hd
  ext1 w
  have heqw := (TotallyDisconnectedSpace.eq_of_continuous α hα_cont w w₀).trans
    (Subtype.ext (by simp [α, h0]) : α w₀ = 0)
  exact sub_eq_zero.mp (congrArg Subtype.val heqw)

/-- Any continuous map `φ : C(W, Circle)` from a locally path-connected simply connected space `W`
with `φ w₀ = 1` admits a unique continuous lift `f : C(W, SequenceSolenoid d)` satisfying
`f w₀ = 0` and `(circleProjC d).comp f = φ`. -/
theorem existsUnique_lift_of_simplyConnectedSpace {W : Type*} [TopologicalSpace W]
    [LocallyPathConnectedSpace W] [SimplyConnectedSpace W] {d : ℕ → ℕ} (hd : ∀ n, 1 ≤ d n)
    (w₀ : W) {φ : C(W, Circle)} (hφ : φ w₀ = 1) :
    ∃! f : C(W, SequenceSolenoid d), f w₀ = 0 ∧ (circleProjC d).comp f = φ := by
  obtain ⟨α, hα⟩ := ContinuousMap.hasPhaseLift_iff.mp
    (ContinuousMap.hasPhaseLift_of_simplyConnectedSpace φ)
  let θ : C(W, ℝ) := ⟨fun w ↦ (α w - α w₀) / (2 * π),
    ((α.continuous.sub continuous_const).div_const _)⟩
  have hθ0 : θ w₀ = 0 := by simp [θ]
  have hθ_exp : ∀ w, Circle.exp (2 * π * θ w) = φ w := fun w ↦ by
    have hα0 : Circle.exp (α w₀) = 1 := (hα w₀).trans hφ
    change Circle.exp (2 * π * ((α w - α w₀) / (2 * π))) = φ w
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_sub, hα w, hα0, div_one]
  refine ⟨⟨fun w ↦ realLift d hd (θ w), (continuous_realLift d hd).comp θ.continuous⟩,
    ⟨by simp [hθ0], ContinuousMap.ext fun w ↦ ?_⟩, ?_⟩
  · change circleProjC d (realLift d hd (θ w)) = φ w
    rw [circleProjC_apply, circleProj_realLift, hθ_exp w]
  · rintro g ⟨hg0, hgproj⟩
    refine eq_of_circleProj_comp_eq hd (fun w ↦ ?_) (by rw [hg0]; simp [hθ0])
    have hw := congrArg (fun k : C(W, Circle) ↦ k w) hgproj
    rw [ContinuousMap.comp_apply, circleProjC_apply] at hw
    change circleProj d (g w) = circleProj d (realLift d hd (θ w))
    rw [hw, circleProj_realLift, hθ_exp w]

private lemma circle_dist_eq (z w : Circle) : dist z w = ‖(z : ℂ) - (w : ℂ)‖ :=
  (Subtype.dist_eq z w).trans (Complex.dist_eq _ _)

private lemma continuousAt_cArg_mul_inv {X : Type*} [TopologicalSpace X] {a b : X → Circle}
    (ha : Continuous a) (hb : Continuous b) {x : X} (h : dist (a x) (b x) < 1 / 2) :
    ContinuousAt (fun y ↦ Complex.arg ((a y * (b y)⁻¹ : Circle) : ℂ)) x := by
  have hnorm : ‖(1 : ℂ) - ((a x * (b x)⁻¹ : Circle) : ℂ)‖ < 1 := by
    rw [show (1 : ℂ) - ((a x * (b x)⁻¹ : Circle) : ℂ) = ((b x : ℂ) - (a x : ℂ)) * (b x : ℂ)⁻¹ by
      rw [Circle.coe_mul, Circle.coe_inv]; field_simp [Circle.coe_ne_zero (b x)], norm_mul,
      norm_inv, Circle.norm_coe, inv_one, mul_one, norm_sub_rev, ← circle_dist_eq]
    linarith
  have hle := Complex.re_le_norm ((1 : ℂ) - ((a x * (b x)⁻¹ : Circle) : ℂ))
  simp only [Complex.sub_re, Complex.one_re] at hle
  exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith)))).comp
    (f := fun y ↦ ((a y * (b y)⁻¹ : Circle) : ℂ))
    (continuous_subtype_val.comp (ha.mul hb.inv)).continuousAt

/-- Homotopy lifting property for `circleProj d` over an arbitrary topological space `W`,
preserving stationarity at any basepoint `w₀` where `H` is constant. -/
theorem homotopy_lift_circleProj {W : Type*} [TopologicalSpace W] {d : ℕ → ℕ}
    (hd : ∀ n, 1 ≤ d n) (f₀ : C(W, SequenceSolenoid d)) {φ' : C(W, Circle)}
    (H : ContinuousMap.Homotopy ((circleProjC d).comp f₀) φ') :
    ∃ Hlift : C(I × W, SequenceSolenoid d),
      (∀ w, Hlift (0, w) = f₀ w) ∧
      (∀ t w, circleProj d (Hlift (t, w)) = H (t, w)) ∧
      (∀ w₀, (∀ t, H (t, w₀) = circleProj d (f₀ w₀)) → ∀ t, Hlift (t, w₀) = f₀ w₀) := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace
    ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let G : C(I × W, Circle) :=
    ⟨fun p ↦ H (p.1, p.2) * (H (0, p.2))⁻¹,
      (H.continuous.comp (.prodMk continuous_fst continuous_snd)).mul
        (H.continuous.comp (.prodMk continuous_const continuous_snd)).inv⟩
  have hG0 : ∀ w, G (0, w) = 1 := fun w ↦ mul_inv_cancel _
  have huniq : ∀ (w : W) {θ₁ θ₂ : C(I, ℝ)}, θ₁ 0 = 0 → θ₂ 0 = 0 →
      (∀ t, Circle.exp (2 * π * θ₁ t) = G (t, w)) →
      (∀ t, Circle.exp (2 * π * θ₂ t) = G (t, w)) → θ₁ = θ₂ := by
    intro w θ₁ θ₂ h1₀ h2₀ h1e h2e
    obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add_of_exp_eq
      (continuous_const.mul θ₁.continuous) (continuous_const.mul θ₂.continuous)
      fun t ↦ (h1e t).trans (h2e t).symm
    have hm0 : m = 0 := by
      have h0 : 2 * π * θ₁ 0 = 2 * π * θ₂ 0 + m * (2 * π) := by
        simpa using hm 0
      rw [h1₀, h2₀, mul_zero, zero_add] at h0
      exact_mod_cast (mul_eq_zero.mp h0.symm).resolve_right Real.two_pi_pos.ne'
    ext1 t
    have ht : 2 * π * θ₁ t = 2 * π * θ₂ t + m * (2 * π) := by
      simpa using hm t
    rw [hm0, Int.cast_zero, zero_mul, add_zero] at ht
    exact mul_left_cancel₀ Real.two_pi_pos.ne' ht
  have hex : ∀ w : W, ∃ θ : C(I, ℝ), θ 0 = 0 ∧ ∀ t, Circle.exp (2 * π * θ t) = G (t, w) := by
    intro w
    let gw : C(I, Circle) :=
      ⟨fun t ↦ G (t, w), G.continuous.comp (.prodMk continuous_id continuous_const)⟩
    have hlift : gw.HasPhaseLift :=
      ContinuousMap.Homotopic.Quotient.mk_eq_one_iff_hasPhaseLift.mp
        (ContinuousMap.Homotopic.Quotient.eq_one_of_contractibleSpace
          (ContinuousMap.Homotopic.Quotient.mk gw))
    refine ⟨⟨fun t ↦ (hlift.phaseLift t - hlift.phaseLift 0) / (2 * π),
      (hlift.phaseLift.continuous.sub continuous_const).div_const _⟩, by simp, fun t ↦ ?_⟩
    have h0 : Circle.exp (hlift.phaseLift 0) = 1 := (hlift.exp_phaseLift 0).trans (hG0 w)
    have hgt : gw t = G (t, w) := rfl
    change Circle.exp (2 * π * ((hlift.phaseLift t - hlift.phaseLift 0) / (2 * π))) = G (t, w)
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_sub, hlift.exp_phaseLift t, hgt, h0,
      div_one]
  choose θ hθ0 hθexp using hex
  have hθ_cont : Continuous (fun p : I × W ↦ θ p.2 p.1) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, w₀⟩
    have hn : IsOpen ((fun p : I × W ↦ dist (G p) (G (p.1, w₀))) ⁻¹' Iio (1 / 2)) :=
      isOpen_Iio.preimage
        (G.continuous.dist (G.continuous.comp (.prodMk continuous_fst continuous_const)))
    obtain ⟨V₁, U, _, hUo, hV₁univ, hw₀U, hUV⟩ := generalized_tube_lemma isCompact_univ
      isCompact_singleton hn (by
        rintro ⟨t, w⟩ ⟨_, hw⟩
        obtain rfl : w = w₀ := hw
        change dist (G (t, w)) (G (t, w)) < 1 / 2
        rw [dist_self]; norm_num)
    let ψ : I × W → ℝ :=
      fun p ↦ θ w₀ p.1 + Complex.arg ((G p * (G (p.1, w₀))⁻¹ : Circle) : ℂ) / (2 * π)
    have hψ : ContinuousAt ψ (t₀, w₀) :=
      ((θ w₀).continuous.comp continuous_fst).continuousAt.add
        ((continuousAt_cArg_mul_inv G.continuous
          (G.continuous.comp (.prodMk continuous_fst continuous_const)) (by
            simp [dist_self])).div_const _)
    refine hψ.congr ?_
    filter_upwards [(isOpen_univ.prod hUo).mem_nhds ⟨mem_univ t₀, hw₀U (mem_singleton w₀)⟩] with
      p hp
    have hθ_eq : θ p.2 = ⟨fun t ↦ ψ (t, p.2), (θ w₀).continuous.add
        ((continuous_iff_continuousAt.mpr fun t ↦ continuousAt_cArg_mul_inv
          (G.continuous.comp (.prodMk continuous_id continuous_const))
          (G.continuous.comp (.prodMk continuous_id continuous_const))
          (hUV ⟨hV₁univ (mem_univ t), hp.2⟩)).div_const _)⟩ := by
      refine huniq p.2 (hθ0 p.2) ?_ (hθexp p.2) fun t ↦ ?_
      · change θ w₀ 0 + Complex.arg ((G (0, p.2) * (G (0, w₀))⁻¹ : Circle) : ℂ) / (2 * π) = 0
        simp [hθ0 w₀, hG0]
      · change Circle.exp (2 * π *
          (θ w₀ t + Complex.arg ((G (t, p.2) * (G (t, w₀))⁻¹ : Circle) : ℂ) / (2 * π))) = _
        rw [mul_add, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_add, hθexp w₀ t,
          Circle.exp_arg, mul_comm (G (t, w₀)), mul_assoc, inv_mul_cancel, mul_one]
    exact congrArg (fun f : C(I, ℝ) ↦ f p.1) hθ_eq.symm
  let Hlift : C(I × W, SequenceSolenoid d) :=
    ⟨fun p ↦ f₀ p.2 + realLift d hd (θ p.2 p.1),
      (f₀.continuous.comp continuous_snd).add ((continuous_realLift d hd).comp hθ_cont)⟩
  refine ⟨Hlift, fun w ↦ by simp [Hlift, hθ0 w], fun t w ↦ ?_, fun w₀ hw₀ t ↦ ?_⟩
  · have hmul : circleProj d (f₀ w + realLift d hd (θ w t)) =
        circleProj d (f₀ w) * circleProj d (realLift d hd (θ w t)) := by
      simpa [circleProjHom_apply] using
        (circleProjHom d).map_mul (Multiplicative.ofAdd (f₀ w))
          (Multiplicative.ofAdd (realLift d hd (θ w t)))
    have h0w : circleProj d (f₀ w) = H (0, w) := by
      rw [← circleProjC_apply d (f₀ w), ← ContinuousMap.comp_apply (circleProjC d) f₀]
      exact (H.apply_zero w).symm
    have hGval : G (t, w) = H (t, w) * (H (0, w))⁻¹ := rfl
    change circleProj d (f₀ w + realLift d hd (θ w t)) = H (t, w)
    rw [hmul, circleProj_realLift, hθexp w t, h0w, hGval,
      mul_comm (H (0, w)), mul_assoc, inv_mul_cancel, mul_one]
  · have hGw₀ : ∀ s : I, G (s, w₀) = 1 := fun s ↦ by
      change H (s, w₀) * (H (0, w₀))⁻¹ = 1
      rw [hw₀ s, hw₀ 0, mul_inv_cancel]
    have hθ_zero : θ w₀ = 0 := huniq w₀ (hθ0 w₀) rfl (hθexp w₀) fun s ↦ by
      simp [hGw₀ s]
    change f₀ w₀ + realLift d hd (θ w₀ t) = f₀ w₀
    rw [hθ_zero, ContinuousMap.zero_apply, map_zero, add_zero]

/-- For a locally path-connected simply connected space `(W, w₀)` and `∀ n, 1 ≤ d n`,
postcomposition with `circleProjC d` induces a bijection
`[W, SequenceSolenoid d]_* ≃ [W, Circle]_*`. -/
noncomputable def circleProjPointedHomotopyEquiv {W : Type*} [TopologicalSpace W]
    [LocallyPathConnectedSpace W] [SimplyConnectedSpace W] (w₀ : W) {d : ℕ → ℕ}
    (hd : ∀ n, 1 ≤ d n) :
    TauCeti.PointedHomotopySet W w₀ (SequenceSolenoid d) 0 ≃
      TauCeti.PointedHomotopySet W w₀ Circle 1 :=
  Equiv.ofBijective
    (TauCeti.PointedHomotopySet.mapRight (circleProjC d) (by simp : circleProjC d 0 = 1)) ⟨by
      intro c₁ c₂ heq
      induction c₁ with | hmk u₁ =>
      induction c₂ with | hmk u₂ =>
      rw [TauCeti.PointedHomotopySet.mapRight_mk, TauCeti.PointedHomotopySet.mapRight_mk,
        TauCeti.PointedHomotopySet.mk_eq_mk_iff] at heq
      rw [TauCeti.PointedHomotopySet.mk_eq_mk_iff]
      obtain ⟨H⟩ := heq
      have hu₁0 : (circleProjC d).comp u₁.1 = (TauCeti.BasedMap.map (circleProjC d)
          (by simp : circleProjC d 0 = 1) u₁).1 := by
        ext w; simp [TauCeti.BasedMap.map_apply]
      have hu₂0 : (circleProjC d).comp u₂.1 = (TauCeti.BasedMap.map (circleProjC d)
          (by simp : circleProjC d 0 = 1) u₂).1 := by
        ext w; simp [TauCeti.BasedMap.map_apply]
      let H' : ContinuousMap.Homotopy ((circleProjC d).comp u₁.1) ((circleProjC d).comp u₂.1) :=
        { toContinuousMap := H.toContinuousMap
          map_zero_left := fun w ↦ by simp [hu₁0]
          map_one_left := fun w ↦ by simp [hu₂0] }
      obtain ⟨Hlift, hH0, hHproj, hHstat⟩ := homotopy_lift_circleProj hd u₁.1 H'
      have hw₀ : ∀ t : I, Hlift (t, w₀) = u₁.1 w₀ := hHstat w₀ fun t ↦ by
        have hprop : H.toContinuousMap (t, w₀) =
            (TauCeti.BasedMap.map (circleProjC d) (by simp : circleProjC d 0 = 1) u₁).1 w₀ :=
          H.prop' t w₀ (Set.mem_singleton w₀)
        have hpt : H' (t, w₀) = H.toContinuousMap (t, w₀) := rfl
        rw [hpt, hprop, ← hu₁0, ContinuousMap.comp_apply, circleProjC_apply]
      have h1 : Hlift.curry 1 = u₂.1 := by
        refine eq_of_circleProj_comp_eq (w₀ := w₀) hd (fun w ↦ ?_) ?_
        · exact (hHproj 1 w).trans
            ((H'.apply_one w).trans (by rw [ContinuousMap.comp_apply, circleProjC_apply]))
        · exact (hw₀ 1).trans (u₁.2.trans u₂.2.symm)
      exact ⟨{
        toContinuousMap := Hlift
        map_zero_left := hH0
        map_one_left := fun w ↦ by simpa using congrArg (fun f : C(W, SequenceSolenoid d) ↦ f w) h1
        prop' := fun t w hw ↦ by
          rw [Set.mem_singleton_iff.mp hw]
          exact hw₀ t }⟩, by
      intro c
      induction c with | hmk φ =>
      obtain ⟨f, ⟨hf0, hfproj⟩, -⟩ := existsUnique_lift_of_simplyConnectedSpace hd w₀ φ.2
      refine ⟨TauCeti.PointedHomotopySet.mk ⟨f, hf0⟩, ?_⟩
      rw [TauCeti.PointedHomotopySet.mapRight_mk]
      congr 1
      refine Subtype.ext (ContinuousMap.ext fun w ↦ ?_)
      have h := congrArg (fun k : C(W, Circle) ↦ k w) hfproj
      rw [ContinuousMap.comp_apply, circleProjC_apply] at h
      rw [TauCeti.BasedMap.map_apply, circleProjC_apply]
      exact h⟩

theorem circleProjPointedHomotopyEquiv_def {W : Type*} [TopologicalSpace W]
    [LocallyPathConnectedSpace W] [SimplyConnectedSpace W] (w₀ : W) {d : ℕ → ℕ}
    (hd : ∀ n, 1 ≤ d n) :
    ⇑(circleProjPointedHomotopyEquiv w₀ hd) =
      TauCeti.PointedHomotopySet.mapRight (circleProjC d) (by simp : circleProjC d 0 = 1) := by
  rfl

@[simp, grind =] theorem circleProjPointedHomotopyEquiv_apply {W : Type*} [TopologicalSpace W]
    [LocallyPathConnectedSpace W] [SimplyConnectedSpace W] (w₀ : W) {d : ℕ → ℕ}
    (hd : ∀ n, 1 ≤ d n) (u : TauCeti.BasedMap W (SequenceSolenoid d) w₀ 0) :
    circleProjPointedHomotopyEquiv w₀ hd (TauCeti.PointedHomotopySet.mk u) =
      TauCeti.PointedHomotopySet.mk
        (TauCeti.BasedMap.map (circleProjC d) (by simp : circleProjC d 0 = 1) u) := by
  rw [circleProjPointedHomotopyEquiv_def, TauCeti.PointedHomotopySet.mapRight_mk]

end SequenceSolenoid

end TopologicalSpace

/-! ### 2. Degree-1 Homotopy and Cohomology of `Circle` and `UnitAddCircle` -/

namespace AlgebraicTopology

private noncomputable def circleHomotopyDegHom :
    Additive (ContinuousMap.Homotopic.Quotient Circle Circle) →+ ℤ where
  toFun q := Quotient.lift (s := ContinuousMap.Homotopic.setoid Circle Circle)
    (fun f : C(Circle, Circle) ↦ Circle.degree (Circle.expLoop.map f.continuous))
    (fun f g ⟨H⟩ ↦ Circle.degree_eq_of_homotopy (Circle.expLoop.map f.continuous)
      (Circle.expLoop.map g.continuous)
      (H.toContinuousMap.comp ((ContinuousMap.id I).prodMap Circle.expLoop.toContinuousMap))
      (fun t ↦ H.apply_zero _) (fun t ↦ H.apply_one _) (fun s ↦ by
        simp [Circle.expLoop.source, Circle.expLoop.target])) q.toMul
  map_zero' := by
    change Circle.degree (Circle.expLoop.map (1 : C(Circle, Circle)).continuous) = 0
    exact Circle.degree_eq_of_sub_eq _ (θ := fun _ : I ↦ (0 : ℝ)) continuous_const
      (fun t ↦ by change Circle.exp 0 = (1 : C(Circle, Circle)) (Circle.expLoop t); simp)
      (by simp)
  map_add' q₁ q₂ := by
    induction q₁ using Additive.rec with | ofMul m₁ =>
    induction q₂ using Additive.rec with | ofMul m₂ =>
    induction m₁ using ContinuousMap.Homotopic.Quotient.ind with | h f₁ =>
    induction m₂ using ContinuousMap.Homotopic.Quotient.ind with | h f₂ =>
    exact Circle.degree_mul (Circle.expLoop.map f₁.continuous) (Circle.expLoop.map f₂.continuous)

private lemma circleHomotopyDegHom_bijective : Function.Bijective circleHomotopyDegHom := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q hq
    induction q using Additive.rec with | ofMul m =>
    induction m using ContinuousMap.Homotopic.Quotient.ind with | h f =>
    change Circle.degree (Circle.expLoop.map f.continuous) = 0 at hq
    obtain ⟨φ, hφ⟩ := Circle.exists_lift (Circle.expLoop.map f.continuous)
    have hφ10 : φ 1 = φ 0 := by
      have hsub := Circle.sub_eq_degree_mul (Circle.expLoop.map f.continuous) φ.continuous hφ
      rw [hq, Int.cast_zero, zero_mul, sub_eq_zero] at hsub
      exact hsub
    let π₀ : C(I, Circle) :=
      ⟨fun t ↦ Circle.exp (2 * π * t),
        Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)⟩
    have hπ₀_surj : Function.Surjective π₀ := fun z ↦ by
      by_cases hz : 0 ≤ Complex.arg z
      · refine ⟨⟨Complex.arg z / (2 * π), div_nonneg hz Real.two_pi_pos.le,
          (div_le_one Real.two_pi_pos).mpr (by linarith [Complex.arg_le_pi z])⟩, ?_⟩
        simp [π₀, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
      · have harg := Complex.neg_pi_lt_arg z
        refine ⟨⟨Complex.arg z / (2 * π) + 1, by
          have : -(1 / 2 : ℝ) < Complex.arg z / (2 * π) := by
            rw [lt_div_iff₀ Real.two_pi_pos]; linarith
          linarith, by
          have hneg : Complex.arg z < 0 := lt_of_not_ge hz
          have : Complex.arg z / (2 * π) < 0 := div_neg_of_neg_of_pos hneg Real.two_pi_pos
          linarith⟩, ?_⟩
        change Circle.exp (2 * π * (Complex.arg z / (2 * π) + 1)) = z
        rw [mul_add, mul_one, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_add,
          Circle.exp_two_pi, mul_one, Circle.exp_arg]
    have hπ₀_quot : Topology.IsQuotientMap π₀ :=
      π₀.continuous.isClosedMap.isQuotientMap π₀.continuous hπ₀_surj
    have hcompat : Function.FactorsThrough φ π₀ := by
      intro t₁ t₂ h12
      change Circle.exp (2 * π * t₁) = Circle.exp (2 * π * t₂) at h12
      rw [Circle.exp_eq_exp] at h12
      obtain ⟨k, hk⟩ := h12
      have hk_eq : (t₁ : ℝ) - (t₂ : ℝ) = k := by
        apply mul_left_cancel₀ Real.two_pi_pos.ne'
        linarith
      have hbd : |(k : ℝ)| ≤ 1 := by
        rw [← hk_eq, abs_le]
        exact ⟨by linarith [t₁.2.1, t₂.2.2], by linarith [t₁.2.2, t₂.2.1]⟩
      have hk_int : k = -1 ∨ k = 0 ∨ k = 1 := by
        rw [abs_le] at hbd
        have hk1 : -1 ≤ k ∧ k ≤ 1 := by exact_mod_cast hbd
        omega
      rcases hk_int with rfl | rfl | rfl
      · have ht1 : t₁ = 0 := Subtype.ext (by
          change (t₁ : ℝ) = 0; push_cast at hk_eq; linarith [t₁.2.1, t₂.2.2])
        have ht2 : t₂ = 1 := Subtype.ext (by
          change (t₂ : ℝ) = 1; push_cast at hk_eq; linarith [t₁.2.1, t₂.2.2])
        rw [ht1, ht2, hφ10]
      · have : t₁ = t₂ := Subtype.ext (by push_cast at hk_eq; linarith)
        rw [this]
      · have ht1 : t₁ = 1 := Subtype.ext (by
          change (t₁ : ℝ) = 1; push_cast at hk_eq; linarith [t₁.2.2, t₂.2.1])
        have ht2 : t₂ = 0 := Subtype.ext (by
          change (t₂ : ℝ) = 0; push_cast at hk_eq; linarith [t₁.2.2, t₂.2.1])
        rw [ht1, ht2, hφ10]
    let θ : C(Circle, ℝ) := hπ₀_quot.lift φ hcompat
    have hθ_exp : Circle.exp.comp θ = f := ContinuousMap.ext fun z ↦ by
      obtain ⟨t, rfl⟩ := hπ₀_surj z
      have hcomp : θ (π₀ t) = φ t :=
        congrArg (fun k : C(I, ℝ) ↦ k t) (hπ₀_quot.lift_comp φ hcompat)
      rw [ContinuousMap.comp_apply, hcomp]
      have hpt : π₀ t = Circle.expLoop t := by simp [π₀, Circle.expLoop_apply]
      rw [hpt]
      exact hφ t
    exact congrArg Additive.ofMul
      (ContinuousMap.Homotopic.Quotient.mk_eq_one_iff_hasPhaseLift.mpr ⟨θ, hθ_exp⟩)
  · intro k
    refine ⟨Additive.ofMul (ContinuousMap.Homotopic.Quotient.mk
      ⟨fun z ↦ z ^ k, continuous_zpow k⟩), ?_⟩
    change Circle.degree (Circle.expLoop.map (continuous_zpow k)) = k
    refine Circle.degree_eq_of_sub_eq _ (θ := fun t : I ↦ (k : ℝ) * (2 * π * t))
      (continuous_const.mul (continuous_const.mul continuous_subtype_val)) (fun t ↦ ?_) (by simp)
    rw [Path.map_coe, Function.comp_apply, ContinuousMap.coe_mk, Circle.expLoop_apply,
      ← Circle.exp_zsmul, zsmul_eq_mul]
    rfl

/-- Canonical isomorphism `[Circle, Circle] ≃+ ℤ` given by loop degree along `Circle.expLoop`. -/
noncomputable def circleHomotopyCircleEquiv :
    Additive (ContinuousMap.Homotopic.Quotient Circle Circle) ≃+ ℤ :=
  AddEquiv.ofBijective circleHomotopyDegHom circleHomotopyDegHom_bijective

@[simp, grind =] theorem circleHomotopyCircleEquiv_apply_mk (f : C(Circle, Circle)) :
    circleHomotopyCircleEquiv (Additive.ofMul (ContinuousMap.Homotopic.Quotient.mk f)) =
      Circle.degree (Circle.expLoop.map f.continuous) := by rfl

theorem circleHomotopyCircleEquiv_id :
    circleHomotopyCircleEquiv
      (Additive.ofMul (ContinuousMap.Homotopic.Quotient.mk (ContinuousMap.id Circle))) = 1 := by
  rw [circleHomotopyCircleEquiv_apply_mk]
  simp

/-- Canonical isomorphism `[UnitAddCircle, Circle] ≃+ ℤ` via `AddCircle.homeomorphCircle`. -/
noncomputable def unitAddCircleHomotopyEquiv :
    Additive (ContinuousMap.Homotopic.Quotient UnitAddCircle Circle) ≃+ ℤ :=
  ((ContinuousMap.HomotopyEquiv.homotopicQuotientMulEquivLeft
    (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm.toHomotopyEquiv
    (G := Circle)).toAdditive).trans circleHomotopyCircleEquiv

theorem unitAddCircleHomotopyEquiv_def :
    unitAddCircleHomotopyEquiv =
      ((ContinuousMap.HomotopyEquiv.homotopicQuotientMulEquivLeft
        (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm.toHomotopyEquiv
        (G := Circle)).toAdditive).trans circleHomotopyCircleEquiv := by rfl

@[simp, grind =] theorem unitAddCircleHomotopyEquiv_toCircle :
    unitAddCircleHomotopyEquiv (Additive.ofMul (ContinuousMap.Homotopic.Quotient.mk
      ⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩)) = 1 := by
  have heq : (⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩ : C(UnitAddCircle, Circle)).comp
      ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm : C(Circle, UnitAddCircle)) =
      ContinuousMap.id Circle := by
    ext z
    rw [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      ← AddCircle.homeomorphCircle_apply one_ne_zero]
    exact congrArg Subtype.val ((AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply z)
  change circleHomotopyCircleEquiv (Additive.ofMul (ContinuousMap.Homotopic.Quotient.precompMulHom
    ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm : C(Circle, UnitAddCircle))
    (ContinuousMap.Homotopic.Quotient.mk
      ⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩))) = 1
  rw [ContinuousMap.Homotopic.Quotient.precompMulHom_mk, heq, circleHomotopyCircleEquiv_id]

/-- Canonical isomorphism `ASCohomology Circle 1 ≃+ ℤ`. -/
noncomputable def asCohomologyCircleEquiv : ASCohomology Circle 1 ≃+ ℤ :=
  (compactBruschlinskyEquiv Circle).symm.trans circleHomotopyCircleEquiv

theorem asCohomologyCircleEquiv_def :
    asCohomologyCircleEquiv =
      (compactBruschlinskyEquiv Circle).symm.trans circleHomotopyCircleEquiv := by rfl

/-! ### 3. Sequence Rational Subgroup `dyadicSequenceSubgroup` -/

private noncomputable def seqPrefixProd (d : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range n, d i

private lemma seqPrefixProd_pos {d : ℕ → ℕ} (hd : ∀ n, 1 ≤ d n) (n : ℕ) :
    0 < seqPrefixProd d n :=
  Finset.prod_pos fun i _ ↦ hd i

private lemma seqPrefixProd_mul_Ico (d : ℕ → ℕ) {n m : ℕ} (hnm : n ≤ m) :
    seqPrefixProd d n * (∏ i ∈ Finset.Ico n m, d i) = seqPrefixProd d m := by
  simp only [seqPrefixProd]; exact Finset.prod_range_mul_prod_Ico d hnm

private lemma prod_range_cast_eq_seqPrefixProd (d : ℕ → ℕ) (n : ℕ) :
    (∏ i ∈ Finset.range n, (d i : ℚ)) = (seqPrefixProd d n : ℚ) := by
  simp [seqPrefixProd]

/-- Subgroup of `ℚ` generated by `1 / ∏_{i < n} d i` for `n : ℕ`. -/
def dyadicSequenceSubgroup (d : ℕ → ℕ) : AddSubgroup ℚ where
  carrier := {q : ℚ | ∃ (a : ℤ) (n : ℕ), q = (a : ℚ) / ∏ i ∈ Finset.range n, (d i : ℚ)}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨a, m, rfl⟩ ⟨b, n, rfl⟩
    by_cases hm : ∏ i ∈ Finset.range m, (d i : ℚ) = 0
    · refine ⟨b, n, by simp [hm]⟩
    · by_cases hn : ∏ i ∈ Finset.range n, (d i : ℚ) = 0
      · refine ⟨a, m, by simp [hn]⟩
      · rcases le_total m n with hmn | hnm
        · refine ⟨a * (∏ i ∈ Finset.Ico m n, d i : ℕ) + b, n, ?_⟩
          have hmul : (∏ i ∈ Finset.range n, (d i : ℚ)) =
              (∏ i ∈ Finset.range m, (d i : ℚ)) * (∏ i ∈ Finset.Ico m n, (d i : ℚ)) := by
            exact_mod_cast (seqPrefixProd_mul_Ico d hmn).symm
          have hIco : (∏ i ∈ Finset.Ico m n, (d i : ℚ)) ≠ 0 := by
            intro h0; exact hn (by rw [hmul, h0, mul_zero])
          push_cast; rw [hmul]; field_simp [hm, hIco]
        · refine ⟨a + b * (∏ i ∈ Finset.Ico n m, d i : ℕ), m, ?_⟩
          have hmul : (∏ i ∈ Finset.range m, (d i : ℚ)) =
              (∏ i ∈ Finset.range n, (d i : ℚ)) * (∏ i ∈ Finset.Ico n m, (d i : ℚ)) := by
            exact_mod_cast (seqPrefixProd_mul_Ico d hnm).symm
          have hIco : (∏ i ∈ Finset.Ico n m, (d i : ℚ)) ≠ 0 := by
            intro h0; exact hm (by rw [hmul, h0, mul_zero])
          push_cast; rw [hmul]; field_simp [hn, hIco]
  neg_mem' := by rintro x ⟨a, n, rfl⟩; exact ⟨-a, n, by simp [div_eq_mul_inv, neg_mul]⟩

theorem dyadicSequenceSubgroup_def (d : ℕ → ℕ) :
    (dyadicSequenceSubgroup d : Set ℚ) =
      {q : ℚ | ∃ (a : ℤ) (n : ℕ), q = (a : ℚ) / ∏ i ∈ Finset.range n, (d i : ℚ)} := by rfl

@[simp, grind =] theorem mem_dyadicSequenceSubgroup_iff {d : ℕ → ℕ} {q : ℚ} :
    q ∈ dyadicSequenceSubgroup d ↔
      ∃ (a : ℤ) (n : ℕ), q = (a : ℚ) / ∏ i ∈ Finset.range n, (d i : ℚ) := Iff.rfl

/-- Membership criterion for `dyadicSequenceSubgroup (fun _ ↦ p)`: rationals of the form
`a / p ^ n`. -/
theorem mem_dyadicSequenceSubgroup_const_iff {p : ℕ} {q : ℚ} :
    q ∈ dyadicSequenceSubgroup (fun _ ↦ p) ↔ ∃ (a : ℤ) (n : ℕ), q = (a : ℚ) / (p : ℚ) ^ n := by
  simp [Finset.prod_const]

/-- For the adelic sequence `d n = n + 2`, `dyadicSequenceSubgroup d = ⊤` (every rational lies in
the subgroup). -/
theorem dyadicSequenceSubgroup_adelic_eq_top :
    dyadicSequenceSubgroup (fun n ↦ n + 2) = ⊤ := by
  ext q
  simp only [AddSubgroup.mem_top, iff_true, mem_dyadicSequenceSubgroup_iff]
  have hd_pos : ∀ n : ℕ, 0 < ∏ i ∈ Finset.range n, ((i + 2 : ℕ) : ℕ) :=
    fun n ↦ Finset.prod_pos fun i _ ↦ by omega
  have hdvd : ∀ k : ℕ, 1 ≤ k → k ∣ ∏ i ∈ Finset.range (k - 1), (i + 2) := by
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hk1
    · simp
    · have hmem : k - 2 ∈ Finset.range (k - 1) := Finset.mem_range.mpr (by omega)
      refine dvd_trans (dvd_of_eq (by omega : k = (k - 2) + 2)) ?_
      exact Finset.dvd_prod_of_mem (fun i ↦ i + 2) hmem
  obtain ⟨u, hu⟩ := hdvd q.den q.den_pos
  refine ⟨q.num * (u : ℤ), q.den - 1, ?_⟩
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hprod : (∏ i ∈ Finset.range (q.den - 1), (((i : ℕ) : ℚ) + 2)) =
      (q.den : ℚ) * (u : ℚ) := by
    exact_mod_cast hu
  have hu0 : (u : ℚ) ≠ 0 := by
    intro h0
    have h0' : u = 0 := by exact_mod_cast h0
    have hz : ∏ i ∈ Finset.range (q.den - 1), (i + 2) = 0 := by rw [hu, h0', mul_zero]
    exact (hd_pos (q.den - 1)).ne' hz
  have hprod' : (∏ i ∈ Finset.range (q.den - 1), ((i : ℚ) + 2)) = (q.den : ℚ) * (u : ℚ) := by
    exact_mod_cast hu
  push_cast
  rw [hprod']
  field_simp [hden0, hu0]
  exact Rat.mul_den_eq_num q

/-! ### 4. Degree-1 Cohomology of `SequenceSolenoid`, `PadicSolenoid`, and `AdelicSolenoid` -/

private lemma circle_dist_eq' (z w : Circle) : dist z w = ‖(z : ℂ) - (w : ℂ)‖ :=
  (Subtype.dist_eq z w).trans (Complex.dist_eq _ _)

private noncomputable def coordCircle (d : ℕ → ℕ) (n : ℕ) :
    C(TopologicalSpace.SequenceSolenoid d, Circle) :=
  ⟨fun x ↦ AddCircle.toCircle (TopologicalSpace.coordProj d n x),
    AddCircle.continuous_toCircle.comp (TopologicalSpace.continuous_coordProj d n)⟩

private noncomputable def coordClass (d : ℕ → ℕ) (n : ℕ) :
    Additive (ContinuousMap.Homotopic.Quotient (TopologicalSpace.SequenceSolenoid d) Circle) :=
  Additive.ofMul (ContinuousMap.Homotopic.Quotient.mk (coordCircle d n))

private lemma coordProj_ico_smul {d : ℕ → ℕ} {n m : ℕ} (hnm : n ≤ m)
    (x : TopologicalSpace.SequenceSolenoid d) :
    (∏ i ∈ Finset.Ico n m, d i) • TopologicalSpace.coordProj d m x =
      TopologicalSpace.coordProj d n x := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hstep := TopologicalSpace.nsmul_coordProj_succ d k x
    rw [Finset.prod_Ico_succ_top hk, mul_smul, hstep]
    exact ih

private lemma toCircle_nsmul (k : ℕ) (u : UnitAddCircle) :
    AddCircle.toCircle (k • u) = (AddCircle.toCircle u) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, AddCircle.toCircle_add, ih, pow_succ]

private lemma coordCircle_eq_pow_of_le {d : ℕ → ℕ} {n m : ℕ} (hnm : n ≤ m) :
    coordCircle d n = (coordCircle d m) ^ (∏ i ∈ Finset.Ico n m, d i) := by
  refine ContinuousMap.ext fun x ↦ ?_
  change AddCircle.toCircle (TopologicalSpace.coordProj d n x) =
    (AddCircle.toCircle (TopologicalSpace.coordProj d m x)) ^ (∏ i ∈ Finset.Ico n m, d i)
  rw [← coordProj_ico_smul hnm x, toCircle_nsmul]

private lemma coordClass_eq_smul_of_le {d : ℕ → ℕ} {n m : ℕ} (hnm : n ≤ m) :
    coordClass d n = ((∏ i ∈ Finset.Ico n m, d i : ℕ) : ℤ) • coordClass d m := by
  dsimp only [coordClass]
  rw [← ofMul_zpow, zpow_natCast, ← ContinuousMap.Homotopic.Quotient.mk_pow,
    ← coordCircle_eq_pow_of_le hnm]

private lemma coordClass_zsmul_well_defined {d : ℕ → ℕ} (hd : ∀ n, 1 ≤ d n)
    {a b : ℤ} {n m : ℕ}
    (heq : (a : ℚ) / ∏ i ∈ Finset.range n, (d i : ℚ) =
      (b : ℚ) / ∏ i ∈ Finset.range m, (d i : ℚ)) :
    a • coordClass d n = b • coordClass d m := by
  rw [prod_range_cast_eq_seqPrefixProd, prod_range_cast_eq_seqPrefixProd] at heq
  have hDn : (0 : ℚ) < seqPrefixProd d n := Nat.cast_pos.mpr (seqPrefixProd_pos hd n)
  have hDm : (0 : ℚ) < seqPrefixProd d m := Nat.cast_pos.mpr (seqPrefixProd_pos hd m)
  have hcross : a * (seqPrefixProd d m : ℤ) = b * (seqPrefixProd d n : ℤ) := by
    exact_mod_cast (div_eq_div_iff hDn.ne' hDm.ne').mp heq
  let k := max n m
  have hnk : n ≤ k := le_max_left n m
  have hmk : m ≤ k := le_max_right n m
  let U : ℕ := ∏ i ∈ Finset.Ico n k, d i
  let V : ℕ := ∏ i ∈ Finset.Ico m k, d i
  have hU : seqPrefixProd d n * U = seqPrefixProd d k := seqPrefixProd_mul_Ico d hnk
  have hV : seqPrefixProd d m * V = seqPrefixProd d k := seqPrefixProd_mul_Ico d hmk
  have hDk_pos : (0 : ℤ) < seqPrefixProd d k := by exact_mod_cast seqPrefixProd_pos hd k
  have hUV : a * (U : ℤ) = b * (V : ℤ) := by
    apply Int.eq_of_mul_eq_mul_right hDk_pos.ne'
    calc a * (U : ℤ) * (seqPrefixProd d k : ℤ)
        = a * (seqPrefixProd d m : ℤ) * (U : ℤ) * (V : ℤ) := by
          have : (seqPrefixProd d k : ℤ) = (seqPrefixProd d m : ℤ) * (V : ℤ) := by
            exact_mod_cast hV.symm
          rw [this]; ring
      _ = b * (seqPrefixProd d n : ℤ) * (U : ℤ) * (V : ℤ) := by rw [hcross]
      _ = b * (V : ℤ) * (seqPrefixProd d k : ℤ) := by
          have : (seqPrefixProd d k : ℤ) = (seqPrefixProd d n : ℤ) * (U : ℤ) := by
            exact_mod_cast hU.symm
          rw [this]; ring
  rw [coordClass_eq_smul_of_le hnk, coordClass_eq_smul_of_le hmk, ← mul_smul, ← mul_smul, hUV]

private noncomputable def dyadicToSolenoidHom {d : ℕ → ℕ} (hd : ∀ n, 1 ≤ d n) :
    dyadicSequenceSubgroup d →+
      Additive (ContinuousMap.Homotopic.Quotient (TopologicalSpace.SequenceSolenoid d) Circle) where
  toFun q :=
    let h := mem_dyadicSequenceSubgroup_iff.mp q.2
    h.choose • coordClass d h.choose_spec.choose
  map_zero' := by
    have h0 := (mem_dyadicSequenceSubgroup_iff.mp (0 : dyadicSequenceSubgroup d).2)
    have heq : (h0.choose : ℚ) / ∏ i ∈ Finset.range h0.choose_spec.choose, (d i : ℚ) =
        (0 : ℤ) / ∏ i ∈ Finset.range 0, (d i : ℚ) := h0.choose_spec.choose_spec.symm.trans (by simp)
    simpa using coordClass_zsmul_well_defined hd heq
  map_add' q₁ q₂ := by
    let h₁ := mem_dyadicSequenceSubgroup_iff.mp q₁.2
    let h₂ := mem_dyadicSequenceSubgroup_iff.mp q₂.2
    let h₃ := mem_dyadicSequenceSubgroup_iff.mp (q₁ + q₂).2
    let a₁ := h₁.choose; let n₁ := h₁.choose_spec.choose
    let a₂ := h₂.choose; let n₂ := h₂.choose_spec.choose
    let k := max n₁ n₂
    let U₁ : ℕ := ∏ i ∈ Finset.Ico n₁ k, d i
    let U₂ : ℕ := ∏ i ∈ Finset.Ico n₂ k, d i
    have hD1 : (∏ i ∈ Finset.range n₁, (d i : ℚ)) * (U₁ : ℚ) =
        ∏ i ∈ Finset.range k, (d i : ℚ) := by
      exact_mod_cast seqPrefixProd_mul_Ico d (le_max_left n₁ n₂)
    have hD2 : (∏ i ∈ Finset.range n₂, (d i : ℚ)) * (U₂ : ℚ) =
        ∏ i ∈ Finset.range k, (d i : ℚ) := by
      exact_mod_cast seqPrefixProd_mul_Ico d (le_max_right n₁ n₂)
    have hD10 : (∏ i ∈ Finset.range n₁, (d i : ℚ)) ≠ 0 := by
      rw [prod_range_cast_eq_seqPrefixProd]; exact (Nat.cast_pos.mpr (seqPrefixProd_pos hd n₁)).ne'
    have hD20 : (∏ i ∈ Finset.range n₂, (d i : ℚ)) ≠ 0 := by
      rw [prod_range_cast_eq_seqPrefixProd]; exact (Nat.cast_pos.mpr (seqPrefixProd_pos hd n₂)).ne'
    have hDk0 : (∏ i ∈ Finset.range k, (d i : ℚ)) ≠ 0 := by
      rw [prod_range_cast_eq_seqPrefixProd]; exact (Nat.cast_pos.mpr (seqPrefixProd_pos hd k)).ne'
    have hU10 : (U₁ : ℚ) ≠ 0 := fun hu ↦ hDk0 (by rw [← hD1, hu, mul_zero])
    have hU20 : (U₂ : ℚ) ≠ 0 := fun hu ↦ hDk0 (by rw [← hD2, hu, mul_zero])
    have hsum : (h₃.choose : ℚ) / ∏ i ∈ Finset.range h₃.choose_spec.choose, (d i : ℚ) =
        ((a₁ * (U₁ : ℤ) + a₂ * (U₂ : ℤ) : ℤ) : ℚ) / ∏ i ∈ Finset.range k, (d i : ℚ) := by
      rw [← h₃.choose_spec.choose_spec]
      change (q₁ : ℚ) + (q₂ : ℚ) = _
      rw [h₁.choose_spec.choose_spec, h₂.choose_spec.choose_spec]
      change (a₁ : ℚ) / ∏ i ∈ Finset.range n₁, (d i : ℚ) +
          (a₂ : ℚ) / ∏ i ∈ Finset.range n₂, (d i : ℚ) =
        ((a₁ * (U₁ : ℤ) + a₂ * (U₂ : ℤ) : ℤ) : ℚ) / ∏ i ∈ Finset.range k, (d i : ℚ)
      push_cast
      calc (a₁ : ℚ) / ∏ i ∈ Finset.range n₁, (d i : ℚ) +
            (a₂ : ℚ) / ∏ i ∈ Finset.range n₂, (d i : ℚ)
          = (a₁ : ℚ) * (U₁ : ℚ) / ((∏ i ∈ Finset.range n₁, (d i : ℚ)) * (U₁ : ℚ)) +
              (a₂ : ℚ) * (U₂ : ℚ) / ((∏ i ∈ Finset.range n₂, (d i : ℚ)) * (U₂ : ℚ)) := by
            field_simp [hD10, hD20, hU10, hU20]
        _ = ((a₁ : ℚ) * (U₁ : ℚ) + (a₂ : ℚ) * (U₂ : ℚ)) /
              (∏ i ∈ Finset.range k, (d i : ℚ)) := by
            rw [hD1, hD2, add_div]
    rw [coordClass_zsmul_well_defined hd hsum, add_smul, mul_smul, mul_smul,
      ← coordClass_eq_smul_of_le (le_max_left n₁ n₂),
      ← coordClass_eq_smul_of_le (le_max_right n₁ n₂)]

private lemma dyadicToSolenoidHom_spec {d : ℕ → ℕ} (hd : ∀ n, 1 ≤ d n)
    (a : ℤ) (n : ℕ) (hmem : (a : ℚ) / ∏ i ∈ Finset.range n, (d i : ℚ) ∈ dyadicSequenceSubgroup d) :
    dyadicToSolenoidHom hd ⟨(a : ℚ) / ∏ i ∈ Finset.range n, (d i : ℚ), hmem⟩ =
      a • coordClass d n := by
  let h := mem_dyadicSequenceSubgroup_iff.mp hmem
  exact coordClass_zsmul_well_defined hd h.choose_spec.choose_spec.symm

private lemma dyadicToSolenoidHom_bijective {d : ℕ → ℕ} (hd : ∀ n, 1 ≤ d n) :
    Function.Bijective (dyadicToSolenoidHom hd) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨q, hq⟩ hzero
    obtain ⟨a, n, hqeq⟩ := mem_dyadicSequenceSubgroup_iff.mp hq
    have hqsub : (⟨q, hq⟩ : dyadicSequenceSubgroup d) =
        ⟨(a : ℚ) / ∏ i ∈ Finset.range n, (d i : ℚ), ⟨a, n, rfl⟩⟩ := Subtype.ext hqeq
    rw [hqsub, dyadicToSolenoidHom_spec hd a n ⟨a, n, rfl⟩] at hzero
    have ha_lift : ((coordCircle d n) ^ a).HasPhaseLift := by
      rw [← ContinuousMap.Homotopic.Quotient.mk_eq_one_iff_hasPhaseLift,
        ContinuousMap.Homotopic.Quotient.mk_zpow]
      exact congrArg Additive.toMul hzero
    obtain ⟨φ, hφ⟩ := ha_lift
    have hreal : ∀ t : ℝ, Circle.exp (φ (TopologicalSpace.realLift d hd t)) =
        Circle.exp (2 * π * ((a : ℝ) * t / (seqPrefixProd d n : ℝ))) := fun t ↦ by
      have h1 := congrArg (fun f : C(TopologicalSpace.SequenceSolenoid d, Circle) ↦
        f (TopologicalSpace.realLift d hd t)) hφ
      simp only [ContinuousMap.comp_apply, ContinuousMap.zpow_apply, coordCircle,
        ContinuousMap.coe_mk, TopologicalSpace.coordProj_apply] at h1
      have hprodR : (∏ i ∈ Finset.range n, (d i : ℝ)) = (seqPrefixProd d n : ℝ) := by
        simp [seqPrefixProd]
      rw [h1, TopologicalSpace.realLift_apply_toFun, hprodR,
        AddCircle.toCircle_apply_mk, div_one, ← Circle.exp_zsmul, zsmul_eq_mul]
      congr 1; ring
    obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add_of_exp_eq
      (φ.continuous.comp (TopologicalSpace.continuous_realLift d hd))
      (continuous_const.mul ((continuous_const.mul continuous_id).div_const _)) hreal
    obtain ⟨C, hC⟩ := (isCompact_univ.image (continuous_abs.comp φ.continuous)).bddAbove
    have ha0 : a = 0 := by
      by_contra hne
      have hDpos : (0 : ℝ) < seqPrefixProd d n := Nat.cast_pos.mpr (seqPrefixProd_pos hd n)
      have h_abs : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      let t0 : ℝ := ((max C 0 + |m * (2 * π)| + 1) * (seqPrefixProd d n : ℝ)) /
        (2 * π * (a : ℝ))
      have hden : 2 * π * (a : ℝ) ≠ 0 :=
        mul_ne_zero Real.two_pi_pos.ne' (Int.cast_ne_zero.mpr hne)
      have hm_eq : φ (TopologicalSpace.realLift d hd t0) =
          2 * π * ((a : ℝ) * t0 / (seqPrefixProd d n : ℝ)) + m * (2 * π) := by
        simpa [Function.comp_def] using hm t0
      have hlin : 2 * π * ((a : ℝ) * t0 / (seqPrefixProd d n : ℝ)) =
          max C 0 + |m * (2 * π)| + 1 := by
        dsimp only [t0]; field_simp [hDpos.ne', hden]
      have hleC : |φ (TopologicalSpace.realLift d hd t0)| ≤ C :=
        hC ⟨_, mem_univ _, rfl⟩
      have hge : max C 0 + 1 ≤ |φ (TopologicalSpace.realLift d hd t0)| := by
        rw [hm_eq, hlin]
        have htri := abs_sub_abs_le_abs_sub (max C 0 + |m * (2 * π)| + 1) (-(m * (2 * π)))
        rw [sub_neg_eq_add, abs_neg] at htri
        have hpos : 0 ≤ max C 0 + |m * (2 * π)| + 1 := by positivity
        rw [abs_of_nonneg hpos] at htri
        linarith
      linarith [le_max_left C 0]
    exact Subtype.ext (by simp [hqeq, ha0])
  · intro q
    induction q using Additive.rec with | ofMul m =>
    induction m using ContinuousMap.Homotopic.Quotient.ind with | h f =>
    obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_univ.uniformContinuousOn_of_continuous f.continuous.continuousOn)
      (1 / 2) (by norm_num)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by linarith : (0 : ℝ) < η / 3)
      (by norm_num : (1 / 2 : ℝ) < 1)
    let D : ℕ := seqPrefixProd d (N + 1)
    have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (seqPrefixProd_pos hd (N + 1))
    let δ : ℝ := η / (4 * (2 * π + 1) * (D : ℝ))
    have hδ_pos : 0 < δ := by positivity
    have hdist_close : ∀ x y : TopologicalSpace.SequenceSolenoid d,
        dist (x.1 (N + 1)) (y.1 (N + 1)) < δ → dist (f x) (f y) < 1 / 2 := by
      intro x y hxy
      refine hη x (mem_univ x) y (mem_univ y) ?_
      have hcoord_le : ∀ k ≤ N + 1,
          dist (x.1 k) (y.1 k) ≤ (D : ℝ) * dist (x.1 (N + 1)) (y.1 (N + 1)) := by
        intro k hk
        let U : ℕ := ∏ i ∈ Finset.Ico k (N + 1), d i
        have hUk : U ≤ D := Nat.le_of_dvd (seqPrefixProd_pos hd (N + 1))
          ⟨seqPrefixProd d k, by rw [mul_comm, seqPrefixProd_mul_Ico d hk]⟩
        have hx_eq : x.1 k = U • x.1 (N + 1) := by
          simpa [TopologicalSpace.coordProj_apply] using (coordProj_ico_smul hk x).symm
        have hy_eq : y.1 k = U • y.1 (N + 1) := by
          simpa [TopologicalSpace.coordProj_apply] using (coordProj_ico_smul hk y).symm
        rw [hx_eq, hy_eq, dist_eq_norm, ← smul_sub]
        refine (norm_nsmul_le (n := U) (a := x.1 (N + 1) - y.1 (N + 1))).trans ?_
        rw [← dist_eq_norm]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hUk) dist_nonneg
      have h0 :
          dist (TopologicalSpace.circleProj d x) (TopologicalSpace.circleProj d y) < η / 3 := by
        rw [TopologicalSpace.circleProj_apply, TopologicalSpace.circleProj_apply]
        have h1 := (TopologicalSpace.dist_toCircle_le (x.1 0) (y.1 0)).trans
          (mul_le_mul_of_nonneg_left (hcoord_le 0 (Nat.zero_le _)) (by positivity))
        have h2 : 2 * π * ((D : ℝ) * dist (x.1 (N + 1)) (y.1 (N + 1))) <
            2 * π * ((D : ℝ) * δ) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hxy hDpos) Real.two_pi_pos
        have h3 : 2 * π * ((D : ℝ) * δ) ≤ η / 3 := by
          dsimp only [δ]
          calc 2 * π * ((D : ℝ) * (η / (4 * (2 * π + 1) * (D : ℝ))))
              = (2 * π / (4 * (2 * π + 1))) * η := by field_simp [hDpos.ne']
            _ ≤ (1 / 3) * η := mul_le_mul_of_nonneg_right (by
                rw [div_le_iff₀ (by positivity)]; linarith [Real.pi_pos]) hη_pos.le
            _ = η / 3 := by ring
        exact (h1.trans_lt h2).trans_le h3
      have hsum_half : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) :=
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
          (1 / 2)).congr fun n ↦ by rw [← pow_succ']
      have htsum_half : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
        simpa [pow_succ', div_eq_mul_inv, mul_comm] using tsum_geometric_two' (1 : ℝ)
      have hle_half : ∀ u v : UnitAddCircle, dist u v ≤ 1 / 2 := fun u v ↦ by
        rw [dist_eq_norm]
        simpa using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := u - v)
      have hts : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * dist (x.1 (n + 1)) (y.1 (n + 1)) :=
        hsum_half.of_nonneg_of_le (fun _ ↦ by positivity) fun _ ↦
          mul_le_of_le_one_right (by positivity) ((hle_half _ _).trans (by norm_num))
      have hhead : ∑ n ∈ Finset.range (N + 1),
          (1 / 2 : ℝ) ^ (n + 1) * dist (x.1 (n + 1)) (y.1 (n + 1)) < η / 3 := by
        have h1 : ∑ n ∈ Finset.range (N + 1),
            (1 / 2 : ℝ) ^ (n + 1) * dist (x.1 (n + 1)) (y.1 (n + 1)) ≤
            (∑ n ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (n + 1)) *
              ((D : ℝ) * dist (x.1 (N + 1)) (y.1 (N + 1))) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left
            (hcoord_le (n + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hn))) (by positivity)
        have hsum_le : ∑ n ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (n + 1) ≤ 1 :=
          (Summable.sum_le_tsum (Finset.range (N + 1)) (fun _ _ ↦ by positivity)
            hsum_half).trans_eq htsum_half
        have h2 := h1.trans (mul_le_mul_of_nonneg_right hsum_le (by positivity))
        have h3 : (D : ℝ) * dist (x.1 (N + 1)) (y.1 (N + 1)) < (D : ℝ) * δ :=
          mul_lt_mul_of_pos_left hxy hDpos
        have h4 : (D : ℝ) * δ ≤ η / 3 := by
          dsimp only [δ]
          calc (D : ℝ) * (η / (4 * (2 * π + 1) * (D : ℝ)))
              = η / (4 * (2 * π + 1)) := by field_simp [hDpos.ne']
            _ ≤ η / 3 := div_le_div_of_nonneg_left hη_pos.le (by positivity)
                (by linarith [Real.pi_pos])
        linarith
      have htail : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + (N + 1) + 1) *
          dist (x.1 (n + (N + 1) + 1)) (y.1 (n + (N + 1) + 1)) ≤ (1 / 2 : ℝ) ^ N :=
        (((hts.comp_injective fun _ _ h ↦ by omega).tsum_le_tsum (fun n ↦
          (mul_le_mul_of_nonneg_left (hle_half _ _) (by positivity)).trans_eq <| by
            simp only [pow_add]; ring) (hsum_half.mul_left ((1 / 2 : ℝ) ^ (N + 1 + 1)))).trans <|
          by
            rw [tsum_mul_left, htsum_half, mul_one,
              show (1 / 2 : ℝ) ^ (N + 1 + 1) = (1 / 2) ^ N * (1 / 4) by ring]
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N])
      rw [TopologicalSpace.sequenceSolenoid_dist_eq,
        ← hts.sum_add_tsum_nat_add (N + 1)]
      linarith
    obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
      (fun u : UnitAddCircle ↦ Metric.ball u (δ / 4))
      (fun _ ↦ Metric.isOpen_ball)
      (fun u _ ↦ mem_iUnion.mpr ⟨u, Metric.mem_ball_self (by positivity)⟩)
    let m := T.card
    let e : T ≃ Fin m := T.equivFin
    let tPts : Fin m → UnitAddCircle := fun j ↦ (e.symm j : UnitAddCircle)
    let U : Fin m → Set UnitAddCircle := fun j ↦ Metric.ball (tPts j) (δ / 4)
    have hUcov : (univ : Set UnitAddCircle) ⊆ ⋃ j, U j := fun u hu ↦ by
      obtain ⟨t, htT, hut⟩ := mem_iUnion₂.mp (hT hu)
      exact mem_iUnion.mpr ⟨e ⟨t, htT⟩, by simpa [U, tPts] using hut⟩
    obtain ⟨ψ, hψ_supp, hψ_sum, hψ_rest⟩ := exists_continuous_sum_one_of_isOpen_isCompact
      (t := (univ : Set UnitAddCircle)) (fun _ ↦ Metric.isOpen_ball) isCompact_univ hUcov
    have hψ_nonneg : ∀ j u, 0 ≤ ψ j u := fun j u ↦ (hψ_rest.1 j u).1
    let xPts : Fin m → TopologicalSpace.SequenceSolenoid d := fun j ↦
      TopologicalSpace.realLift d hd ((D : ℝ) * Quotient.out (tPts j))
    have hxPts : ∀ j, (xPts j).1 (N + 1) = tPts j := fun j ↦ by
      dsimp only [xPts, D]
      rw [TopologicalSpace.realLift_apply_toFun,
        show (seqPrefixProd d (N + 1) : ℝ) = ∏ i ∈ Finset.range (N + 1), (d i : ℝ) by
          simp [seqPrefixProd], mul_div_cancel_left₀ _ (by
          exact_mod_cast (seqPrefixProd_pos hd (N + 1)).ne')]
      exact Quotient.out_eq' _
    let Z : UnitAddCircle → ℂ := fun u ↦ ∑ j : Fin m, (ψ j u : ℂ) * (f (xPts j) : ℂ)
    have hZ_cont : Continuous Z := by fun_prop
    have hZ_close : ∀ x : TopologicalSpace.SequenceSolenoid d,
        ‖Z (x.1 (N + 1)) - (f x : ℂ)‖ ≤ 1 / 2 := fun x ↦ by
      have h1_real : ∑ j : Fin m, ψ j (x.1 (N + 1)) = 1 := by
        simpa [Finset.sum_apply] using hψ_sum (mem_univ (x.1 (N + 1)))
      have h1 : (∑ j : Fin m, (ψ j (x.1 (N + 1)) : ℂ)) = 1 := by
        exact_mod_cast h1_real
      have hdiff : Z (x.1 (N + 1)) - (f x : ℂ) =
          ∑ j : Fin m, (ψ j (x.1 (N + 1)) : ℂ) * ((f (xPts j) : ℂ) - (f x : ℂ)) := by
        dsimp only [Z]
        calc ∑ j : Fin m, (ψ j (x.1 (N + 1)) : ℂ) * (f (xPts j) : ℂ) - (f x : ℂ)
            = ∑ j : Fin m, (ψ j (x.1 (N + 1)) : ℂ) * (f (xPts j) : ℂ) -
                (∑ j : Fin m, (ψ j (x.1 (N + 1)) : ℂ)) * (f x : ℂ) := by rw [h1, one_mul]
          _ = ∑ j : Fin m, (ψ j (x.1 (N + 1)) : ℂ) * ((f (xPts j) : ℂ) - (f x : ℂ)) := by
                rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hdiff]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ j : Fin m, ‖(ψ j (x.1 (N + 1)) : ℂ) * ((f (xPts j) : ℂ) - (f x : ℂ))‖ ≤
          ψ j (x.1 (N + 1)) * (1 / 2) := fun j ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hψ_nonneg j _)]
        by_cases h0 : ψ j (x.1 (N + 1)) = 0
        · simp [h0]
        · have hmem : x.1 (N + 1) ∈ U j := hψ_supp j (subset_closure h0)
          have hdist_u : dist (x.1 (N + 1)) ((xPts j).1 (N + 1)) < δ := by
            rw [hxPts j]; exact (Metric.mem_ball.mp hmem).trans (by linarith)
          have hdf : ‖(f (xPts j) : ℂ) - (f x : ℂ)‖ < 1 / 2 := by
            rw [norm_sub_rev, ← circle_dist_eq']
            exact hdist_close x (xPts j) hdist_u
          exact mul_le_mul_of_nonneg_left hdf.le (hψ_nonneg j _)
      refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq ?_
      rw [← Finset.sum_mul, h1_real, one_mul]
    have hcoord_surj : ∀ u : UnitAddCircle, ∃ x : TopologicalSpace.SequenceSolenoid d,
        x.1 (N + 1) = u := fun u ↦
      ⟨TopologicalSpace.realLift d hd ((D : ℝ) * Quotient.out u), by
        rw [TopologicalSpace.realLift_apply_toFun,
          show (seqPrefixProd d (N + 1) : ℝ) = ∏ i ∈ Finset.range (N + 1), (d i : ℝ) by
            simp [seqPrefixProd], mul_div_cancel_left₀ _ (by
            exact_mod_cast (seqPrefixProd_pos hd (N + 1)).ne')]
        exact Quotient.out_eq' u⟩
    have hZ_norm : ∀ u : UnitAddCircle, 1 / 2 ≤ ‖Z u‖ := fun u ↦ by
      obtain ⟨x, rfl⟩ := hcoord_surj u
      have htri := norm_sub_norm_le (f x : ℂ) (Z (x.1 (N + 1)))
      rw [Circle.norm_coe, norm_sub_rev] at htri
      linarith [hZ_close x]
    have hg_mem : ∀ u : UnitAddCircle, Z u / (‖Z u‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun u ↦ by
      have hnz : ‖Z u‖ ≠ 0 := by linarith [hZ_norm u]
      simp [Submonoid.unitSphere, Complex.norm_real, div_self hnz]
    let g : C(UnitAddCircle, Circle) :=
      ⟨fun u ↦ ⟨Z u / ‖Z u‖, hg_mem u⟩,
        Continuous.subtype_mk (f := fun u ↦ Z u / (‖Z u‖ : ℂ))
          (Continuous.div hZ_cont (Complex.continuous_ofReal.comp hZ_cont.norm) fun u ↦ by
            exact_mod_cast (by linarith [hZ_norm u] : ‖Z u‖ ≠ 0))
          hg_mem⟩
    let pN : C(TopologicalSpace.SequenceSolenoid d, UnitAddCircle) :=
      ⟨TopologicalSpace.coordProj d (N + 1), TopologicalSpace.continuous_coordProj d (N + 1)⟩
    have hhom : f.Homotopic (g.comp pN) := by
      refine ContinuousMap.homotopic_of_norm_sub_lt fun x ↦ ?_
      have hg_val : (g (pN x) : ℂ) = Z (x.1 (N + 1)) / (‖Z (x.1 (N + 1))‖ : ℂ) := by
        have hpN : pN x = x.1 (N + 1) := TopologicalSpace.coordProj_apply d (N + 1) x
        rw [hpN]; rfl
      have h1 : ‖(g (pN x) : ℂ) - Z (x.1 (N + 1))‖ = |1 - ‖Z (x.1 (N + 1))‖| := by
        have hpos : 0 < ‖Z (x.1 (N + 1))‖ := by linarith [hZ_norm (x.1 (N + 1))]
        have hmul : (g (pN x) : ℂ) - Z (x.1 (N + 1)) =
            (Z (x.1 (N + 1)) / (‖Z (x.1 (N + 1))‖ : ℂ)) * (1 - (‖Z (x.1 (N + 1))‖ : ℂ)) := by
          rw [hg_val]; field_simp [show (‖Z (x.1 (N + 1))‖ : ℂ) ≠ 0 by exact_mod_cast hpos.ne']
        rw [hmul, norm_mul, norm_div, Complex.norm_real, norm_norm, div_self hpos.ne', one_mul]
        exact_mod_cast congrArg norm (show (1 - (‖Z (x.1 (N + 1))‖ : ℂ)) =
          ((1 - ‖Z (x.1 (N + 1))‖ : ℝ) : ℂ) by push_cast; ring) ▸ Complex.norm_real _
      have h2 : |1 - ‖Z (x.1 (N + 1))‖| ≤ 1 / 2 := by
        rw [abs_le]
        have hup : ‖Z (x.1 (N + 1))‖ - 1 ≤ ‖Z (x.1 (N + 1)) - (f x : ℂ)‖ := by
          simpa [Circle.norm_coe] using norm_sub_norm_le (Z (x.1 (N + 1))) (f x : ℂ)
        exact ⟨by linarith [hZ_close x], by linarith [hZ_norm (x.1 (N + 1))]⟩
      calc ‖(f x : ℂ) - (g (pN x) : ℂ)‖
          ≤ ‖(f x : ℂ) - Z (x.1 (N + 1))‖ + ‖Z (x.1 (N + 1)) - (g (pN x) : ℂ)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖Z (x.1 (N + 1)) - (f x : ℂ)‖ + |1 - ‖Z (x.1 (N + 1))‖| := by
            rw [norm_sub_rev (f x : ℂ), norm_sub_rev (Z _) (g (pN x) : ℂ), h1]
        _ ≤ 1 / 2 + 1 / 2 := add_le_add (hZ_close x) h2
        _ < 2 := by norm_num
    let k : ℤ := unitAddCircleHomotopyEquiv
      (Additive.ofMul (ContinuousMap.Homotopic.Quotient.mk g))
    have hg_eq : Additive.ofMul (ContinuousMap.Homotopic.Quotient.mk g) =
        k • Additive.ofMul (ContinuousMap.Homotopic.Quotient.mk
          ⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩) := by
      apply unitAddCircleHomotopyEquiv.injective
      rw [map_zsmul, unitAddCircleHomotopyEquiv_toCircle, zsmul_eq_mul, mul_one]; rfl
    have hf_eq : Additive.ofMul (ContinuousMap.Homotopic.Quotient.mk f) =
        k • coordClass d (N + 1) := by
      have hpre := congrArg
        ((ContinuousMap.Homotopic.Quotient.precompMulHom (G := Circle) pN).toAdditive) hg_eq
      have hmk : ContinuousMap.Homotopic.Quotient.mk f =
          ContinuousMap.Homotopic.Quotient.mk (g.comp pN) :=
        ContinuousMap.Homotopic.Quotient.sound hhom
      have hleft : (ContinuousMap.Homotopic.Quotient.precompMulHom (G := Circle) pN).toAdditive
          (Additive.ofMul (ContinuousMap.Homotopic.Quotient.mk g)) =
          Additive.ofMul (ContinuousMap.Homotopic.Quotient.mk f) := by
        rw [hmk]; rfl
      have hright : (ContinuousMap.Homotopic.Quotient.precompMulHom (G := Circle) pN).toAdditive
          (k • Additive.ofMul (ContinuousMap.Homotopic.Quotient.mk
            ⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩)) =
          k • coordClass d (N + 1) := by
        rw [map_zsmul]; rfl
      rw [hleft, hright] at hpre
      exact hpre
    refine ⟨⟨(k : ℚ) / ∏ i ∈ Finset.range (N + 1), (d i : ℚ), ⟨k, N + 1, rfl⟩⟩, ?_⟩
    rw [dyadicToSolenoidHom_spec hd k (N + 1) ⟨k, N + 1, rfl⟩, ← hf_eq]

/-- Canonical isomorphism `[SequenceSolenoid d, Circle] ≃+ dyadicSequenceSubgroup d`. -/
noncomputable def sequenceSolenoidCircleHomotopyEquiv {d : ℕ → ℕ} (hd : ∀ n, 1 ≤ d n) :
    Additive (ContinuousMap.Homotopic.Quotient (TopologicalSpace.SequenceSolenoid d) Circle) ≃+
      dyadicSequenceSubgroup d :=
  (AddEquiv.ofBijective (dyadicToSolenoidHom hd) (dyadicToSolenoidHom_bijective hd)).symm

theorem sequenceSolenoidCircleHomotopyEquiv_coordProj {d : ℕ → ℕ}
    (hd : ∀ n, 1 ≤ d n) (n : ℕ) :
    (sequenceSolenoidCircleHomotopyEquiv hd
      (Additive.ofMul (ContinuousMap.Homotopic.Quotient.mk ⟨fun x ↦
        AddCircle.toCircle (TopologicalSpace.coordProj d n x),
        AddCircle.continuous_toCircle.comp (TopologicalSpace.continuous_coordProj d n)⟩)) : ℚ) =
      1 / ∏ i ∈ Finset.range n, (d i : ℚ) := by
  have hmem : (1 : ℚ) / ∏ i ∈ Finset.range n, (d i : ℚ) ∈ dyadicSequenceSubgroup d :=
    ⟨1, n, by simp⟩
  have h1 : ((sequenceSolenoidCircleHomotopyEquiv hd).symm
      ⟨(1 : ℚ) / ∏ i ∈ Finset.range n, (d i : ℚ), hmem⟩) = coordClass d n := by
    change dyadicToSolenoidHom hd ⟨((1 : ℤ) : ℚ) / _, hmem⟩ = coordClass d n
    rw [dyadicToSolenoidHom_spec hd 1 n hmem, one_zsmul]
  have h2 := congrArg (sequenceSolenoidCircleHomotopyEquiv hd) h1
  rw [(sequenceSolenoidCircleHomotopyEquiv hd).apply_symm_apply] at h2
  exact congrArg Subtype.val h2.symm

@[simp, grind =] theorem sequenceSolenoidCircleHomotopyEquiv_circleProj {d : ℕ → ℕ}
    (hd : ∀ n, 1 ≤ d n) :
    (sequenceSolenoidCircleHomotopyEquiv hd
      (Additive.ofMul (ContinuousMap.Homotopic.Quotient.mk
        (TopologicalSpace.circleProjC d))) : ℚ) = 1 := by
  have heq : (⟨fun x ↦ AddCircle.toCircle (TopologicalSpace.coordProj d 0 x),
      AddCircle.continuous_toCircle.comp (TopologicalSpace.continuous_coordProj d 0)⟩ :
      C(TopologicalSpace.SequenceSolenoid d, Circle)) = TopologicalSpace.circleProjC d := by
    ext x
    simp [TopologicalSpace.circleProjC_apply, TopologicalSpace.circleProj_apply,
      TopologicalSpace.coordProj_apply]
  rw [← heq]
  simpa using sequenceSolenoidCircleHomotopyEquiv_coordProj hd 0

/-- Canonical isomorphism `ASCohomology (SequenceSolenoid d) 1 ≃+ dyadicSequenceSubgroup d`. -/
noncomputable def sequenceSolenoidASCohomologyEquiv {d : ℕ → ℕ} (hd : ∀ n, 1 ≤ d n) :
    ASCohomology (TopologicalSpace.SequenceSolenoid d) 1 ≃+ dyadicSequenceSubgroup d :=
  (compactBruschlinskyEquiv (TopologicalSpace.SequenceSolenoid d)).symm.trans
    (sequenceSolenoidCircleHomotopyEquiv hd)

theorem sequenceSolenoidASCohomologyEquiv_def {d : ℕ → ℕ} (hd : ∀ n, 1 ≤ d n) :
    sequenceSolenoidASCohomologyEquiv hd =
      (compactBruschlinskyEquiv (TopologicalSpace.SequenceSolenoid d)).symm.trans
        (sequenceSolenoidCircleHomotopyEquiv hd) := by rfl

theorem sequenceSolenoidASCohomologyEquiv_circleProj {d : ℕ → ℕ}
    (hd : ∀ n, 1 ≤ d n) :
    (sequenceSolenoidASCohomologyEquiv hd
      (compactBruschlinskyEquiv (TopologicalSpace.SequenceSolenoid d)
        (Additive.ofMul (ContinuousMap.Homotopic.Quotient.mk
          (TopologicalSpace.circleProjC d)))) : ℚ) = 1 := by
  rw [sequenceSolenoidASCohomologyEquiv_def, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  exact sequenceSolenoidCircleHomotopyEquiv_circleProj hd

/-- Canonical isomorphism `ASCohomology (PadicSolenoid p) 1 ≃+ dyadicSequenceSubgroup (fun _ ↦ p)`
for `2 ≤ p`. -/
noncomputable def padicSolenoidASCohomologyEquiv {p : ℕ} (hp : 2 ≤ p) :
    ASCohomology (TopologicalSpace.PadicSolenoid p) 1 ≃+ dyadicSequenceSubgroup (fun _ ↦ p) :=
  sequenceSolenoidASCohomologyEquiv fun _ ↦ by omega

theorem padicSolenoidASCohomologyEquiv_def {p : ℕ} (hp : 2 ≤ p) :
    padicSolenoidASCohomologyEquiv hp =
      sequenceSolenoidASCohomologyEquiv fun _ ↦ by omega := by rfl

theorem padicSolenoidASCohomologyEquiv_circleProj {p : ℕ} (hp : 2 ≤ p) :
    (padicSolenoidASCohomologyEquiv hp
      (compactBruschlinskyEquiv (TopologicalSpace.PadicSolenoid p)
        (Additive.ofMul (ContinuousMap.Homotopic.Quotient.mk
          (TopologicalSpace.circleProjC _)))) : ℚ) = 1 :=
  sequenceSolenoidASCohomologyEquiv_circleProj fun _ ↦ by omega

/-- Canonical isomorphism `ASCohomology AdelicSolenoid 1 ≃+ ℚ` sending the circle-projection
cohomology class to `1`. -/
noncomputable def adelicSolenoidASCohomologyEquiv :
    ASCohomology TopologicalSpace.AdelicSolenoid 1 ≃+ ℚ :=
  let eTop : dyadicSequenceSubgroup (fun n ↦ n + 2) ≃+ ℚ :=
    { toFun := fun x ↦ x.1
      invFun := fun q ↦ ⟨q, dyadicSequenceSubgroup_adelic_eq_top ▸ AddSubgroup.mem_top q⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  (sequenceSolenoidASCohomologyEquiv (d := fun n ↦ n + 2) fun n ↦ by omega).trans eTop

theorem adelicSolenoidASCohomologyEquiv_def (α : ASCohomology TopologicalSpace.AdelicSolenoid 1) :
    adelicSolenoidASCohomologyEquiv α =
      (sequenceSolenoidASCohomologyEquiv (d := fun n ↦ n + 2) fun n ↦ by omega α : ℚ) := by rfl

theorem adelicSolenoidASCohomologyEquiv_circleProj :
    adelicSolenoidASCohomologyEquiv
      (compactBruschlinskyEquiv TopologicalSpace.AdelicSolenoid
        (Additive.ofMul (ContinuousMap.Homotopic.Quotient.mk
          (TopologicalSpace.circleProjC _)))) = 1 := by
  rw [adelicSolenoidASCohomologyEquiv_def]
  exact sequenceSolenoidASCohomologyEquiv_circleProj (d := fun n ↦ n + 2) fun n ↦ by omega

end AlgebraicTopology
