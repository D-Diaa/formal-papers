module

public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleSurfaceDescent
public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.SeamSubCollar
public import TauCeti.Topology.Circle.Degree

import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.PuncturedSphere

/-!
# Collar Sub-Twists and Radial Homotopy Tools on `HandleSurface g`

Reusable helper infrastructure for `HandleSurfaceCut.lean`:

1. `TopologicalSpace.exists_circle_angle_unwind`: lifts a circle homotopy starting and ending at
   the identity to an angle-unwinding homotopy with integer winding number `m`.
2. `TopologicalSpace.collarSubTwist` and `TopologicalSpace.allCollarSubTwists`: disjoint Dehn
   twists supported on `{1/2 < ‖z - 4*k‖ < 9/16}` around the `2g` boundary circles, lying in the
   seam-twist subgroup closure.
3. `TopologicalSpace.sphereRetract`, `TopologicalSpace.outerDomain`, `TopologicalSpace.radScale`,
   `TopologicalSpace.exists_descend_homotopy`, and `TopologicalSpace.continuous_glue_handleDomain`:
   radial retraction, radial rescaling, and quotient-homotopy descent tools on `HandleSurface g`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set TauCeti Topology
open scoped unitInterval

namespace TopologicalSpace

/-! ### Section 1: Circle Angle-Unwinding Lift -/

section AngleUnwind

/-- Given a homotopy `ρ : C(I × Circle, Circle)` starting and ending at `id`, extract a winding
integer `m : ℤ` and a continuous homotopy `ψ : C((I × I) × Circle, Circle)` interpolating from
`u ↦ u` (`s = 0`) to `ρ (t, u)` (`s = 1`), constant at `t = 0`, and rotating by `exp (2π m s)` at
`t = 1`. -/
lemma exists_circle_angle_unwind (ρ : C(I × Circle, Circle))
    (h0 : ∀ u : Circle, ρ (0, u) = u) (h1 : ∀ u : Circle, ρ (1, u) = u) :
    ∃ (m : ℤ) (ψ : C((I × I) × Circle, Circle)),
      (∀ (t : I) (u : Circle), ψ ((t, 0), u) = u) ∧
      (∀ (t : I) (u : Circle), ψ ((t, 1), u) = ρ (t, u)) ∧
      (∀ (s : I) (u : Circle), ψ ((0, s), u) = u) ∧
      (∀ (s : I) (u : Circle),
        ψ ((1, s), u) = Circle.exp (2 * Real.pi * ((m : ℝ) * (s : ℝ))) * u) := by
  let G : C(I × ℝ, Circle) :=
    ρ.comp ⟨fun p ↦ (p.1, Circle.exp p.2),
      continuous_fst.prodMk (Circle.exp.continuous.comp continuous_snd)⟩
  have hG0 : ∀ α : ℝ, G (0, α) = Circle.exp α := fun α ↦ h0 (Circle.exp α)
  let θ : C(I × ℝ, ℝ) := Circle.isCoveringMap_exp.liftHomotopy G (ContinuousMap.id ℝ) hG0
  have hθ_lifts (t : I) (α : ℝ) : Circle.exp (θ (t, α)) = ρ (t, Circle.exp α) :=
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts G (ContinuousMap.id ℝ) hG0) (t, α)
  have hθ_zero (α : ℝ) : θ (0, α) = α :=
    Circle.isCoveringMap_exp.liftHomotopy_zero G (ContinuousMap.id ℝ) hG0 α
  -- Quasi-periodicity `θ (t, α + 2π) = θ (t, α) + 2π` on the preconnected space `I × ℝ`.
  have hθ_per : ∀ (t : I) (α : ℝ), θ (t, α + 2 * Real.pi) = θ (t, α) + 2 * Real.pi := by
    have hcont1 : Continuous (fun p : I × ℝ ↦ θ (p.1, p.2 + 2 * Real.pi)) :=
      θ.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
    have hcont2 : Continuous (fun p : I × ℝ ↦ θ p + 2 * Real.pi) :=
      θ.continuous.add continuous_const
    obtain ⟨c, hc⟩ := Circle.exists_int_forall_eq_add_of_exp_eq hcont1 hcont2 fun ⟨t, α⟩ ↦ by
      rw [hθ_lifts, Circle.exp_add, Circle.exp_two_pi, mul_one, Circle.exp_add, Circle.exp_two_pi,
        mul_one, hθ_lifts]
    have hc0 : c = 0 := by
      have h00 := hc (0, 0)
      rw [hθ_zero, hθ_zero] at h00
      have hpi : (c : ℝ) * (2 * Real.pi) = 0 := by linarith
      have : (c : ℝ) = 0 := (mul_eq_zero.mp hpi).resolve_right (by positivity)
      exact_mod_cast this
    intro t α
    have h := hc (t, α)
    rw [hc0, Int.cast_zero, zero_mul, add_zero] at h
    exact h
  have hθ_per_int : ∀ (k : ℤ) (t : I) (α : ℝ),
      θ (t, α + (k : ℝ) * (2 * Real.pi)) = θ (t, α) + (k : ℝ) * (2 * Real.pi) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro t α; simp
    | succ n ih =>
      intro t α
      have h1 : α + ((n + 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (α + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [h1, hθ_per, ih]; push_cast; ring
    | pred n ih =>
      intro t α
      have h1 : (α + ((-↑n - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
          α + ((-↑n : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      have h2 := hθ_per t (α + ((-↑n - 1 : ℤ) : ℝ) * (2 * Real.pi))
      rw [h1, ih] at h2
      push_cast at h2 ⊢; linarith
  -- Winding integer `m : ℤ` at `t = 1`.
  have hθ1_cont : Continuous (fun α : ℝ ↦ θ (1, α)) :=
    θ.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add_of_exp_eq hθ1_cont continuous_id fun α ↦ by
    rw [hθ_lifts 1 α, h1]; rfl
  simp only [id_eq] at hm
  -- Descend `(t, s, α) ↦ Circle.exp ((1 - s) * α + s * θ (t, α))` through `id × Circle.exp`.
  let qMap : (I × I) × ℝ → (I × I) × Circle := Prod.map id Circle.exp
  have hqMap : Topology.IsQuotientMap qMap :=
    (IsOpenMap.id.prodMap Circle.isCoveringMap_exp.isOpenMap).isQuotientMap
      (continuous_id.prodMap Circle.exp.continuous)
      (Function.surjective_id.prodMap Circle.exp_surjective)
  let ψ_raw : (I × I) × ℝ → Circle := fun p ↦
    Circle.exp ((1 - (p.1.2 : ℝ)) * p.2 + (p.1.2 : ℝ) * θ (p.1.1, p.2))
  have hψ_raw_cont : Continuous ψ_raw :=
    Circle.exp.continuous.comp <|
      ((continuous_const.sub (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).mul
        continuous_snd).add
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).mul
        (θ.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
  have hψ_well : ∀ p₁ p₂ : (I × I) × ℝ, qMap p₁ = qMap p₂ → ψ_raw p₁ = ψ_raw p₂ := by
    rintro ⟨⟨t₁, s₁⟩, α₁⟩ ⟨⟨t₂, s₂⟩, α₂⟩ h
    have hts : (t₁, s₁) = (t₂, s₂) := congrArg Prod.fst h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hts
    have hexp : Circle.exp α₁ = Circle.exp α₂ := congrArg Prod.snd h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp hexp.symm
    have hα₂ : α₂ = α₁ + (k : ℝ) * (2 * Real.pi) := by linarith
    dsimp only [ψ_raw]
    rw [hα₂, hθ_per_int k t₁ α₁]
    have hlin : (1 - (s₁ : ℝ)) * (α₁ + (k : ℝ) * (2 * Real.pi)) +
        (s₁ : ℝ) * (θ (t₁, α₁) + (k : ℝ) * (2 * Real.pi)) =
        ((1 - (s₁ : ℝ)) * α₁ + (s₁ : ℝ) * θ (t₁, α₁)) + 2 * Real.pi * (k : ℝ) := by ring
    conv_rhs => rw [hlin, Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one]
  let ψ_fun : (I × I) × Circle → Circle := fun q ↦
    ψ_raw (q.1, (Circle.exp_surjective q.2).choose)
  have hψ_comp : ψ_fun ∘ qMap = ψ_raw := funext fun ⟨ts, α⟩ ↦
    hψ_well _ _ (Prod.ext rfl (Circle.exp_surjective (Circle.exp α)).choose_spec)
  have hψ_cont : Continuous ψ_fun := hqMap.continuous_iff.mpr (hψ_comp ▸ hψ_raw_cont)
  let ψ : C((I × I) × Circle, Circle) := ⟨ψ_fun, hψ_cont⟩
  have hψ_apply (t s : I) (α : ℝ) :
      ψ ((t, s), Circle.exp α) = Circle.exp ((1 - (s : ℝ)) * α + (s : ℝ) * θ (t, α)) :=
    congrFun hψ_comp ((t, s), α)
  refine ⟨m, ψ, ?_, ?_, ?_, ?_⟩
  · intro t u; obtain ⟨α, rfl⟩ := Circle.exp_surjective u
    rw [hψ_apply]; simp
  · intro t u; obtain ⟨α, rfl⟩ := Circle.exp_surjective u
    rw [hψ_apply]; simpa using hθ_lifts t α
  · intro s u; obtain ⟨α, rfl⟩ := Circle.exp_surjective u
    rw [hψ_apply, hθ_zero]; congr 1; ring
  · intro s u; obtain ⟨α, rfl⟩ := Circle.exp_surjective u
    rw [hψ_apply, hm α]
    have hlin : (1 - (s : ℝ)) * α + (s : ℝ) * (α + (m : ℝ) * (2 * Real.pi)) =
        2 * Real.pi * ((m : ℝ) * (s : ℝ)) + α := by ring
    rw [hlin, Circle.exp_add]

end AngleUnwind

/-! ### Section 2: Disjoint Collar Sub-Twists `collarSubTwist` -/

section CollarSubTwists

/-- Complex center `4 * k : ℂ` of the `k`-th standard disk `puncturedSphereDisk k`. -/
abbrev diskCenter (k : ℕ) : ℂ := (4 * (k : ℝ) : ℂ)

lemma diskCenter_eq (k : ℕ) : diskCenter k = (4 * (k : ℝ) : ℂ) := rfl

/-- Sub-collar Dehn twist supported on `{1/2 < ‖z - 4*k‖ < 9/16}` around the `k`-th disk,
realized as a `chartSubCollar` twist with `r₀ = 9 / 8` in `handleSeamChart` (even `k`) or
`seamInvChart` (odd `k`). -/
def collarSubTwist (g : ℕ) (k : Fin (2 * g)) (m : ℤ) :
    HandleSurface g ≃ₜ HandleSurface g :=
  if k.1 % 2 = 0 then
    (isAnnularCollar_chartSubCollar (handleSeamChart g ⟨k.1 / 2, by omega⟩) rfl
      (by norm_num : (1 : ℝ) < 9 / 8) (by norm_num : (9 / 8 : ℝ) < 5 / 4)).twistHomeomorph m
  else
    (isAnnularCollar_chartSubCollar (seamInvChart g ⟨k.1 / 2, by omega⟩)
      (seamInvChart_target g ⟨k.1 / 2, by omega⟩)
      (by norm_num : (1 : ℝ) < 9 / 8) (by norm_num : (9 / 8 : ℝ) < 5 / 4)).twistHomeomorph m

lemma mk_collarSubTwist_mem_seamClosure (g : ℕ) (k : Fin (2 * g)) (m : ℤ) :
    Homeomorph.MappingClassGroup.mk (collarSubTwist g k m) ∈ Subgroup.closure
      {x : Homeomorph.MappingClassGroup (HandleSurface g) |
        ∃ i : Fin g, x = Homeomorph.MappingClassGroup.mk
          ((isAnnularCollar_handleSeamCollar g i).twistHomeomorph 1)} := by
  let S_seam : Set (Homeomorph.MappingClassGroup (HandleSurface g)) :=
    {x | ∃ i : Fin g, x = Homeomorph.MappingClassGroup.mk
      ((isAnnularCollar_handleSeamCollar g i).twistHomeomorph 1)}
  have htw_mem (i : Fin g) :
      Homeomorph.MappingClassGroup.mk ((isAnnularCollar_handleSeamCollar g i).twistHomeomorph m) ∈
        Subgroup.closure S_seam := by
    have hpow : Homeomorph.MappingClassGroup.mk
        ((isAnnularCollar_handleSeamCollar g i).twistHomeomorph m) =
        (Homeomorph.MappingClassGroup.mk
          ((isAnnularCollar_handleSeamCollar g i).twistHomeomorph 1)) ^ m := by
      have h1 := (isAnnularCollar_handleSeamCollar g i).mappingClassDehnTwistHom_ofAdd m
      have h2 := (isAnnularCollar_handleSeamCollar g i).mappingClassDehnTwistHom_ofAdd 1
      rw [← h1, ← h2, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
    rw [hpow]
    exact Subgroup.zpow_mem _ (Subgroup.subset_closure (show _ ∈ S_seam from ⟨i, rfl⟩)) m
  unfold collarSubTwist
  split_ifs with heven
  · rw [mk_twist_chartSubCollar_pos_eq ⟨k.1 / 2, by omega⟩
      (by norm_num : (1 : ℝ) < 9 / 8) (by norm_num : (9 / 8 : ℝ) < 5 / 4) m]
    exact htw_mem ⟨k.1 / 2, by omega⟩
  · rw [mk_twist_chartSubCollar_neg_eq ⟨k.1 / 2, by omega⟩
      (by norm_num : (1 : ℝ) < 9 / 8) (by norm_num : (9 / 8 : ℝ) < 5 / 4) m]
    exact htw_mem ⟨k.1 / 2, by omega⟩

/-- The collar interior of `collarSubTwist g k` is precisely the open annulus
`1/2 < ‖z - 4*k‖ < 9/16` inside `HandleSurface g`. -/
lemma collarSubTwist_apply_of_not_in_annulus {g : ℕ} (k : Fin (2 * g)) (m : ℤ)
    (x : handleDomain g)
    (hx : ∀ z : ℂ, x.1 = (z : OnePoint ℂ) → ¬ (1 / 2 < ‖z - diskCenter k.1‖ ∧
      ‖z - diskCenter k.1‖ < 9 / 16)) :
    collarSubTwist g k m (handleQuot g x) = handleQuot g x := by
  let i : Fin g := ⟨k.1 / 2, by omega⟩
  unfold collarSubTwist
  split_ifs with heven
  · have hk_eq : k.1 = 2 * i.1 := by dsimp only [i]; omega
    refine (isAnnularCollar_chartSubCollar (handleSeamChart g i) rfl
      (by norm_num : (1 : ℝ) < 9 / 8)
      (by norm_num : (9 / 8 : ℝ) < 5 / 4)).twistHomeomorph_apply_of_notMem_interior m ?_
    rintro ⟨p, hp, hpeq⟩
    rw [mem_annulusInterior_iff] at hp
    let w : ℂ := ((1 + (9 / 8 - 1) * (p.2 : ℝ) : ℝ) : ℂ) *
      (AddCircle.homeomorphCircle one_ne_zero p.1 : ℂ)
    have hwn : ‖w‖ = 1 + (9 / 8 - 1) * (p.2 : ℝ) := by
      dsimp only [w]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [p.2.2.1]),
        Circle.norm_coe, mul_one]
    have hwT : w ∈ seamChartTarget := ⟨by linarith [hp.1], by linarith [hp.2]⟩
    have hmem_c : (diskCenter k.1 + (1 / 2 : ℂ) * w : OnePoint ℂ) ∈ handleComplDisks g := by
      rw [coe_mem_handleComplDisks_iff]; intro j
      have hd : ‖(diskCenter k.1 + (1 / 2 : ℂ) * w) - diskCenter k.1‖ = (1 / 2) * ‖w‖ := by
        rw [add_sub_cancel_left, norm_mul]; norm_num
      by_cases hjk : j.1 = k.1
      · rw [hjk, hd]; linarith [hp.1]
      · have hlt : ‖(diskCenter k.1 + (1 / 2 : ℂ) * w) - diskCenter k.1‖ < 1 := by
          rw [hd]; linarith [hp.2]
        linarith [sub_lt_norm_of_norm_sub_lt (Ne.symm hjk) hlt]
    have hq_eq : chartSubCollar (handleSeamChart g i) rfl
        (by norm_num : (1 : ℝ) < 9 / 8) (by norm_num : (9 / 8 : ℝ) < 5 / 4) p =
        handleQuot g ⟨(diskCenter k.1 + (1 / 2 : ℂ) * w : OnePoint ℂ),
          handleComplDisks_subset_handleDomain g hmem_c⟩ := by
      change (handleSeamChart g i).symm w = _
      rw [handleSeamChart_symm_apply g i hwT]
      apply congrArg (handleQuot g); apply Subtype.ext
      change seamInvToOnePoint i.1 w = _
      rw [seamInvToOnePoint_def]
      simp only [show (1 : ℝ) ≤ ‖w‖ by linarith [hp.1], ↓reduceIte]
      congr 1; simp only [diskCenter, hk_eq]; push_cast; ring
    rw [hq_eq] at hpeq
    have hrel := handleGluingRel_eq_of_mem_handleComplDisks hmem_c (handleQuot_eq_iff.mp hpeq)
    have hxval : x.1 = (diskCenter k.1 + (1 / 2 : ℂ) * w : OnePoint ℂ) :=
      (congrArg Subtype.val hrel).symm
    refine hx (diskCenter k.1 + (1 / 2 : ℂ) * w) hxval ⟨?_, ?_⟩
    · rw [add_sub_cancel_left, norm_mul]; norm_num; linarith [hp.1]
    · rw [add_sub_cancel_left, norm_mul]; norm_num; linarith [hp.2]
  · have hk_eq : k.1 = 2 * i.1 + 1 := by dsimp only [i]; omega
    refine (isAnnularCollar_chartSubCollar (seamInvChart g i) (seamInvChart_target g i)
      (by norm_num : (1 : ℝ) < 9 / 8)
      (by norm_num : (9 / 8 : ℝ) < 5 / 4)).twistHomeomorph_apply_of_notMem_interior m ?_
    rintro ⟨p, hp, hpeq⟩
    rw [mem_annulusInterior_iff] at hp
    let w : ℂ := ((1 + (9 / 8 - 1) * (p.2 : ℝ) : ℝ) : ℂ) *
      (AddCircle.homeomorphCircle one_ne_zero p.1 : ℂ)
    have hwn : ‖w‖ = 1 + (9 / 8 - 1) * (p.2 : ℝ) := by
      dsimp only [w]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [p.2.2.1]),
        Circle.norm_coe, mul_one]
    have hwinv_lt : ‖w⁻¹‖ < 1 := by
      rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (by linarith [hp.1])
    have hwinv_gt : 1 / 2 < ‖w⁻¹‖ := by
      rw [norm_inv]
      exact (lt_inv_comm₀ (by norm_num) (by linarith [hp.1])).mpr (by norm_num; linarith [hp.2])
    have hwT : w⁻¹ ∈ seamChartTarget := ⟨hwinv_gt, by linarith⟩
    have hmem_c : (diskCenter k.1 - (1 / 2 : ℂ) * w : OnePoint ℂ) ∈ handleComplDisks g := by
      rw [coe_mem_handleComplDisks_iff]; intro j
      have hd : ‖(diskCenter k.1 - (1 / 2 : ℂ) * w) - diskCenter k.1‖ = (1 / 2) * ‖w‖ := by
        rw [sub_sub_cancel_left, norm_neg, norm_mul]; norm_num
      by_cases hjk : j.1 = k.1
      · rw [hjk, hd]; linarith [hp.1]
      · have hlt : ‖(diskCenter k.1 - (1 / 2 : ℂ) * w) - diskCenter k.1‖ < 1 := by
          rw [hd]; linarith [hp.2]
        linarith [sub_lt_norm_of_norm_sub_lt (Ne.symm hjk) hlt]
    have hq_eq : chartSubCollar (seamInvChart g i) (seamInvChart_target g i)
        (by norm_num : (1 : ℝ) < 9 / 8) (by norm_num : (9 / 8 : ℝ) < 5 / 4) p =
        handleQuot g ⟨(diskCenter k.1 - (1 / 2 : ℂ) * w : OnePoint ℂ),
          handleComplDisks_subset_handleDomain g hmem_c⟩ := by
      change (handleSeamChart g i).symm w⁻¹ = _
      rw [handleSeamChart_symm_apply g i hwT]
      apply congrArg (handleQuot g); apply Subtype.ext
      change seamInvToOnePoint i.1 w⁻¹ = _
      rw [seamInvToOnePoint_def]
      simp only [not_le.mpr hwinv_lt, ↓reduceIte, inv_inv]
      congr 1; simp only [diskCenter, hk_eq]; push_cast; ring
    rw [hq_eq] at hpeq
    have hrel := handleGluingRel_eq_of_mem_handleComplDisks hmem_c (handleQuot_eq_iff.mp hpeq)
    have hxval : x.1 = (diskCenter k.1 - (1 / 2 : ℂ) * w : OnePoint ℂ) :=
      (congrArg Subtype.val hrel).symm
    refine hx (diskCenter k.1 - (1 / 2 : ℂ) * w) hxval ⟨?_, ?_⟩
    · rw [sub_sub_cancel_left, norm_neg, norm_mul]; norm_num; linarith [hp.1]
    · rw [sub_sub_cancel_left, norm_neg, norm_mul]; norm_num; linarith [hp.2]

lemma addCircle_homeomorphCircle_add (θ : AddCircle (1 : ℝ)) (r : ℝ) :
    AddCircle.homeomorphCircle one_ne_zero (θ + (r : AddCircle (1 : ℝ))) =
      Circle.exp (2 * Real.pi * r) * AddCircle.homeomorphCircle one_ne_zero θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H x =>
    rw [← QuotientAddGroup.mk_add, AddCircle.homeomorphCircle_apply,
      AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
      AddCircle.toCircle_apply_mk, div_one, mul_add, Circle.exp_add, mul_comm]

/-- Explicit complex action of `collarSubTwist g k m` on the open annulus
`1/2 < ‖z - 4*k‖ ≤ 9/16`: it rotates `z - 4*k` by `exp (2π m · 16 (‖z - 4*k‖ - 1/2))`. -/
lemma collarSubTwist_apply_annulus {g : ℕ} (k : Fin (2 * g)) (m : ℤ) (z : ℂ)
    (hz : (z : OnePoint ℂ) ∈ handleDomain g)
    (h1 : 1 / 2 < ‖z - diskCenter k.1‖) (h2 : ‖z - diskCenter k.1‖ ≤ 9 / 16) :
    let s : ℝ := 16 * (‖z - diskCenter k.1‖ - 1 / 2)
    let z' : ℂ := diskCenter k.1 +
      (Circle.exp (2 * Real.pi * ((m : ℝ) * s)) : ℂ) * (z - diskCenter k.1)
    ∃ hz' : (z' : OnePoint ℂ) ∈ handleDomain g,
      collarSubTwist g k m (handleQuot g ⟨(z : OnePoint ℂ), hz⟩) =
        handleQuot g ⟨(z' : OnePoint ℂ), hz'⟩ := by
  intro s z'
  have hz'_norm : ‖z' - diskCenter k.1‖ = ‖z - diskCenter k.1‖ := by
    dsimp only [z']
    rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, one_mul]
  have hz'_mem : (z' : OnePoint ℂ) ∈ handleDomain g := by
    rw [coe_mem_handleDomain_iff]; intro j
    by_cases hjk : j.1 = k.1
    · rw [hjk, hz'_norm]; exact h1.le
    · have hlt : ‖z' - diskCenter k.1‖ < 1 := by rw [hz'_norm]; linarith
      linarith [sub_lt_norm_of_norm_sub_lt (Ne.symm hjk) hlt]
  refine ⟨hz'_mem, ?_⟩
  let r : ℝ := ‖z - diskCenter k.1‖
  have hr_pos : 0 < r := by linarith
  have hs0 : 0 ≤ s := by dsimp only [s]; linarith
  have hs1 : s ≤ 1 := by dsimp only [s]; linarith
  have hrad : (1 + (9 / 8 - 1) * s : ℝ) = 2 * r := by dsimp only [s, r]; ring
  let u : Circle := normalizeCircle (z - diskCenter k.1) (sub_ne_zero.mpr (by
    intro h0; rw [h0, sub_self, norm_zero] at h1; linarith))
  have hzu : (r : ℂ) * (u : ℂ) = z - diskCenter k.1 := by
    change (‖z - diskCenter k.1‖ : ℂ) * (‖z - diskCenter k.1‖⁻¹ • (z - diskCenter k.1)) = _
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne',
      Complex.ofReal_one, one_mul]
  let i : Fin g := ⟨k.1 / 2, by omega⟩
  unfold collarSubTwist
  split_ifs with heven
  · have hk_eq : k.1 = 2 * i.1 := by dsimp only [i]; omega
    let θ : AddCircle (1 : ℝ) := (AddCircle.homeomorphCircle one_ne_zero).symm u
    let p : CompactAnnulus := (θ, ⟨s, hs0, hs1⟩)
    let ι := chartSubCollar (handleSeamChart g i) rfl
      (by norm_num : (1 : ℝ) < 9 / 8) (by norm_num : (9 / 8 : ℝ) < 5 / 4)
    have hιp : ι p = handleQuot g ⟨(z : OnePoint ℂ), hz⟩ := by
      have hwn : ‖(((1 + (9 / 8 - 1) * s : ℝ) : ℂ) * (u : ℂ))‖ = 2 * r := by
        rw [hrad, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), Circle.norm_coe,
          mul_one]
      have hw : (((1 + (9 / 8 - 1) * s : ℝ) : ℂ) * (u : ℂ)) ∈ seamChartTarget :=
        ⟨by rw [hwn]; linarith, by rw [hwn]; linarith⟩
      change (handleSeamChart g i).symm _ = _
      rw [(AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply,
        handleSeamChart_symm_apply g i hw]
      apply congrArg (handleQuot g); apply Subtype.ext
      change seamInvToOnePoint i.1 _ = (z : OnePoint ℂ)
      rw [seamInvToOnePoint_def]
      simp only [show (1 : ℝ) ≤ ‖(((1 + (9 / 8 - 1) * s : ℝ) : ℂ) * (u : ℂ))‖ by
        rw [hwn]; linarith, ↓reduceIte]; congr 1
      have h4 : (4 : ℂ) * (2 * ((i.1 : ℝ) : ℂ)) = diskCenter k.1 := by
        simp only [diskCenter, hk_eq]; push_cast; ring
      rw [hrad]
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
      rw [h4, show (1 / 2 : ℂ) * (2 * (r : ℂ) * (u : ℂ)) = (r : ℂ) * (u : ℂ) by ring,
        hzu, add_sub_cancel]
    rw [← hιp, (isAnnularCollar_chartSubCollar (handleSeamChart g i) rfl
      (by norm_num : (1 : ℝ) < 9 / 8)
      (by norm_num : (9 / 8 : ℝ) < 5 / 4)).twistHomeomorph_apply_collar,
      annulusTwistHomeo_apply]
    change (handleSeamChart g i).symm _ = _
    rw [addCircle_homeomorphCircle_add, (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply]
    let u' : Circle := Circle.exp (2 * Real.pi * ((m : ℝ) * s)) * u
    have hwn' : ‖(((1 + (9 / 8 - 1) * s : ℝ) : ℂ) * (u' : ℂ))‖ = 2 * r := by
      rw [hrad, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), Circle.norm_coe,
        mul_one]
    have hw' : (((1 + (9 / 8 - 1) * s : ℝ) : ℂ) * (u' : ℂ)) ∈ seamChartTarget :=
      ⟨by rw [hwn']; linarith, by rw [hwn']; linarith⟩
    change (handleSeamChart g i).symm (((1 + (9 / 8 - 1) * s : ℝ) : ℂ) * (u' : ℂ)) = _
    rw [handleSeamChart_symm_apply g i hw']
    apply congrArg (handleQuot g); apply Subtype.ext
    change seamInvToOnePoint i.1 _ = (z' : OnePoint ℂ)
    rw [seamInvToOnePoint_def]
    simp only [show (1 : ℝ) ≤ ‖(((1 + (9 / 8 - 1) * s : ℝ) : ℂ) * (u' : ℂ))‖ by
      rw [hwn']; linarith, ↓reduceIte]; congr 1
    have h4 : (4 : ℂ) * (2 * ((i.1 : ℝ) : ℂ)) = diskCenter k.1 := by
      simp only [diskCenter, hk_eq]; push_cast; ring
    dsimp only [u', z']
    rw [hrad, Circle.coe_mul, ← hzu]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [h4]; ring
  · have hk_eq : k.1 = 2 * i.1 + 1 := by dsimp only [i]; omega
    let θ : AddCircle (1 : ℝ) := (AddCircle.homeomorphCircle one_ne_zero).symm (-u)
    let p : CompactAnnulus := (θ, ⟨s, hs0, hs1⟩)
    let ι := chartSubCollar (seamInvChart g i) (seamInvChart_target g i)
      (by norm_num : (1 : ℝ) < 9 / 8) (by norm_num : (9 / 8 : ℝ) < 5 / 4)
    have hιp : ι p = handleQuot g ⟨(z : OnePoint ℂ), hz⟩ := by
      change (handleSeamChart g i).symm
        ((((1 + (9 / 8 - 1) * s : ℝ) : ℂ) *
          (AddCircle.homeomorphCircle one_ne_zero θ : ℂ))⁻¹) = _
      rw [(AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply]
      have hwn_inv : ‖((((1 + (9 / 8 - 1) * s : ℝ) : ℂ) * ((-u : Circle) : ℂ))⁻¹)‖ = (2 * r)⁻¹ := by
        rw [norm_inv, hrad, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          Circle.norm_coe, mul_one]
      have hlt1 : ‖((((1 + (9 / 8 - 1) * s : ℝ) : ℂ) * ((-u : Circle) : ℂ))⁻¹)‖ < 1 := by
        rw [hwn_inv]; exact inv_lt_one_of_one_lt₀ (by linarith)
      have hw : ((((1 + (9 / 8 - 1) * s : ℝ) : ℂ) * ((-u : Circle) : ℂ))⁻¹) ∈ seamChartTarget := by
        refine ⟨?_, by linarith⟩
        rw [hwn_inv]; exact (lt_inv_comm₀ (by norm_num) (by linarith)).mpr (by norm_num; linarith)
      rw [handleSeamChart_symm_apply g i hw]
      apply congrArg (handleQuot g); apply Subtype.ext
      change seamInvToOnePoint i.1 _ = (z : OnePoint ℂ)
      rw [seamInvToOnePoint_def]
      simp only [not_le.mpr hlt1, ↓reduceIte, inv_inv]; congr 1
      have h4 : (4 : ℂ) * (2 * ((i.1 : ℝ) : ℂ) + 1) = diskCenter k.1 := by
        simp only [diskCenter, hk_eq]; push_cast; ring
      rw [hrad, Circle.coe_neg]
      simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat]
      rw [h4]
      have : diskCenter k.1 - 1 / 2 * (2 * (r : ℂ) * -(u : ℂ)) =
          diskCenter k.1 + (r : ℂ) * (u : ℂ) := by
        ring
      rw [this, hzu, add_sub_cancel]
    rw [← hιp, (isAnnularCollar_chartSubCollar (seamInvChart g i) (seamInvChart_target g i)
      (by norm_num : (1 : ℝ) < 9 / 8)
      (by norm_num : (9 / 8 : ℝ) < 5 / 4)).twistHomeomorph_apply_collar,
      annulusTwistHomeo_apply]
    change (handleSeamChart g i).symm
      ((((1 + (9 / 8 - 1) * s : ℝ) : ℂ) *
        (AddCircle.homeomorphCircle one_ne_zero (θ + ((m : ℝ) * s : AddCircle (1 : ℝ))) : ℂ))⁻¹) = _
    rw [addCircle_homeomorphCircle_add, (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply]
    let u' : Circle := Circle.exp (2 * Real.pi * ((m : ℝ) * s)) * (-u)
    have hwn'_inv : ‖((((1 + (9 / 8 - 1) * s : ℝ) : ℂ) * (u' : ℂ))⁻¹)‖ = (2 * r)⁻¹ := by
      rw [norm_inv, hrad, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        Circle.norm_coe, mul_one]
    have hlt1' : ‖((((1 + (9 / 8 - 1) * s : ℝ) : ℂ) * (u' : ℂ))⁻¹)‖ < 1 := by
      rw [hwn'_inv]; exact inv_lt_one_of_one_lt₀ (by linarith)
    have hw' : ((((1 + (9 / 8 - 1) * s : ℝ) : ℂ) * (u' : ℂ))⁻¹) ∈ seamChartTarget := by
      refine ⟨?_, by linarith⟩
      rw [hwn'_inv]; exact (lt_inv_comm₀ (by norm_num) (by linarith)).mpr (by norm_num; linarith)
    change (handleSeamChart g i).symm ((((1 + (9 / 8 - 1) * s : ℝ) : ℂ) * (u' : ℂ))⁻¹) = _
    rw [handleSeamChart_symm_apply g i hw']
    apply congrArg (handleQuot g); apply Subtype.ext
    change seamInvToOnePoint i.1 _ = (z' : OnePoint ℂ)
    rw [seamInvToOnePoint_def]
    simp only [not_le.mpr hlt1', ↓reduceIte, inv_inv]; congr 1
    have h4 : (4 : ℂ) * (2 * ((i.1 : ℝ) : ℂ) + 1) = diskCenter k.1 := by
      simp only [diskCenter, hk_eq]; push_cast; ring
    dsimp only [u', z']
    rw [hrad, Circle.coe_mul, Circle.coe_neg, ← hzu]
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [h4]; ring

/-- Product of `collarSubTwist g k (m k)` over all `k : Fin (2 * g)`. -/
def allCollarSubTwists (g : ℕ) (m : Fin (2 * g) → ℤ) :
    HandleSurface g ≃ₜ HandleSurface g :=
  (List.finRange (2 * g)).foldl (fun acc k ↦ collarSubTwist g k (m k) * acc) 1

lemma mk_allCollarSubTwists_mem_seamClosure (g : ℕ) (m : Fin (2 * g) → ℤ) :
    Homeomorph.MappingClassGroup.mk (allCollarSubTwists g m) ∈ Subgroup.closure
      {x : Homeomorph.MappingClassGroup (HandleSurface g) |
        ∃ i : Fin g, x = Homeomorph.MappingClassGroup.mk
          ((isAnnularCollar_handleSeamCollar g i).twistHomeomorph 1)} := by
  let S_seam : Set (Homeomorph.MappingClassGroup (HandleSurface g)) :=
    {x | ∃ i : Fin g, x = Homeomorph.MappingClassGroup.mk
      ((isAnnularCollar_handleSeamCollar g i).twistHomeomorph 1)}
  have hfold : ∀ (l : List (Fin (2 * g))) (acc : HandleSurface g ≃ₜ HandleSurface g),
      Homeomorph.MappingClassGroup.mk acc ∈ Subgroup.closure S_seam →
      Homeomorph.MappingClassGroup.mk (l.foldl (fun a k ↦ collarSubTwist g k (m k) * a) acc) ∈
        Subgroup.closure S_seam := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons k ks ih =>
      intro acc hacc
      refine ih _ ?_
      rw [map_mul]
      exact Subgroup.mul_mem _ (mk_collarSubTwist_mem_seamClosure g k (m k)) hacc
  exact hfold _ 1 (by rw [map_one]; exact (Subgroup.closure S_seam).one_mem)

lemma allCollarSubTwists_apply_outside {g : ℕ} (m : Fin (2 * g) → ℤ)
    (x : handleDomain g)
    (hx : ∀ (k : Fin (2 * g)) (z : ℂ), x.1 = (z : OnePoint ℂ) →
      ¬ (1 / 2 < ‖z - diskCenter k.1‖ ∧ ‖z - diskCenter k.1‖ < 9 / 16)) :
    allCollarSubTwists g m (handleQuot g x) = handleQuot g x := by
  have hfold : ∀ (l : List (Fin (2 * g))) (acc : HandleSurface g ≃ₜ HandleSurface g),
      acc (handleQuot g x) = handleQuot g x →
      (l.foldl (fun a k ↦ collarSubTwist g k (m k) * a) acc) (handleQuot g x) = handleQuot g x := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons k ks ih =>
      intro acc hacc
      refine ih _ ?_
      change collarSubTwist g k (m k) (acc (handleQuot g x)) = handleQuot g x
      rw [hacc, collarSubTwist_apply_of_not_in_annulus k (m k) x (hx k)]
  exact hfold _ 1 rfl

lemma allCollarSubTwists_apply_annulus {g : ℕ} (m : Fin (2 * g) → ℤ) (k : Fin (2 * g))
    (z : ℂ) (hz : (z : OnePoint ℂ) ∈ handleDomain g)
    (h1 : 1 / 2 < ‖z - diskCenter k.1‖) (h2 : ‖z - diskCenter k.1‖ ≤ 9 / 16) :
    let s : ℝ := 16 * (‖z - diskCenter k.1‖ - 1 / 2)
    let z' : ℂ := diskCenter k.1 +
      (Circle.exp (2 * Real.pi * ((m k : ℝ) * s)) : ℂ) * (z - diskCenter k.1)
    ∃ hz' : (z' : OnePoint ℂ) ∈ handleDomain g,
      allCollarSubTwists g m (handleQuot g ⟨(z : OnePoint ℂ), hz⟩) =
        handleQuot g ⟨(z' : OnePoint ℂ), hz'⟩ := by
  intro s z'
  obtain ⟨hz', htw_k⟩ := collarSubTwist_apply_annulus k (m k) z hz h1 h2
  refine ⟨hz', ?_⟩
  have hother (j : Fin (2 * g)) (hjk : j ≠ k) (w : ℂ) (hw : (w : OnePoint ℂ) ∈ handleDomain g)
      (hw_norm : ‖w - diskCenter k.1‖ = ‖z - diskCenter k.1‖) :
      collarSubTwist g j (m j) (handleQuot g ⟨(w : OnePoint ℂ), hw⟩) =
        handleQuot g ⟨(w : OnePoint ℂ), hw⟩ := by
    refine collarSubTwist_apply_of_not_in_annulus j (m j) ⟨(w : OnePoint ℂ), hw⟩
      fun u hu ⟨_, hlt⟩ ↦ ?_
    have hwu : w = u := OnePoint.coe_eq_coe.mp hu
    rw [← hwu] at hlt
    have hlt1 : ‖w - diskCenter k.1‖ < 1 := by linarith
    have hgt3 : 3 < ‖w - diskCenter j.1‖ := by
      have := sub_lt_norm_of_norm_sub_lt (show k.1 ≠ j.1 from fun h ↦ hjk (Fin.ext h.symm)) hlt1
      linarith
    linarith
  have hz'_norm : ‖z' - diskCenter k.1‖ = ‖z - diskCenter k.1‖ := by
    dsimp only [z']; rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, one_mul]
  have hfold : ∀ (l : List (Fin (2 * g))) (acc : HandleSurface g ≃ₜ HandleSurface g),
      l.Nodup →
      ((k ∈ l ∧ acc (handleQuot g ⟨(z : OnePoint ℂ), hz⟩) = handleQuot g ⟨(z : OnePoint ℂ), hz⟩) ∨
       (k ∉ l ∧ acc (handleQuot g ⟨(z : OnePoint ℂ), hz⟩) =
         handleQuot g ⟨(z' : OnePoint ℂ), hz'⟩)) →
      (l.foldl (fun a j ↦ collarSubTwist g j (m j) * a) acc) (handleQuot g ⟨(z : OnePoint ℂ), hz⟩) =
        handleQuot g ⟨(z' : OnePoint ℂ), hz'⟩ := by
    intro l
    induction l with
    | nil =>
      rintro acc _ (⟨hk, _⟩ | ⟨_, hacc⟩)
      · exact absurd hk List.not_mem_nil
      · exact hacc
    | cons j js ih =>
      rintro acc hnd hcase
      have hnd_js : js.Nodup := (List.nodup_cons.mp hnd).2
      have hj_not : j ∉ js := (List.nodup_cons.mp hnd).1
      rcases hcase with ⟨hk, hacc⟩ | ⟨hk, hacc⟩
      · rcases List.mem_cons.mp hk with rfl | hk_js
        · refine ih _ hnd_js (Or.inr ⟨hj_not, ?_⟩)
          change collarSubTwist g k (m k) (acc (handleQuot g ⟨(z : OnePoint ℂ), hz⟩)) = _
          rw [hacc, htw_k]
        · have hjk : j ≠ k := fun h ↦ hj_not (h ▸ hk_js)
          refine ih _ hnd_js (Or.inl ⟨hk_js, ?_⟩)
          change collarSubTwist g j (m j) (acc (handleQuot g ⟨(z : OnePoint ℂ), hz⟩)) = _
          rw [hacc, hother j hjk z hz rfl]
      · have hjk : j ≠ k := fun h ↦ hk (h ▸ List.mem_cons_self)
        have hk_js : k ∉ js := fun h ↦ hk (List.mem_cons_of_mem j h)
        refine ih _ hnd_js (Or.inr ⟨hk_js, ?_⟩)
        change collarSubTwist g j (m j) (acc (handleQuot g ⟨(z : OnePoint ℂ), hz⟩)) = _
        rw [hacc, hother j hjk z' hz' hz'_norm]
  exact hfold (List.finRange (2 * g)) 1 (List.nodup_finRange (2 * g))
    (Or.inl ⟨List.mem_finRange k, rfl⟩)

end CollarSubTwists

/-! ### Section 3: Radial Retraction, Scaling, and 5-Step Free Homotopy -/

section HomotopyDescent

/-- Extract the underlying complex coordinate of `OnePoint ℂ`, sending `∞ ↦ 0`. -/
def fromOnePoint : OnePoint ℂ → ℂ := OnePoint.rec 0 id

@[simp]
lemma fromOnePoint_coe (z : ℂ) : fromOnePoint (z : OnePoint ℂ) = z := rfl

/-- Continuous retraction `sphereCompl (2 * g) → OnePoint ℂ` fixing `handleDomain g` pointwise and
radially projecting `0 < ‖z - 4*k‖ < 1/2` onto the boundary circle `‖z - 4*k‖ = 1/2`. -/
def sphereRetract (g : ℕ) (x : OnePoint ℂ) : OnePoint ℂ := by
  classical
  exact OnePoint.rec OnePoint.infty (fun z ↦
    if h : ∃ k : Fin (2 * g), 0 < ‖z - diskCenter k.1‖ ∧ ‖z - diskCenter k.1‖ < 1 / 2 then
      let k := h.choose
      ((diskCenter k.1 + ((1 / 2 : ℝ) : ℂ) *
        (normalizeCircle (z - diskCenter k.1) (norm_pos_iff.mp h.choose_spec.1) : ℂ) : ℂ) :
        OnePoint ℂ)
    else (z : OnePoint ℂ)) x

lemma sphereRetract_of_mem_handleDomain {g : ℕ} {x : OnePoint ℂ} (hx : x ∈ handleDomain g) :
    sphereRetract g x = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    have hge := (coe_mem_handleDomain_iff g z).mp hx
    have hnot : ¬ ∃ k : Fin (2 * g), 0 < ‖z - diskCenter k.1‖ ∧ ‖z - diskCenter k.1‖ < 1 / 2 := by
      rintro ⟨k, _, hlt⟩; linarith [hge k]
    change (if h : _ then _ else (z : OnePoint ℂ)) = (z : OnePoint ℂ)
    simp only [hnot, ↓reduceDIte]

lemma sphereRetract_of_disk {g : ℕ} (k : Fin (2 * g)) {z : ℂ}
    (h0 : 0 < ‖z - diskCenter k.1‖) (h1 : ‖z - diskCenter k.1‖ ≤ 1 / 2) :
    sphereRetract g (z : OnePoint ℂ) =
      ((diskCenter k.1 + ((1 / 2 : ℝ) : ℂ) *
        (normalizeCircle (z - diskCenter k.1) (norm_pos_iff.mp h0) : ℂ) : ℂ) : OnePoint ℂ) := by
  rcases eq_or_lt_of_le h1 with heq | hlt
  · have hmem : (z : OnePoint ℂ) ∈ handleDomain g := by
      rw [coe_mem_handleDomain_iff]; intro j
      by_cases hjk : j.1 = k.1
      · rw [hjk, heq]
      · linarith [sub_lt_norm_of_norm_sub_lt (Ne.symm hjk)
          (show ‖z - diskCenter k.1‖ < 1 by linarith)]
    rw [sphereRetract_of_mem_handleDomain hmem]
    congr 1
    change z = diskCenter k.1 + ((1 / 2 : ℝ) : ℂ) * (‖z - diskCenter k.1‖⁻¹ • (z - diskCenter k.1))
    rw [heq, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]; norm_num
  · have hex : ∃ j : Fin (2 * g), 0 < ‖z - diskCenter j.1‖ ∧ ‖z - diskCenter j.1‖ < 1 / 2 :=
      ⟨k, h0, hlt⟩
    have hkeq : hex.choose = k := Fin.ext <|
      eq_of_norm_sub_lt_one (by linarith [hex.choose_spec.2]) (by linarith)
    change (if h : _ then _ else (z : OnePoint ℂ)) = _
    simp only [hex, ↓reduceDIte]
    congr 1
    change diskCenter hex.choose.1 + ((1 / 2 : ℝ) : ℂ) *
        (‖z - diskCenter hex.choose.1‖⁻¹ • (z - diskCenter hex.choose.1)) =
      diskCenter k.1 + ((1 / 2 : ℝ) : ℂ) * (‖z - diskCenter k.1‖⁻¹ • (z - diskCenter k.1))
    rw [hkeq]

lemma sphereRetract_mem_handleDomain {g : ℕ} {x : OnePoint ℂ}
    (hx : x ∈ sphereCompl (2 * g)) : sphereRetract g x ∈ handleDomain g := by
  induction x using OnePoint.rec with
  | infty => exact infty_mem_handleDomain g
  | coe z =>
    by_cases h : ∃ k : Fin (2 * g), 0 < ‖z - diskCenter k.1‖ ∧ ‖z - diskCenter k.1‖ < 1 / 2
    · obtain ⟨k, h0, h1⟩ := h
      rw [sphereRetract_of_disk k h0 h1.le, coe_mem_handleDomain_iff]
      intro j
      have hd : ‖(diskCenter k.1 + ((1 / 2 : ℝ) : ℂ) *
          (normalizeCircle (z - diskCenter k.1) (norm_pos_iff.mp h0) : ℂ)) - diskCenter k.1‖ =
          1 / 2 := by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
          Circle.norm_coe, mul_one]
      by_cases hjk : j.1 = k.1
      · rw [hjk, hd]
      · linarith [sub_lt_norm_of_norm_sub_lt (Ne.symm hjk) (show _ < 1 by rw [hd]; norm_num)]
    · have hmem : (z : OnePoint ℂ) ∈ handleDomain g := by
        rw [coe_mem_handleDomain_iff]; intro k
        by_contra hlt; push Not at hlt
        have hne : z ≠ diskCenter k.1 := by
          intro heq
          have := (mem_sphereCompl_iff (2 * g) (z : OnePoint ℂ)).mp hx k
          exact this (by rw [heq]; rfl)
        exact h ⟨k, norm_pos_iff.mpr (sub_ne_zero.mpr hne), hlt⟩
      rwa [sphereRetract_of_mem_handleDomain hmem]

lemma continuousOn_sphereRetract (g : ℕ) :
    ContinuousOn (sphereRetract g) (sphereCompl (2 * g)) := by
  let S₀ : Set (OnePoint ℂ) := handleDomain g
  let Sk : Fin (2 * g) → Set (OnePoint ℂ) := fun k ↦
    puncturedSphereDisk k.1 ∩ sphereCompl (2 * g)
  have hS₀_cont : ContinuousOn (sphereRetract g) S₀ :=
    continuousOn_id.congr fun x hx ↦ sphereRetract_of_mem_handleDomain hx
  have hSk_cont (k : Fin (2 * g)) : ContinuousOn (sphereRetract g) (Sk k) := by
    let Fk : OnePoint ℂ → OnePoint ℂ := fun x ↦
      ((diskCenter k.1 + ((1 / 2 : ℝ) : ℂ) *
        ((‖fromOnePoint x - diskCenter k.1‖⁻¹ : ℝ) • (fromOnePoint x - diskCenter k.1)) : ℂ) :
        OnePoint ℂ)
    have hfrom_cont : ContinuousOn fromOnePoint (Sk k) := by
      refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff).mpr ?_
      refine continuousOn_id.congr fun x hx ↦ ?_
      obtain ⟨z, _, rfl⟩ := hx.1
      rfl
    have hFk_cont : ContinuousOn Fk (Sk k) := by
      refine OnePoint.continuous_coe.comp_continuousOn <|
        continuousOn_const.add <| continuousOn_const.mul <|
          ((hfrom_cont.sub continuousOn_const).norm.inv₀ fun x hx ↦ ?_).smul
            (hfrom_cont.sub continuousOn_const)
      obtain ⟨z, _, rfl⟩ := hx.1
      have hne : (z : OnePoint ℂ) ≠ puncturedSphereCenter k.1 :=
        (mem_sphereCompl_iff (2 * g) _).mp hx.2 k
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ hne (by
        rw [show z = diskCenter k.1 from h]; rfl))
    refine hFk_cont.congr fun x hx ↦ ?_
    obtain ⟨z, hz, rfl⟩ := hx.1
    have hne : z ≠ diskCenter k.1 := fun h ↦
      (mem_sphereCompl_iff (2 * g) _).mp hx.2 k (by rw [h]; rfl)
    have h0 : 0 < ‖z - diskCenter k.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have h1 : ‖z - diskCenter k.1‖ ≤ 1 / 2 := by
      simpa [diskCenter, Metric.mem_closedBall, Complex.dist_eq] using hz
    rw [sphereRetract_of_disk k h0 h1]; rfl
  -- Cover `sphereCompl (2 * g)` by finitely many closed subsets (in `sphereCompl (2 * g)`).
  have hsub_cont : Continuous (fun x : sphereCompl (2 * g) ↦ sphereRetract g x.1) := by
    let C₀ : Set (sphereCompl (2 * g)) := Subtype.val ⁻¹' S₀
    let Ck : Fin (2 * g) → Set (sphereCompl (2 * g)) := fun k ↦
      Subtype.val ⁻¹' puncturedSphereDisk k.1
    have hC₀_cl : IsClosed C₀ := (isClosed_handleDomain g).preimage continuous_subtype_val
    have hCk_cl (k : Fin (2 * g)) : IsClosed (Ck k) :=
      (isClosed_puncturedSphereDisk k.1).preimage continuous_subtype_val
    have hC₀_c : ContinuousOn (fun x : sphereCompl (2 * g) ↦ sphereRetract g x.1) C₀ :=
      hS₀_cont.comp continuous_subtype_val.continuousOn fun _ hx ↦ hx
    have hCk_c (k : Fin (2 * g)) :
        ContinuousOn (fun x : sphereCompl (2 * g) ↦ sphereRetract g x.1) (Ck k) :=
      (hSk_cont k).comp continuous_subtype_val.continuousOn fun x hx ↦ ⟨hx, x.2⟩
    have hcov : C₀ ∪ ⋃ k : Fin (2 * g), Ck k = Set.univ := by
      ext ⟨x, hx⟩; simp only [mem_union, mem_iUnion, mem_preimage, mem_univ, iff_true, C₀, Ck, S₀]
      by_cases h : x ∈ handleDomain g
      · exact Or.inl h
      · right
        rw [handleDomain_def, mem_compl_iff, not_not, mem_iUnion] at h
        obtain ⟨k, hk⟩ := h
        exact ⟨k, puncturedSphereOpenDisk_subset_disk k.1 hk⟩
    have hfin_u : ContinuousOn (fun x : sphereCompl (2 * g) ↦ sphereRetract g x.1)
        (⋃ k : Fin (2 * g), Ck k) := by
      have hsub : ∀ (s : Finset (Fin (2 * g))),
          ContinuousOn (fun x : sphereCompl (2 * g) ↦ sphereRetract g x.1) (⋃ k ∈ s, Ck k) ∧
          IsClosed (⋃ k ∈ s, Ck k) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s _ ih =>
          have heq : (⋃ k ∈ insert a s, Ck k) = Ck a ∪ (⋃ k ∈ s, Ck k) := by
            ext x; simp
          rw [heq]
          exact ⟨(hCk_c a).union_of_isClosed ih.1 (hCk_cl a) ih.2, (hCk_cl a).union ih.2⟩
      simpa using (hsub Finset.univ).1
    have hfin_cl : IsClosed (⋃ k : Fin (2 * g), Ck k) := isClosed_iUnion_of_finite hCk_cl
    exact continuousOn_univ.mp (hcov ▸ hC₀_c.union_of_isClosed hfin_u hC₀_cl hfin_cl)
  exact continuousOn_iff_continuous_domRestrict.mpr hsub_cont

/-- Outer domain `{x ∈ OnePoint ℂ | ∀ k, x ∉ ball (4*k) (9/16)} ⊆ handleDomain g`. -/
def outerDomain (g : ℕ) : Set (OnePoint ℂ) :=
  (⋃ k : Fin (2 * g), ((↑) : ℂ → OnePoint ℂ) '' Metric.ball (diskCenter k.1) (9 / 16))ᶜ

lemma isClosed_outerDomain (g : ℕ) : IsClosed (outerDomain g) :=
  (isOpen_iUnion fun _ ↦ OnePoint.isOpen_image_coe.mpr Metric.isOpen_ball).isClosed_compl

lemma coe_mem_outerDomain_iff (g : ℕ) (z : ℂ) :
    (z : OnePoint ℂ) ∈ outerDomain g ↔ ∀ k : Fin (2 * g), (9 / 16 : ℝ) ≤ ‖z - diskCenter k.1‖ := by
  simp only [outerDomain, mem_compl_iff, mem_iUnion, mem_image, Metric.mem_ball, Complex.dist_eq,
    OnePoint.coe_eq_coe, exists_eq_right, not_exists, not_lt]

lemma notMem_outerDomain_iff (g : ℕ) (x : OnePoint ℂ) :
    x ∉ outerDomain g ↔
      ∃ k : Fin (2 * g), ∃ z ∈ Metric.ball (diskCenter k.1) (9 / 16), (z : OnePoint ℂ) = x := by
  simp only [outerDomain, mem_compl_iff, not_not, mem_iUnion, mem_image]

/-- Radial rescaling `radScale g a` mapping `9/16 ≤ ‖z - 4*k‖ ≤ 1` linearly onto `[a, 1]` and
fixing `‖z - 4*k‖ ≥ 1` and `∞`. -/
def radScale (g : ℕ) (a : ℝ) (x : OnePoint ℂ) : OnePoint ℂ := by
  classical
  exact OnePoint.rec OnePoint.infty (fun z ↦
    if h : ∃ k : Fin (2 * g), 9 / 16 ≤ ‖z - diskCenter k.1‖ ∧ ‖z - diskCenter k.1‖ < 1 then
      let k := h.choose
      let r : ℝ := ‖z - diskCenter k.1‖
      let r' : ℝ := a + (1 - a) * ((r - 9 / 16) / (7 / 16))
      ((diskCenter k.1 + ((r' / r : ℝ) : ℂ) * (z - diskCenter k.1) : ℂ) : OnePoint ℂ)
    else (z : OnePoint ℂ)) x

lemma radScale_of_ge_one {g : ℕ} (a : ℝ) {x : OnePoint ℂ}
    (hx : ∀ (k : Fin (2 * g)) (z : ℂ), x = (z : OnePoint ℂ) → 1 ≤ ‖z - diskCenter k.1‖) :
    radScale g a x = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    have hnot : ¬ ∃ k : Fin (2 * g), 9 / 16 ≤ ‖z - diskCenter k.1‖ ∧ ‖z - diskCenter k.1‖ < 1 := by
      rintro ⟨k, _, hlt⟩; linarith [hx k z rfl]
    change (if h : _ then _ else (z : OnePoint ℂ)) = (z : OnePoint ℂ)
    simp only [hnot, ↓reduceDIte]

lemma radScale_of_annulus {g : ℕ} (a : ℝ) (k : Fin (2 * g)) {z : ℂ}
    (h1 : 9 / 16 ≤ ‖z - diskCenter k.1‖) (h2 : ‖z - diskCenter k.1‖ ≤ 1) :
    radScale g a (z : OnePoint ℂ) =
      ((diskCenter k.1 +
        (((a + (1 - a) * ((‖z - diskCenter k.1‖ - 9 / 16) / (7 / 16))) /
          ‖z - diskCenter k.1‖ : ℝ) : ℂ) * (z - diskCenter k.1) : ℂ) : OnePoint ℂ) := by
  rcases eq_or_lt_of_le h2 with heq | hlt
  · have hge : ∀ (j : Fin (2 * g)) (w : ℂ), (z : OnePoint ℂ) = (w : OnePoint ℂ) →
        1 ≤ ‖w - diskCenter j.1‖ := by
      intro j w hw
      have hzw : z = w := OnePoint.coe_eq_coe.mp hw
      subst hzw
      by_cases hjk : j.1 = k.1
      · rw [hjk, heq]
      · linarith [sub_lt_norm_of_norm_sub_lt (Ne.symm hjk)
          (show ‖z - diskCenter k.1‖ < 2 by linarith)]
    rw [radScale_of_ge_one a hge]
    congr 1; rw [heq]; norm_num
  · have hex : ∃ j : Fin (2 * g), 9 / 16 ≤ ‖z - diskCenter j.1‖ ∧ ‖z - diskCenter j.1‖ < 1 :=
      ⟨k, h1, hlt⟩
    have hkeq : hex.choose = k := Fin.ext (eq_of_norm_sub_lt_one hex.choose_spec.2 hlt)
    change (if h : _ then _ else (z : OnePoint ℂ)) = _
    simp only [hex, ↓reduceDIte]
    congr 1; simp [hkeq]

lemma radScale_mem_sphereCompl {g : ℕ} {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    {x : OnePoint ℂ} (hx : x ∈ outerDomain g) :
    radScale g a x ∈ sphereCompl (2 * g) := by
  induction x using OnePoint.rec with
  | infty =>
    exact (mem_sphereCompl_iff (2 * g) OnePoint.infty).mpr fun k ↦
      (puncturedSphereCenter_ne_infty k.1).symm
  | coe z =>
    have hge := (coe_mem_outerDomain_iff g z).mp hx
    by_cases h : ∃ k : Fin (2 * g), 9 / 16 ≤ ‖z - diskCenter k.1‖ ∧ ‖z - diskCenter k.1‖ < 1
    · obtain ⟨k, h1, h2⟩ := h
      rw [radScale_of_annulus a k h1 h2.le, mem_sphereCompl_iff]
      intro j heq
      have hval : diskCenter k.1 +
          (((a + (1 - a) * ((‖z - diskCenter k.1‖ - 9 / 16) / (7 / 16))) /
            ‖z - diskCenter k.1‖ : ℝ) : ℂ) * (z - diskCenter k.1) = diskCenter j.1 :=
        OnePoint.coe_eq_coe.mp heq
      set r := ‖z - diskCenter k.1‖
      set r' := a + (1 - a) * ((r - 9 / 16) / (7 / 16))
      have hr'_pos : 0 < r' := by
        dsimp only [r']; nlinarith [div_nonneg (sub_nonneg.mpr h1) (by norm_num : (0 : ℝ) ≤ 7 / 16)]
      have hr'_le : r' ≤ 1 := by
        dsimp only [r']
        have hdiv : (r - 9 / 16) / (7 / 16) ≤ 1 :=
          (div_le_one (by norm_num)).mpr (by linarith)
        nlinarith
      have hnorm : ‖(diskCenter k.1 + ((r' / r : ℝ) : ℂ) * (z - diskCenter k.1)) - diskCenter k.1‖ =
          r' := by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg hr'_pos.le (by linarith)),
          div_mul_cancel₀ _ (by linarith)]
      by_cases hjk : j.1 = k.1
      · rw [hval, hjk, sub_self, norm_zero] at hnorm; linarith
      · have hdist : ‖diskCenter j.1 - diskCenter k.1‖ = r' := by rw [← hval]; exact hnorm
        have h4 := four_le_norm_center_sub hjk
        linarith
    · rw [radScale_of_ge_one a (fun j w hw ↦ by
        have := OnePoint.coe_eq_coe.mp hw; subst this
        by_contra hlt; push Not at hlt; exact h ⟨j, hge j, hlt⟩)]
      rw [mem_sphereCompl_iff]; intro j heq
      have hz := OnePoint.coe_eq_coe.mp heq
      have := hge j; rw [hz, sub_self, norm_zero] at this; norm_num at this

lemma radScale_half_mem_handleDomain {g : ℕ} {x : OnePoint ℂ} (hx : x ∈ outerDomain g) :
    radScale g (1 / 2) x ∈ handleDomain g := by
  induction x using OnePoint.rec with
  | infty => exact infty_mem_handleDomain g
  | coe z =>
    have hge := (coe_mem_outerDomain_iff g z).mp hx
    by_cases h : ∃ k : Fin (2 * g), 9 / 16 ≤ ‖z - diskCenter k.1‖ ∧ ‖z - diskCenter k.1‖ < 1
    · obtain ⟨k, h1, h2⟩ := h
      rw [radScale_of_annulus (1 / 2) k h1 h2.le, coe_mem_handleDomain_iff]
      intro j
      set r := ‖z - diskCenter k.1‖
      set r' := (1 / 2 : ℝ) + (1 - 1 / 2) * ((r - 9 / 16) / (7 / 16))
      have hr'_lo : 1 / 2 ≤ r' := by
        dsimp only [r']; nlinarith [div_nonneg (sub_nonneg.mpr h1) (by norm_num : (0 : ℝ) ≤ 7 / 16)]
      have hr'_hi : r' < 1 := by
        dsimp only [r']
        have hdiv : (r - 9 / 16) / (7 / 16) < 1 := (div_lt_one (by norm_num)).mpr (by linarith)
        nlinarith
      have hnorm : ‖(diskCenter k.1 + ((r' / r : ℝ) : ℂ) * (z - diskCenter k.1)) - diskCenter k.1‖ =
          r' := by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
          div_mul_cancel₀ _ (by linarith)]
      by_cases hjk : j.1 = k.1
      · rw [hjk, hnorm]; exact hr'_lo
      · linarith [sub_lt_norm_of_norm_sub_lt (Ne.symm hjk) (show _ < 1 by rw [hnorm]; exact hr'_hi)]
    · rw [radScale_of_ge_one (1 / 2) (fun j w hw ↦ by
        have := OnePoint.coe_eq_coe.mp hw; subst this
        by_contra hlt; push Not at hlt; exact h ⟨j, hge j, hlt⟩)]
      rw [coe_mem_handleDomain_iff]; intro k; linarith [hge k]

lemma continuous_radScale {g : ℕ} :
    Continuous (fun p : ℝ × outerDomain g ↦ radScale g p.1 p.2.1) := by
  let E_out : Set (ℝ × outerDomain g) :=
    Set.univ ×ˢ (Subtype.val ⁻¹'
      (⋃ k : Fin (2 * g), ((↑) : ℂ → OnePoint ℂ) '' Metric.ball (diskCenter k.1) 1)ᶜ)
  let Ak : Fin (2 * g) → Set (ℝ × outerDomain g) := fun k ↦
    Set.univ ×ˢ (Subtype.val ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (diskCenter k.1) 1))
  have hE_cl : IsClosed E_out :=
    isClosed_univ.prod ((isOpen_iUnion fun k ↦
      OnePoint.isOpen_image_coe.mpr Metric.isOpen_ball).isClosed_compl.preimage
        continuous_subtype_val)
  have hAk_cl (k : Fin (2 * g)) : IsClosed (Ak k) :=
    isClosed_univ.prod (((isCompact_closedBall (diskCenter k.1) 1).image
      OnePoint.continuous_coe).isClosed.preimage continuous_subtype_val)
  have hE_c : ContinuousOn (fun p : ℝ × outerDomain g ↦ radScale g p.1 p.2.1) E_out := by
    refine (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun ⟨a, ⟨x, hx⟩⟩ hp ↦ ?_
    refine radScale_of_ge_one a fun k z hz ↦ ?_
    by_contra hlt; push Not at hlt
    exact hp.2 (mem_iUnion.mpr
      ⟨k, z, Metric.mem_ball.mpr (by simpa [Complex.dist_eq] using hlt), hz.symm⟩)
  have hAk_c (k : Fin (2 * g)) :
      ContinuousOn (fun p : ℝ × outerDomain g ↦ radScale g p.1 p.2.1) (Ak k) := by
    let Fk : ℝ × outerDomain g → OnePoint ℂ := fun p ↦
      let z := fromOnePoint p.2.1
      let r := ‖z - diskCenter k.1‖
      let r' := p.1 + (1 - p.1) * ((r - 9 / 16) / (7 / 16))
      ((diskCenter k.1 + ((r' / r : ℝ) : ℂ) * (z - diskCenter k.1) : ℂ) : OnePoint ℂ)
    have hfrom_c : ContinuousOn (fun p : ℝ × outerDomain g ↦ fromOnePoint p.2.1) (Ak k) := by
      refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff).mpr ?_
      refine (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun p hp ↦ ?_
      obtain ⟨z, _, hz⟩ := hp.2
      change (fromOnePoint p.2.1 : OnePoint ℂ) = p.2.1
      rw [← hz]; rfl
    have hr_c : ContinuousOn
        (fun p : ℝ × outerDomain g ↦ ‖fromOnePoint p.2.1 - diskCenter k.1‖) (Ak k) :=
      (hfrom_c.sub continuousOn_const).norm
    have hr_ne : ∀ p ∈ Ak k, ‖fromOnePoint p.2.1 - diskCenter k.1‖ ≠ 0 := by
      rintro ⟨a, ⟨x, hx⟩⟩ hp
      obtain ⟨z, _, rfl⟩ := hp.2
      have hge := (coe_mem_outerDomain_iff g z).mp hx k
      change ‖z - diskCenter k.1‖ ≠ 0; linarith
    have hFk_c : ContinuousOn Fk (Ak k) :=
      OnePoint.continuous_coe.comp_continuousOn <|
        continuousOn_const.add <|
          (Complex.continuous_ofReal.comp_continuousOn <|
            ((continuousOn_fst.add ((continuousOn_const.sub continuousOn_fst).mul
              ((hr_c.sub continuousOn_const).div_const _))).div hr_c hr_ne)).mul
            (hfrom_c.sub continuousOn_const)
    refine hFk_c.congr fun ⟨a, ⟨x, hx⟩⟩ hp ↦ ?_
    obtain ⟨z, hz, rfl⟩ := hp.2
    have h1 := (coe_mem_outerDomain_iff g z).mp hx k
    have h2 : ‖z - diskCenter k.1‖ ≤ 1 := by simpa [Metric.mem_closedBall, Complex.dist_eq] using hz
    exact radScale_of_annulus a k h1 h2
  have hcov : E_out ∪ ⋃ k : Fin (2 * g), Ak k = Set.univ := by
    ext ⟨a, ⟨x, hx⟩⟩; simp only [mem_union, mem_iUnion, mem_prod, mem_univ, true_and, mem_preimage,
      iff_true, E_out, Ak]
    by_cases h : x ∈ (⋃ k : Fin (2 * g), ((↑) : ℂ → OnePoint ℂ) '' Metric.ball (diskCenter k.1) 1)ᶜ
    · exact Or.inl h
    · right
      rw [mem_compl_iff, not_not, mem_iUnion] at h
      obtain ⟨k, z, hz, rfl⟩ := h
      exact ⟨k, z, Metric.ball_subset_closedBall hz, rfl⟩
  have hfin : ContinuousOn (fun p : ℝ × outerDomain g ↦ radScale g p.1 p.2.1)
      (⋃ k : Fin (2 * g), Ak k) := by
    have hsub : ∀ (s : Finset (Fin (2 * g))),
        ContinuousOn (fun p : ℝ × outerDomain g ↦ radScale g p.1 p.2.1) (⋃ k ∈ s, Ak k) ∧
        IsClosed (⋃ k ∈ s, Ak k) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s _ ih =>
        have heq : (⋃ k ∈ insert a s, Ak k) = Ak a ∪ (⋃ k ∈ s, Ak k) := by ext p; simp
        rw [heq]
        exact ⟨(hAk_c a).union_of_isClosed ih.1 (hAk_cl a) ih.2, (hAk_cl a).union ih.2⟩
    simpa using (hsub Finset.univ).1
  exact continuousOn_univ.mp
    (hcov ▸ hE_c.union_of_isClosed hfin hE_cl (isClosed_iUnion_of_finite hAk_cl))

/-- Descend any continuous `F : C(I × handleDomain g, HandleSurface g)` that respects
`handleGluingRel g` at every `t : I` to a homotopy `C(I × HandleSurface g, HandleSurface g)`. -/
lemma exists_descend_homotopy {g : ℕ} (F : C(I × handleDomain g, HandleSurface g))
    (hrel : ∀ (t : I) (x y : handleDomain g), handleGluingRel g x y → F (t, x) = F (t, y)) :
    ∃ H : C(I × HandleSurface g, HandleSurface g),
      ∀ (t : I) (x : handleDomain g), H (t, handleQuot g x) = F (t, x) := by
  have : CompactSpace (handleDomain g) :=
    isCompact_iff_compactSpace.mp (isClosed_handleDomain g).isCompact
  let qMap : I × handleDomain g → I × HandleSurface g := Prod.map id (handleQuot g)
  have hqCont : Continuous qMap := continuous_id.prodMap (continuous_handleQuot g)
  have hqSurj : Function.Surjective qMap := Function.surjective_id.prodMap (handleQuot_surjective g)
  have hqQuot : Topology.IsQuotientMap qMap :=
    hqCont.isClosedMap.isQuotientMap hqCont hqSurj
  let H_fun : I × HandleSurface g → HandleSurface g := fun p ↦
    F (p.1, (handleQuot_surjective g p.2).choose)
  have hH_comp : H_fun ∘ qMap = F := funext fun ⟨t, x⟩ ↦
    hrel t _ x (handleQuot_eq_iff.mp (handleQuot_surjective g (handleQuot g x)).choose_spec)
  have hH_cont : Continuous H_fun := hqQuot.continuous_iff.mpr (hH_comp ▸ F.continuous)
  exact ⟨⟨H_fun, hH_cont⟩, fun t x ↦ congrFun hH_comp (t, x)⟩

/-- Helper: glue a continuous map on `I × outerDomain g` and continuous maps on each collar
`I × {1/2 ≤ ‖z - 4*k‖ ≤ 9/16}` into a continuous map on `I × handleDomain g`. -/
lemma continuous_glue_handleDomain {g : ℕ} {Y : Type*} [TopologicalSpace Y]
    (F : I × handleDomain g → Y)
    (hOut : ContinuousOn F (Set.univ ×ˢ (Subtype.val ⁻¹' outerDomain g)))
    (hCol : ∀ k : Fin (2 * g), ContinuousOn F (Set.univ ×ˢ (Subtype.val ⁻¹'
      (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (diskCenter k.1) (9 / 16))))) :
    Continuous F := by
  let C₀ : Set (I × handleDomain g) := Set.univ ×ˢ (Subtype.val ⁻¹' outerDomain g)
  let Ck : Fin (2 * g) → Set (I × handleDomain g) := fun k ↦
    Set.univ ×ˢ (Subtype.val ⁻¹'
      (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (diskCenter k.1) (9 / 16)))
  have hC₀_cl : IsClosed C₀ :=
    isClosed_univ.prod ((isClosed_outerDomain g).preimage continuous_subtype_val)
  have hCk_cl (k : Fin (2 * g)) : IsClosed (Ck k) :=
    isClosed_univ.prod (((isCompact_closedBall (diskCenter k.1) (9 / 16)).image
      OnePoint.continuous_coe).isClosed.preimage continuous_subtype_val)
  have hcov : C₀ ∪ ⋃ k : Fin (2 * g), Ck k = Set.univ := by
    ext ⟨t, ⟨x, hx⟩⟩; simp only [mem_union, mem_iUnion, mem_prod, mem_univ, true_and, mem_preimage,
      iff_true, C₀, Ck]
    by_cases h : x ∈ outerDomain g
    · exact Or.inl h
    · right
      rw [outerDomain, mem_compl_iff, not_not, mem_iUnion] at h
      obtain ⟨k, z, hz, rfl⟩ := h
      exact ⟨k, z, Metric.ball_subset_closedBall hz, rfl⟩
  have hfin : ContinuousOn F (⋃ k : Fin (2 * g), Ck k) := by
    have hsub : ∀ (s : Finset (Fin (2 * g))),
        ContinuousOn F (⋃ k ∈ s, Ck k) ∧ IsClosed (⋃ k ∈ s, Ck k) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s _ ih =>
        have heq : (⋃ k ∈ insert a s, Ck k) = Ck a ∪ (⋃ k ∈ s, Ck k) := by ext p; simp
        rw [heq]
        exact ⟨(hCol a).union_of_isClosed ih.1 (hCk_cl a) ih.2, (hCk_cl a).union ih.2⟩
    simpa using (hsub Finset.univ).1
  exact continuousOn_univ.mp
    (hcov ▸ hOut.union_of_isClosed hfin hC₀_cl (isClosed_iUnion_of_finite hCk_cl))


end HomotopyDescent

end TopologicalSpace
