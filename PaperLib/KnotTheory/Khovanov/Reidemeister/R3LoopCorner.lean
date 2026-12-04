/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Khovanov.Reidemeister.R3Tangle

/-!
# Loop Corner Combinatorics for Reidemeister III Invariance

This module handles the unique closed internal loop corner `B01` of the Reidemeister III local
tangle, building the resolved-circle bijection `tangleLoopResolvedCircleEquiv` to `s_base ⊕ Unit`
together with its exterior saddle commutation and the `projEpsLinear` / `inclOneLinear` clasp
identities needed by `R3Algebra.r3RightContractionIso` and `R3Algebra.r3LeftContractionIso`.

## References

- M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. **101** (2000),
  no. 3, 359–426, §5.3.
- D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom. Topol.
  **2** (2002), 337–370, §3.5.3.
- D. Bar-Natan, *Khovanov's homology for tangles and cobordisms*, Geom. Topol. **9** (2005),
  1443–1499, §4.3.
-/

public section

noncomputable section

open Finset PiTensorProduct DualNumber TauCeti TauCeti.Khovanov TauCeti.PDCode

namespace PaperLib.KhovanovReidemeister

section R3LoopCorner

variable {n : ℕ} (D : PDCode n) (c : Fin 3 ↪ Fin n)

/-! ### Loop corner `B01`: bijection `tangleLoopResolvedCircleEquiv` and clasp identities -/

private def r3LoopHalfMap (isDp : Bool) (s_base : Fin n → Bool) (x : Fin (4 * n)) :
    (r3Code D c isDp).CrossingCircle s_base ⊕ Unit :=
  let pos := (crossingSlotEquiv n).symm (D.halfEdge.symm x)
  if hi : pos.1 ∈ Set.range c then
    let j := Classical.choose hi
    match r3PortOf isDp r3LoopSm (j, pos.2) with
    | some p => .inl (Quotient.mk (Relation.EqvGen.setoid ((r3Code D c isDp).CircleStep s_base))
        (r3ExtHalf D c isDp p))
    | none => .inr ()
  else
    .inl (Quotient.mk (Relation.EqvGen.setoid ((r3Code D c isDp).CircleStep s_base)) x)

private theorem r3LoopHalfMap_outside (isDp : Bool) (s_base : Fin n → Bool) {i : Fin n}
    (hi : i ∉ Set.range c) (k : Fin 4) :
    r3LoopHalfMap D c isDp s_base (D.crossing i k) = .inl ⟦D.crossing i k⟧ := by
  unfold r3LoopHalfMap
  have hpos : (crossingSlotEquiv n).symm (D.halfEdge.symm (D.crossing i k)) = (i, k) := by
    simp [crossing_apply]
  simp only [hpos, hi, ↓reduceDIte]

private theorem r3LoopHalfMap_triangle (isDp : Bool) (s_base : Fin n → Bool) (j : Fin 3)
    (k : Fin 4) :
    r3LoopHalfMap D c isDp s_base (D.crossing (c j) k) =
      match r3PortOf isDp r3LoopSm (j, k) with
      | some p => .inl (Quotient.mk (Relation.EqvGen.setoid ((r3Code D c isDp).CircleStep s_base))
          (r3ExtHalf D c isDp p))
      | none => .inr () := by
  unfold r3LoopHalfMap
  have hpos : (crossingSlotEquiv n).symm (D.halfEdge.symm (D.crossing (c j) k)) = (c j, k) := by
    simp [crossing_apply]
  have hmem : c j ∈ Set.range c := ⟨j, rfl⟩
  simp only [hpos, hmem, ↓reduceDIte]
  have hj : Classical.choose hmem = j := c.injective (Classical.choose_spec hmem)
  rw [hj]

private theorem r3LoopHalfMap_extHalf (isDp : Bool) (s_base : Fin n → Bool) (p : Fin 6) :
    r3LoopHalfMap D c isDp s_base (r3ExtHalf D c isDp p) =
      .inl (Quotient.mk (Relation.EqvGen.setoid ((r3Code D c isDp).CircleStep s_base))
        (r3ExtHalf D c isDp (min (r3PortMatch isDp r3LoopSm p) p))) := by
  rw [r3ExtHalf_def, r3LoopHalfMap_triangle, Prod.mk.eta, r3PortOf_extSlot]

private theorem r3LoopHalfMap_respects_circleStep (h : D.HasReidemeisterThreeTriangleArcs c)
    (isDp : Bool) (s_loop s_base : Fin n → Bool)
    (hout : ∀ i, i ∉ Set.range c → s_loop i = s_base i)
    (hsm : r3LocalSm D c isDp s_loop = r3LoopSm)
    (hm : ∀ p, r3PortMatch isDp r3LoopSm p =
      r3PortMatch isDp (r3LocalSm D c isDp s_base) p)
    {x y : Fin (4 * n)} (hstep : (r3Code D c isDp).CircleStep s_loop x y) :
    r3LoopHalfMap D c isDp s_base x = r3LoopHalfMap D c isDp s_base y := by
  obtain ⟨⟨i, k⟩, rfl⟩ : ∃ ik : Fin n × Fin 4, D.crossing ik.1 ik.2 = x :=
    ⟨(crossingSlotEquiv n).symm (D.halfEdge.symm x), by simp [crossing_apply]⟩
  have heqv_ext : ∀ z : Fin (4 * n),
      (∀ w : Fin 3 × Fin 4, r3IntArc isDp w ≠ none → z ≠ D.crossing (c w.1) w.2) →
      r3LoopHalfMap D c isDp s_base z = .inl ⟦z⟧ := by
    intro z hz
    obtain ⟨⟨iz, kz⟩, rfl⟩ : ∃ ik : Fin n × Fin 4, D.crossing ik.1 ik.2 = z :=
      ⟨(crossingSlotEquiv n).symm (D.halfEdge.symm z), by simp [crossing_apply]⟩
    by_cases hiz : iz ∈ Set.range c
    · obtain ⟨jz, rfl⟩ := hiz
      have hnone : r3IntArc isDp (jz, kz) = none := by
        by_contra hne; exact hz (jz, kz) hne rfl
      have hsome : (r3ExtIdx isDp (jz, kz)).isSome := by
        have h1 := r3ExtIdx_none_iff_intArc_isSome isDp (jz, kz)
        cases hidx : r3ExtIdx isDp (jz, kz) <;> simp_all
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hsome
      have hjk : (jz, kz) = r3ExtSlot isDp p := (r3ExtIdx_eq_some_iff isDp (jz, kz) p).mp hp
      have hzext : D.crossing (c jz) kz = r3ExtHalf D c isDp p := by
        rw [r3ExtHalf_def, ← hjk]
      rw [hzext, r3LoopHalfMap_extHalf]
      congr 1; apply Quotient.sound
      rcases min_choice (r3PortMatch isDp r3LoopSm p) p with hmin | hmin
      · rw [hmin, hm p]
        exact Relation.EqvGen.symm _ _ (eqvGen_circleStep_portMatch D c h isDp s_base p)
      · rw [hmin]
    · rw [r3LoopHalfMap_outside D c isDp s_base hiz]
  rcases hstep with hedge | hturn
  · subst hedge
    by_cases hi : i ∈ Set.range c
    · obtain ⟨j, rfl⟩ := hi
      cases harc : r3IntArc isDp (j, k) with
      | some w =>
        have hw := r3Code_edgePair_intArc D c h isDp harc
        rw [hw, r3LoopHalfMap_triangle, r3LoopHalfMap_triangle, Prod.mk.eta,
          r3PortOf_intArc isDp _ (j, k) w harc]
      | none =>
        have hx : ∀ z : Fin 3 × Fin 4, r3IntArc isDp z ≠ none →
            D.crossing (c j) k ≠ D.crossing (c z.1) z.2 := by
          intro z hz heq
          rw [crossing_apply, crossing_apply] at heq
          have heq' := (crossingSlotEquiv n).injective (D.halfEdge.injective heq)
          have hjkz : (j, k) = z := Prod.ext (c.injective (Prod.mk.inj heq').1) (Prod.mk.inj heq').2
          rw [← hjkz, harc] at hz; exact hz rfl
        have hy := edgePair_ext_or_outside D c h isDp (D.crossing (c j) k) hx
        rw [heqv_ext _ hx, heqv_ext _ hy]
        congr 1; exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl rfl))
    · have hx : ∀ z : Fin 3 × Fin 4, r3IntArc isDp z ≠ none →
          D.crossing i k ≠ D.crossing (c z.1) z.2 := by
        intro z _ heq
        rw [crossing_apply, crossing_apply] at heq
        have heq' := (crossingSlotEquiv n).injective (D.halfEdge.injective heq)
        exact hi ⟨z.1, (Prod.mk.inj heq').1.symm⟩
      have hy := edgePair_ext_or_outside D c h isDp (D.crossing i k) hx
      rw [heqv_ext _ hx, heqv_ext _ hy]
      congr 1; exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl rfl))
  · subst hturn
    have hturn_eq : (r3Code D c isDp).smoothingTurn ((r3Code D c isDp).smoothingChoice s_loop)
        (D.crossing i k) =
        D.crossing i (slotSmoothing ((r3Code D c isDp).smoothingChoice s_loop i) k) := by
      rw [← r3Code_crossing D c isDp, ← r3Code_crossing D c isDp]
      simp only [crossing_apply, smoothingTurn_crossing]
    rw [hturn_eq]
    by_cases hi : i ∈ Set.range c
    · obtain ⟨j, rfl⟩ := hi
      rw [r3LoopHalfMap_triangle, r3LoopHalfMap_triangle, ← r3LocalSm_apply D c isDp s_loop j, hsm,
        ← r3SlotSm_eq_slotSmoothing]
      have hport := r3PortOf_r3SlotSm isDp r3LoopSm (j, k)
      change (match r3PortOf isDp r3LoopSm (j, k) with
        | some p => Sum.inl (Quotient.mk _ (r3ExtHalf D c isDp p))
        | none => Sum.inr ()) =
        (match r3PortOf isDp r3LoopSm (j, r3SlotSm (r3LoopSm.apply j) k) with
        | some p => Sum.inl (Quotient.mk _ (r3ExtHalf D c isDp p))
        | none => Sum.inr ())
      rw [hport]
    · rw [r3LoopHalfMap_outside D c isDp s_base hi, r3LoopHalfMap_outside D c isDp s_base hi]
      have hsm' : (r3Code D c isDp).smoothingChoice s_loop i =
          (r3Code D c isDp).smoothingChoice s_base i := by
        cases hs₁ : s_loop i
        · have hs₂ : s_base i = false := (hout i hi).symm.trans hs₁
          simp [hs₁, hs₂]
        · have hs₂ : s_base i = true := (hout i hi).symm.trans hs₁
          simp [hs₁, hs₂]
      rw [hsm']
      congr 1
      refine Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr ?_))
      rw [← r3Code_crossing D c isDp, ← r3Code_crossing D c isDp]
      simp only [crossing_apply, smoothingTurn_crossing]

private theorem r3LoopHalfMap_respects_eqvGen (h : D.HasReidemeisterThreeTriangleArcs c)
    (isDp : Bool) (s_loop s_base : Fin n → Bool)
    (hout : ∀ i, i ∉ Set.range c → s_loop i = s_base i)
    (hsm : r3LocalSm D c isDp s_loop = r3LoopSm)
    (hm : ∀ p, r3PortMatch isDp r3LoopSm p =
      r3PortMatch isDp (r3LocalSm D c isDp s_base) p)
    {x y : Fin (4 * n)} (heqv : Relation.EqvGen ((r3Code D c isDp).CircleStep s_loop) x y) :
    r3LoopHalfMap D c isDp s_base x = r3LoopHalfMap D c isDp s_base y := by
  induction heqv with
  | rel _ _ hstep =>
    exact r3LoopHalfMap_respects_circleStep D c h isDp s_loop s_base hout hsm hm hstep
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Bijection of crossing circles from a loop corner `s_loop` to `s_base ⊕ Unit`. -/
def tangleLoopCrossingCircleEquiv (h : D.HasReidemeisterThreeTriangleArcs c) (isDp : Bool)
    (s_loop s_base : Fin n → Bool)
    (hout : ∀ i, i ∉ Set.range c → s_loop i = s_base i)
    (hsm : r3LocalSm D c isDp s_loop = r3LoopSm)
    (hlf : r3LoopFree isDp (r3LocalSm D c isDp s_base) = true)
    (hm : ∀ p, r3PortMatch isDp r3LoopSm p =
      r3PortMatch isDp (r3LocalSm D c isDp s_base) p) :
    (r3Code D c isDp).CrossingCircle s_loop ≃
      (r3Code D c isDp).CrossingCircle s_base ⊕ Unit where
  toFun := Quotient.lift (r3LoopHalfMap D c isDp s_base)
    fun _ _ heqv ↦ r3LoopHalfMap_respects_eqvGen D c h isDp s_loop s_base hout hsm hm heqv
  invFun := Sum.elim
    (Quotient.lift
      (fun x ↦ (Quotient.mk (Relation.EqvGen.setoid ((r3Code D c isDp).CircleStep s_loop))
        (r3HalfMap D c isDp isDp (r3LocalSm D c isDp s_base) x) :
          (r3Code D c isDp).CrossingCircle s_loop))
      fun _ _ heqv ↦ Quotient.sound (by
        induction heqv with
        | rel _ _ hstep =>
          exact r3HalfMap_respects_circleStep D c h isDp isDp s_base s_loop
            (fun i hi ↦ (hout i hi).symm) hlf
            (fun p ↦ by rw [hsm]; exact (hm p).symm) hstep
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2))
    (fun _ ↦ Quotient.mk (Relation.EqvGen.setoid ((r3Code D c isDp).CircleStep s_loop))
      (r3LoopRep D c))
  left_inv := by
    intro C
    refine Quotient.inductionOn C fun x ↦ ?_
    obtain ⟨⟨i, k⟩, rfl⟩ : ∃ ik : Fin n × Fin 4, D.crossing ik.1 ik.2 = x :=
      ⟨(crossingSlotEquiv n).symm (D.halfEdge.symm x), by simp [crossing_apply]⟩
    simp only [Quotient.lift_mk]
    by_cases hi : i ∈ Set.range c
    · obtain ⟨j, rfl⟩ := hi
      rw [r3LoopHalfMap_triangle]
      cases hp : r3PortOf isDp r3LoopSm (j, k) with
      | some p =>
        simp only [Sum.elim_inl, Quotient.lift_mk, r3HalfMap_extHalf]
        apply Quotient.sound
        have h1 : Relation.EqvGen ((r3Code D c isDp).CircleStep s_loop)
            (D.crossing (c j) k) (r3ExtHalf D c isDp p) := by
          apply eqvGen_circleStep_of_r3PortOf D c h isDp s_loop (j, k) p
          rw [hsm]; exact hp
        rcases min_choice (r3PortMatch isDp (r3LocalSm D c isDp s_base) p) p with hmin | hmin
        · rw [hmin, ← hm p]
          have h2 : Relation.EqvGen ((r3Code D c isDp).CircleStep s_loop)
              (r3ExtHalf D c isDp p) (r3ExtHalf D c isDp (r3PortMatch isDp r3LoopSm p)) := by
            simpa [hsm] using eqvGen_circleStep_portMatch D c h isDp s_loop p
          exact Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ h1 h2)
        · rw [hmin]; exact Relation.EqvGen.symm _ _ h1
      | none =>
        simp only [Sum.elim_inr]
        exact Quotient.sound (Relation.EqvGen.symm _ _
          (eqvGen_circleStep_loopRep D c h isDp s_loop hsm (j, k) hp))
    · rw [r3LoopHalfMap_outside D c isDp s_base hi]
      simp only [Sum.elim_inl, Quotient.lift_mk, r3HalfMap_outside D c isDp isDp _ hi]
  right_inv := by
    rintro (C | ⟨⟩)
    · refine Quotient.inductionOn C fun x ↦ ?_
      obtain ⟨⟨i, k⟩, rfl⟩ : ∃ ik : Fin n × Fin 4, D.crossing ik.1 ik.2 = x :=
        ⟨(crossingSlotEquiv n).symm (D.halfEdge.symm x), by simp [crossing_apply]⟩
      simp only [Sum.elim_inl, Quotient.lift_mk]
      by_cases hi : i ∈ Set.range c
      · obtain ⟨j, rfl⟩ := hi
        rw [r3HalfMap_triangle]
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp
          (r3PortOf_eq_some_of_loopFree isDp _ hlf (j, k))
        rw [hp, r3LoopHalfMap_extHalf]
        congr 1; apply Quotient.sound
        have h1 := eqvGen_circleStep_of_r3PortOf D c h isDp s_base (j, k) p hp
        rcases min_choice (r3PortMatch isDp r3LoopSm p) p with hmin | hmin
        · rw [hmin, hm p]
          exact Relation.EqvGen.symm _ _
            (Relation.EqvGen.trans _ _ _ h1 (eqvGen_circleStep_portMatch D c h isDp s_base p))
        · rw [hmin]; exact Relation.EqvGen.symm _ _ h1
      · rw [r3HalfMap_outside D c isDp isDp _ hi, r3LoopHalfMap_outside D c isDp s_base hi]
    · simp only [Sum.elim_inr, Quotient.lift_mk, r3LoopRep_def, r3LoopHalfMap_triangle,
        r3PortOf_loopRep]

/-- Bijection of resolved circles from a loop corner `s_loop` to `s_base ⊕ Unit`. -/
def tangleLoopResolvedCircleEquiv (h : D.HasReidemeisterThreeTriangleArcs c) (isDp : Bool)
    (s_loop s_base : Fin n → Bool)
    (hout : ∀ i, i ∉ Set.range c → s_loop i = s_base i)
    (hsm : r3LocalSm D c isDp s_loop = r3LoopSm)
    (hlf : r3LoopFree isDp (r3LocalSm D c isDp s_base) = true)
    (hm : ∀ p, r3PortMatch isDp r3LoopSm p =
      r3PortMatch isDp (r3LocalSm D c isDp s_base) p) :
    (r3Code D c isDp).ResolvedCircle s_loop ≃
      (r3Code D c isDp).ResolvedCircle s_base ⊕ Unit :=
  (Equiv.sumCongr
      (tangleLoopCrossingCircleEquiv D c h isDp s_loop s_base hout hsm hlf hm)
      (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _) |>.trans (Equiv.sumAssoc _ _ _).symm))

theorem tangleLoopResolvedCircleEquiv_inl_outside (h : D.HasReidemeisterThreeTriangleArcs c)
    (isDp : Bool) (s_loop s_base : Fin n → Bool)
    (hout : ∀ i, i ∉ Set.range c → s_loop i = s_base i)
    (hsm : r3LocalSm D c isDp s_loop = r3LoopSm)
    (hlf : r3LoopFree isDp (r3LocalSm D c isDp s_base) = true)
    (hm : ∀ p, r3PortMatch isDp r3LoopSm p =
      r3PortMatch isDp (r3LocalSm D c isDp s_base) p)
    {i : Fin n} (hi : i ∉ Set.range c) (k : Fin 4) :
    tangleLoopResolvedCircleEquiv D c h isDp s_loop s_base hout hsm hlf hm
      (.inl ⟦D.crossing i k⟧) = .inl (.inl ⟦D.crossing i k⟧) := by
  simp only [tangleLoopResolvedCircleEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
    tangleLoopCrossingCircleEquiv, Equiv.coe_fn_mk, Quotient.lift_mk,
    r3LoopHalfMap_outside D c isDp s_base hi, Equiv.sumAssoc_apply_inl_inl,
    Equiv.sumAssoc_symm_apply_inl]
  rfl

theorem tangleLoopResolvedCircleEquiv_inl_extHalf (h : D.HasReidemeisterThreeTriangleArcs c)
    (isDp : Bool) (s_loop s_base : Fin n → Bool)
    (hout : ∀ i, i ∉ Set.range c → s_loop i = s_base i)
    (hsm : r3LocalSm D c isDp s_loop = r3LoopSm)
    (hlf : r3LoopFree isDp (r3LocalSm D c isDp s_base) = true)
    (hm : ∀ p, r3PortMatch isDp r3LoopSm p =
      r3PortMatch isDp (r3LocalSm D c isDp s_base) p)
    (p : Fin 6) :
    tangleLoopResolvedCircleEquiv D c h isDp s_loop s_base hout hsm hlf hm
      (.inl ⟦r3ExtHalf D c isDp p⟧) = .inl (.inl ⟦r3ExtHalf D c isDp p⟧) := by
  simp only [tangleLoopResolvedCircleEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
    tangleLoopCrossingCircleEquiv, Equiv.coe_fn_mk, Quotient.lift_mk, r3LoopHalfMap_extHalf,
    Equiv.sumAssoc_apply_inl_inl, Equiv.sumAssoc_symm_apply_inl]
  congr 2; apply Quotient.sound
  rcases min_choice (r3PortMatch isDp r3LoopSm p) p with hmin | hmin
  · rw [hmin, hm p]
    exact Relation.EqvGen.symm _ _ (eqvGen_circleStep_portMatch D c h isDp s_base p)
  · rw [hmin]

theorem tangleLoopResolvedCircleEquiv_inl_loopRep (h : D.HasReidemeisterThreeTriangleArcs c)
    (isDp : Bool) (s_loop s_base : Fin n → Bool)
    (hout : ∀ i, i ∉ Set.range c → s_loop i = s_base i)
    (hsm : r3LocalSm D c isDp s_loop = r3LoopSm)
    (hlf : r3LoopFree isDp (r3LocalSm D c isDp s_base) = true)
    (hm : ∀ p, r3PortMatch isDp r3LoopSm p =
      r3PortMatch isDp (r3LocalSm D c isDp s_base) p) :
    tangleLoopResolvedCircleEquiv D c h isDp s_loop s_base hout hsm hlf hm
      (.inl ⟦r3LoopRep D c⟧) = .inr () := by
  simp only [tangleLoopResolvedCircleEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
    tangleLoopCrossingCircleEquiv, Equiv.coe_fn_mk, Quotient.lift_mk, r3LoopRep_def,
    r3LoopHalfMap_triangle, r3PortOf_loopRep, Equiv.sumAssoc_apply_inl_inr, Sum.map_inr,
    Equiv.sumComm_apply, Sum.swap_inl]
  rfl

theorem tangleLoopResolvedCircleEquiv_inr (h : D.HasReidemeisterThreeTriangleArcs c) (isDp : Bool)
    (s_loop s_base : Fin n → Bool)
    (hout : ∀ i, i ∉ Set.range c → s_loop i = s_base i)
    (hsm : r3LocalSm D c isDp s_loop = r3LoopSm)
    (hlf : r3LoopFree isDp (r3LocalSm D c isDp s_base) = true)
    (hm : ∀ p, r3PortMatch isDp r3LoopSm p =
      r3PortMatch isDp (r3LocalSm D c isDp s_base) p)
    (u : Fin (r3Code D c isDp).crossinglessComponentCount) :
    tangleLoopResolvedCircleEquiv D c h isDp s_loop s_base hout hsm hlf hm (.inr u) =
      .inl (.inr u) := by
  simp [tangleLoopResolvedCircleEquiv]

theorem tangleLoopResolvedCircleEquiv_symm_inl_inl_outside
    (h : D.HasReidemeisterThreeTriangleArcs c) (isDp : Bool) (s_loop s_base : Fin n → Bool)
    (hout : ∀ i, i ∉ Set.range c → s_loop i = s_base i)
    (hsm : r3LocalSm D c isDp s_loop = r3LoopSm)
    (hlf : r3LoopFree isDp (r3LocalSm D c isDp s_base) = true)
    (hm : ∀ p, r3PortMatch isDp r3LoopSm p =
      r3PortMatch isDp (r3LocalSm D c isDp s_base) p)
    {i : Fin n} (hi : i ∉ Set.range c) (k : Fin 4) :
    (tangleLoopResolvedCircleEquiv D c h isDp s_loop s_base hout hsm hlf hm).symm
      (.inl (.inl ⟦D.crossing i k⟧)) = .inl ⟦D.crossing i k⟧ := by
  rw [Equiv.symm_apply_eq]
  exact (tangleLoopResolvedCircleEquiv_inl_outside D c h isDp s_loop s_base hout hsm hlf hm hi
    k).symm

theorem tangleLoopResolvedCircleEquiv_symm_inl_inl_extHalf
    (h : D.HasReidemeisterThreeTriangleArcs c) (isDp : Bool) (s_loop s_base : Fin n → Bool)
    (hout : ∀ i, i ∉ Set.range c → s_loop i = s_base i)
    (hsm : r3LocalSm D c isDp s_loop = r3LoopSm)
    (hlf : r3LoopFree isDp (r3LocalSm D c isDp s_base) = true)
    (hm : ∀ p, r3PortMatch isDp r3LoopSm p =
      r3PortMatch isDp (r3LocalSm D c isDp s_base) p)
    (p : Fin 6) :
    (tangleLoopResolvedCircleEquiv D c h isDp s_loop s_base hout hsm hlf hm).symm
      (.inl (.inl ⟦r3ExtHalf D c isDp p⟧)) = .inl ⟦r3ExtHalf D c isDp p⟧ := by
  rw [Equiv.symm_apply_eq]
  exact (tangleLoopResolvedCircleEquiv_inl_extHalf D c h isDp s_loop s_base hout hsm hlf hm p).symm

theorem tangleLoopResolvedCircleEquiv_symm_inl_inr (h : D.HasReidemeisterThreeTriangleArcs c)
    (isDp : Bool) (s_loop s_base : Fin n → Bool)
    (hout : ∀ i, i ∉ Set.range c → s_loop i = s_base i)
    (hsm : r3LocalSm D c isDp s_loop = r3LoopSm)
    (hlf : r3LoopFree isDp (r3LocalSm D c isDp s_base) = true)
    (hm : ∀ p, r3PortMatch isDp r3LoopSm p =
      r3PortMatch isDp (r3LocalSm D c isDp s_base) p)
    (u : Fin (r3Code D c isDp).crossinglessComponentCount) :
    (tangleLoopResolvedCircleEquiv D c h isDp s_loop s_base hout hsm hlf hm).symm (.inl (.inr u)) =
      .inr u := by
  rw [Equiv.symm_apply_eq]
  exact (tangleLoopResolvedCircleEquiv_inr D c h isDp s_loop s_base hout hsm hlf hm u).symm

/-- Every circle in `s_loop` is either a crossing-free component, an outside half-edge, an
external boundary port, or the internal closed loop `r3LoopRep`. -/
theorem loop_resolvedCircle_cases (h : D.HasReidemeisterThreeTriangleArcs c) (isDp : Bool)
    (s_loop : Fin n → Bool) (hsm : r3LocalSm D c isDp s_loop = r3LoopSm)
    (C : (r3Code D c isDp).ResolvedCircle s_loop) :
    (∃ u, C = .inr u) ∨
    (∃ (i : Fin n) (_ : i ∉ Set.range c) (k : Fin 4), C = .inl ⟦D.crossing i k⟧) ∨
    (∃ p : Fin 6, C = .inl ⟦r3ExtHalf D c isDp p⟧) ∨
    C = .inl ⟦r3LoopRep D c⟧ := by
  rcases C with C | u
  · refine Quotient.inductionOn C fun x ↦ ?_
    obtain ⟨⟨i, k⟩, rfl⟩ : ∃ ik : Fin n × Fin 4, D.crossing ik.1 ik.2 = x :=
      ⟨(crossingSlotEquiv n).symm (D.halfEdge.symm x), by simp [crossing_apply]⟩
    by_cases hi : i ∈ Set.range c
    · obtain ⟨j, rfl⟩ := hi
      cases hp : r3PortOf isDp r3LoopSm (j, k) with
      | some p =>
        right; right; left
        refine ⟨p, ?_⟩
        congr 1; apply Quotient.sound
        apply eqvGen_circleStep_of_r3PortOf D c h isDp s_loop (j, k) p
        rw [hsm]; exact hp
      | none =>
        right; right; right
        congr 1
        exact Quotient.sound (eqvGen_circleStep_loopRep D c h isDp s_loop hsm (j, k) hp)
    · right; left; exact ⟨i, hi, k, rfl⟩
  · left; exact ⟨u, rfl⟩

/-- Naturality of `tangleLoopResolvedCircleEquiv` along any exterior saddle edge `c_e`. -/
theorem tangleLoopResolvedCircleEquiv_resolutionEdgeMap_exterior
    (h : D.HasReidemeisterThreeTriangleArcs c) (isDp : Bool)
    {s_loop t_loop s_base t_base : Fin n → Bool} {c_e : Fin n}
    (hst_l : ∀ j, j ≠ c_e → s_loop j = t_loop j) (hc_l : s_loop c_e ≠ t_loop c_e)
    (h_l : #((r3Code D c isDp).circlesAt s_loop c_e) = 2 ∨
      #((r3Code D c isDp).circlesAt t_loop c_e) = 2)
    (hst_b : ∀ j, j ≠ c_e → s_base j = t_base j) (hc_b : s_base c_e ≠ t_base c_e)
    (h_b : #((r3Code D c isDp).circlesAt s_base c_e) = 2 ∨
      #((r3Code D c isDp).circlesAt t_base c_e) = 2)
    (houts : ∀ i, i ∉ Set.range c → s_loop i = s_base i)
    (houtt : ∀ i, i ∉ Set.range c → t_loop i = t_base i)
    (hsms : r3LocalSm D c isDp s_loop = r3LoopSm)
    (hsmt : r3LocalSm D c isDp t_loop = r3LoopSm)
    (hlfs : r3LoopFree isDp (r3LocalSm D c isDp s_base) = true)
    (hlft : r3LoopFree isDp (r3LocalSm D c isDp t_base) = true)
    (hms : ∀ p, r3PortMatch isDp r3LoopSm p =
      r3PortMatch isDp (r3LocalSm D c isDp s_base) p)
    (hmt : ∀ p, r3PortMatch isDp r3LoopSm p =
      r3PortMatch isDp (r3LocalSm D c isDp t_base) p)
    (R : Type*) [CommRing R] :
    (LinearMap.comp
      (reindex R (fun _ ↦ R[ε])
        (tangleLoopResolvedCircleEquiv D c h isDp t_loop t_base houtt hsmt hlft hmt)).toLinearMap
      (((r3Code D c isDp).resolutionEdgeMap hst_l hc_l h_l R).comp
        (reindex R (fun _ ↦ R[ε])
          (tangleLoopResolvedCircleEquiv D c h isDp s_loop s_base
            houts hsms hlfs hms).symm).toLinearMap)) =
      if hs : #((r3Code D c isDp).circlesAt s_base c_e) = 2 then
        (fiberwiseMul (R := R) (A := fun _ ↦ R[ε])
          (Sum.map ((r3Code D c isDp).saddleResolvedCircleMap hst_b
            ((r3Code D c isDp).card_circlesAt_eq_one_of_card_circlesAt_eq_two
              hst_b hc_b hs)) id)).toLinearMap
      else
        fiberwiseSplit (R := R)
          (Sum.map ((r3Code D c isDp).saddleResolvedCircleMap (fun j hj ↦ (hst_b j hj).symm)
            ((r3Code D c isDp).card_circlesAt_eq_one_of_card_circlesAt_eq_two
              (fun j hj ↦ (hst_b j hj).symm) hc_b.symm (h_b.resolve_left hs))) id) := by
  let es := tangleLoopResolvedCircleEquiv D c h isDp s_loop s_base houts hsms hlfs hms
  let et := tangleLoopResolvedCircleEquiv D c h isDp t_loop t_base houtt hsmt hlft hmt
  have hcards : Fintype.card ((r3Code D c isDp).ResolvedCircle s_loop) =
      Fintype.card ((r3Code D c isDp).ResolvedCircle s_base) + 1 := by
    simpa [Fintype.card_sum] using Fintype.card_congr es
  have hcardt : Fintype.card ((r3Code D c isDp).ResolvedCircle t_loop) =
      Fintype.card ((r3Code D c isDp).ResolvedCircle t_base) + 1 := by
    simpa [Fintype.card_sum] using Fintype.card_congr et
  have hcase_l := (r3Code D c isDp).card_resolvedCircle_of_saddle hst_l hc_l h_l
  have hcase_b := (r3Code D c isDp).card_resolvedCircle_of_saddle hst_b hc_b h_b
  rcases hcase_b with ⟨hs_b, hcs_b⟩ | ⟨ht_b, hct_b⟩ <;>
  rcases hcase_l with ⟨hs_l, hcs_l⟩ | ⟨ht_l, hct_l⟩
  · simp only [hs_b, ↓reduceDIte]
    rw [(r3Code D c isDp).resolutionEdgeMap_eq_resolutionMergeMap hst_l hc_l h_l R hs_l,
      resolutionMergeMap_def]
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply]
    have hcomm : et ∘ (r3Code D c isDp).saddleResolvedCircleMap hst_l
        ((r3Code D c isDp).card_circlesAt_eq_one_of_card_circlesAt_eq_two hst_l hc_l hs_l) =
      Sum.map ((r3Code D c isDp).saddleResolvedCircleMap hst_b
        ((r3Code D c isDp).card_circlesAt_eq_one_of_card_circlesAt_eq_two
          hst_b hc_b hs_b)) id ∘ es := by
      funext C
      rcases loop_resolvedCircle_cases D c h isDp s_loop hsms C with
        ⟨u, rfl⟩ | ⟨i, hi, k, rfl⟩ | ⟨p, rfl⟩ | rfl
      · simp [es, et, saddleResolvedCircleMap_inr, tangleLoopResolvedCircleEquiv_inr]
      · simp only [Function.comp_apply, saddleResolvedCircleMap_inl, saddleCircleMap_mk]
        rw [tangleLoopResolvedCircleEquiv_inl_outside D c h isDp _ _ _ _ _ _ hi,
          tangleLoopResolvedCircleEquiv_inl_outside D c h isDp _ _ _ _ _ _ hi]
        simp only [Sum.map_inl, saddleResolvedCircleMap_inl, saddleCircleMap_mk]
      · simp [es, et, saddleResolvedCircleMap_inl, saddleCircleMap_mk,
          tangleLoopResolvedCircleEquiv_inl_extHalf]
      · simp [es, et, saddleResolvedCircleMap_inl, saddleCircleMap_mk,
          tangleLoopResolvedCircleEquiv_inl_loopRep]
    have hre := reindex_fiberwiseMul es et hcomm ((reindex R (fun _ ↦ R[ε]) es.symm) x)
    rw [← reindex_symm, LinearEquiv.apply_symm_apply] at hre
    simpa [reindex_symm] using hre
  · omega
  · omega
  · have hns_b : ¬ #((r3Code D c isDp).circlesAt s_base c_e) = 2 := by
      intro hs; have := (r3Code D c isDp).card_resolvedCircle_source_eq_target_add_one hst_b
        ((r3Code D c isDp).card_circlesAt_eq_one_of_card_circlesAt_eq_two hst_b hc_b hs) hs
      omega
    simp only [hns_b, ↓reduceDIte]
    rw [(r3Code D c isDp).resolutionEdgeMap_eq_resolutionSplitMap hst_l hc_l h_l R ht_l,
      resolutionSplitMap_def]
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hcomm : es ∘ (r3Code D c isDp).saddleResolvedCircleMap (fun j hj ↦ (hst_l j hj).symm)
        ((r3Code D c isDp).card_circlesAt_eq_one_of_card_circlesAt_eq_two
          (fun j hj ↦ (hst_l j hj).symm) hc_l.symm ht_l) =
      Sum.map ((r3Code D c isDp).saddleResolvedCircleMap (fun j hj ↦ (hst_b j hj).symm)
        ((r3Code D c isDp).card_circlesAt_eq_one_of_card_circlesAt_eq_two
          (fun j hj ↦ (hst_b j hj).symm) hc_b.symm ht_b)) id ∘ et := by
      funext C
      rcases loop_resolvedCircle_cases D c h isDp t_loop hsmt C with
        ⟨u, rfl⟩ | ⟨i, hi, k, rfl⟩ | ⟨p, rfl⟩ | rfl
      · simp [es, et, saddleResolvedCircleMap_inr, tangleLoopResolvedCircleEquiv_inr]
      · simp only [Function.comp_apply, saddleResolvedCircleMap_inl, saddleCircleMap_mk]
        rw [tangleLoopResolvedCircleEquiv_inl_outside D c h isDp _ _ _ _ _ _ hi,
          tangleLoopResolvedCircleEquiv_inl_outside D c h isDp _ _ _ _ _ _ hi]
        simp only [Sum.map_inl, saddleResolvedCircleMap_inl, saddleCircleMap_mk]
      · simp [es, et, saddleResolvedCircleMap_inl, saddleCircleMap_mk,
          tangleLoopResolvedCircleEquiv_inl_extHalf]
      · simp [es, et, saddleResolvedCircleMap_inl, saddleCircleMap_mk,
          tangleLoopResolvedCircleEquiv_inl_loopRep]
    have hre := reindex_fiberwiseSplit (R := R) et es hcomm ((reindex R (fun _ ↦ R[ε]) es.symm) x)
    rw [← reindex_symm, LinearEquiv.apply_symm_apply] at hre
    simpa [reindex_symm] using hre

/-- **Unified split-projection identity at `B01`**: covers both `fB : B00 → B01` and
`φ01 : A01 → B01`. -/
theorem projEpsLinear_comp_reindex_tangleLoop_resolutionEdgeMap
    (h : D.HasReidemeisterThreeTriangleArcs c) (isDp : Bool)
    {s_src s_loop s_base : Fin n → Bool} {c_e : Fin n}
    (hst : ∀ j, j ≠ c_e → s_src j = s_loop j) (hc : s_src c_e ≠ s_loop c_e)
    (h_edge : #((r3Code D c isDp).circlesAt s_src c_e) = 2 ∨
      #((r3Code D c isDp).circlesAt s_loop c_e) = 2)
    (hout_lb : ∀ i, i ∉ Set.range c → s_loop i = s_base i)
    (hout_sb : ∀ i, i ∉ Set.range c → s_src i = s_base i)
    (hsm : r3LocalSm D c isDp s_loop = r3LoopSm)
    (hlf_b : r3LoopFree isDp (r3LocalSm D c isDp s_base) = true)
    (hlf_s : r3LoopFree isDp (r3LocalSm D c isDp s_src) = true)
    (hm_lb : ∀ p, r3PortMatch isDp r3LoopSm p =
      r3PortMatch isDp (r3LocalSm D c isDp s_base) p)
    (hm_sb : ∀ p, r3PortMatch isDp (r3LocalSm D c isDp s_src) p =
      r3PortMatch isDp (r3LocalSm D c isDp s_base) p)
    (R : Type*) [CommRing R] :
    (projEpsLinear R ((r3Code D c isDp).ResolvedCircle s_base)).comp
      ((reindex R (fun _ ↦ R[ε])
          (tangleLoopResolvedCircleEquiv D c h isDp s_loop s_base
            hout_lb hsm hlf_b hm_lb)).toLinearMap.comp
        ((r3Code D c isDp).resolutionEdgeMap hst hc h_edge R)) =
    (reindex R (fun _ ↦ R[ε])
      (tangleResolvedCircleEquiv D c h isDp isDp s_src s_base
        hout_sb hlf_s hlf_b hm_sb)).toLinearMap := by
  let el := tangleLoopResolvedCircleEquiv D c h isDp s_loop s_base hout_lb hsm hlf_b hm_lb
  let es := tangleResolvedCircleEquiv D c h isDp isDp s_src s_base hout_sb hlf_s hlf_b hm_sb
  have hcard_l : Fintype.card ((r3Code D c isDp).ResolvedCircle s_loop) =
      Fintype.card ((r3Code D c isDp).ResolvedCircle s_base) + 1 := by
    simpa [Fintype.card_sum] using Fintype.card_congr el
  have hcard_s : Fintype.card ((r3Code D c isDp).ResolvedCircle s_src) =
      Fintype.card ((r3Code D c isDp).ResolvedCircle s_base) := Fintype.card_congr es
  have hsplit : #((r3Code D c isDp).circlesAt s_loop c_e) = 2 := by
    rcases (r3Code D c isDp).card_resolvedCircle_of_saddle hst hc h_edge with ⟨_, h1⟩ | ⟨ht, _⟩
    · omega
    · exact ht
  rw [(r3Code D c isDp).resolutionEdgeMap_eq_resolutionSplitMap hst hc h_edge R hsplit,
    resolutionSplitMap_def]
  let sadd := (r3Code D c isDp).saddleResolvedCircleMap (fun j hj ↦ (hst j hj).symm)
    ((r3Code D c isDp).card_circlesAt_eq_one_of_card_circlesAt_eq_two
      (fun j hj ↦ (hst j hj).symm) hc.symm hsplit)
  let f : (r3Code D c isDp).ResolvedCircle s_base ⊕ Unit →
      (r3Code D c isDp).ResolvedCircle s_base := es ∘ sadd ∘ el.symm
  have hf : ∀ C, f (.inl C) = C := by
    intro C
    rcases loopFree_resolvedCircle_cases D c h isDp s_base hlf_b C with
      ⟨u, rfl⟩ | ⟨i, hi, k, rfl⟩ | ⟨p, rfl⟩
    · simp [f, sadd, el, es, tangleLoopResolvedCircleEquiv_symm_inl_inr,
        saddleResolvedCircleMap_inr, tangleResolvedCircleEquiv_inr]
    · simp only [f, sadd, el, es, Function.comp_apply]
      rw [tangleLoopResolvedCircleEquiv_symm_inl_inl_outside D c h isDp _ _ _ _ _ _ hi,
        saddleResolvedCircleMap_inl, saddleCircleMap_mk,
        tangleResolvedCircleEquiv_inl_outside D c h isDp isDp _ _ _ _ _ _ hi]
    · simp [f, sadd, el, es, tangleLoopResolvedCircleEquiv_symm_inl_inl_extHalf,
        saddleResolvedCircleMap_inl, saddleCircleMap_mk,
        tangleResolvedCircleEquiv_inl_extHalf]
  have hcomm : es ∘ sadd = f ∘ el := by funext C; simp [f]
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [reindex_fiberwiseSplit (R := R) el es hcomm x]
  have hid := congrArg (fun g ↦ g (reindex R (fun _ ↦ R[ε]) es x))
    (projEpsLinear_comp_fiberwiseSplit (R := R) f hf)
  simpa using hid

/-- **Unified merge-inclusion identity at `B01`**: covers both `hB : B01 → B11` and
`φ01 : B01 → A01`. -/
theorem resolutionEdgeMap_comp_reindex_tangleLoop_symm_inclOne
    (h : D.HasReidemeisterThreeTriangleArcs c) (isDp : Bool)
    {s_loop s_tgt s_base : Fin n → Bool} {c_e : Fin n}
    (hst : ∀ j, j ≠ c_e → s_loop j = s_tgt j) (hc : s_loop c_e ≠ s_tgt c_e)
    (h_edge : #((r3Code D c isDp).circlesAt s_loop c_e) = 2 ∨
      #((r3Code D c isDp).circlesAt s_tgt c_e) = 2)
    (hout_lb : ∀ i, i ∉ Set.range c → s_loop i = s_base i)
    (hout_bt : ∀ i, i ∉ Set.range c → s_base i = s_tgt i)
    (hsm : r3LocalSm D c isDp s_loop = r3LoopSm)
    (hlf_b : r3LoopFree isDp (r3LocalSm D c isDp s_base) = true)
    (hlf_t : r3LoopFree isDp (r3LocalSm D c isDp s_tgt) = true)
    (hm_lb : ∀ p, r3PortMatch isDp r3LoopSm p =
      r3PortMatch isDp (r3LocalSm D c isDp s_base) p)
    (hm_bt : ∀ p, r3PortMatch isDp (r3LocalSm D c isDp s_base) p =
      r3PortMatch isDp (r3LocalSm D c isDp s_tgt) p)
    (R : Type*) [CommRing R] :
    ((r3Code D c isDp).resolutionEdgeMap hst hc h_edge R).comp
      ((reindex R (fun _ ↦ R[ε])
          (tangleLoopResolvedCircleEquiv D c h isDp s_loop s_base
            hout_lb hsm hlf_b hm_lb).symm).toLinearMap.comp
        (inclOneLinear R ((r3Code D c isDp).ResolvedCircle s_base))) =
    (reindex R (fun _ ↦ R[ε])
      (tangleResolvedCircleEquiv D c h isDp isDp s_base s_tgt
        hout_bt hlf_b hlf_t hm_bt)).toLinearMap := by
  let el := tangleLoopResolvedCircleEquiv D c h isDp s_loop s_base hout_lb hsm hlf_b hm_lb
  let et := tangleResolvedCircleEquiv D c h isDp isDp s_base s_tgt hout_bt hlf_b hlf_t hm_bt
  have hcard_l : Fintype.card ((r3Code D c isDp).ResolvedCircle s_loop) =
      Fintype.card ((r3Code D c isDp).ResolvedCircle s_base) + 1 := by
    simpa [Fintype.card_sum] using Fintype.card_congr el
  have hcard_t : Fintype.card ((r3Code D c isDp).ResolvedCircle s_base) =
      Fintype.card ((r3Code D c isDp).ResolvedCircle s_tgt) := Fintype.card_congr et
  have hmerge : #((r3Code D c isDp).circlesAt s_loop c_e) = 2 := by
    rcases (r3Code D c isDp).card_resolvedCircle_of_saddle hst hc h_edge with ⟨hs, _⟩ | ⟨_, h2⟩
    · exact hs
    · omega
  rw [(r3Code D c isDp).resolutionEdgeMap_eq_resolutionMergeMap hst hc h_edge R hmerge,
    resolutionMergeMap_def]
  let sadd := (r3Code D c isDp).saddleResolvedCircleMap hst
    ((r3Code D c isDp).card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hmerge)
  let f : (r3Code D c isDp).ResolvedCircle s_base ⊕ Unit →
      (r3Code D c isDp).ResolvedCircle s_base := et.symm ∘ sadd ∘ el.symm
  have hf : ∀ C, f (.inl C) = C := by
    intro C
    rcases loopFree_resolvedCircle_cases D c h isDp s_base hlf_b C with
      ⟨u, rfl⟩ | ⟨i, hi, k, rfl⟩ | ⟨p, rfl⟩
    · simp only [f, Function.comp_apply, Equiv.symm_apply_eq]
      simp [sadd, el, et, tangleLoopResolvedCircleEquiv_symm_inl_inr,
        saddleResolvedCircleMap_inr, tangleResolvedCircleEquiv_inr]
    · simp only [f, sadd, el, et, Function.comp_apply, Equiv.symm_apply_eq]
      rw [tangleLoopResolvedCircleEquiv_symm_inl_inl_outside D c h isDp _ _ _ _ _ _ hi,
        saddleResolvedCircleMap_inl, saddleCircleMap_mk,
        tangleResolvedCircleEquiv_inl_outside D c h isDp isDp _ _ _ _ _ _ hi]
    · simp only [f, Function.comp_apply, Equiv.symm_apply_eq]
      simp [sadd, el, et, tangleLoopResolvedCircleEquiv_symm_inl_inl_extHalf,
        saddleResolvedCircleMap_inl, saddleCircleMap_mk,
        tangleResolvedCircleEquiv_inl_extHalf]
  have hcomm : et.symm ∘ sadd = f ∘ el := by funext C; simp [f]
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply]
  have hre := reindex_fiberwiseMul el et.symm hcomm
    ((reindex R (fun _ ↦ R[ε]) el.symm) (inclOneLinear R _ x))
  rw [← reindex_symm (e := el), LinearEquiv.apply_symm_apply] at hre
  have hid := congrArg (fun g ↦ g x) (fiberwiseMul_comp_inclOneLinear (R := R) f hf)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply] at hid
  rw [hid] at hre
  have hre' := congrArg (reindex R (fun _ ↦ R[ε]) et) hre
  rw [← reindex_symm (e := et), LinearEquiv.apply_symm_apply, reindex_symm (e := el)] at hre'
  exact hre'

end R3LoopCorner

end PaperLib.KhovanovReidemeister

end
