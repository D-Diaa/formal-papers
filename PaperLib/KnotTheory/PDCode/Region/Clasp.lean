module

public import PaperLib.KnotTheory.PDCode.Region.Basic

import TauCeti.GroupTheory.Perm.Splice
import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Planar Regions and Oriented Corner Actions under Reidemeister II Clasps

Explicit face bijections and oriented corner-face equations for Reidemeister II clasp insertions
(`insertClasp` in both same-face and distinct-face regimes, and `insertCircleClasp`) on
`TauCeti.PDCode` and `TauCeti.OrientedPDCode`.

## Main declarations

* `TauCeti.PDCode.insertClaspBigon`, `TauCeti.PDCode.sameCycle_facePerm_insertClasp_inl`,
  `TauCeti.PDCode.face_insertClasp_new_slots`, `TauCeti.PDCode.insertClaspBigon_ne_face_old`,
  `TauCeti.PDCode.insertClaspSameFaceEquiv`, `TauCeti.PDCode.insertClaspSameFace_old_split`,
  `TauCeti.PDCode.face_insertClasp_eq_of_face_ne`, `TauCeti.PDCode.insertClaspMergeFaceEquiv`,
  `TauCeti.PDCode.face_ne_of_not_mem_orbit`, `TauCeti.PDCode.insertCircleClaspFaceEquiv`.
* `TauCeti.OrientedPDCode.insertClaspSameFaceEquiv`,
  `TauCeti.OrientedPDCode.insertClaspMergeFaceEquiv`,
  `TauCeti.OrientedPDCode.cornerSlot_insertClasp_castSucc_castSucc`,
  `TauCeti.OrientedPDCode.cornerFace_insertClasp_sameFace_castSucc_castSucc_of_ne`,
  `TauCeti.OrientedPDCode.cornerFace_insertClasp_sameFace_castSucc_castSucc_split`,
  `TauCeti.OrientedPDCode.cornerFace_insertClasp_merge_castSucc_castSucc`,
  `TauCeti.OrientedPDCode.corners_insertClasp_new`,
  `TauCeti.OrientedPDCode.cornerFace_insertClasp_eq_of_face_ne`,
  `TauCeti.OrientedPDCode.insertCircleClaspFaceEquiv`,
  `TauCeti.OrientedPDCode.cornerFace_insertCircleClasp_castSucc_castSucc`,
  `TauCeti.OrientedPDCode.cornerFace_insertCircleClasp_new_eq`.
-/
public section

namespace TauCeti

open Equiv Equiv.Perm

namespace PDCode

variable {n m : ℕ}

private def claspHalfEquiv (n : ℕ) : (Fin (4 * n) ⊕ Fin 4) ⊕ Fin 4 ≃ Fin (4 * (n + 2)) :=
  (Equiv.sumCongr (halfEdgeSuccEquiv n) (Equiv.refl (Fin 4))).trans (halfEdgeSuccEquiv (n + 1))

@[simp] private theorem claspHalfEquiv_inl_inl (x : Fin (4 * n)) :
    claspHalfEquiv n (.inl (.inl x)) =
      halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl x))) := rfl

@[simp] private theorem claspHalfEquiv_inl_inr (s : Fin 4) :
    claspHalfEquiv n (.inl (.inr s)) =
      halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inr s))) := rfl

@[simp] private theorem claspHalfEquiv_inr (s : Fin 4) :
    claspHalfEquiv n (.inr s) = halfEdgeSuccEquiv (n + 1) (.inr s) := rfl

private theorem crossingRotation_clasp_of_halfEdge {D : PDCode n} {D' : PDCode (n + 2)}
    (h0 : ∀ i s,
      D'.crossing i.castSucc.castSucc s = claspHalfEquiv n (.inl (.inl (D.crossing i s))))
    (h1 : ∀ s, D'.crossing (Fin.last n).castSucc s = claspHalfEquiv n (.inl (.inr s)))
    (h2 : ∀ s, D'.crossing (Fin.last (n + 1)) s = claspHalfEquiv n (.inr s))
    (z : (Fin (4 * n) ⊕ Fin 4) ⊕ Fin 4) :
    D'.crossingRotation (claspHalfEquiv n z) = claspHalfEquiv n
      (Perm.sumCongr (Perm.sumCongr D.crossingRotation (finRotate 4)) (finRotate 4) z) := by
  have hcrD (E : PDCode (n + 2)) (i : Fin (n + 2)) (s : Fin 4) :
      E.crossingRotation (E.crossing i s) = E.crossing i (s + 1) := by simp [crossing_apply]
  rcases z with (x | s) | s
  · obtain ⟨y, rfl⟩ := D.halfEdge.surjective x
    obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective y
    have hcr := hcrD D' i.castSucc.castSucc s; rw [h0, h0] at hcr
    rw [← crossing_apply, hcr, ← D.crossingRotation_crossing i s]; simp [crossing_apply]
  · have hcr := hcrD D' (Fin.last n).castSucc s; rw [h1, h1] at hcr; simpa [finRotate_apply]
  · have hcr := hcrD D' (Fin.last (n + 1)) s; rw [h2, h2] at hcr; simpa [finRotate_apply]

private theorem sameCycle_mul_swap_of_fixed_pair {α : Type*} [DecidableEq α] {τ : Perm α}
    {a b x y : α} (ha : τ a = a) (hb : τ b = b) (hxa : x ≠ a) (hxb : x ≠ b) :
    (τ * swap a b).SameCycle x y ↔ τ.SameCycle x y := by
  rw [Equiv.mul_swap_eq_swap_mul, ha, hb]
  exact ⟨fun h ↦ h.sameCycle_or_of_swap_mul.elim id fun ⟨hx, _⟩ ↦
    hx.elim (fun h' ↦ absurd (h'.eq_of_right ha) hxa) (fun h' ↦ absurd (h'.eq_of_right hb) hxb),
    fun h ↦ (SameCycle.symm ⟨1, by simp [Perm.mul_apply, hb]⟩).swap_mul_of_sameCycle h⟩

private theorem face_ne_of_two_cycle {α : Type*} [Finite α] {σ : Perm α} {a c z : α}
    (hac : σ a = c) (hca : σ c = a) (hza : z ≠ a) (hzc : z ≠ c) : ¬ σ.SameCycle a z := by
  intro h; obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  have hmem : ∀ m : ℕ, (σ ^ m) a = a ∨ (σ ^ m) a = c := by
    intro m; induction m with
    | zero => exact Or.inl rfl
    | succ m ih => rw [pow_succ', Perm.mul_apply]; rcases ih with hm | hm <;> simp [hm, hac, hca]
  exact (hmem k).elim (fun h' ↦ hza (hk ▸ h')) (fun h' ↦ hzc (hk ▸ h'))

private theorem option_option_inj {α β : Type*} {f : Option (Option α) → β}
    (h01 : f none ≠ f (some none)) (h02 : ∀ c, f none ≠ f (some (some c)))
    (h12 : ∀ c, f (some none) ≠ f (some (some c)))
    (h22 : ∀ c₁ c₂, f (some (some c₁)) = f (some (some c₂)) → c₁ = c₂) : Function.Injective f := by
  rintro (_ | (_ | c₁)) (_ | (_ | c₂)) h
  all_goals first
    | rfl | exact absurd h h01 | exact absurd h.symm h01
    | exact absurd h (h02 _) | exact absurd h.symm (h02 _)
    | exact absurd h (h12 _) | exact absurd h.symm (h12 _)
    | exact congrArg (some ∘ some) (h22 _ _ h)

private def insertClaspLocalPerm (D : PDCode n) (p q : Fin (4 * n)) :
    Perm ((Fin (4 * n) ⊕ Fin 4) ⊕ Fin 4) :=
  Perm.sumCongr (Perm.sumCongr (Equiv.swap (D.edgePair.val p) q * D.facePerm) 1) 1 *
    swap (.inl (.inl (D.crossingRotation.symm p))) (.inl (.inr 0)) *
    swap (.inl (.inl (D.crossingRotation.symm (D.edgePair.val p)))) (.inl (.inr 3)) *
    swap (.inl (.inl (D.crossingRotation.symm (D.edgePair.val p)))) (.inr 3) *
    swap (.inl (.inl (D.crossingRotation.symm q))) (.inr 1) *
    swap (.inl (.inl (D.crossingRotation.symm q))) (.inl (.inr 1)) *
    swap (.inl (.inl (D.crossingRotation.symm (D.edgePair.val q)))) (.inr 2) *
    swap (.inl (.inr 2)) (.inr 0)

section InsertClasp

variable (D : PDCode n) (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p)

private theorem insertClasp_crossing_c1 (s : Fin 4) :
    (D.insertClasp p q b hqp hqe).crossing (Fin.last n).castSucc s =
      claspHalfEquiv n (.inl (.inr s)) := by
  simp [crossing_apply, crossingSlotEquiv_succ_castSucc, crossingSlotEquiv_succ_last]

private theorem insertClasp_crossing_c2 (s : Fin 4) :
    (D.insertClasp p q b hqp hqe).crossing (Fin.last (n + 1)) s = claspHalfEquiv n (.inr s) := by
  simp [crossing_apply, crossingSlotEquiv_succ_last]

private theorem facePerm_insertClasp_eq :
    (D.insertClasp p q b hqp hqe).facePerm =
      (claspHalfEquiv n).permCongr (insertClaspLocalPerm D p q) := by
  have heq_p : D.edgePair.val q ≠ p := fun h ↦ hqe (by rw [← h, D.edgePair.apply_apply])
  have heq_ep : D.edgePair.val q ≠ D.edgePair.val p := D.edgePair.val.injective.ne hqp
  have hrot := crossingRotation_clasp_of_halfEdge (D := D) (D' := D.insertClasp p q b hqp hqe)
    (fun i s ↦ by simp [crossing_apply, crossingSlotEquiv_succ_castSucc])
    (insertClasp_crossing_c1 D p q b hqp hqe) (insertClasp_crossing_c2 D p q b hqp hqe)
  have hne {u v : Fin (4 * n)} (h : u ≠ v) :
      D.crossingRotation.symm u ≠ D.crossingRotation.symm v :=
    D.crossingRotation.symm.injective.ne h
  refine Perm.ext fun x ↦ ?_; obtain ⟨z, rfl⟩ := (claspHalfEquiv n).surjective x
  rw [facePerm_apply, hrot, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rcases z with (x | s) | s
  · simp only [Perm.sumCongr_apply, Sum.map_inl, claspHalfEquiv_inl_inl]
    by_cases hx1 : D.crossingRotation x = p
    · obtain rfl := D.crossingRotation.eq_symm_apply.mpr hx1
      rw [D.crossingRotation.apply_symm_apply, D.insertClasp_edgePair_inl_inl_self,
        ← claspHalfEquiv_inl_inr]; exact congrArg (claspHalfEquiv n) (by
        simp [insertClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne,
          hne (D.edgePair.apply_ne p).symm, hne hqp.symm, hne heq_p.symm])
    by_cases hx2 : D.crossingRotation x = D.edgePair.val p
    · obtain rfl := D.crossingRotation.eq_symm_apply.mpr hx2
      rw [D.crossingRotation.apply_symm_apply, D.insertClasp_edgePair_inl_inl_apply_self,
        ← claspHalfEquiv_inr]; exact congrArg (claspHalfEquiv n) (by
        simp [insertClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne,
          hne hqe.symm, hne heq_ep.symm])
    by_cases hx3 : D.crossingRotation x = q
    · obtain rfl := D.crossingRotation.eq_symm_apply.mpr hx3
      rw [D.crossingRotation.apply_symm_apply, D.insertClasp_edgePair_inl_inl_right,
        ← claspHalfEquiv_inl_inr]; exact congrArg (claspHalfEquiv n) (by
        simp [insertClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne,
          hne (D.edgePair.apply_ne q).symm])
    by_cases hx4 : D.crossingRotation x = D.edgePair.val q
    · obtain rfl := D.crossingRotation.eq_symm_apply.mpr hx4
      rw [D.crossingRotation.apply_symm_apply, D.insertClasp_edgePair_inl_inl_apply_right,
        ← claspHalfEquiv_inr]
      exact congrArg (claspHalfEquiv n) (by
        simp [insertClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne])
    have hx' {u : Fin (4 * n)} (h : D.crossingRotation x ≠ u) : x ≠ D.crossingRotation.symm u :=
      fun h' ↦ h (by simp [h'])
    have hfx2 : D.edgePair.val (D.crossingRotation x) ≠ q :=
      fun h' ↦ hx4 (by rw [← h', D.edgePair.apply_apply])
    rw [D.insertClasp_edgePair_inl_inl_of_ne p q b hqp hqe hx1 hx2 hx3 hx4,
      ← claspHalfEquiv_inl_inl]
    exact congrArg (claspHalfEquiv n) (by
      simp [insertClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne, hx' hx1, hx' hx2, hx' hx3,
        hx' hx4, D.edgePair.val.injective.ne hx1, hfx2, facePerm_apply])
  · obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> decide
    all_goals
      simp only [Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr, finRotate_apply, Fin.reduceAdd,
        claspHalfEquiv_inl_inr, D.insertClasp_edgePair_inl_inr_one,
        D.insertClasp_edgePair_inl_inr_two, D.insertClasp_edgePair_inl_inr_three,
        D.insertClasp_edgePair_inl_inr_zero]
      simp only [← claspHalfEquiv_inl_inl, ← claspHalfEquiv_inr]
      exact congrArg (claspHalfEquiv n) (by
        simp [insertClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne, facePerm_apply,
          D.edgePair.apply_apply, (D.edgePair.apply_ne p).symm, hqp.symm,
          hne (D.edgePair.apply_ne p)])
  · obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> decide
    all_goals
      simp only [Perm.sumCongr_apply, Sum.map_inr, finRotate_apply, Fin.reduceAdd,
        claspHalfEquiv_inr, D.insertClasp_edgePair_inr_one, D.insertClasp_edgePair_inr_two,
        D.insertClasp_edgePair_inr_three, D.insertClasp_edgePair_inr_zero]
      simp only [← claspHalfEquiv_inl_inl, ← claspHalfEquiv_inl_inr]
      exact congrArg (claspHalfEquiv n) (by
        simp [insertClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne, facePerm_apply,
          D.edgePair.apply_apply, heq_ep, hne hqp, hne hqe, hne heq_p, hne heq_ep,
          hne (D.edgePair.apply_ne q)])

private theorem insertClasp_facePerm_clasp (z w : (Fin (4 * n) ⊕ Fin 4) ⊕ Fin 4)
    (hw : insertClaspLocalPerm D p q z = w) :
    (D.insertClasp p q b hqp hqe).facePerm (claspHalfEquiv n z) = claspHalfEquiv n w := by
  rw [facePerm_insertClasp_eq, Equiv.permCongr_apply, Equiv.symm_apply_apply, hw]

/-- The bigon face `{(last n, 2), (last (n+1), 0)}` of `D.insertClasp p q b hqp hqe`. -/
def insertClaspBigon : (D.insertClasp p q b hqp hqe).Face :=
  (D.insertClasp p q b hqp hqe).face
    ((D.insertClasp p q b hqp hqe).crossing (Fin.last n).castSucc 2)

/-- Old half-edges stay in the same face cycle across `insertClasp` iff they lie in the same cycle
of `swap (D.edgePair.val p) q * D.facePerm`. -/
theorem sameCycle_facePerm_insertClasp_inl (x y : Fin (4 * n)) :
    (D.insertClasp p q b hqp hqe).facePerm.SameCycle
        (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl x))))
        (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl y)))) ↔
      (Equiv.swap (D.edgePair.val p) q * D.facePerm).SameCycle x y := by
  rw [← claspHalfEquiv_inl_inl, ← claspHalfEquiv_inl_inl, facePerm_insertClasp_eq,
    insertClaspLocalPerm, sameCycle_permCongr,
    sameCycle_mul_swap_of_fixed_pair (by simp [Perm.mul_apply, swap_apply_of_ne_of_ne])
      (by simp [Perm.mul_apply, swap_apply_of_ne_of_ne]) (by simp) (by simp)]
  iterate 5 rw [sameCycle_peel_swap (by simp [Perm.mul_apply, swap_apply_of_ne_of_ne])
    (by simp) (by simp)]
  rw [sameCycle_peel_swap (by simp) (by simp) (by simp),
    Perm.sameCycle_sumCongr_inl, Perm.sameCycle_sumCongr_inl]

/-- Faces of all eight new slots of `D.insertClasp p q b hqp hqe`. -/
theorem face_insertClasp_new_slots :
    let D' := D.insertClasp p q b hqp hqe
    let emb : Fin (4 * n) → Fin (4 * (n + 2)) :=
      fun x ↦ halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl x)))
    D'.face (D'.crossing (Fin.last n).castSucc 0) = D'.face (emb q) ∧
    D'.face (D'.crossing (Fin.last n).castSucc 1) = D'.face (emb (D.edgePair.val q)) ∧
    D'.face (D'.crossing (Fin.last n).castSucc 2) = D.insertClaspBigon p q b hqp hqe ∧
    D'.face (D'.crossing (Fin.last n).castSucc 3) = D'.face (emb p) ∧
    D'.face (D'.crossing (Fin.last (n + 1)) 0) = D.insertClaspBigon p q b hqp hqe ∧
    D'.face (D'.crossing (Fin.last (n + 1)) 1) = D'.face (emb (D.edgePair.val q)) ∧
    D'.face (D'.crossing (Fin.last (n + 1)) 2) = D'.face (emb (D.edgePair.val p)) ∧
    D'.face (D'.crossing (Fin.last (n + 1)) 3) = D'.face (emb p) := by
  intro D' emb
  have heq_p : D.edgePair.val q ≠ p := fun h ↦ hqe (by rw [← h, D.edgePair.apply_apply])
  have heq_ep : D.edgePair.val q ≠ D.edgePair.val p := D.edgePair.val.injective.ne hqp
  have hne {u v : Fin (4 * n)} (h : u ≠ v) := D.crossingRotation.symm.injective.ne h
  have hgo (z w : (Fin (4 * n) ⊕ Fin 4) ⊕ Fin 4) (hw : insertClaspLocalPerm D p q z = w) :
      D'.face (claspHalfEquiv n z) = D'.face (claspHalfEquiv n w) := by
    rw [← D'.face_facePerm (claspHalfEquiv n z), insertClasp_facePerm_clasp D p q b hqp hqe z w hw]
  have hf21 := hgo (.inr 1) (.inl (.inl (D.edgePair.val q))) (by
    simp [insertClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne, facePerm_apply, heq_ep,
      hne hqp, hne hqe])
  have hf13 := hgo (.inl (.inr 3)) (.inl (.inl p)) (by
    simp [insertClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne, facePerm_apply,
      D.edgePair.apply_apply, (D.edgePair.apply_ne p).symm, hqp.symm, hne (D.edgePair.apply_ne p)])
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try rw [insertClasp_crossing_c1]
  all_goals try rw [insertClasp_crossing_c2]
  · exact hgo (.inl (.inr 0)) (.inl (.inl q))
      (by simp [insertClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne, facePerm_apply])
  · exact (hgo (.inl (.inr 1)) (.inr 1)
      (by simp [insertClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne])).trans hf21
  · exact hf13
  · rw [insertClaspBigon, insertClasp_crossing_c1]; exact hgo (.inr 0) (.inl (.inr 2))
      (by simp [insertClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne])
  · exact hf21
  · exact hgo (.inr 2) (.inl (.inl (D.edgePair.val p))) (by
      simp [insertClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne, facePerm_apply,
        D.edgePair.apply_apply, hne heq_p, hne heq_ep, hne (D.edgePair.apply_ne q)])
  · exact (hgo (.inr 3) (.inl (.inr 3))
      (by simp [insertClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne])).trans hf13

/-- The clasp bigon face is distinct from the face of every transported old half-edge. -/
theorem insertClaspBigon_ne_face_old (x : Fin (4 * n)) :
    D.insertClaspBigon p q b hqp hqe ≠
      (D.insertClasp p q b hqp hqe).face
        (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl x)))) := by
  intro heq
  rw [insertClaspBigon, insertClasp_crossing_c1, ← claspHalfEquiv_inl_inl, face_eq_face_iff] at heq
  exact face_ne_of_two_cycle
    (insertClasp_facePerm_clasp D p q b hqp hqe (.inl (.inr 2)) (.inr 0)
      (by simp [insertClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne]))
    (insertClasp_facePerm_clasp D p q b hqp hqe (.inr 0) (.inl (.inr 2))
      (by simp [insertClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne]))
    (fun h ↦ by cases (claspHalfEquiv n).injective h)
    (fun h ↦ by cases (claspHalfEquiv n).injective h) heq

private theorem insertClasp_surj_of_old {D : PDCode n} {p q : Fin (4 * n)} {b : Bool}
    {hqp : q ≠ p} {hqe : q ≠ D.edgePair.val p} {α : Type*}
    {f : α → (D.insertClasp p q b hqp hqe).Face}
    (hbig : ∃ u, f u = D.insertClaspBigon p q b hqp hqe)
    (hold : ∀ x : Fin (4 * n), ∃ u, f u = (D.insertClasp p q b hqp hqe).face
      (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl x))))) :
    Function.Surjective f := by
  have hsl := D.face_insertClasp_new_slots p q b hqp hqe
  intro c; obtain ⟨y, rfl⟩ := (D.insertClasp p q b hqp hqe).face_surjective c
  obtain ⟨(x | s) | s, rfl⟩ := (claspHalfEquiv n).surjective y
  · exact hold x
  · rw [← insertClasp_crossing_c1 D p q b hqp hqe s]
    obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> decide
    all_goals first
      | exact hsl.1 ▸ hold q | exact hsl.2.1 ▸ hold (D.edgePair.val q)
      | exact hsl.2.2.1 ▸ hbig | exact hsl.2.2.2.1 ▸ hold p
  · rw [← insertClasp_crossing_c2 D p q b hqp hqe s]
    obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> decide
    all_goals first
      | exact hsl.2.2.2.2.1 ▸ hbig | exact hsl.2.2.2.2.2.1 ▸ hold (D.edgePair.val q)
      | exact hsl.2.2.2.2.2.2.1 ▸ hold (D.edgePair.val p) | exact hsl.2.2.2.2.2.2.2 ▸ hold p

section SameFace

variable (hface : D.face (D.edgePair.val p) = D.face q)

private noncomputable def insertClaspSameFaceMap :
    Option (Option D.Face) → (D.insertClasp p q b hqp hqe).Face
  | none => D.insertClaspBigon p q b hqp hqe
  | some none =>
      (D.insertClasp p q b hqp hqe).face (claspHalfEquiv n (.inl (.inl (D.edgePair.val p))))
  | some (some c) => faceLift D (fun x ↦
      if D.facePerm.SameCycle x q then
        (D.insertClasp p q b hqp hqe).face (claspHalfEquiv n (.inl (.inl q)))
      else (D.insertClasp p q b hqp hqe).face (claspHalfEquiv n (.inl (.inl x))))
      (fun x y hxy ↦ by
        have hsc : D.facePerm.SameCycle (D.edgePair.val p) q := (D.face_eq_face_iff).mp hface
        by_cases hx : D.facePerm.SameCycle x q
        · simp [hx, hxy.symm.trans hx]
        · have hy : ¬ D.facePerm.SameCycle y q := fun hy ↦ hx (hxy.trans hy)
          simp only [hx, hy, ↓reduceIte, claspHalfEquiv_inl_inl]
          rw [face_eq_face_iff, sameCycle_facePerm_insertClasp_inl]
          have hsw : (Equiv.swap (D.edgePair.val p) q *
              (Equiv.swap (D.edgePair.val p) q * D.facePerm)).SameCycle x y := by simpa using hxy
          exact hsw.sameCycle_or_of_swap_mul.elim id fun ⟨hx', _⟩ ↦ absurd (hx'.elim
            (fun h1 ↦ (h1.sameCycle_or_of_swap_mul.elim id fun ⟨u, _⟩ ↦
              u.elim id fun v ↦ v.trans hsc.symm).trans hsc)
            (fun h1 ↦ h1.sameCycle_or_of_swap_mul.elim id fun ⟨u, _⟩ ↦
              u.elim (fun v ↦ v.trans hsc) id)) hx) c

private theorem insertClaspSameFaceMap_bijective :
    Function.Bijective (insertClaspSameFaceMap D p q b hqp hqe hface) := by
  let D' := D.insertClasp p q b hqp hqe
  let emb (x : Fin (4 * n)) := claspHalfEquiv n (.inl (.inl x))
  let τ : Perm (Fin (4 * n)) := Equiv.swap (D.edgePair.val p) q * D.facePerm
  have hsc : D.facePerm.SameCycle (D.edgePair.val p) q := (D.face_eq_face_iff).mp hface
  have hnot_sc : ¬ τ.SameCycle (D.edgePair.val p) q :=
    not_sameCycle_swap_mul_of_ne_of_sameCycle hqe.symm hsc
  have hsame (x y : Fin (4 * n)) : D'.face (emb x) = D'.face (emb y) ↔ τ.SameCycle x y :=
    (D'.face_eq_face_iff).trans (sameCycle_facePerm_insertClasp_inl D p q b hqp hqe x y)
  have hτ_imp (x y : Fin (4 * n)) (hxy : τ.SameCycle x y) : D.facePerm.SameCycle x y :=
    hxy.sameCycle_or_of_swap_mul.elim id fun ⟨hx, hy⟩ ↦
      (hx.elim id (fun h ↦ h.trans hsc.symm)).trans (hy.elim id (fun h ↦ h.trans hsc.symm)).symm
  have hto (x : Fin (4 * n)) :
      insertClaspSameFaceMap D p q b hqp hqe hface (some (some (D.face x))) =
        if D.facePerm.SameCycle x q then D'.face (emb q) else D'.face (emb x) :=
    faceLift_face D _ _ x
  refine ⟨option_option_inj (D.insertClaspBigon_ne_face_old p q b hqp hqe _)
    (fun c ↦ by obtain ⟨x, rfl⟩ := D.face_surjective c; rw [hto]
                split_ifs <;> exact D.insertClaspBigon_ne_face_old p q b hqp hqe _)
    (fun c ↦ by obtain ⟨x, rfl⟩ := D.face_surjective c; rw [hto]; split_ifs with hx
                · exact fun h ↦ hnot_sc ((hsame _ _).mp h)
                · exact fun h ↦ hx ((hτ_imp _ _ ((hsame _ _).mp h.symm)).trans hsc))
    (fun c₁ c₂ huv ↦ ?_), insertClasp_surj_of_old ⟨none, rfl⟩ fun x ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := D.face_surjective c₁; obtain ⟨y, rfl⟩ := D.face_surjective c₂
    rw [hto, hto] at huv
    by_cases hx : D.facePerm.SameCycle x q <;> by_cases hy : D.facePerm.SameCycle y q <;>
      simp only [hx, hy, ↓reduceIte] at huv
    · exact (D.face_eq_face_iff).mpr (hx.trans hy.symm)
    · exact absurd (hτ_imp _ _ ((hsame _ _).mp huv.symm)) hy
    · exact absurd (hτ_imp _ _ ((hsame _ _).mp huv)) hx
    · exact (D.face_eq_face_iff).mpr (hτ_imp _ _ ((hsame _ _).mp huv))
  · by_cases hx : D.facePerm.SameCycle x q
    · have hsw : (Equiv.swap (D.edgePair.val p) q * τ).SameCycle x q := by simpa [τ] using hx
      have hq_hit (hq : τ.SameCycle x q) :
          ∃ u, insertClaspSameFaceMap D p q b hqp hqe hface u = D'.face (emb x) :=
        ⟨some (some (D.face q)), by
          rw [hto]; simp only [SameCycle.refl, ↓reduceIte]; exact ((hsame x q).mpr hq).symm⟩
      exact hsw.sameCycle_or_of_swap_mul.elim hq_hit fun ⟨hx', _⟩ ↦
        hx'.elim (fun hep ↦ ⟨some none, ((hsame x _).mpr hep).symm⟩) hq_hit
    · exact ⟨some (some (D.face x)), by rw [hto]; simp only [hx, ↓reduceIte]; rfl⟩

/-- Same-face clasp insertion splits `D.face q` into `face' q` and `face' (e p)` and adds the bigon
`w`, fixing all other faces: `Option (Option D.Face) ≃ (D.insertClasp p q b hqp hqe).Face`. -/
noncomputable def insertClaspSameFaceEquiv :
    Option (Option D.Face) ≃ (D.insertClasp p q b hqp hqe).Face :=
  Equiv.ofBijective _ (insertClaspSameFaceMap_bijective D p q b hqp hqe hface)

@[simp] theorem insertClaspSameFaceEquiv_none :
    D.insertClaspSameFaceEquiv p q b hqp hqe hface none = D.insertClaspBigon p q b hqp hqe := (rfl)

@[simp] theorem insertClaspSameFaceEquiv_some_none :
    D.insertClaspSameFaceEquiv p q b hqp hqe hface (some none) =
      (D.insertClasp p q b hqp hqe).face
        (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl (D.edgePair.val p))))) := (rfl)

@[simp] theorem insertClaspSameFaceEquiv_some_some_self :
    D.insertClaspSameFaceEquiv p q b hqp hqe hface (some (some (D.face q))) =
      (D.insertClasp p q b hqp hqe).face
        (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl q)))) := by
  simp [insertClaspSameFaceEquiv, insertClaspSameFaceMap, SameCycle.refl]

@[simp] theorem insertClaspSameFaceEquiv_some_some_of_ne {x : Fin (4 * n)}
    (hx : D.face x ≠ D.face q) :
    D.insertClaspSameFaceEquiv p q b hqp hqe hface (some (some (D.face x))) =
      (D.insertClasp p q b hqp hqe).face
        (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl x)))) := by
  have hnot : ¬ D.facePerm.SameCycle x q := fun h ↦ hx ((D.face_eq_face_iff).mpr h)
  simp [insertClaspSameFaceEquiv, insertClaspSameFaceMap, hnot]

/-- In same-face clasp insertion, every old half-edge on `D.face q` lands on
`some (some (D.face q))` or `some none`. -/
theorem insertClaspSameFace_old_split {x : Fin (4 * n)} (hx : D.face x = D.face q) :
    (D.insertClasp p q b hqp hqe).face
        (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl x)))) =
        D.insertClaspSameFaceEquiv p q b hqp hqe hface (some (some (D.face q))) ∨
      (D.insertClasp p q b hqp hqe).face
        (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl x)))) =
        D.insertClaspSameFaceEquiv p q b hqp hqe hface (some none) := by
  have hsw : (Equiv.swap (D.edgePair.val p) q *
      (Equiv.swap (D.edgePair.val p) q * D.facePerm)).SameCycle x q := by
    simpa using (D.face_eq_face_iff).mp hx
  have hsame (y : Fin (4 * n)) :
      (D.insertClasp p q b hqp hqe).face (claspHalfEquiv n (.inl (.inl x))) =
        (D.insertClasp p q b hqp hqe).face (claspHalfEquiv n (.inl (.inl y))) ↔
      (Equiv.swap (D.edgePair.val p) q * D.facePerm).SameCycle x y :=
    ((D.insertClasp p q b hqp hqe).face_eq_face_iff).trans
      (sameCycle_facePerm_insertClasp_inl D p q b hqp hqe x y)
  rw [insertClaspSameFaceEquiv_some_some_self, insertClaspSameFaceEquiv_some_none]
  exact hsw.sameCycle_or_of_swap_mul.elim (fun h ↦ Or.inl ((hsame q).mpr h))
    fun ⟨hx', _⟩ ↦ hx'.elim (fun hep ↦ Or.inr ((hsame _).mpr hep))
      (fun h ↦ Or.inl ((hsame q).mpr h))

end SameFace

section MergeFace
variable (hface : D.face (D.edgePair.val p) ≠ D.face q)

/-- When `D.face (D.edgePair.val p) ≠ D.face q`, clasp insertion merges those two faces. -/
theorem face_insertClasp_eq_of_face_ne (hface : D.face (D.edgePair.val p) ≠ D.face q) :
    (D.insertClasp p q b hqp hqe).face
        (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl (D.edgePair.val p))))) =
      (D.insertClasp p q b hqp hqe).face
        (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl q)))) := by
  rw [face_eq_face_iff, sameCycle_facePerm_insertClasp_inl]
  exact sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
    (D.facePerm.injective.mem_periodicPts q) (fun h ↦ hface ((D.face_eq_face_iff).mpr h))

private theorem insertClaspMergeMap_bijective :
    Function.Bijective (faceLift D
      (fun x ↦ if D.facePerm.SameCycle x (D.edgePair.val p) then D.insertClaspBigon p q b hqp hqe
        else (D.insertClasp p q b hqp hqe).face (claspHalfEquiv n (.inl (.inl x))))
      (fun x y hxy ↦ by
        have hmerge :
            (Equiv.swap (D.edgePair.val p) q * D.facePerm).SameCycle (D.edgePair.val p) q :=
          sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
            (D.facePerm.injective.mem_periodicPts q) (fun h ↦ hface ((D.face_eq_face_iff).mpr h))
        by_cases hx : D.facePerm.SameCycle x (D.edgePair.val p)
        · simp [hx, hxy.symm.trans hx]
        · have hy : ¬ D.facePerm.SameCycle y (D.edgePair.val p) := fun hy ↦ hx (hxy.trans hy)
          simp only [hx, hy, ↓reduceIte, claspHalfEquiv_inl_inl]
          rw [face_eq_face_iff, sameCycle_facePerm_insertClasp_inl]
          exact hmerge.swap_mul_of_sameCycle hxy)) := by
  let D' := D.insertClasp p q b hqp hqe
  let τ : Perm (Fin (4 * n)) := Equiv.swap (D.edgePair.val p) q * D.facePerm
  have hnot_sc : ¬ D.facePerm.SameCycle (D.edgePair.val p) q :=
    fun h ↦ hface ((D.face_eq_face_iff).mpr h)
  have hmerge : τ.SameCycle (D.edgePair.val p) q :=
    sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
      (D.facePerm.injective.mem_periodicPts q) hnot_sc
  have hsame (x y : Fin (4 * n)) :
      D'.face (claspHalfEquiv n (.inl (.inl x))) = D'.face (claspHalfEquiv n (.inl (.inl y))) ↔
        τ.SameCycle x y :=
    (D'.face_eq_face_iff).trans (sameCycle_facePerm_insertClasp_inl D p q b hqp hqe x y)
  refine ⟨?_, insertClasp_surj_of_old
    ⟨D.face (D.edgePair.val p), by simp [SameCycle.refl]⟩ fun x ↦ ?_⟩
  · intro c₁ c₂ heq
    obtain ⟨x, rfl⟩ := D.face_surjective c₁; obtain ⟨y, rfl⟩ := D.face_surjective c₂
    rw [faceLift_face, faceLift_face] at heq
    by_cases hx : D.facePerm.SameCycle x (D.edgePair.val p) <;>
      by_cases hy : D.facePerm.SameCycle y (D.edgePair.val p) <;>
      simp only [hx, hy, ↓reduceIte] at heq
    · exact (D.face_eq_face_iff).mpr (hx.trans hy.symm)
    · exact absurd heq (D.insertClaspBigon_ne_face_old p q b hqp hqe y)
    · exact absurd heq.symm (D.insertClaspBigon_ne_face_old p q b hqp hqe x)
    · exact (D.face_eq_face_iff).mpr (((hsame x y).mp heq).sameCycle_or_of_swap_mul.elim id
        fun ⟨hx', hy'⟩ ↦ (hx'.resolve_left hx).trans (hy'.resolve_left hy).symm)
  · by_cases hx : D.facePerm.SameCycle x (D.edgePair.val p)
    · refine ⟨D.face q, ?_⟩
      rw [faceLift_face]; simp only [show ¬ D.facePerm.SameCycle q (D.edgePair.val p) from
        fun h ↦ hnot_sc h.symm, ↓reduceIte]
      exact ((hsame x q).mpr ((hmerge.swap_mul_of_sameCycle hx).trans hmerge)).symm
    · exact ⟨D.face x, by rw [faceLift_face]; simp only [hx, ↓reduceIte]; rfl⟩

/-- Explicit face bijection `D.Face ≃ (D.insertClasp p q b hqp hqe).Face` when
`D.face (D.edgePair.val p) ≠ D.face q`. -/
noncomputable def insertClaspMergeFaceEquiv : D.Face ≃ (D.insertClasp p q b hqp hqe).Face :=
  Equiv.ofBijective _ (insertClaspMergeMap_bijective D p q b hqp hqe hface)

@[simp] theorem insertClaspMergeFaceEquiv_edgePair :
    D.insertClaspMergeFaceEquiv p q b hqp hqe hface (D.face (D.edgePair.val p)) =
      D.insertClaspBigon p q b hqp hqe := by
  change faceLift D _ _ (D.face (D.edgePair.val p)) = _; rw [faceLift_face]; simp [SameCycle.refl]

@[simp] theorem insertClaspMergeFaceEquiv_face_of_ne {x : Fin (4 * n)}
    (hx : D.face x ≠ D.face (D.edgePair.val p)) :
    D.insertClaspMergeFaceEquiv p q b hqp hqe hface (D.face x) =
      (D.insertClasp p q b hqp hqe).face
        (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl x)))) := by
  have hnot : ¬ D.facePerm.SameCycle x (D.edgePair.val p) := fun h ↦ hx ((D.face_eq_face_iff).mpr h)
  change faceLift D _ _ (D.face x) = _; rw [faceLift_face]; simp [hnot]
end MergeFace
end InsertClasp

/-- Half-edges in distinct monodromy components necessarily lie on distinct faces. -/
theorem face_ne_of_not_mem_orbit (D : PDCode n) {p q : Fin (4 * n)}
    (h : q ∉ MulAction.orbit D.toPermutationTriple.monodromyGroup p) :
    D.face (D.edgePair.val p) ≠ D.face q :=
  fun hface ↦ h (D.mem_orbit_of_face_edgePair_eq_face hface)

private def insertCircleClaspLocalPerm (D : PDCode n) (p : Fin (4 * n)) :
    Perm ((Fin (4 * n) ⊕ Fin 4) ⊕ Fin 4) :=
  Perm.sumCongr (Perm.sumCongr D.facePerm 1) 1 *
    swap (.inl (.inl (D.crossingRotation.symm p))) (.inr 2) *
    swap (.inl (.inl (D.crossingRotation.symm p))) (.inl (.inr 0)) *
    swap (.inl (.inl (D.crossingRotation.symm (D.edgePair.val p)))) (.inl (.inr 3)) *
    swap (.inl (.inl (D.crossingRotation.symm (D.edgePair.val p)))) (.inr 3) *
    swap (.inl (.inr 1)) (.inr 1) * swap (.inl (.inr 2)) (.inr 0)

section InsertCircleClasp
variable (D : PDCode n) (p : Fin (4 * n)) (b : Bool)

private theorem facePerm_insertCircleClasp_eq :
    (D.insertCircleClasp p b).facePerm =
      (claspHalfEquiv n).permCongr (insertCircleClaspLocalPerm D p) := by
  have hrot := crossingRotation_clasp_of_halfEdge (D := D) (D' := D.insertCircleClasp p b)
    (fun i s ↦ by simp [crossing_apply, crossingSlotEquiv_succ_castSucc])
    (fun s ↦ by simp [crossing_apply, crossingSlotEquiv_succ_castSucc, crossingSlotEquiv_succ_last])
    (fun s ↦ by simp [crossing_apply, crossingSlotEquiv_succ_last])
  have hne : D.crossingRotation.symm p ≠ D.crossingRotation.symm (D.edgePair.val p) :=
    D.crossingRotation.symm.injective.ne (D.edgePair.apply_ne p).symm
  refine Perm.ext fun x ↦ ?_; obtain ⟨z, rfl⟩ := (claspHalfEquiv n).surjective x
  rw [facePerm_apply, hrot, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rcases z with (x | s) | s
  · simp only [Perm.sumCongr_apply, Sum.map_inl, claspHalfEquiv_inl_inl]
    by_cases hx1 : D.crossingRotation x = p
    · obtain rfl := D.crossingRotation.eq_symm_apply.mpr hx1
      rw [D.crossingRotation.apply_symm_apply, D.insertCircleClasp_edgePair_old_self,
        ← claspHalfEquiv_inl_inr]; exact congrArg (claspHalfEquiv n) (by
        simp [insertCircleClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne, hne])
    by_cases hx2 : D.crossingRotation x = D.edgePair.val p
    · obtain rfl := D.crossingRotation.eq_symm_apply.mpr hx2
      rw [D.crossingRotation.apply_symm_apply, D.insertCircleClasp_edgePair_old_partner,
        ← claspHalfEquiv_inr]; exact congrArg (claspHalfEquiv n) (by
        simp [insertCircleClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne])
    have hx' {u : Fin (4 * n)} (h : D.crossingRotation x ≠ u) : x ≠ D.crossingRotation.symm u :=
      fun h' ↦ h (by simp [h'])
    rw [D.insertCircleClasp_edgePair_old p b hx1 hx2, ← claspHalfEquiv_inl_inl]
    exact congrArg (claspHalfEquiv n) (by
      simp [insertCircleClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne, hx' hx1, hx' hx2,
        facePerm_apply])
  · obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> decide
    all_goals
      simp only [Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr, finRotate_apply, Fin.reduceAdd,
        claspHalfEquiv_inl_inr, D.insertCircleClasp_edgePair_first,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [← claspHalfEquiv_inl_inl, ← claspHalfEquiv_inr]
      exact congrArg (claspHalfEquiv n) (by
        simp [insertCircleClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne, facePerm_apply,
          D.edgePair.apply_apply, hne.symm])
  · obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> decide
    all_goals
      simp only [Perm.sumCongr_apply, Sum.map_inr, finRotate_apply, Fin.reduceAdd,
        claspHalfEquiv_inr, D.insertCircleClasp_edgePair_second,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [← claspHalfEquiv_inl_inl, ← claspHalfEquiv_inl_inr]
      exact congrArg (claspHalfEquiv n) (by
        simp [insertCircleClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne, facePerm_apply])

private theorem insertCircleClasp_facePerm_clasp (z w : (Fin (4 * n) ⊕ Fin 4) ⊕ Fin 4)
    (hw : insertCircleClaspLocalPerm D p z = w) :
    (D.insertCircleClasp p b).facePerm (claspHalfEquiv n z) = claspHalfEquiv n w := by
  rw [facePerm_insertCircleClasp_eq, Equiv.permCongr_apply, Equiv.symm_apply_apply, hw]

private theorem sameCycle_facePerm_insertCircleClasp_inl (x y : Fin (4 * n)) :
    (D.insertCircleClasp p b).facePerm.SameCycle
        (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl x))))
        (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl y)))) ↔
      D.facePerm.SameCycle x y := by
  rw [← claspHalfEquiv_inl_inl, ← claspHalfEquiv_inl_inl, facePerm_insertCircleClasp_eq,
    insertCircleClaspLocalPerm, sameCycle_permCongr]
  iterate 2 rw [sameCycle_mul_swap_of_fixed_pair
    (by simp [Perm.mul_apply, swap_apply_of_ne_of_ne])
    (by simp [Perm.mul_apply, swap_apply_of_ne_of_ne]) (by simp) (by simp)]
  iterate 3 rw [sameCycle_peel_swap (by simp [Perm.mul_apply, swap_apply_of_ne_of_ne])
    (by simp) (by simp)]
  rw [sameCycle_peel_swap (by simp) (by simp) (by simp),
    Perm.sameCycle_sumCongr_inl, Perm.sameCycle_sumCongr_inl]

private noncomputable def insertCircleClaspFaceMap :
    Option (Option D.Face) → (D.insertCircleClasp p b).Face
  | none => (D.insertCircleClasp p b).face
      ((D.insertCircleClasp p b).crossing (Fin.last n).castSucc 2)
  | some none => (D.insertCircleClasp p b).face
      ((D.insertCircleClasp p b).crossing (Fin.last n).castSucc 1)
  | some (some c) => faceLift D
      (fun x ↦ (D.insertCircleClasp p b).face (claspHalfEquiv n (.inl (.inl x))))
      (fun _ _ hxy ↦ ((D.insertCircleClasp p b).face_eq_face_iff).mpr
        ((sameCycle_facePerm_insertCircleClasp_inl D p b _ _).mpr hxy)) c

private theorem insertCircleClaspFaceMap_bijective :
    Function.Bijective (insertCircleClaspFaceMap D p b) := by
  let D' := D.insertCircleClasp p b
  have hc1 (s : Fin 4) :
      D'.crossing (Fin.last n).castSucc s = claspHalfEquiv n (.inl (.inr s)) := by
    simp [D', crossing_apply, crossingSlotEquiv_succ_castSucc, crossingSlotEquiv_succ_last]
  have hfp := insertCircleClasp_facePerm_clasp D p b
  have hgo (z w : (Fin (4 * n) ⊕ Fin 4) ⊕ Fin 4) (hw : insertCircleClaspLocalPerm D p z = w) :
      D'.face (claspHalfEquiv n z) = D'.face (claspHalfEquiv n w) := by
    rw [← D'.face_facePerm (claspHalfEquiv n z), hfp z w hw]
  have hbig1 : D'.facePerm (claspHalfEquiv n (.inl (.inr 2))) = claspHalfEquiv n (.inr 0) :=
    hfp _ _ (by simp [insertCircleClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne])
  have hbig2 : D'.facePerm (claspHalfEquiv n (.inr 0)) = claspHalfEquiv n (.inl (.inr 2)) :=
    hfp _ _ (by simp [insertCircleClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne])
  have hint1 : D'.facePerm (claspHalfEquiv n (.inl (.inr 1))) = claspHalfEquiv n (.inr 1) :=
    hfp _ _ (by simp [insertCircleClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne])
  have hint2 : D'.facePerm (claspHalfEquiv n (.inr 1)) = claspHalfEquiv n (.inl (.inr 1)) :=
    hfp _ _ (by simp [insertCircleClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne])
  have hs2 := hgo (.inr 2) (.inl (.inl (D.edgePair.val p)))
    (by simp [insertCircleClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne, facePerm_apply])
  have hs3' := hgo (.inl (.inr 3)) (.inl (.inl p)) (by
    simp [insertCircleClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne, facePerm_apply,
      D.edgePair.apply_apply, D.crossingRotation.symm.injective.ne (D.edgePair.apply_ne p)])
  have hne_pair {a c z : (Fin (4 * n) ⊕ Fin 4) ⊕ Fin 4}
      (hac : D'.facePerm (claspHalfEquiv n a) = claspHalfEquiv n c)
      (hca : D'.facePerm (claspHalfEquiv n c) = claspHalfEquiv n a)
      (h1 : z ≠ a) (h2 : z ≠ c) : D'.face (claspHalfEquiv n a) ≠ D'.face (claspHalfEquiv n z) := by
    rw [ne_eq, face_eq_face_iff]
    exact face_ne_of_two_cycle hac hca (fun h ↦ h1 ((claspHalfEquiv n).injective h))
      (fun h ↦ h2 ((claspHalfEquiv n).injective h))
  have hto (x : Fin (4 * n)) :
      insertCircleClaspFaceMap D p b (some (some (D.face x))) =
        D'.face (claspHalfEquiv n (.inl (.inl x))) := faceLift_face D _ _ x
  refine ⟨option_option_inj (by
      dsimp only [insertCircleClaspFaceMap]; rw [hc1 2, hc1 1]
      exact hne_pair hbig1 hbig2 (by simp) (by simp))
    (fun c ↦ by obtain ⟨x, rfl⟩ := D.face_surjective c; dsimp only [insertCircleClaspFaceMap]
                rw [hc1 2, faceLift_face]; exact hne_pair hbig1 hbig2 (by simp) (by simp))
    (fun c ↦ by obtain ⟨x, rfl⟩ := D.face_surjective c; dsimp only [insertCircleClaspFaceMap]
                rw [hc1 1, faceLift_face]; exact hne_pair hint1 hint2 (by simp) (by simp))
    (fun c₁ c₂ huv ↦ by
      obtain ⟨x, rfl⟩ := D.face_surjective c₁; obtain ⟨y, rfl⟩ := D.face_surjective c₂
      rw [hto, hto, D'.face_eq_face_iff, claspHalfEquiv_inl_inl, claspHalfEquiv_inl_inl,
        sameCycle_facePerm_insertCircleClasp_inl] at huv
      exact (D.face_eq_face_iff).mpr huv), ?_⟩
  intro c; obtain ⟨y, rfl⟩ := D'.face_surjective c
  obtain ⟨(x | s) | s, rfl⟩ := (claspHalfEquiv n).surjective y
  · exact ⟨some (some (D.face x)), hto x⟩
  · obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> decide
    · exact ⟨some (some (D.face (D.edgePair.val p))), (hto _).trans ((hgo (.inl (.inr 0)) (.inr 2)
        (by simp [insertCircleClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne])).trans
          hs2).symm⟩
    · exact ⟨some none, by dsimp only [insertCircleClaspFaceMap]; rw [hc1 1]⟩
    · exact ⟨none, by dsimp only [insertCircleClaspFaceMap]; rw [hc1 2]⟩
    · exact ⟨some (some (D.face p)), (hto _).trans hs3'.symm⟩
  · obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> decide
    · exact ⟨none, by dsimp only [insertCircleClaspFaceMap]; rw [hc1 2, ← hbig2, D'.face_facePerm]⟩
    · exact ⟨some none, by
        dsimp only [insertCircleClaspFaceMap]; rw [hc1 1, ← hint2, D'.face_facePerm]⟩
    · exact ⟨some (some (D.face (D.edgePair.val p))), (hto _).trans hs2.symm⟩
    · exact ⟨some (some (D.face p)), (hto _).trans ((hgo (.inr 3) (.inl (.inr 3))
        (by simp [insertCircleClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne])).trans
          hs3').symm⟩

/-- Explicit face bijection `Option (Option D.Face) ≃ (D.insertCircleClasp p b).Face`. -/
noncomputable def insertCircleClaspFaceEquiv :
    Option (Option D.Face) ≃ (D.insertCircleClasp p b).Face :=
  Equiv.ofBijective _ (insertCircleClaspFaceMap_bijective D p b)

@[simp] theorem insertCircleClaspFaceEquiv_none :
    D.insertCircleClaspFaceEquiv p b none =
      (D.insertCircleClasp p b).face ((D.insertCircleClasp p b).crossing (Fin.last n).castSucc 2) :=
  (rfl)

@[simp] theorem insertCircleClaspFaceEquiv_some_none :
    D.insertCircleClaspFaceEquiv p b (some none) =
      (D.insertCircleClasp p b).face ((D.insertCircleClasp p b).crossing (Fin.last n).castSucc 1) :=
  (rfl)

@[simp] theorem insertCircleClaspFaceEquiv_some_some_face (x : Fin (4 * n)) :
    D.insertCircleClaspFaceEquiv p b (some (some (D.face x))) =
      (D.insertCircleClasp p b).face
        (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl x)))) := by
  simp [insertCircleClaspFaceEquiv, insertCircleClaspFaceMap]
end InsertCircleClasp
end PDCode

/-! ### Oriented Reidemeister II clasp face bijections and corner equations -/

namespace OrientedPDCode
variable {n : ℕ}

section InsertClasp
variable (D : OrientedPDCode n) (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p)
  (hqe : q ≠ D.edgePair.val p)

private theorem crossing_insertClasp_castSucc_castSucc (i : Fin n) (s : Fin 4) :
    (D.insertClasp p q b hqp hqe).crossing i.castSucc.castSucc s =
      PDCode.halfEdgeSuccEquiv (n + 1)
        (.inl (PDCode.halfEdgeSuccEquiv n (.inl (D.crossing i s)))) := by
  simp [toPDCode_insertClasp, PDCode.crossing_apply, PDCode.crossingSlotEquiv_succ_castSucc]

/-- Old crossings keep their exact corner slots across `insertClasp`. -/
theorem cornerSlot_insertClasp_castSucc_castSucc (i : Fin n) (k : Fin 4) :
    (D.insertClasp p q b hqp hqe).cornerSlot i.castSucc.castSucc k = D.cornerSlot i k := by
  simp [cornerSlot_def, overOutgoingSlot_def, crossingSign_insertClasp_castSucc_castSucc,
    toPDCode_insertClasp, PDCode.crossing_apply, PDCode.crossingSlotEquiv_succ_castSucc]

section SameFace
variable (hface : D.toPDCode.face (D.edgePair.val p) = D.toPDCode.face q)

/-- Same-face clasp face bijection on `OrientedPDCode`: `none ↦` bigon `w`,
`some none ↦ face' (e p)`, `some (some (face q)) ↦ face' q`, fixing all other faces. -/
noncomputable def insertClaspSameFaceEquiv :
    Option (Option D.toPDCode.Face) ≃ (D.insertClasp p q b hqp hqe).toPDCode.Face :=
  (D.toPDCode.insertClaspSameFaceEquiv p q b hqp hqe hface).trans
    (PDCode.faceCast (D.toPDCode_insertClasp p q b hqp hqe).symm)

@[simp] theorem insertClaspSameFaceEquiv_none :
    D.insertClaspSameFaceEquiv p q b hqp hqe hface none =
      (D.insertClasp p q b hqp hqe).toPDCode.face
        ((D.insertClasp p q b hqp hqe).crossing (Fin.last n).castSucc 2) := by
  simp only [insertClaspSameFaceEquiv, Equiv.trans_apply, PDCode.insertClaspSameFaceEquiv_none,
    PDCode.insertClaspBigon, PDCode.faceCast_face, toPDCode_insertClasp]

@[simp] theorem insertClaspSameFaceEquiv_some_none :
    D.insertClaspSameFaceEquiv p q b hqp hqe hface (some none) =
      (D.insertClasp p q b hqp hqe).toPDCode.face (PDCode.halfEdgeSuccEquiv (n + 1)
        (.inl (PDCode.halfEdgeSuccEquiv n (.inl (D.edgePair.val p))))) := by
  simp [insertClaspSameFaceEquiv]

@[simp] theorem insertClaspSameFaceEquiv_some_some_self :
    D.insertClaspSameFaceEquiv p q b hqp hqe hface (some (some (D.toPDCode.face q))) =
      (D.insertClasp p q b hqp hqe).toPDCode.face
        (PDCode.halfEdgeSuccEquiv (n + 1) (.inl (PDCode.halfEdgeSuccEquiv n (.inl q)))) := by
  simp [insertClaspSameFaceEquiv]

@[simp] theorem insertClaspSameFaceEquiv_some_some_of_ne {x : Fin (4 * n)}
    (hx : D.toPDCode.face x ≠ D.toPDCode.face q) :
    D.insertClaspSameFaceEquiv p q b hqp hqe hface (some (some (D.toPDCode.face x))) =
      (D.insertClasp p q b hqp hqe).toPDCode.face
        (PDCode.halfEdgeSuccEquiv (n + 1) (.inl (PDCode.halfEdgeSuccEquiv n (.inl x)))) := by
  simp [insertClaspSameFaceEquiv, hx]

/-- In same-face clasp insertion, any old corner not lying on the split face `D.toPDCode.face q`
transports via `insertClaspSameFaceEquiv ∘ some ∘ some`. -/
theorem cornerFace_insertClasp_sameFace_castSucc_castSucc_of_ne {i : Fin n} {k : Fin 4}
    (hk : D.cornerFace i k ≠ D.toPDCode.face q) :
    (D.insertClasp p q b hqp hqe).cornerFace i.castSucc.castSucc k =
      D.insertClaspSameFaceEquiv p q b hqp hqe hface (some (some (D.cornerFace i k))) := by
  rw [cornerFace_def] at hk
  rw [cornerFace_def, cornerFace_def, cornerSlot_insertClasp_castSucc_castSucc,
    crossing_insertClasp_castSucc_castSucc,
    insertClaspSameFaceEquiv_some_some_of_ne _ _ _ _ _ _ _ hk]

/-- In same-face clasp insertion, every old corner on `D.toPDCode.face q` lands on
`some (some (D.toPDCode.face q))` or `some none`. -/
theorem cornerFace_insertClasp_sameFace_castSucc_castSucc_split {i : Fin n} {k : Fin 4}
    (hk : D.cornerFace i k = D.toPDCode.face q) :
    (D.insertClasp p q b hqp hqe).cornerFace i.castSucc.castSucc k =
        D.insertClaspSameFaceEquiv p q b hqp hqe hface (some (some (D.toPDCode.face q))) ∨
      (D.insertClasp p q b hqp hqe).cornerFace i.castSucc.castSucc k =
        D.insertClaspSameFaceEquiv p q b hqp hqe hface (some none) := by
  rw [cornerFace_def] at hk
  rw [cornerFace_def, cornerSlot_insertClasp_castSucc_castSucc,
    crossing_insertClasp_castSucc_castSucc]
  let c := PDCode.faceCast (D.toPDCode_insertClasp p q b hqp hqe).symm
  exact (D.toPDCode.insertClaspSameFace_old_split p q b hqp hqe hface hk).imp
    (fun h ↦ by simpa [insertClaspSameFaceEquiv, c, toPDCode_insertClasp] using congrArg c h)
    (fun h ↦ by simpa [insertClaspSameFaceEquiv, c, toPDCode_insertClasp] using congrArg c h)
end SameFace

section MergeFace
variable (hface : D.toPDCode.face (D.edgePair.val p) ≠ D.toPDCode.face q)

/-- Distinct-face clasp face bijection
`D.toPDCode.Face ≃ (D.insertClasp p q b hqp hqe).toPDCode.Face`. -/
noncomputable def insertClaspMergeFaceEquiv :
    D.toPDCode.Face ≃ (D.insertClasp p q b hqp hqe).toPDCode.Face :=
  (D.toPDCode.insertClaspMergeFaceEquiv p q b hqp hqe hface).trans
    (PDCode.faceCast (D.toPDCode_insertClasp p q b hqp hqe).symm)

@[simp] theorem insertClaspMergeFaceEquiv_edgePair :
    D.insertClaspMergeFaceEquiv p q b hqp hqe hface (D.toPDCode.face (D.edgePair.val p)) =
      (D.insertClasp p q b hqp hqe).toPDCode.face
        ((D.insertClasp p q b hqp hqe).crossing (Fin.last n).castSucc 2) := by
  simp only [insertClaspMergeFaceEquiv, Equiv.trans_apply,
    PDCode.insertClaspMergeFaceEquiv_edgePair, PDCode.insertClaspBigon, PDCode.faceCast_face,
    toPDCode_insertClasp]

@[simp] theorem insertClaspMergeFaceEquiv_face_of_ne {x : Fin (4 * n)}
    (hx : D.toPDCode.face x ≠ D.toPDCode.face (D.edgePair.val p)) :
    D.insertClaspMergeFaceEquiv p q b hqp hqe hface (D.toPDCode.face x) =
      (D.insertClasp p q b hqp hqe).toPDCode.face
        (PDCode.halfEdgeSuccEquiv (n + 1) (.inl (PDCode.halfEdgeSuccEquiv n (.inl x)))) := by
  simp [insertClaspMergeFaceEquiv, hx]

/-- In distinct-face clasp insertion, every old corner transports via `insertClaspMergeFaceEquiv`,
sending both `D.toPDCode.face (D.edgePair.val p)` and `D.toPDCode.face q` to the merged face. -/
theorem cornerFace_insertClasp_merge_castSucc_castSucc (i : Fin n) (k : Fin 4) :
    (D.insertClasp p q b hqp hqe).cornerFace i.castSucc.castSucc k =
      D.insertClaspMergeFaceEquiv p q b hqp hqe hface
        (if D.cornerFace i k = D.toPDCode.face (D.edgePair.val p) then D.toPDCode.face q
         else D.cornerFace i k) := by
  rw [cornerFace_def, cornerSlot_insertClasp_castSucc_castSucc,
    crossing_insertClasp_castSucc_castSucc]
  by_cases hk : D.cornerFace i k = D.toPDCode.face (D.edgePair.val p)
  · simp only [hk, ↓reduceIte, insertClaspMergeFaceEquiv_face_of_ne _ _ _ _ _ _ _ hface.symm]
    rw [cornerFace_def] at hk
    have hme := congrArg (PDCode.faceCast (D.toPDCode_insertClasp p q b hqp hqe).symm)
      (D.toPDCode.face_insertClasp_eq_of_face_ne p q b hqp hqe hface)
    simp only [PDCode.faceCast_face] at hme
    refine (?_ : _ = (D.insertClasp p q b hqp hqe).toPDCode.face (PDCode.halfEdgeSuccEquiv (n + 1)
      (.inl (PDCode.halfEdgeSuccEquiv n (.inl (D.edgePair.val p)))))).trans hme
    rw [toPDCode_insertClasp, PDCode.face_eq_face_iff, PDCode.sameCycle_facePerm_insertClasp_inl]
    exact (sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
      (D.toPDCode.facePerm.injective.mem_periodicPts q)
      (fun h ↦ hface ((D.toPDCode.face_eq_face_iff).mpr h))).swap_mul_of_sameCycle
      ((D.toPDCode.face_eq_face_iff).mp hk)
  · simp only [hk, ↓reduceIte]; rw [cornerFace_def] at hk ⊢
    rw [insertClaspMergeFaceEquiv_face_of_ne _ _ _ _ _ _ _ hk]
end MergeFace

/-- Exact corner comparison at the two new crossings of `D.insertClasp p q b hqp hqe`. -/
theorem corners_insertClasp_new :
    let D' := D.insertClasp p q b hqp hqe
    let emb : Fin (4 * n) → Fin (4 * (n + 2)) :=
      fun x ↦ PDCode.halfEdgeSuccEquiv (n + 1) (.inl (PDCode.halfEdgeSuccEquiv n (.inl x)))
    let w : D'.toPDCode.Face := D'.toPDCode.face (D'.crossing (Fin.last n).castSucc 2)
    let kDiff : Fin 4 := match D.orientation p, D.orientation q, b with
      | false, false, false => 0 | false, false, true => 2
      | false, true,  _     => 1 | true,  false, _    => 3
      | true,  true,  false => 2 | true,  true,  true => 0
    D'.cornerFace (Fin.last n).castSucc kDiff = D'.toPDCode.face (emb q) ∧
    D'.cornerFace (Fin.last (n + 1)) kDiff = D'.toPDCode.face (emb (D.edgePair.val p)) ∧
    D'.cornerFace (Fin.last n).castSucc (kDiff + 2) = w ∧
    D'.cornerFace (Fin.last (n + 1)) (kDiff + 2) = w ∧
    (∀ k : Fin 4, k ≠ kDiff →
      D'.cornerFace (Fin.last n).castSucc k = D'.cornerFace (Fin.last (n + 1)) k) := by
  intro D' emb w kDiff
  let hcast := PDCode.faceCast (D.toPDCode_insertClasp p q b hqp hqe).symm
  have hsl := D.toPDCode.face_insertClasp_new_slots p q b hqp hqe
  have hs0 : D'.toPDCode.face (D'.crossing (Fin.last n).castSucc 0) = D'.toPDCode.face (emb q) := by
    simpa [D', hcast, toPDCode_insertClasp] using congrArg hcast hsl.1
  have ht0 : D'.toPDCode.face (D'.crossing (Fin.last (n + 1)) 0) = w := by
    simpa [D', w, hcast, PDCode.insertClaspBigon, toPDCode_insertClasp] using
      congrArg hcast hsl.2.2.2.2.1
  have ht2 : D'.toPDCode.face (D'.crossing (Fin.last (n + 1)) 2) =
      D'.toPDCode.face (emb (D.edgePair.val p)) := by
    simpa [D', hcast, toPDCode_insertClasp] using congrArg hcast hsl.2.2.2.2.2.2.1
  have heq1 : D'.toPDCode.face (D'.crossing (Fin.last n).castSucc 1) =
      D'.toPDCode.face (D'.crossing (Fin.last (n + 1)) 1) := by
    simpa [D', hcast, toPDCode_insertClasp] using
      congrArg hcast (hsl.2.1.trans hsl.2.2.2.2.2.1.symm)
  have heq3 : D'.toPDCode.face (D'.crossing (Fin.last n).castSucc 3) =
      D'.toPDCode.face (D'.crossing (Fin.last (n + 1)) 3) := by
    simpa [D', hcast, toPDCode_insertClasp] using
      congrArg hcast (hsl.2.2.2.1.trans hsl.2.2.2.2.2.2.2.symm)
  have hslot1 (k : Fin 4) : D'.cornerSlot (Fin.last n).castSucc k =
      (if b then (if !D.orientation q then 1 else 3) else (if !D.orientation p then 0 else 2)) +
        if (D.orientation p ^^ D.orientation q) = b then k else ![1, 0, 3, 2] k := by
    rw [cornerSlot_def, overOutgoingSlot_def, crossingSign_insertClasp_castSucc_last]
    cases hp : D.orientation p <;> cases hq : D.orientation q <;> cases b <;>
      simp [D', toPDCode_insertClasp, hp, hq]
  have hslot2 (k : Fin 4) : D'.cornerSlot (Fin.last (n + 1)) k =
      (if !b then (if !D.orientation p then 1 else 3) else (if !D.orientation q then 0 else 2)) +
        if (D.orientation p ^^ D.orientation q) = b then ![1, 0, 3, 2] k else k := by
    rw [cornerSlot_def, overOutgoingSlot_def, crossingSign_insertClasp_last,
      crossingSign_insertClasp_castSucc_last]
    cases hp : D.orientation p <;> cases hq : D.orientation q <;> cases b <;>
      simp [D', toPDCode_insertClasp, hp, hq]
  simp only [cornerFace_def, hslot1, hslot2]
  cases hp : D.orientation p <;> cases hq : D.orientation q <;> cases b <;>
    refine ⟨?_, ?_, ?_, ?_, fun k hk ↦ ?_⟩
  all_goals
    simp only [kDiff, hp, hq, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceAdd]
  all_goals first
    | exact hs0 | exact ht2 | exact ht0 | rfl
    | (simp only [kDiff, hp, hq] at hk
       obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> decide
       all_goals
         simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceAdd]
       all_goals first | exact absurd rfl hk | exact heq1 | exact heq3 | exact ht0.symm)

/-- When `D.toPDCode.face (D.edgePair.val p) ≠ D.toPDCode.face q`, the two new crossings of
`D.insertClasp p q b hqp hqe` have identical 4-corner tuples. -/
theorem cornerFace_insertClasp_eq_of_face_ne
    (hface : D.toPDCode.face (D.edgePair.val p) ≠ D.toPDCode.face q) (k : Fin 4) :
    (D.insertClasp p q b hqp hqe).cornerFace (Fin.last n).castSucc k =
      (D.insertClasp p q b hqp hqe).cornerFace (Fin.last (n + 1)) k := by
  let kDiff : Fin 4 := match D.orientation p, D.orientation q, b with
    | false, false, false => 0 | false, false, true => 2
    | false, true,  _     => 1 | true,  false, _    => 3
    | true,  true,  false => 2 | true,  true,  true => 0
  have hnew := corners_insertClasp_new D p q b hqp hqe
  by_cases hk : k = kDiff
  · subst hk
    have hme := congrArg (PDCode.faceCast (D.toPDCode_insertClasp p q b hqp hqe).symm)
      (D.toPDCode.face_insertClasp_eq_of_face_ne p q b hqp hqe hface)
    simp only [PDCode.faceCast_face] at hme
    exact hnew.1.trans (hme.symm.trans hnew.2.1.symm)
  · exact hnew.2.2.2.2 k hk
end InsertClasp

section InsertCircleClasp
variable (D : OrientedPDCode n) (p : Fin (4 * n)) (o b : Bool)

/-- Explicit face bijection
`Option (Option D.toPDCode.Face) ≃ (D.insertCircleClasp p o b).toPDCode.Face`. -/
noncomputable def insertCircleClaspFaceEquiv :
    Option (Option D.toPDCode.Face) ≃ (D.insertCircleClasp p o b).toPDCode.Face :=
  (D.toPDCode.insertCircleClaspFaceEquiv p b).trans
    (PDCode.faceCast (D.toPDCode_insertCircleClasp p o b).symm)

@[simp] theorem insertCircleClaspFaceEquiv_some_some_face (x : Fin (4 * n)) :
    D.insertCircleClaspFaceEquiv p o b (some (some (D.toPDCode.face x))) =
      (D.insertCircleClasp p o b).toPDCode.face
        (PDCode.halfEdgeSuccEquiv (n + 1) (.inl (PDCode.halfEdgeSuccEquiv n (.inl x)))) := by
  simp [insertCircleClaspFaceEquiv]

/-- Old crossings transport every corner face along `insertCircleClaspFaceEquiv ∘ some ∘ some`. -/
theorem cornerFace_insertCircleClasp_castSucc_castSucc (i : Fin n) (k : Fin 4) :
    (D.insertCircleClasp p o b).cornerFace i.castSucc.castSucc k =
      D.insertCircleClaspFaceEquiv p o b (some (some (D.cornerFace i k))) := by
  have hslot : (D.insertCircleClasp p o b).cornerSlot i.castSucc.castSucc k = D.cornerSlot i k := by
    simp [cornerSlot_def, overOutgoingSlot_def, crossingSign_insertCircleClasp_castSucc_castSucc,
      PDCode.crossing_apply, PDCode.crossingSlotEquiv_succ_castSucc]
  rw [cornerFace_def, cornerFace_def, hslot, insertCircleClaspFaceEquiv_some_some_face]
  exact congrArg (D.insertCircleClasp p o b).toPDCode.face
    (by simp [PDCode.crossing_apply, PDCode.crossingSlotEquiv_succ_castSucc])

/-- The two new crossings of `D.insertCircleClasp p o b` have identical 4-corner tuples. -/
theorem cornerFace_insertCircleClasp_new_eq (k : Fin 4) :
    (D.insertCircleClasp p o b).cornerFace (Fin.last n).castSucc k =
      (D.insertCircleClasp p o b).cornerFace (Fin.last (n + 1)) k := by
  let D' := D.insertCircleClasp p o b
  have hc1 (t : Fin 4) : D'.crossing (Fin.last n).castSucc t =
      PDCode.claspHalfEquiv n (.inl (.inr t)) := by
    simp [D', PDCode.crossing_apply, PDCode.crossingSlotEquiv_succ_castSucc,
      PDCode.crossingSlotEquiv_succ_last]
  have hc2 (t : Fin 4) : D'.crossing (Fin.last (n + 1)) t = PDCode.claspHalfEquiv n (.inr t) := by
    simp [D', PDCode.crossing_apply, PDCode.crossingSlotEquiv_succ_last]
  have hf_swap (t : Fin 4) : D'.toPDCode.face (D'.crossing (Fin.last (n + 1)) t) =
      D'.toPDCode.face (D'.crossing (Fin.last n).castSucc ((![2, 1, 0, 3] : Fin 4 → Fin 4) t)) := by
    have hgo (z w : (Fin (4 * n) ⊕ Fin 4) ⊕ Fin 4)
        (hw : PDCode.insertCircleClaspLocalPerm D.toPDCode p z = w) :
        D'.toPDCode.face (PDCode.claspHalfEquiv n z) =
          D'.toPDCode.face (PDCode.claspHalfEquiv n w) := by
      rw [← D'.toPDCode.face_facePerm (PDCode.claspHalfEquiv n z), toPDCode_insertCircleClasp,
        PDCode.insertCircleClasp_facePerm_clasp D.toPDCode p b z w hw]
    rw [hc1, hc2]
    obtain rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by fin_cases t <;> decide
    · exact hgo (.inr 0) (.inl (.inr 2))
        (by simp [PDCode.insertCircleClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne])
    · exact hgo (.inr 1) (.inl (.inr 1))
        (by simp [PDCode.insertCircleClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne])
    · exact (hgo (.inl (.inr 0)) (.inr 2)
        (by simp [PDCode.insertCircleClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne])).symm
    · exact hgo (.inr 3) (.inl (.inr 3))
        (by simp [PDCode.insertCircleClaspLocalPerm, Perm.mul_apply, swap_apply_of_ne_of_ne])
  have hsgn1 : D'.crossingSign (Fin.last n).castSucc =
      if (D.orientation p ^^ o) = b then 1 else -1 := by
    simp [D', crossingSign_def, PDCode.crossing_apply, PDCode.crossingSlotEquiv_succ_castSucc,
      PDCode.crossingSlotEquiv_succ_last]
  have hslot_rel : (![2, 1, 0, 3] : Fin 4 → Fin 4) (D'.cornerSlot (Fin.last (n + 1)) k) =
      D'.cornerSlot (Fin.last n).castSucc k := by
    rw [cornerSlot_def, cornerSlot_def, overOutgoingSlot_def, overOutgoingSlot_def,
      crossingSign_insertCircleClasp_last, hsgn1]
    cases hp : D.orientation p <;> cases o <;> cases b <;> fin_cases k <;>
      simp [D', PDCode.crossing_apply, PDCode.crossingSlotEquiv_succ_castSucc,
        PDCode.crossingSlotEquiv_succ_last, hp]
  rw [cornerFace_def, cornerFace_def, hf_swap, hslot_rel]
end InsertCircleClasp
end OrientedPDCode
end TauCeti
