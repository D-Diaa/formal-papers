module

public import PaperLib.Combinatorics.MatroidHodge.FanSubdiv

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Star Classifications and Gysin Pushforward for 2-Cone Subdivisions

Completes the geometry and Chow-ring decomposition of the 2-cone stellar subdivision
`S' = S.subdiv u v huv_ne huv_cone`:

- Classification of every star of `S'`:
  - `subdivStarNoneIso` / `exists_subdivStarNoneIso`: `S'.star none ≅ B.p1Bundle c`
    over the double star `B = (S.star v).star u'`.
  - `subdivStarSomeUIso` / `subdivStarSomeVIso`: `S'.star (some u) ≅ S.star u` and
    `S'.star (some v) ≅ S.star v`.
  - `subdivStarSomeSubdivIso` / `subdivStarSomeOtherIso`: stars at `some w` (`w ≠ u, v`).
- The purely algebraic Gysin pushforward `subdivPush : B.ChowRing →ₗ[ℝ] S'.ChowRing`,
  its graded piece map `subdivPushPiece`, projection formula `subdivPull_mul_subdivPush`,
  top-degree orthogonality `subdivPull_mul_subdivPush_eq_zero`, self-intersection formula
  `balancedDeg_subdivPush_mul`, and surjectivity `subdiv_piece_decomp`.
-/

@[expose] public section

namespace SimplicialFan

section SubdivGysin
variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### 1. Star Classifications of `S.subdiv u v` -/

/-- The vertex `u` viewed in `S.StarVert v`. -/
def subdivUStarVert (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) : S.StarVert v :=
  ⟨u, huv_ne, by rwa [Finset.pair_comm]⟩

/-- The double star `B = (S.star v).star u'` governing the exceptional divisor of
`S.subdiv u v`. -/
abbrev subdivBase (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) :
    SimplicialFan ((S.star v).StarVert (S.subdivUStarVert u v huv_ne huv_cone)) :=
  (S.star v).star (S.subdivUStarVert u v huv_ne huv_cone)

/-- Embedding of double-star vertices `BVert` into `V`. -/
def subdivBaseVertEmb (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) :
    (S.star v).StarVert (S.subdivUStarVert u v huv_ne huv_cone) ↪ V :=
  ⟨fun w ↦ w.1.1, fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩

@[simp] lemma subdivBaseVertEmb_apply (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones)
    (w : (S.star v).StarVert (S.subdivUStarVert u v huv_ne huv_cone)) :
    S.subdivBaseVertEmb u v huv_ne huv_cone w = w.1.1 := rfl

lemma subdivBase_dim (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) :
    (S.subdivBase u v huv_ne huv_cone).dim = S.dim - 2 := by
  simp [subdivBase, Nat.sub_sub]

lemma subdiv_two_le_dim (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) : 2 ≤ S.dim := by
  have h := S.card_le_dim huv_cone
  rwa [Finset.card_pair huv_ne] at h

lemma mem_subdivBase_cones_iff (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones)
    (σ : Finset ((S.star v).StarVert (S.subdivUStarVert u v huv_ne huv_cone))) :
    σ ∈ (S.subdivBase u v huv_ne huv_cone).cones ↔
      insert u (insert v (σ.map (S.subdivBaseVertEmb u v huv_ne huv_cone))) ∈ S.cones := by
  let u' := S.subdivUStarVert u v huv_ne huv_cone
  rw [mem_star_cones_iff, mem_star_cones_iff]
  have hEq : insert v (S.starLift v (insert u' ((S.star v).starLift u' σ))) =
      insert u (insert v (σ.map (S.subdivBaseVertEmb u v huv_ne huv_cone))) := by
    ext x
    simp only [Finset.mem_insert, mem_starLift_iff, Finset.mem_map, subdivBaseVertEmb_apply]
    constructor
    · rintro (rfl | ⟨z, rfl | ⟨w, hw, rfl⟩, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨w, hw, rfl⟩)
    · rintro (rfl | rfl | ⟨w, hw, rfl⟩)
      · exact Or.inr ⟨u', Or.inl rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨w.1, Or.inr ⟨w, hw, rfl⟩, rfl⟩
  rw [hEq]

lemma mem_subdivBase_linForms_iff (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones)
    (h : (S.star v).StarVert (S.subdivUStarVert u v huv_ne huv_cone) → ℝ) :
    h ∈ (S.subdivBase u v huv_ne huv_cone).linForms ↔
      ∃ g ∈ S.linForms, g u = 0 ∧ g v = 0 ∧ ∀ w, h w = g w.1.1 := by
  let u' := S.subdivUStarVert u v huv_ne huv_cone
  rw [mem_star_linForms_iff]
  constructor
  · rintro ⟨f, hf, hfu', hfh⟩
    rw [mem_star_linForms_iff] at hf
    obtain ⟨g, hg, hgv, hgf⟩ := hf
    refine ⟨g, hg, ?_, hgv, fun w ↦ (hfh w).trans (hgf w.1)⟩
    have hgu : g u = f u' := (hgf u').symm
    rw [hgu, hfu']
  · rintro ⟨g, hg, hgu, hgv, hgh⟩
    refine ⟨fun z : S.StarVert v ↦ g z.1, ?_, hgu, fun w ↦ hgh w⟩
    rw [mem_star_linForms_iff]
    exact ⟨g, hg, hgv, fun _ ↦ rfl⟩

/-- Construct a double-star vertex in `B = (S.star v).star u'` from `{u, v, w} ∈ S.cones`. -/
def subdivBaseVertOfTriple (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) {w : V} (hwu : w ≠ u) (hwv : w ≠ v)
    (h3 : ({u, v, w} : Finset V) ∈ S.cones) :
    (S.star v).StarVert (S.subdivUStarVert u v huv_ne huv_cone) :=
  let u' := S.subdivUStarVert u v huv_ne huv_cone
  let wv : S.StarVert v := ⟨w, hwv, S.down_closed h3 (Finset.subset_insert u _)⟩
  have hpair : ({u', wv} : Finset (S.StarVert v)) ∈ (S.star v).cones := by
    rw [mem_star_cones_iff, S.insert_starLift_pair v]; exact h3
  ⟨wv, fun h ↦ hwu (congrArg Subtype.val h), hpair⟩

private lemma exists_dual_linForms_pair (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) :
    ∃ fu fv : V → ℝ, fu ∈ S.linForms ∧ fv ∈ S.linForms ∧
      fu u = 1 ∧ fu v = 0 ∧ fv u = 0 ∧ fv v = 1 := by
  obtain ⟨fu, hfu_mem, hfu⟩ := S.simplicial huv_cone (fun w ↦ if w = u then 1 else 0)
  obtain ⟨fv, hfv_mem, hfv⟩ := S.simplicial huv_cone (fun w ↦ if w = v then 1 else 0)
  exact ⟨fu, fv, hfu_mem, hfv_mem,
    by simpa using hfu u (Finset.mem_insert_self u _),
    by simpa [huv_ne.symm] using hfu v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)),
    by simpa [huv_ne] using hfv u (Finset.mem_insert_self u _),
    by simpa using hfv v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩

/-- Canonical equivalence between the star vertices at `none` of `S.subdiv u v` and
`BVert ⊕ Bool`, sending `some u ↦ inr false`, `some v ↦ inr true`, and `some w ↦ inl w''`. -/
def subdivStarNoneEquiv (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) :
    (S.subdiv u v huv_ne huv_cone).StarVert none ≃
      (S.star v).StarVert (S.subdivUStarVert u v huv_ne huv_cone) ⊕ Bool := by
  let S' := S.subdiv u v huv_ne huv_cone
  let u' := S.subdivUStarVert u v huv_ne huv_cone
  have hmem_inl : ∀ w : (S.star v).StarVert u',
      some w.1.1 ≠ (none : Option V) ∧
        ({none, some w.1.1} : Finset (Option V)) ∈ S'.cones := by
    intro w
    refine ⟨Option.some_ne_none _, ?_⟩
    rw [mem_subdiv_cones_of_mem_none _ _ _ _ _ (Finset.mem_insert_self none _), oldPart_insert_none]
    have h1 : oldPart ({some w.1.1} : Finset (Option V)) = {w.1.1} := by ext z; simp
    rw [h1]
    have hwu : w.1.1 ≠ u := fun h ↦ w.2.1 (Subtype.ext h)
    refine ⟨fun ⟨hu, _⟩ ↦ hwu (Finset.mem_singleton.mp hu).symm, ?_⟩
    have h2 := w.2.2
    rw [mem_star_cones_iff, S.insert_starLift_pair v] at h2
    exact h2
  have hmem_inr : ∀ b : Bool,
      some (if b then v else u) ≠ (none : Option V) ∧
        ({none, some (if b then v else u)} : Finset (Option V)) ∈ S'.cones := by
    intro b
    refine ⟨Option.some_ne_none _, ?_⟩
    rw [mem_subdiv_cones_of_mem_none _ _ _ _ _ (Finset.mem_insert_self none _), oldPart_insert_none]
    have h1 : oldPart ({some (if b then v else u)} : Finset (Option V)) =
        {if b then v else u} := by ext z; simp
    rw [h1]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton]
      refine ⟨fun ⟨_, h⟩ ↦ huv_ne h.symm, ?_⟩
      have hEq : insert u (insert v ({u} : Finset V)) = {u, v} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hEq]; exact huv_cone
    | true =>
      simp only [↓reduceIte, Finset.mem_singleton]
      refine ⟨fun ⟨h, _⟩ ↦ huv_ne h, ?_⟩
      have hEq : insert u (insert v ({v} : Finset V)) = {u, v} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hEq]; exact huv_cone
  exact
    { toFun := fun x ↦
        match hx : x.1 with
        | none => False.elim (x.2.1 hx)
        | some w =>
          if hwu : w = u then Sum.inr false
          else if hwv : w = v then Sum.inr true
          else
            have h3 : insert u (insert v ({w} : Finset V)) ∈ S.cones := by
              have h2 := x.2.2
              rw [hx, mem_subdiv_cones_of_mem_none _ _ _ _ _ (Finset.mem_insert_self none _),
                oldPart_insert_none] at h2
              have h1 : oldPart ({some w} : Finset (Option V)) = {w} := by ext z; simp
              rw [h1] at h2; exact h2.2
            Sum.inl (S.subdivBaseVertOfTriple u v huv_ne huv_cone hwu hwv h3)
      invFun := fun s ↦
        match s with
        | Sum.inl w => ⟨some w.1.1, hmem_inl w⟩
        | Sum.inr b => ⟨some (if b then v else u), hmem_inr b⟩
      left_inv := fun x ↦ by
        rcases x with ⟨_ | w, hx⟩
        · exact absurd rfl hx.1
        · apply Subtype.ext
          dsimp only
          by_cases hwu : w = u
          · simp [hwu]
          · by_cases hwv : w = v
            · simp [hwv, huv_ne.symm]
            · simp [hwu, hwv]; rfl
      right_inv := fun s ↦ by
        cases s with
        | inl w =>
          have hwu : w.1.1 ≠ u := fun h ↦ w.2.1 (Subtype.ext h)
          have hwv : w.1.1 ≠ v := w.1.2.1
          simp only [hwu, hwv, ↓reduceDIte]
          exact congrArg Sum.inl (Subtype.ext (Subtype.ext rfl))
        | inr b =>
          cases b
          · simp
          · simp [huv_ne.symm] }

@[simp] lemma subdivStarNoneEquiv_symm_inl_val (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones)
    (w : (S.star v).StarVert (S.subdivUStarVert u v huv_ne huv_cone)) :
    ((S.subdivStarNoneEquiv u v huv_ne huv_cone).symm (Sum.inl w)).1 = some w.1.1 := rfl

@[simp] lemma subdivStarNoneEquiv_symm_inr_val (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) (b : Bool) :
    ((S.subdivStarNoneEquiv u v huv_ne huv_cone).symm (Sum.inr b)).1 =
      some (if b then v else u) := rfl

/-- Explicit fan isomorphism between `(S.subdiv u v).star none` and a `ℙ¹`-bundle over
`B = (S.star v).star u'`, constructed from linear forms `fu, fv ∈ S.linForms` dual to `{u, v}`. -/
def subdivStarNoneIso (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones)
    (fu fv : V → ℝ) (hfu_mem : fu ∈ S.linForms) (hfv_mem : fv ∈ S.linForms)
    (hfu_u : fu u = 1) (hfu_v : fu v = 0) (hfv_u : fv u = 0) (hfv_v : fv v = 1) :
    FanIso ((S.subdiv u v huv_ne huv_cone).star none)
      ((S.subdivBase u v huv_ne huv_cone).p1Bundle
        (fun w ↦ fv w.1.1 - fu w.1.1)) := by
  let S' := S.subdiv u v huv_ne huv_cone
  let B := S.subdivBase u v huv_ne huv_cone
  let c : (S.star v).StarVert (S.subdivUStarVert u v huv_ne huv_cone) → ℝ :=
    fun w ↦ fv w.1.1 - fu w.1.1
  let eqv := S.subdivStarNoneEquiv u v huv_ne huv_cone
  have hdim := S.subdiv_two_le_dim u v huv_ne huv_cone
  exact
    { toEquiv := eqv
      dim_eq := by simp; omega
      cones_iff := fun σ ↦ by
        rw [mem_star_cones_iff,
          mem_subdiv_cones_of_mem_none _ _ _ _ _ (Finset.mem_insert_self none _),
          oldPart_insert_none, mem_p1Bundle_cones_iff, mem_subdivBase_cones_iff]
        have hu_iff : u ∈ oldPart (S'.starLift none σ) ↔
            false ∈ rightPart (σ.map eqv.toEmbedding) := by
          simp only [mem_oldPart, mem_starLift_iff, mem_rightPart, Finset.mem_map,
            Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨x, hxσ, hxEq⟩
            refine ⟨x, hxσ, ?_⟩
            have h1 : eqv.symm (Sum.inr false) = x := Subtype.ext hxEq.symm
            rw [← h1, eqv.apply_symm_apply]
          · rintro ⟨x, hxσ, hxEq⟩
            refine ⟨x, hxσ, ?_⟩
            have h1 := congrArg eqv.symm hxEq
            rw [eqv.symm_apply_apply] at h1
            exact congrArg Subtype.val h1
        have hv_iff : v ∈ oldPart (S'.starLift none σ) ↔
            true ∈ rightPart (σ.map eqv.toEmbedding) := by
          simp only [mem_oldPart, mem_starLift_iff, mem_rightPart, Finset.mem_map,
            Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨x, hxσ, hxEq⟩
            refine ⟨x, hxσ, ?_⟩
            have h1 : eqv.symm (Sum.inr true) = x := Subtype.ext hxEq.symm
            rw [← h1, eqv.apply_symm_apply]
          · rintro ⟨x, hxσ, hxEq⟩
            refine ⟨x, hxσ, ?_⟩
            have h1 := congrArg eqv.symm hxEq
            rw [eqv.symm_apply_apply] at h1
            exact congrArg Subtype.val h1
        have hright_iff : ¬(u ∈ oldPart (S'.starLift none σ) ∧
              v ∈ oldPart (S'.starLift none σ)) ↔
            rightPart (σ.map eqv.toEmbedding) ∈ projLineFan.cones := by
          rw [hu_iff, hv_iff, mem_projLineFan_cones_iff]
          constructor
          · intro h
            by_cases hf : false ∈ rightPart (σ.map eqv.toEmbedding)
            · have ht : true ∉ rightPart (σ.map eqv.toEmbedding) := fun ht ↦ h ⟨hf, ht⟩
              refine Or.inr (Or.inl ?_)
              ext b; cases b
              · simp only [Finset.mem_singleton, iff_true]; exact hf
              · simp only [Finset.mem_singleton, Bool.true_eq_false, iff_false]; exact ht
            · by_cases ht : true ∈ rightPart (σ.map eqv.toEmbedding)
              · refine Or.inr (Or.inr ?_)
                ext b; cases b
                · simp only [Finset.mem_singleton, Bool.false_eq_true, iff_false]; exact hf
                · simp only [Finset.mem_singleton, iff_true]; exact ht
              · refine Or.inl ?_
                ext b; cases b
                · simp only [Finset.notMem_empty, iff_false]; exact hf
                · simp only [Finset.notMem_empty, iff_false]; exact ht
          · rintro (h | h | h) ⟨hf, ht⟩ <;> rw [h] at hf ht <;> simp at hf ht
        have hins_eq : insert u (insert v (oldPart (S'.starLift none σ))) =
            insert u (insert v ((leftPart (σ.map eqv.toEmbedding)).map
              (S.subdivBaseVertEmb u v huv_ne huv_cone))) := by
          ext z
          simp only [Finset.mem_insert, mem_oldPart, mem_starLift_iff, Finset.mem_map,
            mem_leftPart, Equiv.coe_toEmbedding, subdivBaseVertEmb_apply]
          constructor
          · rintro (rfl | rfl | ⟨x, hxσ, hxEq⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · by_cases hzu : z = u
              · exact Or.inl hzu
              · by_cases hzv : z = v
                · exact Or.inr (Or.inl hzv)
                · cases hxs : eqv x with
                  | inl w =>
                    have h1 : x = eqv.symm (Sum.inl w) := (eqv.symm_apply_apply x).symm.trans
                      (congrArg eqv.symm hxs)
                    have h2 : some w.1.1 = some z := (congrArg Subtype.val h1).symm.trans hxEq
                    exact Or.inr (Or.inr ⟨w, ⟨x, hxσ, hxs⟩, Option.some.inj h2⟩)
                  | inr b =>
                    have h1 : x = eqv.symm (Sum.inr b) := (eqv.symm_apply_apply x).symm.trans
                      (congrArg eqv.symm hxs)
                    have h2 : some (if b then v else u) = some z :=
                      (congrArg Subtype.val h1).symm.trans hxEq
                    cases b
                    · exact absurd (Option.some.inj h2).symm hzu
                    · exact absurd (Option.some.inj h2).symm hzv
          · rintro (rfl | rfl | ⟨w, ⟨x, hxσ, hxw⟩, rfl⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · refine Or.inr (Or.inr ⟨x, hxσ, ?_⟩)
              have h1 := congrArg eqv.symm hxw
              rw [eqv.symm_apply_apply] at h1
              exact congrArg Subtype.val h1
        rw [hright_iff, hins_eq, and_comm]
      linForms_iff := fun f' ↦ by
        refine Iff.symm ?_
        rw [mem_star_linForms_iff, mem_p1Bundle_linForms_iff, mem_subdivBase_linForms_iff]
        constructor
        · rintro ⟨f, hf, hfn, hff'⟩
          rw [mem_subdiv_linForms_iff] at hf
          have hfu' : f' (Sum.inr false) = f (some u) := by
            have h1 := hff' (eqv.symm (Sum.inr false))
            rw [Function.comp_apply, eqv.apply_symm_apply] at h1; exact h1
          have hfv' : f' (Sum.inr true) = f (some v) := by
            have h1 := hff' (eqv.symm (Sum.inr true))
            rw [Function.comp_apply, eqv.apply_symm_apply] at h1; exact h1
          have hfl' : ∀ w, f' (Sum.inl w) = f (some w.1.1) := fun w ↦ by
            have h1 := hff' (eqv.symm (Sum.inl w))
            rw [Function.comp_apply, eqv.apply_symm_apply] at h1; exact h1
          refine ⟨by linarith [hf.1, hfn, hfu', hfv'], ?_⟩
          let a : ℝ := f (some v)
          let g : V → ℝ := (f ∘ some) - a • (fv - fu)
          refine ⟨g, S.linForms.sub_mem hf.2 (S.linForms.smul_mem a
              (S.linForms.sub_mem hfv_mem hfu_mem)), ?_, ?_, fun w ↦ ?_⟩
          · simp only [g, a, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
              hfv_u, hfu_u]
            linarith [hf.1, hfn]
          · simp only [g, a, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
              hfv_v, hfu_v]
            ring
          · simp only [g, a, hfl', hfv', Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              Function.comp_apply]
        · rintro ⟨hfr, g, hg_mem, hgu, hgv, hgf'⟩
          let a : ℝ := f' (Sum.inr true)
          let h : V → ℝ := g + a • (fv - fu)
          let f : Option V → ℝ := Option.elim' (h u + h v) h
          refine ⟨f, ?_, ?_, fun x ↦ ?_⟩
          · rw [mem_subdiv_linForms_iff]
            exact ⟨rfl, S.linForms.add_mem hg_mem
              (S.linForms.smul_mem a (S.linForms.sub_mem hfv_mem hfu_mem))⟩
          · simp only [f, h, Option.elim'_none, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
              smul_eq_mul, hgu, hgv, hfv_u, hfu_u, hfv_v, hfu_v]
            ring
          · cases hxs : eqv x with
            | inl w =>
              have h1 : x.1 = some w.1.1 :=
                congrArg Subtype.val ((eqv.symm_apply_apply x).symm.trans (congrArg eqv.symm hxs))
              rw [Function.comp_apply, hxs, h1]
              have hw := hgf' w
              simp only [f, h, a, Option.elim'_some, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
                smul_eq_mul] at hw ⊢
              linarith
            | inr b =>
              have h1 : x.1 = some (if b then v else u) :=
                congrArg Subtype.val ((eqv.symm_apply_apply x).symm.trans (congrArg eqv.symm hxs))
              rw [Function.comp_apply, hxs, h1]
              cases b
              · simp only [f, h, a, Bool.false_eq_true, ↓reduceIte, Option.elim'_some,
                  Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hgu, hfv_u, hfu_u]
                linarith
              · simp only [f, h, a, ↓reduceIte, Option.elim'_some, Pi.add_apply, Pi.smul_apply,
                  Pi.sub_apply, smul_eq_mul, hgv, hfv_v, hfu_v]
                ring }

/-- Existence of a `ℙ¹`-bundle isomorphism for `(S.subdiv u v).star none`. -/
lemma exists_subdivStarNoneIso (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) :
    ∃ c : (S.star v).StarVert (S.subdivUStarVert u v huv_ne huv_cone) → ℝ,
      Nonempty (FanIso ((S.subdiv u v huv_ne huv_cone).star none)
        ((S.subdivBase u v huv_ne huv_cone).p1Bundle c)) := by
  obtain ⟨fu, fv, hfu_mem, hfv_mem, hfu_u, hfu_v, hfv_u, hfv_v⟩ :=
    S.exists_dual_linForms_pair u v huv_ne huv_cone
  exact ⟨fun w ↦ fv w.1.1 - fu w.1.1,
    ⟨S.subdivStarNoneIso u v huv_ne huv_cone fu fv hfu_mem hfv_mem hfu_u hfu_v hfv_u hfv_v⟩⟩

/-- Star of `S.subdiv u v` at `some u` is isomorphic to `S.star u`. -/
def subdivStarSomeUIso (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) :
    FanIso ((S.subdiv u v huv_ne huv_cone).star (some u)) (S.star u) := by
  let S' := S.subdiv u v huv_ne huv_cone
  have hmem_v : none ≠ some u ∧ ({some u, none} : Finset (Option V)) ∈ S'.cones := by
    refine ⟨by simp, ?_⟩
    rw [mem_subdiv_cones_of_mem_none _ _ _ _ _ (by simp)]
    have h1 : oldPart ({some u, none} : Finset (Option V)) = {u} := by ext z; simp
    rw [h1]
    refine ⟨fun ⟨_, hv⟩ ↦ huv_ne (Finset.mem_singleton.mp hv).symm, ?_⟩
    have hEq : insert u (insert v ({u} : Finset V)) = {u, v} := by
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hEq]; exact huv_cone
  have hmem_other : ∀ w : S.StarVert u, w.1 ≠ v →
      some w.1 ≠ some u ∧ ({some u, some w.1} : Finset (Option V)) ∈ S'.cones := by
    intro w hwv
    refine ⟨fun h ↦ w.2.1 (Option.some.inj h), ?_⟩
    rw [mem_subdiv_cones_of_notMem_none _ _ _ _ _ (by simp)]
    have h1 : oldPart ({some u, some w.1} : Finset (Option V)) = {u, w.1} := by ext z; simp
    rw [h1]
    refine ⟨fun ⟨_, hv⟩ ↦ ?_, w.2.2⟩
    rcases Finset.mem_insert.mp hv with h2 | h2
    · exact huv_ne h2.symm
    · exact hwv (Finset.mem_singleton.mp h2).symm
  let eqv : S'.StarVert (some u) ≃ S.StarVert u :=
    { toFun := fun x ↦
        match hx : x.1 with
        | none => ⟨v, huv_ne.symm, huv_cone⟩
        | some w => ⟨w, fun h ↦ x.2.1 (by rw [hx, h]), by
            have h2 := x.2.2
            rw [hx, mem_subdiv_cones_of_notMem_none _ _ _ _ _ (by simp)] at h2
            have h1 : oldPart ({some u, some w} : Finset (Option V)) = {u, w} := by ext z; simp
            rw [h1] at h2; exact h2.2⟩
      invFun := fun w ↦
        if hwv : w.1 = v then ⟨none, hmem_v⟩ else ⟨some w.1, hmem_other w hwv⟩
      left_inv := fun x ↦ by
        rcases x with ⟨_ | w, hx⟩
        · apply Subtype.ext; simp
        · have hwv : w ≠ v := by
            intro h
            have h2 := hx.2
            rw [h, mem_subdiv_cones_iff] at h2
            exact h2.1 ⟨by simp, by simp⟩
          apply Subtype.ext; simp [hwv]
      right_inv := fun w ↦ by
        apply Subtype.ext
        by_cases hwv : w.1 = v
        · have hif : (if hwv' : w.1 = v then (⟨none, hmem_v⟩ : S'.StarVert (some u))
              else ⟨some w.1, hmem_other w hwv'⟩) = ⟨none, hmem_v⟩ := by simp [hwv]
          dsimp only
          rw [hif]
          exact hwv.symm
        · have hif : (if hwv' : w.1 = v then (⟨none, hmem_v⟩ : S'.StarVert (some u))
              else ⟨some w.1, hmem_other w hwv'⟩) = ⟨some w.1, hmem_other w hwv⟩ := by simp [hwv]
          dsimp only
          rw [hif] }
  exact
    { toEquiv := eqv
      dim_eq := rfl
      cones_iff := fun σ ↦ by
        rw [mem_star_cones_iff, mem_star_cones_iff, mem_subdiv_cones_iff]
        have hnone_iff : none ∈ insert (some u) (S'.starLift (some u) σ) ↔
            v ∈ S.starLift u (σ.map eqv.toEmbedding) := by
          simp only [Finset.mem_insert, reduceCtorEq, false_or, mem_starLift_iff,
            Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨x, hxσ, hxEq⟩
            refine ⟨eqv x, ⟨x, hxσ, rfl⟩, ?_⟩
            have h1 : x = eqv.symm ⟨v, huv_ne.symm, huv_cone⟩ :=
              Subtype.ext (by simpa [eqv] using hxEq)
            rw [h1, eqv.apply_symm_apply]
          · rintro ⟨w, ⟨x, hxσ, rfl⟩, hwv⟩
            refine ⟨x, hxσ, ?_⟩
            have h1 : eqv x = ⟨v, huv_ne.symm, huv_cone⟩ := Subtype.ext hwv
            have h2 := congrArg eqv.symm h1
            rw [eqv.symm_apply_apply] at h2
            simpa [eqv] using congrArg Subtype.val h2
        have hold_ne_v : ∀ z : V, z ≠ v →
            (z ∈ oldPart (S'.starLift (some u) σ) ↔
              z ∈ S.starLift u (σ.map eqv.toEmbedding)) := by
          intro z hzv
          simp only [mem_oldPart, mem_starLift_iff, Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨x, hxσ, hxEq⟩
            refine ⟨eqv x, ⟨x, hxσ, rfl⟩, ?_⟩
            rcases x with ⟨_ | y, hx⟩
            · exact absurd hxEq (by simp)
            · have hyz : y = z := Option.some.inj hxEq
              subst hyz; rfl
          · rintro ⟨w, ⟨x, hxσ, rfl⟩, hEq⟩
            refine ⟨x, hxσ, ?_⟩
            rcases x with ⟨_ | y, hx⟩
            · exact absurd (Eq.symm hEq) hzv
            · exact congrArg some hEq
        have hv_not_old : v ∉ oldPart (S'.starLift (some u) σ) := by
          rw [mem_oldPart, mem_starLift_iff]
          rintro ⟨x, _, hxEq⟩
          have h2 := x.2.2
          rw [hxEq, mem_subdiv_cones_iff] at h2
          exact h2.1 ⟨by simp, by simp⟩
        have hno_both : ¬(u ∈ oldPart (insert (some u) (S'.starLift (some u) σ)) ∧
            v ∈ oldPart (insert (some u) (S'.starLift (some u) σ))) := by
          rw [oldPart_insert_some]
          rintro ⟨_, hv⟩
          rcases Finset.mem_insert.mp hv with h1 | h2
          · exact huv_ne h1.symm
          · exact hv_not_old h2
        refine (and_iff_right hno_both).trans ?_
        by_cases hn : none ∈ insert (some u) (S'.starLift (some u) σ)
        · dsimp only [S'] at hn
          simp only [hn, ↓reduceIte]
          have hv_in : v ∈ S.starLift u (σ.map eqv.toEmbedding) := hnone_iff.mp hn
          have hEq : insert u (insert v (oldPart (insert (some u) (S'.starLift (some u) σ)))) =
              insert u (S.starLift u (σ.map eqv.toEmbedding)) := by
            ext z
            rw [oldPart_insert_some]
            simp only [Finset.mem_insert]
            by_cases hzv : z = v
            · subst hzv; simp [hv_in]
            · simp [hzv, hold_ne_v z hzv]
          rw [hEq]
        · dsimp only [S'] at hn
          simp only [hn, ↓reduceIte]
          have hv_out : v ∉ S.starLift u (σ.map eqv.toEmbedding) := fun h ↦ hn (hnone_iff.mpr h)
          have hEq : oldPart (insert (some u) (S'.starLift (some u) σ)) =
              insert u (S.starLift u (σ.map eqv.toEmbedding)) := by
            ext z
            rw [oldPart_insert_some]
            simp only [Finset.mem_insert]
            by_cases hzv : z = v
            · subst hzv; simp [huv_ne.symm, hv_not_old, hv_out]
            · simp [hold_ne_v z hzv]
          rw [hEq]
      linForms_iff := fun g ↦ by
        refine Iff.symm ?_
        rw [mem_star_linForms_iff, mem_star_linForms_iff]
        constructor
        · rintro ⟨f, hf, hfu, hfg⟩
          rw [mem_subdiv_linForms_iff] at hf
          refine ⟨f ∘ some, hf.2, hfu, fun w ↦ ?_⟩
          have h1 := hfg (eqv.symm w)
          rw [Function.comp_apply, eqv.apply_symm_apply] at h1
          by_cases hwv : w.1 = v
          · have hfn : f none = f (some v) := by linarith [hf.1, hfu]
            have hsym : (eqv.symm w).1 = none := by simp [eqv, hwv]
            rw [h1, hsym, hfn, Function.comp_apply, hwv]
          · have hsym : (eqv.symm w).1 = some w.1 := by simp [eqv, hwv]
            rw [h1, hsym]; rfl
        · rintro ⟨h, hh, hhu, hhg⟩
          refine ⟨Option.elim' (h u + h v) h, ?_, hhu, fun x ↦ ?_⟩
          · rw [mem_subdiv_linForms_iff]; exact ⟨rfl, hh⟩
          · rcases x with ⟨_ | w, hx⟩
            · rw [Function.comp_apply]
              change g ⟨v, huv_ne.symm, huv_cone⟩ = h u + h v
              rw [hhu, zero_add]
              exact hhg ⟨v, huv_ne.symm, huv_cone⟩
            · rw [Function.comp_apply]
              exact hhg (eqv ⟨some w, hx⟩) }

/-- Star of `S.subdiv u v` at `some v` is isomorphic to `S.star v`. -/
def subdivStarSomeVIso (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) :
    FanIso ((S.subdiv u v huv_ne huv_cone).star (some v)) (S.star v) :=
  ((subdivSwapIso S u v huv_ne huv_cone).star (some v)).trans
    (subdivStarSomeUIso S v u huv_ne.symm (by rwa [Finset.pair_comm]))

/-- Star of `S.subdiv u v` at `some w` (`w ≠ u, w ≠ v`) when `{u, v, w} ∈ S.cones` is
isomorphic to `(S.star w).subdiv u_w v_w`. -/
def subdivStarSomeSubdivIso (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones)
    (w : V) (hwu : w ≠ u) (hwv : w ≠ v) (huvw : ({u, v, w} : Finset V) ∈ S.cones) :
    FanIso ((S.subdiv u v huv_ne huv_cone).star (some w))
      ((S.star w).subdiv
        ⟨u, hwu.symm, S.down_closed huvw (by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)⟩
        ⟨v, hwv.symm, S.down_closed huvw (by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)⟩
        (fun h ↦ huv_ne (congrArg Subtype.val h))
        (by
          rw [mem_star_cones_iff, S.insert_starLift_pair w]
          dsimp only
          rw [Finset.pair_comm w v]
          exact huvw)) := by
  let S' := S.subdiv u v huv_ne huv_cone
  let uw : S.StarVert w := ⟨u, hwu.symm, S.down_closed huvw (by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)⟩
  let vw : S.StarVert w := ⟨v, hwv.symm, S.down_closed huvw (by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)⟩
  have hmem_none : none ≠ some w ∧ ({some w, none} : Finset (Option V)) ∈ S'.cones := by
    refine ⟨by simp, ?_⟩
    rw [mem_subdiv_cones_of_mem_none _ _ _ _ _ (by simp)]
    have h1 : oldPart ({some w, none} : Finset (Option V)) = {w} := by ext z; simp
    rw [h1]
    exact ⟨fun ⟨hu, _⟩ ↦ hwu (Finset.mem_singleton.mp hu).symm, huvw⟩
  have hmem_some : ∀ z : S.StarVert w,
      some z.1 ≠ some w ∧ ({some w, some z.1} : Finset (Option V)) ∈ S'.cones := by
    intro z
    refine ⟨fun h ↦ z.2.1 (Option.some.inj h), ?_⟩
    rw [mem_subdiv_cones_of_notMem_none _ _ _ _ _ (by simp)]
    have h1 : oldPart ({some w, some z.1} : Finset (Option V)) = {w, z.1} := by ext y; simp
    rw [h1]
    refine ⟨fun ⟨hu, hv⟩ ↦ ?_, z.2.2⟩
    rcases Finset.mem_insert.mp hu with h2 | h2
    · exact hwu h2.symm
    · rcases Finset.mem_insert.mp hv with h3 | h3
      · exact hwv h3.symm
      · exact huv_ne ((Finset.mem_singleton.mp h2).trans (Finset.mem_singleton.mp h3).symm)
  let eqv : S'.StarVert (some w) ≃ Option (S.StarVert w) :=
    { toFun := fun x ↦
        match hx : x.1 with
        | none => none
        | some y => some ⟨y, fun h ↦ x.2.1 (by rw [hx, h]), by
            have h2 := x.2.2
            rw [hx, mem_subdiv_cones_of_notMem_none _ _ _ _ _ (by simp)] at h2
            have h1 : oldPart ({some w, some y} : Finset (Option V)) = {w, y} := by ext z; simp
            rw [h1] at h2; exact h2.2⟩
      invFun := fun o ↦
        match o with
        | none => ⟨none, hmem_none⟩
        | some z => ⟨some z.1, hmem_some z⟩
      left_inv := fun x ↦ by rcases x with ⟨_ | y, hx⟩ <;> rfl
      right_inv := fun o ↦ by rcases o with _ | z <;> rfl }
  exact
    { toEquiv := eqv
      dim_eq := rfl
      cones_iff := fun σ ↦ by
        rw [mem_star_cones_iff, mem_subdiv_cones_iff, mem_subdiv_cones_iff]
        have hn_iff : none ∈ insert (some w) (S'.starLift (some w) σ) ↔
            none ∈ σ.map eqv.toEmbedding := by
          simp only [Finset.mem_insert, reduceCtorEq, false_or, mem_starLift_iff,
            Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨x, hxσ, hxEq⟩
            refine ⟨x, hxσ, ?_⟩
            rcases x with ⟨_ | y, hx⟩
            · rfl
            · exact absurd hxEq (Option.some_ne_none y)
          · rintro ⟨x, hxσ, hxEq⟩
            refine ⟨x, hxσ, ?_⟩
            rcases x with ⟨_ | y, hx⟩
            · rfl
            · exact absurd hxEq (Option.some_ne_none _)
        have hold_eq : oldPart (insert (some w) (S'.starLift (some w) σ)) =
            insert w (S.starLift w (oldPart (σ.map eqv.toEmbedding))) := by
          ext y
          rw [oldPart_insert_some]
          simp only [Finset.mem_insert, mem_oldPart, mem_starLift_iff, Finset.mem_map,
            Equiv.coe_toEmbedding]
          refine or_congr_right ?_
          constructor
          · rintro ⟨x, hxσ, hxEq⟩
            rcases x with ⟨_ | y', hx⟩
            · exact absurd hxEq (by simp)
            · have hy : y' = y := Option.some.inj hxEq
              subst hy
              exact ⟨⟨y', fun h ↦ hx.1 (congrArg some h), by
                have h2 := hx.2
                rw [mem_subdiv_cones_of_notMem_none _ _ _ _ _ (by simp)] at h2
                have h1 : oldPart ({some w, some y'} : Finset (Option V)) = {w, y'} := by
                  ext z; simp
                rw [h1] at h2; exact h2.2⟩, ⟨⟨some y', hx⟩, hxσ, rfl⟩, rfl⟩
          · rintro ⟨z, ⟨x, hxσ, hxz⟩, rfl⟩
            rcases x with ⟨_ | y', hx⟩
            · exact absurd hxz (by simp [eqv])
            · have hy : y' = z.1 := congrArg Subtype.val (Option.some.inj hxz)
              exact ⟨⟨some y', hx⟩, hxσ, congrArg some hy⟩
        have huv_iff : (u ∈ oldPart (insert (some w) (S'.starLift (some w) σ)) ∧
              v ∈ oldPart (insert (some w) (S'.starLift (some w) σ))) ↔
            (uw ∈ oldPart (σ.map eqv.toEmbedding) ∧ vw ∈ oldPart (σ.map eqv.toEmbedding)) := by
          rw [hold_eq]
          simp only [Finset.mem_insert, hwu.symm, hwv.symm, false_or, mem_starLift_iff]
          constructor
          · rintro ⟨⟨z₁, hz₁, h1⟩, ⟨z₂, hz₂, h2⟩⟩
            have hz₁' : z₁ = uw := Subtype.ext h1
            have hz₂' : z₂ = vw := Subtype.ext h2
            exact ⟨hz₁' ▸ hz₁, hz₂' ▸ hz₂⟩
          · rintro ⟨hu', hv'⟩; exact ⟨⟨uw, hu', rfl⟩, ⟨vw, hv', rfl⟩⟩
        rw [huv_iff]
        refine and_congr_right fun _ ↦ ?_
        by_cases hn : none ∈ σ.map eqv.toEmbedding
        · have hn' := hn_iff.mpr hn
          dsimp only [S'] at hn' hold_eq
          simp only [hn', hn, ↓reduceIte, mem_star_cones_iff, hold_eq]
          have hEq : insert u (insert v (insert w
              (S.starLift w (oldPart (σ.map eqv.toEmbedding))))) =
              insert w (S.starLift w
                (insert uw (insert vw (oldPart (σ.map eqv.toEmbedding))))) := by
            ext z; simp only [Finset.mem_insert, mem_starLift_iff]; constructor
            · rintro (rfl | rfl | rfl | ⟨y, hy, rfl⟩)
              · exact Or.inr ⟨uw, Or.inl rfl, rfl⟩
              · exact Or.inr ⟨vw, Or.inr (Or.inl rfl), rfl⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨y, Or.inr (Or.inr hy), rfl⟩
            · rintro (rfl | ⟨y, rfl | rfl | hy, rfl⟩)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inr ⟨y, hy, rfl⟩))
          rw [hEq]
        · have hn' : none ∉ insert (some w) (S'.starLift (some w) σ) := fun h ↦ hn (hn_iff.mp h)
          dsimp only [S'] at hn' hold_eq
          simp only [hn', hn, ↓reduceIte, mem_star_cones_iff, hold_eq]
      linForms_iff := fun f' ↦ by
        refine Iff.symm ?_
        rw [mem_star_linForms_iff, mem_subdiv_linForms_iff, mem_star_linForms_iff]
        constructor
        · rintro ⟨f, hf, hfw, hff'⟩
          rw [mem_subdiv_linForms_iff] at hf
          have hfn : f' none = f none := by
            have h1 := hff' (eqv.symm none)
            rw [Function.comp_apply, eqv.apply_symm_apply] at h1; exact h1
          have hfs : ∀ z : S.StarVert w, f' (some z) = f (some z.1) := fun z ↦ by
            have h1 := hff' (eqv.symm (some z))
            rw [Function.comp_apply, eqv.apply_symm_apply] at h1; exact h1
          refine ⟨by rw [hfn, hfs uw, hfs vw]; exact hf.1,
            f ∘ some, hf.2, hfw, fun z ↦ hfs z⟩
        · rintro ⟨hf'n, g, hg, hgw, hgf'⟩
          refine ⟨Option.elim' (g u + g v) g, ?_, hgw, fun x ↦ ?_⟩
          · rw [mem_subdiv_linForms_iff]; exact ⟨rfl, hg⟩
          · rcases x with ⟨_ | y, hx⟩
            · rw [Function.comp_apply]; change f' none = g u + g v
              rw [hf'n]; exact congrArg₂ (· + ·) (hgf' uw) (hgf' vw)
            · rw [Function.comp_apply]
              exact hgf' ⟨y, fun h ↦ hx.1 (congrArg some h), by
                have h2 := hx.2
                rw [mem_subdiv_cones_of_notMem_none _ _ _ _ _ (by simp)] at h2
                have h1 : oldPart ({some w, some y} : Finset (Option V)) = {w, y} := by ext z; simp
                rw [h1] at h2; exact h2.2⟩ }

/-- Star of `S.subdiv u v` at `some w` (`w ≠ u, w ≠ v`) when `{u, v, w} ∉ S.cones` is
isomorphic to `S.star w`. -/
def subdivStarSomeOtherIso (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones)
    (w : V) (hwu : w ≠ u) (hwv : w ≠ v) (huvw : ({u, v, w} : Finset V) ∉ S.cones) :
    FanIso ((S.subdiv u v huv_ne huv_cone).star (some w)) (S.star w) := by
  let S' := S.subdiv u v huv_ne huv_cone
  have hmem_some : ∀ z : S.StarVert w,
      some z.1 ≠ some w ∧ ({some w, some z.1} : Finset (Option V)) ∈ S'.cones := by
    intro z
    refine ⟨fun h ↦ z.2.1 (Option.some.inj h), ?_⟩
    rw [mem_subdiv_cones_of_notMem_none _ _ _ _ _ (by simp)]
    have h1 : oldPart ({some w, some z.1} : Finset (Option V)) = {w, z.1} := by ext y; simp
    rw [h1]
    refine ⟨fun ⟨hu, hv⟩ ↦ ?_, z.2.2⟩
    rcases Finset.mem_insert.mp hu with h2 | h2
    · exact hwu h2.symm
    · rcases Finset.mem_insert.mp hv with h3 | h3
      · exact hwv h3.symm
      · exact huv_ne ((Finset.mem_singleton.mp h2).trans (Finset.mem_singleton.mp h3).symm)
  have hne_none : ∀ x : S'.StarVert (some w), x.1 ≠ none := by
    intro x hxn
    have h2 := x.2.2
    rw [hxn, mem_subdiv_cones_of_mem_none _ _ _ _ _ (by simp)] at h2
    have h1 : oldPart ({some w, none} : Finset (Option V)) = {w} := by ext z; simp
    rw [h1] at h2
    exact huvw h2.2
  let eqv : S'.StarVert (some w) ≃ S.StarVert w :=
    { toFun := fun x ↦
        match hx : x.1 with
        | none => False.elim (hne_none x hx)
        | some y => ⟨y, fun h ↦ x.2.1 (by rw [hx, h]), by
            have h2 := x.2.2
            rw [hx, mem_subdiv_cones_of_notMem_none _ _ _ _ _ (by simp)] at h2
            have h1 : oldPart ({some w, some y} : Finset (Option V)) = {w, y} := by ext z; simp
            rw [h1] at h2; exact h2.2⟩
      invFun := fun z ↦ ⟨some z.1, hmem_some z⟩
      left_inv := fun x ↦ by
        rcases x with ⟨_ | y, hx⟩
        · exact False.elim (hne_none ⟨none, hx⟩ rfl)
        · rfl
      right_inv := fun z ↦ rfl }
  exact
    { toEquiv := eqv
      dim_eq := rfl
      cones_iff := fun σ ↦ by
        rw [mem_star_cones_iff, mem_star_cones_iff]
        have hnot_n : none ∉ insert (some w) (S'.starLift (some w) σ) := by
          simp only [Finset.mem_insert, reduceCtorEq, false_or, mem_starLift_iff,
            not_exists, not_and]
          intro x _; exact hne_none x
        rw [mem_subdiv_cones_of_notMem_none _ _ _ _ _ hnot_n]
        have hold_eq : oldPart (insert (some w) (S'.starLift (some w) σ)) =
            insert w (S.starLift w (σ.map eqv.toEmbedding)) := by
          ext y
          rw [oldPart_insert_some]
          simp only [Finset.mem_insert, mem_oldPart, mem_starLift_iff, Finset.mem_map,
            Equiv.coe_toEmbedding]
          refine or_congr_right ?_
          constructor
          · rintro ⟨x, hxσ, hxEq⟩
            rcases x with ⟨_ | y', hx⟩
            · exact absurd hxEq (by simp)
            · have hy : y' = y := Option.some.inj hxEq
              subst hy
              exact ⟨eqv ⟨some y', hx⟩, ⟨⟨some y', hx⟩, hxσ, rfl⟩, rfl⟩
          · rintro ⟨z, ⟨x, hxσ, rfl⟩, rfl⟩
            rcases x with ⟨_ | y', hx⟩
            · exact False.elim (hne_none ⟨none, hx⟩ rfl)
            · exact ⟨⟨some y', hx⟩, hxσ, rfl⟩
        rw [hold_eq]
        refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
        rintro ⟨hu, hv⟩
        exact huvw (S.down_closed h fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hu
          · rcases Finset.mem_insert.mp hz' with rfl | hz''
            · exact hv
            · rw [Finset.mem_singleton.mp hz'']; exact Finset.mem_insert_self w _)
      linForms_iff := fun g ↦ by
        refine Iff.symm ?_
        rw [mem_star_linForms_iff, mem_star_linForms_iff]
        constructor
        · rintro ⟨f, hf, hfw, hfg⟩
          rw [mem_subdiv_linForms_iff] at hf
          refine ⟨f ∘ some, hf.2, hfw, fun z ↦ ?_⟩
          have h1 := hfg (eqv.symm z)
          rw [Function.comp_apply, eqv.apply_symm_apply] at h1
          exact h1
        · rintro ⟨h, hh, hhw, hhg⟩
          refine ⟨Option.elim' (h u + h v) h, ?_, hhw, fun x ↦ ?_⟩
          · rw [mem_subdiv_linForms_iff]; exact ⟨rfl, hh⟩
          · rcases x with ⟨_ | y, hx⟩
            · exact False.elim (hne_none ⟨none, hx⟩ rfl)
            · rw [Function.comp_apply]
              exact hhg (eqv ⟨some y, hx⟩) }

/-! ### 2. Purely Algebraic Gysin Pushforward `subdivPush` -/

/-- Pullback algebra homomorphism `S.ChowRing →ₐ[ℝ] B.ChowRing` to the double star
`B = (S.star v).star u'`. -/
noncomputable def subdivBasePull (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) :
    S.ChowRing →ₐ[ℝ] (S.subdivBase u v huv_ne huv_cone).ChowRing :=
  ((S.star v).starPull (S.subdivUStarVert u v huv_ne huv_cone)).comp (S.starPull v)

lemma subdivBasePull_mem_piece (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) {k : ℕ} {x : S.ChowRing} (hx : x ∈ S.piece k) :
    S.subdivBasePull u v huv_ne huv_cone x ∈ (S.subdivBase u v huv_ne huv_cone).piece k :=
  (S.star v).starPull_mem_piece _ (S.starPull_mem_piece v hx)

lemma subdivBasePull_rayClass_of_mem (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones)
    (w : (S.star v).StarVert (S.subdivUStarVert u v huv_ne huv_cone)) :
    S.subdivBasePull u v huv_ne huv_cone (S.rayClass w.1.1) =
      (S.subdivBase u v huv_ne huv_cone).rayClass w := by
  simp only [subdivBasePull, AlgHom.comp_apply, S.starPull_rayClass_of_mem v w.1,
    (S.star v).starPull_rayClass_of_mem _ w]

lemma subdivBasePull_rayClass_of_notMem (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) {w : V}
    (hwu : w ≠ u) (hwv : w ≠ v) (hnot : ({u, v, w} : Finset V) ∉ S.cones) :
    S.subdivBasePull u v huv_ne huv_cone (S.rayClass w) = 0 := by
  simp only [subdivBasePull, AlgHom.comp_apply]
  by_cases hvw : ({v, w} : Finset V) ∈ S.cones
  · let wv : S.StarVert v := ⟨w, hwv, hvw⟩
    rw [S.starPull_rayClass_of_mem v wv]
    refine (S.star v).starPull_rayClass_of_notMem _ wv (fun h ↦ hwu (congrArg Subtype.val h)) ?_
    rw [mem_star_cones_iff, S.insert_starLift_pair v]; exact hnot
  · rw [S.starPull_rayClass_of_notMem v w hwv hvw, map_zero]

/-- Auxiliary polynomial evaluation map `MvPolynomial BVert ℝ →ₐ[ℝ] (S.subdiv u v).ChowRing`
sending `X w ↦ S'.rayClass (some w.1.1)`. -/
noncomputable def subdivBasePolyHom (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) :
    MvPolynomial ((S.star v).StarVert (S.subdivUStarVert u v huv_ne huv_cone)) ℝ →ₐ[ℝ]
      (S.subdiv u v huv_ne huv_cone).ChowRing :=
  MvPolynomial.aeval fun w ↦ (S.subdiv u v huv_ne huv_cone).rayClass (some w.1.1)

/-- The polynomial kernel ideal of `p ↦ x_{none} * subdivBasePolyHom p` contains `B.chowIdeal`. -/
private lemma subdivBase_chowIdeal_le_ann (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones)
    {p : MvPolynomial ((S.star v).StarVert (S.subdivUStarVert u v huv_ne huv_cone)) ℝ}
    (hp : p ∈ (S.subdivBase u v huv_ne huv_cone).chowIdeal) :
    (S.subdiv u v huv_ne huv_cone).rayClass none *
      S.subdivBasePolyHom u v huv_ne huv_cone p = 0 := by
  let S' := S.subdiv u v huv_ne huv_cone
  let B := S.subdivBase u v huv_ne huv_cone
  let φ := S.subdivBasePolyHom u v huv_ne huv_cone
  let J : Ideal S'.ChowRing :=
    { carrier := {a | S'.rayClass none * a = 0}
      add_mem' := fun {a b} ha hb ↦ by
        change S'.rayClass none * (a + b) = 0
        rw [mul_add, ha, hb, add_zero]
      zero_mem' := by change S'.rayClass none * 0 = 0; rw [mul_zero]
      smul_mem' := fun r {a} ha ↦ by
        change S'.rayClass none * (r * a) = 0
        rw [mul_left_comm, ha, mul_zero] }
  let mkJ : S'.ChowRing →ₐ[ℝ] S'.ChowRing ⧸ J := Ideal.Quotient.mkₐ ℝ J
  have hsr : ∀ σ : Finset _, σ ∉ B.cones → ∏ w ∈ σ, mkJ (S'.rayClass (some w.1.1)) = 0 := by
    intro σ hσ
    rw [← map_prod]
    change Ideal.Quotient.mk J _ = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change S'.rayClass none * ∏ w ∈ σ, S'.rayClass (some w.1.1) = 0
    have hprod : S'.rayClass none * ∏ w ∈ σ, S'.rayClass (some w.1.1) =
        S'.coneMonomial
          (insert none (σ.map ((S.subdivBaseVertEmb u v huv_ne huv_cone).trans someEmb))) := by
      rw [coneMonomial_def, Finset.prod_insert (by simp), Finset.prod_map]
      rfl
    rw [hprod]
    refine S'.coneMonomial_eq_zero_of_notMem ?_
    rw [mem_subdiv_cones_of_mem_none _ _ _ _ _ (Finset.mem_insert_self none _),
      oldPart_insert_none]
    have hold : oldPart (σ.map ((S.subdivBaseVertEmb u v huv_ne huv_cone).trans someEmb)) =
        σ.map (S.subdivBaseVertEmb u v huv_ne huv_cone) := by
      ext z; simp
    rw [hold]
    exact fun hmem ↦ hσ ((S.mem_subdivBase_cones_iff u v huv_ne huv_cone σ).mpr hmem.2)
  have hlin : ∀ h, h ∈ B.linForms → ∑ w, h w • mkJ (S'.rayClass (some w.1.1)) = 0 := by
    intro h hh
    have hsmul : ∑ w, h w • mkJ (S'.rayClass (some w.1.1)) =
        mkJ (∑ w, h w • S'.rayClass (some w.1.1)) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun w _ ↦ (map_smul mkJ _ _).symm
    rw [hsmul]
    change Ideal.Quotient.mk J _ = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change S'.rayClass none * ∑ w, h w • S'.rayClass (some w.1.1) = 0
    obtain ⟨g, hg, hgu, hgv, hgh⟩ := (S.mem_subdivBase_linForms_iff u v huv_ne huv_cone h).mp hh
    let g' : Option V → ℝ := Option.elim' (g u + g v) g
    have hg' : g' ∈ S'.linForms := by rw [mem_subdiv_linForms_iff]; exact ⟨rfl, hg⟩
    have hrel := congrArg (S'.rayClass none * ·) (S'.sum_smul_rayClass_eq_zero hg')
    rw [mul_zero, Fintype.sum_option, mul_add] at hrel
    simp only [g', Option.elim'_none, Option.elim'_some, hgu, hgv, add_zero, zero_smul,
      mul_zero, zero_add, Finset.mul_sum] at hrel
    have hsum_eq : S'.rayClass none * ∑ w, h w • S'.rayClass (some w.1.1) =
        ∑ w : V, S'.rayClass none * (g w • S'.rayClass (some w)) := by
      rw [Finset.mul_sum]
      have hLHS : ∑ w : (S.star v).StarVert (S.subdivUStarVert u v huv_ne huv_cone),
            S'.rayClass none * (h w • S'.rayClass (some w.1.1)) =
          ∑ w ∈ Finset.univ.map (S.subdivBaseVertEmb u v huv_ne huv_cone),
            S'.rayClass none * (g w • S'.rayClass (some w)) := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun w _ ↦ by rw [hgh w]; rfl
      rw [hLHS]
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hxnot ↦ ?_
      by_cases hxu : x = u
      · subst hxu; rw [hgu, zero_smul, mul_zero]
      · by_cases hxv : x = v
        · subst hxv; rw [hgv, zero_smul, mul_zero]
        · have hnot3 : ({u, v, x} : Finset V) ∉ S.cones := fun h3 ↦
            hxnot (Finset.mem_map.mpr
              ⟨S.subdivBaseVertOfTriple u v huv_ne huv_cone hxu hxv h3, Finset.mem_univ _, rfl⟩)
          have hnot2 : ({none, some x} : Finset (Option V)) ∉ S'.cones := by
            rw [mem_subdiv_cones_of_mem_none _ _ _ _ _ (Finset.mem_insert_self none _),
              oldPart_insert_none]
            have h1 : oldPart ({some x} : Finset (Option V)) = {x} := by ext z; simp
            rw [h1]; exact fun h ↦ hnot3 h.2
          have h0 := S'.coneMonomial_eq_zero_of_notMem hnot2
          rw [coneMonomial_def, Finset.prod_pair (by intro h; cases h)] at h0
          rw [mul_smul_comm, h0, smul_zero]
    rw [hsum_eq, hrel]
  let ψ : B.ChowRing →ₐ[ℝ] S'.ChowRing ⧸ J :=
    B.liftChowHom (fun w ↦ mkJ (S'.rayClass (some w.1.1))) hsr hlin
  have hcomp : ψ.comp (Ideal.Quotient.mkₐ ℝ B.chowIdeal) = mkJ.comp φ := by
    refine MvPolynomial.algHom_ext fun w ↦ ?_
    simp only [AlgHom.comp_apply, φ, subdivBasePolyHom, MvPolynomial.aeval_X]
    exact B.liftChowHom_rayClass _ hsr hlin w
  have h0 : mkJ (φ p) = 0 := by
    have h := AlgHom.congr_fun hcomp p
    rw [AlgHom.comp_apply, AlgHom.comp_apply] at h
    rw [← h]
    change ψ (Ideal.Quotient.mk B.chowIdeal p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mp h0

/-- Purely algebraic Gysin pushforward `j_* : B.ChowRing →ₗ[ℝ] (S.subdiv u v).ChowRing`
sending `[p] ↦ x_{none} · φ(p)`. -/
noncomputable def subdivPush (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) :
    (S.subdivBase u v huv_ne huv_cone).ChowRing →ₗ[ℝ]
      (S.subdiv u v huv_ne huv_cone).ChowRing where
  toFun x := Quotient.liftOn' x
    (fun p ↦ (S.subdiv u v huv_ne huv_cone).rayClass none *
      S.subdivBasePolyHom u v huv_ne huv_cone p)
    (fun p q h ↦ by
      have hpq : p - q ∈ (S.subdivBase u v huv_ne huv_cone).chowIdeal :=
        Ideal.Quotient.eq.mp (Quotient.sound' h)
      have h0 := S.subdivBase_chowIdeal_le_ann u v huv_ne huv_cone hpq
      rw [map_sub, mul_sub, sub_eq_zero] at h0
      exact h0)
  map_add' x y := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_add (Ideal.Quotient.mk _)]
    change _ * S.subdivBasePolyHom u v huv_ne huv_cone (p + q) =
      _ * S.subdivBasePolyHom u v huv_ne huv_cone p +
      _ * S.subdivBasePolyHom u v huv_ne huv_cone q
    rw [map_add, mul_add]
  map_smul' r x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hsmul : r • Ideal.Quotient.mk (S.subdivBase u v huv_ne huv_cone).chowIdeal p =
        Ideal.Quotient.mk (S.subdivBase u v huv_ne huv_cone).chowIdeal (r • p) := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]; rfl
    rw [hsmul, RingHom.id_apply]
    change _ * S.subdivBasePolyHom u v huv_ne huv_cone (r • p) =
      r • (_ * S.subdivBasePolyHom u v huv_ne huv_cone p)
    rw [map_smul, mul_smul_comm]

private lemma subdivPush_mk (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones)
    (p : MvPolynomial ((S.star v).StarVert (S.subdivUStarVert u v huv_ne huv_cone)) ℝ) :
    S.subdivPush u v huv_ne huv_cone
      (Ideal.Quotient.mk (S.subdivBase u v huv_ne huv_cone).chowIdeal p) =
      (S.subdiv u v huv_ne huv_cone).rayClass none *
        S.subdivBasePolyHom u v huv_ne huv_cone p := rfl

@[simp] lemma subdivPush_one (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) :
    S.subdivPush u v huv_ne huv_cone 1 = (S.subdiv u v huv_ne huv_cone).rayClass none := by
  change S.subdivPush u v huv_ne huv_cone (Ideal.Quotient.mk _ 1) = _
  rw [subdivPush_mk, map_one, mul_one]

lemma subdivPush_coneMonomial (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones)
    (σ : Finset ((S.star v).StarVert (S.subdivUStarVert u v huv_ne huv_cone))) :
    S.subdivPush u v huv_ne huv_cone ((S.subdivBase u v huv_ne huv_cone).coneMonomial σ) =
      (S.subdiv u v huv_ne huv_cone).coneMonomial
        (insert none (σ.map ((S.subdivBaseVertEmb u v huv_ne huv_cone).trans someEmb))) := by
  rw [coneMonomial_def]
  have hmk : ∏ w ∈ σ, (S.subdivBase u v huv_ne huv_cone).rayClass w =
      Ideal.Quotient.mk (S.subdivBase u v huv_ne huv_cone).chowIdeal
        (∏ w ∈ σ, MvPolynomial.X w) := by
    rw [map_prod]; rfl
  rw [hmk, subdivPush_mk, map_prod, coneMonomial_def, Finset.prod_insert (by simp),
    Finset.prod_map]
  simp only [subdivBasePolyHom, MvPolynomial.aeval_X]
  rfl

lemma subdivPush_mem_piece (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) {m : ℕ}
    {y : (S.subdivBase u v huv_ne huv_cone).ChowRing}
    (hy : y ∈ (S.subdivBase u v huv_ne huv_cone).piece m) :
    S.subdivPush u v huv_ne huv_cone y ∈ (S.subdiv u v huv_ne huv_cone).piece (m + 1) := by
  let S' := S.subdiv u v huv_ne huv_cone
  let B := S.subdivBase u v huv_ne huv_cone
  rw [B.piece_eq_span_coneMonomial m] at hy
  refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
    (fun _ _ _ _ ih₁ ih₂ ↦ by rw [map_add]; exact (S'.piece (m + 1)).add_mem ih₁ ih₂)
    (fun r _ _ ih ↦ by rw [map_smul]; exact (S'.piece (m + 1)).smul_mem r ih) hy
  obtain ⟨σ, _, hcard, rfl⟩ := hz
  rw [subdivPush_coneMonomial]
  have hcard' : (insert none
      (σ.map ((S.subdivBaseVertEmb u v huv_ne huv_cone).trans someEmb))).card = m + 1 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, hcard]
  exact hcard' ▸ S'.coneMonomial_mem_piece _

/-- Degree-shifting graded linear map `B.piece m →ₗ[ℝ] (S.subdiv u v).piece (m + 1)`
induced by `subdivPush`. -/
noncomputable def subdivPushPiece (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) (m : ℕ) :
    (S.subdivBase u v huv_ne huv_cone).piece m →ₗ[ℝ]
      (S.subdiv u v huv_ne huv_cone).piece (m + 1) where
  toFun y := ⟨S.subdivPush u v huv_ne huv_cone y.1,
    S.subdivPush_mem_piece u v huv_ne huv_cone y.2⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul _ r x.1)

/-- Projection formula for `subdivPush`: `π^*(a) * j_*(y) = j_*(i^*(a) * y)`. -/
lemma subdivPull_mul_subdivPush (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones)
    (a : S.ChowRing) (y : (S.subdivBase u v huv_ne huv_cone).ChowRing) :
    S.subdivPull u v huv_ne huv_cone a * S.subdivPush u v huv_ne huv_cone y =
      S.subdivPush u v huv_ne huv_cone (S.subdivBasePull u v huv_ne huv_cone a * y) := by
  let S' := S.subdiv u v huv_ne huv_cone
  let B := S.subdivBase u v huv_ne huv_cone
  let P : S.ChowRing → Prop := fun x ↦ ∀ z : B.ChowRing,
    S.subdivPull u v huv_ne huv_cone x * S.subdivPush u v huv_ne huv_cone z =
      S.subdivPush u v huv_ne huv_cone (S.subdivBasePull u v huv_ne huv_cone x * z)
  have hP_zero : P 0 := fun z ↦ by simp
  have hP_C : ∀ r : ℝ, P (algebraMap ℝ S.ChowRing r) := fun r z ↦ by
    rw [AlgHom.commutes, AlgHom.commutes, ← Algebra.smul_def, ← Algebra.smul_def, map_smul]
  have hP_add : ∀ x₁ x₂, P x₁ → P x₂ → P (x₁ + x₂) := fun x₁ x₂ h₁ h₂ z ↦ by
    rw [map_add, add_mul, h₁ z, h₂ z, map_add, add_mul, map_add]
  have hP_mul : ∀ x₁ x₂, P x₁ → P x₂ → P (x₁ * x₂) := fun x₁ x₂ h₁ h₂ z ↦ by
    rw [map_mul, mul_assoc, h₂ z, h₁ _, ← mul_assoc, ← map_mul]
  have hP_smul : ∀ (r : ℝ) x, P x → P (r • x) := fun r x hx ↦ by
    rw [Algebra.smul_def]; exact hP_mul _ _ (hP_C r) hx
  have hP_neg : ∀ x, P x → P (-x) := fun x hx ↦ by
    rw [← neg_one_smul ℝ x]; exact hP_smul (-1) x hx
  have hP_sum : ∀ (s : Finset V) (f : V → S.ChowRing),
      (∀ w ∈ s, P (f w)) → P (∑ w ∈ s, f w) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simpa using hP_zero
    | insert w t hw ih =>
      rw [Finset.sum_insert hw]
      exact hP_add _ _ (hf w (Finset.mem_insert_self w t))
        (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
  have hP_other : ∀ w : V, w ≠ u → w ≠ v → P (S.rayClass w) := by
    intro w hwu hwv z
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
    by_cases h3 : ({u, v, w} : Finset V) ∈ S.cones
    · let wB := S.subdivBaseVertOfTriple u v huv_ne huv_cone hwu hwv h3
      rw [S.subdivPull_rayClass_of_ne u v huv_ne huv_cone hwu hwv]
      change S'.rayClass (some wB.1.1) * S.subdivPush u v huv_ne huv_cone _ =
        S.subdivPush u v huv_ne huv_cone
          (S.subdivBasePull u v huv_ne huv_cone (S.rayClass wB.1.1) * _)
      rw [S.subdivBasePull_rayClass_of_mem u v huv_ne huv_cone wB]
      have hmul : B.rayClass wB * Ideal.Quotient.mk B.chowIdeal q =
          Ideal.Quotient.mk B.chowIdeal (MvPolynomial.X wB * q) := by
        rw [map_mul]; rfl
      rw [hmul, subdivPush_mk, subdivPush_mk, map_mul]
      simp only [subdivBasePolyHom, MvPolynomial.aeval_X]
      ring
    · rw [S.subdivPull_rayClass_of_ne u v huv_ne huv_cone hwu hwv,
        S.subdivBasePull_rayClass_of_notMem u v huv_ne huv_cone hwu hwv h3, zero_mul, map_zero,
        subdivPush_mk, ← mul_assoc]
      have hnot2 : ({some w, none} : Finset (Option V)) ∉ S'.cones := by
        rw [mem_subdiv_cones_of_mem_none _ _ _ _ _ (by simp)]
        have h1 : oldPart ({some w, none} : Finset (Option V)) = {w} := by ext x; simp
        rw [h1]; exact fun h ↦ h3 h.2
      have h0 := S'.coneMonomial_eq_zero_of_notMem hnot2
      rw [coneMonomial_def, Finset.prod_pair (by intro h; cases h)] at h0
      rw [h0, zero_mul]
  obtain ⟨fu, fv, hfu_mem, hfv_mem, hfu_u, hfu_v, hfv_u, hfv_v⟩ :=
    S.exists_dual_linForms_pair u v huv_ne huv_cone
  have hP_u : P (S.rayClass u) := by
    have hrel := S.sum_smul_rayClass_eq_zero hfu_mem
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hfu_u, one_smul] at hrel
    have hu_eq : S.rayClass u = -∑ w ∈ Finset.univ.erase u, fu w • S.rayClass w :=
      eq_neg_of_add_eq_zero_left hrel
    rw [hu_eq]
    refine hP_neg _ (hP_sum _ _ fun w hw ↦ ?_)
    have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
    by_cases hwv : w = v
    · subst hwv; rw [hfu_v, zero_smul]; exact hP_zero
    · exact hP_smul (fu w) _ (hP_other w hwu hwv)
  have hP_v : P (S.rayClass v) := by
    have hrel := S.sum_smul_rayClass_eq_zero hfv_mem
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), hfv_v, one_smul] at hrel
    have hv_eq : S.rayClass v = -∑ w ∈ Finset.univ.erase v, fv w • S.rayClass w :=
      eq_neg_of_add_eq_zero_left hrel
    rw [hv_eq]
    refine hP_neg _ (hP_sum _ _ fun w hw ↦ ?_)
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    by_cases hwu : w = u
    · subst hwu; rw [hfv_u, zero_smul]; exact hP_zero
    · exact hP_smul (fv w) _ (hP_other w hwu hwv)
  have hP_ray : ∀ w : V, P (S.rayClass w) := fun w ↦ by
    by_cases hwu : w = u
    · subst hwu; exact hP_u
    · by_cases hwv : w = v
      · subst hwv; exact hP_v
      · exact hP_other w hwu hwv
  suffices hP_all : ∀ x : S.ChowRing, P x from hP_all a y
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C r => rw [S.mk_C_eq_algebraMap]; exact hP_C r
  | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact hP_add _ _ ih₁ ih₂
  | mul_X p₁ w ih => rw [map_mul]; exact hP_mul _ _ ih (hP_ray w)

/-- Top-degree orthogonality: `π^*(a) * j_*(y) = 0` whenever `deg a + (deg y + 1) = S.dim`. -/
lemma subdivPull_mul_subdivPush_eq_zero (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) {m₁ m₂ : ℕ}
    {a : S.ChowRing} (ha : a ∈ S.piece m₁)
    {y : (S.subdivBase u v huv_ne huv_cone).ChowRing}
    (hy : y ∈ (S.subdivBase u v huv_ne huv_cone).piece m₂)
    (hm : m₁ + (m₂ + 1) = S.dim) :
    S.subdivPull u v huv_ne huv_cone a * S.subdivPush u v huv_ne huv_cone y = 0 := by
  rw [subdivPull_mul_subdivPush]
  have hmem : S.subdivBasePull u v huv_ne huv_cone a * y ∈
      (S.subdivBase u v huv_ne huv_cone).piece (m₁ + m₂) :=
    SetLike.GradedMul.mul_mem (S.subdivBasePull_mem_piece u v huv_ne huv_cone ha) hy
  have hgt : (S.subdivBase u v huv_ne huv_cone).dim < m₁ + m₂ := by
    have := S.subdiv_two_le_dim u v huv_ne huv_cone
    rw [subdivBase_dim]; omega
  rw [(S.subdivBase u v huv_ne huv_cone).piece_eq_bot_of_gt hgt, Submodule.mem_bot] at hmem
  rw [hmem, map_zero]

/-- Product of two Gysin pushforwards: `j_*(y₁) * j_*(y₂) = x_{none} * j_*(y₁ * y₂)`. -/
lemma subdivPush_mul_subdivPush (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones)
    (y₁ y₂ : (S.subdivBase u v huv_ne huv_cone).ChowRing) :
    S.subdivPush u v huv_ne huv_cone y₁ * S.subdivPush u v huv_ne huv_cone y₂ =
      (S.subdiv u v huv_ne huv_cone).rayClass none *
        S.subdivPush u v huv_ne huv_cone (y₁ * y₂) := by
  obtain ⟨p₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
  obtain ⟨p₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
  rw [← map_mul (Ideal.Quotient.mk _), subdivPush_mk, subdivPush_mk, subdivPush_mk, map_mul]
  ring

/-- Self-intersection degree formula: `deg_{S'}(j_*(y₁) * j_*(y₂)) = -deg_B(y₁ * y₂)`. -/
theorem balancedDeg_subdivPush_mul {S : SimplicialFan V} (hbal : S.IsBalanced)
    (u v : V) (huv_ne : u ≠ v) (huv_cone : ({u, v} : Finset V) ∈ S.cones) {m₁ m₂ : ℕ}
    {y₁ y₂ : (S.subdivBase u v huv_ne huv_cone).ChowRing}
    (hy₁ : y₁ ∈ (S.subdivBase u v huv_ne huv_cone).piece m₁)
    (hy₂ : y₂ ∈ (S.subdivBase u v huv_ne huv_cone).piece m₂)
    (hm : m₁ + m₂ = (S.subdivBase u v huv_ne huv_cone).dim) :
    (S.subdiv u v huv_ne huv_cone).balancedDeg (hbal.subdiv u v huv_ne huv_cone)
      ⟨S.subdivPush u v huv_ne huv_cone y₁ * S.subdivPush u v huv_ne huv_cone y₂,
        by
          have hdim : (m₁ + 1) + (m₂ + 1) = (S.subdiv u v huv_ne huv_cone).dim := by
            have := S.subdiv_two_le_dim u v huv_ne huv_cone
            rw [subdivBase_dim] at hm; simp only [subdiv_dim]; omega
          rw [← hdim]
          exact SetLike.GradedMul.mul_mem
            (S.subdivPush_mem_piece u v huv_ne huv_cone hy₁)
            (S.subdivPush_mem_piece u v huv_ne huv_cone hy₂)⟩ =
      -(S.subdivBase u v huv_ne huv_cone).balancedDeg
        ((hbal.star v).star (S.subdivUStarVert u v huv_ne huv_cone))
        ⟨y₁ * y₂, hm ▸ SetLike.GradedMul.mul_mem hy₁ hy₂⟩ := by
  let S' := S.subdiv u v huv_ne huv_cone
  let B := S.subdivBase u v huv_ne huv_cone
  let hbal' := hbal.subdiv u v huv_ne huv_cone
  let hbalB := (hbal.star v).star (S.subdivUStarVert u v huv_ne huv_cone)
  have h2 := S.subdiv_two_le_dim u v huv_ne huv_cone
  let y : B.ChowRing := y₁ * y₂
  have hy : y ∈ B.piece B.dim := hm ▸ SetLike.GradedMul.mul_mem hy₁ hy₂
  have hpush_mem : S.subdivPush u v huv_ne huv_cone y ∈ S'.piece (S'.dim - 1) := by
    have hd : B.dim + 1 = S'.dim - 1 := by simp only [B, S', subdivBase_dim, subdiv_dim]; omega
    rw [← hd]
    exact S.subdivPush_mem_piece u v huv_ne huv_cone hy
  have hprod_mem : S.subdivPush u v huv_ne huv_cone y₁ * S.subdivPush u v huv_ne huv_cone y₂ ∈
      S'.piece S'.dim := by
    have hdim : (m₁ + 1) + (m₂ + 1) = S'.dim := by
      simp only [S', subdivBase_dim, subdiv_dim] at hm ⊢; omega
    rw [← hdim]
    exact SetLike.GradedMul.mul_mem
      (S.subdivPush_mem_piece u v huv_ne huv_cone hy₁)
      (S.subdivPush_mem_piece u v huv_ne huv_cone hy₂)
  have hstep1 : S'.balancedDeg hbal'
      ⟨S.subdivPush u v huv_ne huv_cone y₁ * S.subdivPush u v huv_ne huv_cone y₂, hprod_mem⟩ =
      (S'.star none).balancedDeg (hbal'.star none)
        ⟨S'.starPull none (S.subdivPush u v huv_ne huv_cone y),
          S'.starPull_mem_piece none hpush_mem⟩ := by
    have hsub : (⟨S.subdivPush u v huv_ne huv_cone y₁ * S.subdivPush u v huv_ne huv_cone y₂,
        hprod_mem⟩ : S'.piece S'.dim) =
        ⟨S'.rayClass none * (⟨S.subdivPush u v huv_ne huv_cone y, hpush_mem⟩ :
          S'.piece (S'.dim - 1)).1, by
          have hpos : 1 ≤ S'.dim := by simp only [S', subdiv_dim]; omega
          have hm' := SetLike.GradedMul.mul_mem (S'.rayClass_mem_one none) hpush_mem
          rwa [Nat.add_sub_of_le hpos] at hm'⟩ :=
      Subtype.ext (S.subdivPush_mul_subdivPush u v huv_ne huv_cone y₁ y₂)
    rw [hsub]
    exact S'.balancedDeg_rayClass_mul hbal' none ⟨S.subdivPush u v huv_ne huv_cone y, hpush_mem⟩
  rw [hstep1]
  obtain ⟨fu, fv, hfu_mem, hfv_mem, hfu_u, hfu_v, hfv_u, hfv_v⟩ :=
    S.exists_dual_linForms_pair u v huv_ne huv_cone
  let c : (S.star v).StarVert (S.subdivUStarVert u v huv_ne huv_cone) → ℝ :=
    fun w ↦ fv w.1.1 - fu w.1.1
  let e := S.subdivStarNoneIso u v huv_ne huv_cone fu fv hfu_mem hfv_mem hfu_u hfu_v hfv_u hfv_v
  rw [← balancedDeg_fanIso e (hbal'.star none) (hbalB.p1Bundle c)]
  have hstar_push : e.chowEquiv (S'.starPull none (S.subdivPush u v huv_ne huv_cone y)) =
      -(p1BundleBaseHom B c y * p1BundleZ B c) := by
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective y
    have hpoly : e.chowEquiv (S'.starPull none (S.subdivBasePolyHom u v huv_ne huv_cone p)) =
        p1BundleBaseHom B c y := by
      rw [← hp]
      have hhom : e.chowEquiv.toAlgHom.comp
          ((S'.starPull none).comp (S.subdivBasePolyHom u v huv_ne huv_cone)) =
          (p1BundleBaseHom B c).comp (Ideal.Quotient.mkₐ ℝ B.chowIdeal) := by
        refine MvPolynomial.algHom_ext fun w ↦ ?_
        simp only [AlgHom.comp_apply, subdivBasePolyHom, MvPolynomial.aeval_X]
        have hval : some w.1.1 = (e.toEquiv.symm (Sum.inl w)).1 := rfl
        rw [hval, S'.starPull_rayClass_of_mem none (e.toEquiv.symm (Sum.inl w))]
        change e.chowEquiv _ = _
        rw [e.chowEquiv_rayClass, e.toEquiv.apply_symm_apply]
        change (B.p1Bundle c).rayClass (Sum.inl w) = p1BundleBaseHom B c (B.rayClass w)
        rw [p1BundleBaseHom_rayClass]
      exact AlgHom.congr_fun hhom p
    let g : V → ℝ := (1 / 2 : ℝ) • (fu + fv)
    have hg_mem : g ∈ S.linForms := S.linForms.smul_mem _ (S.linForms.add_mem hfu_mem hfv_mem)
    have hgu : g u = 1 / 2 := by simp [g, hfu_u, hfv_u]
    have hgv : g v = 1 / 2 := by simp [g, hfu_v, hfv_v]
    let g' : Option V → ℝ := Option.elim' (g u + g v) g
    have hg'_mem : g' ∈ S'.linForms := by rw [mem_subdiv_linForms_iff]; exact ⟨rfl, hg_mem⟩
    have hg'_none : g' none = 1 := by simp only [g', Option.elim'_none, hgu, hgv]; norm_num
    let γ₀ : B.ChowRing := ∑ w, g w.1.1 • B.rayClass w
    have hγ₀_mem : γ₀ ∈ B.piece 1 :=
      Submodule.sum_mem _ fun w _ ↦ (B.piece 1).smul_mem _ (B.rayClass_mem_one w)
    have hnone_pull : e.chowEquiv (S'.starPull none (S'.rayClass none)) =
        -(p1BundleBaseHom B c γ₀ + p1BundleZ B c) := by
      rw [S'.starPull_rayClass_self_eq none hg'_mem hg'_none, map_neg, map_sum]
      congr 1
      have hreindex := (Equiv.sum_comp e.toEquiv.symm
        (fun x : S'.StarVert none ↦ e.chowEquiv (g' x.1 • (S'.star none).rayClass x))).symm
      rw [hreindex, Fintype.sum_sum_type, Fintype.sum_bool]
      congr 1
      · simp only [γ₀, map_sum, map_smul, p1BundleBaseHom_rayClass]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [e.chowEquiv_rayClass, e.toEquiv.apply_symm_apply]
        rfl
      · rw [map_smul, map_smul, e.chowEquiv_rayClass, e.chowEquiv_rayClass,
          e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply]
        change g' (some v) • (B.p1Bundle c).rayClass (Sum.inr true) +
            g' (some u) • (B.p1Bundle c).rayClass (Sum.inr false) =
            (1 / 2 : ℝ) • ((B.p1Bundle c).rayClass (Sum.inr false) +
              (B.p1Bundle c).rayClass (Sum.inr true))
        simp only [g', Option.elim'_some, hgu, hgv, smul_add]
        rw [add_comm]
    have hγy : γ₀ * y = 0 := by
      have hm1 : γ₀ * y ∈ B.piece (1 + B.dim) := SetLike.GradedMul.mul_mem hγ₀_mem hy
      rw [B.piece_eq_bot_of_gt (by omega), Submodule.mem_bot] at hm1
      exact hm1
    rw [← hp, subdivPush_mk, map_mul, map_mul, hp, hpoly, hnone_pull]
    calc -(p1BundleBaseHom B c γ₀ + p1BundleZ B c) * p1BundleBaseHom B c y
        = -(p1BundleBaseHom B c (γ₀ * y) + p1BundleBaseHom B c y * p1BundleZ B c) := by
          rw [map_mul (p1BundleBaseHom B c) γ₀ y]; ring
      _ = -(p1BundleBaseHom B c y * p1BundleZ B c) := by rw [hγy, map_zero, zero_add]
  rw [balancedDeg_p1Bundle B c hbalB]
  have hsnd : (p1BundleAlgEquiv B c
      (e.chowEquiv (S'.starPull none (S.subdivPush u v huv_ne huv_cone y)))).snd = -y := by
    rw [hstar_push, map_neg, map_mul, p1BundleAlgEquiv_baseHom, p1BundleAlgEquiv_p1BundleZ]
    change -(y * 1 + 0 * 0) = -y
    ring
  rw [← map_neg (B.balancedDeg hbalB)]
  congr 1
  exact Subtype.ext hsnd

/-- Direct non-inductive surjectivity of `π^* + j_*` in positive degrees `m + 1`. -/
theorem subdiv_piece_decomp (S : SimplicialFan V) (u v : V) (huv_ne : u ≠ v)
    (huv_cone : ({u, v} : Finset V) ∈ S.cones) {m : ℕ}
    {z : (S.subdiv u v huv_ne huv_cone).ChowRing}
    (hz : z ∈ (S.subdiv u v huv_ne huv_cone).piece (m + 1)) :
    ∃ a ∈ S.piece (m + 1), ∃ y ∈ (S.subdivBase u v huv_ne huv_cone).piece m,
      z = S.subdivPull u v huv_ne huv_cone a + S.subdivPush u v huv_ne huv_cone y := by
  let S' := S.subdiv u v huv_ne huv_cone
  let B := S.subdivBase u v huv_ne huv_cone
  let M : Submodule ℝ S'.ChowRing :=
    { carrier := {x | ∃ a ∈ S.piece (m + 1), ∃ y ∈ B.piece m,
        x = S.subdivPull u v huv_ne huv_cone a + S.subdivPush u v huv_ne huv_cone y}
      zero_mem' := ⟨0, (S.piece (m + 1)).zero_mem, 0, (B.piece m).zero_mem, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, ha₁, y₁, hy₁, rfl⟩ ⟨a₂, ha₂, y₂, hy₂, rfl⟩
        refine ⟨a₁ + a₂, (S.piece (m + 1)).add_mem ha₁ ha₂, y₁ + y₂, (B.piece m).add_mem hy₁ hy₂,
          ?_⟩
        rw [map_add, map_add]; ring
      smul_mem' := by
        rintro r _ ⟨a, ha, y, hy, rfl⟩
        refine ⟨r • a, (S.piece (m + 1)).smul_mem r ha, r • y, (B.piece m).smul_mem r hy, ?_⟩
        rw [map_smul, map_smul, smul_add] }
  have hle : S'.piece (m + 1) ≤ M := by
    rw [S'.piece_eq_span_coneMonomial (m + 1), Submodule.span_le]
    rintro _ ⟨σ, hσ, hcard, rfl⟩
    change ∃ a ∈ S.piece (m + 1), ∃ y ∈ B.piece m,
      S'.coneMonomial σ = S.subdivPull u v huv_ne huv_cone a + S.subdivPush u v huv_ne huv_cone y
    have hno_uv : ¬(u ∈ oldPart σ ∧ v ∈ oldPart σ) :=
      ((mem_subdiv_cones_iff _ _ _ _ _).mp hσ).1
    by_cases hn : none ∈ σ
    · let τ₀ : Finset V := oldPart σ
      have hτ₀_card : τ₀.card = m := by
        have h1 := card_eq_card_oldPart_add_one_of_mem hn
        rw [hcard] at h1
        exact Nat.add_right_cancel h1.symm
      have hσ_eq : σ = insert none (τ₀.map someEmb) := by
        ext x
        cases x with
        | none => simp [hn]
        | some w => simp [τ₀]
      by_cases hu : u ∈ τ₀
      · have hv : v ∉ τ₀ := fun hv ↦ hno_uv ⟨hu, hv⟩
        let τ₁ : Finset V := τ₀.erase u
        have hu₁ : u ∉ τ₁ := Finset.notMem_erase u τ₀
        have hv₁ : v ∉ τ₁ := fun h ↦ hv (Finset.mem_of_mem_erase h)
        have hτ₀_eq : τ₀ = insert u τ₁ := (Finset.insert_erase hu).symm
        have hτ₁_card : τ₁.card + 1 = m := by
          rw [Finset.card_erase_of_mem hu, hτ₀_card]
          have hpos : 1 ≤ τ₀.card := Finset.card_pos.mpr ⟨u, hu⟩
          omega
        have hmon : S'.coneMonomial σ =
            (S'.rayClass (some u) * S'.rayClass none) * S'.coneMonomial (τ₁.map someEmb) := by
          rw [hσ_eq, hτ₀_eq, Finset.map_insert, coneMonomial_def,
            Finset.prod_insert (by simp),
            Finset.prod_insert (by simp [hu₁]), ← coneMonomial_def]
          change S'.rayClass none * (S'.rayClass (some u) * _) = _
          ring
        refine ⟨S.rayClass u * S.rayClass v * S.coneMonomial τ₁, ?_,
          -(S.subdivBasePull u v huv_ne huv_cone (S.rayClass v * S.coneMonomial τ₁)), ?_, ?_⟩
        · have hm1 : S.rayClass u * S.rayClass v * S.coneMonomial τ₁ ∈
              S.piece (1 + 1 + τ₁.card) :=
            SetLike.GradedMul.mul_mem
              (SetLike.GradedMul.mul_mem (S.rayClass_mem_one u) (S.rayClass_mem_one v))
              (S.coneMonomial_mem_piece τ₁)
          rwa [show 1 + 1 + τ₁.card = m + 1 by omega] at hm1
        · refine (B.piece m).neg_mem ?_
          have hm2 : S.rayClass v * S.coneMonomial τ₁ ∈ S.piece (1 + τ₁.card) :=
            SetLike.GradedMul.mul_mem (S.rayClass_mem_one v) (S.coneMonomial_mem_piece τ₁)
          rw [show 1 + τ₁.card = m by omega] at hm2
          exact S.subdivBasePull_mem_piece u v huv_ne huv_cone hm2
        · rw [hmon, S.subdiv_rayClass_some_u_mul_none u v huv_ne huv_cone,
            ← S.subdivPull_coneMonomial_of_notMem u v huv_ne huv_cone hu₁ hv₁,
            map_neg, ← S.subdivPush_one u v huv_ne huv_cone,
            sub_mul, ← map_mul, mul_right_comm _ (S.subdivPush _ _ _ _ 1), ← map_mul,
            S.subdivPull_mul_subdivPush u v huv_ne huv_cone, mul_one, sub_eq_add_neg]
      · by_cases hv : v ∈ τ₀
        · let τ₁ : Finset V := τ₀.erase v
          have hu₁ : u ∉ τ₁ := fun h ↦ hu (Finset.mem_of_mem_erase h)
          have hv₁ : v ∉ τ₁ := Finset.notMem_erase v τ₀
          have hτ₀_eq : τ₀ = insert v τ₁ := (Finset.insert_erase hv).symm
          have hτ₁_card : τ₁.card + 1 = m := by
            rw [Finset.card_erase_of_mem hv, hτ₀_card]
            have hpos : 1 ≤ τ₀.card := Finset.card_pos.mpr ⟨v, hv⟩
            omega
          have hmon : S'.coneMonomial σ =
              (S'.rayClass (some v) * S'.rayClass none) * S'.coneMonomial (τ₁.map someEmb) := by
            rw [hσ_eq, hτ₀_eq, Finset.map_insert, coneMonomial_def,
              Finset.prod_insert (by simp),
              Finset.prod_insert (by simp [hv₁]), ← coneMonomial_def]
            change S'.rayClass none * (S'.rayClass (some v) * _) = _
            ring
          refine ⟨S.rayClass u * S.rayClass v * S.coneMonomial τ₁, ?_,
            -(S.subdivBasePull u v huv_ne huv_cone (S.rayClass u * S.coneMonomial τ₁)), ?_, ?_⟩
          · have hm1 : S.rayClass u * S.rayClass v * S.coneMonomial τ₁ ∈
                S.piece (1 + 1 + τ₁.card) :=
              SetLike.GradedMul.mul_mem
                (SetLike.GradedMul.mul_mem (S.rayClass_mem_one u) (S.rayClass_mem_one v))
                (S.coneMonomial_mem_piece τ₁)
            rwa [show 1 + 1 + τ₁.card = m + 1 by omega] at hm1
          · refine (B.piece m).neg_mem ?_
            have hm2 : S.rayClass u * S.coneMonomial τ₁ ∈ S.piece (1 + τ₁.card) :=
              SetLike.GradedMul.mul_mem (S.rayClass_mem_one u) (S.coneMonomial_mem_piece τ₁)
            rw [show 1 + τ₁.card = m by omega] at hm2
            exact S.subdivBasePull_mem_piece u v huv_ne huv_cone hm2
          · rw [hmon, S.subdiv_rayClass_some_v_mul_none u v huv_ne huv_cone,
              ← S.subdivPull_coneMonomial_of_notMem u v huv_ne huv_cone hu₁ hv₁,
              map_neg, ← S.subdivPush_one u v huv_ne huv_cone,
              sub_mul, ← map_mul, mul_right_comm _ (S.subdivPush _ _ _ _ 1), ← map_mul,
              S.subdivPull_mul_subdivPush u v huv_ne huv_cone, mul_one, sub_eq_add_neg]
        · refine ⟨0, (S.piece (m + 1)).zero_mem,
            S.subdivBasePull u v huv_ne huv_cone (S.coneMonomial τ₀),
            S.subdivBasePull_mem_piece u v huv_ne huv_cone (hτ₀_card ▸ S.coneMonomial_mem_piece τ₀),
            ?_⟩
          rw [map_zero, zero_add, hσ_eq, coneMonomial_def,
            Finset.prod_insert (none_notMem_map_some _), ← coneMonomial_def,
            ← S.subdivPull_coneMonomial_of_notMem u v huv_ne huv_cone hu hv,
            ← S.subdivPush_one u v huv_ne huv_cone, mul_comm,
            S.subdivPull_mul_subdivPush u v huv_ne huv_cone, mul_one]
    · let τ : Finset V := oldPart σ
      have hτ_card : τ.card = m + 1 := by
        rw [← card_eq_card_oldPart_of_notMem hn]; exact hcard
      have hσ_eq : σ = τ.map someEmb := by
        ext x
        cases x with
        | none => simp [hn]
        | some w => simp [τ]
      by_cases hu : u ∈ τ
      · have hv : v ∉ τ := fun hv ↦ hno_uv ⟨hu, hv⟩
        let τ' : Finset V := τ.erase u
        have hu' : u ∉ τ' := Finset.notMem_erase u τ
        have hv' : v ∉ τ' := fun h ↦ hv (Finset.mem_of_mem_erase h)
        have hτ_eq : τ = insert u τ' := (Finset.insert_erase hu).symm
        have hτ'_card : τ'.card = m := by rw [Finset.card_erase_of_mem hu, hτ_card]; omega
        refine ⟨S.coneMonomial τ, hτ_card ▸ S.coneMonomial_mem_piece τ,
          -(S.subdivBasePull u v huv_ne huv_cone (S.coneMonomial τ')),
          (B.piece m).neg_mem (S.subdivBasePull_mem_piece u v huv_ne huv_cone
            (hτ'_card ▸ S.coneMonomial_mem_piece τ')), ?_⟩
        have h1 : S.coneMonomial τ = S.rayClass u * S.coneMonomial τ' := by
          conv_lhs => rw [hτ_eq]
          rw [coneMonomial_def, Finset.prod_insert hu', ← coneMonomial_def]
        have h2 : S'.coneMonomial σ =
            S'.rayClass (some u) * S'.coneMonomial (τ'.map someEmb) := by
          rw [hσ_eq, hτ_eq, Finset.map_insert, coneMonomial_def,
            Finset.prod_insert (by simp [hu']), ← coneMonomial_def]; rfl
        rw [h1, map_mul, subdivPull_rayClass_u,
          S.subdivPull_coneMonomial_of_notMem u v huv_ne huv_cone hu' hv', add_mul, ← h2,
          map_neg, ← S.subdivPull_coneMonomial_of_notMem u v huv_ne huv_cone hu' hv',
          ← S.subdivPush_one u v huv_ne huv_cone, mul_comm (S.subdivPush _ _ _ _ 1),
          S.subdivPull_mul_subdivPush u v huv_ne huv_cone, mul_one, add_neg_cancel_right]
      · by_cases hv : v ∈ τ
        · let τ' : Finset V := τ.erase v
          have hu' : u ∉ τ' := fun h ↦ hu (Finset.mem_of_mem_erase h)
          have hv' : v ∉ τ' := Finset.notMem_erase v τ
          have hτ_eq : τ = insert v τ' := (Finset.insert_erase hv).symm
          have hτ'_card : τ'.card = m := by rw [Finset.card_erase_of_mem hv, hτ_card]; omega
          refine ⟨S.coneMonomial τ, hτ_card ▸ S.coneMonomial_mem_piece τ,
            -(S.subdivBasePull u v huv_ne huv_cone (S.coneMonomial τ')),
            (B.piece m).neg_mem (S.subdivBasePull_mem_piece u v huv_ne huv_cone
              (hτ'_card ▸ S.coneMonomial_mem_piece τ')), ?_⟩
          have h1 : S.coneMonomial τ = S.rayClass v * S.coneMonomial τ' := by
            conv_lhs => rw [hτ_eq]
            rw [coneMonomial_def, Finset.prod_insert hv', ← coneMonomial_def]
          have h2 : S'.coneMonomial σ =
              S'.rayClass (some v) * S'.coneMonomial (τ'.map someEmb) := by
            rw [hσ_eq, hτ_eq, Finset.map_insert, coneMonomial_def,
              Finset.prod_insert (by simp [hv']), ← coneMonomial_def]; rfl
          rw [h1, map_mul, subdivPull_rayClass_v,
            S.subdivPull_coneMonomial_of_notMem u v huv_ne huv_cone hu' hv', add_mul, ← h2,
            map_neg, ← S.subdivPull_coneMonomial_of_notMem u v huv_ne huv_cone hu' hv',
            ← S.subdivPush_one u v huv_ne huv_cone, mul_comm (S.subdivPush _ _ _ _ 1),
            S.subdivPull_mul_subdivPush u v huv_ne huv_cone, mul_one, add_neg_cancel_right]
        · refine ⟨S.coneMonomial τ, hτ_card ▸ S.coneMonomial_mem_piece τ,
            0, (B.piece m).zero_mem, ?_⟩
          rw [map_zero, add_zero, hσ_eq,
            S.subdivPull_coneMonomial_of_notMem u v huv_ne huv_cone hu hv]
  exact hle hz

end SubdivGysin

end SimplicialFan
