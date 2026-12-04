module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.MapSplit

/-!
# Orbit-Counting Helpers and Edge Gluing of Planar Combinatorial Maps

This module provides orbit-counting and Euler-characteristic helpers for connected planar
combinatorial maps, together with edge gluing (`SimpleGraph.CombMap.exists_glueAlongEdge`):
given two connected simple planar maps `M₁` and `M₂` with outer face cycles `x₁ :: y₁ :: A` and
`y₂ :: x₂ :: B` of length `≥ 3`, glues them along the shared edge `x — y`, yielding a connected
simple planar map whose merged outer face reads `x₁ :: B ++ y₁ :: A`.

## Main declarations

* `SimpleGraph.CombMap.permOrbitCount_sumCongr`
* `SimpleGraph.CombMap.permOrbitCount_compl_orbit`
* `SimpleGraph.CombMap.exists_glueAlongEdge`
-/

@[expose] public section

namespace SimpleGraph

namespace CombMap

universe u₁ u₂ v₁ v₂


/-! ### Section 1: Orbit Counting and Connectivity Helpers -/

/-- Orbit count of a disjoint-sum permutation `Equiv.Perm.sumCongr p q`. -/
lemma permOrbitCount_sumCongr {X Y : Type*} [Finite X] [Finite Y]
    (p : Equiv.Perm X) (q : Equiv.Perm Y) :
    cmPermOrb (Equiv.Perm.sumCongr p q) = cmPermOrb p + cmPermOrb q := by
  classical
  have _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid (Equiv.Perm.sumCongr p q))) :=
    Fintype.ofFinite _
  have _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid p)) := Fintype.ofFinite _
  have _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid q)) := Fintype.ofFinite _
  rw [permOrbitCount_eq_card, permOrbitCount_eq_card, permOrbitCount_eq_card, ← Fintype.card_sum]
  have hpow_inl : ∀ (k : ℤ) (x : X),
      ((Equiv.Perm.sumCongr p q) ^ k) (Sum.inl x) = Sum.inl ((p ^ k) x) := by
    intro k x
    induction k using Int.induction_on generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [zpow_add_one, Equiv.Perm.mul_apply, zpow_add_one, Equiv.Perm.mul_apply]
      exact ih (p x)
    | pred n ih =>
      rw [zpow_sub_one, Equiv.Perm.mul_apply, zpow_sub_one, Equiv.Perm.mul_apply]
      exact ih (p⁻¹ x)
  have hpow_inr : ∀ (k : ℤ) (y : Y),
      ((Equiv.Perm.sumCongr p q) ^ k) (Sum.inr y) = Sum.inr ((q ^ k) y) := by
    intro k y
    induction k using Int.induction_on generalizing y with
    | zero => rfl
    | succ n ih =>
      rw [zpow_add_one, Equiv.Perm.mul_apply, zpow_add_one, Equiv.Perm.mul_apply]
      exact ih (q y)
    | pred n ih =>
      rw [zpow_sub_one, Equiv.Perm.mul_apply, zpow_sub_one, Equiv.Perm.mul_apply]
      exact ih (q⁻¹ y)
  let toF : Quotient (Equiv.Perm.SameCycle.setoid (Equiv.Perm.sumCongr p q)) →
      Quotient (Equiv.Perm.SameCycle.setoid p) ⊕ Quotient (Equiv.Perm.SameCycle.setoid q) :=
    Quotient.lift
      (fun z ↦ match z with
        | Sum.inl x => Sum.inl (Quotient.mk (Equiv.Perm.SameCycle.setoid p) x)
        | Sum.inr y => Sum.inr (Quotient.mk (Equiv.Perm.SameCycle.setoid q) y))
      (fun a b ⟨k, hk⟩ ↦ by
        cases a with
        | inl x₁ =>
          rw [hpow_inl] at hk
          cases b with
          | inl x₂ => exact congrArg Sum.inl (Quotient.sound ⟨k, Sum.inl.inj hk⟩)
          | inr _ => simp at hk
        | inr y₁ =>
          rw [hpow_inr] at hk
          cases b with
          | inl _ => simp at hk
          | inr y₂ => exact congrArg Sum.inr (Quotient.sound ⟨k, Sum.inr.inj hk⟩))
  let invF : Quotient (Equiv.Perm.SameCycle.setoid p) ⊕ Quotient (Equiv.Perm.SameCycle.setoid q) →
      Quotient (Equiv.Perm.SameCycle.setoid (Equiv.Perm.sumCongr p q)) :=
    Sum.elim
      (Quotient.lift (fun x ↦ Quotient.mk _ (Sum.inl x))
        (fun a b ⟨k, hk⟩ ↦ Quotient.sound ⟨k, by rw [hpow_inl, hk]⟩))
      (Quotient.lift (fun y ↦ Quotient.mk _ (Sum.inr y))
        (fun a b ⟨k, hk⟩ ↦ Quotient.sound ⟨k, by rw [hpow_inr, hk]⟩))
  refine Fintype.card_congr
    { toFun := toF
      invFun := invF
      left_inv := fun c ↦ by
        induction c using Quotient.ind with
        | _ z => cases z <;> rfl
      right_inv := fun c ↦ by
        cases c with
        | inl a => induction a using Quotient.ind with | _ _ => rfl
        | inr b => induction b using Quotient.ind with | _ _ => rfl }

/-- Orbit count of a permutation restricted to the complement of one orbit drops by 1. -/
lemma permOrbitCount_compl_orbit {X : Type*} [Finite X]
    (p : Equiv.Perm X) (a : X) :
    cmPermOrb
      (p.subtypePerm (p := fun x ↦ ¬ p.SameCycle x a) fun x ↦
        ⟨fun h h' ↦ h (Equiv.Perm.SameCycle.trans
            (Equiv.Perm.SameCycle.symm (⟨1, by simp⟩ : p.SameCycle x (p x))) h'),
         fun h h' ↦ h (Equiv.Perm.SameCycle.trans (⟨1, by simp⟩ : p.SameCycle x (p x)) h')⟩)
      + 1 = cmPermOrb p := by
  classical
  let P : X → Prop := fun x ↦ ¬ p.SameCycle x a
  let q : Equiv.Perm {x : X // P x} :=
    p.subtypePerm fun x ↦
      ⟨fun h h' ↦ h (Equiv.Perm.SameCycle.trans
          (Equiv.Perm.SameCycle.symm (⟨1, by simp⟩ : p.SameCycle x (p x))) h'),
       fun h h' ↦ h (Equiv.Perm.SameCycle.trans (⟨1, by simp⟩ : p.SameCycle x (p x)) h')⟩
  have hq_inv : ∀ x : {x : X // P x}, (q⁻¹ x).1 = p⁻¹ x.1 := fun x ↦ by
    apply p.injective
    change (q (q.symm x)).1 = p (p.symm x.1)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hpow : ∀ (k : ℤ) (x : {x : X // P x}), ((q ^ k) x).1 = (p ^ k) x.1 := by
    intro k x
    induction k using Int.induction_on generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [zpow_add_one, Equiv.Perm.mul_apply, zpow_add_one, Equiv.Perm.mul_apply]
      exact ih (q x)
    | pred n ih =>
      rw [zpow_sub_one, Equiv.Perm.mul_apply, zpow_sub_one, Equiv.Perm.mul_apply, ← hq_inv]
      exact ih (q⁻¹ x)
  have _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid q)) := Fintype.ofFinite _
  have _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid p)) := Fintype.ofFinite _
  rw [permOrbitCount_eq_card, permOrbitCount_eq_card, ← Fintype.card_option]
  let toF : Option (Quotient (Equiv.Perm.SameCycle.setoid q)) →
      Quotient (Equiv.Perm.SameCycle.setoid p) := fun o ↦
    match o with
    | none => Quotient.mk _ a
    | some c => Quotient.lift (fun x : {x : X // P x} ↦ Quotient.mk _ x.1)
        (fun x y hxy ↦ by
          rcases hxy with ⟨k, rfl⟩
          exact Quotient.sound ⟨k, (hpow k x).symm⟩) c
  let invF : Quotient (Equiv.Perm.SameCycle.setoid p) →
      Option (Quotient (Equiv.Perm.SameCycle.setoid q)) :=
    Quotient.lift
      (fun x : X ↦ if h : p.SameCycle x a then none else some (Quotient.mk _ ⟨x, h⟩))
      (fun x y hxy ↦ by
        by_cases hx : p.SameCycle x a
        · have hy : p.SameCycle y a := hxy.symm.trans hx
          simp [hx, hy]
        · have hy : ¬ p.SameCycle y a := fun h ↦ hx (hxy.trans h)
          simp only [hx, hy, ↓reduceDIte, Option.some.injEq]
          rcases hxy with ⟨k, rfl⟩
          exact Quotient.sound ⟨k, Subtype.ext (hpow k ⟨x, hx⟩)⟩)
  refine Fintype.card_congr
    { toFun := toF
      invFun := invF
      left_inv := fun o ↦ by
        cases o with
        | none => simp [toF, invF, Equiv.Perm.SameCycle.rfl]
        | some c =>
          induction c using Quotient.ind with
          | _ x =>
            change (if h : p.SameCycle x.1 a then none
              else some (Quotient.mk (Equiv.Perm.SameCycle.setoid q) ⟨x.1, h⟩)) = _
            have hx : ¬ p.SameCycle x.1 a := x.2
            simp only [hx, ↓reduceDIte]; rfl
      right_inv := fun c ↦ by
        induction c using Quotient.ind with
        | _ x =>
          by_cases hx : p.SameCycle x a
          · simp only [invF, Quotient.lift_mk, hx, ↓reduceDIte, toF]
            exact Quotient.sound hx.symm
          · simp only [invF, Quotient.lift_mk, hx, ↓reduceDIte]; rfl }

lemma noIsolated_of_connected {V D : Type*} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq D] (M : CombMap V D)
    (hconn : M.toSimpleGraph.Connected) (h2 : 2 ≤ Fintype.card V) :
    ∀ v : V, ∃ d : D, M.src d = v := by
  intro v
  have hex : ∃ w : V, w ≠ v := by
    by_contra h
    push Not at h
    let _ : Subsingleton V := ⟨fun a b ↦ (h a).trans (h b).symm⟩
    have := (Fintype.card_le_one_iff_subsingleton (α := V)).mpr inferInstance
    omega
  obtain ⟨w, hw⟩ := hex
  obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact absurd rfl hw
  | cons hadj _ =>
    rw [M.toSimpleGraph_adj] at hadj
    rcases hadj with ⟨_, d, hs, _⟩
    exact ⟨d, hs⟩

lemma euler_of_connected_planar {V D : Type*} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq D] (M : CombMap V D)
    (hP : M.IsPlanar) (hconn : M.toSimpleGraph.Connected) (h2 : 2 ≤ Fintype.card V) :
    Fintype.card V + cmPermOrb M.φ = M.numEdges + 2 := by
  have hiso : M.numIsolated = 0 :=
    M.numIsolated_eq_zero_of_forall (noIsolated_of_connected M hconn h2)
  have hF : M.numFaces = cmPermOrb M.φ := by
    change cmPermOrb M.φ + M.numIsolated = cmPermOrb M.φ; rw [hiso, add_zero]
  have hcc : M.numComps = 1 := M.numComps_eq_one_of_connected hconn
  rw [M.isPlanar_iff, M.eulerChar_def, hcc, hF] at hP
  omega

lemma isPlanar_of_connected_euler {V D : Type*} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq D] (M : CombMap V D)
    (hconn : M.toSimpleGraph.Connected) (hno : ∀ v : V, ∃ d : D, M.src d = v)
    (heul : Fintype.card V + cmPermOrb M.φ = M.numEdges + 2) :
    M.IsPlanar := by
  have hiso : M.numIsolated = 0 := M.numIsolated_eq_zero_of_forall hno
  have hF : M.numFaces = cmPermOrb M.φ := by
    change cmPermOrb M.φ + M.numIsolated = cmPermOrb M.φ; rw [hiso, add_zero]
  have hcc : M.numComps = 1 := M.numComps_eq_one_of_connected hconn
  rw [M.isPlanar_iff, M.eulerChar_def, hcc, hF]
  omega

/-- Helper for `σ'` transitivity on a vertex where one dart `d_del` was deleted and its
`σ`-predecessor `d_pre = σ⁻¹ d_del` stays in the remaining set: every remaining dart at that vertex
reaches `d_pre` by `M.σ` steps without leaving the remaining set or passing through `d_pre`
prematurely. -/
lemma reach_pred_avoid {V D : Type*} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq D] (M : CombMap V D)
    {d_del : D} {S : D → Prop}
    (hdel_nmem : ¬ S d_del) (hS_vert : ∀ d : D, M.src d = M.src d_del → d ≠ d_del → S d)
    {x : D} (hx_src : M.src x = M.src d_del) (hx_mem : S x) :
    ∃ k : ℕ, (M.σ ^ k) x = M.σ.symm d_del ∧
      ∀ j < k, (M.σ ^ j) x ≠ M.σ.symm d_del ∧ (M.σ ^ j) x ≠ d_del ∧ S ((M.σ ^ j) x) := by
  classical
  have hpre_src : M.src (M.σ.symm d_del) = M.src d_del := by
    have := M.src_σ (M.σ.symm d_del); rw [M.σ.apply_symm_apply] at this; exact this.symm
  obtain ⟨n, hn⟩ := M.σ_trans x (M.σ.symm d_del) (hx_src.trans hpre_src.symm)
  have hex : ∃ k : ℕ, (M.σ ^ k) x = M.σ.symm d_del := ⟨n, hn⟩
  let m := Nat.find hex
  have hm : (M.σ ^ m) x = M.σ.symm d_del := Nat.find_spec hex
  refine ⟨m, hm, fun j hjm ↦ ?_⟩
  have hne_pre : (M.σ ^ j) x ≠ M.σ.symm d_del := Nat.find_min hex hjm
  have hne_del : (M.σ ^ j) x ≠ d_del := by
    cases j with
    | zero => exact fun h ↦ hdel_nmem (h ▸ hx_mem)
    | succ r =>
      intro h
      rw [pow_succ', Equiv.Perm.mul_apply] at h
      have hpre' : (M.σ ^ r) x = M.σ.symm d_del := by
        apply M.σ.injective; rw [M.σ.apply_symm_apply]; exact h
      exact Nat.find_min hex (show r < m by omega) hpre'
  exact ⟨hne_pre, hne_del, hS_vert _ (by rw [M.src_σ_pow, hx_src]) hne_del⟩

/-! ### Section 2: Gluing Along an Outer Edge (`exists_glueAlongEdge`) -/

/-- Glue two connected simple planar maps `M₁` (with outer face cycle `x₁ :: y₁ :: A`) and `M₂`
(with outer face cycle `y₂ :: x₂ :: B`) along the shared edge `x — y`, yielding a connected simple
planar map on `V₁ ⊕ {v : V₂ // v ≠ x₂ ∧ v ≠ y₂}` with merged outer face cycle
`Sum.inl x₁ :: B.map toV ++ Sum.inl y₁ :: A.map Sum.inl`. -/
theorem exists_glueAlongEdge
    {V₁ : Type u₁} {V₂ : Type u₂} {D₁ : Type v₁} {D₂ : Type v₂}
    [Fintype V₁] [Fintype V₂] [Fintype D₁] [Fintype D₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq D₁] [DecidableEq D₂]
    (M₁ : CombMap V₁ D₁) (M₂ : CombMap V₂ D₂)
    (hP₁ : M₁.IsPlanar) (hS₁ : M₁.IsSimple) (hconn₁ : M₁.toSimpleGraph.Connected)
    (hP₂ : M₂.IsPlanar) (hS₂ : M₂.IsSimple) (hconn₂ : M₂.toSimpleGraph.Connected)
    {x₁ y₁ : V₁} {A : List V₁} {d₁ : D₁}
    (hA : 1 ≤ A.length) (hnd₁ : (x₁ :: y₁ :: A).Nodup)
    (hfc₁ : M₁.IsFaceCycleAt (x₁ :: y₁ :: A) d₁)
    {x₂ y₂ : V₂} {B : List V₂} {d₂ : D₂}
    (hB : 1 ≤ B.length) (hnd₂ : (y₂ :: x₂ :: B).Nodup)
    (hfc₂ : M₂.IsFaceCycleAt (y₂ :: x₂ :: B) d₂) :
    let V := V₁ ⊕ {v : V₂ // v ≠ x₂ ∧ v ≠ y₂}
    let toV : V₂ → V := fun v ↦
      if hx : v = x₂ then Sum.inl x₁
      else if hy : v = y₂ then Sum.inl y₁
      else Sum.inr ⟨v, hx, hy⟩
    ∃ (D : Type (max v₁ v₂)) (_ : Fintype D) (_ : DecidableEq D) (M : CombMap V D),
      M.IsPlanar ∧ M.IsSimple ∧ M.toSimpleGraph.Connected ∧
      M.HasFaceCycle (Sum.inl x₁ :: B.map toV ++ Sum.inl y₁ :: A.map Sum.inl) ∧
      ∀ a b : V, M.toSimpleGraph.Adj a b ↔
        match a, b with
        | Sum.inl u, Sum.inl w => M₁.toSimpleGraph.Adj u w
        | Sum.inr u, Sum.inr w => M₂.toSimpleGraph.Adj u.1 w.1
        | Sum.inl u, Sum.inr w =>
          (u = x₁ ∧ M₂.toSimpleGraph.Adj x₂ w.1) ∨ (u = y₁ ∧ M₂.toSimpleGraph.Adj y₂ w.1)
        | Sum.inr u, Sum.inl w =>
          (w = x₁ ∧ M₂.toSimpleGraph.Adj u.1 x₂) ∨ (w = y₁ ∧ M₂.toSimpleGraph.Adj u.1 y₂) := by
  intro V toV
  have h3₁ : 3 ≤ (x₁ :: y₁ :: A).length := by simp; omega
  have h3₂ : 3 ≤ (y₂ :: x₂ :: B).length := by simp; omega
  have hxy₁ : x₁ ≠ y₁ := by
    have := List.nodup_cons.mp hnd₁; exact fun h ↦ this.1 (by simp [h])
  have hxy₂ : x₂ ≠ y₂ := by
    have := List.nodup_cons.mp hnd₂; exact fun h ↦ this.1 (by simp [h])
  have hsrc₁ : M₁.src d₁ = x₁ := by
    simpa [pow_zero] using hfc₁.2 ⟨0, by omega⟩
  have htgt₁ : M₁.tgt d₁ = y₁ := by
    have := hfc₁.2 ⟨1, by omega⟩; rw [pow_one, M₁.src_φ] at this; exact this
  have hsrc₂ : M₂.src d₂ = y₂ := by
    simpa [pow_zero] using hfc₂.2 ⟨0, by omega⟩
  have htgt₂ : M₂.tgt d₂ = x₂ := by
    have := hfc₂.2 ⟨1, by omega⟩; rw [pow_one, M₂.src_φ] at this; exact this
  have hα₁_nf : M₁.faceOf (M₁.α d₁) ≠ M₁.faceOf d₁ := by
    simpa using hfc₁.α_not_sameFace h3₁ hnd₁ ⟨0, by omega⟩
  have hα₂_nf : M₂.faceOf (M₂.α d₂) ≠ M₂.faceOf d₂ := by
    simpa using hfc₂.α_not_sameFace h3₂ hnd₂ ⟨0, by omega⟩
  have hφ₁_ne : M₁.φ d₁ ≠ d₁ := fun h ↦ hxy₁ (by rw [← hsrc₁, ← htgt₁, ← M₁.src_φ, h])
  have hφ₂_ne : M₂.φ d₂ ≠ d₂ := fun h ↦ hxy₂.symm (by rw [← hsrc₂, ← htgt₂, ← M₂.src_φ, h])
  have hpre₁_ne : M₁.φ.symm d₁ ≠ d₁ := fun h ↦ hφ₁_ne (by
    have := congrArg M₁.φ h; rw [M₁.φ.apply_symm_apply] at this; exact this.symm)
  have hpre₂_ne : M₂.φ.symm d₂ ≠ d₂ := fun h ↦ hφ₂_ne (by
    have := congrArg M₂.φ h; rw [M₂.φ.apply_symm_apply] at this; exact this.symm)
  have hα₁_ne_pre : M₁.α d₁ ≠ M₁.φ.symm d₁ := fun h ↦ hα₁_nf (by
    rw [h, ← M₁.faceOf_φ, M₁.φ.apply_symm_apply])
  have hα₂_ne_pre : M₂.α d₂ ≠ M₂.φ.symm d₂ := fun h ↦ hα₂_nf (by
    rw [h, ← M₂.faceOf_φ, M₂.φ.apply_symm_apply])
  have hσ₁_ne : M₁.σ.symm d₁ ≠ d₁ := fun h ↦ by
    have h1 : M₁.φ.symm d₁ = M₁.α d₁ := by
      apply M₁.φ.injective; rw [M₁.φ.apply_symm_apply, M₁.φ_apply, M₁.α_invol]
      have := congrArg M₁.σ h; rw [M₁.σ.apply_symm_apply] at this; exact this
    exact hα₁_ne_pre h1.symm
  have hσ₂_ne : M₂.σ.symm d₂ ≠ d₂ := fun h ↦ by
    have h1 : M₂.φ.symm d₂ = M₂.α d₂ := by
      apply M₂.φ.injective; rw [M₂.φ.apply_symm_apply, M₂.φ_apply, M₂.α_invol]
      have := congrArg M₂.σ h; rw [M₂.σ.apply_symm_apply] at this; exact this
    exact hα₂_ne_pre h1.symm
  have htoV_x : toV x₂ = Sum.inl x₁ := by simp [toV]
  have htoV_y : toV y₂ = Sum.inl y₁ := by simp [toV, hxy₂.symm]
  have htoV_inr : ∀ (v : V₂) (w : {v : V₂ // v ≠ x₂ ∧ v ≠ y₂}),
      toV v = Sum.inr w ↔ v = w.1 := fun v w ↦ by
    constructor
    · intro h
      by_cases h1 : v = x₂
      · simp [toV, h1] at h
      · by_cases h2 : v = y₂
        · subst h2; rw [htoV_y] at h; simp at h
        · simp only [toV, h1, h2, ↓reduceDIte] at h
          exact congrArg Subtype.val (Sum.inr.inj h)
    · rintro rfl; simp [toV, w.2.1, w.2.2]
  have htoV_inl : ∀ (v : V₂) (u : V₁),
      toV v = Sum.inl u ↔ (v = x₂ ∧ u = x₁) ∨ (v = y₂ ∧ u = y₁) := fun v u ↦ by
    constructor
    · intro h
      by_cases h1 : v = x₂
      · subst h1; rw [htoV_x] at h; exact Or.inl ⟨rfl, (Sum.inl.inj h).symm⟩
      · by_cases h2 : v = y₂
        · subst h2; rw [htoV_y] at h; exact Or.inr ⟨rfl, (Sum.inl.inj h).symm⟩
        · simp [toV, h1, h2] at h
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact htoV_x
      · exact htoV_y
  have htoV_inj : Function.Injective toV := fun a b hab ↦ by
    by_cases ha1 : a = x₂
    · rw [ha1, htoV_x] at hab
      rcases (htoV_inl b x₁).mp hab.symm with ⟨rfl, _⟩ | ⟨_, h⟩
      · exact ha1
      · exact absurd h hxy₁
    · by_cases ha2 : a = y₂
      · rw [ha2, htoV_y] at hab
        rcases (htoV_inl b y₁).mp hab.symm with ⟨_, h⟩ | ⟨rfl, _⟩
        · exact absurd h hxy₁.symm
        · exact ha2
      · have h1 : toV b = Sum.inr ⟨a, ha1, ha2⟩ := hab.symm.trans (by simp [toV, ha1, ha2])
        exact ((htoV_inr b ⟨a, ha1, ha2⟩).mp h1).symm
  let D₁' := {d : D₁ // d ≠ d₁}
  let D₂' := {e : D₂ // e ≠ d₂}
  let D := ULift.{max v₁ v₂} D₁' ⊕ ULift.{max v₁ v₂} D₂'
  let p₁ : D₁' := ⟨M₁.α d₁, M₁.α_ne d₁⟩
  let q₂ : D₂' := ⟨M₂.α d₂, M₂.α_ne d₂⟩
  let a₁ : D₁' := ⟨M₁.φ d₁, hφ₁_ne⟩
  let b₂ : D₂' := ⟨M₂.φ d₂, hφ₂_ne⟩
  let mk₁ : D₁' → D := fun x ↦ Sum.inl (ULift.up x)
  let mk₂ : D₂' → D := fun y ↦ Sum.inr (ULift.up y)
  have hα₁_sub : ∀ {x : D₁'}, x ≠ p₁ → M₁.α x.1 ≠ d₁ := fun h heq ↦
    h (Subtype.ext (M₁.α.injective (by rw [M₁.α_invol]; exact heq)))
  have hα₂_sub : ∀ {y : D₂'}, y ≠ q₂ → M₂.α y.1 ≠ d₂ := fun h heq ↦
    h (Subtype.ext (M₂.α.injective (by rw [M₂.α_invol]; exact heq)))
  let α' : Equiv.Perm D :=
    { toFun := fun z ↦ match z with
        | Sum.inl ⟨x⟩ => if h : x = p₁ then mk₂ q₂ else mk₁ ⟨M₁.α x.1, hα₁_sub h⟩
        | Sum.inr ⟨y⟩ => if h : y = q₂ then mk₁ p₁ else mk₂ ⟨M₂.α y.1, hα₂_sub h⟩
      invFun := fun z ↦ match z with
        | Sum.inl ⟨x⟩ => if h : x = p₁ then mk₂ q₂ else mk₁ ⟨M₁.α x.1, hα₁_sub h⟩
        | Sum.inr ⟨y⟩ => if h : y = q₂ then mk₁ p₁ else mk₂ ⟨M₂.α y.1, hα₂_sub h⟩
      left_inv := fun z ↦ by
        cases z with
        | inl x =>
          rcases x with ⟨x⟩
          by_cases h : x = p₁
          · subst h; simp [mk₁, mk₂]
          · simp only [h, ↓reduceDIte, mk₁]
            have hne : (⟨M₁.α x.1, hα₁_sub h⟩ : D₁') ≠ p₁ :=
              fun heq ↦ x.2 (M₁.α.injective (congrArg Subtype.val heq))
            simp [hne, M₁.α_invol]
        | inr y =>
          rcases y with ⟨y⟩
          by_cases h : y = q₂
          · subst h; simp [mk₁, mk₂]
          · simp only [h, ↓reduceDIte, mk₂]
            have hne : (⟨M₂.α y.1, hα₂_sub h⟩ : D₂') ≠ q₂ :=
              fun heq ↦ y.2 (M₂.α.injective (congrArg Subtype.val heq))
            simp [hne, M₂.α_invol]
      right_inv := fun z ↦ by
        cases z with
        | inl x =>
          rcases x with ⟨x⟩
          by_cases h : x = p₁
          · subst h; simp [mk₁, mk₂]
          · simp only [h, ↓reduceDIte, mk₁]
            have hne : (⟨M₁.α x.1, hα₁_sub h⟩ : D₁') ≠ p₁ :=
              fun heq ↦ x.2 (M₁.α.injective (congrArg Subtype.val heq))
            simp [hne, M₁.α_invol]
        | inr y =>
          rcases y with ⟨y⟩
          by_cases h : y = q₂
          · subst h; simp [mk₁, mk₂]
          · simp only [h, ↓reduceDIte, mk₂]
            have hne : (⟨M₂.α y.1, hα₂_sub h⟩ : D₂') ≠ q₂ :=
              fun heq ↦ y.2 (M₂.α.injective (congrArg Subtype.val heq))
            simp [hne, M₂.α_invol] }
  let φ₁' : Equiv.Perm (ULift.{max v₁ v₂} D₁') :=
    Equiv.ulift.trans ((delPt M₁.φ d₁).trans Equiv.ulift.symm)
  let φ₂' : Equiv.Perm (ULift.{max v₁ v₂} D₂') :=
    Equiv.ulift.trans ((delPt M₂.φ d₂).trans Equiv.ulift.symm)
  let φ' : Equiv.Perm D :=
    Equiv.swap (mk₁ a₁) (mk₂ b₂) * Equiv.Perm.sumCongr φ₁' φ₂'
  let σ' : Equiv.Perm D := φ' * α'
  let src' : D → V := fun z ↦ match z with
    | Sum.inl ⟨x⟩ => Sum.inl (M₁.src x.1)
    | Sum.inr ⟨y⟩ => toV (M₂.src y.1)
  have hφ₁_val : ∀ x : D₁', (delPt M₁.φ d₁ x).1 =
      if M₁.φ x.1 = d₁ then M₁.φ d₁ else M₁.φ x.1 := fun x ↦ by
    change skipPt M₁.φ d₁ x.1 = _; exact skipPt_apply_of_ne M₁.φ x.2
  have hφ₂_val : ∀ y : D₂', (delPt M₂.φ d₂ y).1 =
      if M₂.φ y.1 = d₂ then M₂.φ d₂ else M₂.φ y.1 := fun y ↦ by
    change skipPt M₂.φ d₂ y.1 = _; exact skipPt_apply_of_ne M₂.φ y.2
  have hφ'_inl : ∀ x : D₁', φ' (mk₁ x) =
      if M₁.φ x.1 = d₁ then mk₂ b₂ else mk₁ (delPt M₁.φ d₁ x) := fun x ↦ by
    change Equiv.swap (mk₁ a₁) (mk₂ b₂) (mk₁ (delPt M₁.φ d₁ x)) = _
    by_cases h : M₁.φ x.1 = d₁
    · have heq : delPt M₁.φ d₁ x = a₁ := Subtype.ext (by simp [hφ₁_val, h, a₁])
      simp [heq, h]
    · have hne : delPt M₁.φ d₁ x ≠ a₁ := fun heq ↦ by
        have hv : M₁.φ x.1 = M₁.φ d₁ := by
          have hval := congrArg Subtype.val heq
          simp only [hφ₁_val, h, ↓reduceIte] at hval; exact hval
        exact x.2 (M₁.φ.injective hv)
      simp only [h, ↓reduceIte]
      exact Equiv.swap_apply_of_ne_of_ne
        (fun h' ↦ hne (ULift.up.inj (Sum.inl.inj h'))) (by simp [mk₁, mk₂])
  have hφ'_inr : ∀ y : D₂', φ' (mk₂ y) =
      if M₂.φ y.1 = d₂ then mk₁ a₁ else mk₂ (delPt M₂.φ d₂ y) := fun y ↦ by
    change Equiv.swap (mk₁ a₁) (mk₂ b₂) (mk₂ (delPt M₂.φ d₂ y)) = _
    by_cases h : M₂.φ y.1 = d₂
    · have heq : delPt M₂.φ d₂ y = b₂ := Subtype.ext (by simp [hφ₂_val, h, b₂])
      simp [heq, h]
    · have hne : delPt M₂.φ d₂ y ≠ b₂ := fun heq ↦ by
        have hv : M₂.φ y.1 = M₂.φ d₂ := by
          have hval := congrArg Subtype.val heq
          simp only [hφ₂_val, h, ↓reduceIte] at hval; exact hval
        exact y.2 (M₂.φ.injective hv)
      simp only [h, ↓reduceIte]
      exact Equiv.swap_apply_of_ne_of_ne
        (by simp [mk₁, mk₂]) (fun h' ↦ hne (ULift.up.inj (Sum.inr.inj h')))
  have hσ'_p₁ : σ' (mk₁ p₁) = mk₂ ⟨M₂.σ d₂, fun h ↦ hσ₂_ne (by
      apply M₂.σ.injective; rw [M₂.σ.apply_symm_apply]; exact h.symm)⟩ := by
    change φ' (α' (mk₁ p₁)) = _
    have hα : α' (mk₁ p₁) = mk₂ q₂ := by simp [α', mk₁, mk₂]
    rw [hα, hφ'_inr q₂]
    have hne : M₂.φ q₂.1 ≠ d₂ := fun h ↦ hα₂_ne_pre (by
      apply M₂.φ.injective; rw [M₂.φ.apply_symm_apply]; exact h)
    simp only [hne, ↓reduceIte]
    exact congrArg mk₂ (Subtype.ext (by
      simp only [hφ₂_val, hne, ↓reduceIte]
      exact M₂.φ_apply (M₂.α d₂) |>.trans (by rw [M₂.α_invol])))
  have hσ'_q₂ : σ' (mk₂ q₂) = mk₁ ⟨M₁.σ d₁, fun h ↦ hσ₁_ne (by
      apply M₁.σ.injective; rw [M₁.σ.apply_symm_apply]; exact h.symm)⟩ := by
    change φ' (α' (mk₂ q₂)) = _
    have hα : α' (mk₂ q₂) = mk₁ p₁ := by simp [α', mk₁, mk₂]
    rw [hα, hφ'_inl p₁]
    have hne : M₁.φ p₁.1 ≠ d₁ := fun h ↦ hα₁_ne_pre (by
      apply M₁.φ.injective; rw [M₁.φ.apply_symm_apply]; exact h)
    simp only [hne, ↓reduceIte]
    exact congrArg mk₁ (Subtype.ext (by
      simp only [hφ₁_val, hne, ↓reduceIte]
      exact M₁.φ_apply (M₁.α d₁) |>.trans (by rw [M₁.α_invol])))
  have hσ₁_sub : ∀ {x : D₁'}, x.1 ≠ M₁.σ.symm d₁ → M₁.σ x.1 ≠ d₁ := fun h heq ↦
    h (M₁.σ.injective (by rw [M₁.σ.apply_symm_apply]; exact heq))
  have hσ₂_sub : ∀ {y : D₂'}, y.1 ≠ M₂.σ.symm d₂ → M₂.σ y.1 ≠ d₂ := fun h heq ↦
    h (M₂.σ.injective (by rw [M₂.σ.apply_symm_apply]; exact heq))
  have hσ'_inl_pre : σ' (mk₁ ⟨M₁.σ.symm d₁, hσ₁_ne⟩) = mk₂ b₂ := by
    have hnp : (⟨M₁.σ.symm d₁, hσ₁_ne⟩ : D₁') ≠ p₁ := fun heq ↦ hxy₁ (by
      have hv : M₁.σ.symm d₁ = M₁.α d₁ := congrArg Subtype.val heq
      have h1 := M₁.src_σ (M₁.σ.symm d₁)
      rw [M₁.σ.apply_symm_apply, hsrc₁, hv, M₁.src_α, htgt₁] at h1; exact h1)
    change φ' (α' (mk₁ ⟨M₁.σ.symm d₁, hσ₁_ne⟩)) = _
    have hα : α' (mk₁ ⟨M₁.σ.symm d₁, hσ₁_ne⟩) = mk₁ ⟨M₁.α (M₁.σ.symm d₁), hα₁_sub hnp⟩ := by
      simp [α', mk₁, hnp]
    rw [hα, hφ'_inl]
    have hφeq : M₁.φ (M₁.α (M₁.σ.symm d₁)) = d₁ := by
      rw [M₁.φ_apply, M₁.α_invol, M₁.σ.apply_symm_apply]
    simp [hφeq]
  have hσ'_inl_gen : ∀ (x : D₁'), x ≠ p₁ → (hs : x.1 ≠ M₁.σ.symm d₁) →
      σ' (mk₁ x) = mk₁ ⟨M₁.σ x.1, hσ₁_sub hs⟩ := fun x hxp hs ↦ by
    change φ' (α' (mk₁ x)) = _
    have hα : α' (mk₁ x) = mk₁ ⟨M₁.α x.1, hα₁_sub hxp⟩ := by simp [α', mk₁, hxp]
    rw [hα, hφ'_inl]
    have hφeq : M₁.φ (M₁.α x.1) = M₁.σ x.1 := by rw [M₁.φ_apply, M₁.α_invol]
    have hns : M₁.σ x.1 ≠ d₁ := hσ₁_sub hs
    simp only [hφeq, hns, ↓reduceIte]
    exact congrArg mk₁ (Subtype.ext (by simp only [hφ₁_val, hφeq, hns, ↓reduceIte]))
  have hσ'_inr_pre : σ' (mk₂ ⟨M₂.σ.symm d₂, hσ₂_ne⟩) = mk₁ a₁ := by
    have hnq : (⟨M₂.σ.symm d₂, hσ₂_ne⟩ : D₂') ≠ q₂ := fun heq ↦ hxy₂.symm (by
      have hv : M₂.σ.symm d₂ = M₂.α d₂ := congrArg Subtype.val heq
      have h2 := M₂.src_σ (M₂.σ.symm d₂)
      rw [M₂.σ.apply_symm_apply, hsrc₂, hv, M₂.src_α, htgt₂] at h2; exact h2)
    change φ' (α' (mk₂ ⟨M₂.σ.symm d₂, hσ₂_ne⟩)) = _
    have hα : α' (mk₂ ⟨M₂.σ.symm d₂, hσ₂_ne⟩) = mk₂ ⟨M₂.α (M₂.σ.symm d₂), hα₂_sub hnq⟩ := by
      simp [α', mk₂, hnq]
    rw [hα, hφ'_inr]
    have hφeq : M₂.φ (M₂.α (M₂.σ.symm d₂)) = d₂ := by
      rw [M₂.φ_apply, M₂.α_invol, M₂.σ.apply_symm_apply]
    simp [hφeq]
  have hσ'_inr_gen : ∀ (y : D₂'), y ≠ q₂ → (hs : y.1 ≠ M₂.σ.symm d₂) →
      σ' (mk₂ y) = mk₂ ⟨M₂.σ y.1, hσ₂_sub hs⟩ := fun y hyq hs ↦ by
    change φ' (α' (mk₂ y)) = _
    have hα : α' (mk₂ y) = mk₂ ⟨M₂.α y.1, hα₂_sub hyq⟩ := by simp [α', mk₂, hyq]
    rw [hα, hφ'_inr]
    have hφeq : M₂.φ (M₂.α y.1) = M₂.σ y.1 := by rw [M₂.φ_apply, M₂.α_invol]
    have hns : M₂.σ y.1 ≠ d₂ := hσ₂_sub hs
    simp only [hφeq, hns, ↓reduceIte]
    exact congrArg mk₂ (Subtype.ext (by simp only [hφ₂_val, hφeq, hns, ↓reduceIte]))
  have hsrc_σ' : ∀ z : D, src' (σ' z) = src' z := fun z ↦ by
    cases z with
    | inl x =>
      rcases x with ⟨x⟩
      by_cases hxp : x = p₁
      · subst hxp
        rw [show Sum.inl (ULift.up p₁) = mk₁ p₁ from rfl, hσ'_p₁]
        change toV (M₂.src (M₂.σ d₂)) = Sum.inl (M₁.src (M₁.α d₁))
        rw [M₂.src_σ, hsrc₂, htoV_y, M₁.src_α, htgt₁]
      · by_cases hs : x.1 = M₁.σ.symm d₁
        · have hx_eq : x = ⟨M₁.σ.symm d₁, hσ₁_ne⟩ := Subtype.ext hs
          rw [hx_eq, show Sum.inl (ULift.up ⟨M₁.σ.symm d₁, hσ₁_ne⟩) =
            mk₁ ⟨M₁.σ.symm d₁, hσ₁_ne⟩ from rfl, hσ'_inl_pre]
          change toV (M₂.src (M₂.φ d₂)) = Sum.inl (M₁.src (M₁.σ.symm d₁))
          rw [M₂.src_φ, htgt₂, htoV_x]
          have h1 := M₁.src_σ (M₁.σ.symm d₁); rw [M₁.σ.apply_symm_apply, hsrc₁] at h1
          exact congrArg Sum.inl h1
        · rw [show Sum.inl (ULift.up x) = mk₁ x from rfl, hσ'_inl_gen x hxp hs]
          exact congrArg Sum.inl (M₁.src_σ x.1)
    | inr y =>
      rcases y with ⟨y⟩
      by_cases hyq : y = q₂
      · subst hyq
        rw [show Sum.inr (ULift.up q₂) = mk₂ q₂ from rfl, hσ'_q₂]
        change Sum.inl (M₁.src (M₁.σ d₁)) = toV (M₂.src (M₂.α d₂))
        rw [M₁.src_σ, hsrc₁, M₂.src_α, htgt₂, htoV_x]
      · by_cases hs : y.1 = M₂.σ.symm d₂
        · have hy_eq : y = ⟨M₂.σ.symm d₂, hσ₂_ne⟩ := Subtype.ext hs
          rw [hy_eq, show Sum.inr (ULift.up ⟨M₂.σ.symm d₂, hσ₂_ne⟩) =
            mk₂ ⟨M₂.σ.symm d₂, hσ₂_ne⟩ from rfl, hσ'_inr_pre]
          change Sum.inl (M₁.src (M₁.φ d₁)) = toV (M₂.src (M₂.σ.symm d₂))
          rw [M₁.src_φ, htgt₁]
          have h2 := M₂.src_σ (M₂.σ.symm d₂); rw [M₂.σ.apply_symm_apply, hsrc₂] at h2
          rw [← h2, htoV_y]
        · rw [show Sum.inr (ULift.up y) = mk₂ y from rfl, hσ'_inr_gen y hyq hs]
          exact congrArg toV (M₂.src_σ y.1)
  have hσ'_trans : ∀ z₁ z₂ : D, src' z₁ = src' z₂ → ∃ n : ℕ, (σ' ^ n) z₁ = z₂ := by
    have hreach_x2 : ∀ y : D₂', M₂.src y.1 = x₂ →
        σ'.SameCycle (mk₂ y) (mk₂ q₂) := by
      intro y hy
      have hsrc_q2 : M₂.src q₂.1 = x₂ := by rw [M₂.src_α, htgt₂]
      obtain ⟨n, hn⟩ := M₂.σ_trans y.1 q₂.1 (hy.trans hsrc_q2.symm)
      classical
      let m := Nat.find (⟨n, hn⟩ : ∃ r : ℕ, (M₂.σ ^ r) y.1 = q₂.1)
      have hm : (M₂.σ ^ m) y.1 = q₂.1 :=
        Nat.find_spec (⟨n, hn⟩ : ∃ r : ℕ, (M₂.σ ^ r) y.1 = q₂.1)
      have hpow2 : ∀ j ≤ m, ∃ hj : (M₂.σ ^ j) y.1 ≠ d₂,
          (σ' ^ j) (mk₂ y) = mk₂ ⟨(M₂.σ ^ j) y.1, hj⟩ := by
        intro j hj
        induction j with
        | zero => exact ⟨y.2, rfl⟩
        | succ j ih =>
          obtain ⟨hj', hstep⟩ := ih (Nat.le_of_succ_le hj)
          have hnq : (⟨(M₂.σ ^ j) y.1, hj'⟩ : D₂') ≠ q₂ := fun heq ↦
            Nat.find_min (⟨n, hn⟩ : ∃ r : ℕ, (M₂.σ ^ r) y.1 = q₂.1) hj (congrArg Subtype.val heq)
          have hns : (M₂.σ ^ j) y.1 ≠ M₂.σ.symm d₂ := fun heq ↦ hxy₂ (by
            have h1 := M₂.src_σ_pow j y.1
            rw [heq, hy] at h1
            have h2 := M₂.src_σ (M₂.σ.symm d₂); rw [M₂.σ.apply_symm_apply, hsrc₂] at h2
            exact h1.symm.trans h2.symm)
          have hnd : (M₂.σ ^ (j + 1)) y.1 ≠ d₂ := by
            rw [pow_succ', Equiv.Perm.mul_apply]; exact hσ₂_sub (y := ⟨_, hj'⟩) hns
          refine ⟨hnd, ?_⟩
          rw [pow_succ', Equiv.Perm.mul_apply, hstep, hσ'_inr_gen _ hnq hns]
          exact congrArg mk₂ (Subtype.ext (by
            change M₂.σ ((M₂.σ ^ j) y.1) = (M₂.σ ^ (j + 1)) y.1
            rw [pow_succ', Equiv.Perm.mul_apply]))
      obtain ⟨hm', hpow_m⟩ := hpow2 m le_rfl
      exact ⟨(m : ℤ), by rw [zpow_natCast, hpow_m]; exact congrArg mk₂ (Subtype.ext hm)⟩
    have hreach_x1 : ∀ x : D₁', M₁.src x.1 = x₁ →
        σ'.SameCycle (mk₁ x) (mk₂ q₂) := by
      intro x hx
      obtain ⟨k, hk, hall⟩ := reach_pred_avoid M₁ (d_del := d₁) (S := fun d ↦ d ≠ d₁)
        (by simp) (fun _ _ h ↦ h) (hx.trans hsrc₁.symm) x.2
      have hpow : ∀ j ≤ k, ∃ hj : (M₁.σ ^ j) x.1 ≠ d₁,
          (σ' ^ j) (mk₁ x) = mk₁ ⟨(M₁.σ ^ j) x.1, hj⟩ := by
        intro j hj
        induction j with
        | zero => exact ⟨x.2, rfl⟩
        | succ j ih =>
          obtain ⟨hj', hstep⟩ := ih (Nat.le_of_succ_le hj)
          have hinfo := hall j hj
          have hnp : (⟨(M₁.σ ^ j) x.1, hj'⟩ : D₁') ≠ p₁ := fun heq ↦ hxy₁ (by
            have heqv : (M₁.σ ^ j) x.1 = M₁.α d₁ := congrArg Subtype.val heq
            have hsrc_p : M₁.src ((M₁.σ ^ j) x.1) = y₁ := by rw [heqv, M₁.src_α, htgt₁]
            rw [M₁.src_σ_pow, hx] at hsrc_p; exact hsrc_p)
          have hnd : (M₁.σ ^ (j + 1)) x.1 ≠ d₁ := by
            rw [pow_succ', Equiv.Perm.mul_apply]; exact hσ₁_sub (x := ⟨_, hj'⟩) hinfo.1
          refine ⟨hnd, ?_⟩
          rw [pow_succ', Equiv.Perm.mul_apply, hstep, hσ'_inl_gen _ hnp hinfo.1]
          exact congrArg mk₁ (Subtype.ext (by
            change M₁.σ ((M₁.σ ^ j) x.1) = (M₁.σ ^ (j + 1)) x.1
            rw [pow_succ', Equiv.Perm.mul_apply]))
      obtain ⟨hk', hpow_k⟩ := hpow k le_rfl
      have hsc1 : σ'.SameCycle (mk₁ x) (mk₁ ⟨M₁.σ.symm d₁, hσ₁_ne⟩) :=
        ⟨(k : ℤ), by rw [zpow_natCast, hpow_k]; exact congrArg mk₁ (Subtype.ext hk)⟩
      have hsc2 : σ'.SameCycle (mk₁ ⟨M₁.σ.symm d₁, hσ₁_ne⟩) (mk₂ b₂) :=
        ⟨1, by simpa using hσ'_inl_pre⟩
      exact hsc1.trans (hsc2.trans (hreach_x2 b₂ (by rw [M₂.src_φ, htgt₂])))
    have hreach_y1 : ∀ x : D₁', M₁.src x.1 = y₁ →
        σ'.SameCycle (mk₁ x) (mk₁ p₁) := by
      intro x hx
      have hsrc_p1 : M₁.src p₁.1 = y₁ := by rw [M₁.src_α, htgt₁]
      obtain ⟨n, hn⟩ := M₁.σ_trans x.1 p₁.1 (hx.trans hsrc_p1.symm)
      classical
      let m := Nat.find (⟨n, hn⟩ : ∃ r : ℕ, (M₁.σ ^ r) x.1 = p₁.1)
      have hm : (M₁.σ ^ m) x.1 = p₁.1 :=
        Nat.find_spec (⟨n, hn⟩ : ∃ r : ℕ, (M₁.σ ^ r) x.1 = p₁.1)
      have hpow1 : ∀ j ≤ m, ∃ hj : (M₁.σ ^ j) x.1 ≠ d₁,
          (σ' ^ j) (mk₁ x) = mk₁ ⟨(M₁.σ ^ j) x.1, hj⟩ := by
        intro j hj
        induction j with
        | zero => exact ⟨x.2, rfl⟩
        | succ j ih =>
          obtain ⟨hj', hstep⟩ := ih (Nat.le_of_succ_le hj)
          have hnp : (⟨(M₁.σ ^ j) x.1, hj'⟩ : D₁') ≠ p₁ := fun heq ↦
            Nat.find_min (⟨n, hn⟩ : ∃ r : ℕ, (M₁.σ ^ r) x.1 = p₁.1) hj (congrArg Subtype.val heq)
          have hns : (M₁.σ ^ j) x.1 ≠ M₁.σ.symm d₁ := fun heq ↦ hxy₁.symm (by
            have h1 := M₁.src_σ_pow j x.1
            rw [heq, hx] at h1
            have h2 := M₁.src_σ (M₁.σ.symm d₁); rw [M₁.σ.apply_symm_apply, hsrc₁] at h2
            exact h1.symm.trans h2.symm)
          have hnd : (M₁.σ ^ (j + 1)) x.1 ≠ d₁ := by
            rw [pow_succ', Equiv.Perm.mul_apply]; exact hσ₁_sub (x := ⟨_, hj'⟩) hns
          refine ⟨hnd, ?_⟩
          rw [pow_succ', Equiv.Perm.mul_apply, hstep, hσ'_inl_gen _ hnp hns]
          exact congrArg mk₁ (Subtype.ext (by
            change M₁.σ ((M₁.σ ^ j) x.1) = (M₁.σ ^ (j + 1)) x.1
            rw [pow_succ', Equiv.Perm.mul_apply]))
      obtain ⟨hm', hpow_m⟩ := hpow1 m le_rfl
      exact ⟨(m : ℤ), by rw [zpow_natCast, hpow_m]; exact congrArg mk₁ (Subtype.ext hm)⟩
    have hreach_y2 : ∀ y : D₂', M₂.src y.1 = y₂ →
        σ'.SameCycle (mk₂ y) (mk₁ p₁) := by
      intro y hy
      obtain ⟨k, hk, hall⟩ := reach_pred_avoid M₂ (d_del := d₂) (S := fun e ↦ e ≠ d₂)
        (by simp) (fun _ _ h ↦ h) (hy.trans hsrc₂.symm) y.2
      have hpow : ∀ j ≤ k, ∃ hj : (M₂.σ ^ j) y.1 ≠ d₂,
          (σ' ^ j) (mk₂ y) = mk₂ ⟨(M₂.σ ^ j) y.1, hj⟩ := by
        intro j hj
        induction j with
        | zero => exact ⟨y.2, rfl⟩
        | succ j ih =>
          obtain ⟨hj', hstep⟩ := ih (Nat.le_of_succ_le hj)
          have hinfo := hall j hj
          have hnq : (⟨(M₂.σ ^ j) y.1, hj'⟩ : D₂') ≠ q₂ := fun heq ↦ hxy₂.symm (by
            have heqv : (M₂.σ ^ j) y.1 = M₂.α d₂ := congrArg Subtype.val heq
            have hsrc_q : M₂.src ((M₂.σ ^ j) y.1) = x₂ := by rw [heqv, M₂.src_α, htgt₂]
            rw [M₂.src_σ_pow, hy] at hsrc_q; exact hsrc_q)
          have hnd : (M₂.σ ^ (j + 1)) y.1 ≠ d₂ := by
            rw [pow_succ', Equiv.Perm.mul_apply]; exact hσ₂_sub (y := ⟨_, hj'⟩) hinfo.1
          refine ⟨hnd, ?_⟩
          rw [pow_succ', Equiv.Perm.mul_apply, hstep, hσ'_inr_gen _ hnq hinfo.1]
          exact congrArg mk₂ (Subtype.ext (by
            change M₂.σ ((M₂.σ ^ j) y.1) = (M₂.σ ^ (j + 1)) y.1
            rw [pow_succ', Equiv.Perm.mul_apply]))
      obtain ⟨hk', hpow_k⟩ := hpow k le_rfl
      have hsc1 : σ'.SameCycle (mk₂ y) (mk₂ ⟨M₂.σ.symm d₂, hσ₂_ne⟩) :=
        ⟨(k : ℤ), by rw [zpow_natCast, hpow_k]; exact congrArg mk₂ (Subtype.ext hk)⟩
      have hsc2 : σ'.SameCycle (mk₂ ⟨M₂.σ.symm d₂, hσ₂_ne⟩) (mk₁ a₁) :=
        ⟨1, by simpa using hσ'_inr_pre⟩
      exact hsc1.trans (hsc2.trans (hreach_y1 a₁ (by rw [M₁.src_φ, htgt₁])))
    intro z₁ z₂ h12
    have hsc : σ'.SameCycle z₁ z₂ := by
      cases hv : src' z₁ with
      | inl v =>
        by_cases hvx : v = x₁
        · rw [hvx] at hv
          have h1 : σ'.SameCycle z₁ (mk₂ q₂) := by
            cases z₁ with
            | inl x => rcases x with ⟨x⟩; exact hreach_x1 x (Sum.inl.inj hv)
            | inr y =>
              rcases y with ⟨y⟩
              rcases (htoV_inl (M₂.src y.1) x₁).mp hv with ⟨hy, _⟩ | ⟨_, h⟩
              · exact hreach_x2 y hy
              · exact absurd h hxy₁
          have h2 : σ'.SameCycle z₂ (mk₂ q₂) := by
            have hv2 : src' z₂ = Sum.inl x₁ := h12.symm.trans hv
            cases z₂ with
            | inl x => rcases x with ⟨x⟩; exact hreach_x1 x (Sum.inl.inj hv2)
            | inr y =>
              rcases y with ⟨y⟩
              rcases (htoV_inl (M₂.src y.1) x₁).mp hv2 with ⟨hy, _⟩ | ⟨_, h⟩
              · exact hreach_x2 y hy
              · exact absurd h hxy₁
          exact h1.trans h2.symm
        · by_cases hvy : v = y₁
          · rw [hvy] at hv
            have h1 : σ'.SameCycle z₁ (mk₁ p₁) := by
              cases z₁ with
              | inl x => rcases x with ⟨x⟩; exact hreach_y1 x (Sum.inl.inj hv)
              | inr y =>
                rcases y with ⟨y⟩
                rcases (htoV_inl (M₂.src y.1) y₁).mp hv with ⟨_, h⟩ | ⟨hy, _⟩
                · exact absurd h hxy₁.symm
                · exact hreach_y2 y hy
            have h2 : σ'.SameCycle z₂ (mk₁ p₁) := by
              have hv2 : src' z₂ = Sum.inl y₁ := h12.symm.trans hv
              cases z₂ with
              | inl x => rcases x with ⟨x⟩; exact hreach_y1 x (Sum.inl.inj hv2)
              | inr y =>
                rcases y with ⟨y⟩
                rcases (htoV_inl (M₂.src y.1) y₁).mp hv2 with ⟨_, h⟩ | ⟨hy, _⟩
                · exact absurd h hxy₁.symm
                · exact hreach_y2 y hy
            exact h1.trans h2.symm
          · cases z₁ with
            | inr y =>
              rcases y with ⟨y⟩
              rcases (htoV_inl (M₂.src y.1) v).mp hv with ⟨_, h⟩ | ⟨_, h⟩
              · exact absurd h hvx
              · exact absurd h hvy
            | inl x₁' =>
              rcases x₁' with ⟨x₁'⟩
              have hv2 : src' z₂ = Sum.inl v := h12.symm.trans hv
              cases z₂ with
              | inr y =>
                rcases y with ⟨y⟩
                rcases (htoV_inl (M₂.src y.1) v).mp hv2 with ⟨_, h⟩ | ⟨_, h⟩
                · exact absurd h hvx
                · exact absurd h hvy
              | inl x₂' =>
                rcases x₂' with ⟨x₂'⟩
                have hs1 : M₁.src x₁'.1 = v := Sum.inl.inj hv
                have hs2 : M₁.src x₂'.1 = v := Sum.inl.inj hv2
                obtain ⟨n, hn⟩ := M₁.σ_trans x₁'.1 x₂'.1 (hs1.trans hs2.symm)
                have hpow : ∀ j : ℕ, ∃ hj : (M₁.σ ^ j) x₁'.1 ≠ d₁,
                    (σ' ^ j) (mk₁ x₁') = mk₁ ⟨(M₁.σ ^ j) x₁'.1, hj⟩ := fun j ↦ by
                  induction j with
                  | zero => exact ⟨x₁'.2, rfl⟩
                  | succ j ih =>
                    obtain ⟨hj', hstep⟩ := ih
                    have hsrcj : M₁.src ((M₁.σ ^ j) x₁'.1) = v := by rw [M₁.src_σ_pow, hs1]
                    have hnp : (⟨(M₁.σ ^ j) x₁'.1, hj'⟩ : D₁') ≠ p₁ := fun heq ↦ hvy (by
                      have heqv : (M₁.σ ^ j) x₁'.1 = M₁.α d₁ := congrArg Subtype.val heq
                      rw [← hsrcj, heqv, M₁.src_α, htgt₁])
                    have hns : (M₁.σ ^ j) x₁'.1 ≠ M₁.σ.symm d₁ := fun heq ↦ hvx (by
                      have h1 := M₁.src_σ (M₁.σ.symm d₁); rw [M₁.σ.apply_symm_apply, hsrc₁] at h1
                      rw [← hsrcj, heq, ← h1])
                    have hnd : (M₁.σ ^ (j + 1)) x₁'.1 ≠ d₁ := by
                      rw [pow_succ', Equiv.Perm.mul_apply]; exact hσ₁_sub (x := ⟨_, hj'⟩) hns
                    refine ⟨hnd, ?_⟩
                    rw [pow_succ', Equiv.Perm.mul_apply, hstep, hσ'_inl_gen _ hnp hns]
                    exact congrArg mk₁ (Subtype.ext (by
                      change M₁.σ ((M₁.σ ^ j) x₁'.1) = (M₁.σ ^ (j + 1)) x₁'.1
                      rw [pow_succ', Equiv.Perm.mul_apply]))
                obtain ⟨hn', hpow_n⟩ := hpow n
                exact ⟨(n : ℤ), by rw [zpow_natCast, hpow_n]; exact congrArg mk₁ (Subtype.ext hn)⟩
      | inr v =>
        cases z₁ with
        | inl _ => simp [src'] at hv
        | inr y₁' =>
          rcases y₁' with ⟨y₁'⟩
          have hv2 : src' z₂ = Sum.inr v := h12.symm.trans hv
          cases z₂ with
          | inl _ => simp [src'] at hv2
          | inr y₂' =>
            rcases y₂' with ⟨y₂'⟩
            have hy1 : M₂.src y₁'.1 = v.1 := (htoV_inr (M₂.src y₁'.1) v).mp hv
            have hy2 : M₂.src y₂'.1 = v.1 := (htoV_inr (M₂.src y₂'.1) v).mp hv2
            obtain ⟨n, hn⟩ := M₂.σ_trans y₁'.1 y₂'.1 (hy1.trans hy2.symm)
            have hpow : ∀ j : ℕ, ∃ hj : (M₂.σ ^ j) y₁'.1 ≠ d₂,
                (σ' ^ j) (mk₂ y₁') = mk₂ ⟨(M₂.σ ^ j) y₁'.1, hj⟩ := fun j ↦ by
              induction j with
              | zero => exact ⟨y₁'.2, rfl⟩
              | succ j ih =>
                obtain ⟨hj', hstep⟩ := ih
                have hsrcj : M₂.src ((M₂.σ ^ j) y₁'.1) = v.1 := by rw [M₂.src_σ_pow, hy1]
                have hnq : (⟨(M₂.σ ^ j) y₁'.1, hj'⟩ : D₂') ≠ q₂ := fun heq ↦ v.2.1 (by
                  have heqv : (M₂.σ ^ j) y₁'.1 = M₂.α d₂ := congrArg Subtype.val heq
                  rw [← hsrcj, heqv, M₂.src_α, htgt₂])
                have hns : (M₂.σ ^ j) y₁'.1 ≠ M₂.σ.symm d₂ := fun heq ↦ v.2.2 (by
                  have h2 := M₂.src_σ (M₂.σ.symm d₂); rw [M₂.σ.apply_symm_apply, hsrc₂] at h2
                  rw [← hsrcj, heq, ← h2])
                have hnd : (M₂.σ ^ (j + 1)) y₁'.1 ≠ d₂ := by
                  rw [pow_succ', Equiv.Perm.mul_apply]; exact hσ₂_sub (y := ⟨_, hj'⟩) hns
                refine ⟨hnd, ?_⟩
                rw [pow_succ', Equiv.Perm.mul_apply, hstep, hσ'_inr_gen _ hnq hns]
                exact congrArg mk₂ (Subtype.ext (by
                  change M₂.σ ((M₂.σ ^ j) y₁'.1) = (M₂.σ ^ (j + 1)) y₁'.1
                  rw [pow_succ', Equiv.Perm.mul_apply]))
            obtain ⟨hn', hpow_n⟩ := hpow n
            exact ⟨(n : ℤ), by rw [zpow_natCast, hpow_n]; exact congrArg mk₂ (Subtype.ext hn)⟩
    exact hsc.exists_nat_pow_eq
  have hα'_invol : ∀ z : D, α' (α' z) = z := fun z ↦ α'.left_inv z
  let M : CombMap V D :=
    { α := α'
      α_invol := hα'_invol
      α_ne := fun z h ↦ by
        cases z with
        | inl x =>
          rcases x with ⟨x⟩
          change (if h : x = p₁ then mk₂ q₂ else mk₁ ⟨M₁.α x.1, hα₁_sub h⟩) = mk₁ x at h
          by_cases hxp : x = p₁
          · simp [hxp, mk₁, mk₂] at h
          · simp only [hxp, ↓reduceDIte] at h
            exact M₁.α_ne x.1 (congrArg Subtype.val (ULift.up.inj (Sum.inl.inj h)))
        | inr y =>
          rcases y with ⟨y⟩
          change (if h : y = q₂ then mk₁ p₁ else mk₂ ⟨M₂.α y.1, hα₂_sub h⟩) = mk₂ y at h
          by_cases hyq : y = q₂
          · simp [hyq, mk₁, mk₂] at h
          · simp only [hyq, ↓reduceDIte] at h
            exact M₂.α_ne y.1 (congrArg Subtype.val (ULift.up.inj (Sum.inr.inj h)))
      σ := σ'
      src := src'
      src_σ := hsrc_σ'
      σ_trans := hσ'_trans }
  have hMφ : M.φ = φ' := by
    ext z
    rw [M.φ_apply]
    change φ' (α' (α' z)) = φ' z
    rw [hα'_invol]
  have htgt_inl : ∀ x : D₁', M.tgt (mk₁ x) = Sum.inl (M₁.tgt x.1) := fun x ↦ by
    rw [← M.src_α]
    by_cases hxp : x = p₁
    · subst hxp
      have hα : M.α (mk₁ p₁) = mk₂ q₂ := by simp [M, α', mk₁, mk₂]
      rw [hα]
      change toV (M₂.src (M₂.α d₂)) = Sum.inl (M₁.tgt (M₁.α d₁))
      rw [M₂.src_α, htgt₂, htoV_x, M₁.tgt_α, hsrc₁]
    · have hα : M.α (mk₁ x) = mk₁ ⟨M₁.α x.1, hα₁_sub hxp⟩ := by simp [M, α', mk₁, hxp]
      rw [hα]; exact congrArg Sum.inl (M₁.src_α x.1)
  have htgt_inr : ∀ y : D₂', M.tgt (mk₂ y) = toV (M₂.tgt y.1) := fun y ↦ by
    rw [← M.src_α]
    by_cases hyq : y = q₂
    · subst hyq
      have hα : M.α (mk₂ q₂) = mk₁ p₁ := by simp [M, α', mk₁, mk₂]
      rw [hα]
      change Sum.inl (M₁.src (M₁.α d₁)) = toV (M₂.tgt (M₂.α d₂))
      rw [M₁.src_α, htgt₁, M₂.tgt_α, hsrc₂, htoV_y]
    · have hα : M.α (mk₂ y) = mk₂ ⟨M₂.α y.1, hα₂_sub hyq⟩ := by simp [M, α', mk₂, hyq]
      rw [hα]; exact congrArg toV (M₂.src_α y.1)
  have hS : M.IsSimple := by
    refine ⟨fun z h ↦ ?_, fun z₁ z₂ hs ht ↦ ?_⟩
    · cases z with
      | inl x =>
        rcases x with ⟨x⟩; rw [show Sum.inl (ULift.up x) = mk₁ x from rfl, htgt_inl] at h
        exact hS₁.1 x.1 (Sum.inl.inj h)
      | inr y =>
        rcases y with ⟨y⟩; rw [show Sum.inr (ULift.up y) = mk₂ y from rfl, htgt_inr] at h
        exact hS₂.1 y.1 (htoV_inj h)
    · have hcross : ∀ (x : D₁') (y : D₂'),
          Sum.inl (M₁.src x.1) = toV (M₂.src y.1) →
          Sum.inl (M₁.tgt x.1) = toV (M₂.tgt y.1) → False := fun x y hs' ht' ↦ by
        rcases (htoV_inl _ _).mp hs'.symm with ⟨hsy, hx1⟩ | ⟨hsy, hx1⟩ <;>
          rcases (htoV_inl _ _).mp ht'.symm with ⟨hty, hx2⟩ | ⟨hty, hx2⟩
        · exact hS₂.1 y.1 (hsy.trans hty.symm)
        · exact x.2 (hS₁.2 x.1 d₁ (hx1.trans hsrc₁.symm) (hx2.trans htgt₁.symm))
        · exact y.2 (hS₂.2 y.1 d₂ (hsy.trans hsrc₂.symm) (hty.trans htgt₂.symm))
        · exact hS₂.1 y.1 (hsy.trans hty.symm)
      cases z₁ with
      | inl x₁' =>
        rcases x₁' with ⟨x₁'⟩
        cases z₂ with
        | inl x₂' =>
          rcases x₂' with ⟨x₂'⟩
          rw [show Sum.inl (ULift.up x₁') = mk₁ x₁' from rfl,
            show Sum.inl (ULift.up x₂') = mk₁ x₂' from rfl, htgt_inl, htgt_inl] at ht
          exact congrArg mk₁ (Subtype.ext (hS₁.2 x₁'.1 x₂'.1 (Sum.inl.inj hs) (Sum.inl.inj ht)))
        | inr y₂' =>
          rcases y₂' with ⟨y₂'⟩
          rw [show Sum.inl (ULift.up x₁') = mk₁ x₁' from rfl,
            show Sum.inr (ULift.up y₂') = mk₂ y₂' from rfl, htgt_inl, htgt_inr] at ht
          exact False.elim (hcross x₁' y₂' hs ht)
      | inr y₁' =>
        rcases y₁' with ⟨y₁'⟩
        cases z₂ with
        | inl x₂' =>
          rcases x₂' with ⟨x₂'⟩
          rw [show Sum.inr (ULift.up y₁') = mk₂ y₁' from rfl,
            show Sum.inl (ULift.up x₂') = mk₁ x₂' from rfl, htgt_inr, htgt_inl] at ht
          exact False.elim (hcross x₂' y₁' hs.symm ht.symm)
        | inr y₂' =>
          rcases y₂' with ⟨y₂'⟩
          rw [show Sum.inr (ULift.up y₁') = mk₂ y₁' from rfl,
            show Sum.inr (ULift.up y₂') = mk₂ y₂' from rfl, htgt_inr, htgt_inr] at ht
          exact congrArg mk₂ (Subtype.ext (hS₂.2 y₁'.1 y₂'.1 (htoV_inj hs) (htoV_inj ht)))
  have hadj : ∀ a b : V, M.toSimpleGraph.Adj a b ↔
      match a, b with
      | Sum.inl u, Sum.inl w => M₁.toSimpleGraph.Adj u w
      | Sum.inr u, Sum.inr w => M₂.toSimpleGraph.Adj u.1 w.1
      | Sum.inl u, Sum.inr w =>
        (u = x₁ ∧ M₂.toSimpleGraph.Adj x₂ w.1) ∨ (u = y₁ ∧ M₂.toSimpleGraph.Adj y₂ w.1)
      | Sum.inr u, Sum.inl w =>
        (w = x₁ ∧ M₂.toSimpleGraph.Adj u.1 x₂) ∨ (w = y₁ ∧ M₂.toSimpleGraph.Adj u.1 y₂) := by
    intro a b
    simp only [toSimpleGraph_adj]
    cases a with
    | inl u =>
      cases b with
      | inl w =>
        constructor
        · rintro ⟨hne, (x | y), hs, ht⟩
          · rcases x with ⟨x⟩
            have ht' : M.tgt (mk₁ x) = Sum.inl w := ht
            rw [htgt_inl] at ht'
            exact ⟨fun h ↦ hne (congrArg Sum.inl h), x.1, Sum.inl.inj hs, Sum.inl.inj ht'⟩
          · rcases y with ⟨y⟩
            have ht' : M.tgt (mk₂ y) = Sum.inl w := ht
            rw [htgt_inr] at ht'
            rcases (htoV_inl _ _).mp hs with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
              rcases (htoV_inl _ _).mp ht' with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
            · exact absurd rfl hne
            · exact ⟨hxy₁, d₁, hsrc₁, htgt₁⟩
            · exact ⟨hxy₁.symm, M₁.α d₁, by rw [M₁.src_α, htgt₁], by rw [M₁.tgt_α, hsrc₁]⟩
            · exact absurd rfl hne
        · rintro ⟨hne, d, rfl, rfl⟩
          by_cases hd : d = d₁
          · rw [hd] at hne ⊢
            refine ⟨fun h ↦ hne (Sum.inl.inj h), mk₂ q₂, ?_, ?_⟩
            · change toV (M₂.src (M₂.α d₂)) = Sum.inl (M₁.src d₁)
              rw [M₂.src_α, htgt₂, htoV_x, hsrc₁]
            · rw [htgt_inr, M₂.tgt_α, hsrc₂, htoV_y, htgt₁]
          · exact ⟨fun h ↦ hne (Sum.inl.inj h), mk₁ ⟨d, hd⟩, rfl, htgt_inl ⟨d, hd⟩⟩
      | inr w =>
        constructor
        · rintro ⟨_, (x | y), hs, ht⟩
          · rcases x with ⟨x⟩
            have ht' : M.tgt (mk₁ x) = Sum.inr w := ht
            rw [htgt_inl] at ht'; simp at ht'
          · rcases y with ⟨y⟩
            have ht' : M.tgt (mk₂ y) = Sum.inr w := ht
            rw [htgt_inr] at ht'
            have htw := (htoV_inr _ _).mp ht'
            rcases (htoV_inl _ _).mp hs with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
            · exact Or.inl ⟨rfl, w.2.1.symm, y.1, h1, htw⟩
            · exact Or.inr ⟨rfl, w.2.2.symm, y.1, h1, htw⟩
        · rintro (⟨rfl, hne, e, hs, ht⟩ | ⟨rfl, hne, e, hs, ht⟩)
          · have he : e ≠ d₂ := fun h ↦ hxy₂ (hs.symm.trans (by rw [h, hsrc₂]))
            exact ⟨by simp, mk₂ ⟨e, he⟩, by change toV (M₂.src e) = _; rw [hs, htoV_x],
              by rw [htgt_inr, ht]; exact (htoV_inr _ _).mpr rfl⟩
          · have he : e ≠ d₂ := fun h ↦ w.2.1 (ht.symm.trans (by rw [h, htgt₂]))
            exact ⟨by simp, mk₂ ⟨e, he⟩, by change toV (M₂.src e) = _; rw [hs, htoV_y],
              by rw [htgt_inr, ht]; exact (htoV_inr _ _).mpr rfl⟩
    | inr u =>
      cases b with
      | inl w =>
        constructor
        · rintro ⟨_, (x | y), hs, ht⟩
          · rcases x with ⟨x⟩; simp [M, src'] at hs
          · rcases y with ⟨y⟩
            have ht' : M.tgt (mk₂ y) = Sum.inl w := ht
            rw [htgt_inr] at ht'
            have hsu := (htoV_inr _ _).mp hs
            rcases (htoV_inl _ _).mp ht' with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
            · exact Or.inl ⟨rfl, u.2.1, y.1, hsu, h1⟩
            · exact Or.inr ⟨rfl, u.2.2, y.1, hsu, h1⟩
        · rintro (⟨rfl, hne, e, hs, ht⟩ | ⟨rfl, hne, e, hs, ht⟩)
          · have he : e ≠ d₂ := fun h ↦ u.2.2 (hs.symm.trans (by rw [h, hsrc₂]))
            exact ⟨by simp, mk₂ ⟨e, he⟩,
              by change toV (M₂.src e) = _; rw [hs]; exact (htoV_inr _ _).mpr rfl,
              by rw [htgt_inr, ht, htoV_x]⟩
          · have he : e ≠ d₂ := fun h ↦ u.2.2 (hs.symm.trans (by rw [h, hsrc₂]))
            exact ⟨by simp, mk₂ ⟨e, he⟩,
              by change toV (M₂.src e) = _; rw [hs]; exact (htoV_inr _ _).mpr rfl,
              by rw [htgt_inr, ht, htoV_y]⟩
      | inr w =>
        constructor
        · rintro ⟨hne, (x | y), hs, ht⟩
          · rcases x with ⟨x⟩; simp [M, src'] at hs
          · rcases y with ⟨y⟩
            have ht' : M.tgt (mk₂ y) = Sum.inr w := ht
            rw [htgt_inr] at ht'
            exact ⟨fun h ↦ hne (congrArg Sum.inr (Subtype.ext h)), y.1,
              (htoV_inr _ _).mp hs, (htoV_inr _ _).mp ht'⟩
        · rintro ⟨hne, e, hs, ht⟩
          have he : e ≠ d₂ := fun h ↦ u.2.2 (hs.symm.trans (by rw [h, hsrc₂]))
          exact ⟨fun h ↦ hne (congrArg Subtype.val (Sum.inr.inj h)), mk₂ ⟨e, he⟩,
            by change toV (M₂.src e) = _; rw [hs]; exact (htoV_inr _ _).mpr rfl,
            by rw [htgt_inr, ht]; exact (htoV_inr _ _).mpr rfl⟩
  have hconn : M.toSimpleGraph.Connected := by
    have _ : Nonempty V := ⟨Sum.inl x₁⟩
    have hmap1 : ∀ u w : V₁, M₁.toSimpleGraph.Reachable u w →
        M.toSimpleGraph.Reachable (Sum.inl u) (Sum.inl w) := by
      intro u w ⟨p⟩
      refine ⟨p.map ⟨Sum.inl, fun {a b} h ↦ (hadj (Sum.inl a) (Sum.inl b)).mpr h⟩⟩
    have hmap2 : ∀ u w : V₂, M₂.toSimpleGraph.Reachable u w →
        M.toSimpleGraph.Reachable (toV u) (toV w) := by
      intro u w ⟨p⟩
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih =>
        refine SimpleGraph.Reachable.trans ?_ ih
        have hstep : M.toSimpleGraph.Adj (toV a) (toV b) := by
          by_cases ha1 : a = x₂ <;> by_cases ha2 : a = y₂ <;>
            by_cases hb1 : b = x₂ <;> by_cases hb2 : b = y₂
          all_goals try exact absurd (ha1.symm.trans ha2) hxy₂
          all_goals try exact absurd (hb1.symm.trans hb2) hxy₂
          · exact absurd (ha1.trans hb1.symm) hab.ne
          · subst ha1; subst hb2; rw [htoV_x, htoV_y, hadj]
            exact ⟨hxy₁, d₁, hsrc₁, htgt₁⟩
          · subst ha1; rw [htoV_x]; simp only [toV, hb1, hb2, ↓reduceDIte]
            rw [hadj]; exact Or.inl ⟨rfl, hab⟩
          · subst ha2; subst hb1; rw [htoV_y, htoV_x, hadj]
            exact ⟨hxy₁.symm, M₁.α d₁, by rw [M₁.src_α, htgt₁], by rw [M₁.tgt_α, hsrc₁]⟩
          · exact absurd (ha2.trans hb2.symm) hab.ne
          · subst ha2; rw [htoV_y]; simp only [toV, hb1, hb2, ↓reduceDIte]
            rw [hadj]; exact Or.inr ⟨rfl, hab⟩
          · subst hb1; rw [htoV_x]; simp only [toV, ha1, ha2, ↓reduceDIte]
            rw [hadj]; exact Or.inl ⟨rfl, hab⟩
          · subst hb2; rw [htoV_y]; simp only [toV, ha1, ha2, ↓reduceDIte]
            rw [hadj]; exact Or.inr ⟨rfl, hab⟩
          · simp only [toV, ha1, ha2, hb1, hb2, ↓reduceDIte]; rw [hadj]; exact hab
        exact hstep.reachable
    refine ⟨fun a b ↦ ?_⟩
    have hto_x1 : ∀ z : V, M.toSimpleGraph.Reachable z (Sum.inl x₁) := fun z ↦ by
      cases z with
      | inl u => exact hmap1 u x₁ (hconn₁ u x₁)
      | inr u =>
        have h := hmap2 u.1 x₂ (hconn₂ u.1 x₂)
        simp only [toV, u.2.1, u.2.2, ↓reduceDIte] at h
        simpa [htoV_x] using h
    exact (hto_x1 a).trans (hto_x1 b).symm
  have hcardV : Fintype.card V + 2 = Fintype.card V₁ + Fintype.card V₂ := by
    have hsub : Fintype.card {v : V₂ // v ≠ x₂ ∧ v ≠ y₂} + 2 = Fintype.card V₂ := by
      have h1 := Fintype.card_subtype_compl (fun v : V₂ ↦ v = x₂ ∨ v = y₂)
      have hle := Fintype.card_subtype_le (fun v : V₂ ↦ v = x₂ ∨ v = y₂)
      have h2 : Fintype.card {v : V₂ // v = x₂ ∨ v = y₂} = 2 := by
        rw [Fintype.card_subtype]
        have heq : Finset.univ.filter (fun v : V₂ ↦ v = x₂ ∨ v = y₂) = {x₂, y₂} := by
          ext v; simp
        rw [heq, Finset.card_pair hxy₂]
      have h3 : Fintype.card {v : V₂ // v ≠ x₂ ∧ v ≠ y₂} =
          Fintype.card {v : V₂ // ¬ (v = x₂ ∨ v = y₂)} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_or.symm)
      omega
    rw [Fintype.card_sum]; omega
  have hcardE : M.numEdges + 1 = M₁.numEdges + M₂.numEdges := by
    have hD : Fintype.card D + 2 = Fintype.card D₁ + Fintype.card D₂ := by
      rw [Fintype.card_sum, Fintype.card_ulift, Fintype.card_ulift]
      have h1 : Fintype.card D₁' + 1 = Fintype.card D₁ := by
        have hc := Fintype.card_subtype_compl (fun d : D₁ ↦ d = d₁)
        have hle := Fintype.card_subtype_le (fun d : D₁ ↦ d = d₁)
        have hu : Fintype.card {d : D₁ // d = d₁} = 1 := Fintype.card_unique
        change Fintype.card {d : D₁ // ¬ d = d₁} + 1 = _; omega
      have h2 : Fintype.card D₂' + 1 = Fintype.card D₂ := by
        have hc := Fintype.card_subtype_compl (fun e : D₂ ↦ e = d₂)
        have hle := Fintype.card_subtype_le (fun e : D₂ ↦ e = d₂)
        have hu : Fintype.card {e : D₂ // e = d₂} = 1 := Fintype.card_unique
        change Fintype.card {e : D₂ // ¬ e = d₂} + 1 = _; omega
      omega
    have he := M.two_mul_numEdges
    have he1 := M₁.two_mul_numEdges
    have he2 := M₂.two_mul_numEdges
    omega
  have hcardF : cmPermOrb M.φ + 1 = cmPermOrb M₁.φ + cmPermOrb M₂.φ := by
    rw [hMφ]
    have hnsc : ¬ (Equiv.Perm.sumCongr φ₁' φ₂').SameCycle (mk₁ a₁) (mk₂ b₂) := by
      rintro ⟨k, hk⟩
      have hpow : ∀ (r : ℤ) (x : ULift.{max v₁ v₂} D₁'),
          ((Equiv.Perm.sumCongr φ₁' φ₂') ^ r) (Sum.inl x) = Sum.inl ((φ₁' ^ r) x) := by
        intro r x
        induction r using Int.induction_on generalizing x with
        | zero => rfl
        | succ n ih =>
          rw [zpow_add_one, Equiv.Perm.mul_apply, zpow_add_one, Equiv.Perm.mul_apply]
          exact ih (φ₁' x)
        | pred n ih =>
          rw [zpow_sub_one, Equiv.Perm.mul_apply, zpow_sub_one, Equiv.Perm.mul_apply]
          exact ih (φ₁'⁻¹ x)
      rw [hpow] at hk; simp [mk₂] at hk
    have h1 := cmPermOrb_swap_not_sameCyc (Equiv.Perm.sumCongr φ₁' φ₂')
      (by simp [mk₁, mk₂]) hnsc
    rw [permOrbitCount_sumCongr] at h1
    have h2 : cmPermOrb φ₁' = cmPermOrb M₁.φ := by
      have hc := cmPermOrb_congr Equiv.ulift.symm (delPt M₁.φ d₁) φ₁' (fun _ ↦ rfl)
      have hd := permOrbitCount_delPt M₁.φ d₁
      simp only [hφ₁_ne, ↓reduceIte, add_zero] at hd
      omega
    have h3 : cmPermOrb φ₂' = cmPermOrb M₂.φ := by
      have hc := cmPermOrb_congr Equiv.ulift.symm (delPt M₂.φ d₂) φ₂' (fun _ ↦ rfl)
      have hd := permOrbitCount_delPt M₂.φ d₂
      simp only [hφ₂_ne, ↓reduceIte, add_zero] at hd
      omega
    change cmPermOrb (Equiv.swap (mk₁ a₁) (mk₂ b₂) * Equiv.Perm.sumCongr φ₁' φ₂') + 1 = _
    omega
  have hcardV₁ : 2 ≤ Fintype.card V₁ := by
    have : Fintype.card V₁ ≥ (Finset.image (x₁ :: y₁ :: A).get Finset.univ).card :=
      Finset.card_le_univ _
    rw [Finset.card_image_of_injective _ (List.nodup_iff_injective_get.mp hnd₁),
      Finset.card_univ, Fintype.card_fin] at this
    omega
  have hcardV₂ : 2 ≤ Fintype.card V₂ := by
    have : Fintype.card V₂ ≥ (Finset.image (y₂ :: x₂ :: B).get Finset.univ).card :=
      Finset.card_le_univ _
    rw [Finset.card_image_of_injective _ (List.nodup_iff_injective_get.mp hnd₂),
      Finset.card_univ, Fintype.card_fin] at this
    omega
  have hP : M.IsPlanar := by
    have he1 := euler_of_connected_planar M₁ hP₁ hconn₁ hcardV₁
    have he2 := euler_of_connected_planar M₂ hP₂ hconn₂ hcardV₂
    have hno : ∀ v : V, ∃ z : D, M.src z = v :=
      noIsolated_of_connected M hconn (by omega)
    exact isPlanar_of_connected_euler M hconn hno (by omega)
  have hface : M.HasFaceCycle (Sum.inl x₁ :: B.map toV ++ Sum.inl y₁ :: A.map Sum.inl) := by
    have hne1 : ∀ i : ℕ, 1 ≤ i → i < (x₁ :: y₁ :: A).length → (M₁.φ ^ i) d₁ ≠ d₁ :=
      fun i h1 h2 heq ↦ by
        have hsrc : (x₁ :: y₁ :: A).get ⟨i, h2⟩ = (x₁ :: y₁ :: A).get ⟨0, by omega⟩ := by
          rw [← hfc₁.2 ⟨i, h2⟩, heq]
          simpa [pow_zero] using hfc₁.2 ⟨0, by omega⟩
        have := congrArg Fin.val (List.nodup_iff_injective_get.mp hnd₁ hsrc)
        dsimp at this; omega
    have hne2 : ∀ i : ℕ, 1 ≤ i → i < (y₂ :: x₂ :: B).length → (M₂.φ ^ i) d₂ ≠ d₂ :=
      fun i h1 h2 heq ↦ by
        have hsrc : (y₂ :: x₂ :: B).get ⟨i, h2⟩ = (y₂ :: x₂ :: B).get ⟨0, by omega⟩ := by
          rw [← hfc₂.2 ⟨i, h2⟩, heq]
          simpa [pow_zero] using hfc₂.2 ⟨0, by omega⟩
        have := congrArg Fin.val (List.nodup_iff_injective_get.mp hnd₂ hsrc)
        dsimp at this; omega
    have hpow2 : ∀ (i : ℕ) (hi : i ≤ B.length),
        (M.φ ^ i) (mk₂ b₂) =
          mk₂ ⟨(M₂.φ ^ (i + 1)) d₂, hne2 (i + 1) (by omega) (by simp; omega)⟩ := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.le_of_succ_le hi), hMφ, hφ'_inr]
        have hstep : M₂.φ ((M₂.φ ^ (i + 1)) d₂) = (M₂.φ ^ (i + 2)) d₂ := by
          conv_rhs => rw [show i + 2 = (i + 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
        have hne' : M₂.φ ((M₂.φ ^ (i + 1)) d₂) ≠ d₂ := by
          rw [hstep]; exact hne2 (i + 2) (by omega) (by simp; omega)
        simp only [hne', ↓reduceIte]
        exact congrArg mk₂ (Subtype.ext (by
          change (delPt M₂.φ d₂ ⟨(M₂.φ ^ (i + 1)) d₂, _⟩).1 = (M₂.φ ^ (i + 2)) d₂
          rw [hφ₂_val]; simp only [hne', ↓reduceIte]; exact hstep))
    have hcross1 : (M.φ ^ (B.length + 1)) (mk₂ b₂) = mk₁ a₁ := by
      rw [pow_succ', Equiv.Perm.mul_apply, hpow2 B.length le_rfl, hMφ, hφ'_inr]
      have hfull : M₂.φ ((M₂.φ ^ (B.length + 1)) d₂) = d₂ := by
        have hlen2 : (y₂ :: x₂ :: B).length = B.length + 2 := by simp
        rw [← Equiv.Perm.mul_apply, ← pow_succ', ← hlen2]; exact hfc₂.1
      simp [hfull]
    have hpow1 : ∀ (i : ℕ) (hi : i ≤ A.length),
        (M.φ ^ (B.length + 1 + i)) (mk₂ b₂) =
          mk₁ ⟨(M₁.φ ^ (i + 1)) d₁, hne1 (i + 1) (by omega) (by simp; omega)⟩ := by
      intro i hi
      induction i with
      | zero => simpa using hcross1
      | succ i ih =>
        rw [show B.length + 1 + (i + 1) = (B.length + 1 + i) + 1 by omega,
          pow_succ', Equiv.Perm.mul_apply, ih (Nat.le_of_succ_le hi), hMφ, hφ'_inl]
        have hstep : M₁.φ ((M₁.φ ^ (i + 1)) d₁) = (M₁.φ ^ (i + 2)) d₁ := by
          conv_rhs => rw [show i + 2 = (i + 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
        have hne' : M₁.φ ((M₁.φ ^ (i + 1)) d₁) ≠ d₁ := by
          rw [hstep]; exact hne1 (i + 2) (by omega) (by simp; omega)
        simp only [hne', ↓reduceIte]
        exact congrArg mk₁ (Subtype.ext (by
          change (delPt M₁.φ d₁ ⟨(M₁.φ ^ (i + 1)) d₁, _⟩).1 = (M₁.φ ^ (i + 2)) d₁
          rw [hφ₁_val]; simp only [hne', ↓reduceIte]; exact hstep))
    let C := Sum.inl x₁ :: B.map toV ++ Sum.inl y₁ :: A.map Sum.inl
    refine ⟨mk₂ b₂, ?_, ?_⟩
    · have hlenC : C.length = B.length + 1 + A.length + 1 := by simp [C]; omega
      rw [hlenC, pow_succ', Equiv.Perm.mul_apply, hpow1 A.length le_rfl, hMφ, hφ'_inl]
      have hfull : M₁.φ ((M₁.φ ^ (A.length + 1)) d₁) = d₁ := by
        have hlen1 : (x₁ :: y₁ :: A).length = A.length + 2 := by simp
        rw [← Equiv.Perm.mul_apply, ← pow_succ', ← hlen1]; exact hfc₁.1
      simp [hfull]
    · intro ⟨i, hi⟩
      by_cases hlt : i ≤ B.length
      · rw [hpow2 i hlt]
        change toV (M₂.src ((M₂.φ ^ (i + 1)) d₂)) = C.get ⟨i, hi⟩
        rw [hfc₂.2 ⟨i + 1, by simp; omega⟩]
        cases i with
        | zero => simp [C, htoV_x]
        | succ j =>
          have hj : j + 1 < (Sum.inl x₁ :: B.map toV).length := by simp; omega
          have hidx : j + 2 < (y₂ :: x₂ :: B).length := by simp; omega
          change toV ((y₂ :: x₂ :: B)[j + 2]'hidx) =
            ((Sum.inl x₁ :: B.map toV ++ Sum.inl y₁ :: A.map Sum.inl)[j + 1]'hi)
          rw [List.getElem_append_left hj]
          simp
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = B.length + 1 + k := ⟨i - (B.length + 1), by omega⟩
        have hk : k ≤ A.length := by simp at hi; omega
        rw [hpow1 k hk]
        change Sum.inl (M₁.src ((M₁.φ ^ (k + 1)) d₁)) = C.get ⟨B.length + 1 + k, hi⟩
        rw [hfc₁.2 ⟨k + 1, by simp; omega⟩]
        have hge' : (Sum.inl x₁ :: B.map toV).length ≤ B.length + 1 + k := by simp
        have hidx : k + 1 < (x₁ :: y₁ :: A).length := by simp; omega
        change Sum.inl ((x₁ :: y₁ :: A)[k + 1]'hidx) =
          ((Sum.inl x₁ :: B.map toV ++ Sum.inl y₁ :: A.map Sum.inl)[B.length + 1 + k]'hi)
        rw [List.getElem_append_right hge']
        cases k with
        | zero => simp
        | succ j => simp
  exact ⟨D, inferInstance, inferInstance, M, hP, hS, hconn, hface, hadj⟩


end CombMap

end SimpleGraph
