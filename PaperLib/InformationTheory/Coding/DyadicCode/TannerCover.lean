module

public import PaperLib.InformationTheory.Coding.DyadicCode.AbsorbingSet
public import PaperLib.InformationTheory.Coding.DyadicCode.DyadicPerm
public import PaperLib.InformationTheory.Coding.DyadicCode.TBCWalk
public import PaperLib.InformationTheory.Coding.DyadicCode.TannerGraph

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Dyadic Protograph Tanner Covers and Fiber Decompositions

This module develops $2^\ell$-fold dyadic graph covers of bipartite protographs and fiber
decompositions of block-dyadic Tanner graphs:

1. **Quasi-dyadic permutation covers, deck automorphisms, and walk lifting**: defines
   `InformationTheory.quasiDyadicPermMatrix`, `InformationTheory.baseProtographMatrix`,
   `InformationTheory.tannerCoverMatrix`, the cover projection
   `InformationTheory.tannerCoverHom`, deck automorphisms `InformationTheory.tannerDeckIso`,
   local injectivity `InformationTheory.tannerCoverHom_localInjective`, walk permutation shifts
   `InformationTheory.tannerWalkShift`, unique walk lifting `InformationTheory.liftTannerWalk`,
   monodromy order `InformationTheory.dyadicShiftOrder` (`1` or `2` in $\mathbb{F}_2^\ell$), closed
   TBC walk lifting `InformationTheory.liftTannerClosedTBC`, and the girth bounds
   `InformationTheory.egirth_tannerProtograph_le` and
   `InformationTheory.egirth_tannerCover_le_two_mul` ($g \le \tilde{g} \le 2g$).
2. **Fiber-diagonal and identical-block decompositions**: defines
   `InformationTheory.completeBipartiteParityCheck` and `InformationTheory.fiberBlockMatrix`,
   proves that both identical dyadic permutation block arrays
   (`InformationTheory.tannerGraphIdenticalPermsIso`) and prefix-supported dyadic matrices
   (`InformationTheory.tannerGraphPrefixBlockIso`) decompose into disjoint complete bipartite
   fibers $K_{C, V}$, characterizes connected absorbing sets in `fiberBlockMatrix K C V`
   (`InformationTheory.isConnectedAbsorbingSet_fiberBlockMatrix_iff`), and proves the exact
   enumeration `|K| * Nat.choose |V| a`
   (`InformationTheory.card_connectedAbsorbingSets_fiberBlock`).

## Main declarations

* `InformationTheory.quasiDyadicPermMatrix`, `InformationTheory.baseProtographMatrix`,
  `InformationTheory.tannerCoverMatrix`, `InformationTheory.tannerCoverMatrix_apply`,
  `InformationTheory.pairWithFiber`, `InformationTheory.tannerCoverProj`,
  `InformationTheory.tannerCoverHom`, `InformationTheory.tannerDeckIso`,
  `InformationTheory.tannerCover_adj_pairWithFiber_iff`,
  `InformationTheory.tannerCoverHom_localInjective`.
* `InformationTheory.edgeShift`, `InformationTheory.tannerWalkShift`,
  `InformationTheory.liftTannerWalk`, `InformationTheory.length_liftTannerWalk`,
  `InformationTheory.map_liftTannerWalk`, `InformationTheory.eq_liftTannerWalk_of_map_eq`,
  `InformationTheory.iterateWalk`, `InformationTheory.dyadicShiftOrder`,
  `InformationTheory.liftTannerClosedTBC`, `InformationTheory.isTBC_liftTannerClosedTBC`,
  `InformationTheory.egirth_tannerProtograph_le`,
  `InformationTheory.egirth_tannerCover_le_two_mul`,
  `InformationTheory.girth_tannerCover_le_two_mul`.
* `InformationTheory.completeBipartiteParityCheck`, `InformationTheory.fiberBlockMatrix`,
  `InformationTheory.tannerGraphIdenticalPermsIso`, `InformationTheory.tannerGraphPrefixBlockIso`,
  `InformationTheory.isAbsorbingSet_completeBipartite_iff`,
  `InformationTheory.isConnectedAbsorbingSet_fiberBlockMatrix_iff`,
  `InformationTheory.card_connectedAbsorbingSets_fiberBlock`.

## Formalization notes

None.
-/

public section

namespace InformationTheory

open Matrix SimpleGraph

private lemma vec_add_self {ℓ : ℕ} (x : Fin ℓ → ZMod 2) : x + x = 0 := by
  ext i
  exact CharTwo.add_self_eq_zero (x i)

private lemma vec_add_cancel_left {ℓ : ℕ} (x y : Fin ℓ → ZMod 2) : x + (x + y) = y := by
  ext i
  exact CharTwo.add_cancel_left (x i) (y i)

private lemma vec_add_cancel_right {ℓ : ℕ} (x y : Fin ℓ → ZMod 2) : x + y + y = x := by
  ext i
  exact CharTwo.add_cancel_right (x i) (y i)

private lemma vec_add_eq_iff {ℓ : ℕ} (x y z : Fin ℓ → ZMod 2) : x + y = z ↔ y = x + z := by
  constructor
  · rintro rfl
    exact (vec_add_cancel_left x y).symm
  · rintro rfl
    exact vec_add_cancel_left x z

/-! ### 1. Dyadic Protograph Covers, Deck Automorphisms, and Walk Lifting -/

section ProtographCover

variable {C V : Type*} {ℓ : ℕ}

/-- Block dyadic matrix whose `(c, v)` entry is `dyadicPerm (shift c v)` if `mask c v` is `true`
and `0` otherwise. -/
def quasiDyadicPermMatrix (mask : Matrix C V Bool) (shift : C → V → (Fin ℓ → ZMod 2)) :
    Matrix C V (DyadicMatrix ℓ) :=
  Matrix.of fun c v ↦ if mask c v then dyadicPerm (shift c v) else 0

/-- Base binary protograph parity-check matrix associated with `mask : Matrix C V Bool`. -/
def baseProtographMatrix (mask : Matrix C V Bool) : Matrix C V (ZMod 2) :=
  Matrix.of fun c v ↦ if mask c v then 1 else 0

/-- Entry evaluation of `baseProtographMatrix mask`. -/
@[simp]
theorem baseProtographMatrix_apply (mask : Matrix C V Bool) (c : C) (v : V) :
    baseProtographMatrix mask c v = if mask c v then 1 else 0 := by
  unfold baseProtographMatrix
  rfl

/-- Flattened $2^\ell$-fold dyadic cover parity-check matrix `quasiDyadicMatrix
(quasiDyadicPermMatrix mask shift)`. -/
def tannerCoverMatrix (mask : Matrix C V Bool) (shift : C → V → (Fin ℓ → ZMod 2)) :
    Matrix (C × (Fin ℓ → ZMod 2)) (V × (Fin ℓ → ZMod 2)) (ZMod 2) :=
  quasiDyadicMatrix (quasiDyadicPermMatrix mask shift)

/-- Entry evaluation of `tannerCoverMatrix mask shift`. -/
@[simp]
theorem tannerCoverMatrix_apply (mask : Matrix C V Bool) (shift : C → V → (Fin ℓ → ZMod 2))
    (c : C) (y : Fin ℓ → ZMod 2) (v : V) (x : Fin ℓ → ZMod 2) :
    tannerCoverMatrix mask shift (c, y) (v, x) =
      if mask c v = true ∧ x + y = shift c v then 1 else 0 := by
  simp only [tannerCoverMatrix, quasiDyadicMatrix_apply, quasiDyadicPermMatrix, Matrix.of_apply]
  by_cases hm : mask c v = true
  · simp only [hm, ↓reduceIte, true_and, dyadicPerm_apply, add_comm y x]
  · simp [hm]

/-- Embed `(u, x)` into `(V × (Fin ℓ → ZMod 2)) ⊕ (C × (Fin ℓ → ZMod 2))`. -/
def pairWithFiber : V ⊕ C → (Fin ℓ → ZMod 2) →
    (V × (Fin ℓ → ZMod 2)) ⊕ (C × (Fin ℓ → ZMod 2))
  | Sum.inl v, x => Sum.inl (v, x)
  | Sum.inr c, x => Sum.inr (c, x)

/-- Natural projection from cover vertices `(V × (Fin ℓ → ZMod 2)) ⊕ (C × (Fin ℓ → ZMod 2))` to
protograph vertices `V ⊕ C`. -/
def tannerCoverProj :
    (V × (Fin ℓ → ZMod 2)) ⊕ (C × (Fin ℓ → ZMod 2)) → V ⊕ C :=
  Sum.map Prod.fst Prod.fst

/-- `pairWithFiber` is a right inverse to `tannerCoverProj`. -/
@[simp]
theorem tannerCoverProj_pairWithFiber (u : V ⊕ C) (x : Fin ℓ → ZMod 2) :
    tannerCoverProj (pairWithFiber u x) = u := by
  cases u <;> rfl

/-- Decompose any cover vertex into `pairWithFiber (tannerCoverProj w) x`. -/
theorem eq_pairWithFiber_proj :
    ∀ w : (V × (Fin ℓ → ZMod 2)) ⊕ (C × (Fin ℓ → ZMod 2)),
      ∃ x : Fin ℓ → ZMod 2, w = pairWithFiber (tannerCoverProj w) x
  | Sum.inl (_, x) => ⟨x, rfl⟩
  | Sum.inr (_, x) => ⟨x, rfl⟩

private lemma exists_eq_pairWithFiber :
    ∀ w : (V × (Fin ℓ → ZMod 2)) ⊕ (C × (Fin ℓ → ZMod 2)),
      ∃ (u : V ⊕ C) (x : Fin ℓ → ZMod 2), w = pairWithFiber u x
  | Sum.inl (v, x) => ⟨Sum.inl v, x, rfl⟩
  | Sum.inr (c, x) => ⟨Sum.inr c, x, rfl⟩

/-- `pairWithFiber` is injective in its second argument. -/
theorem pairWithFiber_injective_right (u : V ⊕ C) :
    Function.Injective (pairWithFiber (C := C) (ℓ := ℓ) u) := by
  intro x y h
  cases u <;> simp only [pairWithFiber, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h <;>
    exact h.2

/-- Edge shift `shift c v` associated with an adjacent pair `(u, b)` in the protograph. -/
def edgeShift (shift : C → V → (Fin ℓ → ZMod 2)) : V ⊕ C → V ⊕ C → (Fin ℓ → ZMod 2)
  | Sum.inl v, Sum.inr c => shift c v
  | Sum.inr c, Sum.inl v => shift c v
  | _, _ => 0

/-- Adjacency in the $2^\ell$-fold cover `tannerGraph (tannerCoverMatrix mask shift)` in terms of
`pairWithFiber` and `edgeShift`. -/
theorem tannerCover_adj_pairWithFiber_iff (mask : Matrix C V Bool)
    (shift : C → V → (Fin ℓ → ZMod 2)) (u b : V ⊕ C) (x y : Fin ℓ → ZMod 2) :
    (tannerGraph (tannerCoverMatrix mask shift)).Adj
        (pairWithFiber u x) (pairWithFiber b y) ↔
      (tannerGraph (baseProtographMatrix mask)).Adj u b ∧ y = x + edgeShift shift u b := by
  rcases u with v | c <;> rcases b with v' | c'
  · simp [pairWithFiber]
  · simp only [pairWithFiber, tannerGraph_adj_inl_inr_zmod2, tannerCoverMatrix_apply,
      baseProtographMatrix_apply, edgeShift]
    by_cases hm : mask c' v = true
    · simp only [hm, ↓reduceIte, ite_eq_left_iff, zero_ne_one, imp_false, not_not, true_and]
      exact vec_add_eq_iff x y (shift c' v)
    · simp [hm]
  · simp only [pairWithFiber, tannerGraph_adj_inr_inl_zmod2, tannerCoverMatrix_apply,
      baseProtographMatrix_apply, edgeShift]
    by_cases hm : mask c v' = true
    · simp only [hm, ↓reduceIte, ite_eq_left_iff, zero_ne_one, imp_false, not_not, true_and]
      rw [add_comm y x]
      exact vec_add_eq_iff x y (shift c v')
    · simp [hm]
  · simp [pairWithFiber]

/-- Natural covering projection `tannerGraph (tannerCoverMatrix mask shift) →g
tannerGraph (baseProtographMatrix mask)`. -/
def tannerCoverHom (mask : Matrix C V Bool) (shift : C → V → (Fin ℓ → ZMod 2)) :
    tannerGraph (tannerCoverMatrix mask shift) →g
      tannerGraph (baseProtographMatrix mask) where
  toFun := tannerCoverProj
  map_rel' := by
    intro w₁ w₂ hadj
    obtain ⟨u₁, x₁, rfl⟩ := exists_eq_pairWithFiber w₁
    obtain ⟨u₂, x₂, rfl⟩ := exists_eq_pairWithFiber w₂
    simp only [tannerCoverProj_pairWithFiber]
    exact ((tannerCover_adj_pairWithFiber_iff mask shift u₁ u₂ x₁ x₂).mp hadj).1

/-- `tannerCoverHom` agrees with `tannerCoverProj` on vertices. -/
@[simp]
theorem tannerCoverHom_apply (mask : Matrix C V Bool)
    (shift : C → V → (Fin ℓ → ZMod 2))
    (w : (V × (Fin ℓ → ZMod 2)) ⊕ (C × (Fin ℓ → ZMod 2))) :
    tannerCoverHom mask shift w = tannerCoverProj w := by
  unfold tannerCoverHom
  rfl

/-- `tannerCoverHom` sends `pairWithFiber u x` to `u`. -/
theorem tannerCoverHom_pairWithFiber (mask : Matrix C V Bool)
    (shift : C → V → (Fin ℓ → ZMod 2)) (u : V ⊕ C) (x : Fin ℓ → ZMod 2) :
    tannerCoverHom mask shift (pairWithFiber u x) = u := by
  rw [tannerCoverHom_apply, tannerCoverProj_pairWithFiber]

/-- Deck transformation automorphism of `tannerGraph (quasiDyadicMatrix M)` translating every
fiber coordinate by `z : Fin ℓ → ZMod 2`. -/
def tannerDeckIso (M : Matrix C V (DyadicMatrix ℓ)) (z : Fin ℓ → ZMod 2) :
    tannerGraph (quasiDyadicMatrix M) ≃g tannerGraph (quasiDyadicMatrix M) where
  toEquiv := Equiv.sumCongr
    ((Equiv.refl V).prodCongr (Equiv.addRight z))
    ((Equiv.refl C).prodCongr (Equiv.addRight z))
  map_rel_iff' := by
    rintro (⟨v₁, x₁⟩ | ⟨c₁, y₁⟩) (⟨v₂, x₂⟩ | ⟨c₂, y₂⟩)
    · simp
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.prodCongr_apply,
        Prod.map_apply, Equiv.refl_apply, Equiv.coe_addRight, tannerGraph_adj_inl_inr_zmod2,
        quasiDyadicMatrix_apply]
      rw [(M c₂ v₁).dyadic_rule]
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, Equiv.prodCongr_apply,
        Prod.map_apply, Equiv.refl_apply, Equiv.coe_addRight, tannerGraph_adj_inr_inl_zmod2,
        quasiDyadicMatrix_apply]
      rw [(M c₁ v₂).dyadic_rule]
    · simp

/-- `tannerCoverHom mask shift` is locally injective on every vertex neighborhood. -/
theorem tannerCoverHom_localInjective (mask : Matrix C V Bool)
    (shift : C → V → (Fin ℓ → ZMod 2))
    (u w₁ w₂ : (V × (Fin ℓ → ZMod 2)) ⊕ (C × (Fin ℓ → ZMod 2)))
    (h₁ : (tannerGraph (tannerCoverMatrix mask shift)).Adj u w₁)
    (h₂ : (tannerGraph (tannerCoverMatrix mask shift)).Adj u w₂)
    (hproj : tannerCoverHom mask shift w₁ = tannerCoverHom mask shift w₂) :
    w₁ = w₂ := by
  obtain ⟨u₀, x, rfl⟩ := exists_eq_pairWithFiber u
  obtain ⟨b₁, y₁, rfl⟩ := exists_eq_pairWithFiber w₁
  obtain ⟨b₂, y₂, rfl⟩ := exists_eq_pairWithFiber w₂
  rw [tannerCoverHom_pairWithFiber, tannerCoverHom_pairWithFiber] at hproj
  subst hproj
  obtain ⟨_, hy₁⟩ := (tannerCover_adj_pairWithFiber_iff mask shift u₀ b₁ x y₁).mp h₁
  obtain ⟨_, hy₂⟩ := (tannerCover_adj_pairWithFiber_iff mask shift u₀ b₁ x y₂).mp h₂
  rw [hy₁, hy₂]

/-- Total permutation shift (monodromy) accumulated along a walk in the base protograph. -/
def tannerWalkShift {mask : Matrix C V Bool} (shift : C → V → (Fin ℓ → ZMod 2)) :
    ∀ {u₀ u₁ : V ⊕ C}, (tannerGraph (baseProtographMatrix mask)).Walk u₀ u₁ →
      (Fin ℓ → ZMod 2)
  | _, _, Walk.nil => 0
  | u, _, @Walk.cons _ _ _ v _ _ q => edgeShift shift u v + tannerWalkShift shift q

/-- Permutation shift of `Walk.nil` is `0`. -/
@[simp]
theorem tannerWalkShift_nil {mask : Matrix C V Bool} (shift : C → V → (Fin ℓ → ZMod 2))
    (u : V ⊕ C) :
    tannerWalkShift (mask := mask) shift (Walk.nil : (tannerGraph _).Walk u u) = 0 := by
  rw [tannerWalkShift]

/-- Permutation shift of a `Walk.cons` step adds `edgeShift shift u v`. -/
@[simp]
theorem tannerWalkShift_cons {mask : Matrix C V Bool} (shift : C → V → (Fin ℓ → ZMod 2))
    {u v z : V ⊕ C} (h : (tannerGraph (baseProtographMatrix mask)).Adj u v)
    (q : (tannerGraph (baseProtographMatrix mask)).Walk v z) :
    tannerWalkShift shift (Walk.cons h q) = edgeShift shift u v + tannerWalkShift shift q := by
  rw [tannerWalkShift]

/-- Permutation shift is additive under walk concatenation. -/
@[simp]
theorem tannerWalkShift_append {mask : Matrix C V Bool} (shift : C → V → (Fin ℓ → ZMod 2)) :
    ∀ {u v z : V ⊕ C}
      (w₁ : (tannerGraph (baseProtographMatrix mask)).Walk u v)
      (w₂ : (tannerGraph (baseProtographMatrix mask)).Walk v z),
      tannerWalkShift shift (w₁.append w₂) = tannerWalkShift shift w₁ + tannerWalkShift shift w₂
  | _, _, _, Walk.nil, w₂ => by simp
  | u, _, _, @Walk.cons _ _ _ v _ h q, w₂ => by
    simp [Walk.cons_append, tannerWalkShift_append shift q w₂, add_assoc]

/-- Unique lift of a protograph walk `w : G₀.Walk u₀ u₁` starting at fiber `x₀`. -/
def liftTannerWalk (mask : Matrix C V Bool) (shift : C → V → (Fin ℓ → ZMod 2)) :
    ∀ {u₀ u₁ : V ⊕ C} (w : (tannerGraph (baseProtographMatrix mask)).Walk u₀ u₁)
      (x₀ : Fin ℓ → ZMod 2),
      (tannerGraph (tannerCoverMatrix mask shift)).Walk
        (pairWithFiber u₀ x₀) (pairWithFiber u₁ (x₀ + tannerWalkShift shift w))
  | _, _, Walk.nil, _ => Walk.copy Walk.nil rfl (by simp)
  | u, _, @Walk.cons _ _ _ v _ h q, x₀ =>
    Walk.cons
      ((tannerCover_adj_pairWithFiber_iff mask shift u v x₀ (x₀ + edgeShift shift u v)).mpr
        ⟨h, rfl⟩)
      ((liftTannerWalk mask shift q (x₀ + edgeShift shift u v)).copy rfl
        (by rw [tannerWalkShift_cons, add_assoc]))

private lemma walk_copy_cons_eq_cons_iff {α : Type*} {G : SimpleGraph α}
    {u u' b v z z' : α} (h₁ : G.Adj u b) (p₁ : G.Walk b z)
    (hu : u = u') (hz : z = z') (h₂ : G.Adj u' v) (p₂ : G.Walk v z') :
    (Walk.cons h₁ p₁).copy hu hz = Walk.cons h₂ p₂ ↔
      ∃ hb : b = v, p₁.copy hb hz = p₂ := by
  subst hu hz
  simp only [Walk.copy_rfl_rfl, Walk.cons.injEq]
  refine ⟨fun ⟨hb, hp⟩ ↦ ?_, fun ⟨hb, hp⟩ ↦ ?_⟩
  · subst hb
    exact ⟨rfl, by simpa using hp⟩
  · subst hb
    exact ⟨rfl, by simpa using hp⟩

private lemma walk_copy_cons_rfl {α : Type*} {G : SimpleGraph α}
    {u b z z' : α} (h₁ : G.Adj u b) (p₁ : G.Walk b z) (hz : z = z') :
    (Walk.cons h₁ p₁).copy rfl hz = Walk.cons h₁ (p₁.copy rfl hz) := by
  subst hz
  rfl

private lemma walk_map_nil_copy {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (f : G →g H) {u u' : α} {v : β} (hu : u = u') (hv₁ : f u = v) (hv₂ : f u' = v) :
    (((Walk.nil : G.Walk u u).copy rfl hu).map f).copy hv₁ hv₂ = Walk.nil := by
  subst hu hv₁
  rfl

/-- Lifting preserves walk length. -/
@[simp]
theorem length_liftTannerWalk (mask : Matrix C V Bool) (shift : C → V → (Fin ℓ → ZMod 2)) :
    ∀ {u₀ u₁ : V ⊕ C} (w : (tannerGraph (baseProtographMatrix mask)).Walk u₀ u₁)
      (x₀ : Fin ℓ → ZMod 2),
      (liftTannerWalk mask shift w x₀).length = w.length
  | _, _, Walk.nil, _ => by
    rw [liftTannerWalk]
    simp
  | u, _, @Walk.cons _ _ _ v _ h q, x₀ => by
    rw [liftTannerWalk]
    simp [length_liftTannerWalk mask shift q]

/-- Projecting `liftTannerWalk mask shift w x₀` recovers `w`. -/
@[simp]
theorem map_liftTannerWalk (mask : Matrix C V Bool) (shift : C → V → (Fin ℓ → ZMod 2)) :
    ∀ {u₀ u₁ : V ⊕ C} (w : (tannerGraph (baseProtographMatrix mask)).Walk u₀ u₁)
      (x₀ : Fin ℓ → ZMod 2),
      ((liftTannerWalk mask shift w x₀).map (tannerCoverHom mask shift)).copy
        (tannerCoverHom_pairWithFiber mask shift _ _)
        (tannerCoverHom_pairWithFiber mask shift _ _) = w
  | _, _, Walk.nil, _ => by
    rw [liftTannerWalk]
    exact walk_map_nil_copy _ _ _ _
  | u, _, @Walk.cons _ _ _ v _ h q, x₀ => by
    rw [liftTannerWalk, Walk.map_cons, Walk.map_copy]
    refine (walk_copy_cons_eq_cons_iff _ _ _ _ h q).mpr
      ⟨tannerCoverHom_pairWithFiber mask shift v _, ?_⟩
    rw [Walk.copy_copy]
    exact map_liftTannerWalk mask shift q (x₀ + edgeShift shift u v)

private lemma liftTannerWalk_unique_aux (mask : Matrix C V Bool)
    (shift : C → V → (Fin ℓ → ZMod 2))
    {u₀ u₁ : V ⊕ C} (w : (tannerGraph (baseProtographMatrix mask)).Walk u₀ u₁) :
    ∀ (x₀ : Fin ℓ → ZMod 2)
      {z₁ : (V × (Fin ℓ → ZMod 2)) ⊕ (C × (Fin ℓ → ZMod 2))}
      (w1 : (tannerGraph (tannerCoverMatrix mask shift)).Walk (pairWithFiber u₀ x₀) z₁),
      (∃ hz : tannerCoverHom mask shift z₁ = u₁,
        (w1.map (tannerCoverHom mask shift)).copy
          (tannerCoverHom_pairWithFiber mask shift u₀ x₀) hz = w) →
      ∃ hfib : z₁ = pairWithFiber u₁ (x₀ + tannerWalkShift shift w),
        w1.copy rfl hfib = liftTannerWalk mask shift w x₀ := by
  induction w with
  | nil =>
    intro x₀ z₁ w1 ⟨hz, hmap⟩
    cases w1 with
    | nil =>
      refine ⟨by simp, ?_⟩
      rw [liftTannerWalk]
    | cons hadj q1 =>
      have hlen := congrArg Walk.length hmap
      rw [Walk.length_copy, Walk.length_map, Walk.length_cons, Walk.length_nil] at hlen
      omega
  | @cons u v z h q ih =>
    intro x₀ z₁ w1 ⟨hz, hmap⟩
    cases w1 with
    | nil =>
      have hlen := congrArg Walk.length hmap
      rw [Walk.length_copy, Walk.length_map, Walk.length_nil, Walk.length_cons] at hlen
      omega
    | @cons _ b₁ _ hadj q1 =>
      obtain ⟨u₁', y₁, rfl⟩ := exists_eq_pairWithFiber b₁
      rw [Walk.map_cons] at hmap
      obtain ⟨hb, hq_map⟩ := (walk_copy_cons_eq_cons_iff _ _ _ _ h q).mp hmap
      have hu₁ : u₁' = v := by
        rwa [tannerCoverHom_pairWithFiber] at hb
      subst hu₁
      obtain ⟨_, rfl⟩ := (tannerCover_adj_pairWithFiber_iff mask shift u u₁' x₀ y₁).mp hadj
      obtain ⟨hfib, hq_eq⟩ := ih (x₀ + edgeShift shift u u₁') q1 ⟨hz, hq_map⟩
      have hfib' : z₁ = pairWithFiber z (x₀ + tannerWalkShift shift (Walk.cons h q)) := by
        rw [hfib, tannerWalkShift_cons, add_assoc]
      refine ⟨hfib', ?_⟩
      rw [liftTannerWalk, walk_copy_cons_rfl]
      congr 1
      subst hfib
      simp only [Walk.copy_rfl_rfl] at hq_eq
      rw [hq_eq]

/-- Uniqueness of path lifting: any walk `w1` in `tannerGraph (tannerCoverMatrix mask shift)`
starting at `pairWithFiber u₀ x₀` and projecting to `w` equals `liftTannerWalk mask shift w x₀`.
-/
theorem eq_liftTannerWalk_of_map_eq (mask : Matrix C V Bool)
    (shift : C → V → (Fin ℓ → ZMod 2))
    {u₀ u₁ : V ⊕ C} (w : (tannerGraph (baseProtographMatrix mask)).Walk u₀ u₁)
    (x₀ : Fin ℓ → ZMod 2)
    (w1 : (tannerGraph (tannerCoverMatrix mask shift)).Walk
      (pairWithFiber u₀ x₀) (pairWithFiber u₁ (x₀ + tannerWalkShift shift w)))
    (hmap : (w1.map (tannerCoverHom mask shift)).copy
      (tannerCoverHom_pairWithFiber mask shift _ _)
      (tannerCoverHom_pairWithFiber mask shift _ _) = w) :
    w1 = liftTannerWalk mask shift w x₀ := by
  obtain ⟨hfib, heq⟩ := liftTannerWalk_unique_aux mask shift w x₀ w1
    ⟨tannerCoverHom_pairWithFiber mask shift _ _, hmap⟩
  simpa using heq

/-- Repeat a closed walk `m` times. -/
def iterateWalk {α : Type*} {G : SimpleGraph α} {u : α} (w : G.Walk u u) : ℕ → G.Walk u u
  | 0 => Walk.nil
  | m + 1 => (iterateWalk w m).append w

/-- Length of `iterateWalk w m` is `m * w.length`. -/
@[simp]
theorem length_iterateWalk {α : Type*} {G : SimpleGraph α} {u : α} (w : G.Walk u u) (m : ℕ) :
    (iterateWalk w m).length = m * w.length := by
  induction m with
  | zero => simp [iterateWalk]
  | succ m ih => simp [iterateWalk, ih, Nat.succ_mul]

/-- `iterateWalk w 1` is equal to `w`. -/
@[simp]
theorem iterateWalk_one {α : Type*} {G : SimpleGraph α} {u : α} (w : G.Walk u u) :
    iterateWalk w 1 = w := by
  simp [iterateWalk]

/-- Permutation shift of `iterateWalk w m` is `m • tannerWalkShift shift w`. -/
@[simp]
theorem tannerWalkShift_iterateWalk {mask : Matrix C V Bool}
    (shift : C → V → (Fin ℓ → ZMod 2)) {u : V ⊕ C}
    (w : (tannerGraph (baseProtographMatrix mask)).Walk u u) (m : ℕ) :
    tannerWalkShift shift (iterateWalk w m) = m • tannerWalkShift shift w := by
  induction m with
  | zero => simp [iterateWalk]
  | succ m ih =>
    simp only [iterateWalk, tannerWalkShift_append, ih, succ_nsmul]

private lemma getVert_append_left {α : Type*} {G : SimpleGraph α} {u v z : α}
    (w₁ : G.Walk u v) (w₂ : G.Walk v z) {i : ℕ} (hi : i ≤ w₁.length) :
    (w₁.append w₂).getVert i = w₁.getVert i := by
  induction w₁ generalizing i with
  | nil =>
    obtain rfl : i = 0 := by simpa using hi
    simp
  | cons h q ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      simp only [Walk.cons_append, Walk.getVert_cons_succ]
      exact ih w₂ (by simp only [Walk.length_cons] at hi; omega)

private lemma getVert_append_right {α : Type*} {G : SimpleGraph α} {u v z : α}
    (w₁ : G.Walk u v) (w₂ : G.Walk v z) (i : ℕ) :
    (w₁.append w₂).getVert (w₁.length + i) = w₂.getVert i := by
  induction w₁ with
  | nil => simp
  | cons h q ih =>
    simp only [Walk.length_cons, Nat.add_right_comm, Walk.cons_append, Walk.getVert_cons_succ]
    exact ih w₂

private lemma getVert_iterateWalk {α : Type*} {G : SimpleGraph α} {u : α} (w : G.Walk u u) :
    ∀ (m i : ℕ), i ≤ m * w.length →
      (iterateWalk w m).getVert i = w.getVert (i % w.length)
  | 0, i, hi => by
    obtain rfl : i = 0 := by simpa using hi
    simp [iterateWalk]
  | m + 1, i, hi => by
    rw [iterateWalk]
    by_cases hle : i ≤ (iterateWalk w m).length
    · rw [getVert_append_left _ _ hle, getVert_iterateWalk w m i (by simpa using hle)]
    · have hlen : (iterateWalk w m).length = m * w.length := length_iterateWalk w m
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (by omega : m * w.length ≤ i)
      have hr_le : r ≤ w.length := by
        simp only [Nat.succ_mul] at hi
        omega
      rw [hr, ← hlen, getVert_append_right, hlen]
      rcases eq_or_lt_of_le hr_le with rfl | hr_lt
      · have hmod : (m * w.length + w.length) % w.length = 0 := by
          rw [← Nat.succ_mul]
          exact Nat.mul_mod_left (m + 1) w.length
        rw [hmod, w.getVert_length, w.getVert_zero]
      · rw [mul_comm m w.length, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]

/-- Repeating a TBC walk `m ≥ 1` times yields a TBC walk. -/
theorem IsTBC.iterateWalk {α : Type*} {G : SimpleGraph α} {u : α} {w : G.Walk u u}
    (hw : w.IsTBC) {m : ℕ} (hm : 1 ≤ m) :
    (InformationTheory.iterateWalk w m).IsTBC := by
  obtain ⟨_, f, hagree, hper, hadj, hnb⟩ := (Walk.isTBC_iff_periodic w).mp hw
  have ht_pos : 0 < w.length := by have := hw.three_le_length; omega
  rw [Walk.isTBC_iff_periodic]
  refine ⟨?_, f, fun i hi ↦ ?_, fun k ↦ ?_, hadj, hnb⟩
  · intro hnil
    have hlen : (InformationTheory.iterateWalk w m).length = 0 := by rw [hnil]; rfl
    rw [length_iterateWalk] at hlen
    have : 1 ≤ m * w.length := Nat.mul_pos hm ht_pos
    omega
  · rw [length_iterateWalk] at hi
    rw [getVert_iterateWalk w m i hi, ← hagree (i % w.length) (Nat.mod_lt i ht_pos).le]
    have hdiv : (i : ℤ) =
        ((i % w.length : ℕ) : ℤ) + ((i / w.length : ℕ) : ℤ) * (w.length : ℕ) := by
      have h := (Nat.div_add_mod i w.length).symm
      calc (i : ℤ) = ((w.length * (i / w.length) + i % w.length : ℕ) : ℤ) :=
            congrArg Nat.cast h
        _ = ((i % w.length : ℕ) : ℤ) + ((i / w.length : ℕ) : ℤ) * (w.length : ℕ) := by
            push_cast; ring
    have hper_mul : ∀ (n : ℕ) (z : ℤ), f (z + (n : ℤ) * (w.length : ℕ)) = f z := by
      intro n
      induction n with
      | zero => intro z; simp
      | succ n ih =>
        intro z
        have h1 : z + ((n + 1 : ℕ) : ℤ) * (w.length : ℕ) =
            (z + (n : ℤ) * (w.length : ℕ)) + (w.length : ℕ) := by push_cast; ring
        rw [h1, hper, ih z]
    rw [hdiv, hper_mul]
  · rw [length_iterateWalk]
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hm with heq | hm'
      · obtain rfl : m = 0 := by omega
        simpa using hper k
      · have h1 : k + ((m + 1) * w.length : ℕ) =
            (k + (m * w.length : ℕ)) + (w.length : ℕ) := by push_cast; ring
        rw [h1, hper, ih (by omega)]

/-- Order `1` or `2` of an element `s : Fin ℓ → ZMod 2` in the elementary abelian 2-group
$\mathbb{F}_2^\ell$. -/
def dyadicShiftOrder (s : Fin ℓ → ZMod 2) : ℕ :=
  if s = 0 then 1 else 2

/-- Definitional expansion of `dyadicShiftOrder`. -/
theorem dyadicShiftOrder_def (s : Fin ℓ → ZMod 2) :
    dyadicShiftOrder s = if s = 0 then 1 else 2 := by
  unfold dyadicShiftOrder
  rfl

/-- `dyadicShiftOrder s` is either `1` or `2`. -/
theorem dyadicShiftOrder_eq_one_or_two (s : Fin ℓ → ZMod 2) :
    dyadicShiftOrder s = 1 ∨ dyadicShiftOrder s = 2 := by
  by_cases hs : s = 0 <;> simp [dyadicShiftOrder, hs]

/-- `dyadicShiftOrder s` is at least `1` and at most `2`. -/
theorem one_le_dyadicShiftOrder (s : Fin ℓ → ZMod 2) : 1 ≤ dyadicShiftOrder s := by
  rcases dyadicShiftOrder_eq_one_or_two s with h | h <;> omega

/-- `dyadicShiftOrder s` is at most `2`. -/
theorem dyadicShiftOrder_le_two (s : Fin ℓ → ZMod 2) : dyadicShiftOrder s ≤ 2 := by
  rcases dyadicShiftOrder_eq_one_or_two s with h | h <;> omega

/-- Every element `s : Fin ℓ → ZMod 2` is annihilated by `dyadicShiftOrder s`. -/
theorem dyadicShiftOrder_nsmul_eq_zero (s : Fin ℓ → ZMod 2) :
    dyadicShiftOrder s • s = 0 := by
  by_cases hs : s = 0
  · simp [dyadicShiftOrder, hs]
  · simp [dyadicShiftOrder, hs, two_smul, vec_add_self]

/-- Closed lifted walk in `tannerGraph (tannerCoverMatrix mask shift)` obtained by repeating a
closed protograph walk `w` `dyadicShiftOrder (tannerWalkShift shift w)` times from fiber `x₀`.
-/
def liftTannerClosedTBC (mask : Matrix C V Bool) (shift : C → V → (Fin ℓ → ZMod 2))
    {u : V ⊕ C} (w : (tannerGraph (baseProtographMatrix mask)).Walk u u)
    (x₀ : Fin ℓ → ZMod 2) :
    (tannerGraph (tannerCoverMatrix mask shift)).Walk
      (pairWithFiber u x₀) (pairWithFiber u x₀) :=
  (liftTannerWalk mask shift
    (iterateWalk w (dyadicShiftOrder (tannerWalkShift shift w))) x₀).copy rfl
    (by rw [tannerWalkShift_iterateWalk, dyadicShiftOrder_nsmul_eq_zero, add_zero])

/-- Length of `liftTannerClosedTBC` is `dyadicShiftOrder (tannerWalkShift shift w) * w.length`.
-/
@[simp]
theorem length_liftTannerClosedTBC (mask : Matrix C V Bool)
    (shift : C → V → (Fin ℓ → ZMod 2))
    {u : V ⊕ C} (w : (tannerGraph (baseProtographMatrix mask)).Walk u u)
    (x₀ : Fin ℓ → ZMod 2) :
    (liftTannerClosedTBC mask shift w x₀).length =
      dyadicShiftOrder (tannerWalkShift shift w) * w.length := by
  simp [liftTannerClosedTBC]

private lemma isTBC_copy_iff {α : Type*} {G : SimpleGraph α} {u u' : α}
    (p : G.Walk u u) (h : u = u') :
    (p.copy h h).IsTBC ↔ p.IsTBC := by
  subst h
  rfl

/-- Lifting a closed TBC protograph walk produces a closed TBC walk in the cover graph. -/
theorem isTBC_liftTannerClosedTBC (mask : Matrix C V Bool)
    (shift : C → V → (Fin ℓ → ZMod 2))
    {u : V ⊕ C} {w : (tannerGraph (baseProtographMatrix mask)).Walk u u} (hw : w.IsTBC)
    (x₀ : Fin ℓ → ZMod 2) :
    (liftTannerClosedTBC mask shift w x₀).IsTBC := by
  have htbc : (iterateWalk w (dyadicShiftOrder (tannerWalkShift shift w))).IsTBC :=
    IsTBC.iterateWalk hw (one_le_dyadicShiftOrder _)
  have heq : ((liftTannerClosedTBC mask shift w x₀).map (tannerCoverHom mask shift)).copy
      (tannerCoverHom_pairWithFiber mask shift u x₀)
      (tannerCoverHom_pairWithFiber mask shift u x₀) =
      iterateWalk w (dyadicShiftOrder (tannerWalkShift shift w)) := by
    rw [liftTannerClosedTBC, Walk.map_copy, Walk.copy_copy]
    exact map_liftTannerWalk mask shift _ x₀
  have hmap : ((liftTannerClosedTBC mask shift w x₀).map (tannerCoverHom mask shift)).IsTBC :=
    (isTBC_copy_iff _ _).mp (heq.symm ▸ htbc)
  exact Walk.IsTBC.of_map (tannerCoverHom mask shift) hmap

/-- The extended girth of a $2^\ell$-fold dyadic cover is at least the extended girth of its base
protograph. -/
theorem egirth_tannerProtograph_le (mask : Matrix C V Bool)
    (shift : C → V → (Fin ℓ → ZMod 2)) :
    (tannerGraph (baseProtographMatrix mask)).egirth ≤
      (tannerGraph (tannerCoverMatrix mask shift)).egirth := by
  rw [SimpleGraph.le_egirth]
  intro w₁ c₁ hc₁
  have htbc : (c₁.map (tannerCoverHom mask shift)).IsTBC :=
    hc₁.isTBC.map (tannerCoverHom mask shift) (tannerCoverHom_localInjective mask shift)
  simpa using htbc.egirth_le_length

/-- The extended girth of a $2^\ell$-fold dyadic cover is at most twice the extended girth of its
base protograph. -/
theorem egirth_tannerCover_le_two_mul (mask : Matrix C V Bool)
    (shift : C → V → (Fin ℓ → ZMod 2)) :
    (tannerGraph (tannerCoverMatrix mask shift)).egirth ≤
      2 * (tannerGraph (baseProtographMatrix mask)).egirth := by
  by_cases hacyc : (tannerGraph (baseProtographMatrix mask)).IsAcyclic
  · rw [SimpleGraph.egirth_eq_top.mpr hacyc]
    exact le_top
  · obtain ⟨u, c, hc, hlen⟩ := SimpleGraph.exists_egirth_eq_length.mpr hacyc
    let x₀ : Fin ℓ → ZMod 2 := 0
    let c₁ := liftTannerClosedTBC mask shift c x₀
    have htbc : c₁.IsTBC := isTBC_liftTannerClosedTBC mask shift hc.isTBC x₀
    have hle_eg : (tannerGraph (tannerCoverMatrix mask shift)).egirth ≤ c₁.length :=
      htbc.egirth_le_length
    have hm_le : dyadicShiftOrder (tannerWalkShift shift c) ≤ 2 :=
      dyadicShiftOrder_le_two _
    have hlen_le : c₁.length ≤ 2 * c.length := by
      rw [length_liftTannerClosedTBC]
      exact Nat.mul_le_mul_right c.length hm_le
    calc (tannerGraph (tannerCoverMatrix mask shift)).egirth
        ≤ (c₁.length : ℕ∞) := hle_eg
      _ ≤ ((2 * c.length : ℕ) : ℕ∞) := by exact_mod_cast hlen_le
      _ = 2 * (c.length : ℕ∞) := by push_cast; rfl
      _ = 2 * (tannerGraph (baseProtographMatrix mask)).egirth := by rw [← hlen]

/-- When the base protograph is not acyclic, the girth of any $2^\ell$-fold dyadic cover satisfies
`g(H₀) ≤ g(H̃) ≤ 2 * g(H₀)`. -/
theorem girth_tannerCover_le_two_mul (mask : Matrix C V Bool)
    (shift : C → V → (Fin ℓ → ZMod 2))
    (hacyc : ¬ (tannerGraph (baseProtographMatrix mask)).IsAcyclic) :
    (tannerGraph (baseProtographMatrix mask)).girth ≤
        (tannerGraph (tannerCoverMatrix mask shift)).girth ∧
      (tannerGraph (tannerCoverMatrix mask shift)).girth ≤
        2 * (tannerGraph (baseProtographMatrix mask)).girth := by
  have h1 := egirth_tannerProtograph_le mask shift
  have h2 := egirth_tannerCover_le_two_mul mask shift
  obtain ⟨u, c, hc, hlen⟩ := SimpleGraph.exists_egirth_eq_length.mpr hacyc
  have hne1 : (tannerGraph (baseProtographMatrix mask)).egirth ≠ ⊤ := by
    rw [hlen]
    exact ENat.natCast_ne_top _
  have hne2 : (tannerGraph (tannerCoverMatrix mask shift)).egirth ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ h2
    rw [hlen]
    exact ENat.natCast_ne_top (2 * c.length)
  refine ⟨ENat.toNat_le_toNat h1 hne2, ?_⟩
  have h2' : (tannerGraph (tannerCoverMatrix mask shift)).egirth ≤
      ((2 * (tannerGraph (baseProtographMatrix mask)).girth : ℕ) : ℕ∞) := by
    simpa [SimpleGraph.girth, ENat.natCast_toNat hne1] using h2
  exact ENat.toNat_le_of_le_natCast h2'

end ProtographCover

/-! ### 2. Fiber-Diagonal Decompositions and Absorbing Sets -/

section FiberDecomposition

/-- All-ones binary parity-check matrix defining the complete bipartite Tanner graph $K_{C, V}$. -/
def completeBipartiteParityCheck (C V : Type*) : Matrix C V (ZMod 2) :=
  Matrix.of fun _ _ ↦ 1

/-- Entry evaluation of `completeBipartiteParityCheck C V`. -/
@[simp]
theorem completeBipartiteParityCheck_apply (C V : Type*) (c : C) (v : V) :
    completeBipartiteParityCheck C V c v = 1 := by
  unfold completeBipartiteParityCheck
  rfl

/-- Block-diagonal binary parity-check matrix consisting of `K` disjoint copies of $K_{C, V}$. -/
def fiberBlockMatrix (K C V : Type*) [DecidableEq K] : Matrix (C × K) (V × K) (ZMod 2) :=
  Matrix.of fun c v ↦ if c.2 = v.2 then 1 else 0

/-- Entry evaluation of `fiberBlockMatrix K C V`. -/
@[simp]
theorem fiberBlockMatrix_apply (K C V : Type*) [DecidableEq K] (c : C) (k₁ : K)
    (v : V) (k₂ : K) :
    fiberBlockMatrix K C V (c, k₁) (v, k₂) = if k₁ = k₂ then 1 else 0 := by
  unfold fiberBlockMatrix
  rfl

/-- An $m \times n$ array of identical dyadic permutation matrices `dyadicPerm s` has Tanner graph
isomorphic to `tannerGraph (fiberBlockMatrix (Fin ℓ → ZMod 2) C V)`, i.e., $2^\ell$ disjoint
copies of $K_{C, V}$. -/
def tannerGraphIdenticalPermsIso (C V : Type*) {ℓ : ℕ} (s : Fin ℓ → ZMod 2) :
    tannerGraph (quasiDyadicMatrix (Matrix.of fun (_ : C) (_ : V) ↦ dyadicPerm s)) ≃g
      tannerGraph (fiberBlockMatrix (Fin ℓ → ZMod 2) C V) where
  toEquiv := Equiv.sumCongr
    (Equiv.refl (V × (Fin ℓ → ZMod 2)))
    ((Equiv.refl C).prodCongr (Equiv.addRight s))
  map_rel_iff' := by
    rintro (⟨v₁, x₁⟩ | ⟨c₁, y₁⟩) (⟨v₂, x₂⟩ | ⟨c₂, y₂⟩)
    · simp
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
        Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_addRight, tannerGraph_adj_inl_inr_zmod2,
        fiberBlockMatrix_apply, quasiDyadicMatrix_apply, Matrix.of_apply, dyadicPerm_apply,
        ite_eq_left_iff, zero_ne_one, imp_false, not_not]
      rw [vec_add_eq_iff y₂ x₁ s, add_comm y₂ s, eq_comm]
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, Equiv.refl_apply,
        Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_addRight, tannerGraph_adj_inr_inl_zmod2,
        fiberBlockMatrix_apply, quasiDyadicMatrix_apply, Matrix.of_apply, dyadicPerm_apply,
        ite_eq_left_iff, zero_ne_one, imp_false, not_not]
      rw [vec_add_eq_iff y₁ x₂ s, add_comm y₁ s, eq_comm]
    · simp

private def bitVecSplitEquiv (k r : ℕ) :
    (Fin (k + r) → ZMod 2) ≃ (Fin k → ZMod 2) × (Fin r → ZMod 2) where
  toFun z := (fun i ↦ z (Fin.castAdd r i), fun j ↦ z (Fin.natAdd k j))
  invFun p := Fin.append p.1 p.2
  left_inv z := by
    ext i
    exact Fin.addCases (fun i₁ ↦ by simp) (fun i₂ ↦ by simp) i
  right_inv p := by
    ext i <;> simp

/-- A dyadic matrix `D : DyadicMatrix (k + r)` whose signature is supported on the first $2^k$
elements (where the upper `r` bits vanish) has Tanner graph isomorphic to
`tannerGraph (fiberBlockMatrix (Fin r → ZMod 2) (Fin k → ZMod 2) (Fin k → ZMod 2))`, i.e.,
$2^r$ disjoint copies of $K_{2^k, 2^k}$. -/
def tannerGraphPrefixBlockIso {k r : ℕ} (D : DyadicMatrix (k + r))
    (hsig : ∀ z : Fin (k + r) → ZMod 2,
      D.sig z = if (∀ j : Fin r, z (Fin.natAdd k j) = 0) then 1 else 0) :
    tannerGraph D.toMatrix ≃g
      tannerGraph (fiberBlockMatrix (Fin r → ZMod 2) (Fin k → ZMod 2) (Fin k → ZMod 2)) where
  toEquiv := Equiv.sumCongr (bitVecSplitEquiv k r) (bitVecSplitEquiv k r)
  map_rel_iff' := by
    rintro (v₁ | c₁) (v₂ | c₂)
    · simp
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, tannerGraph_adj_inl_inr_zmod2,
        bitVecSplitEquiv, Equiv.coe_fn_mk, fiberBlockMatrix_apply,
        DyadicMatrix.apply_eq_sig, hsig, Pi.add_apply]
      have hiff : (∀ j : Fin r, c₂ (Fin.natAdd k j) + v₁ (Fin.natAdd k j) = 0) ↔
          (fun j : Fin r ↦ c₂ (Fin.natAdd k j)) = fun j : Fin r ↦ v₁ (Fin.natAdd k j) := by
        simp only [funext_iff, CharTwo.add_eq_zero]
      simp [hiff]
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, tannerGraph_adj_inr_inl_zmod2,
        bitVecSplitEquiv, Equiv.coe_fn_mk, fiberBlockMatrix_apply,
        DyadicMatrix.apply_eq_sig, hsig, Pi.add_apply]
      have hiff : (∀ j : Fin r, c₁ (Fin.natAdd k j) + v₂ (Fin.natAdd k j) = 0) ↔
          (fun j : Fin r ↦ c₁ (Fin.natAdd k j)) = fun j : Fin r ↦ v₂ (Fin.natAdd k j) := by
        simp only [funext_iff, CharTwo.add_eq_zero]
      simp [hiff]
    · simp

/-- In the complete bipartite Tanner graph `tannerGraph (completeBipartiteParityCheck C V)` with
`C` nonempty, a variable subset `D : Finset V` with `1 ≤ D.card` is an `(a, b)`-absorbing set if
and only if `D.card = a`, `b = 0`, `Even a`, and `2 ≤ a`; moreover, every such absorbing set is
connected. -/
theorem isAbsorbingSet_completeBipartite_iff {C V : Type*} [Fintype C] [DecidableEq C]
    [Nonempty C] (D : Finset V) (a b : ℕ) (hpos : 1 ≤ D.card) :
    IsAbsorbingSet (completeBipartiteParityCheck C V) D a b ↔
      D.card = a ∧ b = 0 ∧ Even a ∧ 2 ≤ a := by
  have hnbr : ∀ c : C, c ∈ tannerCheckNeighborhood (completeBipartiteParityCheck C V) D := by
    intro c
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hpos
    exact (mem_tannerCheckNeighborhood_iff _ D c).mpr ⟨v₀, hv₀, rfl⟩
  have hdeg : ∀ c : C, tannerInducedDegree (completeBipartiteParityCheck C V) D c = D.card := by
    intro c
    simp [tannerInducedDegree_def]
  constructor
  · rintro ⟨rfl, hb, hlt⟩
    obtain ⟨c₀⟩ := ‹Nonempty C›
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hpos
    have hlt₀ := hlt v₀ hv₀
    have hev_nonempty : (tannerVarNeighbors (completeBipartiteParityCheck C V) v₀ ∩
        tannerEvenChecks (completeBipartiteParityCheck C V) D).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨c₁, hc₁⟩ := hev_nonempty
    have hevD : Even D.card := by
      have h := ((mem_tannerEvenChecks_iff _ D c₁).mp (Finset.mem_inter.mp hc₁).2).2
      rwa [hdeg c₁] at h
    have hodd_empty : tannerOddChecks (completeBipartiteParityCheck C V) D = ∅ := by
      ext c
      simp only [mem_tannerOddChecks_iff, hdeg c, Finset.notMem_empty, iff_false]
      exact Nat.not_odd_iff_even.mpr hevD
    have hb0 : b = 0 := by rw [← hb, hodd_empty, Finset.card_empty]
    have h2 : 2 ≤ D.card := by
      obtain ⟨k, hk⟩ := hevD
      omega
    exact ⟨rfl, hb0, hevD, h2⟩
  · rintro ⟨rfl, rfl, hevD, _⟩
    have hodd_empty : tannerOddChecks (completeBipartiteParityCheck C V) D = ∅ := by
      ext c
      simp only [mem_tannerOddChecks_iff, hdeg c, Finset.notMem_empty, iff_false]
      exact Nat.not_odd_iff_even.mpr hevD
    have hev_eq : tannerEvenChecks (completeBipartiteParityCheck C V) D = Finset.univ := by
      ext c
      simp only [mem_tannerEvenChecks_iff, hdeg c, Finset.mem_univ, iff_true]
      exact ⟨hnbr c, hevD⟩
    refine ⟨rfl, by rw [hodd_empty, Finset.card_empty], fun v _ ↦ ?_⟩
    rw [hodd_empty, hev_eq, Finset.inter_empty, Finset.card_empty]
    obtain ⟨c₀⟩ := ‹Nonempty C›
    exact Finset.card_pos.mpr ⟨c₀, Finset.mem_inter.mpr
      ⟨(mem_tannerVarNeighbors_iff _ v c₀).mpr rfl, Finset.mem_univ c₀⟩⟩

/-- Every nonempty even-cardinality variable subset in `completeBipartiteParityCheck C V` with
`C` nonempty forms a connected `(D.card, 0)`-absorbing set. -/
theorem isConnectedAbsorbingSet_completeBipartite {C V : Type*} [Fintype C] [DecidableEq C]
    [Nonempty C] (D : Finset V) (hpos : 1 ≤ D.card) (hev : Even D.card) :
    IsConnectedAbsorbingSet (completeBipartiteParityCheck C V) D D.card 0 := by
  have h2 : 2 ≤ D.card := by obtain ⟨k, hk⟩ := hev; omega
  have habs : IsAbsorbingSet (completeBipartiteParityCheck C V) D D.card 0 :=
    (isAbsorbingSet_completeBipartite_iff D D.card 0 hpos).mpr ⟨rfl, rfl, hev, h2⟩
  obtain ⟨c₀⟩ := ‹Nonempty C›
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hpos
  let H := completeBipartiteParityCheck C V
  let G' := (tannerGraph H).induce (tannerSupportVerts H D)
  have hc₀_mem : Sum.inr c₀ ∈ tannerSupportVerts H D :=
    (mem_tannerSupportVerts_inr H D c₀).mpr
      ((mem_tannerCheckNeighborhood_iff H D c₀).mpr ⟨v₀, hv₀, rfl⟩)
  have hconn : G'.Connected := by
    let _ : Nonempty (tannerSupportVerts H D) := ⟨⟨Sum.inl v₀, hv₀⟩⟩
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
    rcases x with v₁ | c₁ <;> rcases y with v₂ | c₂
    · have e₁ : G'.Adj ⟨Sum.inl v₁, hx⟩ ⟨Sum.inr c₀, hc₀_mem⟩ := by
        simp [G', H, completeBipartiteParityCheck]
      have e₂ : G'.Adj ⟨Sum.inr c₀, hc₀_mem⟩ ⟨Sum.inl v₂, hy⟩ := by
        simp [G', H, completeBipartiteParityCheck]
      exact ⟨Walk.cons e₁ (Walk.cons e₂ Walk.nil)⟩
    · have e₁ : G'.Adj ⟨Sum.inl v₁, hx⟩ ⟨Sum.inr c₂, hy⟩ := by
        simp [G', H, completeBipartiteParityCheck]
      exact ⟨Walk.cons e₁ Walk.nil⟩
    · have e₁ : G'.Adj ⟨Sum.inr c₁, hx⟩ ⟨Sum.inl v₂, hy⟩ := by
        simp [G', H, completeBipartiteParityCheck]
      exact ⟨Walk.cons e₁ Walk.nil⟩
    · have e₁ : G'.Adj ⟨Sum.inr c₁, hx⟩ ⟨Sum.inl v₀, hv₀⟩ := by
        simp [G', H, completeBipartiteParityCheck]
      have e₂ : G'.Adj ⟨Sum.inl v₀, hv₀⟩ ⟨Sum.inr c₂, hy⟩ := by
        simp [G', H, completeBipartiteParityCheck]
      exact ⟨Walk.cons e₁ (Walk.cons e₂ Walk.nil)⟩
  exact ⟨habs, hpos, hconn⟩

private def fiberEmbed (K V : Type*) (k : K) : V ↪ V × K where
  toFun v := (v, k)
  inj' _ _ h := (Prod.ext_iff.mp h).1

@[simp]
private lemma fiberEmbed_apply (K V : Type*) (k : K) (v : V) :
    fiberEmbed K V k v = (v, k) :=
  rfl

private lemma mem_map_fiberEmbed {K V : Type*} (S : Finset V) (k : K)
    (p : V × K) :
    p ∈ S.map (fiberEmbed K V k) ↔ p.1 ∈ S ∧ p.2 = k := by
  simp only [Finset.mem_map, fiberEmbed_apply]
  exact ⟨fun ⟨v, hv, heq⟩ ↦ heq ▸ ⟨hv, rfl⟩, fun ⟨hp1, hp2⟩ ↦ ⟨p.1, hp1, Prod.ext rfl hp2.symm⟩⟩

private lemma fiberComponent_const {K C V : Type*} [Fintype K] [Fintype C]
    [DecidableEq K] [DecidableEq C] (D : Finset (V × K)) :
    ∀ {x y : tannerSupportVerts (fiberBlockMatrix K C V) D},
      ((tannerGraph (fiberBlockMatrix K C V)).induce
        (tannerSupportVerts (fiberBlockMatrix K C V) D)).Adj x y →
      (match x.1 with | Sum.inl p => p.2 | Sum.inr q => q.2) =
        (match y.1 with | Sum.inl p => p.2 | Sum.inr q => q.2) := by
  rintro ⟨⟨v₁, k₁⟩ | ⟨c₁, k₁⟩, _⟩ ⟨⟨v₂, k₂⟩ | ⟨c₂, k₂⟩, _⟩ hadj
  · simp at hadj
  · simp only [SimpleGraph.induce_adj, tannerGraph_adj_inl_inr_zmod2, fiberBlockMatrix_apply]
      at hadj
    by_cases h : k₂ = k₁
    · exact h.symm
    · simp [h] at hadj
  · simp only [SimpleGraph.induce_adj, tannerGraph_adj_inr_inl_zmod2, fiberBlockMatrix_apply]
      at hadj
    by_cases h : k₁ = k₂
    · exact h
    · simp [h] at hadj
  · simp at hadj

private lemma fiberWalk_const {K C V : Type*} [Fintype K] [Fintype C]
    [DecidableEq K] [DecidableEq C] (D : Finset (V × K)) :
    ∀ {x y : tannerSupportVerts (fiberBlockMatrix K C V) D}
      (_w : ((tannerGraph (fiberBlockMatrix K C V)).induce
        (tannerSupportVerts (fiberBlockMatrix K C V) D)).Walk x y),
      (match x.1 with | Sum.inl p => p.2 | Sum.inr q => q.2) =
        (match y.1 with | Sum.inl p => p.2 | Sum.inr q => q.2)
  | _, _, Walk.nil => rfl
  | _, _, Walk.cons h q => (fiberComponent_const D h).trans (fiberWalk_const D q)

/-- Characterization of connected absorbing sets in `fiberBlockMatrix K C V`: when `C` is nonempty,
`D : Finset (V × K)` is a connected `(a, b)`-absorbing set if and only if `b = 0`, `Even a`,
`2 ≤ a`, and `D = S.image fun v ↦ (v, k)` for a unique fiber `k : K` and subset `S : Finset V`
of cardinality `a`. -/
theorem isConnectedAbsorbingSet_fiberBlockMatrix_iff {K C V : Type*}
    [Fintype K] [Fintype C] [DecidableEq K] [DecidableEq C] [DecidableEq V] [Nonempty C]
    (D : Finset (V × K)) (a b : ℕ) :
    IsConnectedAbsorbingSet (fiberBlockMatrix K C V) D a b ↔
      b = 0 ∧ Even a ∧ 2 ≤ a ∧ ∃ (k : K) (S : Finset V), S.card = a ∧
        D = S.image fun v ↦ (v, k) := by
  let H := fiberBlockMatrix K C V
  have hmap_eq_image : ∀ (k : K) (S : Finset V),
      S.map (fiberEmbed K V k) = S.image fun v ↦ (v, k) := by
    intro k S
    ext p
    simp
  simp_rw [← hmap_eq_image]
  constructor
  · rintro ⟨habs, ha1, hconn⟩
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by rw [habs.1]; omega : 0 < D.card)
    have hsame : ∀ p ∈ D, p.2 = p₀.2 := by
      intro p hp
      obtain ⟨w⟩ := hconn ⟨Sum.inl p, hp⟩ ⟨Sum.inl p₀, hp₀⟩
      exact fiberWalk_const D w
    let S : Finset V := D.image Prod.fst
    have hD_eq : D = S.map (fiberEmbed K V p₀.2) := by
      ext ⟨v, k⟩
      rw [mem_map_fiberEmbed]
      simp only [S, Finset.mem_image, Prod.exists]
      refine ⟨fun hvk ↦ ⟨⟨v, k, hvk, rfl⟩, hsame _ hvk⟩, ?_⟩
      rintro ⟨⟨v', k', hvk', rfl⟩, rfl⟩
      obtain rfl : k' = p₀.2 := hsame _ hvk'
      exact hvk'
    have hS_pos : 1 ≤ S.card := by
      have hcardD := habs.1
      rw [hD_eq, Finset.card_map] at hcardD
      omega
    have heven_checks : tannerEvenChecks H D =
        (tannerEvenChecks (completeBipartiteParityCheck C V) S).map (fiberEmbed K C p₀.2) := by
      ext ⟨c, k⟩
      rw [mem_tannerEvenChecks_iff, mem_map_fiberEmbed, mem_tannerEvenChecks_iff]
      have hdeg_eq : ∀ c' : C, tannerInducedDegree H D (c', p₀.2) =
          tannerInducedDegree (completeBipartiteParityCheck C V) S c' := by
        intro c'
        simp only [tannerInducedDegree_def, H]
        rw [hD_eq, Finset.filter_map, Finset.card_map]
        congr 1
        ext v
        simp [Function.comp_apply]
      constructor
      · rintro ⟨hc, hev⟩
        obtain ⟨⟨v, k'⟩, hvk', hadj⟩ := (mem_tannerCheckNeighborhood_iff H D (c, k)).mp hc
        have hk' : k' = p₀.2 := hsame _ hvk'
        have hk : k = p₀.2 := by
          by_contra hne
          simp [H, hne, hk'] at hadj
        subst hk
        rw [hdeg_eq c] at hev
        exact ⟨⟨(mem_tannerCheckNeighborhood_iff _ S c).mpr
          ⟨v, Finset.mem_image.mpr ⟨_, hvk', rfl⟩, rfl⟩, hev⟩, rfl⟩
      · rintro ⟨⟨hcS, hevS⟩, rfl⟩
        obtain ⟨v, hvS, _⟩ := (mem_tannerCheckNeighborhood_iff _ S c).mp hcS
        have hvp : (v, p₀.2) ∈ D := hD_eq ▸ (mem_map_fiberEmbed S p₀.2 _).mpr ⟨hvS, rfl⟩
        rw [← hdeg_eq c] at hevS
        exact ⟨(mem_tannerCheckNeighborhood_iff H D (c, p₀.2)).mpr ⟨(v, p₀.2), hvp, by simp [H]⟩,
          hevS⟩
    have hodd_checks : tannerOddChecks H D =
        (tannerOddChecks (completeBipartiteParityCheck C V) S).map (fiberEmbed K C p₀.2) := by
      ext ⟨c, k⟩
      rw [mem_tannerOddChecks_iff, mem_map_fiberEmbed, mem_tannerOddChecks_iff]
      have hdeg_eq : ∀ c' : C, tannerInducedDegree H D (c', p₀.2) =
          tannerInducedDegree (completeBipartiteParityCheck C V) S c' := by
        intro c'
        simp only [tannerInducedDegree_def, H]
        rw [hD_eq, Finset.filter_map, Finset.card_map]
        congr 1
        ext v
        simp [Function.comp_apply]
      constructor
      · intro hodd
        obtain ⟨⟨v, k'⟩, hvk'⟩ := Finset.card_pos.mp (Odd.pos hodd)
        rw [Finset.mem_filter] at hvk'
        have hk' : k' = p₀.2 := hsame _ hvk'.1
        have hk : k = p₀.2 := by
          have hadj := hvk'.2
          by_contra hne
          simp [H, hne, hk'] at hadj
        subst hk
        rw [hdeg_eq c] at hodd
        exact ⟨hodd, rfl⟩
      · rintro ⟨hodd, rfl⟩
        rwa [hdeg_eq c]
    have habsS : IsAbsorbingSet (completeBipartiteParityCheck C V) S a b := by
      refine ⟨?_, ?_, fun v hvS ↦ ?_⟩
      · rw [← habs.1, hD_eq, Finset.card_map]
      · rw [← habs.2.1, hodd_checks, Finset.card_map]
      · have hvp : (v, p₀.2) ∈ D := hD_eq ▸ (mem_map_fiberEmbed S p₀.2 _).mpr ⟨hvS, rfl⟩
        have hlt := habs.2.2 (v, p₀.2) hvp
        have h1 : (tannerVarNeighbors H (v, p₀.2) ∩ tannerOddChecks H D).card =
            (tannerVarNeighbors (completeBipartiteParityCheck C V) v ∩
              tannerOddChecks (completeBipartiteParityCheck C V) S).card := by
          rw [hodd_checks]
          refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_)
            (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun c hc ↦ ⟨(c, p₀.2), ?_, rfl⟩)
          · obtain ⟨_, hp2⟩ := Finset.mem_inter.mp hp
            rw [mem_map_fiberEmbed] at hp2
            exact Finset.mem_inter.mpr ⟨(mem_tannerVarNeighbors_iff _ v p.1).mpr rfl, hp2.1⟩
          · obtain ⟨_, hp₁2⟩ := Finset.mem_inter.mp hp₁
            obtain ⟨_, hp₂2⟩ := Finset.mem_inter.mp hp₂
            rw [mem_map_fiberEmbed] at hp₁2 hp₂2
            exact Prod.ext heq (hp₁2.2.trans hp₂2.2.symm)
          · obtain ⟨_, hc2⟩ := Finset.mem_inter.mp hc
            exact Finset.mem_inter.mpr ⟨(mem_tannerVarNeighbors_iff H _ _).mpr (by simp [H]),
              (mem_map_fiberEmbed _ p₀.2 _).mpr ⟨hc2, rfl⟩⟩
        have h2 : (tannerVarNeighbors H (v, p₀.2) ∩ tannerEvenChecks H D).card =
            (tannerVarNeighbors (completeBipartiteParityCheck C V) v ∩
              tannerEvenChecks (completeBipartiteParityCheck C V) S).card := by
          rw [heven_checks]
          refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_)
            (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun c hc ↦ ⟨(c, p₀.2), ?_, rfl⟩)
          · obtain ⟨_, hp2⟩ := Finset.mem_inter.mp hp
            rw [mem_map_fiberEmbed] at hp2
            exact Finset.mem_inter.mpr ⟨(mem_tannerVarNeighbors_iff _ v p.1).mpr rfl, hp2.1⟩
          · obtain ⟨_, hp₁2⟩ := Finset.mem_inter.mp hp₁
            obtain ⟨_, hp₂2⟩ := Finset.mem_inter.mp hp₂
            rw [mem_map_fiberEmbed] at hp₁2 hp₂2
            exact Prod.ext heq (hp₁2.2.trans hp₂2.2.symm)
          · obtain ⟨_, hc2⟩ := Finset.mem_inter.mp hc
            exact Finset.mem_inter.mpr ⟨(mem_tannerVarNeighbors_iff H _ _).mpr (by simp [H]),
              (mem_map_fiberEmbed _ p₀.2 _).mpr ⟨hc2, rfl⟩⟩
        rw [← h1, ← h2]
        exact hlt
    obtain ⟨hSa, hb0, heva, h2a⟩ :=
      (isAbsorbingSet_completeBipartite_iff S a b hS_pos).mp habsS
    exact ⟨hb0, heva, h2a, p₀.2, S, hSa, hD_eq⟩
  · rintro ⟨rfl, heva, h2a, k, S, rfl, rfl⟩
    have hS_pos : 1 ≤ S.card := by omega
    have hconnS := isConnectedAbsorbingSet_completeBipartite (C := C) S hS_pos heva
    have habsS := hconnS.1
    let D := S.map (fiberEmbed K V k)
    have hdeg_eq : ∀ c' : C, tannerInducedDegree H D (c', k) =
        tannerInducedDegree (completeBipartiteParityCheck C V) S c' := by
      intro c'
      simp only [tannerInducedDegree_def, H, D]
      rw [Finset.filter_map, Finset.card_map]
      congr 1
      ext v
      simp [Function.comp_apply]
    have hdeg_S :
        ∀ c' : C, tannerInducedDegree (completeBipartiteParityCheck C V) S c' = S.card := by
      intro c'
      simp [tannerInducedDegree_def]
    have hodd_empty : tannerOddChecks H D = ∅ := by
      ext ⟨c, k'⟩
      simp only [mem_tannerOddChecks_iff, Finset.notMem_empty, iff_false]
      by_cases hk' : k' = k
      · rw [hk', hdeg_eq c, hdeg_S c]
        exact Nat.not_odd_iff_even.mpr heva
      · have hdeg0 : tannerInducedDegree H D (c, k') = 0 := by
          simp only [tannerInducedDegree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro ⟨v, k_p⟩ hp
          rw [mem_map_fiberEmbed] at hp
          obtain ⟨_, hkp⟩ := hp
          change k_p = k at hkp
          rw [hkp]
          simp [H, hk']
        rw [hdeg0]
        decide
    have hsupp_eq : ∀ x : (V × K) ⊕ (C × K), x ∈ tannerSupportVerts H D ↔
        ∃ y ∈ tannerSupportVerts (completeBipartiteParityCheck C V) S,
          Sum.map (fiberEmbed K V k) (fiberEmbed K C k) y = x := by
      rintro (⟨v, k'⟩ | ⟨c, k'⟩)
      · rw [mem_tannerSupportVerts_inl]
        change (v, k') ∈ S.map (fiberEmbed K V k) ↔ _
        rw [mem_map_fiberEmbed]
        refine ⟨fun ⟨hv, hk'⟩ ↦ ⟨Sum.inl v, hv, by simp [show k = k' from hk'.symm]⟩, ?_⟩
        rintro ⟨v' | c', hv', heq⟩
        · simp only [Sum.map_inl, Sum.inl.injEq, fiberEmbed_apply, Prod.mk.injEq] at heq
          exact ⟨heq.1 ▸ hv', heq.2.symm⟩
        · simp at heq
      · simp only [mem_tannerSupportVerts_inr, mem_tannerCheckNeighborhood_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨v, k''⟩, hvk'', hadj⟩
          change (v, k'') ∈ S.map (fiberEmbed K V k) at hvk''
          rw [mem_map_fiberEmbed] at hvk''
          obtain ⟨hv, hk''⟩ := hvk''
          change k'' = k at hk''
          rw [hk''] at hadj
          have hk' : k' = k := by
            by_contra hne
            simp [H, hne] at hadj
          exact ⟨Sum.inr c, (mem_tannerCheckNeighborhood_iff _ S c).mpr ⟨v, hv, rfl⟩,
            by simp [hk']⟩
        · rintro ⟨v' | c', hc', heq⟩
          · simp at heq
          · simp only [Sum.map_inr, Sum.inr.injEq, fiberEmbed_apply, Prod.mk.injEq] at heq
            obtain ⟨hc_eq, hk'⟩ := heq
            rw [hc_eq] at hc'
            rw [← hk']
            obtain ⟨v, hvS, _⟩ := (mem_tannerCheckNeighborhood_iff _ S c).mp hc'
            exact ⟨(v, k), (mem_map_fiberEmbed S k _).mpr ⟨hvS, rfl⟩, by simp [H]⟩
    have habsD : IsAbsorbingSet H D S.card 0 := by
      refine ⟨Finset.card_map (fiberEmbed K V k),
        by rw [hodd_empty, Finset.card_empty], ?_⟩
      rintro ⟨v, k_p⟩ hp
      change (v, k_p) ∈ S.map (fiberEmbed K V k) at hp
      rw [mem_map_fiberEmbed] at hp
      obtain ⟨hpS, hkp⟩ := hp
      change k_p = k at hkp
      rw [hkp, hodd_empty, Finset.inter_empty, Finset.card_empty]
      obtain ⟨c₀⟩ := ‹Nonempty C›
      have hc₀_nbr : (c₀, k) ∈ tannerCheckNeighborhood H D :=
        (mem_tannerCheckNeighborhood_iff H D (c₀, k)).mpr ⟨(v, k),
          (mem_map_fiberEmbed S k _).mpr ⟨hpS, rfl⟩, by simp [H]⟩
      have hc₀_ev : (c₀, k) ∈ tannerEvenChecks H D :=
        (mem_tannerEvenChecks_iff H D (c₀, k)).mpr ⟨hc₀_nbr,
          by rw [hdeg_eq c₀, hdeg_S c₀]; exact heva⟩
      exact Finset.card_pos.mpr ⟨(c₀, k), Finset.mem_inter.mpr
        ⟨(mem_tannerVarNeighbors_iff H (v, k) (c₀, k)).mpr (by simp [H]), hc₀_ev⟩⟩
    refine ⟨habsD, hS_pos, ?_⟩
    let φ : ((tannerGraph (completeBipartiteParityCheck C V)).induce
        (tannerSupportVerts (completeBipartiteParityCheck C V) S)) ≃g
        ((tannerGraph H).induce (tannerSupportVerts H D)) :=
      { toFun := fun ⟨y, hy⟩ ↦
          ⟨Sum.map (fiberEmbed K V k) (fiberEmbed K C k) y, (hsupp_eq _).mpr ⟨y, hy, rfl⟩⟩
        invFun := fun ⟨x, hx⟩ ↦
          let h := (hsupp_eq x).mp hx
          ⟨h.choose, h.choose_spec.1⟩
        left_inv := fun ⟨y, hy⟩ ↦ by
          have hinj : Function.Injective (Sum.map (fiberEmbed K V k) (fiberEmbed K C k)) :=
            (fiberEmbed K V k).injective.sumMap (fiberEmbed K C k).injective
          ext1
          exact hinj ((hsupp_eq _).mp ((hsupp_eq _).mpr ⟨y, hy, rfl⟩)).choose_spec.2
        right_inv := fun ⟨x, hx⟩ ↦ by
          ext1
          exact ((hsupp_eq x).mp hx).choose_spec.2
        map_rel_iff' := by
          rintro ⟨v₁ | c₁, h₁⟩ ⟨v₂ | c₂, h₂⟩
          · simp
          · simp [H]
          · simp [H]
          · simp }
    exact (SimpleGraph.Iso.connected_iff φ).mp hconnS.2.2

/-- Counting connected `(a, 0)`-absorbing sets in `fiberBlockMatrix K C V`: for `C` nonempty,
`Even a`, and `2 ≤ a`, there are `Fintype.card K * Nat.choose (Fintype.card V) a` connected
`(a, 0)`-absorbing sets. -/
theorem card_connectedAbsorbingSets_fiberBlock {K C V : Type*}
    [Fintype K] [Fintype C] [Fintype V] [DecidableEq K] [DecidableEq C]
    [Nonempty C] {a : ℕ} (heva : Even a) (h2a : 2 ≤ a) :
    Nat.card {D : Finset (V × K) //
        IsConnectedAbsorbingSet (fiberBlockMatrix K C V) D a 0} =
      Fintype.card K * Nat.choose (Fintype.card V) a := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let f : K × Finset.powersetCard a (Finset.univ : Finset V) → Finset (V × K) :=
    fun ⟨k, S⟩ ↦ S.1.map (fiberEmbed K V k)
  have hf_eq : ∀ (k : K) (S : Finset V)
      (hS : S ∈ Finset.powersetCard a (Finset.univ : Finset V)),
      f ⟨k, ⟨S, hS⟩⟩ = S.image fun v ↦ (v, k) := by
    intro k S hS
    ext p
    simp [f]
  have hmem : ∀ p : K × Finset.powersetCard a (Finset.univ : Finset V),
      f p ∈ Finset.univ.filter fun D : Finset (V × K) ↦
        IsConnectedAbsorbingSet (fiberBlockMatrix K C V) D a 0 := by
    rintro ⟨k, ⟨S, hS⟩⟩
    rw [Finset.mem_filter, isConnectedAbsorbingSet_fiberBlockMatrix_iff]
    have hS' := Finset.mem_powersetCard.mp hS
    exact ⟨Finset.mem_univ _, rfl, heva, h2a, k, S, hS'.2, hf_eq k S hS⟩
  have hinj : Function.Injective f := by
    rintro ⟨k₁, ⟨S₁, hS₁_mem⟩⟩ ⟨k₂, ⟨S₂, hS₂_mem⟩⟩ heq
    have hS₁ := Finset.mem_powersetCard.mp hS₁_mem
    have hS₂ := Finset.mem_powersetCard.mp hS₂_mem
    have hpos : 0 < S₁.card := by omega
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hpos
    have hmem2 : (v₀, k₁) ∈ S₂.map (fiberEmbed K V k₂) := by
      have h1 : (v₀, k₁) ∈ f ⟨k₁, ⟨S₁, hS₁_mem⟩⟩ :=
        (mem_map_fiberEmbed S₁ k₁ _).mpr ⟨hv₀, rfl⟩
      rw [heq] at h1
      exact h1
    obtain ⟨_, hkeq⟩ := (mem_map_fiberEmbed S₂ k₂ _).mp hmem2
    change k₁ = k₂ at hkeq
    subst hkeq
    have hS_eq : S₁ = S₂ := by
      ext v
      have hiff := Finset.ext_iff.mp heq (v, k₁)
      change (v, k₁) ∈ S₁.map (fiberEmbed K V k₁) ↔
        (v, k₁) ∈ S₂.map (fiberEmbed K V k₁) at hiff
      simpa [mem_map_fiberEmbed] using hiff
    subst hS_eq
    rfl
  have hsurj : ∀ D ∈ Finset.univ.filter (fun D : Finset (V × K) ↦
      IsConnectedAbsorbingSet (fiberBlockMatrix K C V) D a 0),
      ∃ p : K × Finset.powersetCard a (Finset.univ : Finset V), f p = D := by
    intro D hD
    rw [Finset.mem_filter, isConnectedAbsorbingSet_fiberBlockMatrix_iff] at hD
    obtain ⟨_, _, _, _, k, S, hSa, rfl⟩ := hD
    have hS_mem : S ∈ Finset.powersetCard a (Finset.univ : Finset V) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hSa⟩
    exact ⟨⟨k, ⟨S, hS_mem⟩⟩, hf_eq k S hS_mem⟩
  have hcard : (Finset.univ.filter fun D : Finset (V × K) ↦
      IsConnectedAbsorbingSet (fiberBlockMatrix K C V) D a 0).card =
      (Finset.univ : Finset (K × Finset.powersetCard a (Finset.univ : Finset V))).card := by
    refine (Finset.card_bij
      (fun p _ ↦ f p) (fun p _ ↦ hmem p) (fun p₁ _ p₂ _ h ↦ hinj h)
      (fun D hD ↦ ?_)).symm
    obtain ⟨p, hp⟩ := hsurj D hD
    exact ⟨p, Finset.mem_univ p, hp⟩
  rw [hcard, Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ]

end FiberDecomposition

end InformationTheory
