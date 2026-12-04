/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Circular.Morphism

/-!
# Composite Fiber Orders and Composition of Cyclic Order Morphisms

This module constructs the composite lexicographic fiber relation
`PaperLib.Order.Circular.compFiberLE` along composable carrier maps $\sigma : C_1 \to C_2$ and
$\tau : C_2 \to C_3$, proves that the range of any total cyclic order morphism out of a totally
cyclically ordered domain inherits a total cyclic order, and establishes closure of unbundled and
bundled total and partial cyclic order morphisms under composition, left and right identity laws,
and concrete finite-circle composition examples.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Order.Circular.compFiberLE`: composite lexicographic fiber `LE` relation on
  $\{x \in C_1 \mid \tau(\sigma(x)) = d\}$.
- `PaperLib.Order.Circular.TotalCyclicOrderHom.compOfPartial`,
  `PaperLib.Order.Circular.TotalCyclicOrderHom.comp`: bundled composition of total cyclic order
  morphisms with partial and total cyclic order morphisms.
- `PaperLib.Order.Circular.CyclicOrderHom.comp`: bundled composition of partial cyclic order
  morphisms via support-restricted composite fiber relations.
- `PaperLib.Order.Circular.collapseFinThreeHom`, `PaperLib.Order.Circular.compCollapseHom`:
  concrete two-stage non-injective composition example on `Fin 4 → Fin 3 → Fin 3` exercising both
  disjuncts of `compFiberLE`.

## Main results

- `PaperLib.Order.Circular.compFiberLE_le_iff`, `PaperLib.Order.Circular.fiberLE_compFiberLE_iff`:
  fiberwise comparison characterizations of `compFiberLE`.
- `PaperLib.Order.Circular.IsTotalCyclicOrderHom.isTotalCyclicOrder_comap_range`: range
  total-cyclic-order transfer along a total cyclic order morphism.
- `PaperLib.Order.Circular.IsTotalCyclicOrderHom.compOfPartial`,
  `PaperLib.Order.Circular.IsTotalCyclicOrderHom.comp`,
  `PaperLib.Order.Circular.TotalCyclicOrderHom.id_comp`,
  `PaperLib.Order.Circular.TotalCyclicOrderHom.comp_id`: unbundled composition and left/right
  identity laws for total cyclic order morphisms.
- `PaperLib.Order.Circular.IsCyclicOrderHom.comp`,
  `PaperLib.Order.Circular.CyclicOrderHom.id_comp`,
  `PaperLib.Order.Circular.CyclicOrderHom.comp_id`: unbundled composition and left/right identity
  laws for partial cyclic order morphisms.
- `PaperLib.Order.Circular.isTotalCyclicOrderHom_compCollapseHom`,
  `PaperLib.Order.Circular.isCyclicOrderHom_compCollapseHom`,
  `PaperLib.Order.Circular.fiberLE_compCollapseHom_zero_one`,
  `PaperLib.Order.Circular.fiberLE_compCollapseHom_one_two`,
  `PaperLib.Order.Circular.not_fiberLE_compCollapseHom_two_zero`: concrete examples illustrating
  composite morphisms and both disjuncts of `compFiberLE`.

## References

* [B. A. Davey and H. A. Priestley, *Introduction to lattices and order*][davey_priestley] (2002),
  Cambridge University Press, New York, Ch. 1 & Ch. 2, doi:10.1017/cbo9780511809088, ISBN
  0-521-78451-4, MR1902334.
* [E. Riehl, *Category theory in context*][riehl2017] (2017), Dover Publications, Ch. 1, ISBN
  048680903X.

## Tags

cyclic order, circular order, morphism composition, lexicographic fiber order
-/

namespace PaperLib.Order.Circular

public section

open _root_.Order.Circular

section CompositeFiberOrder

variable {C₁ C₂ C₃ : Type*}

/-- Composite lexicographic fiber `LE` relation on $\{x \in C_1 \mid \tau(\sigma(x)) = d\}$
combining fiber relations along $\sigma : C_1 \to C_2$ and $\tau : C_2 \to C_3$: $u \le v$ holds if
and only if either $\sigma(u) \neq \sigma(v)$ and $\sigma(u) \le_\tau \sigma(v)$, or
$\sigma(u) = \sigma(v)$ and $u \le_\sigma v$. -/
@[expose, instance_reducible]
def compFiberLE (σ : C₁ → C₂) (τ : C₂ → C₃)
    (leσ : ∀ c : C₂, LE {x : C₁ // σ x = c})
    (leτ : ∀ d : C₃, LE {y : C₂ // τ y = d})
    (d : C₃) : LE {x : C₁ // τ (σ x) = d} where
  le u v :=
    (σ u.1 ≠ σ v.1 ∧ fiberLE τ leτ (σ u.1) (σ v.1)) ∨
    (σ u.1 = σ v.1 ∧ fiberLE σ leσ u.1 v.1)

/-- Definitional unfolding of `compFiberLE`. -/
lemma compFiberLE_def (σ : C₁ → C₂) (τ : C₂ → C₃)
    (leσ : ∀ c : C₂, LE {x : C₁ // σ x = c})
    (leτ : ∀ d : C₃, LE {y : C₂ // τ y = d})
    (d : C₃) :
    compFiberLE σ τ leσ leτ d =
      ⟨fun u v ↦
        (σ u.1 ≠ σ v.1 ∧ fiberLE τ leτ (σ u.1) (σ v.1)) ∨
        (σ u.1 = σ v.1 ∧ fiberLE σ leσ u.1 v.1)⟩ := rfl

/-- Characterization of order comparison in `compFiberLE`. -/
@[simp, grind =]
lemma compFiberLE_le_iff {σ : C₁ → C₂} {τ : C₂ → C₃}
    {leσ : ∀ c : C₂, LE {x : C₁ // σ x = c}}
    {leτ : ∀ d : C₃, LE {y : C₂ // τ y = d}}
    {d : C₃} {u v : {x : C₁ // τ (σ x) = d}} :
    @LE.le {x : C₁ // τ (σ x) = d} (compFiberLE σ τ leσ leτ d) u v ↔
      (σ u.1 ≠ σ v.1 ∧ fiberLE τ leτ (σ u.1) (σ v.1)) ∨
      (σ u.1 = σ v.1 ∧ fiberLE σ leσ u.1 v.1) := Iff.rfl

/-- Unbundled characterization of `fiberLE` with respect to `compFiberLE`. -/
theorem fiberLE_compFiberLE_iff {σ : C₁ → C₂} {τ : C₂ → C₃}
    {leσ : ∀ c : C₂, LE {x : C₁ // σ x = c}}
    {leτ : ∀ d : C₃, LE {y : C₂ // τ y = d}} {a b : C₁} :
    fiberLE (fun x ↦ τ (σ x)) (compFiberLE σ τ leσ leτ) a b ↔
      (σ a ≠ σ b ∧ fiberLE τ leτ (σ a) (σ b)) ∨
      (σ a = σ b ∧ fiberLE σ leσ a b) := by
  refine ⟨fun ⟨_, hle⟩ ↦ hle, fun h ↦ ?_⟩
  rcases h with ⟨hne, hτ⟩ | ⟨heq, hσ⟩
  · exact ⟨hτ.eq_map.symm, Or.inl ⟨hne, hτ⟩⟩
  · exact ⟨congrArg τ heq.symm, Or.inr ⟨heq, hσ⟩⟩

private lemma compFiberLE_id_left {C₁ C₂ : Type*} (σ : C₁ → C₂)
    (le : ∀ c : C₂, LE {x : C₁ // σ x = c}) :
    compFiberLE σ (fun x ↦ x) le (idFiberLE C₂) = le := by
  funext c
  refine fiberLE_at_ext fun u v ↦ ?_
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨u.2.trans v.2.symm, (fiberLE_iff_of_map_eq u.2 v.2).mpr h⟩⟩
  rcases h with ⟨hne, hfib⟩ | ⟨_, hfib⟩
  · exact absurd hfib.eq_map hne
  · exact (fiberLE_iff_of_map_eq u.2 v.2).mp hfib

end CompositeFiberOrder

section TotalMorphismComposition

variable {C₁ C₂ C₃ : Type*}

namespace IsTotalCyclicOrderHom

/-- If $(C_1, r_1)$ is totally cyclically ordered and $(\sigma, \mathrm{le}_\sigma)$ is a total
cyclic order morphism $(C_1, r_1) \to (C_2, r_2)$ (with no assumption on $r_2$), then the pullback
of $r_2$ to `Set.range σ` is a total cyclic order. -/
theorem isTotalCyclicOrder_comap_range
    {r₁ : C₁ → C₁ → C₁ → Prop} {r₂ : C₂ → C₂ → C₂ → Prop}
    {σ : C₁ → C₂} {leσ : ∀ c : C₂, LE {x : C₁ // σ x = c}}
    (hr₁ : IsTotalCyclicOrder r₁) (hσ : IsTotalCyclicOrderHom r₁ r₂ σ leσ) :
    IsTotalCyclicOrder (comapRel (Subtype.val : Set.range σ → C₂) r₂) := by
  -- Step 1: Choose a section `s` and establish projection and distinct-triple lifting along `σ`.
  let s : Set.range σ → C₁ := fun u ↦ u.2.choose
  have hs : ∀ u : Set.range σ, σ (s u) = u.1 := fun u ↦ u.2.choose_spec
  have hproj : ∀ {x y z : C₁}, r₁ x y z → r₂ (σ x) (σ y) (σ z) := by
    intro x y z h; rw [← hσ.2] at h; exact h.1
  have hs_proj : ∀ {u v w : Set.range σ},
      r₁ (s u) (s v) (s w) → comapRel (Subtype.val : Set.range σ → C₂) r₂ u v w := by
    intro u v w h
    simpa only [comapRel_iff, hs] using hproj h
  have hlift : ∀ {u v w : Set.range σ}, u ≠ v → v ≠ w → w ≠ u →
      comapRel (Subtype.val : Set.range σ → C₂) r₂ u v w → r₁ (s u) (s v) (s w) := by
    intro u v w huv hvw hwu hr
    rw [← hσ.2, lexCyclicOrder_iff]
    refine ⟨?_, Or.inl ⟨?_, ?_, ?_⟩⟩
    · simpa only [comapRel_iff, hs] using hr
    · rw [hs, hs]; exact Subtype.coe_ne_coe.mpr huv
    · rw [hs, hs]; exact Subtype.coe_ne_coe.mpr hvw
    · rw [hs, hs]; exact Subtype.coe_ne_coe.mpr hwu
  -- Step 2: Verify two-point reflexivity and the partial and total cyclic order axioms.
  have hrefl_left : ∀ u w : Set.range σ,
      comapRel (Subtype.val : Set.range σ → C₂) r₂ u u w :=
    fun u w ↦ hs_proj (hr₁.refl_left (s u) (s w))
  have hrefl_right : ∀ u w : Set.range σ,
      comapRel (Subtype.val : Set.range σ → C₂) r₂ u w w :=
    fun u w ↦ hs_proj (hr₁.refl_right (s u) (s w))
  have hrefl_lr : ∀ u w : Set.range σ,
      comapRel (Subtype.val : Set.range σ → C₂) r₂ u w u :=
    fun u w ↦ hs_proj (hr₁.refl_left_right (s u) (s w))
  refine ⟨⟨fun u ↦ hs_proj (hr₁.isPartialCyclicOrder.refl (s u)), ?_, ?_, ?_,
      fun u _ w _ ↦ hrefl_left u w⟩,
    fun u v w ↦ (hr₁.total (s u) (s v) (s w)).imp hs_proj hs_proj⟩
  · intro u v w h₁ h₂
    rcases eq_or_ne u v with rfl | huv; · exact Or.inl rfl
    rcases eq_or_ne v w with rfl | hvw; · exact Or.inr (Or.inl rfl)
    rcases eq_or_ne w u with rfl | hwu; · exact Or.inr (Or.inr rfl)
    rcases hr₁.isPartialCyclicOrder.antisymm (hlift huv hvw hwu h₁)
        (hlift huv.symm hwu.symm hvw.symm h₂) with
      h | h | h
    · exact Or.inl (Subtype.ext ((hs u).symm.trans ((congrArg σ h).trans (hs v))))
    · exact Or.inr (Or.inl (Subtype.ext ((hs v).symm.trans ((congrArg σ h).trans (hs w)))))
    · exact Or.inr (Or.inr (Subtype.ext ((hs w).symm.trans ((congrArg σ h).trans (hs u)))))
  · intro a b c d hab hac had hbc hbd hcd h₁ h₂
    have hs_ne : ∀ {x y : Set.range σ}, x ≠ y → s x ≠ s y :=
      fun hxy heq ↦ hxy (Subtype.ext ((hs _).symm.trans ((congrArg σ heq).trans (hs _))))
    obtain ⟨p, q⟩ := hr₁.isPartialCyclicOrder.trans_distinct (hs_ne hab) (hs_ne hac) (hs_ne had)
      (hs_ne hbc) (hs_ne hbd) (hs_ne hcd)
      (hlift hab hbc hac.symm h₁) (hlift hac hcd had.symm h₂)
    exact ⟨hs_proj p, hs_proj q⟩
  · intro u v w h
    rcases eq_or_ne u v with rfl | huv; · exact hrefl_lr u w
    rcases eq_or_ne v w with rfl | hvw; · exact hrefl_left v u
    rcases eq_or_ne w u with rfl | hwu; · exact hrefl_right v w
    exact hs_proj (hr₁.isPartialCyclicOrder.cyclic_left (hlift huv hvw hwu h))

end IsTotalCyclicOrderHom

private lemma compFiber_proj_lt_iff {σ : C₁ → C₂} {τ : C₂ → C₃}
    {leτ : ∀ d : C₃, LE {y : C₂ // τ y = d}}
    (ordτS : ∀ d : C₃, LinearOrder {y : Set.range σ // τ y.1 = d})
    (hordτS : ∀ d : C₃, (ordτS d).toLE = restrictFiberLE τ leτ (Set.range σ) d)
    {d : C₃} {u v : {x : C₁ // τ (σ x) = d}} :
    (σ u.1 ≠ σ v.1 ∧ fiberLE τ leτ (σ u.1) (σ v.1)) ↔
      @LT.lt {y : Set.range σ // τ y.1 = d} (ordτS d).toLT
        ⟨⟨σ u.1, Set.mem_range_self u.1⟩, u.2⟩ ⟨⟨σ v.1, Set.mem_range_self v.1⟩, v.2⟩ := by
  let _ : LinearOrder {y : Set.range σ // τ y.1 = d} := ordτS d
  have hle : fiberLE τ leτ (σ u.1) (σ v.1) ↔
      @LE.le {y : Set.range σ // τ y.1 = d} (ordτS d).toLE
        ⟨⟨σ u.1, Set.mem_range_self u.1⟩, u.2⟩ ⟨⟨σ v.1, Set.mem_range_self v.1⟩, v.2⟩ := by
    rw [hordτS d, restrictFiberLE_le_iff]
    exact fiberLE_iff_of_map_eq u.2 v.2
  have heq : (⟨⟨σ u.1, Set.mem_range_self u.1⟩, u.2⟩ : {y : Set.range σ // τ y.1 = d}) =
      ⟨⟨σ v.1, Set.mem_range_self v.1⟩, v.2⟩ ↔ σ u.1 = σ v.1 :=
    ⟨fun h ↦ congrArg (fun z ↦ z.1.1) h, fun h ↦ Subtype.ext (Subtype.ext h)⟩
  rw [hle, lt_iff_le_and_ne, and_comm]
  exact and_congr_right' heq.not.symm

@[instance_reducible]
private noncomputable def compFiberLinearOrder
    {σ : C₁ → C₂} {τ : C₂ → C₃}
    (ordσ : ∀ c : C₂, LinearOrder {x : C₁ // σ x = c})
    {leτ : ∀ d : C₃, LE {y : C₂ // τ y = d}}
    (ordτS : ∀ d : C₃, LinearOrder {y : Set.range σ // τ y.1 = d})
    (hordτS : ∀ d : C₃, (ordτS d).toLE = restrictFiberLE τ leτ (Set.range σ) d)
    (d : C₃) : LinearOrder {x : C₁ // τ (σ x) = d} where
  le := (compFiberLE σ τ (fun c ↦ (ordσ c).toLE) leτ d).le
  lt u v :=
    (compFiberLE σ τ (fun c ↦ (ordσ c).toLE) leτ d).le u v ∧
      ¬ (compFiberLE σ τ (fun c ↦ (ordσ c).toLE) leτ d).le v u
  le_refl u := Or.inr ⟨rfl, fiberLE_refl (fun c ↦ (ordσ c).toPreorder) u.1⟩
  le_trans u v w huv hvw := by
    let _ : LinearOrder {y : Set.range σ // τ y.1 = d} := ordτS d
    have heq_mk : ∀ {a b : {x : C₁ // τ (σ x) = d}}, σ a.1 = σ b.1 →
        (⟨⟨σ a.1, Set.mem_range_self a.1⟩, a.2⟩ : {y : Set.range σ // τ y.1 = d}) =
          ⟨⟨σ b.1, Set.mem_range_self b.1⟩, b.2⟩ := fun h ↦ Subtype.ext (Subtype.ext h)
    rcases huv with hlt₁ | ⟨heq₁, hfib₁⟩ <;> rcases hvw with hlt₂ | ⟨heq₂, hfib₂⟩
    · exact Or.inl ((compFiber_proj_lt_iff ordτS hordτS).mpr
        (lt_trans ((compFiber_proj_lt_iff ordτS hordτS).mp hlt₁)
          ((compFiber_proj_lt_iff ordτS hordτS).mp hlt₂)))
    · exact Or.inl ((compFiber_proj_lt_iff ordτS hordτS).mpr
        (heq_mk heq₂ ▸ (compFiber_proj_lt_iff ordτS hordτS).mp hlt₁))
    · exact Or.inl ((compFiber_proj_lt_iff ordτS hordτS).mpr
        ((heq_mk heq₁).symm ▸ (compFiber_proj_lt_iff ordτS hordτS).mp hlt₂))
    · exact Or.inr ⟨heq₁.trans heq₂, fiberLE_trans (fun c ↦ (ordσ c).toPreorder) hfib₁ hfib₂⟩
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm u v huv hvu := by
    let _ : LinearOrder {y : Set.range σ // τ y.1 = d} := ordτS d
    rcases huv with hlt₁ | ⟨heq₁, hfib₁⟩ <;> rcases hvu with hlt₂ | ⟨heq₂, hfib₂⟩
    · exact absurd (lt_trans ((compFiber_proj_lt_iff ordτS hordτS).mp hlt₁)
        ((compFiber_proj_lt_iff ordτS hordτS).mp hlt₂)) (lt_irrefl _)
    · exact absurd heq₂.symm hlt₁.1
    · exact absurd heq₁.symm hlt₂.1
    · exact Subtype.ext (fiberLE_antisymm (fun c ↦ (ordσ c).toPartialOrder) hfib₁ hfib₂)
  le_total u v := by
    let _ : LinearOrder {y : Set.range σ // τ y.1 = d} := ordτS d
    rcases lt_trichotomy
        (⟨⟨σ u.1, Set.mem_range_self u.1⟩, u.2⟩ : {y : Set.range σ // τ y.1 = d})
        ⟨⟨σ v.1, Set.mem_range_self v.1⟩, v.2⟩ with hlt | heq | hgt
    · exact Or.inl (Or.inl ((compFiber_proj_lt_iff ordτS hordτS).mpr hlt))
    · have hσeq : σ u.1 = σ v.1 := congrArg (fun z ↦ z.1.1) heq
      rcases fiberLE_total ordσ hσeq with h1 | h2
      · exact Or.inl (Or.inr ⟨hσeq, h1⟩)
      · exact Or.inr (Or.inr ⟨hσeq.symm, h2⟩)
    · exact Or.inr (Or.inl ((compFiber_proj_lt_iff ordτS hordτS).mpr hgt))
  toDecidableLE _ _ := Classical.propDecidable _
  toDecidableLT _ _ := Classical.propDecidable _
  toDecidableEq _ _ := Classical.propDecidable _

private lemma compFiber_two_of_ne
    {r₁ : C₁ → C₁ → C₁ → Prop} {r₂ : C₂ → C₂ → C₂ → Prop} {r₃ : C₃ → C₃ → C₃ → Prop}
    {σ : C₁ → C₂} {τ : C₂ → C₃}
    {leσ : ∀ c : C₂, LE {x : C₁ // σ x = c}}
    {leτ : ∀ d : C₃, LE {y : C₂ // τ y = d}}
    (hσ : IsTotalCyclicOrderHom r₁ r₂ σ leσ)
    (hτS : IsTotalCyclicOrderHom (comapRel (Subtype.val : Set.range σ → C₂) r₂) r₃
      (fun y : Set.range σ ↦ τ y.1) (restrictFiberLE τ leτ (Set.range σ)))
    {a b c : C₁} (habc : r₁ a b c) (htab : τ (σ a) = τ (σ b)) (htbc : τ (σ b) ≠ τ (σ c)) :
    fiberLE (fun x ↦ τ (σ x)) (compFiberLE σ τ leσ leτ) a b := by
  rw [fiberLE_compFiberLE_iff]
  have hlexσ : lexCyclicOrder σ r₂ leσ a b c := hσ.2.symm ▸ habc
  rcases eq_or_ne (σ a) (σ b) with hsab | hsab
  · have hsbc : σ b ≠ σ c := fun h ↦ htbc (congrArg τ h)
    exact Or.inr ⟨hsab, hlexσ.fiberLE_of_map_eq hsab hsbc⟩
  · let sa : Set.range σ := ⟨σ a, Set.mem_range_self a⟩
    let sb : Set.range σ := ⟨σ b, Set.mem_range_self b⟩
    let sc : Set.range σ := ⟨σ c, Set.mem_range_self c⟩
    have hlexτ : lexCyclicOrder (fun y : Set.range σ ↦ τ y.1) r₃
        (restrictFiberLE τ leτ (Set.range σ)) sa sb sc := by
      rw [hτS.2]; exact hlexσ.1
    exact Or.inl ⟨hsab, hlexτ.fiberLE_of_map_eq htab htbc⟩

private lemma compFiber_one_two_chain
    {r₁ : C₁ → C₁ → C₁ → Prop} {r₂ : C₂ → C₂ → C₂ → Prop}
    {σ : C₁ → C₂} {τ : C₂ → C₃}
    {leσ : ∀ c : C₂, LE {x : C₁ // σ x = c}}
    {leτ : ∀ d : C₃, LE {y : C₂ // τ y = d}}
    (hσ : IsTotalCyclicOrderHom r₁ r₂ σ leσ)
    (ordτS : ∀ d : C₃, LinearOrder {y : Set.range σ // τ y.1 = d})
    (hordτS : ∀ d : C₃, (ordτS d).toLE = restrictFiberLE τ leτ (Set.range σ) d)
    {a b c : C₁} (habc : r₁ a b c) (htbc : τ (σ b) = τ (σ c))
    (hsab : σ a = σ b) (hsbc : σ b ≠ σ c) :
    (fiberLE (fun x ↦ τ (σ x)) (compFiberLE σ τ leσ leτ) a b ∧
     fiberLE (fun x ↦ τ (σ x)) (compFiberLE σ τ leσ leτ) b c) ∨
    (fiberLE (fun x ↦ τ (σ x)) (compFiberLE σ τ leσ leτ) c a ∧
     fiberLE (fun x ↦ τ (σ x)) (compFiberLE σ τ leσ leτ) a b) := by
  have hlexσ : lexCyclicOrder σ r₂ leσ a b c := hσ.2.symm ▸ habc
  have hab_comp : fiberLE (fun x ↦ τ (σ x)) (compFiberLE σ τ leσ leτ) a b :=
    fiberLE_compFiberLE_iff.mpr (Or.inr ⟨hsab, hlexσ.fiberLE_of_map_eq hsab hsbc⟩)
  let sb : Set.range σ := ⟨σ b, Set.mem_range_self b⟩
  let sc : Set.range σ := ⟨σ c, Set.mem_range_self c⟩
  have htotτ : fiberLE (fun y : Set.range σ ↦ τ y.1) (fun d ↦ (ordτS d).toLE) sb sc ∨
      fiberLE (fun y : Set.range σ ↦ τ y.1) (fun d ↦ (ordτS d).toLE) sc sb :=
    fiberLE_total ordτS htbc
  rw [funext hordτS] at htotτ
  rcases htotτ with hbcτ | hcbτ
  · exact Or.inl ⟨hab_comp, fiberLE_compFiberLE_iff.mpr (Or.inl ⟨hsbc, hbcτ⟩)⟩
  · have hca_ne : σ c ≠ σ a := fun h ↦ hsbc (hsab.symm.trans h.symm)
    have hcaτ : fiberLE τ leτ (σ c) (σ a) := hsab ▸ hcbτ
    exact Or.inr ⟨fiberLE_compFiberLE_iff.mpr (Or.inl ⟨hca_ne, hcaτ⟩), hab_comp⟩

private lemma lexCyclicOrder_compOfPartial_imp
    {r₁ : C₁ → C₁ → C₁ → Prop} {r₂ : C₂ → C₂ → C₂ → Prop} {r₃ : C₃ → C₃ → C₃ → Prop}
    {σ : C₁ → C₂} {τ : C₂ → C₃}
    {leσ : ∀ c : C₂, LE {x : C₁ // σ x = c}}
    {leτ : ∀ d : C₃, LE {y : C₂ // τ y = d}}
    (hr₁ : IsTotalCyclicOrder r₁)
    (hσ : IsTotalCyclicOrderHom r₁ r₂ σ leσ)
    (hτS : IsTotalCyclicOrderHom (comapRel (Subtype.val : Set.range σ → C₂) r₂) r₃
      (fun y : Set.range σ ↦ τ y.1) (restrictFiberLE τ leτ (Set.range σ)))
    (ordτS : ∀ d : C₃, LinearOrder {y : Set.range σ // τ y.1 = d})
    (hordτS : ∀ d : C₃, (ordτS d).toLE = restrictFiberLE τ leτ (Set.range σ) d)
    {a b c : C₁} (habc : r₁ a b c) :
    lexCyclicOrder (fun x ↦ τ (σ x)) r₃ (compFiberLE σ τ leσ leτ) a b c := by
  have hlexσ : lexCyclicOrder σ r₂ leσ a b c := hσ.2.symm ▸ habc
  let sa : Set.range σ := ⟨σ a, Set.mem_range_self a⟩
  let sb : Set.range σ := ⟨σ b, Set.mem_range_self b⟩
  let sc : Set.range σ := ⟨σ c, Set.mem_range_self c⟩
  have hlexτ : lexCyclicOrder (fun y : Set.range σ ↦ τ y.1) r₃
      (restrictFiberLE τ leτ (Set.range σ)) sa sb sc := by
    rw [hτS.2]; exact hlexσ.1
  refine ⟨hlexτ.1, ?_⟩
  rcases eq_or_ne (τ (σ a)) (τ (σ b)) with htab | htab
  · rcases eq_or_ne (τ (σ b)) (τ (σ c)) with htbc | htbc
    · refine Or.inr (Or.inr ⟨htab, htbc, ?_⟩)
      rcases eq_or_ne (σ a) (σ b) with hsab | hsab
      · rcases eq_or_ne (σ b) (σ c) with hsbc | hsbc
        · rcases hlexσ.fiberLE_chain_of_map_eq hsab hsbc with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
          · exact Or.inl ⟨fiberLE_compFiberLE_iff.mpr (Or.inr ⟨hsab, p⟩),
              fiberLE_compFiberLE_iff.mpr (Or.inr ⟨hsbc, q⟩)⟩
          · exact Or.inr (Or.inl ⟨fiberLE_compFiberLE_iff.mpr (Or.inr ⟨hsbc, p⟩),
              fiberLE_compFiberLE_iff.mpr (Or.inr ⟨(hsab.trans hsbc).symm, q⟩)⟩)
          · exact Or.inr (Or.inr ⟨fiberLE_compFiberLE_iff.mpr
              (Or.inr ⟨(hsab.trans hsbc).symm, p⟩),
              fiberLE_compFiberLE_iff.mpr (Or.inr ⟨hsab, q⟩)⟩)
        · rcases compFiber_one_two_chain hσ ordτS hordτS habc htbc hsab hsbc with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
      · rcases eq_or_ne (σ b) (σ c) with hsbc | hsbc
        · rcases compFiber_one_two_chain hσ ordτS hordτS
              (hr₁.isPartialCyclicOrder.cyclic_left habc) (htab.trans htbc).symm hsbc
              (fun h ↦ hsab (hsbc.trans h).symm) with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
        · rcases eq_or_ne (σ c) (σ a) with hsca | hsca
          · rcases compFiber_one_two_chain hσ ordτS hordτS
                (hr₁.isPartialCyclicOrder.cyclic_right habc) htab hsca hsab with h | h
            · exact Or.inr (Or.inr h)
            · exact Or.inr (Or.inl h)
          · rcases hlexτ.fiberLE_chain_of_map_eq htab htbc with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
            · exact Or.inl ⟨fiberLE_compFiberLE_iff.mpr (Or.inl ⟨hsab, p⟩),
                fiberLE_compFiberLE_iff.mpr (Or.inl ⟨hsbc, q⟩)⟩
            · exact Or.inr (Or.inl ⟨fiberLE_compFiberLE_iff.mpr (Or.inl ⟨hsbc, p⟩),
                fiberLE_compFiberLE_iff.mpr (Or.inl ⟨hsca, q⟩)⟩)
            · exact Or.inr (Or.inr ⟨fiberLE_compFiberLE_iff.mpr (Or.inl ⟨hsca, p⟩),
                fiberLE_compFiberLE_iff.mpr (Or.inl ⟨hsab, q⟩)⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨htab, htbc, compFiber_two_of_ne hσ hτS habc htab htbc⟩))
  · rcases eq_or_ne (τ (σ b)) (τ (σ c)) with htbc | htbc
    · have htca : τ (σ c) ≠ τ (σ a) := fun h ↦ htab (htbc.trans h).symm
      exact Or.inr (Or.inl (Or.inr (Or.inl
        ⟨htbc, htca, compFiber_two_of_ne hσ hτS
          (hr₁.isPartialCyclicOrder.cyclic_left habc) htbc htca⟩)))
    · rcases eq_or_ne (τ (σ c)) (τ (σ a)) with htca | htca
      · exact Or.inr (Or.inl (Or.inr (Or.inr
          ⟨htca, htab, compFiber_two_of_ne hσ hτS
            (hr₁.isPartialCyclicOrder.cyclic_right habc) htca htab⟩)))
      · exact Or.inl ⟨htab, htbc, htca⟩

namespace IsTotalCyclicOrderHom

/-- Composition of a total cyclic order morphism $(\sigma, \mathrm{le}_\sigma) :
(C_1, r_1) \to (C_2, r_2)$ out of a total cyclic order with a partial cyclic order morphism
$(\tau, \mathrm{le}_\tau) : (C_2, r_2) \to (C_3, r_3)$ into a partial cyclic order yields a total
cyclic order morphism $(C_1, r_1) \to (C_3, r_3)$ under `compFiberLE`, with no cyclic-order
assumption on $r_2$. -/
theorem compOfPartial
    {r₁ : C₁ → C₁ → C₁ → Prop} {r₂ : C₂ → C₂ → C₂ → Prop} {r₃ : C₃ → C₃ → C₃ → Prop}
    {σ : C₁ → C₂} {τ : C₂ → C₃}
    {leσ : ∀ c : C₂, LE {x : C₁ // σ x = c}}
    {leτ : ∀ d : C₃, LE {y : C₂ // τ y = d}}
    (hr₁ : IsTotalCyclicOrder r₁) (hr₃ : IsPartialCyclicOrder r₃)
    (hσ : IsTotalCyclicOrderHom r₁ r₂ σ leσ) (hτ : IsCyclicOrderHom r₂ r₃ τ leτ) :
    IsTotalCyclicOrderHom r₁ r₃ (fun x ↦ τ (σ x)) (compFiberLE σ τ leσ leτ) := by
  -- Step 1: Restrict `τ` to the totally cyclically ordered range `S = Set.range σ`.
  let S : Set C₂ := Set.range σ
  have hrS : IsTotalCyclicOrder (comapRel (Subtype.val : S → C₂) r₂) :=
    isTotalCyclicOrder_comap_range hr₁ hσ
  have hτS : IsTotalCyclicOrderHom (comapRel (Subtype.val : S → C₂) r₂) r₃
      (fun y : S ↦ τ y.1) (restrictFiberLE τ leτ S) := hτ.1 S hrS
  -- Step 2: Equip each composite fiber with `compFiberLinearOrder` so `lexCyclicOrder` is partial.
  let ordσ : ∀ c : C₂, LinearOrder {x : C₁ // σ x = c} := fun c ↦ (hσ.1 c).choose
  have hordσ : (fun c ↦ (ordσ c).toLE) = leσ := funext fun c ↦ (hσ.1 c).choose_spec
  let ordτS : ∀ d : C₃, LinearOrder {y : S // τ y.1 = d} := fun d ↦ (hτS.1 d).choose
  have hordτS : ∀ d : C₃, (ordτS d).toLE = restrictFiberLE τ leτ S d :=
    fun d ↦ (hτS.1 d).choose_spec
  let ordComp : ∀ d : C₃, LinearOrder {x : C₁ // τ (σ x) = d} :=
    compFiberLinearOrder ordσ ordτS hordτS
  have hordComp : (fun d ↦ (ordComp d).toLE) = compFiberLE σ τ leσ leτ := by
    funext d; rw [← hordσ]; rfl
  refine ⟨fun d ↦ ⟨ordComp d, congrFun hordComp d⟩, ?_⟩
  have hpart : IsPartialCyclicOrder
      (lexCyclicOrder (fun x ↦ τ (σ x)) r₃ (compFiberLE σ τ leσ leτ)) := by
    rw [← hordComp]
    exact hr₃.lex (fun x ↦ τ (σ x)) (fun d ↦ (ordComp d).toPartialOrder)
  -- Step 3: Show `r₁` implies the composite `lexCyclicOrder` and conclude equality by maximality.
  have himp : ∀ ⦃a b c : C₁⦄, r₁ a b c →
      lexCyclicOrder (fun x ↦ τ (σ x)) r₃ (compFiberLE σ τ leσ leτ) a b c :=
    fun _ _ _ habc ↦ lexCyclicOrder_compOfPartial_imp hr₁ hσ hτS ordτS hordτS habc
  have htot : IsTotalCyclicOrder
      (lexCyclicOrder (fun x ↦ τ (σ x)) r₃ (compFiberLE σ τ leσ leτ)) :=
    ⟨hpart, fun a b c ↦ (hr₁.total a b c).imp (@himp _ _ _) (@himp _ _ _)⟩
  exact (hr₁.eq_of_imp htot himp).symm

/-- Specialization of `IsTotalCyclicOrderHom.compOfPartial` to composable total cyclic order
morphisms when $r_1$ and $r_2$ are total cyclic orders and $r_3$ is a partial cyclic order. -/
theorem comp
    {r₁ : C₁ → C₁ → C₁ → Prop} {r₂ : C₂ → C₂ → C₂ → Prop} {r₃ : C₃ → C₃ → C₃ → Prop}
    {σ : C₁ → C₂} {τ : C₂ → C₃}
    {leσ : ∀ c : C₂, LE {x : C₁ // σ x = c}}
    {leτ : ∀ d : C₃, LE {y : C₂ // τ y = d}}
    (hr₁ : IsTotalCyclicOrder r₁) (hr₂ : IsTotalCyclicOrder r₂) (hr₃ : IsPartialCyclicOrder r₃)
    (hτ : IsTotalCyclicOrderHom r₂ r₃ τ leτ) (hσ : IsTotalCyclicOrderHom r₁ r₂ σ leσ) :
    IsTotalCyclicOrderHom r₁ r₃ (fun x ↦ τ (σ x)) (compFiberLE σ τ leσ leτ) :=
  compOfPartial hr₁ hr₃ hσ ((isCyclicOrderHom_iff_isTotalCyclicOrderHom hr₂).mpr hτ)

end IsTotalCyclicOrderHom

namespace TotalCyclicOrderHom

/-- Bundled composition `compOfPartial hr₁ hr₃ m₁ m₂` of a `TotalCyclicOrderHom`
$(C_1, r_1) \to (C_2, r_2)$ with a `CyclicOrderHom` $(C_2, r_2) \to (C_3, r_3)$ (assuming
`IsTotalCyclicOrder r₁` and `IsPartialCyclicOrder r₃`, with no assumption on $r_2$). -/
@[expose]
def compOfPartial
    {r₁ : C₁ → C₁ → C₁ → Prop} {r₂ : C₂ → C₂ → C₂ → Prop} {r₃ : C₃ → C₃ → C₃ → Prop}
    (hr₁ : IsTotalCyclicOrder r₁) (hr₃ : IsPartialCyclicOrder r₃)
    (m₁ : TotalCyclicOrderHom r₁ r₂) (m₂ : CyclicOrderHom r₂ r₃) :
    TotalCyclicOrderHom r₁ r₃ where
  toFun x := m₂.toFun (m₁.toFun x)
  leFib := compFiberLE m₁.toFun m₂.toFun m₁.leFib m₂.leFib
  isTotalCyclicOrderHom' :=
    IsTotalCyclicOrderHom.compOfPartial hr₁ hr₃ m₁.isTotalCyclicOrderHom m₂.isCyclicOrderHom

/-- Definitional unfolding of `TotalCyclicOrderHom.compOfPartial`. -/
lemma compOfPartial_def
    {r₁ : C₁ → C₁ → C₁ → Prop} {r₂ : C₂ → C₂ → C₂ → Prop} {r₃ : C₃ → C₃ → C₃ → Prop}
    (hr₁ : IsTotalCyclicOrder r₁) (hr₃ : IsPartialCyclicOrder r₃)
    (m₁ : TotalCyclicOrderHom r₁ r₂) (m₂ : CyclicOrderHom r₂ r₃) :
    compOfPartial hr₁ hr₃ m₁ m₂ =
      ⟨fun x ↦ m₂.toFun (m₁.toFun x), compFiberLE m₁.toFun m₂.toFun m₁.leFib m₂.leFib,
        IsTotalCyclicOrderHom.compOfPartial hr₁ hr₃
          m₁.isTotalCyclicOrderHom m₂.isCyclicOrderHom⟩ := rfl

/-- Evaluating the underlying map of `compOfPartial hr₁ hr₃ m₁ m₂` composes `m₂.toFun` after
`m₁.toFun`. -/
@[simp, grind =]
lemma compOfPartial_toFun
    {r₁ : C₁ → C₁ → C₁ → Prop} {r₂ : C₂ → C₂ → C₂ → Prop} {r₃ : C₃ → C₃ → C₃ → Prop}
    (hr₁ : IsTotalCyclicOrder r₁) (hr₃ : IsPartialCyclicOrder r₃)
    (m₁ : TotalCyclicOrderHom r₁ r₂) (m₂ : CyclicOrderHom r₂ r₃) (x : C₁) :
    (compOfPartial hr₁ hr₃ m₁ m₂).toFun x = m₂.toFun (m₁.toFun x) := rfl

/-- The fiber relation of `compOfPartial hr₁ hr₃ m₁ m₂` is the composite fiber relation
`compFiberLE`. -/
@[simp, grind =]
lemma compOfPartial_leFib
    {r₁ : C₁ → C₁ → C₁ → Prop} {r₂ : C₂ → C₂ → C₂ → Prop} {r₃ : C₃ → C₃ → C₃ → Prop}
    (hr₁ : IsTotalCyclicOrder r₁) (hr₃ : IsPartialCyclicOrder r₃)
    (m₁ : TotalCyclicOrderHom r₁ r₂) (m₂ : CyclicOrderHom r₂ r₃) (d : C₃) :
    (compOfPartial hr₁ hr₃ m₁ m₂).leFib d =
      compFiberLE m₁.toFun m₂.toFun m₁.leFib m₂.leFib d := rfl

/-- Bundled composition `comp hr₁ hr₂ hr₃ m₂ m₁` of two `TotalCyclicOrderHom`s when $r_1$ and $r_2$
are total cyclic orders and $r_3$ is a partial cyclic order. -/
@[expose]
def comp
    {r₁ : C₁ → C₁ → C₁ → Prop} {r₂ : C₂ → C₂ → C₂ → Prop} {r₃ : C₃ → C₃ → C₃ → Prop}
    (hr₁ : IsTotalCyclicOrder r₁) (hr₂ : IsTotalCyclicOrder r₂) (hr₃ : IsPartialCyclicOrder r₃)
    (m₂ : TotalCyclicOrderHom r₂ r₃) (m₁ : TotalCyclicOrderHom r₁ r₂) :
    TotalCyclicOrderHom r₁ r₃ where
  toFun x := m₂.toFun (m₁.toFun x)
  leFib := compFiberLE m₁.toFun m₂.toFun m₁.leFib m₂.leFib
  isTotalCyclicOrderHom' :=
    IsTotalCyclicOrderHom.comp hr₁ hr₂ hr₃ m₂.isTotalCyclicOrderHom m₁.isTotalCyclicOrderHom

/-- Definitional unfolding of `TotalCyclicOrderHom.comp`. -/
lemma comp_def
    {r₁ : C₁ → C₁ → C₁ → Prop} {r₂ : C₂ → C₂ → C₂ → Prop} {r₃ : C₃ → C₃ → C₃ → Prop}
    (hr₁ : IsTotalCyclicOrder r₁) (hr₂ : IsTotalCyclicOrder r₂) (hr₃ : IsPartialCyclicOrder r₃)
    (m₂ : TotalCyclicOrderHom r₂ r₃) (m₁ : TotalCyclicOrderHom r₁ r₂) :
    comp hr₁ hr₂ hr₃ m₂ m₁ =
      ⟨fun x ↦ m₂.toFun (m₁.toFun x), compFiberLE m₁.toFun m₂.toFun m₁.leFib m₂.leFib,
        IsTotalCyclicOrderHom.comp hr₁ hr₂ hr₃
          m₂.isTotalCyclicOrderHom m₁.isTotalCyclicOrderHom⟩ := rfl

/-- Evaluating the underlying map of `comp hr₁ hr₂ hr₃ m₂ m₁` composes `m₂.toFun` after
`m₁.toFun`. -/
@[simp, grind =]
lemma comp_toFun
    {r₁ : C₁ → C₁ → C₁ → Prop} {r₂ : C₂ → C₂ → C₂ → Prop} {r₃ : C₃ → C₃ → C₃ → Prop}
    (hr₁ : IsTotalCyclicOrder r₁) (hr₂ : IsTotalCyclicOrder r₂) (hr₃ : IsPartialCyclicOrder r₃)
    (m₂ : TotalCyclicOrderHom r₂ r₃) (m₁ : TotalCyclicOrderHom r₁ r₂) (x : C₁) :
    (comp hr₁ hr₂ hr₃ m₂ m₁).toFun x = m₂.toFun (m₁.toFun x) := rfl

/-- The fiber relation of `comp hr₁ hr₂ hr₃ m₂ m₁` is the composite fiber relation
`compFiberLE`. -/
@[simp, grind =]
lemma comp_leFib
    {r₁ : C₁ → C₁ → C₁ → Prop} {r₂ : C₂ → C₂ → C₂ → Prop} {r₃ : C₃ → C₃ → C₃ → Prop}
    (hr₁ : IsTotalCyclicOrder r₁) (hr₂ : IsTotalCyclicOrder r₂) (hr₃ : IsPartialCyclicOrder r₃)
    (m₂ : TotalCyclicOrderHom r₂ r₃) (m₁ : TotalCyclicOrderHom r₁ r₂) (d : C₃) :
    (comp hr₁ hr₂ hr₃ m₂ m₁).leFib d =
      compFiberLE m₁.toFun m₂.toFun m₁.leFib m₂.leFib d := rfl

/-- Left identity law for `TotalCyclicOrderHom.comp`. -/
@[simp]
theorem id_comp
    {r₁ : C₁ → C₁ → C₁ → Prop} {r₂ : C₂ → C₂ → C₂ → Prop}
    (hr₁ : IsTotalCyclicOrder r₁) (hr₂ : IsTotalCyclicOrder r₂)
    (m : TotalCyclicOrderHom r₁ r₂) :
    comp hr₁ hr₂ hr₂.isPartialCyclicOrder (_root_.Order.Circular.TotalCyclicOrderHom.id r₂) m =
      m := by
  rcases m with ⟨σ, le, hm⟩
  rw [comp_def, _root_.Order.Circular.TotalCyclicOrderHom.id_def]
  dsimp only
  exact _root_.Order.Circular.TotalCyclicOrderHom.ext rfl (heq_of_eq (compFiberLE_id_left σ le))

/-- Right identity law for `TotalCyclicOrderHom.comp`. -/
@[simp]
theorem comp_id
    {r₁ : C₁ → C₁ → C₁ → Prop} {r₂ : C₂ → C₂ → C₂ → Prop}
    (hr₁ : IsTotalCyclicOrder r₁) (hr₂ : IsPartialCyclicOrder r₂)
    (m : TotalCyclicOrderHom r₁ r₂) :
    comp hr₁ hr₁ hr₂ m (_root_.Order.Circular.TotalCyclicOrderHom.id r₁) = m := by
  rcases m with ⟨σ, le, hm⟩
  rw [comp_def, _root_.Order.Circular.TotalCyclicOrderHom.id_def]
  dsimp only
  have hle : compFiberLE (fun x ↦ x) σ (idFiberLE C₁) le = le := by
    funext c; refine fiberLE_at_ext fun u v ↦ ?_
    rw [compFiberLE_le_iff]
    obtain ⟨L, hL⟩ := hm.1 c
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ⟨_, hfib⟩ | ⟨heq, _⟩
      · exact (fiberLE_iff_of_map_eq u.2 v.2).mp hfib
      · have huv : u = v := Subtype.ext heq
        subst huv; let _ := L.toPreorder; rw [← hL]
    · rcases eq_or_ne u.1 v.1 with heq | hne
      · exact Or.inr ⟨heq, ⟨heq.symm, trivial⟩⟩
      · exact Or.inl ⟨hne, (fiberLE_iff_of_map_eq u.2 v.2).mpr h⟩
  exact _root_.Order.Circular.TotalCyclicOrderHom.ext rfl (heq_of_eq hle)

end TotalCyclicOrderHom

end TotalMorphismComposition

section PartialMorphismComposition

variable {C₁ C₂ C₃ : Type*}

namespace IsCyclicOrderHom

/-- Composition of morphisms of partially cyclically ordered sets: if $r_3$ is a partial cyclic
order and $(\sigma, \mathrm{le}_\sigma) : (C_1, r_1) \to (C_2, r_2)$ and
$(\tau, \mathrm{le}_\tau) : (C_2, r_2) \to (C_3, r_3)$ satisfy `IsCyclicOrderHom`, then equipping
$\tau \circ \sigma$ with `supportedFiberLE r₁ (fun x ↦ τ (σ x)) (compFiberLE σ τ leσ leτ)` yields
an `IsCyclicOrderHom` $(C_1, r_1) \to (C_3, r_3)$. -/
theorem comp
    {r₁ : C₁ → C₁ → C₁ → Prop} {r₂ : C₂ → C₂ → C₂ → Prop} {r₃ : C₃ → C₃ → C₃ → Prop}
    {σ : C₁ → C₂} {τ : C₂ → C₃}
    {leσ : ∀ c : C₂, LE {x : C₁ // σ x = c}}
    {leτ : ∀ d : C₃, LE {y : C₂ // τ y = d}}
    (hr₃ : IsPartialCyclicOrder r₃)
    (hτ : IsCyclicOrderHom r₂ r₃ τ leτ) (hσ : IsCyclicOrderHom r₁ r₂ σ leσ) :
    IsCyclicOrderHom r₁ r₃ (fun x ↦ τ (σ x))
      (supportedFiberLE r₁ (fun x ↦ τ (σ x)) (compFiberLE σ τ leσ leτ)) := by
  refine ⟨fun T hrT ↦ ?_, fun x y ⟨_, hle⟩ ↦ hle.2⟩
  have hcompT : IsTotalCyclicOrderHom (comapRel (Subtype.val : T → C₁) r₁) r₃
      (fun x : T ↦ τ (σ x.1)) (compFiberLE (fun x : T ↦ σ x.1) τ (restrictFiberLE σ leσ T) leτ) :=
    IsTotalCyclicOrderHom.compOfPartial hrT hr₃ (hσ.1 T hrT) hτ
  have hle_eq : restrictFiberLE (fun x ↦ τ (σ x))
      (supportedFiberLE r₁ (fun x ↦ τ (σ x)) (compFiberLE σ τ leσ leτ)) T =
      compFiberLE (fun x : T ↦ σ x.1) τ (restrictFiberLE σ leσ T) leτ := by
    funext d; exact fiberLE_at_ext fun u v ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, T, hrT, u.1.2, v.1.2⟩⟩
  rwa [hle_eq]

end IsCyclicOrderHom

namespace CyclicOrderHom

/-- Bundled composition `comp hr₃ m₂ m₁` of two partial cyclic order morphisms `CyclicOrderHom`
when $r_3$ is a partial cyclic order. -/
@[expose]
def comp
    {r₁ : C₁ → C₁ → C₁ → Prop} {r₂ : C₂ → C₂ → C₂ → Prop} {r₃ : C₃ → C₃ → C₃ → Prop}
    (hr₃ : IsPartialCyclicOrder r₃)
    (m₂ : CyclicOrderHom r₂ r₃) (m₁ : CyclicOrderHom r₁ r₂) :
    CyclicOrderHom r₁ r₃ where
  toFun x := m₂.toFun (m₁.toFun x)
  leFib := supportedFiberLE r₁ (fun x ↦ m₂.toFun (m₁.toFun x))
    (compFiberLE m₁.toFun m₂.toFun m₁.leFib m₂.leFib)
  isCyclicOrderHom' := IsCyclicOrderHom.comp hr₃ m₂.isCyclicOrderHom m₁.isCyclicOrderHom

/-- Definitional unfolding of `CyclicOrderHom.comp`. -/
lemma comp_def
    {r₁ : C₁ → C₁ → C₁ → Prop} {r₂ : C₂ → C₂ → C₂ → Prop} {r₃ : C₃ → C₃ → C₃ → Prop}
    (hr₃ : IsPartialCyclicOrder r₃)
    (m₂ : CyclicOrderHom r₂ r₃) (m₁ : CyclicOrderHom r₁ r₂) :
    comp hr₃ m₂ m₁ =
      ⟨fun x ↦ m₂.toFun (m₁.toFun x),
        supportedFiberLE r₁ (fun x ↦ m₂.toFun (m₁.toFun x))
          (compFiberLE m₁.toFun m₂.toFun m₁.leFib m₂.leFib),
        IsCyclicOrderHom.comp hr₃ m₂.isCyclicOrderHom m₁.isCyclicOrderHom⟩ := rfl

/-- Evaluating the underlying map of `comp hr₃ m₂ m₁` composes `m₂.toFun` after `m₁.toFun`. -/
@[simp, grind =]
lemma comp_toFun
    {r₁ : C₁ → C₁ → C₁ → Prop} {r₂ : C₂ → C₂ → C₂ → Prop} {r₃ : C₃ → C₃ → C₃ → Prop}
    (hr₃ : IsPartialCyclicOrder r₃)
    (m₂ : CyclicOrderHom r₂ r₃) (m₁ : CyclicOrderHom r₁ r₂) (x : C₁) :
    (comp hr₃ m₂ m₁).toFun x = m₂.toFun (m₁.toFun x) := rfl

/-- The fiber relation of `comp hr₃ m₂ m₁` is the support-restricted composite fiber
relation. -/
@[simp, grind =]
lemma comp_leFib
    {r₁ : C₁ → C₁ → C₁ → Prop} {r₂ : C₂ → C₂ → C₂ → Prop} {r₃ : C₃ → C₃ → C₃ → Prop}
    (hr₃ : IsPartialCyclicOrder r₃)
    (m₂ : CyclicOrderHom r₂ r₃) (m₁ : CyclicOrderHom r₁ r₂) (d : C₃) :
    (comp hr₃ m₂ m₁).leFib d =
      supportedFiberLE r₁ (fun x ↦ m₂.toFun (m₁.toFun x))
        (compFiberLE m₁.toFun m₂.toFun m₁.leFib m₂.leFib) d := rfl

/-- Left identity law for `CyclicOrderHom.comp`. -/
@[simp]
theorem id_comp
    {r₁ : C₁ → C₁ → C₁ → Prop} {r₂ : C₂ → C₂ → C₂ → Prop}
    (hr₂ : IsPartialCyclicOrder r₂) (m : CyclicOrderHom r₁ r₂) :
    comp hr₂ (_root_.Order.Circular.CyclicOrderHom.id hr₂) m = m := by
  rcases m with ⟨σ, le, hm⟩
  rw [comp_def, _root_.Order.Circular.CyclicOrderHom.id_def]
  dsimp only
  have hle : supportedFiberLE r₁ σ (compFiberLE σ (fun x ↦ x) le (idFiberLE C₂)) = le := by
    rw [compFiberLE_id_left]
    exact hm.supportedFiberLE_eq
  exact _root_.Order.Circular.CyclicOrderHom.ext rfl (heq_of_eq hle)

/-- Right identity law for `CyclicOrderHom.comp`. -/
@[simp]
theorem comp_id
    {r₁ : C₁ → C₁ → C₁ → Prop} {r₂ : C₂ → C₂ → C₂ → Prop}
    (hr₁ : IsPartialCyclicOrder r₁) (hr₂ : IsPartialCyclicOrder r₂)
    (m : CyclicOrderHom r₁ r₂) :
    comp hr₂ m (_root_.Order.Circular.CyclicOrderHom.id hr₁) = m := by
  rcases m with ⟨σ, le, hm⟩
  rw [comp_def, _root_.Order.Circular.CyclicOrderHom.id_def]
  dsimp only
  have hle : supportedFiberLE r₁ σ (compFiberLE (fun x ↦ x) σ (idFiberLE C₁) le) = le := by
    funext c; refine fiberLE_at_ext fun u v ↦ ?_
    rw [supportedFiberLE_le_iff, compFiberLE_le_iff]
    refine ⟨fun ⟨h, T, hrT, hu, _⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ⟨_, hfib⟩ | ⟨heq, _⟩
      · exact (fiberLE_iff_of_map_eq u.2 v.2).mp hfib
      · have huv : u = v := Subtype.ext heq
        subst huv
        obtain ⟨L, hL⟩ := (hm.1 T hrT).1 c
        have hrefl : @LE.le _ (restrictFiberLE σ le T c) ⟨⟨u.1, hu⟩, u.2⟩
            ⟨⟨u.1, hu⟩, u.2⟩ := by let _ := L.toPreorder; rw [← hL]
        exact hrefl
    · have hfib : fiberLE σ le u.1 v.1 := (fiberLE_iff_of_map_eq u.2 v.2).mpr h
      refine ⟨?_, hm.2 hfib⟩
      rcases eq_or_ne u.1 v.1 with heq | hne
      · exact Or.inr ⟨heq, ⟨heq.symm, trivial⟩⟩
      · exact Or.inl ⟨hne, hfib⟩
  exact _root_.Order.Circular.CyclicOrderHom.ext rfl (heq_of_eq hle)

end CyclicOrderHom

end PartialMorphismComposition

section FiniteCircleExamples

attribute [local instance] decidableBtwFin decidableSbtwFin

private lemma comapRel_finCastSucc_btw :
    comapRel (Fin.castSucc : Fin 3 → Fin 4) (Btw.btw (α := Fin 4)) = Btw.btw (α := Fin 3) := by
  ext a b c; simp only [comapRel_iff]; revert a b c; decide

/-- Non-injective non-surjective bundled `TotalCyclicOrderHom` on `Fin 3 → Fin 3` collapsing
`{0, 1}` onto `0` and sending `2 ↦ 1`, obtained by pulling back `collapseArcMap` along
`Fin.castSucc : Fin 3 → Fin 4`. -/
@[expose]
noncomputable def collapseFinThreeHom :
    TotalCyclicOrderHom (Btw.btw (α := Fin 3)) (Btw.btw (α := Fin 3)) where
  toFun i := collapseArcMap (Fin.castSucc i)
  leFib := precompTargetFiberLE (fun i : Fin 3 ↦ collapseArcMap (Fin.castSucc i)) id
    (fun ξ ↦ ⟨fun u v ↦
      @LE.le _ (monotoneCircleMapFiberLE collapseArcMap ξ) ⟨Fin.castSucc u.1, u.2⟩
        ⟨Fin.castSucc v.1, v.2⟩⟩)
  isTotalCyclicOrderHom' := by
    let T : Set (Fin 4) := Set.range (Fin.castSucc : Fin 3 → Fin 4)
    let e : Fin 3 ≃ T := Equiv.ofInjective Fin.castSucc (Fin.castSucc_injective 3)
    have hrest := collapseArcMap.isTotalCyclicOrderHom.restrict T
    refine (_root_.Order.Circular.IsTotalCyclicOrderHom.congr_dom
      (leA := precompTargetFiberLE (fun i : Fin 3 ↦ collapseArcMap (Fin.castSucc i)) id
        (fun ξ ↦ ⟨fun u v ↦
          @LE.le _ (monotoneCircleMapFiberLE collapseArcMap ξ) ⟨Fin.castSucc u.1, u.2⟩
            ⟨Fin.castSucc v.1, v.2⟩⟩))
      e ?_ (fun _ _ _ ↦ Iff.rfl)).mpr hrest
    intro x y z
    exact (iff_of_eq (congrFun (congrFun (congrFun comapRel_finCastSucc_btw x) y) z)).symm

/-- Definitional unfolding of `collapseFinThreeHom`. -/
lemma collapseFinThreeHom_def :
    collapseFinThreeHom =
      ⟨fun i ↦ collapseArcMap (Fin.castSucc i),
        precompTargetFiberLE (fun i : Fin 3 ↦ collapseArcMap (Fin.castSucc i)) id
          (fun ξ ↦ ⟨fun u v ↦
            @LE.le _ (monotoneCircleMapFiberLE collapseArcMap ξ) ⟨Fin.castSucc u.1, u.2⟩
              ⟨Fin.castSucc v.1, v.2⟩⟩),
        collapseFinThreeHom.isTotalCyclicOrderHom⟩ := rfl

/-- Evaluating the underlying map of `collapseFinThreeHom` applies `collapseArcMap` to
`Fin.castSucc i`. -/
@[simp, grind =]
lemma collapseFinThreeHom_toFun (i : Fin 3) :
    collapseFinThreeHom.toFun i = collapseArcMap (Fin.castSucc i) := rfl

/-- Order comparison in `collapseFinThreeHom.leFib ξ` restricts `monotoneCircleMapFiberLE`
along `Fin.castSucc`. -/
@[simp, grind =]
lemma collapseFinThreeHom_leFib_le_iff {ξ : Fin 3}
    {u v : {i : Fin 3 // collapseFinThreeHom.toFun i = ξ}} :
    @LE.le _ (collapseFinThreeHom.leFib ξ) u v ↔
      @LE.le _ (monotoneCircleMapFiberLE collapseArcMap ξ) ⟨Fin.castSucc u.1, u.2⟩
        ⟨Fin.castSucc v.1, v.2⟩ := Iff.rfl

/-- Concrete two-stage non-injective composite `TotalCyclicOrderHom` on `Fin 4 → Fin 3 → Fin 3`
collapsing `{0, 1, 2}` onto `0` and sending `3 ↦ 1`. -/
@[expose]
noncomputable def compCollapseHom :
    TotalCyclicOrderHom (Btw.btw (α := Fin 4)) (Btw.btw (α := Fin 3)) :=
  TotalCyclicOrderHom.comp (btw_isTotalCyclicOrder (Fin 4)) (btw_isTotalCyclicOrder (Fin 3))
    (btw_isTotalCyclicOrder (Fin 3)).isPartialCyclicOrder
    collapseFinThreeHom collapseArcMap.toTotalCyclicOrderHom

/-- Definitional unfolding of `compCollapseHom`. -/
lemma compCollapseHom_def :
    compCollapseHom =
      TotalCyclicOrderHom.comp (btw_isTotalCyclicOrder (Fin 4)) (btw_isTotalCyclicOrder (Fin 3))
        (btw_isTotalCyclicOrder (Fin 3)).isPartialCyclicOrder
        collapseFinThreeHom collapseArcMap.toTotalCyclicOrderHom := rfl

/-- Evaluating the underlying map of `compCollapseHom` applies `collapseArcMap` twice via
`Fin.castSucc`. -/
@[simp, grind =]
lemma compCollapseHom_toFun (x : Fin 4) :
    compCollapseHom.toFun x = collapseArcMap (Fin.castSucc (collapseArcMap x)) := rfl

/-- The fiber relation of `compCollapseHom` is the composite fiber relation `compFiberLE` of
`collapseArcMap` and `collapseFinThreeHom`. -/
@[simp, grind =]
lemma compCollapseHom_leFib (ξ : Fin 3) :
    compCollapseHom.leFib ξ =
      compFiberLE collapseArcMap.toTotalCyclicOrderHom.toFun collapseFinThreeHom.toFun
        collapseArcMap.toTotalCyclicOrderHom.leFib collapseFinThreeHom.leFib ξ := rfl

/-- `compCollapseHom` satisfies `IsTotalCyclicOrderHom` on `Fin 4 → Fin 3`. -/
theorem isTotalCyclicOrderHom_compCollapseHom :
    IsTotalCyclicOrderHom (Btw.btw (α := Fin 4)) (Btw.btw (α := Fin 3))
      compCollapseHom.toFun compCollapseHom.leFib :=
  compCollapseHom.isTotalCyclicOrderHom

/-- The composite partial morphism of `collapseFinThreeHom` and `collapseArcMap` satisfies
`IsCyclicOrderHom` on `Fin 4 → Fin 3`. -/
theorem isCyclicOrderHom_compCollapseHom :
    IsCyclicOrderHom (Btw.btw (α := Fin 4)) (Btw.btw (α := Fin 3))
      compCollapseHom.toFun
      (CyclicOrderHom.comp (btw_isTotalCyclicOrder (Fin 3)).isPartialCyclicOrder
        (collapseFinThreeHom.toCyclicOrderHom (btw_isTotalCyclicOrder (Fin 3)))
        (collapseArcMap.toTotalCyclicOrderHom.toCyclicOrderHom
          (btw_isTotalCyclicOrder (Fin 4)))).leFib :=
  (CyclicOrderHom.comp (btw_isTotalCyclicOrder (Fin 3)).isPartialCyclicOrder
    (collapseFinThreeHom.toCyclicOrderHom (btw_isTotalCyclicOrder (Fin 3)))
    (collapseArcMap.toTotalCyclicOrderHom.toCyclicOrderHom
      (btw_isTotalCyclicOrder (Fin 4)))).isCyclicOrderHom

private lemma collapseArcMap_fiberArc_zero_leftEndpoint :
    (collapseArcMap.fiberArc 0).leftEndpoint = (0 : Fin 4) := by
  -- Step 1: Characterize the `0`-fiber of `collapseArcMap` and verify it is a proper closed arc.
  have hmem : ∀ x : Fin 4, x ∈ (collapseArcMap.fiberArc 0).carrier ↔ x = 0 ∨ x = 1 := by
    intro x; rw [collapseArcMap.mem_fiberArc_carrier_iff]; revert x; decide
  have h0 := (hmem 0).mpr (Or.inl rfl)
  have h1 := (hmem 1).mpr (Or.inr rfl)
  have h2 : (2 : Fin 4) ∉ (collapseArcMap.fiberArc 0).carrier := by rw [hmem]; decide
  have hprop : (collapseArcMap.fiberArc 0).IsProper := by
    rw [ClosedArc.isProper_iff]; intro heq
    have hs : collapseArcMap.fiberArc 0 =
        ClosedArc.singleton (collapseArcMap.fiberArc 0).leftEndpoint :=
      ClosedArc.ext rfl heq.symm
    rw [hs, ClosedArc.carrier_singleton] at h0 h1
    exact absurd (h0.trans h1.symm) (by decide)
  -- Step 2: Rule out `leftEndpoint = 1` because `2 ∉ [1, 0]_cyc`.
  rw [ClosedArc.carrier_eq_cIcc_of_isProper hprop, Set.mem_cIcc] at h2
  have hl_mem := ClosedArc.leftEndpoint_mem_carrier (collapseArcMap.fiberArc 0)
  have hr_mem := ClosedArc.rightEndpoint_mem_carrier (collapseArcMap.fiberArc 0)
  rcases (hmem _).mp hl_mem with hl0 | hl1
  · exact hl0
  · rcases (hmem _).mp hr_mem with hr0 | hr1
    · exfalso; apply h2; rw [hl1, hr0]; decide
    · exact absurd (hl1.trans hr1.symm) ((ClosedArc.isProper_iff _).mp hprop)

/-- In the composite fiber of `compCollapseHom` over `0 : Fin 3`, `(0 : Fin 4)` precedes
`(1 : Fin 4)` via the same-$\sigma$-fiber disjunct of `compFiberLE`. -/
theorem fiberLE_compCollapseHom_zero_one :
    fiberLE compCollapseHom.toFun compCollapseHom.leFib 0 1 := by
  rw [compCollapseHom_def, collapseFinThreeHom_def, MonotoneCircleMap.toTotalCyclicOrderHom_def,
    TotalCyclicOrderHom.comp_def]
  dsimp only
  refine (fiberLE_compFiberLE_iff (σ := ⇑collapseArcMap)
    (τ := fun i : Fin 3 ↦ collapseArcMap (Fin.castSucc i))).mpr (Or.inr ⟨rfl, ⟨rfl, ?_⟩⟩)
  have h0 : collapseArcMap 0 = (0 : Fin 3) := rfl
  change cutLE (collapseArcMap.fiberArc (collapseArcMap 0)).leftEndpoint 0 1
  rw [h0, collapseArcMap_fiberArc_zero_leftEndpoint, cutLE_iff, cutLT_iff]
  decide

/-- In the composite fiber of `compCollapseHom` over `0 : Fin 3`, `(1 : Fin 4)` precedes
`(2 : Fin 4)` via the distinct-$\sigma$-fiber disjunct of `compFiberLE`. -/
theorem fiberLE_compCollapseHom_one_two :
    fiberLE compCollapseHom.toFun compCollapseHom.leFib 1 2 := by
  rw [compCollapseHom_def, collapseFinThreeHom_def, MonotoneCircleMap.toTotalCyclicOrderHom_def,
    TotalCyclicOrderHom.comp_def]
  dsimp only
  have h1 : collapseArcMap 1 = (0 : Fin 3) := rfl
  have h2 : collapseArcMap 2 = (1 : Fin 3) := rfl
  have hc0 : collapseArcMap (Fin.castSucc (0 : Fin 3)) = (0 : Fin 3) := rfl
  have hc1 : collapseArcMap (Fin.castSucc (1 : Fin 3)) = (0 : Fin 3) := rfl
  refine (fiberLE_compFiberLE_iff (σ := ⇑collapseArcMap)
    (τ := fun i : Fin 3 ↦ collapseArcMap (Fin.castSucc i))).mpr
    (Or.inl ⟨by rw [h1, h2]; decide, ?_⟩)
  rw [h1, h2]
  refine ⟨hc1.trans hc0.symm, ?_⟩
  change cutLE (collapseArcMap.fiberArc (id (collapseArcMap (Fin.castSucc 0)))).leftEndpoint
    (Fin.castSucc (0 : Fin 3)) (Fin.castSucc (1 : Fin 3))
  rw [id_eq, hc0, collapseArcMap_fiberArc_zero_leftEndpoint, cutLE_iff, cutLT_iff]
  decide

/-- In the composite fiber of `compCollapseHom` over `0 : Fin 3`, `(2 : Fin 4)` does not precede
`(0 : Fin 4)`. -/
theorem not_fiberLE_compCollapseHom_two_zero :
    ¬ fiberLE compCollapseHom.toFun compCollapseHom.leFib 2 0 := by
  rw [compCollapseHom_def, collapseFinThreeHom_def, MonotoneCircleMap.toTotalCyclicOrderHom_def,
    TotalCyclicOrderHom.comp_def]
  dsimp only
  have h0 : collapseArcMap 0 = (0 : Fin 3) := rfl
  have h2 : collapseArcMap 2 = (1 : Fin 3) := rfl
  have hc1 : collapseArcMap (Fin.castSucc (1 : Fin 3)) = (0 : Fin 3) := rfl
  intro h
  rcases (fiberLE_compFiberLE_iff (σ := ⇑collapseArcMap)
    (τ := fun i : Fin 3 ↦ collapseArcMap (Fin.castSucc i))).mp h with ⟨_, hτ⟩ | ⟨heq, _⟩
  · rw [h2, h0] at hτ
    rcases hτ with ⟨_, hle⟩
    change cutLE (collapseArcMap.fiberArc (id (collapseArcMap (Fin.castSucc 1)))).leftEndpoint
      (Fin.castSucc (1 : Fin 3)) (Fin.castSucc (0 : Fin 3)) at hle
    rw [id_eq, hc1, collapseArcMap_fiberArc_zero_leftEndpoint, cutLE_iff, cutLT_iff] at hle
    exact absurd hle (by decide)
  · rw [h2, h0] at heq
    exact absurd heq (by decide)

end FiniteCircleExamples

end

end PaperLib.Order.Circular
