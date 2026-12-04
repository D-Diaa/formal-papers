module

public import PaperLib.GroupTheory.Automorphism.OrderAutomorphism.Orbitals
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Order.CountableDenseLinearOrder

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cantor Interval Isomorphisms, Patching, and Bump Constructors on Aut(ℚ, <)

This module develops conjugation on orbitals of arbitrary linearly ordered sets, convex extension
and ordered-partition patching of order isomorphisms, Cantor back-and-forth interval isomorphisms
on `ℚ`, explicit rational translations, interval bumps, and cofinal single-orbital automorphisms
of `ℚ`, and interval-mapping / Dedekind-cut conjugators in $\mathrm{Aut}(\mathbb{Q}, <)$.

## Main definitions

- `PaperLib.OrderIso.conjOrbitalEquiv`, `PaperLib.OrderIso.conjNontrivialOrbitalEquiv`
- `PaperLib.OrderIso.extendOrderIso`, `PaperLib.OrderIso.patchOrderIso`,
  `PaperLib.OrderIso.subtypeOrderIsoCongr`
- `PaperLib.OrderIso.ratIooEquiv`, `PaperLib.OrderIso.ratIioEquiv`,
  `PaperLib.OrderIso.ratIoiEquiv`, `PaperLib.OrderIso.ratIooIso`,
  `PaperLib.OrderIso.ratIioIso`, `PaperLib.OrderIso.ratIoiIso`,
  `PaperLib.OrderIso.ratIcoIoo`, `PaperLib.OrderIso.ratIcoIso`
- `PaperLib.OrderIso.ratAdd`, `PaperLib.OrderIso.ratBumpIoo`,
  `PaperLib.OrderIso.ratCofinalLeft`, `PaperLib.OrderIso.ratCofinalRight`

## Main results

- `PaperLib.OrderIso.conjOrbitalEquiv_mk`, `PaperLib.OrderIso.conjOrbitalEquiv_symm_mk`,
  `PaperLib.OrderIso.mem_conjOrbitalEquiv_iff`,
  `PaperLib.OrderIso.orbitalParity_conjOrbitalEquiv`,
  `PaperLib.OrderIso.conjNontrivialOrbitalEquiv_coe`
- `PaperLib.OrderIso.extendOrderIso_apply_of_mem`,
  `PaperLib.OrderIso.extendOrderIso_apply_of_notMem`,
  `PaperLib.OrderIso.patchOrderIso_apply_of_mem`
- `PaperLib.OrderIso.ratIooIso_spec`, `PaperLib.OrderIso.ratIioIso_spec`,
  `PaperLib.OrderIso.ratIoiIso_spec`, `PaperLib.OrderIso.ratIcoIso_left`,
  `PaperLib.OrderIso.ratIcoIso_symm_left`, `PaperLib.OrderIso.ratIcoIso_coe_Ioo`,
  `PaperLib.OrderIso.ratIcoIso_spec`
- `PaperLib.OrderIso.ratAdd_apply`, `PaperLib.OrderIso.ratAdd_symm_apply`,
  `PaperLib.OrderIso.ratAdd_zpow_apply`, `PaperLib.OrderIso.isCoterminal_ratAdd`,
  `PaperLib.OrderIso.isBump_ratAdd`
- `PaperLib.OrderIso.ratBumpIoo_apply_of_mem`, `PaperLib.OrderIso.ratBumpIoo_apply_of_notMem`,
  `PaperLib.OrderIso.lt_ratBumpIoo_of_mem`, `PaperLib.OrderIso.support_ratBumpIoo`,
  `PaperLib.OrderIso.isBump_ratBumpIoo`
- `PaperLib.OrderIso.ratCofinalLeft_apply_of_mem`,
  `PaperLib.OrderIso.ratCofinalLeft_apply_of_notMem`,
  `PaperLib.OrderIso.lt_ratCofinalLeft_of_mem`, `PaperLib.OrderIso.support_ratCofinalLeft`,
  `PaperLib.OrderIso.isCofinal_ratCofinalLeft`, `PaperLib.OrderIso.cofinalEndpoint_ratCofinalLeft`,
  `PaperLib.OrderIso.isBump_ratCofinalLeft`
- `PaperLib.OrderIso.ratCofinalRight_apply_of_mem`,
  `PaperLib.OrderIso.ratCofinalRight_apply_of_notMem`,
  `PaperLib.OrderIso.lt_ratCofinalRight_of_mem`, `PaperLib.OrderIso.support_ratCofinalRight`,
  `PaperLib.OrderIso.isCofinal_ratCofinalRight`,
  `PaperLib.OrderIso.cofinalEndpoint_ratCofinalRight`, `PaperLib.OrderIso.isBump_ratCofinalRight`
- `PaperLib.OrderIso.exists_ratConj_Ioo_disjoint`, `PaperLib.OrderIso.exists_ratConj_Ioo_within`,
  `PaperLib.OrderIso.exists_ratConj_cofinal_irrat`,
  `PaperLib.OrderIso.exists_ratConj_cofinal_disjoint`

## References

- A. M. W. Glass, *Ordered Permutation Groups*, Cambridge University Press, 1982,
  DOI `10.1017/cbo9780511721243`.
- A. M. W. Glass, *Partially Ordered Groups*, World Scientific, 1999,
  DOI `10.1142/3811`.
- C. Holland, *The lattice-ordered groups of automorphisms of an ordered set*,
  Michigan Math. J. 10 (1963), 399–408, DOI `10.1307/mmj/1028998976`.
-/

public section

namespace PaperLib.OrderIso

/-! ### Conjugation action on orbitals -/

section ConjugationAction

variable {α : Type*}

/-- Conjugation by `g : α ≃o α` induces an order isomorphism from `Orbital f` to
`Orbital (g * f * g⁻¹)` sending `⟦a⟧ ↦ ⟦g a⟧`. -/
noncomputable def conjOrbitalEquiv [LinearOrder α] (f g : α ≃o α) :
    Orbital f ≃o Orbital (g * f * g⁻¹) :=
  let hpow : ∀ (m : ℤ) (a : α), ((g * f * g⁻¹) ^ m) (g a) = g ((f ^ m) a) := fun m a ↦ by
    have hstep : ∀ (u₁ u₂ : α ≃o α), (∀ x, u₁ (g x) = g (u₂ x)) →
        ∀ k : ℕ, (u₁ ^ k) (g a) = g ((u₂ ^ k) a) := fun u₁ u₂ hu k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', RelIso.mul_apply, ih, pow_succ', RelIso.mul_apply, hu]
    cases m with
    | ofNat k => exact hstep _ f (fun x ↦ by simp) k
    | negSucc k =>
      rw [zpow_negSucc, ← inv_pow, zpow_negSucc, ← inv_pow]
      exact hstep _ f⁻¹ (fun x ↦ by
        have hinv : (g * f * g⁻¹)⁻¹ = g * f⁻¹ * g⁻¹ := by simp [mul_assoc]
        rw [hinv]; simp) (k + 1)
  { toFun := Quotient.map' g (fun a b h ↦ by
      have h' : orbitalRel f a b := h
      change orbitalRel (g * f * g⁻¹) (g a) (g b)
      rw [orbitalRel_iff] at h' ⊢
      simpa only [hpow, g.le_iff_le] using h')
    invFun := Quotient.map' (fun x ↦ g⁻¹ x) (fun a b h ↦ by
      have h0 : orbitalRel (g * f * g⁻¹) a b := h
      change orbitalRel f (g⁻¹ a) (g⁻¹ b)
      have h' : orbitalRel (g * f * g⁻¹) (g (g⁻¹ a)) (g (g⁻¹ b)) := by
        simpa [RelIso.apply_inv_self] using h0
      rw [orbitalRel_iff] at h' ⊢
      simpa only [hpow, g.le_iff_le] using h')
    left_inv := fun X ↦ by
      obtain ⟨a, rfl⟩ := Quotient.exists_rep X
      change (⟦g⁻¹ (g a)⟧ : Orbital f) = ⟦a⟧
      simp [RelIso.inv_apply_self]
    right_inv := fun Y ↦ by
      obtain ⟨a, rfl⟩ := Quotient.exists_rep Y
      change (⟦g (g⁻¹ a)⟧ : Orbital (g * f * g⁻¹)) = ⟦a⟧
      simp [RelIso.apply_inv_self]
    map_rel_iff' := fun {X Y} ↦ by
      obtain ⟨a, rfl⟩ := Quotient.exists_rep X
      obtain ⟨b, rfl⟩ := Quotient.exists_rep Y
      change (⟦g a⟧ : Orbital (g * f * g⁻¹)) ≤ ⟦g b⟧ ↔ (⟦a⟧ : Orbital f) ≤ ⟦b⟧
      simp only [mk_le_mk_iff, orbitalRel_iff, hpow, g.le_iff_le] }

/-- Evaluates `PaperLib.OrderIso.conjOrbitalEquiv f g` on an equivalence class `⟦a⟧`. -/
@[simp] theorem conjOrbitalEquiv_mk [LinearOrder α] (f g : α ≃o α) (a : α) :
    conjOrbitalEquiv f g (Quotient.mk (orbitalSetoid f) a) =
      Quotient.mk (orbitalSetoid (g * f * g⁻¹)) (g a) := by rfl

/-- Evaluates `(PaperLib.OrderIso.conjOrbitalEquiv f g).symm` on an equivalence class `⟦a⟧`. -/
@[simp] theorem conjOrbitalEquiv_symm_mk [LinearOrder α] (f g : α ≃o α) (a : α) :
    (conjOrbitalEquiv f g).symm (Quotient.mk (orbitalSetoid (g * f * g⁻¹)) a) =
      Quotient.mk (orbitalSetoid f) (g⁻¹ a) := by rfl

/-- Membership characterization for the conjugated orbital
`PaperLib.OrderIso.conjOrbitalEquiv f g X`. -/
theorem mem_conjOrbitalEquiv_iff [LinearOrder α] {f g : α ≃o α} {X : Orbital f} {a : α} :
    a ∈ conjOrbitalEquiv f g X ↔ g⁻¹ a ∈ X := by
  obtain ⟨b, rfl⟩ := Quotient.exists_rep X
  simp only [mem_orbital_iff, conjOrbitalEquiv_mk]
  constructor
  · intro h
    simpa [conjOrbitalEquiv_symm_mk, RelIso.inv_apply_self] using
      congrArg (conjOrbitalEquiv f g).symm h
  · intro h
    simpa [conjOrbitalEquiv_mk, RelIso.apply_inv_self] using
      congrArg (conjOrbitalEquiv f g) h

/-- Conjugation preserves orbital parity. -/
theorem orbitalParity_conjOrbitalEquiv [LinearOrder α] (f g : α ≃o α) (X : Orbital f) :
    orbitalParity (g * f * g⁻¹) (conjOrbitalEquiv f g X) = orbitalParity f X := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep X
  simp [orbitalParity_mk, RelIso.mul_apply, RelIso.inv_apply_self, g.lt_iff_lt]

/-- Conjugation by `g : α ≃o α` induces an order isomorphism between `NontrivialOrbital f` and
`NontrivialOrbital (g * f * g⁻¹)`. -/
noncomputable def conjNontrivialOrbitalEquiv [LinearOrder α] (f g : α ≃o α) :
    NontrivialOrbital f ≃o NontrivialOrbital (g * f * g⁻¹) where
  toFun X := ⟨conjOrbitalEquiv f g X.1, by simpa [orbitalParity_conjOrbitalEquiv] using X.2⟩
  invFun Y := ⟨(conjOrbitalEquiv f g).symm Y.1, by
    have h := orbitalParity_conjOrbitalEquiv f g ((conjOrbitalEquiv f g).symm Y.1)
    rw [_root_.OrderIso.apply_symm_apply] at h
    exact h.symm.trans_ne Y.2⟩
  left_inv X := Subtype.ext ((conjOrbitalEquiv f g).left_inv X.1)
  right_inv Y := Subtype.ext ((conjOrbitalEquiv f g).right_inv Y.1)
  map_rel_iff' {X Y} := (conjOrbitalEquiv f g).map_rel_iff'

/-- Underlying orbital of `PaperLib.OrderIso.conjNontrivialOrbitalEquiv f g X`. -/
@[simp] theorem conjNontrivialOrbitalEquiv_coe [LinearOrder α] (f g : α ≃o α)
    (X : NontrivialOrbital f) :
    (conjNontrivialOrbitalEquiv f g X : Orbital (g * f * g⁻¹)) =
      conjOrbitalEquiv f g X.1 := by rfl

end ConjugationAction

/-! ### Convex extension and ordered-partition patching of order isomorphisms -/

section PatchingHelpers

/-- Extends an order automorphism `φ : S ≃o S` of an order-connected subset `S : Set α` to an
order automorphism of `α` fixing all points outside `S`. -/
noncomputable def extendOrderIso {α : Type*} [LinearOrder α] (S : Set α)
    (hS : S.OrdConnected) (φ : S ≃o S) : α ≃o α :=
  let toFun : α → α := fun x ↦
    @dite α (x ∈ S) (Classical.propDecidable _) (fun hx ↦ (φ ⟨x, hx⟩).1) (fun _ ↦ x)
  let invFun : α → α := fun y ↦
    @dite α (y ∈ S) (Classical.propDecidable _) (fun hy ↦ (φ.symm ⟨y, hy⟩).1) (fun _ ↦ y)
  { toFun := toFun
    invFun := invFun
    left_inv := fun x ↦ by
      dsimp only [toFun, invFun]
      by_cases hx : x ∈ S <;> simp [hx, (φ ⟨x, _⟩).2]
    right_inv := fun y ↦ by
      dsimp only [toFun, invFun]
      by_cases hy : y ∈ S <;> simp [hy, (φ.symm ⟨y, _⟩).2]
    map_rel_iff' := by
      refine StrictMono.le_iff_le ?_
      intro x y hxy
      change toFun x < toFun y
      dsimp only [toFun]
      split_ifs with hx hy hy
      · exact φ.strictMono hxy
      · by_contra! hle
        exact hy (hS.out hx (φ ⟨x, hx⟩).2 ⟨hxy.le, hle⟩)
      · by_contra! hle
        exact hx (hS.out (φ ⟨y, hy⟩).2 hy ⟨hle, hxy.le⟩)
      · exact hxy }

/-- Evaluates `PaperLib.OrderIso.extendOrderIso S hS φ` at a point `x ∈ S`. -/
@[simp] theorem extendOrderIso_apply_of_mem {α : Type*} [LinearOrder α] {S : Set α}
    (hS : S.OrdConnected) (φ : S ≃o S) {x : α} (hx : x ∈ S) :
    extendOrderIso S hS φ x = (φ ⟨x, hx⟩).1 := by
  change @dite α (x ∈ S) (Classical.propDecidable _) (fun h ↦ (φ ⟨x, h⟩).1) (fun _ ↦ x) = _
  simp [hx]

/-- Evaluates `PaperLib.OrderIso.extendOrderIso S hS φ` at a point `x ∉ S`. -/
@[simp] theorem extendOrderIso_apply_of_notMem {α : Type*} [LinearOrder α] {S : Set α}
    (hS : S.OrdConnected) (φ : S ≃o S) {x : α} (hx : x ∉ S) :
    extendOrderIso S hS φ x = x := by
  change @dite α (x ∈ S) (Classical.propDecidable _) (fun h ↦ (φ ⟨x, h⟩).1) (fun _ ↦ x) = _
  simp [hx]

private lemma patchOrderIso_index_unique {α I : Type*} [LinearOrder α] [LinearOrder I]
    {P : I → Set α} (hP_sep : ∀ {i j : I}, i < j → ∀ {x y : α}, x ∈ P i → y ∈ P j → x < y)
    {i j : I} {x : α} (hi : x ∈ P i) (hj : x ∈ P j) : i = j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact False.elim ((hP_sep hij hi hj).false)
  · rfl
  · exact False.elim ((hP_sep hji hj hi).false)

private lemma subtype_iso_coe_eq {α β I : Type*} [LE α] [LE β] {P : I → Set α} {Q : I → Set β}
    (ψ : ∀ i : I, P i ≃o Q i) {i j : I} (hij : i = j) {x : α} (hi : x ∈ P i) (hj : x ∈ P j) :
    (ψ i ⟨x, hi⟩).1 = (ψ j ⟨x, hj⟩).1 := by
  subst hij; rfl

private lemma subtype_iso_symm_coe_eq {α β I : Type*} [LE α] [LE β]
    {P : I → Set α} {Q : I → Set β}
    (ψ : ∀ i : I, P i ≃o Q i) {i j : I} (hij : i = j) {y : β} (hi : y ∈ Q i) (hj : y ∈ Q j) :
    ((ψ i).symm ⟨y, hi⟩).1 = ((ψ j).symm ⟨y, hj⟩).1 := by
  subst hij; rfl

/-- Patches a family of piece-wise order isomorphisms `ψ i : P i ≃o Q i` along linearly ordered
partitions `(P i)_{i : I}` of `α` and `(Q i)_{i : I}` of `β` into a global order isomorphism
`α ≃o β`. -/
noncomputable def patchOrderIso {α β I : Type*}
    [LinearOrder α] [LinearOrder β] [LinearOrder I]
    (P : I → Set α) (Q : I → Set β)
    (hP_cov : ∀ x : α, ∃ i : I, x ∈ P i) (hQ_cov : ∀ y : β, ∃ j : I, y ∈ Q j)
    (hP_sep : ∀ {i j : I}, i < j → ∀ {x y : α}, x ∈ P i → y ∈ P j → x < y)
    (hQ_sep : ∀ {i j : I}, i < j → ∀ {y₁ y₂ : β}, y₁ ∈ Q i → y₂ ∈ Q j → y₁ < y₂)
    (ψ : ∀ i : I, P i ≃o Q i) : α ≃o β :=
  let toFun : α → β := fun x ↦
    (ψ (Classical.choose (hP_cov x)) ⟨x, Classical.choose_spec (hP_cov x)⟩).1
  let invFun : β → α := fun y ↦
    ((ψ (Classical.choose (hQ_cov y))).symm ⟨y, Classical.choose_spec (hQ_cov y)⟩).1
  { toFun := toFun
    invFun := invFun
    left_inv := fun x ↦ by
      dsimp only [toFun, invFun]
      set i := Classical.choose (hP_cov x)
      have hx := Classical.choose_spec (hP_cov x)
      set y := (ψ i ⟨x, hx⟩).1
      have hy := (ψ i ⟨x, hx⟩).2
      rw [subtype_iso_symm_coe_eq ψ
        (patchOrderIso_index_unique hQ_sep (Classical.choose_spec (hQ_cov y)) hy)
        (Classical.choose_spec (hQ_cov y)) hy]
      simp [y]
    right_inv := fun y ↦ by
      dsimp only [toFun, invFun]
      set j := Classical.choose (hQ_cov y)
      have hy := Classical.choose_spec (hQ_cov y)
      set x := ((ψ j).symm ⟨y, hy⟩).1
      have hx := ((ψ j).symm ⟨y, hy⟩).2
      rw [subtype_iso_coe_eq ψ
        (patchOrderIso_index_unique hP_sep (Classical.choose_spec (hP_cov x)) hx)
        (Classical.choose_spec (hP_cov x)) hx]
      simp [x]
    map_rel_iff' := by
      refine StrictMono.le_iff_le ?_
      intro x₁ x₂ hlt
      change toFun x₁ < toFun x₂
      dsimp only [toFun]
      set i₁ := Classical.choose (hP_cov x₁)
      have hx₁ := Classical.choose_spec (hP_cov x₁)
      set i₂ := Classical.choose (hP_cov x₂)
      have hx₂ := Classical.choose_spec (hP_cov x₂)
      rcases lt_trichotomy i₁ i₂ with hij | hij | hji
      · exact hQ_sep hij (ψ i₁ ⟨x₁, hx₁⟩).2 (ψ i₂ ⟨x₂, hx₂⟩).2
      · rw [subtype_iso_coe_eq ψ hij hx₁ (hij ▸ hx₁)]
        exact (ψ i₂).strictMono (Subtype.mk_lt_mk.mpr hlt)
      · exact False.elim (hlt.asymm (hP_sep hji hx₂ hx₁)) }

/-- Evaluates `PaperLib.OrderIso.patchOrderIso` on an element `x ∈ P i` using the `i`-th piece
`ψ i`. -/
theorem patchOrderIso_apply_of_mem {α β I : Type*}
    [LinearOrder α] [LinearOrder β] [LinearOrder I]
    {P : I → Set α} {Q : I → Set β}
    {hP_cov : ∀ x : α, ∃ i : I, x ∈ P i} {hQ_cov : ∀ y : β, ∃ j : I, y ∈ Q j}
    {hP_sep : ∀ {i j : I}, i < j → ∀ {x y : α}, x ∈ P i → y ∈ P j → x < y}
    {hQ_sep : ∀ {i j : I}, i < j → ∀ {y₁ y₂ : β}, y₁ ∈ Q i → y₂ ∈ Q j → y₁ < y₂}
    {ψ : ∀ i : I, P i ≃o Q i} {i : I} {x : α} (hx : x ∈ P i) :
    patchOrderIso P Q hP_cov hQ_cov hP_sep hQ_sep ψ x = (ψ i ⟨x, hx⟩).1 :=
  subtype_iso_coe_eq ψ
    (patchOrderIso_index_unique hP_sep (Classical.choose_spec (hP_cov x)) hx)
    (Classical.choose_spec (hP_cov x)) hx

/-- Transports a subtype order isomorphism `{x : α // P x} ≃o {y : β // Q y}` across equivalent
set-membership predicates `P' : Set α` and `Q' : Set β`. -/
def subtypeOrderIsoCongr {α β : Type*} [Preorder α] [Preorder β]
    {P : α → Prop} {Q : β → Prop} {P' : Set α} {Q' : Set β}
    (e : {x : α // P x} ≃o {y : β // Q y})
    (hP : ∀ x, x ∈ P' ↔ P x) (hQ : ∀ y, y ∈ Q' ↔ Q y) :
    P' ≃o Q' :=
  let toFun : P' → Q' := fun x ↦
    ⟨(e ⟨x.1, (hP x.1).mp x.2⟩).1, (hQ _).mpr (e ⟨x.1, (hP x.1).mp x.2⟩).2⟩
  let invFun : Q' → P' := fun y ↦
    ⟨(e.symm ⟨y.1, (hQ y.1).mp y.2⟩).1, (hP _).mpr (e.symm ⟨y.1, (hQ y.1).mp y.2⟩).2⟩
  { toFun := toFun
    invFun := invFun
    left_inv := fun x ↦ by
      dsimp only [toFun, invFun]
      exact Subtype.ext (congrArg (fun z : {x : α // P x} ↦ z.1)
        (e.symm_apply_apply ⟨x.1, (hP x.1).mp x.2⟩))
    right_inv := fun y ↦ by
      dsimp only [toFun, invFun]
      exact Subtype.ext (congrArg (fun z : {y : β // Q y} ↦ z.1)
        (e.apply_symm_apply ⟨y.1, (hQ y.1).mp y.2⟩))
    map_rel_iff' := fun {x₁ x₂} ↦
      e.map_rel_iff' (a := ⟨x₁.1, (hP x₁.1).mp x₁.2⟩) (b := ⟨x₂.1, (hP x₂.1).mp x₂.2⟩) }

/-- Underlying value of `PaperLib.OrderIso.subtypeOrderIsoCongr e hP hQ x`. -/
@[simp] theorem subtypeOrderIsoCongr_apply {α β : Type*} [Preorder α] [Preorder β]
    {P : α → Prop} {Q : β → Prop} {P' : Set α} {Q' : Set β}
    (e : {x : α // P x} ≃o {y : β // Q y})
    (hP : ∀ x, x ∈ P' ↔ P x) (hQ : ∀ y, y ∈ Q' ↔ Q y) (x : P') :
    (subtypeOrderIsoCongr e hP hQ x).1 = (e ⟨x.1, (hP x.1).mp x.2⟩).1 := by rfl

end PatchingHelpers

/-! ### Cantor back-and-forth interval isomorphisms on `ℚ` -/

section CantorIntervals

/-- Cantor back-and-forth order isomorphism between `ℚ` and `(a, b) ∩ ℚ`. -/
noncomputable def ratIooEquiv (a b : ℝ) (hab : a < b) :
    ℚ ≃o {q : ℚ // a < (q : ℝ) ∧ (q : ℝ) < b} :=
  let S := {q : ℚ // a < (q : ℝ) ∧ (q : ℝ) < b}
  let _ : Nonempty S := (exists_rat_btwn hab).elim fun q hq ↦ ⟨⟨q, hq⟩⟩
  let _ : DenselyOrdered S := ⟨fun ⟨_, hx⟩ ⟨_, hz⟩ hxz ↦
    (exists_between (Subtype.coe_lt_coe.mpr hxz)).elim fun y ⟨h1, h2⟩ ↦
      ⟨⟨y, hx.1.trans_le (Rat.cast_le.mpr h1.le), (Rat.cast_le.mpr h2.le).trans_lt hz.2⟩, h1, h2⟩⟩
  let _ : NoMinOrder S := ⟨fun ⟨_, hq⟩ ↦
    (exists_rat_btwn hq.1).elim fun r ⟨h1, h2⟩ ↦ ⟨⟨r, h1, h2.trans hq.2⟩, Rat.cast_lt.mp h2⟩⟩
  let _ : NoMaxOrder S := ⟨fun ⟨_, hq⟩ ↦
    (exists_rat_btwn hq.2).elim fun r ⟨h1, h2⟩ ↦ ⟨⟨r, hq.1.trans h1, h2⟩, Rat.cast_lt.mp h1⟩⟩
  (Order.iso_of_countable_dense ℚ S).some

/-- Cantor back-and-forth order isomorphism between `ℚ` and `{q : ℚ // (q : ℝ) < a}`. -/
noncomputable def ratIioEquiv (a : ℝ) : ℚ ≃o {q : ℚ // (q : ℝ) < a} :=
  let S := {q : ℚ // (q : ℝ) < a}
  let _ : Nonempty S := (exists_rat_lt a).elim fun q hq ↦ ⟨⟨q, hq⟩⟩
  let _ : DenselyOrdered S := ⟨fun ⟨_, _⟩ ⟨_, hz⟩ hxz ↦
    (exists_between (Subtype.coe_lt_coe.mpr hxz)).elim fun y ⟨h1, h2⟩ ↦
      ⟨⟨y, (Rat.cast_le.mpr h2.le).trans_lt hz⟩, h1, h2⟩⟩
  let _ : NoMinOrder S := ⟨fun ⟨q, hq⟩ ↦
    ⟨⟨q - 1, (Rat.cast_lt.mpr (sub_one_lt q)).trans hq⟩, sub_one_lt q⟩⟩
  let _ : NoMaxOrder S := ⟨fun ⟨_, hq⟩ ↦
    (exists_rat_btwn hq).elim fun r ⟨h1, h2⟩ ↦ ⟨⟨r, h2⟩, Rat.cast_lt.mp h1⟩⟩
  (Order.iso_of_countable_dense ℚ S).some

/-- Cantor back-and-forth order isomorphism between `ℚ` and `{q : ℚ // a < (q : ℝ)}`. -/
noncomputable def ratIoiEquiv (a : ℝ) : ℚ ≃o {q : ℚ // a < (q : ℝ)} :=
  let S := {q : ℚ // a < (q : ℝ)}
  let _ : Nonempty S := (exists_rat_gt a).elim fun q hq ↦ ⟨⟨q, hq⟩⟩
  let _ : DenselyOrdered S := ⟨fun ⟨_, hx⟩ ⟨_, _⟩ hxz ↦
    (exists_between (Subtype.coe_lt_coe.mpr hxz)).elim fun y ⟨h1, h2⟩ ↦
      ⟨⟨y, hx.trans_le (Rat.cast_le.mpr h1.le)⟩, h1, h2⟩⟩
  let _ : NoMinOrder S := ⟨fun ⟨_, hq⟩ ↦
    (exists_rat_btwn hq).elim fun r ⟨h1, h2⟩ ↦ ⟨⟨r, h1⟩, Rat.cast_lt.mp h2⟩⟩
  let _ : NoMaxOrder S := ⟨fun ⟨q, hq⟩ ↦
    ⟨⟨q + 1, hq.trans (Rat.cast_lt.mpr (lt_add_one q))⟩, lt_add_one q⟩⟩
  (Order.iso_of_countable_dense ℚ S).some

/-- Cantor back-and-forth order isomorphism between open rational intervals `(a₁, b₁) ∩ ℚ` and
`(a₂, b₂) ∩ ℚ` for real endpoints `a₁ < b₁` and `a₂ < b₂`. -/
noncomputable def ratIooIso (a₁ b₁ a₂ b₂ : ℝ) (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    {q : ℚ // a₁ < (q : ℝ) ∧ (q : ℝ) < b₁} ≃o
      {q : ℚ // a₂ < (q : ℝ) ∧ (q : ℝ) < b₂} :=
  (ratIooEquiv a₁ b₁ h₁).symm.trans (ratIooEquiv a₂ b₂ h₂)

/-- Range specification for `PaperLib.OrderIso.ratIooIso`. -/
theorem ratIooIso_spec (a₁ b₁ a₂ b₂ : ℝ) (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (q : {q : ℚ // a₁ < (q : ℝ) ∧ (q : ℝ) < b₁}) :
    a₂ < ((ratIooIso a₁ b₁ a₂ b₂ h₁ h₂ q).1 : ℝ) ∧
      ((ratIooIso a₁ b₁ a₂ b₂ h₁ h₂ q).1 : ℝ) < b₂ :=
  (ratIooIso a₁ b₁ a₂ b₂ h₁ h₂ q).2

/-- Cantor back-and-forth order isomorphism between open rational rays `(-∞, a₁) ∩ ℚ` and
`(-∞, a₂) ∩ ℚ` for real endpoints `a₁, a₂ : ℝ`. -/
noncomputable def ratIioIso (a₁ a₂ : ℝ) :
    {q : ℚ // (q : ℝ) < a₁} ≃o {q : ℚ // (q : ℝ) < a₂} :=
  (ratIioEquiv a₁).symm.trans (ratIioEquiv a₂)

/-- Range specification for `PaperLib.OrderIso.ratIioIso`. -/
theorem ratIioIso_spec (a₁ a₂ : ℝ) (q : {q : ℚ // (q : ℝ) < a₁}) :
    ((ratIioIso a₁ a₂ q).1 : ℝ) < a₂ :=
  (ratIioIso a₁ a₂ q).2

/-- Cantor back-and-forth order isomorphism between open rational rays `(a₁, ∞) ∩ ℚ` and
`(a₂, ∞) ∩ ℚ` for real endpoints `a₁, a₂ : ℝ`. -/
noncomputable def ratIoiIso (a₁ a₂ : ℝ) :
    {q : ℚ // a₁ < (q : ℝ)} ≃o {q : ℚ // a₂ < (q : ℝ)} :=
  (ratIoiEquiv a₁).symm.trans (ratIoiEquiv a₂)

/-- Range specification for `PaperLib.OrderIso.ratIoiIso`. -/
theorem ratIoiIso_spec (a₁ a₂ : ℝ) (q : {q : ℚ // a₁ < (q : ℝ)}) :
    a₂ < ((ratIoiIso a₁ a₂ q).1 : ℝ) :=
  (ratIoiIso a₁ a₂ q).2

/-- Cantor back-and-forth order isomorphism between rational open intervals `Set.Ioo a₁ b₁` and
`Set.Ioo a₂ b₂`. -/
noncomputable def ratIcoIoo (a₁ b₁ a₂ b₂ : ℚ) (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    Set.Ioo a₁ b₁ ≃o Set.Ioo a₂ b₂ :=
  let mk (u v : ℚ) (huv : u < v) : Nonempty (Set.Ioo u v) ∧ DenselyOrdered (Set.Ioo u v) ∧
      NoMinOrder (Set.Ioo u v) ∧ NoMaxOrder (Set.Ioo u v) :=
    ⟨(exists_between huv).elim fun q hq ↦ ⟨⟨q, hq⟩⟩,
     ⟨fun ⟨_, hx⟩ ⟨_, hz⟩ hxz ↦ (exists_between (Subtype.coe_lt_coe.mpr hxz)).elim
       fun y ⟨h1, h2⟩ ↦ ⟨⟨y, hx.1.trans h1, h2.trans hz.2⟩, h1, h2⟩⟩,
     ⟨fun ⟨_, ha, hb⟩ ↦ (exists_between ha).elim fun r ⟨h1, h2⟩ ↦ ⟨⟨r, h1, h2.trans hb⟩, h2⟩⟩,
     ⟨fun ⟨_, ha, hb⟩ ↦ (exists_between hb).elim fun r ⟨h1, h2⟩ ↦ ⟨⟨r, ha.trans h1, h2⟩, h1⟩⟩⟩
  let i₁ := mk a₁ b₁ h₁
  let i₂ := mk a₂ b₂ h₂
  let _ := i₁.1; let _ := i₂.1; let _ := i₁.2.1; let _ := i₂.2.1
  let _ := i₁.2.2.1; let _ := i₂.2.2.1; let _ := i₁.2.2.2; let _ := i₂.2.2.2
  (Order.iso_of_countable_dense _ _).some

/-- Cantor back-and-forth order isomorphism between half-open rational intervals
`Set.Ico a₁ b₁` and `Set.Ico a₂ b₂`, sending `a₁ ↦ a₂` and `Set.Ioo a₁ b₁` onto
`Set.Ioo a₂ b₂`. -/
noncomputable def ratIcoIso (a₁ b₁ a₂ b₂ : ℚ) (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    Set.Ico a₁ b₁ ≃o Set.Ico a₂ b₂ :=
  let toFun : Set.Ico a₁ b₁ → Set.Ico a₂ b₂ := fun x ↦
    if hx : x.1 = a₁ then ⟨a₂, Set.left_mem_Ico.mpr h₂⟩
    else
      let y := ratIcoIoo a₁ b₁ a₂ b₂ h₁ h₂ ⟨x.1, lt_of_le_of_ne x.2.1 (Ne.symm hx), x.2.2⟩
      ⟨y.1, y.2.1.le, y.2.2⟩
  let invFun : Set.Ico a₂ b₂ → Set.Ico a₁ b₁ := fun y ↦
    if hy : y.1 = a₂ then ⟨a₁, Set.left_mem_Ico.mpr h₁⟩
    else
      let x := (ratIcoIoo a₁ b₁ a₂ b₂ h₁ h₂).symm
        ⟨y.1, lt_of_le_of_ne y.2.1 (Ne.symm hy), y.2.2⟩
      ⟨x.1, x.2.1.le, x.2.2⟩
  { toFun := toFun
    invFun := invFun
    left_inv := fun x ↦ by
      dsimp only [toFun, invFun]
      by_cases hx : x.1 = a₁
      · simp only [hx, ↓reduceDIte]
        exact Subtype.ext hx.symm
      · have hy : (ratIcoIoo a₁ b₁ a₂ b₂ h₁ h₂
            ⟨x.1, lt_of_le_of_ne x.2.1 (Ne.symm hx), x.2.2⟩).1 ≠ a₂ :=
          ne_of_gt (ratIcoIoo a₁ b₁ a₂ b₂ h₁ h₂ _).2.1
        apply Subtype.ext
        simp only [hx, ↓reduceDIte, hy]
        exact congrArg Subtype.val ((ratIcoIoo a₁ b₁ a₂ b₂ h₁ h₂).symm_apply_apply _)
    right_inv := fun y ↦ by
      dsimp only [toFun, invFun]
      by_cases hy : y.1 = a₂
      · simp only [hy, ↓reduceDIte]
        exact Subtype.ext hy.symm
      · have hx : ((ratIcoIoo a₁ b₁ a₂ b₂ h₁ h₂).symm
            ⟨y.1, lt_of_le_of_ne y.2.1 (Ne.symm hy), y.2.2⟩).1 ≠ a₁ :=
          ne_of_gt ((ratIcoIoo a₁ b₁ a₂ b₂ h₁ h₂).symm _).2.1
        apply Subtype.ext
        simp only [hy, ↓reduceDIte, hx]
        exact congrArg Subtype.val ((ratIcoIoo a₁ b₁ a₂ b₂ h₁ h₂).apply_symm_apply _)
    map_rel_iff' := by
      refine StrictMono.le_iff_le ?_
      intro x₁ x₂ hx₁₂
      change (toFun x₁).1 < (toFun x₂).1
      dsimp only [toFun]
      have hx₂ : x₂.1 ≠ a₁ := ne_of_gt (lt_of_le_of_lt x₁.2.1 hx₁₂)
      by_cases hx₁ : x₁.1 = a₁
      · simp only [hx₁, ↓reduceDIte, hx₂]
        exact (ratIcoIoo a₁ b₁ a₂ b₂ h₁ h₂ _).2.1
      · simp only [hx₁, ↓reduceDIte, hx₂]
        exact (ratIcoIoo a₁ b₁ a₂ b₂ h₁ h₂).strictMono hx₁₂ }

private lemma ratIcoIso_apply (a₁ b₁ a₂ b₂ : ℚ) (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (x : Set.Ico a₁ b₁) :
    ratIcoIso a₁ b₁ a₂ b₂ h₁ h₂ x =
      if hx : x.1 = a₁ then ⟨a₂, Set.left_mem_Ico.mpr h₂⟩
      else
        let y := ratIcoIoo a₁ b₁ a₂ b₂ h₁ h₂ ⟨x.1, lt_of_le_of_ne x.2.1 (Ne.symm hx), x.2.2⟩
        ⟨y.1, y.2.1.le, y.2.2⟩ := rfl

private lemma ratIcoIso_symm_apply (a₁ b₁ a₂ b₂ : ℚ) (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (y : Set.Ico a₂ b₂) :
    (ratIcoIso a₁ b₁ a₂ b₂ h₁ h₂).symm y =
      if hy : y.1 = a₂ then ⟨a₁, Set.left_mem_Ico.mpr h₁⟩
      else
        let x := (ratIcoIoo a₁ b₁ a₂ b₂ h₁ h₂).symm
          ⟨y.1, lt_of_le_of_ne y.2.1 (Ne.symm hy), y.2.2⟩
        ⟨x.1, x.2.1.le, x.2.2⟩ := rfl

/-- `PaperLib.OrderIso.ratIcoIso` sends the left endpoint `a₁` to `a₂`. -/
@[simp] theorem ratIcoIso_left (a₁ b₁ a₂ b₂ : ℚ) (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    ratIcoIso a₁ b₁ a₂ b₂ h₁ h₂ ⟨a₁, Set.left_mem_Ico.mpr h₁⟩ =
      ⟨a₂, Set.left_mem_Ico.mpr h₂⟩ := by
  rw [ratIcoIso_apply]
  simp

/-- `(PaperLib.OrderIso.ratIcoIso).symm` sends `a₂` to `a₁`. -/
@[simp] theorem ratIcoIso_symm_left (a₁ b₁ a₂ b₂ : ℚ) (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    (ratIcoIso a₁ b₁ a₂ b₂ h₁ h₂).symm ⟨a₂, Set.left_mem_Ico.mpr h₂⟩ =
      ⟨a₁, Set.left_mem_Ico.mpr h₁⟩ := by
  rw [ratIcoIso_symm_apply]
  simp

/-- On `Set.Ioo a₁ b₁`, `PaperLib.OrderIso.ratIcoIso` agrees with `PaperLib.OrderIso.ratIcoIoo`. -/
theorem ratIcoIso_coe_Ioo (a₁ b₁ a₂ b₂ : ℚ) (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    {q : ℚ} (hq : q ∈ Set.Ioo a₁ b₁) :
    (ratIcoIso a₁ b₁ a₂ b₂ h₁ h₂ ⟨q, hq.1.le, hq.2⟩).1 =
      (ratIcoIoo a₁ b₁ a₂ b₂ h₁ h₂ ⟨q, hq⟩).1 := by
  rw [ratIcoIso_apply]
  simp [ne_of_gt hq.1]

/-- Range specification for `PaperLib.OrderIso.ratIcoIso`. -/
theorem ratIcoIso_spec (a₁ b₁ a₂ b₂ : ℚ) (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (q : Set.Ico a₁ b₁) :
    a₂ ≤ (ratIcoIso a₁ b₁ a₂ b₂ h₁ h₂ q).1 ∧ (ratIcoIso a₁ b₁ a₂ b₂ h₁ h₂ q).1 < b₂ :=
  (ratIcoIso a₁ b₁ a₂ b₂ h₁ h₂ q).2

end CantorIntervals

/-! ### Explicit rational translations, interval bumps, and cofinal automorphisms -/

section BumpConstructors

/-- Translation `q ↦ q + c` on `ℚ` as an order automorphism. -/
def ratAdd (c : ℚ) : ℚ ≃o ℚ where
  toFun q := q + c
  invFun q := q - c
  left_inv q := by ring
  right_inv q := by ring
  map_rel_iff' := add_le_add_iff_right c

/-- Forward evaluation of `PaperLib.OrderIso.ratAdd`. -/
@[simp, grind =] theorem ratAdd_apply (c q : ℚ) : ratAdd c q = q + c := by rfl

/-- Inverse evaluation of `PaperLib.OrderIso.ratAdd`. -/
@[simp, grind =] theorem ratAdd_symm_apply (c q : ℚ) : (ratAdd c).symm q = q - c := by rfl

/-- Integer powers of `PaperLib.OrderIso.ratAdd c` act by adding `(n : ℚ) * c`. -/
theorem ratAdd_zpow_apply (c : ℚ) (n : ℤ) (q : ℚ) : (ratAdd c ^ n) q = q + (n : ℚ) * c := by
  have hnat : ∀ k : ℕ, (ratAdd c ^ k) q = q + (k : ℚ) * c := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', RelIso.mul_apply, ih, ratAdd_apply]; push_cast; ring
  have hinv_nat : ∀ k : ℕ, ((ratAdd c)⁻¹ ^ k) q = q - (k : ℚ) * c := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', RelIso.mul_apply, ih]
      change (q - (k : ℚ) * c) - c = q - ((k + 1 : ℕ) : ℚ) * c
      push_cast; ring
  cases n with
  | ofNat k => simp [hnat k]
  | negSucc k => rw [zpow_negSucc, ← inv_pow, hinv_nat (k + 1)]; push_cast; ring

/-- Every nonzero translation `PaperLib.OrderIso.ratAdd c` (`c ≠ 0`) is coterminal. -/
theorem isCoterminal_ratAdd {c : ℚ} (hc : c ≠ 0) : IsCoterminal (ratAdd c) := by
  rw [isCoterminal_def]
  rcases lt_trichotomy c 0 with h | h | h
  · exact Or.inr fun q ↦ by simp [ratAdd_apply, h]
  · exact absurd h hc
  · exact Or.inl fun q ↦ by simp [ratAdd_apply, h]

/-- Every nonzero translation `PaperLib.OrderIso.ratAdd c` (`c ≠ 0`) is a single-orbital bump. -/
theorem isBump_ratAdd {c : ℚ} (hc : c ≠ 0) : IsBump (ratAdd c) := by
  refine IsCoterminal.isBump_of_subsingleton_orbital (isCoterminal_ratAdd hc) ⟨fun X Y ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Quotient.exists_rep X
  obtain ⟨b, rfl⟩ := Quotient.exists_rep Y
  apply Quotient.sound
  change orbitalRel (ratAdd c) a b
  rw [orbitalRel_iff]
  obtain ⟨m, hm⟩ := exists_int_lt ((b - a) / c)
  obtain ⟨n, hn⟩ := exists_int_gt ((b - a) / c)
  rcases lt_trichotomy c 0 with hc0 | rfl | hc0
  · refine ⟨n, m, ?_, ?_⟩ <;> rw [ratAdd_zpow_apply]
    · linarith [(div_lt_iff_of_neg hc0).mp hn]
    · linarith [(lt_div_iff_of_neg hc0).mp hm]
  · exact absurd rfl hc
  · refine ⟨m, n, ?_, ?_⟩ <;> rw [ratAdd_zpow_apply]
    · linarith [(lt_div_iff₀ hc0).mp hm]
    · linarith [(div_lt_iff₀ hc0).mp hn]

private lemma isBump_of_conjRatAddOne {S : Set ℚ} (f : ℚ ≃o ℚ)
    (hsupp : support f = S) (hne : ∃ q, q ∈ S)
    (he : ∃ e : ℚ ≃o S, ∀ (q : ℚ) (hq : q ∈ S), f q = (e (ratAdd 1 (e.symm ⟨q, hq⟩))).1) :
    IsBump f := by
  rw [isBump_def]
  obtain ⟨e, hf⟩ := he
  obtain ⟨q₀, hq₀⟩ := hne
  refine ⟨⟨⟨⟦q₀⟧, (mem_support_iff_parity_ne_zero f q₀).mp (hsupp ▸ hq₀)⟩⟩, ⟨?_⟩⟩
  rintro ⟨X, hX⟩ ⟨Y, hY⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep X
  obtain ⟨y, rfl⟩ := Quotient.exists_rep Y
  have hx : x ∈ S := hsupp ▸ (mem_support_iff_parity_ne_zero f x).mpr hX
  have hy : y ∈ S := hsupp ▸ (mem_support_iff_parity_ne_zero f y).mpr hY
  apply Subtype.ext
  apply Quotient.sound
  change orbitalRel f x y
  rw [orbitalRel_iff]
  obtain ⟨m, hm⟩ := exists_int_lt (e.symm ⟨y, hy⟩ - e.symm ⟨x, hx⟩)
  obtain ⟨n, hn⟩ := exists_int_gt (e.symm ⟨y, hy⟩ - e.symm ⟨x, hx⟩)
  have hpow : ∀ (r : ℤ) (z : ℚ) (hz : z ∈ S),
      (f ^ r) z = (e ((ratAdd 1 ^ r) (e.symm ⟨z, hz⟩))).1 := by
    intro r z hz
    have hstep : ∀ (g₁ g₂ : ℚ ≃o ℚ),
        (∀ (q : ℚ) (hq : q ∈ S), g₁ q = (e (g₂ (e.symm ⟨q, hq⟩))).1) →
        ∀ (k : ℕ) (w : ℚ) (hw : w ∈ S),
          (g₁ ^ k) w = (e ((g₂ ^ k) (e.symm ⟨w, hw⟩))).1 := fun g₁ g₂ hg k ↦ by
      induction k with
      | zero => intro w hw; simp
      | succ k ih =>
        intro w hw
        rw [pow_succ', RelIso.mul_apply, ih w hw, hg _ (e _).2]
        simp [pow_succ', RelIso.mul_apply]
    cases r with
    | ofNat k => simp [hstep f (ratAdd 1) hf k z hz]
    | negSucc k =>
      rw [zpow_negSucc, ← inv_pow, zpow_negSucc, ← inv_pow]
      refine hstep f⁻¹ (ratAdd 1)⁻¹ (fun w hw ↦ ?_) (k + 1) z hz
      set u : S := e ((ratAdd 1)⁻¹ (e.symm ⟨w, hw⟩))
      have hfu : f u.1 = w := by
        rw [hf u.1 u.2]
        change (e (ratAdd 1 (e.symm u))).1 = _
        simp [u]
      conv_lhs => rw [← hfu, RelIso.inv_apply_self]
  refine ⟨m, n, ?_, ?_⟩
  · rw [hpow m x hx]
    change (e ((ratAdd 1 ^ m) (e.symm ⟨x, hx⟩)) : S) ≤ ⟨y, hy⟩
    rw [← e.symm.le_iff_le, e.symm_apply_apply, ratAdd_zpow_apply, mul_one]
    linarith
  · rw [hpow n x hx]
    change (⟨y, hy⟩ : S) ≤ e ((ratAdd 1 ^ n) (e.symm ⟨x, hx⟩))
    rw [← e.symm.le_iff_le, e.symm_apply_apply, ratAdd_zpow_apply, mul_one]
    linarith

private lemma ordConnected_ratIoo (a b : ℝ) :
    Set.OrdConnected {q : ℚ | a < (q : ℝ) ∧ (q : ℝ) < b} :=
  ⟨fun _ hx _ hy _ ⟨hxz, hzy⟩ ↦
    ⟨hx.1.trans_le (Rat.cast_le.mpr hxz), (Rat.cast_le.mpr hzy).trans_lt hy.2⟩⟩

private lemma ordConnected_ratIio (a : ℝ) :
    Set.OrdConnected {q : ℚ | (q : ℝ) < a} := by
  refine ⟨fun x _ y hy z ⟨_, hzy⟩ ↦ ?_⟩
  change (y : ℝ) < a at hy
  exact (Rat.cast_le.mpr hzy).trans_lt hy

private lemma ordConnected_ratIoi (a : ℝ) :
    Set.OrdConnected {q : ℚ | a < (q : ℝ)} := by
  refine ⟨fun x hx y _ z ⟨hxz, _⟩ ↦ ?_⟩
  change a < (x : ℝ) at hx
  exact hx.trans_le (Rat.cast_le.mpr hxz)

/-- Explicit positive bump order automorphism of `ℚ` supported on `(a, b) ∩ ℚ`. -/
noncomputable def ratBumpIoo (a b : ℝ) (hab : a < b) : ℚ ≃o ℚ :=
  let e := ratIooEquiv a b hab
  extendOrderIso {q : ℚ | a < (q : ℝ) ∧ (q : ℝ) < b} (ordConnected_ratIoo a b)
    (e.symm.trans ((ratAdd 1).trans e))

/-- Inside `(a, b)`, `PaperLib.OrderIso.ratBumpIoo a b hab` conjugates `ratAdd 1` via
`ratIooEquiv`. -/
theorem ratBumpIoo_apply_of_mem {a b : ℝ} (hab : a < b) {q : ℚ}
    (hq : a < (q : ℝ) ∧ (q : ℝ) < b) :
    ratBumpIoo a b hab q =
      (ratIooEquiv a b hab (ratAdd 1 ((ratIooEquiv a b hab).symm ⟨q, hq⟩))).1 :=
  extendOrderIso_apply_of_mem (ordConnected_ratIoo a b) _ hq

/-- Outside `(a, b)`, `PaperLib.OrderIso.ratBumpIoo a b hab` acts as the identity. -/
theorem ratBumpIoo_apply_of_notMem {a b : ℝ} (hab : a < b) {q : ℚ}
    (hq : ¬ (a < (q : ℝ) ∧ (q : ℝ) < b)) : ratBumpIoo a b hab q = q :=
  extendOrderIso_apply_of_notMem (ordConnected_ratIoo a b) _ hq

/-- Inside `(a, b)`, `PaperLib.OrderIso.ratBumpIoo a b hab` strictly increases every rational
point. -/
theorem lt_ratBumpIoo_of_mem {a b : ℝ} (hab : a < b) {q : ℚ}
    (hq : a < (q : ℝ) ∧ (q : ℝ) < b) : q < ratBumpIoo a b hab q := by
  rw [ratBumpIoo_apply_of_mem hab hq]
  change (⟨q, hq⟩ : {q : ℚ // a < (q : ℝ) ∧ (q : ℝ) < b}).1 < _
  rw [Subtype.coe_lt_coe]
  conv_lhs => rw [← (ratIooEquiv a b hab).apply_symm_apply ⟨q, hq⟩]
  exact (ratIooEquiv a b hab).strictMono (lt_add_one _)

/-- The support of `PaperLib.OrderIso.ratBumpIoo a b hab` is
`{q : ℚ | a < (q : ℝ) ∧ (q : ℝ) < b}`. -/
theorem support_ratBumpIoo (a b : ℝ) (hab : a < b) :
    support (ratBumpIoo a b hab) = {q : ℚ | a < (q : ℝ) ∧ (q : ℝ) < b} := by
  ext q
  rw [mem_support_iff]
  by_cases hq : a < (q : ℝ) ∧ (q : ℝ) < b
  · exact iff_of_true (ne_of_gt (lt_ratBumpIoo_of_mem hab hq)) hq
  · exact iff_of_false (not_ne_iff.mpr (ratBumpIoo_apply_of_notMem hab hq)) hq

/-- `PaperLib.OrderIso.ratBumpIoo a b hab` is a single-orbital bump. -/
theorem isBump_ratBumpIoo (a b : ℝ) (hab : a < b) : IsBump (ratBumpIoo a b hab) :=
  isBump_of_conjRatAddOne _ (support_ratBumpIoo a b hab) (exists_rat_btwn hab)
    ⟨ratIooEquiv a b hab, fun _ hq ↦ ratBumpIoo_apply_of_mem hab hq⟩

/-- Explicit cofinal order automorphism of `ℚ` supported on the left ray `(-∞, a) ∩ ℚ`. -/
noncomputable def ratCofinalLeft (a : ℝ) : ℚ ≃o ℚ :=
  let e := ratIioEquiv a
  extendOrderIso {q : ℚ | (q : ℝ) < a} (ordConnected_ratIio a)
    (e.symm.trans ((ratAdd 1).trans e))

/-- Inside `(-∞, a)`, `PaperLib.OrderIso.ratCofinalLeft a` conjugates `ratAdd 1` via
`ratIioEquiv`. -/
theorem ratCofinalLeft_apply_of_mem (a : ℝ) {q : ℚ} (hq : (q : ℝ) < a) :
    ratCofinalLeft a q = (ratIioEquiv a (ratAdd 1 ((ratIioEquiv a).symm ⟨q, hq⟩))).1 :=
  extendOrderIso_apply_of_mem (ordConnected_ratIio a) _ hq

/-- Outside `(-∞, a)`, `PaperLib.OrderIso.ratCofinalLeft a` acts as the identity. -/
theorem ratCofinalLeft_apply_of_notMem (a : ℝ) {q : ℚ} (hq : a ≤ (q : ℝ)) :
    ratCofinalLeft a q = q :=
  extendOrderIso_apply_of_notMem (ordConnected_ratIio a) _ (not_lt.mpr hq)

/-- Inside `(-∞, a)`, `PaperLib.OrderIso.ratCofinalLeft a` strictly increases every rational
point. -/
theorem lt_ratCofinalLeft_of_mem (a : ℝ) {q : ℚ} (hq : (q : ℝ) < a) :
    q < ratCofinalLeft a q := by
  rw [ratCofinalLeft_apply_of_mem a hq]
  change (⟨q, hq⟩ : {q : ℚ // (q : ℝ) < a}).1 < _
  rw [Subtype.coe_lt_coe]
  conv_lhs => rw [← (ratIioEquiv a).apply_symm_apply ⟨q, hq⟩]
  exact (ratIioEquiv a).strictMono (lt_add_one _)

/-- The support of `PaperLib.OrderIso.ratCofinalLeft a` is `{q : ℚ | (q : ℝ) < a}`. -/
theorem support_ratCofinalLeft (a : ℝ) :
    support (ratCofinalLeft a) = {q : ℚ | (q : ℝ) < a} := by
  ext q
  rw [mem_support_iff]
  by_cases hq : (q : ℝ) < a
  · exact iff_of_true (ne_of_gt (lt_ratCofinalLeft_of_mem a hq)) hq
  · exact iff_of_false (not_ne_iff.mpr (ratCofinalLeft_apply_of_notMem a (not_lt.mp hq))) hq

/-- `PaperLib.OrderIso.ratCofinalLeft a` is cofinal. -/
theorem isCofinal_ratCofinalLeft (a : ℝ) : IsCofinal (ratCofinalLeft a) :=
  (isCofinal_def _).mpr ⟨a, Or.inl (support_ratCofinalLeft a)⟩

/-- The cofinal endpoint of `PaperLib.OrderIso.ratCofinalLeft a` is `a`. -/
theorem cofinalEndpoint_ratCofinalLeft (a : ℝ) :
    cofinalEndpoint (ratCofinalLeft a) (isCofinal_ratCofinalLeft a) = a := by
  rw [cofinalEndpoint_eq_iff]
  exact Or.inl (support_ratCofinalLeft a)

/-- `PaperLib.OrderIso.ratCofinalLeft a` is a single-orbital bump. -/
theorem isBump_ratCofinalLeft (a : ℝ) : IsBump (ratCofinalLeft a) :=
  isBump_of_conjRatAddOne _ (support_ratCofinalLeft a) (exists_rat_lt a)
    ⟨ratIioEquiv a, fun _ hq ↦ ratCofinalLeft_apply_of_mem a hq⟩

/-- Explicit cofinal order automorphism of `ℚ` supported on the right ray `(a, ∞) ∩ ℚ`. -/
noncomputable def ratCofinalRight (a : ℝ) : ℚ ≃o ℚ :=
  let e := ratIoiEquiv a
  extendOrderIso {q : ℚ | a < (q : ℝ)} (ordConnected_ratIoi a)
    (e.symm.trans ((ratAdd 1).trans e))

/-- Inside `(a, ∞)`, `PaperLib.OrderIso.ratCofinalRight a` conjugates `ratAdd 1` via
`ratIoiEquiv`. -/
theorem ratCofinalRight_apply_of_mem (a : ℝ) {q : ℚ} (hq : a < (q : ℝ)) :
    ratCofinalRight a q = (ratIoiEquiv a (ratAdd 1 ((ratIoiEquiv a).symm ⟨q, hq⟩))).1 :=
  extendOrderIso_apply_of_mem (ordConnected_ratIoi a) _ hq

/-- Outside `(a, ∞)`, `PaperLib.OrderIso.ratCofinalRight a` acts as the identity. -/
theorem ratCofinalRight_apply_of_notMem (a : ℝ) {q : ℚ} (hq : (q : ℝ) ≤ a) :
    ratCofinalRight a q = q :=
  extendOrderIso_apply_of_notMem (ordConnected_ratIoi a) _ (not_lt.mpr hq)

/-- Inside `(a, ∞)`, `PaperLib.OrderIso.ratCofinalRight a` strictly increases every rational
point. -/
theorem lt_ratCofinalRight_of_mem (a : ℝ) {q : ℚ} (hq : a < (q : ℝ)) :
    q < ratCofinalRight a q := by
  rw [ratCofinalRight_apply_of_mem a hq]
  change (⟨q, hq⟩ : {q : ℚ // a < (q : ℝ)}).1 < _
  rw [Subtype.coe_lt_coe]
  conv_lhs => rw [← (ratIoiEquiv a).apply_symm_apply ⟨q, hq⟩]
  exact (ratIoiEquiv a).strictMono (lt_add_one _)

/-- The support of `PaperLib.OrderIso.ratCofinalRight a` is `{q : ℚ | a < (q : ℝ)}`. -/
theorem support_ratCofinalRight (a : ℝ) :
    support (ratCofinalRight a) = {q : ℚ | a < (q : ℝ)} := by
  ext q
  rw [mem_support_iff]
  by_cases hq : a < (q : ℝ)
  · exact iff_of_true (ne_of_gt (lt_ratCofinalRight_of_mem a hq)) hq
  · exact iff_of_false (not_ne_iff.mpr (ratCofinalRight_apply_of_notMem a (not_lt.mp hq))) hq

/-- `PaperLib.OrderIso.ratCofinalRight a` is cofinal. -/
theorem isCofinal_ratCofinalRight (a : ℝ) : IsCofinal (ratCofinalRight a) :=
  (isCofinal_def _).mpr ⟨a, Or.inr (support_ratCofinalRight a)⟩

/-- The cofinal endpoint of `PaperLib.OrderIso.ratCofinalRight a` is `a`. -/
theorem cofinalEndpoint_ratCofinalRight (a : ℝ) :
    cofinalEndpoint (ratCofinalRight a) (isCofinal_ratCofinalRight a) = a := by
  rw [cofinalEndpoint_eq_iff]
  exact Or.inr (support_ratCofinalRight a)

/-- `PaperLib.OrderIso.ratCofinalRight a` is a single-orbital bump. -/
theorem isBump_ratCofinalRight (a : ℝ) : IsBump (ratCofinalRight a) :=
  isBump_of_conjRatAddOne _ (support_ratCofinalRight a) (exists_rat_gt a)
    ⟨ratIoiEquiv a, fun _ hq ↦ ratCofinalRight_apply_of_mem a hq⟩

end BumpConstructors

/-! ### Interval-mapping and Dedekind-cut conjugators on `ℚ` -/

section IntervalAndCutConjugators

private def ratFivePart (a b : ℚ) : Fin 5 → Set ℚ
  | 0 => {q | q < a}
  | 1 => {q | q = a}
  | 2 => {q | a < q ∧ q < b}
  | 3 => {q | q = b}
  | 4 => {q | b < q}

private lemma ratFivePart_cov (a b q : ℚ) : ∃ i : Fin 5, q ∈ ratFivePart a b i := by
  rcases lt_trichotomy q a with h1 | rfl | h1
  · exact ⟨0, h1⟩
  · exact ⟨1, rfl⟩
  · rcases lt_trichotomy q b with h2 | rfl | h2
    · exact ⟨2, h1, h2⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, h2⟩

private lemma ratFivePart_sep {a b : ℚ} (hab : a < b) {i j : Fin 5} (hij : i < j)
    {x y : ℚ} (hx : x ∈ ratFivePart a b i) (hy : y ∈ ratFivePart a b j) : x < y := by
  fin_cases i <;> fin_cases j <;> simp only [ratFivePart, Set.mem_ofPred_eq] at hij hx hy
  all_goals first | contradiction | linarith

private def ratSingletonIso {α : Type*} [Preorder α] (a b : α) :
    {x : α // x = a} ≃o {y : α // y = b} where
  toFun _ := ⟨b, rfl⟩
  invFun _ := ⟨a, rfl⟩
  left_inv := fun ⟨_, h⟩ ↦ Subtype.ext h.symm
  right_inv := fun ⟨_, h⟩ ↦ Subtype.ext h.symm
  map_rel_iff' := fun {x y} ↦ by obtain ⟨x, rfl⟩ := x; obtain ⟨y, rfl⟩ := y; simp

private noncomputable def ratFivePartIso (a₁ b₁ c₁ d₁ : ℚ) (hab : a₁ < b₁) (hcd : c₁ < d₁) :
    ∀ i : Fin 5, ratFivePart a₁ b₁ i ≃o ratFivePart c₁ d₁ i
  | 0 => subtypeOrderIsoCongr (ratIioIso (a₁ : ℝ) (c₁ : ℝ))
      (fun _ ↦ Rat.cast_lt.symm) (fun _ ↦ Rat.cast_lt.symm)
  | 1 => ratSingletonIso a₁ c₁
  | 2 => ratIcoIoo a₁ b₁ c₁ d₁ hab hcd
  | 3 => ratSingletonIso b₁ d₁
  | 4 => subtypeOrderIsoCongr (ratIoiIso (b₁ : ℝ) (d₁ : ℝ))
      (fun _ ↦ Rat.cast_lt.symm) (fun _ ↦ Rat.cast_lt.symm)

/-- Given two rational open intervals `(a₁, b₁)` and `(c₁, d₁)` (`a₁ < b₁` and `c₁ < d₁`),
there exists `g : ℚ ≃o ℚ` sending `a₁ ↦ c₁`, `b₁ ↦ d₁`, and `(a₁, b₁)` onto `(c₁, d₁)`. -/
theorem exists_ratConj_Ioo_disjoint (a₁ b₁ c₁ d₁ : ℚ) (hab : a₁ < b₁) (hcd : c₁ < d₁) :
    ∃ g : ℚ ≃o ℚ, g a₁ = c₁ ∧ g b₁ = d₁ ∧
      (∀ q : ℚ, a₁ < q ∧ q < b₁ ↔ c₁ < g q ∧ g q < d₁) := by
  let g := patchOrderIso (ratFivePart a₁ b₁) (ratFivePart c₁ d₁)
    (ratFivePart_cov a₁ b₁) (ratFivePart_cov c₁ d₁)
    (ratFivePart_sep hab) (ratFivePart_sep hcd) (ratFivePartIso a₁ b₁ c₁ d₁ hab hcd)
  have ha : g a₁ = c₁ := patchOrderIso_apply_of_mem (i := (1 : Fin 5)) (x := a₁) rfl
  have hb : g b₁ = d₁ := patchOrderIso_apply_of_mem (i := (3 : Fin 5)) (x := b₁) rfl
  exact ⟨g, ha, hb, fun q ↦ by simp [← ha, ← hb, g.lt_iff_lt]⟩

private def ratIooFivePart (u v a b : ℚ) : Fin 5 → Set (Set.Ioo u v)
  | 0 => {x | x.1 < a}
  | 1 => {x | x.1 = a}
  | 2 => {x | a < x.1 ∧ x.1 < b}
  | 3 => {x | x.1 = b}
  | 4 => {x | b < x.1}

private lemma ratIooFivePart_cov (u v a b : ℚ) (x : Set.Ioo u v) :
    ∃ i : Fin 5, x ∈ ratIooFivePart u v a b i := by
  rcases lt_trichotomy x.1 a with h1 | h1 | h1
  · exact ⟨0, h1⟩
  · exact ⟨1, h1⟩
  · rcases lt_trichotomy x.1 b with h2 | h2 | h2
    · exact ⟨2, h1, h2⟩
    · exact ⟨3, h2⟩
    · exact ⟨4, h2⟩

private lemma ratIooFivePart_sep {u v a b : ℚ} (hab : a < b) {i j : Fin 5} (hij : i < j)
    {x y : Set.Ioo u v} (hx : x ∈ ratIooFivePart u v a b i)
    (hy : y ∈ ratIooFivePart u v a b j) : x < y := by
  fin_cases i <;> fin_cases j <;> simp only [ratIooFivePart, Set.mem_ofPred_eq] at hij hx hy
  all_goals first | contradiction | exact Subtype.mk_lt_mk.mpr (by linarith)

private noncomputable def ratIooSubIso {u v a b c d : ℚ} (hab : a < b) (hcd : c < d)
    (P Q : Set (Set.Ioo u v))
    (hP : ∀ x : Set.Ioo u v, x ∈ P ↔ a < x.1 ∧ x.1 < b)
    (hQ : ∀ y : Set.Ioo u v, y ∈ Q ↔ c < y.1 ∧ y.1 < d)
    (ha : u ≤ a) (hb : b ≤ v) (hc : u ≤ c) (hd : d ≤ v) : P ≃o Q :=
  let φ := ratIcoIoo a b c d hab hcd
  { toFun := fun ⟨x, hx⟩ ↦
      ⟨⟨(φ ⟨x.1, (hP x).mp hx⟩).1, hc.trans_lt (φ ⟨x.1, (hP x).mp hx⟩).2.1,
        (φ ⟨x.1, (hP x).mp hx⟩).2.2.trans_le hd⟩, (hQ _).mpr (φ ⟨x.1, (hP x).mp hx⟩).2⟩
    invFun := fun ⟨y, hy⟩ ↦
      ⟨⟨(φ.symm ⟨y.1, (hQ y).mp hy⟩).1, ha.trans_lt (φ.symm ⟨y.1, (hQ y).mp hy⟩).2.1,
        (φ.symm ⟨y.1, (hQ y).mp hy⟩).2.2.trans_le hb⟩, (hP _).mpr (φ.symm ⟨y.1, (hQ y).mp hy⟩).2⟩
    left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Subtype.ext (congrArg (fun z : Set.Ioo a b ↦ z.1)
      ((congrArg φ.symm (rfl : (⟨(φ ⟨x.1, (hP x).mp hx⟩).1,
        (φ ⟨x.1, (hP x).mp hx⟩).2⟩ : Set.Ioo c d) = φ ⟨x.1, (hP x).mp hx⟩)).trans
        (φ.symm_apply_apply ⟨x.1, (hP x).mp hx⟩))))
    right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (Subtype.ext (congrArg (fun z : Set.Ioo c d ↦ z.1)
      ((congrArg φ (rfl : (⟨(φ.symm ⟨y.1, (hQ y).mp hy⟩).1,
        (φ.symm ⟨y.1, (hQ y).mp hy⟩).2⟩ : Set.Ioo a b) = φ.symm ⟨y.1, (hQ y).mp hy⟩)).trans
        (φ.apply_symm_apply ⟨y.1, (hQ y).mp hy⟩))))
    map_rel_iff' := fun {x₁ x₂} ↦
      φ.map_rel_iff' (a := ⟨x₁.1.1, (hP x₁.1).mp x₁.2⟩) (b := ⟨x₂.1.1, (hP x₂.1).mp x₂.2⟩) }

private def ratIooSingletonIso {u v a b : ℚ} (ha : a ∈ Set.Ioo u v) (hb : b ∈ Set.Ioo u v) :
    {x : Set.Ioo u v // x.1 = a} ≃o {y : Set.Ioo u v // y.1 = b} where
  toFun _ := ⟨⟨b, hb⟩, rfl⟩
  invFun _ := ⟨⟨a, ha⟩, rfl⟩
  left_inv := fun ⟨_, h⟩ ↦ Subtype.ext (Subtype.ext h.symm)
  right_inv := fun ⟨_, h⟩ ↦ Subtype.ext (Subtype.ext h.symm)
  map_rel_iff' := fun {x y} ↦ by
    rcases x with ⟨⟨x, hx⟩, rfl⟩
    rcases y with ⟨⟨y, hy⟩, hxy⟩
    have heq : x = y := hxy.symm
    subst heq; simp

private noncomputable def ratIooFivePartIso (u v a₁ b₁ c₁ d₁ : ℚ)
    (hua : u < a₁) (hab : a₁ < b₁) (hbv : b₁ < v)
    (huc : u < c₁) (hcd : c₁ < d₁) (hdv : d₁ < v) :
    ∀ i : Fin 5, ratIooFivePart u v a₁ b₁ i ≃o ratIooFivePart u v c₁ d₁ i
  | 0 => ratIooSubIso hua huc (ratIooFivePart u v a₁ b₁ 0) (ratIooFivePart u v c₁ d₁ 0)
      (fun x ↦ ⟨fun h ↦ ⟨x.2.1, h⟩, fun h ↦ h.2⟩) (fun y ↦ ⟨fun h ↦ ⟨y.2.1, h⟩, fun h ↦ h.2⟩)
      le_rfl (hab.trans hbv).le le_rfl (hcd.trans hdv).le
  | 1 => ratIooSingletonIso ⟨hua, hab.trans hbv⟩ ⟨huc, hcd.trans hdv⟩
  | 2 => ratIooSubIso hab hcd (ratIooFivePart u v a₁ b₁ 2) (ratIooFivePart u v c₁ d₁ 2)
      (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) hua.le hbv.le huc.le hdv.le
  | 3 => ratIooSingletonIso ⟨hua.trans hab, hbv⟩ ⟨huc.trans hcd, hdv⟩
  | 4 => ratIooSubIso hbv hdv (ratIooFivePart u v a₁ b₁ 4) (ratIooFivePart u v c₁ d₁ 4)
      (fun x ↦ ⟨fun h ↦ ⟨h, x.2.2⟩, fun h ↦ h.1⟩) (fun y ↦ ⟨fun h ↦ ⟨h, y.2.2⟩, fun h ↦ h.1⟩)
      (hua.trans hab).le le_rfl (huc.trans hcd).le le_rfl

/-- When `(u, v)` contains both `[a₁, b₁]` and `[c₁, d₁]`, there exists `g : ℚ ≃o ℚ` fixing all
points outside `(u, v)` and mapping `a₁ ↦ c₁`, `b₁ ↦ d₁`, and `(a₁, b₁)` onto `(c₁, d₁)`. -/
theorem exists_ratConj_Ioo_within (u v a₁ b₁ c₁ d₁ : ℚ)
    (hua : u < a₁) (hab : a₁ < b₁) (hbv : b₁ < v)
    (huc : u < c₁) (hcd : c₁ < d₁) (hdv : d₁ < v) :
    ∃ g : ℚ ≃o ℚ, (∀ q : ℚ, q ≤ u ∨ v ≤ q → g q = q) ∧
      g a₁ = c₁ ∧ g b₁ = d₁ ∧ (∀ q : ℚ, a₁ < q ∧ q < b₁ ↔ c₁ < g q ∧ g q < d₁) := by
  let φ := patchOrderIso (ratIooFivePart u v a₁ b₁) (ratIooFivePart u v c₁ d₁)
    (ratIooFivePart_cov u v a₁ b₁) (ratIooFivePart_cov u v c₁ d₁)
    (ratIooFivePart_sep hab) (ratIooFivePart_sep hcd)
    (ratIooFivePartIso u v a₁ b₁ c₁ d₁ hua hab hbv huc hcd hdv)
  let g := extendOrderIso (Set.Ioo u v) Set.ordConnected_Ioo φ
  have ha : g a₁ = c₁ := by
    rw [extendOrderIso_apply_of_mem Set.ordConnected_Ioo φ ⟨hua, hab.trans hbv⟩]
    exact congrArg Subtype.val (patchOrderIso_apply_of_mem (i := (1 : Fin 5))
      (x := (⟨a₁, hua, hab.trans hbv⟩ : Set.Ioo u v)) rfl)
  have hb : g b₁ = d₁ := by
    rw [extendOrderIso_apply_of_mem Set.ordConnected_Ioo φ ⟨hua.trans hab, hbv⟩]
    exact congrArg Subtype.val (patchOrderIso_apply_of_mem (i := (3 : Fin 5))
      (x := (⟨b₁, hua.trans hab, hbv⟩ : Set.Ioo u v)) rfl)
  exact ⟨g, fun q hq ↦ extendOrderIso_apply_of_notMem Set.ordConnected_Ioo φ
      (fun ⟨h1, h2⟩ ↦ by rcases hq with hq | hq <;> linarith),
    ha, hb, fun q ↦ by simp [← ha, ← hb, g.lt_iff_lt]⟩

private def ratCutPart (a : ℝ) : Bool → Set ℚ
  | false => {q | (q : ℝ) < a}
  | true => {q | a < (q : ℝ)}

private lemma ratCutPart_cov {a : ℝ} (hirr : ∀ q : ℚ, (q : ℝ) ≠ a) (q : ℚ) :
    ∃ i : Bool, q ∈ ratCutPart a i := by
  rcases lt_trichotomy (q : ℝ) a with h | h | h
  · exact ⟨false, h⟩
  · exact False.elim (hirr q h)
  · exact ⟨true, h⟩

private lemma ratCutPart_sep (a : ℝ) {i j : Bool} (hij : i < j)
    {x y : ℚ} (hx : x ∈ ratCutPart a i) (hy : y ∈ ratCutPart a j) : x < y := by
  cases i <;> cases j
  · exact False.elim (lt_irrefl false hij)
  · change (x : ℝ) < a at hx
    change a < (y : ℝ) at hy
    exact Rat.cast_lt.mp (hx.trans hy)
  · exact absurd hij (by decide)
  · exact False.elim (lt_irrefl true hij)

/-- Any two irrational Dedekind cuts `a₁, a₂ : ℝ` (`∀ q : ℚ, (q : ℝ) ≠ aᵢ`) admit an order
automorphism `g : ℚ ≃o ℚ` carrying `(-∞, a₁) ∩ ℚ` onto `(-∞, a₂) ∩ ℚ` and `(a₁, ∞) ∩ ℚ` onto
`(a₂, ∞) ∩ ℚ`. -/
theorem exists_ratConj_cofinal_irrat (a₁ a₂ : ℝ)
    (h₁ : ∀ q : ℚ, (q : ℝ) ≠ a₁) (h₂ : ∀ q : ℚ, (q : ℝ) ≠ a₂) :
    ∃ g : ℚ ≃o ℚ, (∀ q : ℚ, (q : ℝ) < a₁ ↔ (g q : ℝ) < a₂) ∧
      (∀ q : ℚ, a₁ < (q : ℝ) ↔ a₂ < (g q : ℝ)) := by
  let ψ : ∀ i : Bool, ratCutPart a₁ i ≃o ratCutPart a₂ i
    | false => ratIioIso a₁ a₂
    | true => ratIoiIso a₁ a₂
  let g := patchOrderIso (ratCutPart a₁) (ratCutPart a₂)
    (ratCutPart_cov h₁) (ratCutPart_cov h₂) (ratCutPart_sep a₁) (ratCutPart_sep a₂) ψ
  have hlt : ∀ q : ℚ, (q : ℝ) < a₁ → (g q : ℝ) < a₂ := fun q hq ↦ by
    change g q ∈ ratCutPart a₂ false
    rw [patchOrderIso_apply_of_mem (i := false) hq]
    exact (ratIioIso a₁ a₂ ⟨q, hq⟩).2
  have hgt : ∀ q : ℚ, a₁ < (q : ℝ) → a₂ < (g q : ℝ) := fun q hq ↦ by
    change g q ∈ ratCutPart a₂ true
    rw [patchOrderIso_apply_of_mem (i := true) hq]
    exact (ratIoiIso a₁ a₂ ⟨q, hq⟩).2
  refine ⟨g, fun q ↦ ⟨hlt q, fun hgq ↦ ?_⟩, fun q ↦ ⟨hgt q, fun hgq ↦ ?_⟩⟩
  · rcases lt_trichotomy (q : ℝ) a₁ with h | h | h
    · exact h
    · exact False.elim (h₁ q h)
    · exact False.elim ((hgt q h).asymm hgq)
  · rcases lt_trichotomy (q : ℝ) a₁ with h | h | h
    · exact False.elim ((hlt q h).asymm hgq)
    · exact False.elim (h₁ q h)
    · exact h

/-- Given two cofinal order automorphisms `f₁, f₂ : ℚ ≃o ℚ` with supports `(-∞, a₁) ∩ ℚ` and
`(a₂, ∞) ∩ ℚ`, there exists `g : ℚ ≃o ℚ` such that `f₁` and `g * f₂ * g⁻¹` have disjoint
supports. -/
theorem exists_ratConj_cofinal_disjoint (f₁ f₂ : ℚ ≃o ℚ) (a₁ a₂ : ℝ)
    (h₁ : support f₁ = {q : ℚ | (q : ℝ) < a₁})
    (h₂ : support f₂ = {q : ℚ | a₂ < (q : ℝ)}) :
    ∃ g : ℚ ≃o ℚ, Disjoint (support f₁) (support (g * f₂ * g⁻¹)) := by
  obtain ⟨c, hc⟩ := exists_rat_gt (a₁ - a₂)
  refine ⟨ratAdd c, Set.disjoint_left.mpr fun r hr₁ hr₂ ↦ ?_⟩
  rw [support_conj] at hr₂
  obtain ⟨q, hq, rfl⟩ := hr₂
  rw [h₂] at hq
  change a₂ < (q : ℝ) at hq
  rw [h₁] at hr₁
  change ((ratAdd c q : ℚ) : ℝ) < a₁ at hr₁
  rw [ratAdd_apply, Rat.cast_add] at hr₁
  linarith

end IntervalAndCutConjugators

end PaperLib.OrderIso
