module

public import PaperLib.GroupTheory.Automorphism.OrderAutomorphism.CantorBumps
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith

/-!
# Glass's Conjugacy Theorem and Double Centralizer of a Single Bump on Aut(ℚ, <)

This module proves Glass's conjugacy classification theorem for $\mathrm{Aut}(\mathbb{Q}, <)$
(`ℚ ≃o ℚ`) in terms of parity-preserving order isomorphisms on the linearly ordered quotient of
orbitals, its specialization to coterminal automorphisms via nontrivial orbitals, the double
centralizer theorem identifying the bicommutant of any single-bump automorphism of `ℚ` with its
cyclic subgroup `Subgroup.zpowers f`, and concrete conjugacy/non-conjugacy witnesses under standard
Lean axioms.

## Main results

- `PaperLib.OrderIso.isConj_iff_orbitalPattern`: two order automorphisms `f, h : ℚ ≃o ℚ` are
  conjugate in `ℚ ≃o ℚ` if and only if there is a parity-preserving order isomorphism
  `Orbital f ≃o Orbital h`.
- `PaperLib.OrderIso.exists_nontrivialOrbitalEquiv_of_isConj`: conjugate order automorphisms on any
  linear order have parity-preserving order-isomorphic `NontrivialOrbital`s.
- `PaperLib.OrderIso.isConj_iff_nontrivialOrbitalPattern_of_isCoterminal`: for coterminal
  `f, h : ℚ ≃o ℚ`, conjugacy is classified by parity-preserving order isomorphisms on
  `NontrivialOrbital`.
- `PaperLib.OrderIso.mem_doubleCentralizer_iff_mem_zpowers_of_isBump`: for a single-bump
  automorphism `f : ℚ ≃o ℚ`, an automorphism `k : ℚ ≃o ℚ` commutes with every element of the
  centralizer of `f` if and only if `k ∈ Subgroup.zpowers f`.
- `PaperLib.OrderIso.isConj_ratAdd_pos`, `PaperLib.OrderIso.isConj_ratAdd_one_two`,
  `PaperLib.OrderIso.not_isConj_ratAdd_one_inv`,
  `PaperLib.OrderIso.not_isConj_ratAdd_one_ratBumpIoo`: positive and negative conjugacy witnesses
  on `ℚ ≃o ℚ`.

## References

- A. M. W. Glass, *Ordered Permutation Groups*, Cambridge University Press, 1982,
  DOI `10.1017/cbo9780511721243`.
- A. M. W. Glass, *Partially Ordered Groups*, World Scientific, 1999,
  DOI `10.1142/3811`.
- C. Holland, *The lattice-ordered groups of automorphisms of an ordered set*,
  Michigan Math. J. 10 (1963), 399–408, DOI `10.1307/mmj/1028998976`.
- S. McCleary, *o-primitive ordered permutation groups. II*,
  Pacific J. Math. 49 (1973), 431–443, DOI `10.2140/pjm.1973.49.431`.
-/

public section

namespace PaperLib.OrderIso

/-! ### Glass's conjugacy theorem on `Aut(ℚ, <)` -/

section GlassConjugacy

private lemma zpow_lt_zpow_succ_of_lt {α : Type*} [LinearOrder α] {f : α ≃o α} {a : α}
    (ha : a < f a) (r : ℤ) : (f ^ r) a < (f ^ (r + 1)) a :=
  ((f ^ r).strictMono ha).trans_eq (by rw [← RelIso.mul_apply, ← zpow_add_one])

private lemma zpow_le_zpow_of_le {α : Type*} [LinearOrder α] {f : α ≃o α} {a : α}
    (ha : a < f a) {r s : ℤ} (hrs : r ≤ s) : (f ^ r) a ≤ (f ^ s) a := by
  have hnat : ∀ k : ℕ, (f ^ r) a ≤ (f ^ (r + (k : ℤ))) a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hexp : r + ((k + 1 : ℕ) : ℤ) = r + (k : ℤ) + 1 := by omega
      rw [hexp]
      exact ih.trans (zpow_lt_zpow_succ_of_lt ha (r + (k : ℤ))).le
  have hs : s = r + ((s - r).toNat : ℤ) := by omega
  rw [hs]
  exact hnat (s - r).toNat

private lemma zpow_strictMono_of_lt {α : Type*} [LinearOrder α] {f : α ≃o α} {a : α}
    (ha : a < f a) : StrictMono (fun r : ℤ ↦ (f ^ r) a) := fun r _ hrs ↦
  (zpow_lt_zpow_succ_of_lt ha r).trans_le (zpow_le_zpow_of_le ha (Int.add_one_le_iff.mpr hrs))

private lemma exists_zpow_le_lt {α : Type*} [LinearOrder α] {f : α ≃o α} {a x : α}
    (ha : a < f a) (hax : orbitalRel f a x) :
    ∃ n : ℤ, (f ^ n) a ≤ x ∧ x < (f ^ (n + 1)) a := by
  rw [orbitalRel_iff] at hax
  obtain ⟨m, n, hm, hn⟩ := hax
  have hmn : m ≤ n := by
    by_contra! hnm
    exact (hm.trans hn).not_gt (zpow_strictMono_of_lt ha hnm)
  set S : Finset ℤ := (Finset.Icc m n).filter (fun r ↦ (f ^ r) a ≤ x)
  have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.left_mem_Icc.mpr hmn, hm⟩
  set n₀ : ℤ := S.max' ⟨m, hmS⟩
  have hn₀S := S.max'_mem ⟨m, hmS⟩
  rw [Finset.mem_filter, Finset.mem_Icc] at hn₀S
  refine ⟨n₀, hn₀S.2, ?_⟩
  rcases lt_or_eq_of_le hn₀S.1.2 with _ | heq
  · by_contra! hle
    exact (S.le_max' (n₀ + 1) (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩)).not_gt (by omega)
  · have hn₀_eq : n₀ = n := heq
    rw [hn₀_eq]
    exact hn.trans_lt (zpow_lt_zpow_succ_of_lt ha n)

private lemma zpow_neg_apply_zpow_self {α : Type*} [LE α] (f : α ≃o α) (n : ℤ) (a : α) :
    (f ^ (-n)) ((f ^ n) a) = a := by
  rw [← RelIso.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, RelIso.one_apply]

private lemma zpow_apply_zpow_neg_self {α : Type*} [LE α] (f : α ≃o α) (n : ℤ) (a : α) :
    (f ^ n) ((f ^ (-n)) a) = a := by
  rw [← RelIso.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, RelIso.one_apply]

private lemma zpow_neg_apply_zpow_succ {α : Type*} [LE α] (f : α ≃o α) (n : ℤ) (a : α) :
    (f ^ (-n)) ((f ^ (n + 1)) a) = f a := by
  have hexp : (-n) + (n + 1) = (1 : ℤ) := by omega
  rw [← RelIso.mul_apply, ← zpow_add, hexp, zpow_one]

private noncomputable def positiveOrbitalDomainIso (f : ℚ ≃o ℚ) {a₀ : ℚ} (ha₀ : a₀ < f a₀) :
    (ℤ ×ₗ Set.Ico a₀ (f a₀)) ≃o (Quotient.mk (orbitalSetoid f) a₀ : Orbital f) := by
  have hmem : ∀ (n : ℤ) (x : Set.Ico a₀ (f a₀)),
      (f ^ n) x.1 ∈ (Quotient.mk (orbitalSetoid f) a₀ : Orbital f) := fun n x ↦ by
    have hx : x.1 ∈ (Quotient.mk (orbitalSetoid f) a₀ : Orbital f) :=
      mem_orbital_of_le rfl (apply_mem_orbital_iff.mpr rfl) x.2.1 x.2.2.le
    rw [mem_orbital_iff, mk_zpow_apply, ← mem_orbital_iff]
    exact hx
  have hrel : ∀ y : (Quotient.mk (orbitalSetoid f) a₀ : Orbital f),
      ∃ n : ℤ, (f ^ n) a₀ ≤ y.1 ∧ y.1 < (f ^ (n + 1)) a₀ := fun y ↦
    exists_zpow_le_lt ha₀ (orbitalRel_symm f (mem_mk_iff.mp y.2))
  let toFun : (ℤ ×ₗ Set.Ico a₀ (f a₀)) → (Quotient.mk (orbitalSetoid f) a₀ : Orbital f) :=
    fun p ↦ ⟨(f ^ (ofLex p).1) (ofLex p).2.1, hmem (ofLex p).1 (ofLex p).2⟩
  let invFun : (Quotient.mk (orbitalSetoid f) a₀ : Orbital f) → (ℤ ×ₗ Set.Ico a₀ (f a₀)) :=
    fun y ↦
      let n := Classical.choose (hrel y)
      let hn := Classical.choose_spec (hrel y)
      toLex (n, ⟨(f ^ (-n)) y.1,
        (zpow_neg_apply_zpow_self f n a₀).symm.trans_le ((f ^ (-n)).monotone hn.1),
        ((f ^ (-n)).strictMono hn.2).trans_eq (zpow_neg_apply_zpow_succ f n a₀)⟩)
  have hstrict : StrictMono toFun := by
    intro p₁ p₂ hp
    rcases Prod.Lex.lt_iff.mp hp with hn | ⟨heq, hx⟩
    · change (f ^ (ofLex p₁).1) (ofLex p₁).2.1 < (f ^ (ofLex p₂).1) (ofLex p₂).2.1
      calc (f ^ (ofLex p₁).1) (ofLex p₁).2.1
          < (f ^ (ofLex p₁).1) (f a₀) := (f ^ (ofLex p₁).1).strictMono (ofLex p₁).2.2.2
        _ = (f ^ ((ofLex p₁).1 + 1)) a₀ := by rw [← RelIso.mul_apply, ← zpow_add_one]
        _ ≤ (f ^ (ofLex p₂).1) a₀ := zpow_le_zpow_of_le ha₀ (Int.add_one_le_iff.mpr hn)
        _ ≤ (f ^ (ofLex p₂).1) (ofLex p₂).2.1 := (f ^ (ofLex p₂).1).monotone (ofLex p₂).2.2.1
    · change (f ^ (ofLex p₁).1) (ofLex p₁).2.1 < (f ^ (ofLex p₂).1) (ofLex p₂).2.1
      rw [heq]
      exact (f ^ (ofLex p₂).1).strictMono hx
  have hright : ∀ y, toFun (invFun y) = y := fun y ↦
    Subtype.ext (zpow_apply_zpow_neg_self f (Classical.choose (hrel y)) y.1)
  exact ⟨⟨toFun, invFun, fun p ↦ hstrict.injective (hright (toFun p)), hright⟩, hstrict.le_iff_le⟩

private lemma positiveOrbitalDomainIso_apply (f : ℚ ≃o ℚ) {a₀ : ℚ} (ha₀ : a₀ < f a₀)
    (n : ℤ) (x : Set.Ico a₀ (f a₀)) :
    (positiveOrbitalDomainIso f ha₀ (toLex (n, x))).1 = (f ^ n) x.1 := rfl

private def lexCongrRight {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ]
    (e : β ≃o γ) : (α ×ₗ β) ≃o (α ×ₗ γ) where
  toFun p := toLex ((ofLex p).1, e (ofLex p).2)
  invFun p := toLex ((ofLex p).1, e.symm (ofLex p).2)
  left_inv p := by simp
  right_inv p := by simp
  map_rel_iff' {p₁ p₂} := by simp only [Equiv.coe_fn_mk, Prod.Lex.le_iff, ofLex_toLex, e.le_iff_le]

private lemma exists_orbital_intertwining_pos (f h : ℚ ≃o ℚ)
    (X : Orbital f) (Y : Orbital h)
    (hXf : orbitalParity f X = .pos) (hYh : orbitalParity h Y = .pos) :
    ∃ ψ : (X : Set ℚ) ≃o (Y : Set ℚ),
      ∀ x : (X : Set ℚ), (ψ ⟨f x.1, apply_mem_orbital_iff.mpr x.2⟩).1 = h (ψ x).1 := by
  obtain ⟨a₀, rfl⟩ := Quotient.exists_rep X
  obtain ⟨b₀, rfl⟩ := Quotient.exists_rep Y
  have ha₀ : a₀ < f a₀ := orbitalParity_eq_pos_iff.mp hXf a₀ rfl
  have hb₀ : b₀ < h b₀ := orbitalParity_eq_pos_iff.mp hYh b₀ rfl
  let φ := ratIcoIso a₀ (f a₀) b₀ (h b₀) ha₀ hb₀
  let ψ : (⟦a₀⟧ : Orbital f) ≃o (⟦b₀⟧ : Orbital h) :=
    (positiveOrbitalDomainIso f ha₀).symm.trans
      ((lexCongrRight φ).trans (positiveOrbitalDomainIso h hb₀))
  refine ⟨ψ, fun x ↦ ?_⟩
  set p := (positiveOrbitalDomainIso f ha₀).symm x
  set n := (ofLex p).1
  set x₀ := (ofLex p).2
  have hp : (positiveOrbitalDomainIso f ha₀).symm x = toLex (n, x₀) := rfl
  have hx1 : x.1 = (f ^ n) x₀.1 := by
    rw [← positiveOrbitalDomainIso_apply f ha₀ n x₀, ← hp, _root_.OrderIso.apply_symm_apply]
  have hfx : (⟨f x.1, apply_mem_orbital_iff.mpr x.2⟩ : (⟦a₀⟧ : Orbital f)) =
      positiveOrbitalDomainIso f ha₀ (toLex (n + 1, x₀)) := by
    apply Subtype.ext
    change f x.1 = (f ^ (n + 1)) x₀.1
    rw [hx1, ← RelIso.mul_apply, ← zpow_one_add, add_comm]
  have hψx : (ψ x).1 = (h ^ n) (φ x₀).1 := by
    change (positiveOrbitalDomainIso h hb₀
      (lexCongrRight φ ((positiveOrbitalDomainIso f ha₀).symm x))).1 = _
    rw [hp]; rfl
  have hψfx : (ψ ⟨f x.1, apply_mem_orbital_iff.mpr x.2⟩).1 = (h ^ (n + 1)) (φ x₀).1 := by
    rw [hfx]
    change (positiveOrbitalDomainIso h hb₀ (lexCongrRight φ ((positiveOrbitalDomainIso f ha₀).symm
      (positiveOrbitalDomainIso f ha₀ (toLex (n + 1, x₀)))))).1 = _
    rw [_root_.OrderIso.symm_apply_apply]; rfl
  rw [hψfx, hψx, ← RelIso.mul_apply, ← zpow_one_add, add_comm]

private lemma orbitalParity_inv_eq_pos_of_neg {α : Type*} [LinearOrder α] {f : α ≃o α}
    {X : Orbital f} (hX : orbitalParity f X = .neg) :
    orbitalParity f⁻¹ (orbitalOrderIsoInv f X) = .pos := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep X
  rw [orbitalOrderIsoInv_mk]
  exact orbitalParity_eq_pos_iff_exists.mpr
    ⟨a, rfl, by simpa using f⁻¹.strictMono (orbitalParity_eq_neg_iff.mp hX a rfl)⟩

private lemma exists_orbital_intertwining (f h : ℚ ≃o ℚ) (X : Orbital f) (Y : Orbital h)
    (hpar : orbitalParity h Y = orbitalParity f X) :
    ∃ ψ : (X : Set ℚ) ≃o (Y : Set ℚ),
      ∀ x : (X : Set ℚ), (ψ ⟨f x.1, apply_mem_orbital_iff.mpr x.2⟩).1 = h (ψ x).1 := by
  cases hp : orbitalParity f X
  · exact exists_orbital_intertwining_pos f h X Y hp (hpar.trans hp)
  · obtain ⟨ψ₀, hψ₀⟩ := exists_orbital_intertwining_pos f⁻¹ h⁻¹
      (orbitalOrderIsoInv f X) (orbitalOrderIsoInv h Y)
      (orbitalParity_inv_eq_pos_of_neg hp) (orbitalParity_inv_eq_pos_of_neg (hpar.trans hp))
    have hXset : ∀ q : ℚ, q ∈ X ↔ q ∈ orbitalOrderIsoInv f X := by
      obtain ⟨a, rfl⟩ := Quotient.exists_rep X
      intro q
      rw [orbitalOrderIsoInv_mk, mem_mk_iff, mem_mk_iff]
      exact (orbitalRel_inv_iff f q a).symm
    have hYset : ∀ q : ℚ, q ∈ Y ↔ q ∈ orbitalOrderIsoInv h Y := by
      obtain ⟨b, rfl⟩ := Quotient.exists_rep Y
      intro q
      rw [orbitalOrderIsoInv_mk, mem_mk_iff, mem_mk_iff]
      exact (orbitalRel_inv_iff h q b).symm
    let ψ : (X : Set ℚ) ≃o (Y : Set ℚ) := subtypeOrderIsoCongr ψ₀
      (fun q ↦ SetLike.mem_coe.trans (hXset q)) (fun q ↦ SetLike.mem_coe.trans (hYset q))
    refine ⟨ψ, fun x ↦ ?_⟩
    set x' : (orbitalOrderIsoInv f X : Orbital f⁻¹) :=
      ⟨f x.1, (hXset (f x.1)).mp (apply_mem_orbital_iff.mpr x.2)⟩
    have hstep := hψ₀ x'
    have h1 : (ψ₀ ⟨f⁻¹ x'.1, apply_mem_orbital_iff.mpr x'.2⟩).1 = (ψ x).1 := by
      rw [subtypeOrderIsoCongr_apply]
      exact congrArg (fun z : (orbitalOrderIsoInv f X : Orbital f⁻¹) ↦ (ψ₀ z).1)
        (Subtype.ext (RelIso.inv_apply_self f x.1))
    have h2 : (ψ ⟨f x.1, apply_mem_orbital_iff.mpr x.2⟩).1 = (ψ₀ x').1 :=
      subtypeOrderIsoCongr_apply _ _ _ _
    rw [h1, ← h2] at hstep
    simpa [RelIso.apply_inv_self] using (congrArg (fun z ↦ h z) hstep).symm
  · have hYzero : orbitalParity h Y = .zero := hpar.trans hp
    obtain ⟨a₀, rfl⟩ := Quotient.exists_rep X
    obtain ⟨b₀, rfl⟩ := Quotient.exists_rep Y
    refine ⟨
      { toFun := fun _ ↦ ⟨b₀, rfl⟩
        invFun := fun _ ↦ ⟨a₀, rfl⟩
        left_inv := fun x ↦ Subtype.ext (eq_of_mem_orbital_of_parity_zero hp rfl x.2)
        right_inv := fun y ↦ Subtype.ext (eq_of_mem_orbital_of_parity_zero hYzero rfl y.2)
        map_rel_iff' := fun {x₁ x₂} ↦ by
          have hx₁ : x₁ = ⟨a₀, rfl⟩ :=
            Subtype.ext (eq_of_mem_orbital_of_parity_zero hp (a := x₁.1) (b := a₀) x₁.2 rfl)
          have hx₂ : x₂ = ⟨a₀, rfl⟩ :=
            Subtype.ext (eq_of_mem_orbital_of_parity_zero hp (a := x₂.1) (b := a₀) x₂.2 rfl)
          subst hx₁ hx₂; simp },
      fun _ ↦ (orbitalParity_eq_zero_iff.mp hYzero b₀ rfl).symm⟩

/-- **Glass's Conjugacy Theorem**: two order automorphisms `f, h : ℚ ≃o ℚ` are conjugate in
`ℚ ≃o ℚ` if and only if there exists an order isomorphism `e : Orbital f ≃o Orbital h`
preserving `orbitalParity`. -/
theorem isConj_iff_orbitalPattern (f h : ℚ ≃o ℚ) :
    IsConj f h ↔
      ∃ e : Orbital f ≃o Orbital h,
        ∀ X : Orbital f, orbitalParity h (e X) = orbitalParity f X := by
  rw [isConj_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨conjOrbitalEquiv f g, orbitalParity_conjOrbitalEquiv f g⟩
  · rintro ⟨e, he⟩
    choose ψ hψ using fun X : Orbital f ↦ exists_orbital_intertwining f h X (e X) (he X)
    let g : ℚ ≃o ℚ := patchOrderIso
      (fun X : Orbital f ↦ (X : Set ℚ)) (fun X : Orbital f ↦ ((e X : Orbital h) : Set ℚ))
      (fun q ↦ ⟨⟦q⟧, rfl⟩) (fun q ↦ ⟨e.symm ⟦q⟧, by simp [mem_orbital_iff]⟩)
      (fun {_ _} hXY {_ _} hx hy ↦ lt_of_mem_of_lt hXY hx hy)
      (fun {_ _} hXY {_ _} hx hy ↦ lt_of_mem_of_lt (e.strictMono hXY) hx hy) ψ
    refine ⟨g, ?_⟩
    rw [mul_inv_eq_iff_eq_mul]
    ext q
    change g (f q) = h (g q)
    have hq : q ∈ ((⟦q⟧ : Orbital f) : Set ℚ) := rfl
    have hfq : f q ∈ ((⟦q⟧ : Orbital f) : Set ℚ) := apply_mem_orbital_iff.mpr rfl
    rw [patchOrderIso_apply_of_mem (i := (⟦q⟧ : Orbital f)) hfq,
      patchOrderIso_apply_of_mem (i := (⟦q⟧ : Orbital f)) hq]
    exact hψ ⟦q⟧ ⟨q, hq⟩

/-- Conjugate order automorphisms have parity-preserving order-isomorphic nontrivial orbitals. -/
theorem exists_nontrivialOrbitalEquiv_of_isConj {α : Type*} [LinearOrder α] {f h : α ≃o α}
    (hconj : IsConj f h) :
    ∃ e : NontrivialOrbital f ≃o NontrivialOrbital h,
      ∀ X : NontrivialOrbital f, orbitalParity h (e X).1 = orbitalParity f X.1 := by
  rw [isConj_iff] at hconj
  obtain ⟨g, rfl⟩ := hconj
  exact ⟨conjNontrivialOrbitalEquiv f g, fun X ↦ by simp [orbitalParity_conjOrbitalEquiv]⟩

/-- For coterminal order automorphisms `f, h : ℚ ≃o ℚ`, conjugacy is completely classified by
parity-preserving order isomorphisms on `NontrivialOrbital`. -/
theorem isConj_iff_nontrivialOrbitalPattern_of_isCoterminal {f h : ℚ ≃o ℚ}
    (hf : IsCoterminal f) (hh : IsCoterminal h) :
    IsConj f h ↔
      ∃ e : NontrivialOrbital f ≃o NontrivialOrbital h,
        ∀ X : NontrivialOrbital f, orbitalParity h (e X).1 = orbitalParity f X.1 := by
  refine ⟨exists_nontrivialOrbitalEquiv_of_isConj, ?_⟩
  rintro ⟨e, he⟩
  rw [isConj_iff_orbitalPattern]
  have hf_ne : ∀ X : Orbital f, orbitalParity f X ≠ .zero := fun X ↦ by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep X
    exact (mem_support_iff_parity_ne_zero f a).mp (by rw [hf.support_eq_univ]; trivial)
  have hh_ne : ∀ Y : Orbital h, orbitalParity h Y ≠ .zero := fun Y ↦ by
    obtain ⟨b, rfl⟩ := Quotient.exists_rep Y
    exact (mem_support_iff_parity_ne_zero h b).mp (by rw [hh.support_eq_univ]; trivial)
  let e' : Orbital f ≃o Orbital h :=
    { toFun := fun X ↦ (e ⟨X, hf_ne X⟩).1
      invFun := fun Y ↦ (e.symm ⟨Y, hh_ne Y⟩).1
      left_inv := fun X ↦ congrArg Subtype.val (e.left_inv ⟨X, hf_ne X⟩)
      right_inv := fun Y ↦ congrArg Subtype.val (e.right_inv ⟨Y, hh_ne Y⟩)
      map_rel_iff' := fun {X₁ X₂} ↦ e.map_rel_iff' (a := ⟨X₁, hf_ne X₁⟩) (b := ⟨X₂, hf_ne X₂⟩) }
  exact ⟨e', fun X ↦ he ⟨X, hf_ne X⟩⟩

end GlassConjugacy

/-! ### Double centralizer of a single bump on `ℚ` -/

section DoubleCentralizer

private lemma apply_mem_support_iff {α : Type*} [LE α] (g : α ≃o α) (x : α) :
    g x ∈ support g ↔ x ∈ support g := by
  simp only [mem_support_iff, ne_eq, g.injective.eq_iff]

private noncomputable def shiftPiece (f : ℚ ≃o ℚ) (c d : ℚ) (hcd : c < d) (n : ℤ) : ℚ ≃o ℚ :=
  (f ^ n) * ratBumpIoo (c : ℝ) (d : ℝ) (Rat.cast_lt.mpr hcd) * (f ^ n)⁻¹

private lemma mem_support_shiftPiece (f : ℚ ≃o ℚ) (c d : ℚ) (hcd : c < d) (n : ℤ) (x : ℚ) :
    x ∈ support (shiftPiece f c d hcd n) ↔ (f ^ n) c < x ∧ x < (f ^ n) d := by
  simp only [shiftPiece, support_conj, Set.mem_image, support_ratBumpIoo, Set.mem_ofPred_eq,
    Rat.cast_lt]
  refine ⟨?_, fun ⟨hx1, hx2⟩ ↦ ⟨(f ^ n)⁻¹ x, ⟨?_, ?_⟩, RelIso.apply_inv_self (f ^ n) x⟩⟩
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    exact ⟨(f ^ n).strictMono hy1, (f ^ n).strictMono hy2⟩
  · simpa [RelIso.inv_apply_self] using (f ^ n)⁻¹.strictMono hx1
  · simpa [RelIso.inv_apply_self] using (f ^ n)⁻¹.strictMono hx2

private lemma shiftPiece_subset_Ioo (f : ℚ ≃o ℚ) (a₀ c d : ℚ)
    (hac : a₀ < c) (hcd : c < d) (hdf : d < f a₀) (n : ℤ) {x : ℚ}
    (hx : x ∈ support (shiftPiece f c d hcd n)) :
    (f ^ n) a₀ < x ∧ x < (f ^ (n + 1)) a₀ := by
  rw [mem_support_shiftPiece] at hx
  exact ⟨((f ^ n).strictMono hac).trans hx.1,
    hx.2.trans (((f ^ n).strictMono hdf).trans_eq (by rw [← RelIso.mul_apply, ← zpow_add_one]))⟩

private lemma shiftPiece_disjoint (f : ℚ ≃o ℚ) (a₀ c d : ℚ)
    (ha₀ : a₀ < f a₀) (hac : a₀ < c) (hcd : c < d) (hdf : d < f a₀)
    {n₁ n₂ : ℤ} {x : ℚ}
    (hx₁ : x ∈ support (shiftPiece f c d hcd n₁))
    (hx₂ : x ∈ support (shiftPiece f c d hcd n₂)) : n₁ = n₂ := by
  have h1 := shiftPiece_subset_Ioo f a₀ c d hac hcd hdf n₁ hx₁
  have h2 := shiftPiece_subset_Ioo f a₀ c d hac hcd hdf n₂ hx₂
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hlt
  · exact False.elim ((h1.2.trans_le (zpow_le_zpow_of_le ha₀
      (Int.add_one_le_iff.mpr hlt)) |>.trans h2.1).false)
  · rfl
  · exact False.elim ((h2.2.trans_le (zpow_le_zpow_of_le ha₀
      (Int.add_one_le_iff.mpr hlt)) |>.trans h1.1).false)

private lemma exists_shiftBump (f : ℚ ≃o ℚ) (a₀ c d : ℚ)
    (ha₀ : a₀ < f a₀) (hac : a₀ < c) (hcd : c < d) (hdf : d < f a₀) :
    ∃ u : ℚ ≃o ℚ, Commute u f ∧
      ∀ z : ℚ, z ∈ support u ↔ ∃ n : ℤ, (f ^ n) c < z ∧ z < (f ^ n) d := by
  classical
  let P (n : ℤ) := support (shiftPiece f c d hcd n)
  let toFun : ℚ → ℚ := fun x ↦
    if h : ∃ n, x ∈ P n then shiftPiece f c d hcd (Classical.choose h) x else x
  let invFun : ℚ → ℚ := fun y ↦
    if h : ∃ n, y ∈ P n then (shiftPiece f c d hcd (Classical.choose h))⁻¹ y else y
  have hto_mem : ∀ {n : ℤ} {x : ℚ}, x ∈ P n → toFun x = shiftPiece f c d hcd n x := by
    intro n x hx
    have hex : ∃ m, x ∈ P m := ⟨n, hx⟩
    dsimp only [toFun]
    simp only [hex, ↓reduceDIte]
    rw [shiftPiece_disjoint f a₀ c d ha₀ hac hcd hdf (Classical.choose_spec hex) hx]
  have hto_not : ∀ {x : ℚ}, (∀ n, x ∉ P n) → toFun x = x := by
    intro x hx
    have hex : ¬ ∃ n, x ∈ P n := not_exists.mpr hx
    dsimp only [toFun]
    simp only [hex, ↓reduceDIte]
  have hinv_mem : ∀ {n : ℤ} {y : ℚ}, y ∈ P n → invFun y = (shiftPiece f c d hcd n)⁻¹ y := by
    intro n y hy
    have hex : ∃ m, y ∈ P m := ⟨n, hy⟩
    dsimp only [invFun]
    simp only [hex, ↓reduceDIte]
    rw [shiftPiece_disjoint f a₀ c d ha₀ hac hcd hdf (Classical.choose_spec hex) hy]
  have hinv_not : ∀ {y : ℚ}, (∀ n, y ∉ P n) → invFun y = y := by
    intro y hy
    have hex : ¬ ∃ n, y ∈ P n := not_exists.mpr hy
    dsimp only [invFun]
    simp only [hex, ↓reduceDIte]
  have hbound : ∀ {n : ℤ} {x : ℚ}, x ∈ P n → (f ^ n) c < toFun x ∧ toFun x < (f ^ n) d :=
    fun {n x} hx ↦ hto_mem hx ▸
      (mem_support_shiftPiece f c d hcd n _).mp ((apply_mem_support_iff _ x).mpr hx)
  let u : ℚ ≃o ℚ :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun x ↦ by
        by_cases hex : ∃ n, x ∈ P n
        · obtain ⟨n, hn⟩ := hex
          have hmem := (apply_mem_support_iff (shiftPiece f c d hcd n) x).mpr hn
          rw [hto_mem hn, hinv_mem hmem, RelIso.inv_apply_self]
        · rw [hto_not (not_exists.mp hex), hinv_not (not_exists.mp hex)]
      right_inv := fun y ↦ by
        by_cases hex : ∃ n, y ∈ P n
        · obtain ⟨n, hn⟩ := hex
          have hmem : (shiftPiece f c d hcd n)⁻¹ y ∈ P n := by
            rw [← apply_mem_support_iff (shiftPiece f c d hcd n), RelIso.apply_inv_self]
            exact hn
          rw [hinv_mem hn, hto_mem hmem, RelIso.apply_inv_self]
        · rw [hinv_not (not_exists.mp hex), hto_not (not_exists.mp hex)]
      map_rel_iff' := by
        refine StrictMono.le_iff_le ?_
        intro x y hxy
        change toFun x < toFun y
        by_cases hx : ∃ n, x ∈ P n <;> by_cases hy : ∃ m, y ∈ P m
        · obtain ⟨n, hn⟩ := hx
          obtain ⟨m, hm⟩ := hy
          rcases lt_trichotomy n m with hlt | rfl | hlt
          · have h1 := (shiftPiece_subset_Ioo f a₀ c d hac hcd hdf n
              ((apply_mem_support_iff _ x).mpr hn)).2
            have h2 := (shiftPiece_subset_Ioo f a₀ c d hac hcd hdf m
              ((apply_mem_support_iff _ y).mpr hm)).1
            rw [hto_mem hn, hto_mem hm]
            exact h1.trans ((zpow_le_zpow_of_le ha₀ (Int.add_one_le_iff.mpr hlt)).trans_lt h2)
          · rw [hto_mem hn, hto_mem hm]
            exact (shiftPiece f c d hcd n).strictMono hxy
          · have h1 := (shiftPiece_subset_Ioo f a₀ c d hac hcd hdf m hm).2
            have h2 := (shiftPiece_subset_Ioo f a₀ c d hac hcd hdf n hn).1
            exact False.elim (hxy.asymm
              (h1.trans ((zpow_le_zpow_of_le ha₀ (Int.add_one_le_iff.mpr hlt)).trans_lt h2)))
        · obtain ⟨n, hn⟩ := hx
          have hdy : (f ^ n) d ≤ y := by
            by_contra! hyd
            exact (mem_support_shiftPiece f c d hcd n y).not.mp (not_exists.mp hy n)
              ⟨((mem_support_shiftPiece f c d hcd n x).mp hn).1.trans hxy, hyd⟩
          rw [hto_not (not_exists.mp hy)]
          exact (hbound hn).2.trans_le hdy
        · obtain ⟨m, hm⟩ := hy
          have hxc : x ≤ (f ^ m) c := by
            by_contra! hcx
            exact (mem_support_shiftPiece f c d hcd m x).not.mp (not_exists.mp hx m)
              ⟨hcx, hxy.trans ((mem_support_shiftPiece f c d hcd m y).mp hm).2⟩
          rw [hto_not (not_exists.mp hx)]
          exact hxc.trans_lt (hbound hm).1
        · rw [hto_not (not_exists.mp hx), hto_not (not_exists.mp hy)]
          exact hxy }
  have hconj : ∀ n : ℤ, f * shiftPiece f c d hcd n * f⁻¹ = shiftPiece f c d hcd (n + 1) :=
    fun n ↦ by
      have h1 : f * (f ^ n) = f ^ (n + 1) := by rw [← zpow_one_add, add_comm]
      have h2 : (f ^ (n + 1))⁻¹ = (f ^ n)⁻¹ * f⁻¹ := by rw [← h1, mul_inv_rev]
      simp only [shiftPiece, h2, mul_assoc]
      rw [← mul_assoc f (f ^ n), h1]
  have hf_supp : ∀ (n : ℤ) (x : ℚ), f x ∈ P (n + 1) ↔ x ∈ P n := fun n x ↦ by
    rw [show P (n + 1) = support (f * shiftPiece f c d hcd n * f⁻¹) from
      congrArg support (hconj n).symm, support_conj, Set.mem_image]
    exact ⟨fun ⟨y, hy, hyfx⟩ ↦ f.injective hyfx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  refine ⟨u, ?_, ?_⟩
  · ext x
    change toFun (f x) = f (toFun x)
    by_cases hex : ∃ n, x ∈ P n
    · obtain ⟨n, hn⟩ := hex
      rw [hto_mem ((hf_supp n x).mpr hn), hto_mem hn]
      exact DFunLike.congr_fun
        (show shiftPiece f c d hcd (n + 1) * f = f * shiftPiece f c d hcd n
          by rw [← hconj n, inv_mul_cancel_right]) x
    · rw [hto_not (fun m hm ↦ hex ⟨m - 1, (hf_supp (m - 1) x).mp (by simpa using hm)⟩),
        hto_not (not_exists.mp hex)]
  · intro z
    rw [mem_support_iff]
    change toFun z ≠ z ↔ _
    refine ⟨fun hz ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
    · by_contra hnot
      exact hz (hto_not fun n ↦
        (mem_support_shiftPiece f c d hcd n z).not.mpr (not_exists.mp hnot n))
    · have hzn := (mem_support_shiftPiece f c d hcd n z).mpr hn
      rw [hto_mem hzn]
      exact (mem_support_iff _ _).mp hzn

private lemma not_lt_lt_of_doubleCentralizer (f h : ℚ ≃o ℚ)
    (hh_comm : ∀ u : ℚ ≃o ℚ, Commute u f → Commute u h)
    {a₀ : ℚ} (ha₀_lt : a₀ < h a₀) (hha₀_lt : h a₀ < f a₀) : False := by
  have hfh : Commute f h := hh_comm f rfl
  have hfh_apply : h (f a₀) = f (h a₀) := DFunLike.congr_fun hfh.symm.eq a₀
  set q : ℚ := h⁻¹ (f a₀)
  have hq_eq : h q = f a₀ := RelIso.apply_inv_self h (f a₀)
  have hq_lt : q < f a₀ := by
    rw [← h.lt_iff_lt, hq_eq]
    exact hfh_apply ▸ f.strictMono ha₀_lt
  obtain ⟨c, hmc, hcf⟩ := exists_between (max_lt hha₀_lt hq_lt)
  obtain ⟨d, hcd, hdf⟩ := exists_between hcf
  have hac : a₀ < c := ha₀_lt.trans ((le_max_left (h a₀) q).trans_lt hmc)
  have ha₀_f : a₀ < f a₀ := ha₀_lt.trans hha₀_lt
  obtain ⟨u, huf, husupp⟩ := exists_shiftBump f a₀ c d ha₀_f hac hcd hdf
  obtain ⟨z, hcz, hzd⟩ := exists_between hcd
  have hhz_supp : h z ∈ support u := by
    have hsupp_eq := support_conj u h
    rw [show h * u * h⁻¹ = u by rw [← (hh_comm u huf).eq, mul_inv_cancel_right]] at hsupp_eq
    exact hsupp_eq ▸ ⟨z, (husupp z).mpr ⟨0, by simpa using hcz, by simpa using hzd⟩, rfl⟩
  obtain ⟨n, hn1, hn2⟩ := (husupp (h z)).mp hhz_supp
  have hfa₀_hz : f a₀ < h z :=
    hq_eq.symm.trans_lt
      ((h.strictMono ((le_max_right (h a₀) q).trans_lt hmc)).trans (h.strictMono hcz))
  have hhz_fc : h z < f c :=
    ((h.strictMono (hzd.trans hdf)).trans_eq hfh_apply).trans
      (f.strictMono ((le_max_left (h a₀) q).trans_lt hmc))
  rcases lt_trichotomy n 1 with hn_lt | rfl | hn_gt
  · exact (hfa₀_hz.trans (hn2.trans
      ((((f ^ n).strictMono hdf).trans_eq (by rw [← RelIso.mul_apply, ← zpow_add_one])).trans_le
        ((zpow_le_zpow_of_le ha₀_f (show n + 1 ≤ (1 : ℤ) by omega)).trans_eq
          (by rw [zpow_one]))))).false
  · simp only [zpow_one] at hn1
    exact (hn1.trans hhz_fc).false
  · exact ((hhz_fc.trans (f.strictMono hcf)).trans
      (((show f (f a₀) = (f ^ (2 : ℤ)) a₀ by simp [sq, RelIso.mul_apply]).trans_le
        (zpow_le_zpow_of_le ha₀_f (show (2 : ℤ) ≤ n by omega))).trans_lt
          ((f ^ n).strictMono hac) |>.trans hn1)).false

private lemma zpow_apply_eq_of_fix {α : Type*} [Preorder α] {f : α ≃o α} {y : α}
    (hy : f y = y) (m : ℤ) : (f ^ m) y = y := by
  have hnat : ∀ (g : α ≃o α), g y = y → ∀ k : ℕ, (g ^ k) y = y := fun g hg k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', RelIso.mul_apply, ih, hg]
  cases m with
  | ofNat k => simp [hnat f hy k]
  | negSucc k =>
    have hinv : f⁻¹ y = y := by conv_lhs => rw [← hy]; exact RelIso.inv_apply_self f y
    rw [zpow_negSucc, ← inv_pow]
    exact hnat f⁻¹ hinv (k + 1)

private lemma eq_one_of_commute_centralizer_of_le_lt (f h : ℚ ≃o ℚ)
    (hpos : ∀ a ∈ support f, a < f a) (X₀ : Orbital f) (hX₀ : orbitalParity f X₀ ≠ .zero)
    (hh_comm : ∀ u : ℚ ≃o ℚ, Commute u f → Commute u h) (hh_fix : ∀ y ∉ X₀, h y = y)
    {a₀ : ℚ} (ha₀ : a₀ ∈ X₀) (ha₀_le : a₀ ≤ h a₀) (ha₀_lt : h a₀ < f a₀) : h = 1 := by
  have ha₀_eq : h a₀ = a₀ := (lt_or_eq_of_le ha₀_le).elim
    (fun hlt ↦ False.elim (not_lt_lt_of_doubleCentralizer f h hh_comm hlt ha₀_lt)) Eq.symm
  by_contra hne
  obtain ⟨x₀, hx₀_ne⟩ : ∃ x₀ : ℚ, h x₀ ≠ x₀ := by
    by_contra! hall
    exact hne (RelIso.ext hall)
  have hx₀ : x₀ ∈ X₀ := by
    by_contra hnot
    exact hx₀_ne (hh_fix x₀ hnot)
  have ha₀_f : a₀ < f a₀ :=
    hpos a₀ ((mem_support_iff_parity_ne_zero f a₀).mpr (mem_orbital_iff.mp ha₀ ▸ hX₀))
  have hax₀_rel : orbitalRel f a₀ x₀ := by
    rw [mem_orbital_iff] at ha₀ hx₀
    exact orbitalRel_symm f (mem_mk_iff.mp (mem_orbital_iff.mpr (hx₀.trans ha₀.symm)))
  obtain ⟨m₀, hm1, hm2⟩ := exists_zpow_le_lt ha₀_f hax₀_rel
  have hfh : Commute f h := hh_comm f rfl
  have hfmh : Commute (f ^ m₀) h := hfh.zpow_left m₀
  have hx₀_eq : x₀ ≠ (f ^ m₀) a₀ := by
    rintro rfl
    exact hx₀_ne ((DFunLike.congr_fun hfmh.symm.eq a₀).trans (congrArg (f ^ m₀) ha₀_eq))
  set y₀ : ℚ := (f ^ (-m₀)) x₀
  have hy₀_fa₀ : y₀ < f a₀ :=
    ((f ^ (-m₀)).strictMono hm2).trans_eq (zpow_neg_apply_zpow_succ f m₀ a₀)
  have hfa₀_fy₀ : f a₀ < f y₀ := f.strictMono ((zpow_neg_apply_zpow_self f m₀ a₀).symm.trans_lt
    ((f ^ (-m₀)).strictMono (lt_of_le_of_ne hm1 hx₀_eq.symm)))
  have hy₀_ne : h y₀ ≠ y₀ := fun hyeq ↦ hx₀_ne <| by
    calc h x₀ = h ((f ^ m₀) y₀) := by rw [zpow_apply_zpow_neg_self]
      _ = (f ^ m₀) (h y₀) := DFunLike.congr_fun hfmh.symm.eq y₀
      _ = x₀ := by rw [hyeq, zpow_apply_zpow_neg_self]
  have hfa₀_eq : h (f a₀) = f a₀ := (DFunLike.congr_fun hfh.symm.eq a₀).trans (congrArg f ha₀_eq)
  rcases lt_trichotomy y₀ (h y₀) with hy_lt | hy_eq | hy_lt
  · exact not_lt_lt_of_doubleCentralizer f h hh_comm hy_lt
      (((h.strictMono hy₀_fa₀).trans_eq hfa₀_eq).trans hfa₀_fy₀)
  · exact hy₀_ne hy_eq.symm
  · exact not_lt_lt_of_doubleCentralizer f h⁻¹ (fun u hu ↦ (hh_comm u hu).inv_right)
      (by simpa using h⁻¹.strictMono hy_lt)
      (((h⁻¹.strictMono hy₀_fa₀).trans_eq (by
        simpa using (congrArg (fun z ↦ h⁻¹ z) hfa₀_eq).symm)).trans hfa₀_fy₀)

private lemma eq_of_image_Ioo_eq (k : ℚ ≃o ℚ) {a b : ℚ} (hab : a < b)
    (hk : k '' {q : ℚ | a < q ∧ q < b} = {q : ℚ | a < q ∧ q < b}) : k a = a ∧ k b = b := by
  refine ⟨?_, ?_⟩
  · rcases lt_trichotomy (k a) a with hka | hka | hka
    · obtain ⟨z, hz1, hz2⟩ :=
        exists_between (lt_min hab (by simpa using k⁻¹.strictMono hka : a < k⁻¹ a))
      have hkzu : k z ∈ {q : ℚ | a < q ∧ q < b} :=
        hk ▸ ⟨z, ⟨hz1, hz2.trans_le (min_le_left _ _)⟩, rfl⟩
      exact False.elim ((by simpa using k⁻¹.strictMono hkzu.1 : k⁻¹ a < z).asymm
        (hz2.trans_le (min_le_right _ _)))
    · exact hka
    · obtain ⟨z, hz1, hz2⟩ := exists_between (lt_min hab hka)
      obtain ⟨w, hwu, rfl⟩ := show z ∈ k '' {q : ℚ | a < q ∧ q < b} from
        hk.symm ▸ ⟨hz1, hz2.trans_le (min_le_left _ _)⟩
      exact False.elim ((k.strictMono hwu.1).asymm (hz2.trans_le (min_le_right _ _)))
  · rcases lt_trichotomy b (k b) with hkb | hkb | hkb
    · obtain ⟨z, hz1, hz2⟩ :=
        exists_between (max_lt hab (by simpa using k⁻¹.strictMono hkb : k⁻¹ b < b))
      have hkzu : k z ∈ {q : ℚ | a < q ∧ q < b} :=
        hk ▸ ⟨z, ⟨(le_max_left _ _).trans_lt hz1, hz2⟩, rfl⟩
      exact False.elim ((by simpa using k⁻¹.strictMono hkzu.2 : z < k⁻¹ b).asymm
        ((le_max_right _ _).trans_lt hz1))
    · exact hkb.symm
    · obtain ⟨z, hz1, hz2⟩ := exists_between (max_lt hab hkb)
      obtain ⟨w, hwu, rfl⟩ := show z ∈ k '' {q : ℚ | a < q ∧ q < b} from
        hk.symm ▸ ⟨(le_max_left _ _).trans_lt hz1, hz2⟩
      exact False.elim ((k.strictMono hwu.2).asymm ((le_max_right _ _).trans_lt hz1))

private lemma fix_outside_of_commute_centralizer (f k : ℚ ≃o ℚ) (X₀ : Orbital f)
    (hX₀_supp : ∀ x : ℚ, x ∈ X₀ ↔ x ∈ support f)
    (hk : ∀ u : ℚ ≃o ℚ, Commute u f → Commute u k) {y : ℚ} (hy : y ∉ X₀) : k y = y := by
  have hIoo_fix : ∀ {a b : ℚ}, a < b →
      (∀ z : ℚ, a < z → z < b → z ∉ support f) → k a = a ∧ k b = b := fun {a b} hab hdisj ↦ by
    set u := ratBumpIoo (a : ℝ) (b : ℝ) (Rat.cast_lt.mpr hab)
    have hsu : support u = {q : ℚ | a < q ∧ q < b} := by
      ext q
      rw [support_ratBumpIoo]
      simp only [Set.mem_ofPred_eq]
      norm_cast
    exact eq_of_image_Ioo_eq k hab (by
      rw [← hsu, ← support_conj u k, ← (hk u (disjoint_support_commute (Set.disjoint_left.mpr
        fun z hzu hzf ↦ hdisj z (hsu ▸ hzu).1 (hsu ▸ hzu).2 hzf))).eq, mul_inv_cancel_right])
  by_cases hlt : ∀ x ∈ X₀, y < x
  · exact (hIoo_fix (sub_one_lt y) fun z _ hzy hzf ↦ (hlt z ((hX₀_supp z).mpr hzf)).asymm hzy).2
  · push Not at hlt
    obtain ⟨x₁, hx₁, hx₁y⟩ := hlt
    have hx₁_lt : x₁ < y := lt_of_le_of_ne hx₁y (fun h ↦ hy (h ▸ hx₁))
    exact (hIoo_fix (lt_add_one y) fun z hyz _ hzf ↦
      hy ((ordConnected_orbital f X₀).out hx₁ ((hX₀_supp z).mpr hzf) ⟨hx₁_lt.le, hyz.le⟩)).1

private lemma mem_zpowers_of_isBump_pos (f k : ℚ ≃o ℚ) (hf : IsBump f)
    (hpos : ∀ a ∈ support f, a < f a)
    (hk : ∀ u : ℚ ≃o ℚ, Commute u f → Commute u k) : k ∈ Subgroup.zpowers f := by
  obtain ⟨⟨⟨X₀, hX₀⟩⟩, hsub⟩ := (isBump_def f).mp hf
  have hX₀_supp : ∀ x : ℚ, x ∈ X₀ ↔ x ∈ support f := fun x ↦ by
    rw [mem_support_iff_parity_ne_zero]
    exact ⟨fun hx ↦ mem_orbital_iff.mp hx ▸ hX₀,
      fun hx ↦ congrArg Subtype.val (hsub.elim ⟨⟦x⟧, hx⟩ ⟨X₀, hX₀⟩)⟩
  obtain ⟨a₀, rfl⟩ := Quotient.exists_rep X₀
  have ha₀ : a₀ ∈ (⟦a₀⟧ : Orbital f) := rfl
  have hfix_k : ∀ y ∉ (⟦a₀⟧ : Orbital f), k y = y :=
    fun y hy ↦ fix_outside_of_commute_centralizer f k ⟦a₀⟧ hX₀_supp hk hy
  have hka₀ : k a₀ ∈ (⟦a₀⟧ : Orbital f) := by
    by_contra hnot
    exact hnot ((k.injective (hfix_k (k a₀) hnot)).symm ▸ ha₀)
  obtain ⟨n₀, hn1, hn2⟩ := exists_zpow_le_lt (hpos a₀ ((hX₀_supp a₀).mp ha₀))
    (orbitalRel_symm f (mem_mk_iff.mp hka₀))
  have hh1 : f ^ (-n₀) * k = 1 := eq_one_of_commute_centralizer_of_le_lt f (f ^ (-n₀) * k) hpos
    ⟦a₀⟧ hX₀ (fun u hu ↦ (hu.zpow_right (-n₀)).mul_right (hk u hu))
    (fun y hy ↦ by
      change (f ^ (-n₀)) (k y) = y
      rw [hfix_k y hy,
        zpow_apply_eq_of_fix (not_ne_iff.mp ((mem_support_iff f y).not.mp
          ((hX₀_supp y).not.mp hy))) (-n₀)])
    ha₀ ((zpow_neg_apply_zpow_self f n₀ a₀).symm.trans_le ((f ^ (-n₀)).monotone hn1))
    (((f ^ (-n₀)).strictMono hn2).trans_eq (zpow_neg_apply_zpow_succ f n₀ a₀))
  exact ⟨n₀, by simpa [mul_assoc] using (congrArg (f ^ n₀ * ·) hh1).symm⟩

/-- **Double Centralizer of a Single Bump**: for any single-bump order automorphism
`f : ℚ ≃o ℚ` (`IsBump f`), an order automorphism `k : ℚ ≃o ℚ` commutes with every
`u : ℚ ≃o ℚ` commuting with `f` if and only if `k` lies in the cyclic subgroup generated by
`f`. -/
theorem mem_doubleCentralizer_iff_mem_zpowers_of_isBump {f : ℚ ≃o ℚ} (hf : IsBump f)
    (k : ℚ ≃o ℚ) :
    (∀ u : ℚ ≃o ℚ, Commute u f → Commute u k) ↔ k ∈ Subgroup.zpowers f := by
  refine ⟨fun hk ↦ ?_, ?_⟩
  · rcases hf.posPart_or_negPart with hpos | hneg
    · exact mem_zpowers_of_isBump_pos f k hf
        (fun a ha ↦ (mem_support_posPart_iff f a).mp (hpos ▸ ha)) hk
    · have hpos_inv : ∀ a ∈ support f⁻¹, a < f⁻¹ a := fun a ha ↦ by
        rw [support_inv, hneg, mem_support_negPart_iff] at ha
        simpa using f⁻¹.strictMono ha
      obtain ⟨n, hn⟩ := mem_zpowers_of_isBump_pos f⁻¹ k hf.inv hpos_inv
        (fun u hu ↦ hk u (by simpa using hu.inv_right))
      exact ⟨-n, by simpa using hn⟩
  · rintro ⟨n, rfl⟩ u hu
    exact hu.zpow_right n

end DoubleCentralizer

/-! ### Conjugacy and non-conjugacy witnesses on `Aut(ℚ, <)` -/

section Witnesses

/-- Any two strictly positive rational translations `ratAdd c₁` and `ratAdd c₂` (`0 < c₁`, `0 < c₂`)
are conjugate in `ℚ ≃o ℚ` via Glass's conjugacy theorem. -/
theorem isConj_ratAdd_pos {c₁ c₂ : ℚ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    IsConj (ratAdd c₁) (ratAdd c₂) := by
  rw [isConj_iff_nontrivialOrbitalPattern_of_isCoterminal
    (isCoterminal_ratAdd hc₁.ne') (isCoterminal_ratAdd hc₂.ne')]
  have hpar₁ : orbitalParity (ratAdd c₁) ⟦(0 : ℚ)⟧ = .pos := by
    rw [orbitalParity_mk]
    simp [hc₁]
  have hpar₂ : orbitalParity (ratAdd c₂) ⟦(0 : ℚ)⟧ = .pos := by
    rw [orbitalParity_mk]
    simp [hc₂]
  have hsub₁ : Subsingleton (NontrivialOrbital (ratAdd c₁)) :=
    ((isBump_def _).mp (isBump_ratAdd hc₁.ne')).2
  have hsub₂ : Subsingleton (NontrivialOrbital (ratAdd c₂)) :=
    ((isBump_def _).mp (isBump_ratAdd hc₂.ne')).2
  let x₁ : NontrivialOrbital (ratAdd c₁) := ⟨⟦0⟧, by simp [hpar₁]⟩
  let x₂ : NontrivialOrbital (ratAdd c₂) := ⟨⟦0⟧, by simp [hpar₂]⟩
  refine ⟨{ toFun := fun _ ↦ x₂
            invFun := fun _ ↦ x₁
            left_inv := fun X ↦ hsub₁.elim _ X
            right_inv := fun Y ↦ hsub₂.elim _ Y
            map_rel_iff' := fun {X₁ X₂} ↦ by
              rw [hsub₁.elim X₁ x₁, hsub₁.elim X₂ x₁]
              simp }, fun X ↦ ?_⟩
  rw [hsub₁.elim X x₁]
  exact hpar₂.trans hpar₁.symm

/-- The translations `q ↦ q + 1` and `q ↦ q + 2` are conjugate in `ℚ ≃o ℚ`. -/
theorem isConj_ratAdd_one_two : IsConj (ratAdd 1) (ratAdd 2) :=
  isConj_ratAdd_pos zero_lt_one zero_lt_two

/-- `ratAdd 1` and its inverse `(ratAdd 1)⁻¹` have opposite orbital parities and are therefore
not conjugate in `ℚ ≃o ℚ`. -/
theorem not_isConj_ratAdd_one_inv : ¬ IsConj (ratAdd 1) (ratAdd 1)⁻¹ := by
  rw [isConj_iff_orbitalPattern]
  rintro ⟨e, he⟩
  have hpos : orbitalParity (ratAdd 1) ⟦(0 : ℚ)⟧ = .pos := by
    rw [orbitalParity_mk]
    simp
  obtain ⟨q, hq⟩ := Quotient.exists_rep (e ⟦0⟧)
  have hneg : orbitalParity (ratAdd 1)⁻¹ (e ⟦0⟧) = .neg := by
    rw [← hq, orbitalParity_mk]
    have hlt : (ratAdd 1)⁻¹ q < q := by
      change (ratAdd 1).symm q < q
      simp
    simp [hlt, hlt.not_gt]
  have heq := (he ⟦0⟧).symm.trans hneg
  rw [hpos] at heq
  exact OrbitalParity.noConfusion heq

/-- A bounded-interval bump `ratBumpIoo a b hab` fixes rationals outside `(a, b)`, hence is never
conjugate in `ℚ ≃o ℚ` to the coterminal translation `ratAdd 1`. -/
theorem not_isConj_ratAdd_one_ratBumpIoo {a b : ℝ} (hab : a < b) :
    ¬ IsConj (ratAdd 1) (ratBumpIoo a b hab) := by
  rw [isConj_iff_orbitalPattern]
  rintro ⟨e, he⟩
  obtain ⟨q, hq⟩ := exists_rat_lt a
  have hfix : ratBumpIoo a b hab q = q :=
    ratBumpIoo_apply_of_notMem hab (fun h ↦ hq.asymm h.1)
  have hzero : orbitalParity (ratBumpIoo a b hab) ⟦q⟧ = .zero :=
    orbitalParity_eq_zero_iff_exists.mpr ⟨q, rfl, hfix⟩
  obtain ⟨r, hr⟩ := Quotient.exists_rep (e.symm ⟦q⟧)
  have hpos : orbitalParity (ratAdd 1) (e.symm ⟦q⟧) = .pos := by
    rw [← hr, orbitalParity_mk]
    simp
  have heq := he (e.symm ⟦q⟧)
  rw [_root_.OrderIso.apply_symm_apply, hzero, hpos] at heq
  exact OrbitalParity.noConfusion heq

end Witnesses

end PaperLib.OrderIso
