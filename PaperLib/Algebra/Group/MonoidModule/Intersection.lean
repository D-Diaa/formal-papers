module

public import PaperLib.Algebra.Group.MonoidModule.Basic
public import Mathlib.GroupTheory.Finiteness

import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Pi
import Mathlib.RingTheory.Finiteness.Cardinality
import TauCeti.Algebra.Group.Submonoid.Finiteness

/-!
# Finite Generation of Intersections of Submonoids and Monoid Submodules

This module proves finite-generation stability under binary and finite intersections for
submonoids of cancellative commutative monoids and for finitely generated monoid submodules
(`SubMulAction` / `SubAddAction`) of free monoid modules (`PaperLib.MulAction.IsFree` /
`PaperLib.AddAction.IsFree`), together with existential sharpness theorems demonstrating the
necessity of both cancellativity and freeness.

## Main results

- `PaperLib.Submonoid.fg_iff_exists_fin_mulMonoidHom`: characterization of finitely generated
  submonoids of a commutative monoid as ranges of homomorphisms from `Multiplicative (Fin n → ℕ)`.
- `PaperLib.Submonoid.FG.inf`, `PaperLib.AddSubmonoid.FG.inf`, `PaperLib.Submonoid.FG.biInf`,
  `PaperLib.AddSubmonoid.FG.biInf`, `PaperLib.Submonoid.FG.inf_biInf`,
  `PaperLib.AddSubmonoid.FG.inf_biInf`, `PaperLib.Submonoid.FG.iInf`,
  `PaperLib.AddSubmonoid.FG.iInf`: finite generation of binary and finite (nonempty or
  ambient-bounded) intersections of finitely generated submonoids in cancellative commutative
  monoids.
- `PaperLib.SubMulAction.FG.of_eq`, `PaperLib.SubAddAction.FG.of_eq`,
  `PaperLib.SubMulAction.FG.inf`, `PaperLib.SubAddAction.FG.inf`,
  `PaperLib.SubMulAction.FG.biInf`, `PaperLib.SubAddAction.FG.biInf`,
  `PaperLib.SubMulAction.FG.inf_biInf`, `PaperLib.SubAddAction.FG.inf_biInf`,
  `PaperLib.SubMulAction.FG.iInf`, `PaperLib.SubAddAction.FG.iInf`: finite generation of binary and
  finite intersections of finitely generated `SubMulAction`s (`SubAddAction`s) over finitely
  generated submonoids acting inside a free `M`-set, proved via Dickson's lemma.
- `PaperLib.AddSubmonoid.exists_not_isCancelAdd_not_fg_inf`,
  `PaperLib.SubAddAction.exists_not_isCancelAdd_not_fg_inf`: sharpness counterexamples showing
  that cancellativity cannot be dropped for submonoid or free-module intersections.
- `PaperLib.SubAddAction.exists_isCancelAdd_not_isFree_not_fg_inf`: sharpness counterexample
  showing that freeness of the action cannot be dropped even over a cancellative commutative monoid.

## References

- J. C. Rosales, P. A. García-Sánchez, *Finitely Generated Commutative Monoids*,
  Nova Science Publishers, 1999.
- S. Eilenberg, M.-P. Schützenberger, *Rational sets in commutative monoids*,
  Journal of Algebra, 1969, doi:10.1016/0021-8693(69)90070-2.
- P. A. Grillet, *Commutative Semigroups*, Kluwer Academic Publishers, 2001,
  doi:10.1007/978-1-4757-3389-1.
- M. Kilp, U. Knauer, A. V. Mikhalev, *Monoids, Acts and Categories*, De Gruyter, 2000,
  doi:10.1515/9783110812909.
-/

public section

namespace PaperLib

open Function

/-! ### Intersections of Finitely Generated Submonoids -/

namespace Submonoid

open _root_.Submonoid

/-- A submonoid of a commutative monoid is finitely generated if and only if it is the range
of a monoid homomorphism from `Multiplicative (Fin n → ℕ)` for some `n : ℕ`. -/
theorem fg_iff_exists_fin_mulMonoidHom {M : Type*} [CommMonoid M] {S : Submonoid M} :
    S.FG ↔ ∃ (n : ℕ) (f : Multiplicative (Fin n → ℕ) →* M), MonoidHom.mrange f = S := by
  rw [_root_.Submonoid.fg_iff_add_fg, _root_.AddSubmonoid.fg_iff_exists_fin_addMonoidHom]
  constructor
  · rintro ⟨n, f, hf⟩
    refine ⟨n, f.toMultiplicativeLeft, ?_⟩
    ext x
    have hfx := SetLike.ext_iff.mp hf (Additive.ofMul x)
    rw [MonoidHom.mem_mrange]
    change (∃ a : Multiplicative (Fin n → ℕ), Additive.toMul (f a.toAdd) = x) ↔
      Additive.ofMul x ∈ S.toAddSubmonoid
    rw [← hfx, AddMonoidHom.mem_mrange]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨Multiplicative.toAdd a, congrArg Additive.ofMul ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨Multiplicative.ofAdd a, congrArg Additive.toMul ha⟩
  · rintro ⟨n, f, hf⟩
    refine ⟨n, f.toAdditiveRight, ?_⟩
    ext x
    have hfx := SetLike.ext_iff.mp hf x.toMul
    rw [AddMonoidHom.mem_mrange]
    change (∃ a : Fin n → ℕ, Additive.ofMul (f (Multiplicative.ofAdd a)) = x) ↔ x.toMul ∈ S
    rw [← hfx, MonoidHom.mem_mrange]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨Multiplicative.ofAdd a, congrArg Additive.toMul ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨Multiplicative.toAdd a, congrArg Additive.ofMul ha⟩

end Submonoid

namespace AddSubmonoid

open _root_.AddSubmonoid

/-- The intersection of two finitely generated additive submonoids of a cancellative commutative
additive monoid is finitely generated. -/
theorem FG.inf {M : Type*} [AddCommMonoid M] [IsCancelAdd M]
    {N₁ N₂ : AddSubmonoid M} (h₁ : N₁.FG) (h₂ : N₂.FG) : (N₁ ⊓ N₂).FG := by
  let _ : AddMonoid.FG N₁ := (AddMonoid.fg_iff_addSubmonoid_fg N₁).mpr h₁
  have hmap : (N₂.comap N₁.subtype).map N₁.subtype = N₁ ⊓ N₂ := by
    ext x
    simp [and_comm]
  rw [← hmap]
  exact (h₂.comap N₁.subtype).map N₁.subtype

end AddSubmonoid

namespace Submonoid

open _root_.Submonoid

/-- The intersection of two finitely generated submonoids of a cancellative commutative monoid is
finitely generated. -/
@[to_additive existing AddSubmonoid.FG.inf]
theorem FG.inf {M : Type*} [CommMonoid M] [IsCancelMul M]
    {N₁ N₂ : Submonoid M} (h₁ : N₁.FG) (h₂ : N₂.FG) : (N₁ ⊓ N₂).FG := by
  rw [_root_.Submonoid.fg_iff_add_fg]
  exact PaperLib.AddSubmonoid.FG.inf
    (_root_.Submonoid.fg_iff_add_fg N₁ |>.mp h₁)
    (_root_.Submonoid.fg_iff_add_fg N₂ |>.mp h₂)

/-- A nonempty finite intersection of finitely generated submonoids of a cancellative commutative
monoid is finitely generated. -/
@[to_additive AddSubmonoid.FG.biInf
/-- A nonempty finite intersection of finitely generated additive submonoids of a cancellative
commutative additive monoid is finitely generated. -/]
theorem FG.biInf {M ι : Type*} [CommMonoid M] [IsCancelMul M]
    {s : Set ι} (hs : s.Finite) (hsne : s.Nonempty)
    {N : ι → Submonoid M} (hN : ∀ i ∈ s, (N i).FG) : (⨅ i ∈ s, N i).FG := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact (Set.not_nonempty_empty hsne).elim
  | @insert a s _ hs_fin ih =>
    rcases s.eq_empty_or_nonempty with rfl | hsne'
    · simpa using hN a (Set.mem_insert a ∅)
    · rw [iInf_insert]
      exact FG.inf (hN a (Set.mem_insert a s))
        (ih hsne' fun i hi ↦ hN i (Set.mem_insert_of_mem a hi))

/-- Intersecting a finitely generated submonoid `N₀` with an arbitrary (possibly empty) finite
indexed intersection of finitely generated submonoids in a cancellative commutative monoid yields
a finitely generated submonoid. -/
@[to_additive AddSubmonoid.FG.inf_biInf
/-- Intersecting a finitely generated additive submonoid `N₀` with an arbitrary (possibly empty)
finite indexed intersection of finitely generated additive submonoids in a cancellative commutative
additive monoid yields a finitely generated additive submonoid. -/]
theorem FG.inf_biInf {M ι : Type*} [CommMonoid M] [IsCancelMul M]
    {s : Set ι} (hs : s.Finite) {N₀ : Submonoid M} (hN₀ : N₀.FG)
    {N : ι → Submonoid M} (hN : ∀ i ∈ s, (N i).FG) : (N₀ ⊓ ⨅ i ∈ s, N i).FG := by
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · simpa using hN₀
  · exact FG.inf hN₀ (FG.biInf hs hsne hN)

/-- A nonempty finite indexed intersection of finitely generated submonoids of a cancellative
commutative monoid is finitely generated. -/
@[to_additive AddSubmonoid.FG.iInf
/-- A nonempty finite indexed intersection of finitely generated additive submonoids of a
cancellative commutative additive monoid is finitely generated. -/]
theorem FG.iInf {M ι : Type*} [CommMonoid M] [IsCancelMul M] [Finite ι] [Nonempty ι]
    {N : ι → Submonoid M} (hN : ∀ i, (N i).FG) : (⨅ i, N i).FG := by
  simpa using FG.biInf Set.finite_univ Set.univ_nonempty fun i _ ↦ hN i

end Submonoid

/-! ### Intersections of Finitely Generated Monoid Submodules -/

namespace SubMulAction

open _root_.SubMulAction

/-- Transport finite generation of a `SubMulAction` across a propositional equality of acting
submonoids and underlying carrier sets. -/
@[to_additive SubAddAction.FG.of_eq
/-- Transport finite generation of a `SubAddAction` across a propositional equality of acting
additive submonoids and underlying carrier sets. -/]
theorem FG.of_eq {M X : Type*} [Monoid M] [MulAction M X]
    {N₁ N₂ : Submonoid M} (hN : N₁ = N₂) {Y₁ : SubMulAction N₁ X} {Y₂ : SubMulAction N₂ X}
    (hY : (Y₁ : Set X) = (Y₂ : Set X)) (hfg : Y₁.FG) : Y₂.FG := by
  subst hN
  cases SetLike.coe_injective hY
  exact hfg

end SubMulAction

namespace SubAddAction

open _root_.SubAddAction

private lemma fg_inf_singleton {M X : Type*} [AddCommMonoid M] [IsCancelAdd M] [AddAction M X]
    (hfree : AddAction.IsFree M X) {N₁ N₂ : AddSubmonoid M} (hN₁ : N₁.FG) (hN₂ : N₂.FG)
    (s₁ s₂ : X) :
    let Y₁ : SubAddAction N₁ X := closure N₁ {s₁}
    let Y₂ : SubAddAction N₂ X := closure N₂ {s₂}
    (restrictLe (inf_le_left : N₁ ⊓ N₂ ≤ N₁) Y₁ ⊓
      restrictLe (inf_le_right : N₁ ⊓ N₂ ≤ N₂) Y₂).FG := by
  intro Y₁ Y₂
  obtain ⟨B, hsurj, hinj⟩ := (AddAction.isFree_iff M X).mp hfree
  obtain ⟨m₁, b₁, hb₁, hm₁⟩ := hsurj s₁
  obtain ⟨m₂, b₂, hb₂, hm₂⟩ := hsurj s₂
  let Z : SubAddAction ↥(N₁ ⊓ N₂) X :=
    restrictLe (inf_le_left : N₁ ⊓ N₂ ≤ N₁) Y₁ ⊓ restrictLe (inf_le_right : N₁ ⊓ N₂ ≤ N₂) Y₂
  by_cases hb : b₁ = b₂
  · subst hb
    obtain ⟨k₁, f₁, hf₁⟩ := _root_.AddSubmonoid.fg_iff_exists_fin_addMonoidHom.mp hN₁
    obtain ⟨k₂, f₂, hf₂⟩ := _root_.AddSubmonoid.fg_iff_exists_fin_addMonoidHom.mp hN₂
    let P : Set ((Fin k₁ → ℕ) × (Fin k₂ → ℕ)) := { u | f₁ u.1 + m₁ = f₂ u.2 + m₂ }
    let pt (u : (Fin k₁ → ℕ) × (Fin k₂ → ℕ)) : X := (f₁ u.1 + m₁) +ᵥ b₁
    let Pmin : Set ((Fin k₁ → ℕ) × (Fin k₂ → ℕ)) := { u | Minimal (· ∈ P) u }
    have hPmin_fin : Pmin.Finite :=
      WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain (· ∈ P))
    let S : Set X := pt '' Pmin
    refine ⟨S, hPmin_fin.image pt, le_antisymm ?_ ?_⟩
    · intro x hx
      simp only [mem_inf, mem_restrictLe, Y₁, Y₂, mem_closure_singleton] at hx
      rcases hx with ⟨⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩⟩
      have hn₁_mem : (n₁ : M) ∈ AddMonoidHom.mrange f₁ := hf₁ ▸ n₁.2
      have hn₂_mem : (n₂ : M) ∈ AddMonoidHom.mrange f₂ := hf₂ ▸ n₂.2
      obtain ⟨v₁, hv₁⟩ := hn₁_mem
      obtain ⟨v₂, hv₂⟩ := hn₂_mem
      have hx₁ : (f₁ v₁ + m₁) +ᵥ b₁ = x := by
        change (n₁ : M) +ᵥ s₁ = x at hn₁
        rw [← hv₁, ← hm₁, ← add_vadd] at hn₁
        exact hn₁
      have hx₂ : (f₂ v₂ + m₂) +ᵥ b₁ = x := by
        change (n₂ : M) +ᵥ s₂ = x at hn₂
        rw [← hv₂, ← hm₂, ← add_vadd] at hn₂
        exact hn₂
      have hvP : (v₁, v₂) ∈ P := (hinj _ _ b₁ hb₁ b₁ hb₁ (hx₁.trans hx₂.symm)).1
      obtain ⟨u, huv, huMin⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ P) (v₁, v₂) hvP
      let w : (Fin k₁ → ℕ) × (Fin k₂ → ℕ) := (v₁, v₂) - u
      have hw₁ : w.1 + u.1 = v₁ := funext fun i ↦ Nat.sub_add_cancel (huv.1 i)
      have hw₂ : w.2 + u.2 = v₂ := funext fun i ↦ Nat.sub_add_cancel (huv.2 i)
      have hdiff : f₁ w.1 + (f₁ u.1 + m₁) = f₂ w.2 + (f₁ u.1 + m₁) := by
        calc
          f₁ w.1 + (f₁ u.1 + m₁) = (f₁ w.1 + f₁ u.1) + m₁ := (add_assoc _ _ _).symm
          _ = f₁ (w.1 + u.1) + m₁ := by rw [← map_add]
          _ = f₁ v₁ + m₁ := by rw [hw₁]
          _ = f₂ v₂ + m₂ := hvP
          _ = f₂ (w.2 + u.2) + m₂ := by rw [hw₂]
          _ = (f₂ w.2 + f₂ u.2) + m₂ := by rw [map_add]
          _ = f₂ w.2 + (f₂ u.2 + m₂) := add_assoc _ _ _
          _ = f₂ w.2 + (f₁ u.1 + m₁) := by rw [huMin.prop]
      have hfw : f₁ w.1 = f₂ w.2 := add_right_cancel hdiff
      have hc₁ : f₁ w.1 ∈ N₁ := hf₁ ▸ AddMonoidHom.mem_mrange.mpr ⟨w.1, rfl⟩
      have hc₂ : f₁ w.1 ∈ N₂ := by
        rw [hfw]
        exact hf₂ ▸ AddMonoidHom.mem_mrange.mpr ⟨w.2, rfl⟩
      have hpt : (⟨f₁ w.1, hc₁, hc₂⟩ : ↥(N₁ ⊓ N₂)) +ᵥ pt u = x := by
        calc
          (⟨f₁ w.1, hc₁, hc₂⟩ : ↥(N₁ ⊓ N₂)) +ᵥ pt u
              = f₁ w.1 +ᵥ ((f₁ u.1 + m₁) +ᵥ b₁) := rfl
          _ = (f₁ w.1 + (f₁ u.1 + m₁)) +ᵥ b₁ := (add_vadd _ _ _).symm
          _ = (f₁ (w.1 + u.1) + m₁) +ᵥ b₁ := by rw [← add_assoc, ← map_add]
          _ = (f₁ v₁ + m₁) +ᵥ b₁ := by rw [hw₁]
          _ = x := hx₁
      rw [← hpt]
      exact vadd_mem _ _ (mem_closure_of_mem ⟨u, huMin, rfl⟩)
    · rw [closure_le]
      rintro _ ⟨u, hu, rfl⟩
      have huP : f₁ u.1 + m₁ = f₂ u.2 + m₂ := hu.prop
      have h1 : f₁ u.1 ∈ N₁ := hf₁ ▸ AddMonoidHom.mem_mrange.mpr ⟨u.1, rfl⟩
      have h2 : f₂ u.2 ∈ N₂ := hf₂ ▸ AddMonoidHom.mem_mrange.mpr ⟨u.2, rfl⟩
      refine ⟨?_, ?_⟩
      · change pt u ∈ Y₁
        rw [mem_closure_singleton]
        refine ⟨⟨f₁ u.1, h1⟩, ?_⟩
        change (f₁ u.1 : M) +ᵥ s₁ = pt u
        rw [← hm₁, ← add_vadd]
      · change pt u ∈ Y₂
        rw [mem_closure_singleton]
        refine ⟨⟨f₂ u.2, h2⟩, ?_⟩
        change (f₂ u.2 : M) +ᵥ s₂ = pt u
        rw [← hm₂, ← add_vadd, ← huP]
  · have hZbot : Z = ⊥ := by
      ext x
      dsimp only [Z]
      simp only [mem_inf, mem_restrictLe, Y₁, Y₂, mem_closure_singleton, mem_bot, iff_false,
        not_and]
      rintro ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
      change (n₁ : M) +ᵥ s₁ = x at hn₁
      change (n₂ : M) +ᵥ s₂ = x at hn₂
      rw [← hm₁, ← add_vadd] at hn₁
      rw [← hm₂, ← add_vadd] at hn₂
      exact hb (hinj (n₁ + m₁) (n₂ + m₂) b₁ hb₁ b₂ hb₂ (hn₁.trans hn₂.symm)).2
    change Z.FG
    rw [hZbot]
    exact FG.bot

/-- The intersection of two finitely generated `SubAddAction`s over finitely generated additive
submonoids inside a free additive monoid module over a cancellative commutative additive monoid
is finitely generated. -/
theorem FG.inf {M X : Type*} [AddCommMonoid M] [IsCancelAdd M] [AddAction M X]
    (hfree : AddAction.IsFree M X) {N₁ N₂ : AddSubmonoid M} (hN₁ : N₁.FG) (hN₂ : N₂.FG)
    {Y₁ : SubAddAction N₁ X} {Y₂ : SubAddAction N₂ X} (hY₁ : Y₁.FG) (hY₂ : Y₂.FG) :
    (restrictLe inf_le_left Y₁ ⊓ restrictLe inf_le_right Y₂).FG := by
  rcases hY₁ with ⟨S₁, hS₁, rfl⟩
  rcases hY₂ with ⟨S₂, hS₂, rfl⟩
  let C₁ : SubAddAction N₁ X := closure N₁ S₁
  let C₂ : SubAddAction N₂ X := closure N₂ S₂
  have hsup :
      restrictLe (inf_le_left : N₁ ⊓ N₂ ≤ N₁) C₁ ⊓
        restrictLe (inf_le_right : N₁ ⊓ N₂ ≤ N₂) C₂ =
        ⨆ p ∈ S₁ ×ˢ S₂,
          (restrictLe (inf_le_left : N₁ ⊓ N₂ ≤ N₁) (closure N₁ {p.1} : SubAddAction N₁ X) ⊓
            restrictLe (inf_le_right : N₁ ⊓ N₂ ≤ N₂) (closure N₂ {p.2} : SubAddAction N₂ X)) := by
    ext x
    simp only [C₁, C₂, mem_inf, mem_restrictLe, mem_closure_iff, mem_iSup, Set.mem_prod,
      exists_prop, Prod.exists, Set.mem_singleton_iff, exists_eq_left]
    constructor
    · rintro ⟨⟨n₁, s₁, hs₁, hn₁⟩, ⟨n₂, s₂, hs₂, hn₂⟩⟩
      exact ⟨s₁, s₂, ⟨hs₁, hs₂⟩, ⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩⟩
    · rintro ⟨s₁, s₂, ⟨hs₁, hs₂⟩, ⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩⟩
      exact ⟨⟨n₁, s₁, hs₁, hn₁⟩, ⟨n₂, s₂, hs₂, hn₂⟩⟩
  change (restrictLe (inf_le_left : N₁ ⊓ N₂ ≤ N₁) C₁ ⊓
    restrictLe (inf_le_right : N₁ ⊓ N₂ ≤ N₂) C₂).FG
  rw [hsup]
  exact FG.biSup (hS₁.prod hS₂) _ fun p _ ↦ fg_inf_singleton hfree hN₁ hN₂ p.1 p.2

end SubAddAction

namespace SubMulAction

open _root_.SubMulAction

private def toSubAddAction {M X : Type*} [Monoid M] [MulAction M X]
    {N : Submonoid M} (Y : SubMulAction N X) : SubAddAction N.toAddSubmonoid X where
  carrier := (Y : Set X)
  vadd_mem' n _ hx := Y.smul_mem ⟨n.1.toMul, n.2⟩ hx

private lemma toSubAddAction_closure {M X : Type*} [Monoid M] [MulAction M X]
    (N : Submonoid M) (s : Set X) :
    toSubAddAction (closure N s) = _root_.SubAddAction.closure N.toAddSubmonoid s := by
  ext x
  change x ∈ closure N s ↔ x ∈ _root_.SubAddAction.closure N.toAddSubmonoid s
  rw [mem_closure_iff, SubAddAction.mem_closure_iff]
  constructor
  · rintro ⟨⟨n, hn⟩, y, hy, rfl⟩
    exact ⟨⟨Additive.ofMul n, hn⟩, y, hy, rfl⟩
  · rintro ⟨⟨n, hn⟩, y, hy, rfl⟩
    exact ⟨⟨n.toMul, hn⟩, y, hy, rfl⟩

private lemma fg_toSubAddAction_iff {M X : Type*} [Monoid M] [MulAction M X]
    {N : Submonoid M} (Y : SubMulAction N X) :
    (toSubAddAction Y).FG ↔ Y.FG := by
  constructor
  · rintro ⟨s, hs, hY⟩
    refine ⟨s, hs, SetLike.coe_injective ?_⟩
    have hcoe := congrArg (fun Z : SubAddAction N.toAddSubmonoid X ↦ (Z : Set X)) hY
    simpa [toSubAddAction, ← toSubAddAction_closure] using hcoe
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, toSubAddAction_closure N s⟩

private lemma isFree_additive_of_isFree {M X : Type*} [Monoid M] [MulAction M X]
    (h : MulAction.IsFree M X) : AddAction.IsFree (Additive M) X := by
  obtain ⟨B, hsurj, hinj⟩ := (MulAction.isFree_iff M X).mp h
  refine (AddAction.isFree_iff (Additive M) X).mpr ⟨B, fun x ↦ ?_, ?_⟩
  · obtain ⟨m, b, hb, rfl⟩ := hsurj x
    exact ⟨Additive.ofMul m, b, hb, rfl⟩
  · intro m₁ m₂ b₁ hb₁ b₂ hb₂ heq
    obtain ⟨hm, hb⟩ := hinj m₁.toMul m₂.toMul b₁ hb₁ b₂ hb₂ heq
    exact ⟨congrArg Additive.ofMul hm, hb⟩

/-- The intersection of two finitely generated `SubMulAction`s over finitely generated submonoids
inside a free monoid module over a cancellative commutative monoid is finitely generated. -/
@[to_additive existing SubAddAction.FG.inf]
theorem FG.inf {M X : Type*} [CommMonoid M] [IsCancelMul M] [MulAction M X]
    (hfree : MulAction.IsFree M X) {N₁ N₂ : Submonoid M} (hN₁ : N₁.FG) (hN₂ : N₂.FG)
    {Y₁ : SubMulAction N₁ X} {Y₂ : SubMulAction N₂ X} (hY₁ : Y₁.FG) (hY₂ : Y₂.FG) :
    (restrictLe inf_le_left Y₁ ⊓ restrictLe inf_le_right Y₂).FG := by
  rw [← fg_toSubAddAction_iff]
  have hN₁' : N₁.toAddSubmonoid.FG := (_root_.Submonoid.fg_iff_add_fg N₁).mp hN₁
  have hN₂' : N₂.toAddSubmonoid.FG := (_root_.Submonoid.fg_iff_add_fg N₂).mp hN₂
  have hY₁' : (toSubAddAction Y₁).FG := (fg_toSubAddAction_iff Y₁).mpr hY₁
  have hY₂' : (toSubAddAction Y₂).FG := (fg_toSubAddAction_iff Y₂).mpr hY₂
  have heq :
      toSubAddAction (restrictLe inf_le_left Y₁ ⊓ restrictLe inf_le_right Y₂) =
        SubAddAction.restrictLe inf_le_left (toSubAddAction Y₁) ⊓
          SubAddAction.restrictLe inf_le_right (toSubAddAction Y₂) := by
    ext x
    rfl
  rw [heq]
  exact SubAddAction.FG.inf (isFree_additive_of_isFree hfree) hN₁' hN₂' hY₁' hY₂'

/-- A nonempty finite intersection of finitely generated `SubMulAction`s over finitely generated
submonoids inside a free monoid module over a cancellative commutative monoid is finitely
generated. -/
@[to_additive SubAddAction.FG.biInf
/-- A nonempty finite intersection of finitely generated `SubAddAction`s over finitely generated
additive submonoids inside a free additive monoid module over a cancellative commutative additive
monoid is finitely generated. -/]
theorem FG.biInf {M X ι : Type*} [CommMonoid M] [IsCancelMul M] [MulAction M X]
    (hfree : MulAction.IsFree M X) {s : Set ι} (hs : s.Finite) (hsne : s.Nonempty)
    {N : ι → Submonoid M} (hN : ∀ i ∈ s, (N i).FG)
    (Y : ∀ i, SubMulAction (N i) X) (hY : ∀ i ∈ s, (Y i).FG) :
    (⨅ (i : ι) (hi : i ∈ s), restrictLe (biInf_le N hi) (Y i)).FG := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact (Set.not_nonempty_empty hsne).elim
  | @insert a s _ hs_fin ih =>
    rcases s.eq_empty_or_nonempty with rfl | hsne'
    · have hN_eq : N a = ⨅ i ∈ insert a (∅ : Set ι), N i := by simp
      exact FG.of_eq hN_eq (by ext x; simp) (hY a (Set.mem_insert a ∅))
    · let Nt : Submonoid M := ⨅ i ∈ s, N i
      let Yt : SubMulAction Nt X := ⨅ (i : ι) (hi : i ∈ s), restrictLe (biInf_le N hi) (Y i)
      have hNt_fg : Nt.FG :=
        Submonoid.FG.biInf hs_fin hsne' (fun i hi ↦ hN i (Set.mem_insert_of_mem a hi))
      have hYt_fg : Yt.FG :=
        ih hsne' (fun i hi ↦ hN i (Set.mem_insert_of_mem a hi))
          (fun i hi ↦ hY i (Set.mem_insert_of_mem a hi))
      have hN_eq : N a ⊓ Nt = ⨅ i ∈ insert a s, N i := by
        rw [← iInf_insert]
      refine FG.of_eq hN_eq ?_
        (FG.inf hfree (hN a (Set.mem_insert a s)) hNt_fg
          (hY a (Set.mem_insert a s)) hYt_fg)
      ext x
      simp [Yt, mem_inf]

/-- Intersecting a finitely generated `SubMulAction` `Y₀` over `N₀` with an arbitrary (possibly
empty) finite indexed intersection of finitely generated `SubMulAction`s inside a free monoid module
over a cancellative commutative monoid yields a finitely generated `SubMulAction` over
`N₀ ⊓ ⨅ i ∈ s, N i`. -/
@[to_additive SubAddAction.FG.inf_biInf
/-- Intersecting a finitely generated `SubAddAction` `Y₀` over `N₀` with an arbitrary (possibly
empty) finite indexed intersection of finitely generated `SubAddAction`s inside a free additive
monoid module over a cancellative commutative additive monoid yields a finitely generated
`SubAddAction` over `N₀ ⊓ ⨅ i ∈ s, N i`. -/]
theorem FG.inf_biInf {M X ι : Type*} [CommMonoid M] [IsCancelMul M] [MulAction M X]
    (hfree : MulAction.IsFree M X) {s : Set ι} (hs : s.Finite)
    {N₀ : Submonoid M} (hN₀ : N₀.FG) (Y₀ : SubMulAction N₀ X) (hY₀ : Y₀.FG)
    {N : ι → Submonoid M} (hN : ∀ i ∈ s, (N i).FG)
    (Y : ∀ i, SubMulAction (N i) X) (hY : ∀ i ∈ s, (Y i).FG) :
    (restrictLe inf_le_left Y₀ ⊓
      ⨅ (i : ι) (hi : i ∈ s),
        restrictLe (inf_le_right.trans (biInf_le N hi)) (Y i)).FG := by
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · have hN_eq : N₀ = N₀ ⊓ ⨅ i ∈ (∅ : Set ι), N i := by simp
    refine FG.of_eq hN_eq ?_ hY₀
    ext x
    simp
  · let Ns : Submonoid M := ⨅ i ∈ s, N i
    let Ys : SubMulAction Ns X := ⨅ (i : ι) (hi : i ∈ s), restrictLe (biInf_le N hi) (Y i)
    have hNs_fg : Ns.FG := Submonoid.FG.biInf hs hsne hN
    have hYs_fg : Ys.FG := FG.biInf hfree hs hsne hN Y hY
    have hinf_fg : (restrictLe inf_le_left Y₀ ⊓ restrictLe inf_le_right Ys).FG :=
      FG.inf hfree hN₀ hNs_fg hY₀ hYs_fg
    refine FG.of_eq rfl ?_ hinf_fg
    ext x
    simp [Ys, mem_inf]

/-- A nonempty finite indexed intersection of finitely generated `SubMulAction`s over finitely
generated submonoids inside a free monoid module over a cancellative commutative monoid is
finitely generated. -/
@[to_additive SubAddAction.FG.iInf
/-- A nonempty finite indexed intersection of finitely generated `SubAddAction`s over finitely
generated additive submonoids inside a free additive monoid module over a cancellative commutative
additive monoid is finitely generated. -/]
theorem FG.iInf {M X ι : Type*} [CommMonoid M] [IsCancelMul M] [MulAction M X]
    (hfree : MulAction.IsFree M X) [Finite ι] [Nonempty ι]
    {N : ι → Submonoid M} (hN : ∀ i, (N i).FG)
    (Y : ∀ i, SubMulAction (N i) X) (hY : ∀ i, (Y i).FG) :
    (⨅ i, restrictLe (iInf_le N i) (Y i)).FG := by
  have hN_eq : (⨅ i ∈ (Set.univ : Set ι), N i) = ⨅ i, N i := by simp
  refine FG.of_eq hN_eq ?_
    (FG.biInf hfree Set.finite_univ Set.univ_nonempty (fun i _ ↦ hN i) Y (fun i _ ↦ hY i))
  ext x
  simp

end SubMulAction

/-! ### Concrete `[Nontrivial]` Witnesses and Sharpness Counterexamples -/

namespace AddSubmonoid

open _root_.AddSubmonoid

private theorem twoNat_inf_threeNat :
    closure ({2} : Set ℕ) ⊓ closure ({3} : Set ℕ) = closure ({6} : Set ℕ) := by
  ext x
  simp only [mem_inf, mem_closure_singleton, smul_eq_mul]
  constructor
  · rintro ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    have h2 : 2 ∣ b * 3 := ⟨a, by omega⟩
    have h2b : 2 ∣ b := Nat.Coprime.dvd_of_dvd_mul_right (by decide : Nat.Coprime 2 3) h2
    rcases h2b with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  · rintro ⟨k, rfl⟩
    exact ⟨⟨3 * k, by omega⟩, ⟨2 * k, by omega⟩⟩

private theorem fg_twoNat_inf_threeNat :
    (closure ({2} : Set ℕ) ⊓ closure ({3} : Set ℕ)).FG :=
  FG.inf
    ((_root_.AddSubmonoid.fg_iff _).mpr ⟨{2}, rfl, Set.finite_singleton 2⟩)
    ((_root_.AddSubmonoid.fg_iff _).mpr ⟨{3}, rfl, Set.finite_singleton 3⟩)

end AddSubmonoid

namespace SubAddAction

open _root_.SubAddAction

private def natProdIntLeftSubmonoid : AddSubmonoid (ℕ × ℤ) :=
  _root_.AddSubmonoid.closure {(2, (0 : ℤ)), (0, (1 : ℤ))}

private def natProdIntRightSubmonoid : AddSubmonoid (ℕ × ℤ) :=
  _root_.AddSubmonoid.closure {(3, (0 : ℤ)), (1, (1 : ℤ))}

private def natProdIntLeftModule : SubAddAction natProdIntLeftSubmonoid (ℕ × ℤ) :=
  closure natProdIntLeftSubmonoid {(0, (0 : ℤ)), (1, (0 : ℤ))}

private def natProdIntRightModule : SubAddAction natProdIntRightSubmonoid (ℕ × ℤ) :=
  closure natProdIntRightSubmonoid {(0, (0 : ℤ))}

private lemma mem_natProdIntLeftSubmonoid_iff {p : ℕ × ℤ} :
    p ∈ natProdIntLeftSubmonoid ↔ 2 ∣ p.1 ∧ 0 ≤ p.2 := by
  constructor
  · intro hp
    induction hp using _root_.AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl <;> omega
    | zero => exact ⟨dvd_zero 2, le_rfl⟩
    | add x y _ _ hx hy => exact ⟨dvd_add hx.1 hy.1, add_nonneg hx.2 hy.2⟩
  · rintro ⟨⟨a, ha⟩, hb⟩
    lift p.2 to ℕ using hb with b hb_eq
    have hdecomp : p = a • (2, (0 : ℤ)) + b • (0, (1 : ℤ)) := by
      ext <;> simp [ha, hb_eq, mul_comm]
    rw [hdecomp]
    exact add_mem
      (nsmul_mem (_root_.AddSubmonoid.subset_closure (Set.mem_insert _ _)) a)
      (nsmul_mem (_root_.AddSubmonoid.subset_closure (Set.mem_insert_of_mem _ rfl)) b)

private lemma mem_natProdIntRightSubmonoid_iff {p : ℕ × ℤ} :
    p ∈ natProdIntRightSubmonoid ↔ ∃ a b : ℕ, 3 * a + b = p.1 ∧ (b : ℤ) = p.2 := by
  constructor
  · intro hp
    induction hp using _root_.AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨1, 0, rfl, rfl⟩
      · exact ⟨0, 1, rfl, rfl⟩
    | zero => exact ⟨0, 0, rfl, rfl⟩
    | add x y _ _ hx hy =>
      rcases hx with ⟨a₁, b₁, hx₁, hx₂⟩
      rcases hy with ⟨a₂, b₂, hy₁, hy₂⟩
      refine ⟨a₁ + a₂, b₁ + b₂, ?_, ?_⟩
      · simp only [Prod.fst_add]; omega
      · simp only [Prod.snd_add, Nat.cast_add]; omega
  · rintro ⟨a, b, ha, hb⟩
    have hdecomp : p = a • (3, (0 : ℤ)) + b • (1, (1 : ℤ)) := by
      ext <;> simp [← ha, ← hb, mul_comm]
    rw [hdecomp]
    exact add_mem
      (nsmul_mem (_root_.AddSubmonoid.subset_closure (Set.mem_insert _ _)) a)
      (nsmul_mem (_root_.AddSubmonoid.subset_closure (Set.mem_insert_of_mem _ rfl)) b)

private theorem fg_natProdInt_inf :
    (restrictLe inf_le_left natProdIntLeftModule ⊓
      restrictLe inf_le_right natProdIntRightModule).FG ∧
    ((3, (0 : ℤ)) ∈ (restrictLe inf_le_left natProdIntLeftModule ⊓
      restrictLe inf_le_right natProdIntRightModule)) ∧
    ((3, (0 : ℤ)) ∉ natProdIntLeftSubmonoid ⊓ natProdIntRightSubmonoid) := by
  have hN₁ : natProdIntLeftSubmonoid.FG :=
    (_root_.AddSubmonoid.fg_iff _).mpr ⟨_, rfl, Set.toFinite _⟩
  have hN₂ : natProdIntRightSubmonoid.FG :=
    (_root_.AddSubmonoid.fg_iff _).mpr ⟨_, rfl, Set.toFinite _⟩
  have hY₁ : natProdIntLeftModule.FG :=
    ⟨{(0, (0 : ℤ)), (1, (0 : ℤ))}, Set.toFinite _, rfl⟩
  have hY₂ : natProdIntRightModule.FG :=
    ⟨{(0, (0 : ℤ))}, Set.finite_singleton _, rfl⟩
  have hfg : (restrictLe inf_le_left natProdIntLeftModule ⊓
      restrictLe inf_le_right natProdIntRightModule).FG :=
    FG.inf (AddAction.isFree_self (ℕ × ℤ)) hN₁ hN₂ hY₁ hY₂
  have h30_left : (3, (0 : ℤ)) ∈ natProdIntLeftModule := by
    rw [natProdIntLeftModule, mem_closure_iff]
    refine ⟨⟨(2, 0), mem_natProdIntLeftSubmonoid_iff.mpr ⟨dvd_rfl, le_rfl⟩⟩,
      (1, 0), Set.mem_insert_of_mem _ rfl, rfl⟩
  have h30_right : (3, (0 : ℤ)) ∈ natProdIntRightModule := by
    rw [natProdIntRightModule, mem_closure_iff]
    refine ⟨⟨(3, 0), mem_natProdIntRightSubmonoid_iff.mpr ⟨1, 0, rfl, rfl⟩⟩,
      (0, 0), rfl, rfl⟩
  have h30_not : (3, (0 : ℤ)) ∉ natProdIntLeftSubmonoid ⊓ natProdIntRightSubmonoid := by
    rintro ⟨hL, _⟩
    have h23 : 2 ∣ (3 : ℕ) := (mem_natProdIntLeftSubmonoid_iff.mp hL).1
    omega
  exact ⟨hfg, ⟨h30_left, h30_right⟩, h30_not⟩

end SubAddAction

namespace AddSubmonoid

open _root_.AddSubmonoid

private inductive NonCancelMonoid : Type
  | pure (a c : ℕ) : NonCancelMonoid
  | mixed (s k : ℕ) : NonCancelMonoid

namespace NonCancelMonoid

private def add : NonCancelMonoid → NonCancelMonoid → NonCancelMonoid
  | pure a₁ c₁, pure a₂ c₂ => pure (a₁ + a₂) (c₁ + c₂)
  | pure a c, mixed s k => mixed (a + c + s) k
  | mixed s k, pure a c => mixed (s + a + c) k
  | mixed s₁ k₁, mixed s₂ k₂ => mixed (s₁ + s₂) (k₁ + k₂ + 1)

private instance instZero : Zero NonCancelMonoid := ⟨pure 0 0⟩

private instance instAdd : Add NonCancelMonoid := ⟨add⟩

private lemma zero_def : (0 : NonCancelMonoid) = pure 0 0 := rfl

private lemma add_pure_pure (a₁ c₁ a₂ c₂ : ℕ) :
    pure a₁ c₁ + pure a₂ c₂ = pure (a₁ + a₂) (c₁ + c₂) := rfl

private lemma add_pure_mixed (a c s k : ℕ) :
    pure a c + mixed s k = mixed (a + c + s) k := rfl

private lemma add_mixed_pure (s k a c : ℕ) :
    mixed s k + pure a c = mixed (s + a + c) k := rfl

private lemma add_mixed_mixed (s₁ k₁ s₂ k₂ : ℕ) :
    mixed s₁ k₁ + mixed s₂ k₂ = mixed (s₁ + s₂) (k₁ + k₂ + 1) := rfl

private instance instAddCommMonoid : AddCommMonoid NonCancelMonoid where
  add_assoc x y z := by
    cases x <;> cases y <;> cases z <;>
      simp [add_pure_pure, add_pure_mixed, add_mixed_pure, add_mixed_mixed] <;> omega
  zero_add x := by
    cases x <;> simp [zero_def, add_pure_pure, add_pure_mixed]
  add_zero x := by
    cases x <;> simp [zero_def, add_pure_pure, add_mixed_pure]
  add_comm x y := by
    cases x <;> cases y <;>
      simp [add_pure_pure, add_pure_mixed, add_mixed_pure, add_mixed_mixed] <;> omega
  nsmul := nsmulRec

private instance instNontrivial : Nontrivial NonCancelMonoid :=
  ⟨⟨pure 1 0, pure 0 1, fun h ↦ by cases h⟩⟩

end NonCancelMonoid

open NonCancelMonoid

private theorem not_isCancelAdd_nonCancelMonoid : ¬ IsCancelAdd NonCancelMonoid := by
  intro h
  have heq : pure 1 0 + mixed 0 0 = pure 0 1 + mixed 0 0 := rfl
  have h10 : pure 1 0 = pure 0 1 := add_right_cancel heq
  cases h10

private def nonCancelLeftSubmonoid : AddSubmonoid NonCancelMonoid :=
  closure {pure 1 0, mixed 0 0}

private def nonCancelRightSubmonoid : AddSubmonoid NonCancelMonoid :=
  closure {pure 0 1, mixed 0 0}

private lemma pure_mem_nonCancelLeft_iff {a c : ℕ} :
    pure a c ∈ nonCancelLeftSubmonoid ↔ c = 0 := by
  constructor
  · intro hp
    have hgen : ∀ x ∈ nonCancelLeftSubmonoid, ∀ u v, x = pure u v → v = 0 := by
      intro x hx
      induction hx using _root_.AddSubmonoid.closure_induction with
      | mem x hx =>
        rintro u v h
        rcases hx with rfl | rfl
        · cases h; rfl
        · cases h
      | zero =>
        rintro u v h
        cases h; rfl
      | add x y hx_mem hy_mem ihx ihy =>
        cases x <;> cases y <;> rintro u v h <;> cases h
        exact Nat.add_eq_zero_iff.mpr ⟨ihx _ _ rfl, ihy _ _ rfl⟩
    exact hgen (pure a c) hp a c rfl
  · rintro rfl
    have ha : pure a 0 = a • pure 1 0 := by
      induction a with
      | zero => rfl
      | succ a ih =>
        rw [succ_nsmul, ← ih]
        simp [add_pure_pure]
    rw [ha]
    exact nsmul_mem (subset_closure (Set.mem_insert _ _)) a

private lemma pure_mem_nonCancelRight_iff {a c : ℕ} :
    pure a c ∈ nonCancelRightSubmonoid ↔ a = 0 := by
  constructor
  · intro hp
    have hgen : ∀ x ∈ nonCancelRightSubmonoid, ∀ u v, x = pure u v → u = 0 := by
      intro x hx
      induction hx using _root_.AddSubmonoid.closure_induction with
      | mem x hx =>
        rintro u v h
        rcases hx with rfl | rfl
        · cases h; rfl
        · cases h
      | zero =>
        rintro u v h
        cases h; rfl
      | add x y hx_mem hy_mem ihx ihy =>
        cases x <;> cases y <;> rintro u v h <;> cases h
        exact Nat.add_eq_zero_iff.mpr ⟨ihx _ _ rfl, ihy _ _ rfl⟩
    exact hgen (pure a c) hp a c rfl
  · rintro rfl
    have hc : pure 0 c = c • pure 0 1 := by
      induction c with
      | zero => rfl
      | succ c ih =>
        rw [succ_nsmul, ← ih]
        simp [add_pure_pure]
    rw [hc]
    exact nsmul_mem (subset_closure (Set.mem_insert (pure 0 1) _)) c

private lemma mixed_mem_nonCancelLeft (s k : ℕ) :
    mixed s k ∈ nonCancelLeftSubmonoid := by
  have hk : mixed 0 k ∈ nonCancelLeftSubmonoid := by
    induction k with
    | zero => exact subset_closure (Set.mem_insert_of_mem _ rfl)
    | succ k ih =>
      have heq : mixed 0 (k + 1) = mixed 0 k + mixed 0 0 := by simp [add_mixed_mixed]
      rw [heq]
      exact add_mem ih (subset_closure (Set.mem_insert_of_mem _ rfl))
  have hs : pure s 0 ∈ nonCancelLeftSubmonoid := pure_mem_nonCancelLeft_iff.mpr rfl
  have hsum : mixed s k = pure s 0 + mixed 0 k := by simp [add_pure_mixed]
  rw [hsum]
  exact add_mem hs hk

private lemma mixed_mem_nonCancelRight (s k : ℕ) :
    mixed s k ∈ nonCancelRightSubmonoid := by
  have hk : mixed 0 k ∈ nonCancelRightSubmonoid := by
    induction k with
    | zero => exact subset_closure (Set.mem_insert_of_mem _ rfl)
    | succ k ih =>
      have heq : mixed 0 (k + 1) = mixed 0 k + mixed 0 0 := by simp [add_mixed_mixed]
      rw [heq]
      exact add_mem ih (subset_closure (Set.mem_insert_of_mem _ rfl))
  have hs : pure 0 s ∈ nonCancelRightSubmonoid := pure_mem_nonCancelRight_iff.mpr rfl
  have hsum : mixed s k = pure 0 s + mixed 0 k := by simp [add_pure_mixed]
  rw [hsum]
  exact add_mem hs hk

private lemma nonCancel_inf_atom (S : Set NonCancelMonoid)
    (hS : S ⊆ (nonCancelLeftSubmonoid ⊓ nonCancelRightSubmonoid : AddSubmonoid NonCancelMonoid))
    {x : NonCancelMonoid} (hx : x ∈ closure S) :
    ∀ s : ℕ, x = mixed s 0 → mixed s 0 ∈ S := by
  induction hx using _root_.AddSubmonoid.closure_induction with
  | mem y hy =>
    intro s hs
    exact hs ▸ hy
  | zero =>
    intro s hs
    cases hs
  | add y z hy_mem hz_mem ihy ihz =>
    intro s hs
    by_cases hy0 : y = 0
    · rw [hy0, zero_add] at hs
      exact ihz s hs
    · by_cases hz0 : z = 0
      · rw [hz0, add_zero] at hs
        exact ihy s hs
      · have hy_inf : y ∈ nonCancelLeftSubmonoid ⊓ nonCancelRightSubmonoid :=
          closure_le.mpr hS hy_mem
        have hz_inf : z ∈ nonCancelLeftSubmonoid ⊓ nonCancelRightSubmonoid :=
          closure_le.mpr hS hz_mem
        cases y with
        | pure a₁ c₁ =>
          have hc₁ : c₁ = 0 := pure_mem_nonCancelLeft_iff.mp hy_inf.1
          have ha₁ : a₁ = 0 := pure_mem_nonCancelRight_iff.mp hy_inf.2
          exact (hy0 (by rw [ha₁, hc₁]; rfl)).elim
        | mixed s₁ k₁ =>
          cases z with
          | pure a₂ c₂ =>
            have hc₂ : c₂ = 0 := pure_mem_nonCancelLeft_iff.mp hz_inf.1
            have ha₂ : a₂ = 0 := pure_mem_nonCancelRight_iff.mp hz_inf.2
            exact (hz0 (by rw [ha₂, hc₂]; rfl)).elim
          | mixed s₂ k₂ =>
            simp only [add_mixed_mixed, mixed.injEq] at hs
            omega

private theorem not_fg_inf_nonCancelMonoid :
    nonCancelLeftSubmonoid.FG ∧ nonCancelRightSubmonoid.FG ∧
      ¬ (nonCancelLeftSubmonoid ⊓ nonCancelRightSubmonoid).FG := by
  refine ⟨(_root_.AddSubmonoid.fg_iff _).mpr ⟨_, rfl, Set.toFinite _⟩,
    (_root_.AddSubmonoid.fg_iff _).mpr ⟨_, rfl, Set.toFinite _⟩, fun hfg ↦ ?_⟩
  rcases _root_.AddSubmonoid.fg_iff _ |>.mp hfg with ⟨S, hS_eq, hS_fin⟩
  have hS_sub :
      S ⊆ (nonCancelLeftSubmonoid ⊓ nonCancelRightSubmonoid : AddSubmonoid NonCancelMonoid) := by
    rw [← hS_eq]
    exact subset_closure
  have hmem_S : ∀ s : ℕ, mixed s 0 ∈ S := by
    intro s
    have hmem : mixed s 0 ∈ closure S := by
      rw [hS_eq]
      exact ⟨mixed_mem_nonCancelLeft s 0, mixed_mem_nonCancelRight s 0⟩
    exact nonCancel_inf_atom S hS_sub hmem s rfl
  have hinj : Injective (fun s : ℕ ↦ (⟨mixed s 0, hmem_S s⟩ : S)) := by
    intro s₁ s₂ h
    cases congrArg Subtype.val h
    rfl
  have hfinNat : Finite ℕ :=
    let _ := hS_fin.to_subtype
    Finite.of_injective _ hinj
  exact not_finite ℕ

/-- Sharpness of `PaperLib.AddSubmonoid.FG.inf`: cancellativity cannot be dropped, as there
exists a nontrivial non-cancellative commutative additive monoid with two finitely generated
submonoids whose intersection is not finitely generated. -/
theorem exists_not_isCancelAdd_not_fg_inf :
    ∃ (M : Type) (_ : AddCommMonoid M) (_ : Nontrivial M) (N₁ N₂ : AddSubmonoid M),
      ¬ IsCancelAdd M ∧ N₁.FG ∧ N₂.FG ∧ ¬ (N₁ ⊓ N₂).FG :=
  ⟨NonCancelMonoid, inferInstance, inferInstance,
    nonCancelLeftSubmonoid, nonCancelRightSubmonoid,
    not_isCancelAdd_nonCancelMonoid, not_fg_inf_nonCancelMonoid⟩

end AddSubmonoid

namespace SubAddAction

open _root_.SubAddAction
open PaperLib.AddSubmonoid PaperLib.AddSubmonoid.NonCancelMonoid

private theorem not_fg_inf_nonCancelMonoid :
    let Y₁ : SubAddAction nonCancelLeftSubmonoid NonCancelMonoid :=
      closure nonCancelLeftSubmonoid {pure 1 0}
    let Y₂ : SubAddAction nonCancelRightSubmonoid NonCancelMonoid :=
      closure nonCancelRightSubmonoid {pure 0 1}
    Y₁.FG ∧ Y₂.FG ∧ ¬ (restrictLe inf_le_left Y₁ ⊓ restrictLe inf_le_right Y₂).FG := by
  intro Y₁ Y₂
  refine ⟨⟨{pure 1 0}, Set.finite_singleton _, rfl⟩, ⟨{pure 0 1}, Set.finite_singleton _, rfl⟩,
    fun hfg ↦ ?_⟩
  rcases hfg with ⟨S, hS_fin, hS_eq⟩
  have hY₁_mem : ∀ x ∈ Y₁, (∃ a : ℕ, x = pure (a + 1) 0) ∨ (∃ s k : ℕ, x = mixed (s + 1) k) := by
    intro x hx
    dsimp only [Y₁] at hx
    rw [mem_closure_singleton] at hx
    rcases hx with ⟨⟨n, hn⟩, rfl⟩
    cases n with
    | pure a c =>
      have hc : c = 0 := pure_mem_nonCancelLeft_iff.mp hn
      subst hc
      exact Or.inl ⟨a, by simp [add_pure_pure]⟩
    | mixed s k =>
      exact Or.inr ⟨s, k, by simp [add_mixed_pure, add_comm]⟩
  have hY₂_mem : ∀ x ∈ Y₂, (∃ c : ℕ, x = pure 0 (c + 1)) ∨ (∃ s k : ℕ, x = mixed (s + 1) k) := by
    intro x hx
    dsimp only [Y₂] at hx
    rw [mem_closure_singleton] at hx
    rcases hx with ⟨⟨n, hn⟩, rfl⟩
    cases n with
    | pure a c =>
      have ha : a = 0 := pure_mem_nonCancelRight_iff.mp hn
      subst ha
      exact Or.inl ⟨c, by simp [add_pure_pure]⟩
    | mixed s k =>
      exact Or.inr ⟨s, k, by simp [add_mixed_pure]⟩
  have hS_mixed : ∀ y ∈ S, ∃ s k : ℕ, y = mixed (s + 1) k := by
    intro y hy
    have hy' : y ∈ restrictLe inf_le_left Y₁ ⊓ restrictLe inf_le_right Y₂ := by
      rw [hS_eq]
      exact mem_closure_of_mem hy
    rcases hY₁_mem y hy'.1 with ⟨a, ha⟩ | hm₁
    · rcases hY₂_mem y hy'.2 with ⟨c, hc⟩ | ⟨s, k, hsk⟩
      · rw [ha] at hc; cases hc
      · rw [ha] at hsk; cases hsk
    · exact hm₁
  have hmem_S : ∀ s : ℕ, mixed (s + 1) 0 ∈ S := by
    intro s
    have hs₁ : mixed (s + 1) 0 ∈ Y₁ := by
      dsimp only [Y₁]
      rw [mem_closure_singleton]
      refine ⟨⟨mixed s 0, mixed_mem_nonCancelLeft s 0⟩, ?_⟩
      change mixed s 0 + pure 1 0 = mixed (s + 1) 0
      simp [add_mixed_pure]
    have hs₂ : mixed (s + 1) 0 ∈ Y₂ := by
      dsimp only [Y₂]
      rw [mem_closure_singleton]
      refine ⟨⟨mixed s 0, mixed_mem_nonCancelRight s 0⟩, ?_⟩
      change mixed s 0 + pure 0 1 = mixed (s + 1) 0
      simp [add_mixed_pure]
    have hs_mem : mixed (s + 1) 0 ∈
        closure (↥(nonCancelLeftSubmonoid ⊓ nonCancelRightSubmonoid)) S := by
      rw [← hS_eq]
      exact ⟨hs₁, hs₂⟩
    rw [mem_closure_iff] at hs_mem
    rcases hs_mem with ⟨⟨n, hn⟩, y, hy, heq⟩
    obtain ⟨s₂, k₂, hy_eq⟩ := hS_mixed y hy
    have hn_zero : n = 0 := by
      cases n with
      | pure a c =>
        have hc : c = 0 := pure_mem_nonCancelLeft_iff.mp hn.1
        have ha : a = 0 := pure_mem_nonCancelRight_iff.mp hn.2
        rw [ha, hc]; rfl
      | mixed s₁ k₁ =>
        exfalso
        change mixed s₁ k₁ + y = mixed (s + 1) 0 at heq
        rw [hy_eq, add_mixed_mixed] at heq
        cases heq
    change n + y = mixed (s + 1) 0 at heq
    rw [hn_zero, zero_add] at heq
    exact heq ▸ hy
  have hinj : Injective (fun s : ℕ ↦ (⟨mixed (s + 1) 0, hmem_S s⟩ : S)) := by
    intro s₁ s₂ h
    have hv := congrArg Subtype.val h
    cases hv
    rfl
  have hfinNat : Finite ℕ :=
    let _ := hS_fin.to_subtype
    Finite.of_injective _ hinj
  exact not_finite ℕ

/-- Sharpness of `PaperLib.SubAddAction.FG.inf` with respect to cancellativity: there exists a
nontrivial non-cancellative commutative additive monoid acting freely on itself with finitely
generated submonoids and submodules whose restricted intersection is not finitely generated. -/
theorem exists_not_isCancelAdd_not_fg_inf :
    ∃ (M : Type) (_ : AddCommMonoid M) (_ : Nontrivial M) (N₁ N₂ : AddSubmonoid M)
      (Y₁ : SubAddAction N₁ M) (Y₂ : SubAddAction N₂ M),
      ¬ IsCancelAdd M ∧ PaperLib.AddAction.IsFree M M ∧ N₁.FG ∧ N₂.FG ∧ Y₁.FG ∧ Y₂.FG ∧
      ¬ (restrictLe inf_le_left Y₁ ⊓ restrictLe inf_le_right Y₂).FG :=
  ⟨NonCancelMonoid, inferInstance, inferInstance,
    nonCancelLeftSubmonoid, nonCancelRightSubmonoid,
    closure nonCancelLeftSubmonoid {pure 1 0}, closure nonCancelRightSubmonoid {pure 0 1},
    not_isCancelAdd_nonCancelMonoid, PaperLib.AddAction.isFree_self NonCancelMonoid,
    AddSubmonoid.not_fg_inf_nonCancelMonoid.1, AddSubmonoid.not_fg_inf_nonCancelMonoid.2.1,
    not_fg_inf_nonCancelMonoid⟩

end SubAddAction

namespace AddAction

open _root_.AddAction

private structure SumActionNat : Type where
  val : ℕ

namespace SumActionNat

private instance instVAdd : VAdd (ℕ × ℕ) SumActionNat :=
  ⟨fun p x ↦ ⟨p.1 + p.2 + x.val⟩⟩

private lemma vadd_val (p : ℕ × ℕ) (x : SumActionNat) : (p +ᵥ x).val = p.1 + p.2 + x.val := rfl

private instance instAddAction : AddAction (ℕ × ℕ) SumActionNat where
  zero_vadd x := by
    cases x
    change SumActionNat.mk (0 + 0 + _) = _
    simp
  add_vadd p q x := by
    cases x
    change SumActionNat.mk ((p + q).1 + (p + q).2 + _) =
      SumActionNat.mk (p.1 + p.2 + (q.1 + q.2 + _))
    simp only [Prod.fst_add, Prod.snd_add, mk.injEq]
    omega

end SumActionNat

private theorem not_isFree_sumActionNat : ¬ IsFree (ℕ × ℕ) SumActionNat := by
  intro h
  obtain ⟨B, hsurj, hinj⟩ := (isFree_iff (ℕ × ℕ) SumActionNat).mp h
  obtain ⟨m, b, hb, _⟩ := hsurj ⟨0⟩
  have heq : (m + (1, 0)) +ᵥ b = (m + (0, 1)) +ᵥ b := by
    cases b
    change SumActionNat.mk ((m + (1, 0)).1 + (m + (1, 0)).2 + _) =
      SumActionNat.mk ((m + (0, 1)).1 + (m + (0, 1)).2 + _)
    simp only [Prod.fst_add, Prod.snd_add, SumActionNat.mk.injEq]
    omega
  have hm := (hinj (m + (1, 0)) (m + (0, 1)) b hb b hb heq).1
  have h10 : (1, 0) = (0, 1) := add_left_cancel hm
  cases h10

end AddAction

namespace SubAddAction

open _root_.SubAddAction
open PaperLib.AddAction

private theorem not_fg_inf_sumActionNat :
    let N₁ : AddSubmonoid (ℕ × ℕ) := _root_.AddSubmonoid.closure {(1, 0)}
    let N₂ : AddSubmonoid (ℕ × ℕ) := _root_.AddSubmonoid.closure {(0, 1)}
    let Y₁ : SubAddAction N₁ SumActionNat := closure N₁ {⟨0⟩}
    let Y₂ : SubAddAction N₂ SumActionNat := closure N₂ {⟨0⟩}
    N₁.FG ∧ N₂.FG ∧ Y₁.FG ∧ Y₂.FG ∧
      ¬ (restrictLe inf_le_left Y₁ ⊓ restrictLe inf_le_right Y₂).FG := by
  intro N₁ N₂ Y₁ Y₂
  refine ⟨(_root_.AddSubmonoid.fg_iff _).mpr ⟨_, rfl, Set.finite_singleton _⟩,
    (_root_.AddSubmonoid.fg_iff _).mpr ⟨_, rfl, Set.finite_singleton _⟩,
    ⟨{⟨0⟩}, Set.finite_singleton _, rfl⟩, ⟨{⟨0⟩}, Set.finite_singleton _, rfl⟩, fun hfg ↦ ?_⟩
  rcases hfg with ⟨S, hS_fin, hS_eq⟩
  have hN_inf : N₁ ⊓ N₂ = ⊥ := by
    ext ⟨a, b⟩
    simp only [N₁, N₂, _root_.AddSubmonoid.mem_inf, _root_.AddSubmonoid.mem_closure_singleton,
      smul_eq_mul, Prod.smul_mk, mul_one, mul_zero, _root_.AddSubmonoid.mem_bot, Prod.ext_iff,
      Prod.fst_zero, Prod.snd_zero]
    constructor
    · rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
      exact ⟨hk₂.1.symm, hk₁.2.symm⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  have hY₁_univ : ∀ x : SumActionNat, x ∈ Y₁ := by
    intro ⟨k⟩
    rw [mem_closure_singleton]
    refine ⟨⟨(k, 0), _root_.AddSubmonoid.mem_closure_singleton.mpr ⟨k, by simp⟩⟩, ?_⟩
    change SumActionNat.mk (k + 0 + 0) = ⟨k⟩
    simp
  have hY₂_univ : ∀ x : SumActionNat, x ∈ Y₂ := by
    intro ⟨k⟩
    rw [mem_closure_singleton]
    refine ⟨⟨(0, k), _root_.AddSubmonoid.mem_closure_singleton.mpr ⟨k, by simp⟩⟩, ?_⟩
    change SumActionNat.mk (0 + k + 0) = ⟨k⟩
    simp
  have hS_univ : ∀ x : SumActionNat, x ∈ S := by
    intro x
    have hx : x ∈ closure (↥(N₁ ⊓ N₂)) S := by
      rw [← hS_eq]
      exact ⟨hY₁_univ x, hY₂_univ x⟩
    rw [mem_closure_iff] at hx
    rcases hx with ⟨⟨n, hn⟩, y, hy, heq⟩
    have hn0 : n = 0 := _root_.AddSubmonoid.mem_bot.mp (hN_inf ▸ hn)
    have hxy : y = x := by
      simpa [hn0] using heq
    exact hxy ▸ hy
  have hinj : Injective (fun k : ℕ ↦ (⟨⟨k⟩, hS_univ ⟨k⟩⟩ : S)) := by
    intro k₁ k₂ h
    cases congrArg Subtype.val h
    rfl
  have hfinNat : Finite ℕ :=
    let _ := hS_fin.to_subtype
    Finite.of_injective _ hinj
  exact not_finite ℕ

/-- Sharpness of `PaperLib.SubAddAction.FG.inf` with respect to freeness: there exists a
cancellative commutative additive monoid with a nontrivial non-free action and finitely generated
submonoids and submodules whose restricted intersection is not finitely generated. -/
theorem exists_isCancelAdd_not_isFree_not_fg_inf :
    ∃ (M X : Type) (_ : AddCommMonoid M) (_ : IsCancelAdd M) (_ : AddAction M X)
      (_ : Nontrivial X) (N₁ N₂ : AddSubmonoid M)
      (Y₁ : SubAddAction N₁ X) (Y₂ : SubAddAction N₂ X),
      ¬ PaperLib.AddAction.IsFree M X ∧ N₁.FG ∧ N₂.FG ∧ Y₁.FG ∧ Y₂.FG ∧
      ¬ (restrictLe inf_le_left Y₁ ⊓ restrictLe inf_le_right Y₂).FG :=
  ⟨ℕ × ℕ, SumActionNat, inferInstance, inferInstance, inferInstance,
    ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ by cases h⟩⟩,
    _root_.AddSubmonoid.closure {(1, 0)}, _root_.AddSubmonoid.closure {(0, 1)},
    closure (_root_.AddSubmonoid.closure {(1, 0)}) {⟨0⟩},
    closure (_root_.AddSubmonoid.closure {(0, 1)}) {⟨0⟩},
    not_isFree_sumActionNat, not_fg_inf_sumActionNat⟩

end SubAddAction

end PaperLib
