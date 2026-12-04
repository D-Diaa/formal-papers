module

public import TauCeti.Algebra.Colimit.DirectLimit

import Mathlib.Order.Cofinal

/-!
# Cofinal Reindexing and Functorial Maps of Directed Colimits

This module develops cofinal reindexing, terminal-index collapse, and bundled functoriality for
the filtered disjoint-union colimit `DirectLimit` across sets, multiplicative monoids, modules,
semirings and rings, and algebras, all proved under standard Lean axioms:

1. Pullback of `DirectedSystem` along monotone maps (`PaperLib.DirectedSystem.comap`,
   `PaperLib.DirectedSystem.instComapFunLike`) and elementary range-cofinality lemmas
   (`PaperLib.isCofinal_range_iff`, `PaperLib.IsCofinal.nonempty_domain_of_range`,
   `PaperLib.IsCofinal.range_id`, `PaperLib.IsCofinal.range_comp`).
2. The canonical reindexing map `PaperLib.DirectLimit.reindex`, its identity and composition laws,
   its bijectivity under cofinality (`PaperLib.DirectLimit.reindex_injective`,
   `PaperLib.DirectLimit.reindex_surjective`, `PaperLib.DirectLimit.reindex_bijective`), and the
   resulting bijection `PaperLib.DirectLimit.cofinalEquiv`.
3. Algebraic cofinality equivalences (`PaperLib.DirectLimit.Monoid.cofinalMulEquiv`,
   `PaperLib.DirectLimit.Module.cofinalLinearEquiv`,
   `PaperLib.DirectLimit.Ring.cofinalRingEquiv`, `PaperLib.DirectLimit.Algebra.cofinalAlgEquiv`)
   and greatest-element collapse equivalences (`PaperLib.DirectLimit.Monoid.mulEquivOfIsTop`,
   `PaperLib.DirectLimit.Module.linearEquivOfIsTop`,
   `PaperLib.DirectLimit.Ring.ringEquivOfIsTop`, `PaperLib.DirectLimit.Algebra.algEquivOfIsTop`).
4. Bundled functorial maps (`map`) and stagewise isomorphism congruences (`congr`) on `DirectLimit`
   for monoids, modules, rings, and algebras, together with sharpness witnesses showing necessity of
   range cofinality and the active doubling cofinal ring equivalence over `ℕ`.

## Main declarations

* `PaperLib.isCofinal_range_iff`, `PaperLib.IsCofinal.nonempty_domain_of_range`,
  `PaperLib.IsCofinal.range_id`, `PaperLib.IsCofinal.range_comp`: range-cofinality
  characterizations, nonemptiness transfer, and identity and composition closure.
* `PaperLib.DirectedSystem.comap`, `PaperLib.DirectedSystem.instComapFunLike`: pullback of a
  directed system along a monotone map.
* `PaperLib.DirectLimit.reindex`, `PaperLib.DirectLimit.reindex_injective`,
  `PaperLib.DirectLimit.reindex_surjective`, `PaperLib.DirectLimit.reindex_bijective`,
  `PaperLib.DirectLimit.cofinalEquiv`, `PaperLib.DirectLimit.reindex_mul`,
  `PaperLib.DirectLimit.reindex_add`, `PaperLib.DirectLimit.equivOfIsTop_mul`,
  `PaperLib.DirectLimit.equivOfIsTop_add`: canonical reindexing map, cofinal bijection, and
  algebraic operation preservation.
* `PaperLib.DirectLimit.Monoid.cofinalMulEquiv`,
  `PaperLib.DirectLimit.Module.cofinalLinearEquiv`,
  `PaperLib.DirectLimit.Ring.cofinalRingEquiv`, `PaperLib.DirectLimit.Algebra.cofinalAlgEquiv`:
  algebraic cofinality isomorphisms.
* `PaperLib.DirectLimit.Monoid.mulEquivOfIsTop`,
  `PaperLib.DirectLimit.Module.linearEquivOfIsTop`,
  `PaperLib.DirectLimit.Ring.ringEquivOfIsTop`, `PaperLib.DirectLimit.Algebra.algEquivOfIsTop`:
  collapse of an algebraic directed colimit over a preorder with greatest element `m` to the stage
  `G m`.
* `PaperLib.DirectLimit.Monoid.map`, `PaperLib.DirectLimit.Monoid.congr`,
  `PaperLib.DirectLimit.Module.map`, `PaperLib.DirectLimit.Module.congr`,
  `PaperLib.DirectLimit.Ring.map`, `PaperLib.DirectLimit.Ring.congr`,
  `PaperLib.DirectLimit.Algebra.map`, `PaperLib.DirectLimit.Algebra.congr`: bundled functorial
  homomorphisms and congruence equivalences of directed colimits.
* `PaperLib.strictMono_mul_two_nat`, `PaperLib.isCofinal_range_mul_two_nat`,
  `PaperLib.DirectLimit.Ring.natMulTwoCofinalRingEquiv`,
  `PaperLib.DirectLimit.not_injective_reindex_int_zero_singleton`,
  `PaperLib.DirectLimit.not_surjective_reindex_int_zero_singleton`: active cofinal doubling ring
  isomorphism and sharpness witnesses for failure of injectivity and surjectivity without
  cofinality.

## References
* Saunders Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics,
  Springer, 1971, Section IX.3, `doi:10.1007/978-1-4612-9839-7`.
* Francis Borceux, *Handbook of Categorical Algebra*, Vol. 1, Cambridge University Press, 1994,
  Section 2.11, `doi:10.1017/cbo9780511525858`.
* Masaki Kashiwara and Pierre Schapira, *Categories and Sheaves*, Grundlehren der mathematischen
  Wissenschaften, Springer, 2005, `doi:10.1007/3-540-27950-4`.
-/

public section

namespace PaperLib

/-! ### Cofinal maps and pullback of directed systems -/

/-- A map `φ : κ → ι` into a type equipped with `≤` has cofinal range if and only if every element
of `ι` is bounded above by `φ k` for some `k : κ`. -/
theorem isCofinal_range_iff {ι κ : Type*} [LE ι] {φ : κ → ι} :
    IsCofinal (Set.range φ) ↔ ∀ i : ι, ∃ k : κ, i ≤ φ k := by simp [IsCofinal]

/-- If `ι` is nonempty and `φ : κ → ι` has cofinal range in `ι`, then `κ` is nonempty. -/
theorem IsCofinal.nonempty_domain_of_range {ι κ : Type*} [LE ι] [Nonempty ι] {φ : κ → ι}
    (hcof : IsCofinal (Set.range φ)) : Nonempty κ :=
  let ⟨i⟩ := ‹Nonempty ι›
  let ⟨_, ⟨k, _⟩, _⟩ := hcof i
  ⟨k⟩

/-- The identity map on any preorder has cofinal range. -/
theorem IsCofinal.range_id (ι : Type*) [Preorder ι] :
    IsCofinal (Set.range (id : ι → ι)) := by
  rw [Set.range_id]
  exact _root_.IsCofinal.univ

/-- If `φ : κ → ι` is monotone with cofinal range and `ψ : μ → κ` has cofinal range, then the
composite `φ ∘ ψ : μ → ι` has cofinal range. -/
theorem IsCofinal.range_comp {ι κ μ : Type*} [Preorder ι] [Preorder κ]
    {φ : κ → ι} {ψ : μ → κ} (hφ : Monotone φ)
    (hcof_φ : IsCofinal (Set.range φ)) (hcof_ψ : IsCofinal (Set.range ψ)) :
    IsCofinal (Set.range (φ ∘ ψ)) := by
  rw [Set.range_comp]
  exact hcof_ψ.image hφ hcof_φ

/-- Pulling back a directed system `(F, f)` over `ι` along a monotone map `φ : κ → ι` defines a
directed system over `κ`. -/
theorem DirectedSystem.comap {ι κ : Type*} [Preorder ι] [Preorder κ]
    {F : ι → Type*} {f : ∀ ⦃i j : ι⦄, i ≤ j → F i → F j} [DirectedSystem F f]
    {φ : κ → ι} (hφ : Monotone φ) :
    DirectedSystem (fun k ↦ F (φ k)) (fun ⦃k₁ k₂⦄ (h : k₁ ≤ k₂) ↦ f (hφ h)) where
  map_self _ x := _root_.DirectedSystem.map_self (f := f) x
  map_map _ _ _ hk₁₂ hk₂₃ x := _root_.DirectedSystem.map_map (f := f) (hφ hk₁₂) (hφ hk₂₃) x

namespace DirectedSystem

/-- `FunLike`-specialized instance pulling back a directed system `(F, f)` along a monotone map
`φ : κ → ι`. -/
scoped instance instComapFunLike {ι κ : Type*} [Preorder ι] [Preorder κ]
    {F : ι → Type*} {T : ι → ι → Sort*} {f : ∀ i j, i ≤ j → T i j}
    [∀ i j, FunLike (T i j) (F i) (F j)] [DirectedSystem F (f · · ·)]
    {φ : κ → ι} (hφ : Monotone φ) :
    DirectedSystem (fun k ↦ F (φ k)) (fun ⦃k₁ k₂⦄ (h : k₁ ≤ k₂) ↦ f (φ k₁) (φ k₂) (hφ h)) :=
  comap (f := (f · · ·)) hφ

end DirectedSystem

section
open scoped PaperLib.DirectedSystem

/-! ### Canonical reindexing and cofinal equivalence of directed colimits -/

namespace DirectLimit
open _root_.DirectLimit
section Reindex
variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
  {F : ι → Type*} {T : ι → ι → Sort*} (f : ∀ i j, i ≤ j → T i j)
  [∀ i j, FunLike (T i j) (F i) (F j)] [DirectedSystem F (f · · ·)]

/-- Canonical reindexing map from the directed colimit of the pullback system along a monotone map
`φ : κ → ι` to `DirectLimit F f`, sending `[k, x]` to `[φ k, x]`. -/
def reindex {κ : Type*} [Preorder κ] [IsDirectedOrder κ] {φ : κ → ι} (hφ : Monotone φ) :
    DirectLimit (fun k ↦ F (φ k)) (fun k₁ k₂ h ↦ f (φ k₁) (φ k₂) (hφ h)) → DirectLimit F f :=
  DirectLimit.lift (fun k₁ k₂ h ↦ f (φ k₁) (φ k₂) (hφ h))
    (fun k x ↦ ⟦⟨φ k, x⟩⟧) (fun k₁ k₂ h x ↦ eq_of_le ⟨φ k₁, x⟩ (φ k₂) (hφ h))

/-- Reindexing a directed colimit along the identity map gives the identity map. -/
@[simp] theorem reindex_id (hφ : Monotone (id : ι → ι)) :
    reindex f hφ = id := by
  funext z
  induction z using DirectLimit.induction with
  | _ i x => rfl

section WithMap
variable {κ : Type*} [Preorder κ] [IsDirectedOrder κ] {φ : κ → ι} (hφ : Monotone φ)

/-- Definitional expansion of `PaperLib.DirectLimit.reindex` via `DirectLimit.lift`. -/
theorem reindex_def :
    reindex f hφ = DirectLimit.lift (fun k₁ k₂ h ↦ f (φ k₁) (φ k₂) (hφ h))
      (fun k x ↦ ⟦⟨φ k, x⟩⟧) (fun k₁ k₂ h x ↦ eq_of_le ⟨φ k₁, x⟩ (φ k₂) (hφ h)) := by rfl

/-- Evaluating `PaperLib.DirectLimit.reindex` on a stage representative `⟦⟨k, x⟩⟧` sends it to
`⟦⟨φ k, x⟩⟧`. -/
@[simp, grind =] theorem reindex_mk (k : κ) (x : F (φ k)) :
    reindex f hφ ⟦⟨k, x⟩⟧ = ⟦⟨φ k, x⟩⟧ := by rfl

/-- Reindexing directed colimits is covariant with respect to composition of monotone maps. -/
theorem reindex_comp {μ : Type*} [Preorder μ] [IsDirectedOrder μ] {ψ : μ → κ} (hψ : Monotone ψ) :
    reindex f hφ ∘ reindex (fun k₁ k₂ h ↦ f (φ k₁) (φ k₂) (hφ h)) hψ =
      reindex f (show Monotone (fun m ↦ φ (ψ m)) from hφ.comp hψ) := by
  funext z
  induction z using DirectLimit.induction with
  | _ m x => rfl

/-- If `φ : κ → ι` is monotone with cofinal range, then `PaperLib.DirectLimit.reindex f hφ` is
surjective. -/
theorem reindex_surjective (hcof : IsCofinal (Set.range φ)) :
    Function.Surjective (reindex f hφ) := by
  intro z
  induction z using DirectLimit.induction with
  | _ i x =>
    obtain ⟨_, ⟨k, rfl⟩, hik⟩ := hcof i
    exact ⟨⟦⟨k, f i (φ k) hik x⟩⟧, by simp⟩

/-- If `φ : κ → ι` is monotone with cofinal range, then `PaperLib.DirectLimit.reindex f hφ` is
injective. -/
theorem reindex_injective (hcof : IsCofinal (Set.range φ)) :
    Function.Injective (reindex f hφ) := by
  intro u v huv
  induction u, v using DirectLimit.induction₂ with
  | _ k x y =>
    simp only [reindex_mk] at huv
    obtain ⟨i, h₁, h₂, heq⟩ := Quotient.eq.mp huv
    obtain ⟨_, ⟨k₀, rfl⟩, hik₀⟩ := hcof i
    obtain ⟨k', hkk', hk₀k'⟩ := exists_ge_ge k k₀
    have hik' : i ≤ φ k' := hik₀.trans (hφ hk₀k')
    refine Quotient.sound ⟨k', hkk', hkk', ?_⟩
    rw [← DirectedSystem.map_map' f h₁ hik', ← DirectedSystem.map_map' f h₂ hik', heq]

/-- If `φ : κ → ι` is monotone with cofinal range, then `PaperLib.DirectLimit.reindex f hφ` is
bijective. -/
theorem reindex_bijective (hcof : IsCofinal (Set.range φ)) :
    Function.Bijective (reindex f hφ) :=
  ⟨reindex_injective f hφ hcof, reindex_surjective f hφ hcof⟩

/-- Canonical bijection between the directed colimit of the pullback system along a monotone map
`φ : κ → ι` with cofinal range and `DirectLimit F f`. -/
noncomputable def cofinalEquiv (hcof : IsCofinal (Set.range φ)) :
    DirectLimit (fun k ↦ F (φ k)) (fun k₁ k₂ h ↦ f (φ k₁) (φ k₂) (hφ h)) ≃ DirectLimit F f :=
  Equiv.ofBijective (reindex f hφ) (reindex_bijective f hφ hcof)

/-- Definitional expansion of `PaperLib.DirectLimit.cofinalEquiv` via `Equiv.ofBijective`. -/
theorem cofinalEquiv_def (hcof : IsCofinal (Set.range φ)) :
    cofinalEquiv f hφ hcof = Equiv.ofBijective (reindex f hφ) (reindex_bijective f hφ hcof) := by
  rfl

/-- Evaluating `PaperLib.DirectLimit.cofinalEquiv` on a stage representative `⟦⟨k, x⟩⟧` sends it to
`⟦⟨φ k, x⟩⟧`. -/
@[simp, grind =] theorem cofinalEquiv_mk (hcof : IsCofinal (Set.range φ)) (k : κ) (x : F (φ k)) :
    cofinalEquiv f hφ hcof ⟦⟨k, x⟩⟧ = ⟦⟨φ k, x⟩⟧ := by rfl

/-- Evaluating `(PaperLib.DirectLimit.cofinalEquiv f hφ hcof).symm` on `⟦⟨φ k, x⟩⟧` recovers
`⟦⟨k, x⟩⟧`. -/
@[simp, grind =]
theorem cofinalEquiv_symm_mk_apply (hcof : IsCofinal (Set.range φ)) (k : κ) (x : F (φ k)) :
    (cofinalEquiv f hφ hcof).symm ⟦⟨φ k, x⟩⟧ = ⟦⟨k, x⟩⟧ :=
  (cofinalEquiv f hφ hcof).symm_apply_eq.mpr rfl

/-- Explicit formula for `(PaperLib.DirectLimit.cofinalEquiv f hφ hcof).symm` on an arbitrary stage
representative `⟦⟨i, x⟩⟧` given any `k : κ` satisfying `i ≤ φ k`. -/
theorem cofinalEquiv_symm_mk_of_le (hcof : IsCofinal (Set.range φ))
    {i : ι} {k : κ} (hik : i ≤ φ k) (x : F i) :
    (cofinalEquiv f hφ hcof).symm ⟦⟨i, x⟩⟧ = ⟦⟨k, f i (φ k) hik x⟩⟧ :=
  (cofinalEquiv f hφ hcof).symm_apply_eq.mpr (eq_of_le ⟨i, x⟩ (φ k) hik)
end WithMap
end Reindex

/-- `PaperLib.DirectLimit.reindex` commutes with stagewise multiplication. -/
@[to_additive /-- `PaperLib.DirectLimit.reindex` commutes with stagewise addition. -/]
theorem reindex_mul {ι κ : Type*} [Preorder ι] [Preorder κ]
    [IsDirectedOrder ι] [IsDirectedOrder κ] {G : ι → Type*} [∀ i, Mul (G i)]
    {T : ι → ι → Type*} (f : ∀ i j, i ≤ j → T i j) [∀ i j, FunLike (T i j) (G i) (G j)]
    [DirectedSystem G (f · · ·)] [∀ i j, MulHomClass (T i j) (G i) (G j)]
    {φ : κ → ι} (hφ : Monotone φ)
    (x y : DirectLimit (fun k ↦ G (φ k)) (fun k₁ k₂ h ↦ f (φ k₁) (φ k₂) (hφ h))) :
    reindex f hφ (x * y) = reindex f hφ x * reindex f hφ y := by
  induction x, y using DirectLimit.induction₂ with
  | _ k a b => rw [mul_def, reindex_mk, reindex_mk, reindex_mk, mul_def]

/-- `DirectLimit.equivOfIsTop` commutes with stagewise multiplication. -/
@[to_additive /-- `DirectLimit.equivOfIsTop` commutes with stagewise addition. -/]
theorem equivOfIsTop_mul {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    {G : ι → Type*} [∀ i, Mul (G i)] {T : ι → ι → Type*} (f : ∀ i j, i ≤ j → T i j)
    [∀ i j, FunLike (T i j) (G i) (G j)] [DirectedSystem G (f · · ·)]
    [∀ i j, MulHomClass (T i j) (G i) (G j)] (m : ι) (hm : IsTop m)
    (x y : DirectLimit G f) :
    equivOfIsTop f m hm (x * y) = equivOfIsTop f m hm x * equivOfIsTop f m hm y := by
  induction x, y using DirectLimit.induction₂ with
  | _ i a b => simp only [equivOfIsTop, Equiv.coe_fn_mk, mul_def, lift_def, map_mul]
end DirectLimit

/-! ### Multiplicative monoid colimits: cofinality, terminal index, and functoriality -/

namespace DirectLimit.Monoid
open _root_.DirectLimit hiding lift
open TauCeti.DirectLimit.Monoid
section Cofinal
variable {ι κ : Type*} [Preorder ι] [Preorder κ] [IsDirectedOrder ι] [IsDirectedOrder κ]
  {G : ι → Type*} [∀ i, MulOneClass (G i)]
  (f : ∀ i j, i ≤ j → G i →* G j) [DirectedSystem G (f · · ·)] {φ : κ → ι} (hφ : Monotone φ)

/-- Multiplicative isomorphism between the directed colimit of the pullback system along a monotone
map `φ : κ → ι` with cofinal range and `DirectLimit G f`. -/
noncomputable def cofinalMulEquiv (hcof : IsCofinal (Set.range φ)) :
    DirectLimit (fun k ↦ G (φ k)) (fun k₁ k₂ h ↦ f (φ k₁) (φ k₂) (hφ h)) ≃* DirectLimit G f where
  __ := cofinalEquiv f hφ hcof
  map_mul' := reindex_mul f hφ

/-- Underlying equivalence of `PaperLib.DirectLimit.Monoid.cofinalMulEquiv`. -/
theorem cofinalMulEquiv_def (hcof : IsCofinal (Set.range φ)) :
    (cofinalMulEquiv f hφ hcof).toEquiv = cofinalEquiv f hφ hcof := by rfl

/-- Evaluating `cofinalMulEquiv` on a stage representative `⟦⟨k, x⟩⟧` yields `⟦⟨φ k, x⟩⟧`. -/
@[simp, grind =] theorem cofinalMulEquiv_mk (hcof : IsCofinal (Set.range φ)) (k : κ) (x : G (φ k)) :
    cofinalMulEquiv f hφ hcof ⟦⟨k, x⟩⟧ = ⟦⟨φ k, x⟩⟧ := by rfl

/-- Evaluating `(cofinalMulEquiv f hφ hcof).symm` on `⟦⟨φ k, x⟩⟧` yields `⟦⟨k, x⟩⟧`. -/
@[simp, grind =]
theorem cofinalMulEquiv_symm_mk_apply (hcof : IsCofinal (Set.range φ)) (k : κ) (x : G (φ k)) :
    (cofinalMulEquiv f hφ hcof).symm ⟦⟨φ k, x⟩⟧ = ⟦⟨k, x⟩⟧ :=
  cofinalEquiv_symm_mk_apply f hφ hcof k x

variable [Nonempty ι] [Nonempty κ]

/-- Evaluating `cofinalMulEquiv` on a canonical stage element `of _ _ k x` yields
`of G f (φ k) x`. -/
@[grind =] theorem cofinalMulEquiv_of (hcof : IsCofinal (Set.range φ)) (k : κ) (x : G (φ k)) :
    cofinalMulEquiv f hφ hcof
      (of (fun k ↦ G (φ k)) (fun k₁ k₂ h ↦ f (φ k₁) (φ k₂) (hφ h)) k x) = of G f (φ k) x := by simp

/-- Evaluating `(cofinalMulEquiv f hφ hcof).symm` on `of G f (φ k) x` yields the pullback stage
element at `k`. -/
@[grind =] theorem cofinalMulEquiv_symm_of (hcof : IsCofinal (Set.range φ)) (k : κ) (x : G (φ k)) :
    (cofinalMulEquiv f hφ hcof).symm (of G f (φ k) x) =
      of (fun k ↦ G (φ k)) (fun k₁ k₂ h ↦ f (φ k₁) (φ k₂) (hφ h)) k x := by simp
end Cofinal

section IsTop
variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
  (G : ι → Type*) [∀ i, MulOneClass (G i)] {T : ι → ι → Type*}
  (f : ∀ i j, i ≤ j → T i j) [∀ i j, FunLike (T i j) (G i) (G j)]
  [DirectedSystem G (f · · ·)] [∀ i j, MonoidHomClass (T i j) (G i) (G j)]
  (m : ι) (hm : IsTop m)

/-- Multiplicative isomorphism between `DirectLimit G f` and `G m` when `m` is a greatest element of
the indexing preorder `ι`. -/
noncomputable def mulEquivOfIsTop : DirectLimit G f ≃* G m where
  __ := equivOfIsTop f m hm
  map_mul' := equivOfIsTop_mul f m hm

variable {G f m hm}

/-- Underlying equivalence of `PaperLib.DirectLimit.Monoid.mulEquivOfIsTop`. -/
theorem mulEquivOfIsTop_def : (mulEquivOfIsTop G f m hm).toEquiv = equivOfIsTop f m hm := by rfl

/-- Evaluating `mulEquivOfIsTop` on a stage representative `⟦⟨i, x⟩⟧` pushes `x` along `f i m`. -/
@[simp, grind =] theorem mulEquivOfIsTop_mk (i : ι) (x : G i) :
    mulEquivOfIsTop G f m hm ⟦⟨i, x⟩⟧ = f i m (hm i) x := by rfl

variable [Nonempty ι]

/-- Evaluating `mulEquivOfIsTop` on a canonical stage element `of G f i x` pushes `x` along
`f i m`. -/
@[grind =] theorem mulEquivOfIsTop_of (i : ι) (x : G i) :
    mulEquivOfIsTop G f m hm (of G f i x) = f i m (hm i) x := by simp

/-- Evaluating `(mulEquivOfIsTop G f m hm).symm` on `x : G m` yields the canonical stage element
`of G f m x`. -/
@[simp, grind =] theorem mulEquivOfIsTop_symm_apply (x : G m) :
    (mulEquivOfIsTop G f m hm).symm x = of G f m x := by simp [mulEquivOfIsTop, equivOfIsTop]
end IsTop

section Functorial
variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  (G₁ : ι → Type*) [∀ i, MulOneClass (G₁ i)] {T₁ : ι → ι → Type*}
  (f₁ : ∀ i j, i ≤ j → T₁ i j) [∀ i j, FunLike (T₁ i j) (G₁ i) (G₁ j)]
  [DirectedSystem G₁ (f₁ · · ·)] [∀ i j, MonoidHomClass (T₁ i j) (G₁ i) (G₁ j)]
  (G₂ : ι → Type*) [∀ i, MulOneClass (G₂ i)] {T₂ : ι → ι → Type*}
  (f₂ : ∀ i j, i ≤ j → T₂ i j) [∀ i j, FunLike (T₂ i j) (G₂ i) (G₂ j)]
  [DirectedSystem G₂ (f₂ · · ·)] [∀ i j, MonoidHomClass (T₂ i j) (G₂ i) (G₂ j)]

/-- Bundled monoid homomorphism between directed colimits induced by a natural family of monoid
homomorphisms `g : ∀ i, G₁ i →* G₂ i`. -/
noncomputable def map (g : ∀ i, G₁ i →* G₂ i)
    (Hg : ∀ i j hij x, g j (f₁ i j hij x) = f₂ i j hij (g i x)) :
    MonoidHom (DirectLimit G₁ f₁) (DirectLimit G₂ f₂) :=
  lift G₁ f₁ (fun i ↦ (of G₂ f₂ i).comp (g i)) fun i j hij x ↦ by
    simp only [MonoidHom.comp_apply, Hg, of_f]

variable {G₁ f₁ G₂ f₂}

section MapEval
variable (g : ∀ i, G₁ i →* G₂ i) (Hg : ∀ i j hij x, g j (f₁ i j hij x) = f₂ i j hij (g i x))

/-- Definitional expansion of `PaperLib.DirectLimit.Monoid.map` via `lift`. -/
theorem map_def :
    map G₁ f₁ G₂ f₂ g Hg =
      lift G₁ f₁ (fun i ↦ (of G₂ f₂ i).comp (g i))
        (fun i j hij x ↦ by simp only [MonoidHom.comp_apply, Hg, of_f]) := by rfl

/-- Evaluating `PaperLib.DirectLimit.Monoid.map` on a stage representative `⟦⟨i, x⟩⟧` applies
`g i`. -/
@[simp, grind =] theorem map_mk (i : ι) (x : G₁ i) :
    map G₁ f₁ G₂ f₂ g Hg ⟦⟨i, x⟩⟧ = ⟦⟨i, g i x⟩⟧ := by simp [map_def]

/-- Evaluating `PaperLib.DirectLimit.Monoid.map` on a canonical stage element `of G₁ f₁ i x` yields
`of G₂ f₂ i (g i x)`. -/
@[grind =] theorem map_of (i : ι) (x : G₁ i) :
    map G₁ f₁ G₂ f₂ g Hg (of G₁ f₁ i x) = of G₂ f₂ i (g i x) := lift_of _ _ i x

/-- Composing `PaperLib.DirectLimit.Monoid.map` with `of G₁ f₁ i` equals
`(of G₂ f₂ i).comp (g i)`. -/
@[simp] theorem map_comp_of (i : ι) :
    (map G₁ f₁ G₂ f₂ g Hg).comp (of G₁ f₁ i) = (of G₂ f₂ i).comp (g i) := lift_comp_of _ _ i
end MapEval

/-- `PaperLib.DirectLimit.Monoid.map` on the stagewise identity family is the identity monoid
homomorphism. -/
@[simp] theorem map_id :
    map G₁ f₁ G₁ f₁ (fun i ↦ MonoidHom.id (G₁ i)) (fun _ _ _ _ ↦ rfl) =
      MonoidHom.id (DirectLimit G₁ f₁) := hom_ext fun i ↦ MonoidHom.ext fun x ↦ by simp

/-- Functoriality of `PaperLib.DirectLimit.Monoid.map` under composition of natural families. -/
theorem map_comp
    {G₃ : ι → Type*} [∀ i, MulOneClass (G₃ i)] {T₃ : ι → ι → Type*}
    {f₃ : ∀ i j, i ≤ j → T₃ i j} [∀ i j, FunLike (T₃ i j) (G₃ i) (G₃ j)]
    [DirectedSystem G₃ (f₃ · · ·)] [∀ i j, MonoidHomClass (T₃ i j) (G₃ i) (G₃ j)]
    (g₂ : ∀ i, G₂ i →* G₃ i) (Hg₂ : ∀ i j hij x, g₂ j (f₂ i j hij x) = f₃ i j hij (g₂ i x))
    (g₁ : ∀ i, G₁ i →* G₂ i) (Hg₁ : ∀ i j hij x, g₁ j (f₁ i j hij x) = f₂ i j hij (g₁ i x)) :
    (map G₂ f₂ G₃ f₃ g₂ Hg₂).comp (map G₁ f₁ G₂ f₂ g₁ Hg₁) =
      map G₁ f₁ G₃ f₃ (fun i ↦ (g₂ i).comp (g₁ i))
        (fun i j hij x ↦ by simp only [MonoidHom.comp_apply, Hg₁, Hg₂]) :=
  hom_ext fun i ↦ MonoidHom.ext fun x ↦ by simp

variable (G₁ f₁ G₂ f₂) in
/-- Multiplicative isomorphism between directed colimits induced by a natural family of monoid
isomorphisms `e : ∀ i, G₁ i ≃* G₂ i`. -/
noncomputable def congr (e : ∀ i, G₁ i ≃* G₂ i)
    (He : ∀ i j hij x, e j (f₁ i j hij x) = f₂ i j hij (e i x)) :
    DirectLimit G₁ f₁ ≃* DirectLimit G₂ f₂ :=
  let gInv := map G₂ f₂ G₁ f₁ (fun i ↦ (e i).symm.toMonoidHom) fun i j hij y ↦
    (e j).injective (by simp [He])
  { map G₁ f₁ G₂ f₂ (fun i ↦ (e i).toMonoidHom) He with
    invFun := gInv
    left_inv := fun z ↦ DFunLike.congr_fun
      (hom_ext (g₁ := gInv.comp (map G₁ f₁ G₂ f₂ (fun i ↦ (e i).toMonoidHom) He))
        (g₂ := MonoidHom.id _) fun i ↦ MonoidHom.ext fun x ↦ by simp [gInv]) z
    right_inv := fun z ↦ DFunLike.congr_fun
      (hom_ext (g₁ := (map G₁ f₁ G₂ f₂ (fun i ↦ (e i).toMonoidHom) He).comp gInv)
        (g₂ := MonoidHom.id _) fun i ↦ MonoidHom.ext fun y ↦ by simp [gInv]) z }

section CongrEval
variable (e : ∀ i, G₁ i ≃* G₂ i) (He : ∀ i j hij x, e j (f₁ i j hij x) = f₂ i j hij (e i x))

/-- Underlying monoid homomorphism of `PaperLib.DirectLimit.Monoid.congr`. -/
theorem congr_def :
    (congr G₁ f₁ G₂ f₂ e He : DirectLimit G₁ f₁ →* DirectLimit G₂ f₂) =
      map G₁ f₁ G₂ f₂ (fun i ↦ (e i).toMonoidHom) He := by rfl

/-- Evaluating `PaperLib.DirectLimit.Monoid.congr` on `⟦⟨i, x⟩⟧` applies `e i`. -/
@[simp, grind =] theorem congr_mk (i : ι) (x : G₁ i) :
    congr G₁ f₁ G₂ f₂ e He ⟦⟨i, x⟩⟧ = ⟦⟨i, e i x⟩⟧ := by
  change map G₁ f₁ G₂ f₂ (fun i ↦ (e i).toMonoidHom) He ⟦⟨i, x⟩⟧ = ⟦⟨i, e i x⟩⟧
  simp

/-- Evaluating `PaperLib.DirectLimit.Monoid.congr` on `of G₁ f₁ i x` yields
`of G₂ f₂ i (e i x)`. -/
@[grind =] theorem congr_of (i : ι) (x : G₁ i) :
    congr G₁ f₁ G₂ f₂ e He (of G₁ f₁ i x) = of G₂ f₂ i (e i x) := by simp

/-- Evaluating `(PaperLib.DirectLimit.Monoid.congr _ _ _ _ e He).symm` on `⟦⟨i, y⟩⟧` applies
`(e i).symm`. -/
@[simp, grind =] theorem congr_symm_mk (i : ι) (y : G₂ i) :
    (congr G₁ f₁ G₂ f₂ e He).symm ⟦⟨i, y⟩⟧ = ⟦⟨i, (e i).symm y⟩⟧ := by
  change map G₂ f₂ G₁ f₁ (fun i ↦ (e i).symm.toMonoidHom) _ ⟦⟨i, y⟩⟧ = ⟦⟨i, (e i).symm y⟩⟧
  simp

/-- Evaluating `(PaperLib.DirectLimit.Monoid.congr _ _ _ _ e He).symm` on `of G₂ f₂ i y` yields
`of G₁ f₁ i ((e i).symm y)`. -/
@[grind =] theorem congr_symm_of (i : ι) (y : G₂ i) :
    (congr G₁ f₁ G₂ f₂ e He).symm (of G₂ f₂ i y) = of G₁ f₁ i ((e i).symm y) := by simp
end CongrEval
end Functorial
end DirectLimit.Monoid

/-! ### Module colimits: cofinality, terminal index, and functoriality -/

namespace DirectLimit.Module
open _root_.DirectLimit hiding lift
open _root_.DirectLimit.Module
section Cofinal
variable (R : Type*) [Semiring R]
  {ι κ : Type*} [Preorder ι] [Preorder κ] [IsDirectedOrder ι] [IsDirectedOrder κ]
  [Nonempty ι] [Nonempty κ] {G : ι → Type*} [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)]
  (f : ∀ i j, i ≤ j → G i →ₗ[R] G j) [DirectedSystem G (f · · ·)] {φ : κ → ι} (hφ : Monotone φ)

/-- `R`-linear isomorphism between the directed colimit of the pullback system along a monotone map
`φ : κ → ι` with cofinal range and `DirectLimit G f`. -/
noncomputable def cofinalLinearEquiv (hcof : IsCofinal (Set.range φ)) :
    DirectLimit (fun k ↦ G (φ k)) (fun k₁ k₂ h ↦ f (φ k₁) (φ k₂) (hφ h)) ≃ₗ[R] DirectLimit G f where
  __ := cofinalEquiv f hφ hcof
  map_add' := reindex_add f hφ
  map_smul' r := DirectLimit.induction _ fun k x ↦ by
    change reindex f hφ (r • ⟦⟨k, x⟩⟧) = r • reindex f hφ ⟦⟨k, x⟩⟧
    rw [smul_def, reindex_mk, reindex_mk, smul_def]

variable {R}

/-- Underlying equivalence of `PaperLib.DirectLimit.Module.cofinalLinearEquiv`. -/
theorem cofinalLinearEquiv_def (hcof : IsCofinal (Set.range φ)) :
    (cofinalLinearEquiv R f hφ hcof).toEquiv = cofinalEquiv f hφ hcof := by rfl

/-- Evaluating `cofinalLinearEquiv` on a stage representative `⟦⟨k, x⟩⟧` yields `⟦⟨φ k, x⟩⟧`. -/
@[simp, grind =]
theorem cofinalLinearEquiv_mk (hcof : IsCofinal (Set.range φ)) (k : κ) (x : G (φ k)) :
    cofinalLinearEquiv R f hφ hcof ⟦⟨k, x⟩⟧ = ⟦⟨φ k, x⟩⟧ := by rfl

/-- Evaluating `cofinalLinearEquiv` on `of R κ _ _ k x` yields `of R ι G f (φ k) x`. -/
@[grind =]
theorem cofinalLinearEquiv_of (hcof : IsCofinal (Set.range φ)) (k : κ) (x : G (φ k)) :
    cofinalLinearEquiv R f hφ hcof
      (of R κ (fun k ↦ G (φ k)) (fun k₁ k₂ h ↦ f (φ k₁) (φ k₂) (hφ h)) k x) =
      of R ι G f (φ k) x := by rfl

/-- Evaluating `(cofinalLinearEquiv R f hφ hcof).symm` on `⟦⟨φ k, x⟩⟧` yields `⟦⟨k, x⟩⟧`. -/
@[simp, grind =]
theorem cofinalLinearEquiv_symm_mk_apply (hcof : IsCofinal (Set.range φ)) (k : κ) (x : G (φ k)) :
    (cofinalLinearEquiv R f hφ hcof).symm ⟦⟨φ k, x⟩⟧ = ⟦⟨k, x⟩⟧ :=
  cofinalEquiv_symm_mk_apply f hφ hcof k x

/-- Evaluating `(cofinalLinearEquiv R f hφ hcof).symm` on `of R ι G f (φ k) x` yields the pullback
stage element at `k`. -/
@[grind =]
theorem cofinalLinearEquiv_symm_of (hcof : IsCofinal (Set.range φ)) (k : κ) (x : G (φ k)) :
    (cofinalLinearEquiv R f hφ hcof).symm (of R ι G f (φ k) x) =
      of R κ (fun k ↦ G (φ k)) (fun k₁ k₂ h ↦ f (φ k₁) (φ k₂) (hφ h)) k x :=
  cofinalEquiv_symm_mk_apply f hφ hcof k x
end Cofinal

section IsTop
variable (R ι : Type*) [Semiring R] [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  (G : ι → Type*) [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)]
  {T : ι → ι → Type*} (f : ∀ i j, i ≤ j → T i j)
  [∀ i j, FunLike (T i j) (G i) (G j)] [DirectedSystem G (f · · ·)]
  [∀ i j, LinearMapClass (T i j) R (G i) (G j)] (m : ι) (hm : IsTop m)

/-- `R`-linear isomorphism between `DirectLimit G f` and `G m` when `m` is a greatest element of
the indexing preorder `ι`. -/
noncomputable def linearEquivOfIsTop : DirectLimit G f ≃ₗ[R] G m where
  __ := equivOfIsTop f m hm
  map_add' := equivOfIsTop_add f m hm
  map_smul' r := DirectLimit.induction _ fun i x ↦ by
    change equivOfIsTop f m hm (r • ⟦⟨i, x⟩⟧) = (RingHom.id R) r • equivOfIsTop f m hm ⟦⟨i, x⟩⟧
    simp only [equivOfIsTop, Equiv.coe_fn_mk, smul_def, lift_def, map_smul, RingHom.id_apply]

variable {R ι G f m hm}

/-- Underlying equivalence of `PaperLib.DirectLimit.Module.linearEquivOfIsTop`. -/
theorem linearEquivOfIsTop_def :
    (linearEquivOfIsTop R ι G f m hm).toEquiv = equivOfIsTop f m hm := by rfl

/-- Evaluating `linearEquivOfIsTop` on a stage representative `⟦⟨i, x⟩⟧` pushes `x` along
`f i m`. -/
@[simp, grind =] theorem linearEquivOfIsTop_mk (i : ι) (x : G i) :
    linearEquivOfIsTop R ι G f m hm ⟦⟨i, x⟩⟧ = f i m (hm i) x := by rfl

/-- Evaluating `linearEquivOfIsTop` on `of R ι G f i x` pushes `x` along `f i m`. -/
@[grind =] theorem linearEquivOfIsTop_of (i : ι) (x : G i) :
    linearEquivOfIsTop R ι G f m hm (of R ι G f i x) = f i m (hm i) x := by rfl

/-- Evaluating `(linearEquivOfIsTop R ι G f m hm).symm` on `x : G m` yields `of R ι G f m x`. -/
@[simp, grind =] theorem linearEquivOfIsTop_symm_apply (x : G m) :
    (linearEquivOfIsTop R ι G f m hm).symm x = of R ι G f m x := by rfl
end IsTop

section Functorial
variable (R ι : Type*) [Semiring R] [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  (G₁ : ι → Type*) [∀ i, AddCommMonoid (G₁ i)] [∀ i, Module R (G₁ i)]
  {T₁ : ι → ι → Type*} (f₁ : ∀ i j, i ≤ j → T₁ i j)
  [∀ i j, FunLike (T₁ i j) (G₁ i) (G₁ j)] [DirectedSystem G₁ (f₁ · · ·)]
  [∀ i j, LinearMapClass (T₁ i j) R (G₁ i) (G₁ j)]
  (G₂ : ι → Type*) [∀ i, AddCommMonoid (G₂ i)] [∀ i, Module R (G₂ i)]
  {T₂ : ι → ι → Type*} (f₂ : ∀ i j, i ≤ j → T₂ i j)
  [∀ i j, FunLike (T₂ i j) (G₂ i) (G₂ j)] [DirectedSystem G₂ (f₂ · · ·)]
  [∀ i j, LinearMapClass (T₂ i j) R (G₂ i) (G₂ j)]

/-- Bundled `R`-linear map between directed colimits induced by a natural family of linear maps
`g : ∀ i, G₁ i →ₗ[R] G₂ i`. -/
noncomputable def map (g : ∀ i, G₁ i →ₗ[R] G₂ i)
    (Hg : ∀ i j hij x, g j (f₁ i j hij x) = f₂ i j hij (g i x)) :
    DirectLimit G₁ f₁ →ₗ[R] DirectLimit G₂ f₂ :=
  lift R ι G₁ f₁ (fun i ↦ of R ι G₂ f₂ i ∘ₗ g i) fun i j hij x ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, Hg, of_f]

variable {R ι G₁ f₁ G₂ f₂}

section MapEval
variable (g : ∀ i, G₁ i →ₗ[R] G₂ i) (Hg : ∀ i j hij x, g j (f₁ i j hij x) = f₂ i j hij (g i x))

/-- Definitional expansion of `PaperLib.DirectLimit.Module.map` via `lift`. -/
theorem map_def :
    map R ι G₁ f₁ G₂ f₂ g Hg =
      lift R ι G₁ f₁ (fun i ↦ of R ι G₂ f₂ i ∘ₗ g i)
        (fun i j hij x ↦ by simp only [LinearMap.coe_comp, Function.comp_apply, Hg, of_f]) := by rfl

/-- Evaluating `PaperLib.DirectLimit.Module.map` on a stage representative `⟦⟨i, x⟩⟧` applies
`g i`. -/
@[simp, grind =] theorem map_mk (i : ι) (x : G₁ i) :
    map R ι G₁ f₁ G₂ f₂ g Hg ⟦⟨i, x⟩⟧ = ⟦⟨i, g i x⟩⟧ := by rfl

/-- Evaluating `PaperLib.DirectLimit.Module.map` on `of R ι G₁ f₁ i x` yields
`of R ι G₂ f₂ i (g i x)`. -/
@[grind =] theorem map_of (i : ι) (x : G₁ i) :
    map R ι G₁ f₁ G₂ f₂ g Hg (of R ι G₁ f₁ i x) = of R ι G₂ f₂ i (g i x) := by rfl

/-- Composing `PaperLib.DirectLimit.Module.map` with `of R ι G₁ f₁ i` equals
`of R ι G₂ f₂ i ∘ₗ g i`. -/
@[simp] theorem map_comp_of (i : ι) :
    map R ι G₁ f₁ G₂ f₂ g Hg ∘ₗ of R ι G₁ f₁ i = of R ι G₂ f₂ i ∘ₗ g i := by rfl
end MapEval

/-- `PaperLib.DirectLimit.Module.map` on the stagewise identity family is `LinearMap.id`. -/
@[simp] theorem map_id :
    map R ι G₁ f₁ G₁ f₁ (fun _ ↦ LinearMap.id) (fun _ _ _ _ ↦ rfl) = LinearMap.id :=
  hom_ext fun i ↦ by ext x; simp

/-- Functoriality of `PaperLib.DirectLimit.Module.map` under composition of natural families. -/
theorem map_comp
    {G₃ : ι → Type*} [∀ i, AddCommMonoid (G₃ i)] [∀ i, Module R (G₃ i)]
    {T₃ : ι → ι → Type*} {f₃ : ∀ i j, i ≤ j → T₃ i j}
    [∀ i j, FunLike (T₃ i j) (G₃ i) (G₃ j)] [DirectedSystem G₃ (f₃ · · ·)]
    [∀ i j, LinearMapClass (T₃ i j) R (G₃ i) (G₃ j)]
    (g₂ : ∀ i, G₂ i →ₗ[R] G₃ i) (Hg₂ : ∀ i j hij x, g₂ j (f₂ i j hij x) = f₃ i j hij (g₂ i x))
    (g₁ : ∀ i, G₁ i →ₗ[R] G₂ i) (Hg₁ : ∀ i j hij x, g₁ j (f₁ i j hij x) = f₂ i j hij (g₁ i x)) :
    map R ι G₂ f₂ G₃ f₃ g₂ Hg₂ ∘ₗ map R ι G₁ f₁ G₂ f₂ g₁ Hg₁ =
      map R ι G₁ f₁ G₃ f₃ (fun i ↦ g₂ i ∘ₗ g₁ i)
        (fun i j hij x ↦ by simp only [LinearMap.coe_comp, Function.comp_apply, Hg₁, Hg₂]) :=
  hom_ext fun i ↦ by ext x; simp

variable (R ι G₁ f₁ G₂ f₂) in
/-- `R`-linear isomorphism between directed colimits induced by a natural family of `R`-linear
equivalences `e : ∀ i, G₁ i ≃ₗ[R] G₂ i`. -/
noncomputable def congr (e : ∀ i, G₁ i ≃ₗ[R] G₂ i)
    (He : ∀ i j hij x, e j (f₁ i j hij x) = f₂ i j hij (e i x)) :
    DirectLimit G₁ f₁ ≃ₗ[R] DirectLimit G₂ f₂ :=
  LinearEquiv.ofLinearMap
    (map R ι G₁ f₁ G₂ f₂ (fun i ↦ (e i).toLinearMap) He)
    (map R ι G₂ f₂ G₁ f₁ (fun i ↦ (e i).symm.toLinearMap) fun i j hij y ↦
      (e j).injective (by simp [He]))
    (hom_ext fun i ↦ by ext y; simp)
    (hom_ext fun i ↦ by ext x; simp)

section CongrEval
variable (e : ∀ i, G₁ i ≃ₗ[R] G₂ i) (He : ∀ i j hij x, e j (f₁ i j hij x) = f₂ i j hij (e i x))

/-- Underlying linear map of `PaperLib.DirectLimit.Module.congr`. -/
theorem congr_def :
    (congr R ι G₁ f₁ G₂ f₂ e He).toLinearMap =
      map R ι G₁ f₁ G₂ f₂ (fun i ↦ (e i).toLinearMap) He := by rfl

/-- Evaluating `PaperLib.DirectLimit.Module.congr` on `⟦⟨i, x⟩⟧` applies `e i`. -/
@[simp, grind =] theorem congr_mk (i : ι) (x : G₁ i) :
    congr R ι G₁ f₁ G₂ f₂ e He ⟦⟨i, x⟩⟧ = ⟦⟨i, e i x⟩⟧ := by rfl

/-- Evaluating `PaperLib.DirectLimit.Module.congr` on `of R ι G₁ f₁ i x` yields
`of R ι G₂ f₂ i (e i x)`. -/
@[grind =] theorem congr_of (i : ι) (x : G₁ i) :
    congr R ι G₁ f₁ G₂ f₂ e He (of R ι G₁ f₁ i x) = of R ι G₂ f₂ i (e i x) := by rfl

/-- Evaluating `(PaperLib.DirectLimit.Module.congr _ _ _ _ _ _ e He).symm` on `⟦⟨i, y⟩⟧` applies
`(e i).symm`. -/
@[simp, grind =] theorem congr_symm_mk (i : ι) (y : G₂ i) :
    (congr R ι G₁ f₁ G₂ f₂ e He).symm ⟦⟨i, y⟩⟧ = ⟦⟨i, (e i).symm y⟩⟧ := by rfl

/-- Evaluating `(PaperLib.DirectLimit.Module.congr _ _ _ _ _ _ e He).symm` on `of R ι G₂ f₂ i y`
yields `of R ι G₁ f₁ i ((e i).symm y)`. -/
@[grind =] theorem congr_symm_of (i : ι) (y : G₂ i) :
    (congr R ι G₁ f₁ G₂ f₂ e He).symm (of R ι G₂ f₂ i y) = of R ι G₁ f₁ i ((e i).symm y) := by rfl
end CongrEval
end Functorial
end DirectLimit.Module

/-! ### Ring colimits: cofinality, terminal index, and functoriality -/

namespace DirectLimit.Ring
open _root_.DirectLimit hiding lift
open _root_.DirectLimit.Ring
section Cofinal
variable {ι κ : Type*} [Preorder ι] [Preorder κ] [IsDirectedOrder ι] [IsDirectedOrder κ]
  {G : ι → Type*} [∀ i, NonAssocSemiring (G i)]
  (f : ∀ i j, i ≤ j → G i →+* G j) [DirectedSystem G (f · · ·)] {φ : κ → ι} (hφ : Monotone φ)

/-- Ring isomorphism between the directed colimit of the pullback system along a monotone map
`φ : κ → ι` with cofinal range and `DirectLimit G f`. -/
noncomputable def cofinalRingEquiv (hcof : IsCofinal (Set.range φ)) :
    DirectLimit (fun k ↦ G (φ k)) (fun k₁ k₂ h ↦ f (φ k₁) (φ k₂) (hφ h)) ≃+* DirectLimit G f where
  __ := cofinalEquiv f hφ hcof
  map_mul' := reindex_mul f hφ
  map_add' := reindex_add f hφ

/-- Underlying equivalence of `PaperLib.DirectLimit.Ring.cofinalRingEquiv`. -/
theorem cofinalRingEquiv_def (hcof : IsCofinal (Set.range φ)) :
    (cofinalRingEquiv f hφ hcof).toEquiv = cofinalEquiv f hφ hcof := by rfl

/-- Evaluating `cofinalRingEquiv` on a stage representative `⟦⟨k, x⟩⟧` yields `⟦⟨φ k, x⟩⟧`. -/
@[simp, grind =]
theorem cofinalRingEquiv_mk (hcof : IsCofinal (Set.range φ)) (k : κ) (x : G (φ k)) :
    cofinalRingEquiv f hφ hcof ⟦⟨k, x⟩⟧ = ⟦⟨φ k, x⟩⟧ := by rfl

/-- Evaluating `(cofinalRingEquiv f hφ hcof).symm` on `⟦⟨φ k, x⟩⟧` yields `⟦⟨k, x⟩⟧`. -/
@[simp, grind =]
theorem cofinalRingEquiv_symm_mk_apply (hcof : IsCofinal (Set.range φ)) (k : κ) (x : G (φ k)) :
    (cofinalRingEquiv f hφ hcof).symm ⟦⟨φ k, x⟩⟧ = ⟦⟨k, x⟩⟧ :=
  cofinalEquiv_symm_mk_apply f hφ hcof k x

variable [Nonempty ι] [Nonempty κ]

/-- Evaluating `cofinalRingEquiv` on a canonical stage element `of _ _ k x` yields
`of G f (φ k) x`. -/
@[grind =]
theorem cofinalRingEquiv_of (hcof : IsCofinal (Set.range φ)) (k : κ) (x : G (φ k)) :
    cofinalRingEquiv f hφ hcof
      (of (fun k ↦ G (φ k)) (fun k₁ k₂ h ↦ f (φ k₁) (φ k₂) (hφ h)) k x) = of G f (φ k) x := by rfl

/-- Evaluating `(cofinalRingEquiv f hφ hcof).symm` on `of G f (φ k) x` yields the pullback stage
element at `k`. -/
@[grind =] theorem cofinalRingEquiv_symm_of (hcof : IsCofinal (Set.range φ)) (k : κ) (x : G (φ k)) :
    (cofinalRingEquiv f hφ hcof).symm (of G f (φ k) x) =
      of (fun k ↦ G (φ k)) (fun k₁ k₂ h ↦ f (φ k₁) (φ k₂) (hφ h)) k x :=
  cofinalEquiv_symm_mk_apply f hφ hcof k x
end Cofinal

section IsTop
variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
  (G : ι → Type*) [∀ i, NonAssocSemiring (G i)] {T : ι → ι → Type*}
  (f : ∀ i j, i ≤ j → T i j) [∀ i j, FunLike (T i j) (G i) (G j)]
  [DirectedSystem G (f · · ·)] [∀ i j, RingHomClass (T i j) (G i) (G j)]
  (m : ι) (hm : IsTop m)

/-- Ring isomorphism between `DirectLimit G f` and `G m` when `m` is a greatest element of the
indexing preorder `ι`. -/
noncomputable def ringEquivOfIsTop : DirectLimit G f ≃+* G m where
  __ := equivOfIsTop f m hm
  map_mul' := equivOfIsTop_mul f m hm
  map_add' := equivOfIsTop_add f m hm

variable {G f m hm}

/-- Underlying equivalence of `PaperLib.DirectLimit.Ring.ringEquivOfIsTop`. -/
theorem ringEquivOfIsTop_def : (ringEquivOfIsTop G f m hm).toEquiv = equivOfIsTop f m hm := by rfl

/-- Evaluating `ringEquivOfIsTop` on a stage representative `⟦⟨i, x⟩⟧` pushes `x` along `f i m`. -/
@[simp, grind =] theorem ringEquivOfIsTop_mk (i : ι) (x : G i) :
    ringEquivOfIsTop G f m hm ⟦⟨i, x⟩⟧ = f i m (hm i) x := by rfl

variable [Nonempty ι]

/-- Evaluating `ringEquivOfIsTop` on `of G f i x` pushes `x` along `f i m`. -/
@[grind =] theorem ringEquivOfIsTop_of (i : ι) (x : G i) :
    ringEquivOfIsTop G f m hm (of G f i x) = f i m (hm i) x := by rfl

/-- Evaluating `(ringEquivOfIsTop G f m hm).symm` on `x : G m` yields `of G f m x`. -/
@[simp, grind =] theorem ringEquivOfIsTop_symm_apply (x : G m) :
    (ringEquivOfIsTop G f m hm).symm x = of G f m x := by rfl
end IsTop

section Functorial
variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  (G₁ : ι → Type*) [∀ i, NonAssocSemiring (G₁ i)] {T₁ : ι → ι → Type*}
  (f₁ : ∀ i j, i ≤ j → T₁ i j) [∀ i j, FunLike (T₁ i j) (G₁ i) (G₁ j)]
  [DirectedSystem G₁ (f₁ · · ·)] [∀ i j, RingHomClass (T₁ i j) (G₁ i) (G₁ j)]
  (G₂ : ι → Type*) [∀ i, NonAssocSemiring (G₂ i)] {T₂ : ι → ι → Type*}
  (f₂ : ∀ i j, i ≤ j → T₂ i j) [∀ i j, FunLike (T₂ i j) (G₂ i) (G₂ j)]
  [DirectedSystem G₂ (f₂ · · ·)] [∀ i j, RingHomClass (T₂ i j) (G₂ i) (G₂ j)]

/-- Bundled unital ring homomorphism between directed colimits induced by a natural family of ring
homomorphisms `g : ∀ i, G₁ i →+* G₂ i`. -/
noncomputable def map (g : ∀ i, G₁ i →+* G₂ i)
    (Hg : ∀ i j hij x, g j (f₁ i j hij x) = f₂ i j hij (g i x)) :
    DirectLimit G₁ f₁ →+* DirectLimit G₂ f₂ :=
  lift G₁ f₁ (DirectLimit G₂ f₂) (fun i ↦ (of G₂ f₂ i).comp (g i)) fun i j hij x ↦ by
    simp only [RingHom.comp_apply, Hg, of_f]

variable {G₁ f₁ G₂ f₂}

section MapEval
variable (g : ∀ i, G₁ i →+* G₂ i) (Hg : ∀ i j hij x, g j (f₁ i j hij x) = f₂ i j hij (g i x))

/-- Definitional expansion of `PaperLib.DirectLimit.Ring.map` via `lift`. -/
theorem map_def :
    map G₁ f₁ G₂ f₂ g Hg =
      lift G₁ f₁ (DirectLimit G₂ f₂) (fun i ↦ (of G₂ f₂ i).comp (g i))
        (fun i j hij x ↦ by simp only [RingHom.comp_apply, Hg, of_f]) := by rfl

/-- Evaluating `PaperLib.DirectLimit.Ring.map` on a stage representative `⟦⟨i, x⟩⟧` applies
`g i`. -/
@[simp, grind =] theorem map_mk (i : ι) (x : G₁ i) :
    map G₁ f₁ G₂ f₂ g Hg ⟦⟨i, x⟩⟧ = ⟦⟨i, g i x⟩⟧ := by rfl

/-- Evaluating `PaperLib.DirectLimit.Ring.map` on `of G₁ f₁ i x` yields `of G₂ f₂ i (g i x)`. -/
@[grind =] theorem map_of (i : ι) (x : G₁ i) :
    map G₁ f₁ G₂ f₂ g Hg (of G₁ f₁ i x) = of G₂ f₂ i (g i x) := by rfl

/-- Composing `PaperLib.DirectLimit.Ring.map` with `of G₁ f₁ i` equals
`(of G₂ f₂ i).comp (g i)`. -/
@[simp] theorem map_comp_of (i : ι) :
    (map G₁ f₁ G₂ f₂ g Hg).comp (of G₁ f₁ i) = (of G₂ f₂ i).comp (g i) := by rfl
end MapEval

/-- `PaperLib.DirectLimit.Ring.map` on the stagewise identity family is `RingHom.id`. -/
@[simp] theorem map_id :
    map G₁ f₁ G₁ f₁ (fun i ↦ RingHom.id (G₁ i)) (fun _ _ _ _ ↦ rfl) =
      RingHom.id (DirectLimit G₁ f₁) := hom_ext _ fun i ↦ by ext x; simp

/-- Functoriality of `PaperLib.DirectLimit.Ring.map` under composition of natural families. -/
theorem map_comp
    {G₃ : ι → Type*} [∀ i, NonAssocSemiring (G₃ i)] {T₃ : ι → ι → Type*}
    {f₃ : ∀ i j, i ≤ j → T₃ i j} [∀ i j, FunLike (T₃ i j) (G₃ i) (G₃ j)]
    [DirectedSystem G₃ (f₃ · · ·)] [∀ i j, RingHomClass (T₃ i j) (G₃ i) (G₃ j)]
    (g₂ : ∀ i, G₂ i →+* G₃ i) (Hg₂ : ∀ i j hij x, g₂ j (f₂ i j hij x) = f₃ i j hij (g₂ i x))
    (g₁ : ∀ i, G₁ i →+* G₂ i) (Hg₁ : ∀ i j hij x, g₁ j (f₁ i j hij x) = f₂ i j hij (g₁ i x)) :
    (map G₂ f₂ G₃ f₃ g₂ Hg₂).comp (map G₁ f₁ G₂ f₂ g₁ Hg₁) =
      map G₁ f₁ G₃ f₃ (fun i ↦ (g₂ i).comp (g₁ i))
        (fun i j hij x ↦ by simp only [RingHom.comp_apply, Hg₁, Hg₂]) :=
  hom_ext _ fun i ↦ by ext x; simp

variable (G₁ f₁ G₂ f₂) in
/-- Ring isomorphism between directed colimits induced by a natural family of ring isomorphisms
`e : ∀ i, G₁ i ≃+* G₂ i`. -/
noncomputable def congr (e : ∀ i, G₁ i ≃+* G₂ i)
    (He : ∀ i j hij x, e j (f₁ i j hij x) = f₂ i j hij (e i x)) :
    DirectLimit G₁ f₁ ≃+* DirectLimit G₂ f₂ :=
  RingEquiv.ofRingHom
    (map G₁ f₁ G₂ f₂ (fun i ↦ (e i).toRingHom) He)
    (map G₂ f₂ G₁ f₁ (fun i ↦ (e i).symm.toRingHom) fun i j hij y ↦
      (e j).injective (by simp [He]))
    (hom_ext _ fun i ↦ by ext y; simp)
    (hom_ext _ fun i ↦ by ext x; simp)

section CongrEval
variable (e : ∀ i, G₁ i ≃+* G₂ i) (He : ∀ i j hij x, e j (f₁ i j hij x) = f₂ i j hij (e i x))

/-- Underlying ring homomorphism of `PaperLib.DirectLimit.Ring.congr`. -/
theorem congr_def :
    (congr G₁ f₁ G₂ f₂ e He).toRingHom = map G₁ f₁ G₂ f₂ (fun i ↦ (e i).toRingHom) He := by rfl

/-- Evaluating `PaperLib.DirectLimit.Ring.congr` on `⟦⟨i, x⟩⟧` applies `e i`. -/
@[simp, grind =] theorem congr_mk (i : ι) (x : G₁ i) :
    congr G₁ f₁ G₂ f₂ e He ⟦⟨i, x⟩⟧ = ⟦⟨i, e i x⟩⟧ := by rfl

/-- Evaluating `PaperLib.DirectLimit.Ring.congr` on `of G₁ f₁ i x` yields
`of G₂ f₂ i (e i x)`. -/
@[grind =] theorem congr_of (i : ι) (x : G₁ i) :
    congr G₁ f₁ G₂ f₂ e He (of G₁ f₁ i x) = of G₂ f₂ i (e i x) := by rfl

/-- Evaluating `(PaperLib.DirectLimit.Ring.congr _ _ _ _ e He).symm` on `⟦⟨i, y⟩⟧` applies
`(e i).symm`. -/
@[simp, grind =] theorem congr_symm_mk (i : ι) (y : G₂ i) :
    (congr G₁ f₁ G₂ f₂ e He).symm ⟦⟨i, y⟩⟧ = ⟦⟨i, (e i).symm y⟩⟧ := by rfl

/-- Evaluating `(PaperLib.DirectLimit.Ring.congr _ _ _ _ e He).symm` on `of G₂ f₂ i y` yields
`of G₁ f₁ i ((e i).symm y)`. -/
@[grind =] theorem congr_symm_of (i : ι) (y : G₂ i) :
    (congr G₁ f₁ G₂ f₂ e He).symm (of G₂ f₂ i y) = of G₁ f₁ i ((e i).symm y) := by rfl
end CongrEval
end Functorial
end DirectLimit.Ring

/-! ### Algebra colimits: cofinality, terminal index, and functoriality -/

namespace DirectLimit.Algebra
open _root_.DirectLimit hiding lift
open _root_.DirectLimit.Algebra
section Cofinal
variable (R : Type*) [CommSemiring R]
  {ι κ : Type*} [Preorder ι] [Preorder κ] [IsDirectedOrder ι] [IsDirectedOrder κ]
  [Nonempty ι] [Nonempty κ] {G : ι → Type*} [∀ i, Semiring (G i)] [∀ i, Algebra R (G i)]
  (f : ∀ i j, i ≤ j → G i →ₐ[R] G j) [DirectedSystem G (f · · ·)] {φ : κ → ι} (hφ : Monotone φ)

/-- `R`-algebra isomorphism between the directed colimit of the pullback system along a monotone
map `φ : κ → ι` with cofinal range and `DirectLimit G f`. -/
noncomputable def cofinalAlgEquiv (hcof : IsCofinal (Set.range φ)) :
    DirectLimit (fun k ↦ G (φ k)) (fun k₁ k₂ h ↦ f (φ k₁) (φ k₂) (hφ h)) ≃ₐ[R] DirectLimit G f where
  __ := cofinalEquiv f hφ hcof
  map_mul' := reindex_mul f hφ
  map_add' := reindex_add f hφ
  commutes' r := by
    let k := Classical.arbitrary κ
    rw [algebraMap_def k r, algebraMap_def (φ k) r]
    rfl

variable {R}

/-- Underlying equivalence of `PaperLib.DirectLimit.Algebra.cofinalAlgEquiv`. -/
theorem cofinalAlgEquiv_def (hcof : IsCofinal (Set.range φ)) :
    (cofinalAlgEquiv R f hφ hcof).toEquiv = cofinalEquiv f hφ hcof := by rfl

/-- Evaluating `cofinalAlgEquiv` on a stage representative `⟦⟨k, x⟩⟧` yields `⟦⟨φ k, x⟩⟧`. -/
@[simp, grind =] theorem cofinalAlgEquiv_mk (hcof : IsCofinal (Set.range φ)) (k : κ) (x : G (φ k)) :
    cofinalAlgEquiv R f hφ hcof ⟦⟨k, x⟩⟧ = ⟦⟨φ k, x⟩⟧ := by rfl

/-- Evaluating `cofinalAlgEquiv` on `of _ _ k x` yields `of G f (φ k) x`. -/
@[grind =] theorem cofinalAlgEquiv_of (hcof : IsCofinal (Set.range φ)) (k : κ) (x : G (φ k)) :
    cofinalAlgEquiv R f hφ hcof
      (of (fun k ↦ G (φ k)) (fun k₁ k₂ h ↦ f (φ k₁) (φ k₂) (hφ h)) k x) = of G f (φ k) x := by rfl

/-- Evaluating `(cofinalAlgEquiv R f hφ hcof).symm` on `⟦⟨φ k, x⟩⟧` yields `⟦⟨k, x⟩⟧`. -/
@[simp, grind =]
theorem cofinalAlgEquiv_symm_mk_apply (hcof : IsCofinal (Set.range φ)) (k : κ) (x : G (φ k)) :
    (cofinalAlgEquiv R f hφ hcof).symm ⟦⟨φ k, x⟩⟧ = ⟦⟨k, x⟩⟧ :=
  cofinalEquiv_symm_mk_apply f hφ hcof k x

/-- Evaluating `(cofinalAlgEquiv R f hφ hcof).symm` on `of G f (φ k) x` yields the pullback stage
element at `k`. -/
@[grind =] theorem cofinalAlgEquiv_symm_of (hcof : IsCofinal (Set.range φ)) (k : κ) (x : G (φ k)) :
    (cofinalAlgEquiv R f hφ hcof).symm (of G f (φ k) x) =
      of (fun k ↦ G (φ k)) (fun k₁ k₂ h ↦ f (φ k₁) (φ k₂) (hφ h)) k x :=
  cofinalEquiv_symm_mk_apply f hφ hcof k x
end Cofinal

section IsTop
variable (R : Type*) [CommSemiring R] {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  (G : ι → Type*) [∀ i, Semiring (G i)] [∀ i, Algebra R (G i)]
  {T : ι → ι → Type*} (f : ∀ i j, i ≤ j → T i j)
  [∀ i j, FunLike (T i j) (G i) (G j)] [DirectedSystem G (f · · ·)]
  [∀ i j, AlgHomClass (T i j) R (G i) (G j)] (m : ι) (hm : IsTop m)

/-- `R`-algebra isomorphism between `DirectLimit G f` and `G m` when `m` is a greatest element of
the indexing preorder `ι`. -/
noncomputable def algEquivOfIsTop : DirectLimit G f ≃ₐ[R] G m where
  __ := DirectLimit.Ring.ringEquivOfIsTop G f m hm
  commutes' r := by
    let i := Classical.arbitrary ι
    rw [algebraMap_def i r]
    exact AlgHomClass.commutes (f i m (hm i)) r

variable {R G f m hm}

/-- Underlying equivalence of `PaperLib.DirectLimit.Algebra.algEquivOfIsTop`. -/
theorem algEquivOfIsTop_def : (algEquivOfIsTop R G f m hm).toEquiv = equivOfIsTop f m hm := by rfl

/-- Evaluating `algEquivOfIsTop` on a stage representative `⟦⟨i, x⟩⟧` pushes `x` along `f i m`. -/
@[simp, grind =] theorem algEquivOfIsTop_mk (i : ι) (x : G i) :
    algEquivOfIsTop R G f m hm ⟦⟨i, x⟩⟧ = f i m (hm i) x := by rfl

/-- Evaluating `algEquivOfIsTop` on `of G f i x` pushes `x` along `f i m`. -/
@[grind =] theorem algEquivOfIsTop_of (i : ι) (x : G i) :
    algEquivOfIsTop R G f m hm (of G f i x) = f i m (hm i) x := by rfl

/-- Evaluating `(algEquivOfIsTop R G f m hm).symm` on `x : G m` yields `of G f m x`. -/
@[simp, grind =] theorem algEquivOfIsTop_symm_apply (x : G m) :
    (algEquivOfIsTop R G f m hm).symm x = of G f m x := by rfl
end IsTop

section Functorial
variable (R : Type*) [CommSemiring R] {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  (G₁ : ι → Type*) [∀ i, Semiring (G₁ i)] [∀ i, Algebra R (G₁ i)]
  {T₁ : ι → ι → Type*} (f₁ : ∀ i j, i ≤ j → T₁ i j)
  [∀ i j, FunLike (T₁ i j) (G₁ i) (G₁ j)] [DirectedSystem G₁ (f₁ · · ·)]
  [∀ i j, AlgHomClass (T₁ i j) R (G₁ i) (G₁ j)]
  (G₂ : ι → Type*) [∀ i, Semiring (G₂ i)] [∀ i, Algebra R (G₂ i)]
  {T₂ : ι → ι → Type*} (f₂ : ∀ i j, i ≤ j → T₂ i j)
  [∀ i j, FunLike (T₂ i j) (G₂ i) (G₂ j)] [DirectedSystem G₂ (f₂ · · ·)]
  [∀ i j, AlgHomClass (T₂ i j) R (G₂ i) (G₂ j)]

/-- Bundled `R`-algebra homomorphism between directed colimits induced by a natural family of
`R`-algebra homomorphisms `g : ∀ i, G₁ i →ₐ[R] G₂ i`. -/
noncomputable def map (g : ∀ i, G₁ i →ₐ[R] G₂ i)
    (Hg : ∀ i j hij x, g j (f₁ i j hij x) = f₂ i j hij (g i x)) :
    DirectLimit G₁ f₁ →ₐ[R] DirectLimit G₂ f₂ :=
  lift G₁ f₁ (DirectLimit G₂ f₂) (fun i ↦ (of G₂ f₂ i).comp (g i)) fun i j hij x ↦ by
    simp only [AlgHom.comp_apply, Hg, of_f]

variable {R G₁ f₁ G₂ f₂}

section MapEval
variable (g : ∀ i, G₁ i →ₐ[R] G₂ i) (Hg : ∀ i j hij x, g j (f₁ i j hij x) = f₂ i j hij (g i x))

/-- Definitional expansion of `PaperLib.DirectLimit.Algebra.map` via `lift`. -/
theorem map_def :
    map R G₁ f₁ G₂ f₂ g Hg =
      lift G₁ f₁ (DirectLimit G₂ f₂) (fun i ↦ (of G₂ f₂ i).comp (g i))
        (fun i j hij x ↦ by simp only [AlgHom.comp_apply, Hg, of_f]) := by rfl

/-- Evaluating `PaperLib.DirectLimit.Algebra.map` on a stage representative `⟦⟨i, x⟩⟧` applies
`g i`. -/
@[simp, grind =] theorem map_mk (i : ι) (x : G₁ i) :
    map R G₁ f₁ G₂ f₂ g Hg ⟦⟨i, x⟩⟧ = ⟦⟨i, g i x⟩⟧ := by rfl

/-- Evaluating `PaperLib.DirectLimit.Algebra.map` on `of G₁ f₁ i x` yields
`of G₂ f₂ i (g i x)`. -/
@[grind =] theorem map_of (i : ι) (x : G₁ i) :
    map R G₁ f₁ G₂ f₂ g Hg (of G₁ f₁ i x) = of G₂ f₂ i (g i x) := by rfl

/-- Composing `PaperLib.DirectLimit.Algebra.map` with `of G₁ f₁ i` equals
`(of G₂ f₂ i).comp (g i)`. -/
@[simp] theorem map_comp_of (i : ι) :
    (map R G₁ f₁ G₂ f₂ g Hg).comp (of G₁ f₁ i) = (of G₂ f₂ i).comp (g i) := by rfl
end MapEval

/-- `PaperLib.DirectLimit.Algebra.map` on the stagewise identity family is `AlgHom.id`. -/
@[simp] theorem map_id :
    map R G₁ f₁ G₁ f₁ (fun i ↦ AlgHom.id R (G₁ i)) (fun _ _ _ _ ↦ rfl) =
      AlgHom.id R (DirectLimit G₁ f₁) := hom_ext _ fun _ ↦ AlgHom.ext fun _ ↦ rfl

/-- Functoriality of `PaperLib.DirectLimit.Algebra.map` under composition of natural families. -/
theorem map_comp
    {G₃ : ι → Type*} [∀ i, Semiring (G₃ i)] [∀ i, Algebra R (G₃ i)]
    {T₃ : ι → ι → Type*} {f₃ : ∀ i j, i ≤ j → T₃ i j}
    [∀ i j, FunLike (T₃ i j) (G₃ i) (G₃ j)] [DirectedSystem G₃ (f₃ · · ·)]
    [∀ i j, AlgHomClass (T₃ i j) R (G₃ i) (G₃ j)]
    (g₂ : ∀ i, G₂ i →ₐ[R] G₃ i) (Hg₂ : ∀ i j hij x, g₂ j (f₂ i j hij x) = f₃ i j hij (g₂ i x))
    (g₁ : ∀ i, G₁ i →ₐ[R] G₂ i) (Hg₁ : ∀ i j hij x, g₁ j (f₁ i j hij x) = f₂ i j hij (g₁ i x)) :
    (map R G₂ f₂ G₃ f₃ g₂ Hg₂).comp (map R G₁ f₁ G₂ f₂ g₁ Hg₁) =
      map R G₁ f₁ G₃ f₃ (fun i ↦ (g₂ i).comp (g₁ i))
        (fun i j hij x ↦ by simp only [AlgHom.comp_apply, Hg₁, Hg₂]) :=
  hom_ext _ fun _ ↦ AlgHom.ext fun _ ↦ rfl

variable (R G₁ f₁ G₂ f₂) in
/-- `R`-algebra isomorphism between directed colimits induced by a natural family of `R`-algebra
isomorphisms `e : ∀ i, G₁ i ≃ₐ[R] G₂ i`. -/
noncomputable def congr (e : ∀ i, G₁ i ≃ₐ[R] G₂ i)
    (He : ∀ i j hij x, e j (f₁ i j hij x) = f₂ i j hij (e i x)) :
    DirectLimit G₁ f₁ ≃ₐ[R] DirectLimit G₂ f₂ :=
  AlgEquiv.ofAlgHom
    (map R G₁ f₁ G₂ f₂ (fun i ↦ (e i).toAlgHom) He)
    (map R G₂ f₂ G₁ f₁ (fun i ↦ (e i).symm.toAlgHom) fun i j hij y ↦
      (e j).injective (by simp [He]))
    (hom_ext _ fun i ↦ AlgHom.ext fun y ↦ by
      change (⟦⟨i, e i ((e i).symm y)⟩⟧ : DirectLimit G₂ f₂) = ⟦⟨i, y⟩⟧
      rw [(e i).apply_symm_apply])
    (hom_ext _ fun i ↦ AlgHom.ext fun x ↦ by
      change (⟦⟨i, (e i).symm (e i x)⟩⟧ : DirectLimit G₁ f₁) = ⟦⟨i, x⟩⟧
      rw [(e i).symm_apply_apply])

section CongrEval
variable (e : ∀ i, G₁ i ≃ₐ[R] G₂ i) (He : ∀ i j hij x, e j (f₁ i j hij x) = f₂ i j hij (e i x))

/-- Underlying `R`-algebra homomorphism of `PaperLib.DirectLimit.Algebra.congr`. -/
theorem congr_def :
    (congr R G₁ f₁ G₂ f₂ e He).toAlgHom = map R G₁ f₁ G₂ f₂ (fun i ↦ (e i).toAlgHom) He := by rfl

/-- Evaluating `PaperLib.DirectLimit.Algebra.congr` on `⟦⟨i, x⟩⟧` applies `e i`. -/
@[simp, grind =] theorem congr_mk (i : ι) (x : G₁ i) :
    congr R G₁ f₁ G₂ f₂ e He ⟦⟨i, x⟩⟧ = ⟦⟨i, e i x⟩⟧ := by rfl

/-- Evaluating `PaperLib.DirectLimit.Algebra.congr` on `of G₁ f₁ i x` yields
`of G₂ f₂ i (e i x)`. -/
@[grind =] theorem congr_of (i : ι) (x : G₁ i) :
    congr R G₁ f₁ G₂ f₂ e He (of G₁ f₁ i x) = of G₂ f₂ i (e i x) := by rfl

/-- Evaluating `(PaperLib.DirectLimit.Algebra.congr _ _ _ _ _ e He).symm` on `⟦⟨i, y⟩⟧` applies
`(e i).symm`. -/
@[simp, grind =] theorem congr_symm_mk (i : ι) (y : G₂ i) :
    (congr R G₁ f₁ G₂ f₂ e He).symm ⟦⟨i, y⟩⟧ = ⟦⟨i, (e i).symm y⟩⟧ := by rfl

/-- Evaluating `(PaperLib.DirectLimit.Algebra.congr _ _ _ _ _ e He).symm` on `of G₂ f₂ i y` yields
`of G₁ f₁ i ((e i).symm y)`. -/
@[grind =] theorem congr_symm_of (i : ι) (y : G₂ i) :
    (congr R G₁ f₁ G₂ f₂ e He).symm (of G₂ f₂ i y) = of G₁ f₁ i ((e i).symm y) := by rfl
end CongrEval
end Functorial
end DirectLimit.Algebra

/-! ### Active cofinal doubling witness and sharpness of cofinality -/

/-- The doubling map `k ↦ 2 * k` on `ℕ` is strictly monotone. -/
theorem strictMono_mul_two_nat : StrictMono (fun k : ℕ ↦ 2 * k) :=
  fun _ _ h ↦ Nat.mul_lt_mul_of_pos_left h Nat.zero_lt_two

/-- The doubling map `k ↦ 2 * k` on `ℕ` has cofinal range. -/
theorem isCofinal_range_mul_two_nat : IsCofinal (Set.range (fun k : ℕ ↦ 2 * k)) :=
  fun n ↦ ⟨2 * n, ⟨n, rfl⟩, by omega⟩

namespace DirectLimit.Ring
open _root_.DirectLimit hiding lift
open _root_.DirectLimit.Ring
section NatMulTwo
variable {G : ℕ → Type*} [∀ n, NonAssocSemiring (G n)]
  (f : ∀ m n, m ≤ n → G m →+* G n) [DirectedSystem G (f · · ·)]

/-- Canonical ring isomorphism between the even-stage colimit `DirectLimit (fun k ↦ G (2 * k)) ...`
and `DirectLimit G f` for any directed system of unital non-associative semirings over `ℕ`. -/
noncomputable def natMulTwoCofinalRingEquiv :
    DirectLimit (fun k ↦ G (2 * k))
      (fun k₁ k₂ h ↦ f (2 * k₁) (2 * k₂) (strictMono_mul_two_nat.monotone h)) ≃+*
      DirectLimit G f :=
  cofinalRingEquiv f strictMono_mul_two_nat.monotone isCofinal_range_mul_two_nat

/-- Definitional expansion of `natMulTwoCofinalRingEquiv` via `cofinalRingEquiv`. -/
theorem natMulTwoCofinalRingEquiv_def :
    natMulTwoCofinalRingEquiv f =
      cofinalRingEquiv f strictMono_mul_two_nat.monotone isCofinal_range_mul_two_nat := by rfl

/-- Evaluating `natMulTwoCofinalRingEquiv` on a stage representative `⟦⟨k, x⟩⟧` yields
`⟦⟨2 * k, x⟩⟧`. -/
@[simp, grind =] theorem natMulTwoCofinalRingEquiv_mk (k : ℕ) (x : G (2 * k)) :
    natMulTwoCofinalRingEquiv f ⟦⟨k, x⟩⟧ = ⟦⟨2 * k, x⟩⟧ := by rfl

/-- Evaluating `natMulTwoCofinalRingEquiv` on an even-stage canonical element `of _ _ k x` yields
`of G f (2 * k) x`. -/
@[grind =] theorem natMulTwoCofinalRingEquiv_of (k : ℕ) (x : G (2 * k)) :
    natMulTwoCofinalRingEquiv f
      (of (fun k ↦ G (2 * k))
        (fun k₁ k₂ h ↦ f (2 * k₁) (2 * k₂) (strictMono_mul_two_nat.monotone h)) k x) =
      of G f (2 * k) x := by rfl

/-- Evaluating `(natMulTwoCofinalRingEquiv f).symm` on `⟦⟨2 * k, x⟩⟧` yields `⟦⟨k, x⟩⟧`. -/
@[simp, grind =] theorem natMulTwoCofinalRingEquiv_symm_mk_apply (k : ℕ) (x : G (2 * k)) :
    (natMulTwoCofinalRingEquiv f).symm ⟦⟨2 * k, x⟩⟧ = ⟦⟨k, x⟩⟧ :=
  cofinalRingEquiv_symm_mk_apply f strictMono_mul_two_nat.monotone isCofinal_range_mul_two_nat k x

/-- Evaluating `(natMulTwoCofinalRingEquiv f).symm` on `of G f (2 * k) x` yields the even-stage
canonical element at `k`. -/
@[grind =] theorem natMulTwoCofinalRingEquiv_symm_of (k : ℕ) (x : G (2 * k)) :
    (natMulTwoCofinalRingEquiv f).symm (of G f (2 * k) x) =
      of (fun k ↦ G (2 * k))
        (fun k₁ k₂ h ↦ f (2 * k₁) (2 * k₂) (strictMono_mul_two_nat.monotone h)) k x :=
  cofinalRingEquiv_symm_of f strictMono_mul_two_nat.monotone isCofinal_range_mul_two_nat k x
end NatMulTwo

private instance instDirectedSystemConstIntRing :
    DirectedSystem (fun _ : ℕ ↦ ℤ) (fun ⦃_ _⦄ _ ↦ ⇑(RingHom.id ℤ)) where
  map_self _ _ := rfl
  map_map _ _ _ _ _ _ := rfl

private theorem natMulTwoCofinalRingEquiv_int_witness :
    ∃ (G : ℕ → Type) (_ : ∀ n, CommRing (G n)) (_ : ∀ n, Nontrivial (G n))
      (f : ∀ m n, m ≤ n → G m →+* G n) (_ : DirectedSystem G (f · · ·))
      (k : ℕ) (x : G (2 * k)),
      Nontrivial (DirectLimit G f) ∧
        natMulTwoCofinalRingEquiv f
          (of (fun k ↦ G (2 * k))
            (fun k₁ k₂ h ↦ f (2 * k₁) (2 * k₂) (strictMono_mul_two_nat.monotone h)) k x) =
          of G f (2 * k) x ∧
        of G f (2 * k) x ≠ 0 := by
  refine ⟨fun _ ↦ ℤ, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ _ _ ↦ RingHom.id ℤ, instDirectedSystemConstIntRing, 3, (5 : ℤ),
    inferInstance, rfl, fun h ↦ ?_⟩
  change (⟦⟨6, (5 : ℤ)⟩⟧ : DirectLimit (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ RingHom.id ℤ)) = 0 at h
  rw [_root_.DirectLimit.zero_def 6] at h
  obtain ⟨_, _, _, heq⟩ := Quotient.eq.mp h
  change (5 : ℤ) = 0 at heq
  omega
end DirectLimit.Ring

namespace DirectLimit
open _root_.DirectLimit

private def zeroCollapseIntHom (m n : ℕ) : ℤ →+ ℤ := if m = 0 ∧ 0 < n then 0 else AddMonoidHom.id ℤ

private instance instDirectedSystemZeroCollapseInt :
    DirectedSystem (fun _ : ℕ ↦ ℤ) (fun m n _ ↦ ⇑(zeroCollapseIntHom m n)) where
  map_self m x := by dsimp [zeroCollapseIntHom]; split_ifs with h <;> [omega; rfl]
  map_map p n m hmn hnp _ := by
    rcases eq_or_ne m 0 with rfl | hm
    · rcases eq_or_lt_of_le hmn with rfl | hn
      · simp [zeroCollapseIntHom]
      · have hp : 0 < p := hn.trans_le hnp
        simp [zeroCollapseIntHom, hn, hp]
    · have hn : n ≠ 0 := by omega
      simp [zeroCollapseIntHom, hm, hn]

private abbrev zeroBotOrInt : ℕ → Type
  | 0 => (⊥ : Submodule ℤ ℤ)
  | _ + 1 => ℤ

private instance instAddCommGroupZeroBotOrInt : ∀ n, AddCommGroup (zeroBotOrInt n)
  | 0 => inferInstanceAs (AddCommGroup (⊥ : Submodule ℤ ℤ))
  | _ + 1 => inferInstanceAs (AddCommGroup ℤ)

private def zeroBotOrIntHom : ∀ (m n : ℕ), m ≤ n → zeroBotOrInt m →+ zeroBotOrInt n
  | 0, 0, _ => AddMonoidHom.id _
  | 0, _ + 1, _ => 0
  | _ + 1, 0, h => absurd h (by omega)
  | _ + 1, _ + 1, _ => AddMonoidHom.id ℤ

private instance instDirectedSystemZeroBotOrInt :
    DirectedSystem zeroBotOrInt (fun m n h ↦ ⇑(zeroBotOrIntHom m n h)) where
  map_self m _ := by cases m <;> rfl
  map_map p n m _ _ _ := by
    cases m <;> cases n <;> cases p <;> first | rfl | omega

private instance instIsDirectedOrderSingletonZero : IsDirectedOrder ({0} : Set ℕ) where
  directed := fun ⟨_, ha⟩ ⟨_, hb⟩ ↦
    ⟨⟨0, rfl⟩, Subtype.coe_le_coe.mp (by simp [Set.mem_singleton_iff.mp ha]),
      Subtype.coe_le_coe.mp (by simp [Set.mem_singleton_iff.mp hb])⟩

private theorem zeroCollapse_mk_zero_eq (x : ℤ) :
    (⟦⟨0, x⟩⟧ : DirectLimit (fun _ : ℕ ↦ ℤ) (fun m n _ ↦ zeroCollapseIntHom m n)) =
      ⟦⟨1, (0 : ℤ)⟩⟧ := by
  simpa [zeroCollapseIntHom] using
    eq_of_le (f := fun m n _ ↦ zeroCollapseIntHom m n) ⟨0, x⟩ 1 (Nat.zero_le 1)

/-- Sharpness of cofinality for injectivity (part (a)): for the non-cofinal inclusion
`({0} : Set ℕ) → ℕ`, there exists a directed system of nontrivial additive commutative groups over
`ℕ` (with `G_n = ℤ` for all `n`) whose pullback and target colimits are both nontrivial while
`PaperLib.DirectLimit.reindex` is not injective. -/
theorem not_injective_reindex_int_zero_singleton :
    let φ : ({0} : Set ℕ) → ℕ := Subtype.val
    let hφ : Monotone φ := Subtype.mono_coe _
    ∃ (G : ℕ → Type) (_ : ∀ n, AddCommGroup (G n)) (_ : ∀ n, Nontrivial (G n))
      (f : ∀ m n : ℕ, m ≤ n → G m →+ G n) (_ : DirectedSystem G (f · · ·)),
      ¬ IsCofinal (Set.range φ) ∧
        Nontrivial (DirectLimit (fun k ↦ G (φ k)) (fun k₁ k₂ h ↦ f (φ k₁) (φ k₂) (hφ h))) ∧
        Nontrivial (DirectLimit G f) ∧ ¬ Function.Injective (reindex f hφ) := by
  intro φ hφ
  refine ⟨fun _ ↦ ℤ, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun m n _ ↦ zeroCollapseIntHom m n, instDirectedSystemZeroCollapseInt, ?_, ?_, ?_, ?_⟩
  · exact fun hc ↦ by obtain ⟨_, ⟨⟨_, rfl⟩, rfl⟩, hle⟩ := hc 1; simp [φ] at hle
  · refine ⟨⟨⟦⟨⟨0, rfl⟩, (1 : ℤ)⟩⟧, ⟦⟨⟨0, rfl⟩, (0 : ℤ)⟩⟧, fun h ↦ ?_⟩⟩
    obtain ⟨⟨_, rfl⟩, _, _, heq⟩ := Quotient.eq.mp h; dsimp [φ, zeroCollapseIntHom] at heq; omega
  · refine ⟨⟨⟦⟨1, (1 : ℤ)⟩⟧, ⟦⟨1, (0 : ℤ)⟩⟧, fun h ↦ ?_⟩⟩
    obtain ⟨_, _, _, heq⟩ := Quotient.eq.mp h; dsimp [zeroCollapseIntHom] at heq; omega
  · intro hinj
    have himg : reindex (F := fun _ ↦ ℤ) (fun m n _ ↦ zeroCollapseIntHom m n) hφ
        ⟦⟨⟨0, rfl⟩, (1 : ℤ)⟩⟧ =
      reindex (F := fun _ ↦ ℤ) (fun m n _ ↦ zeroCollapseIntHom m n) hφ
        ⟦⟨⟨0, rfl⟩, (0 : ℤ)⟩⟧ := by
      simp only [reindex_mk]
      exact (zeroCollapse_mk_zero_eq 1).trans (zeroCollapse_mk_zero_eq 0).symm
    obtain ⟨⟨_, rfl⟩, _, _, hval⟩ := Quotient.eq.mp (hinj himg)
    dsimp [φ, zeroCollapseIntHom] at hval; omega

/-- Sharpness of cofinality for surjectivity (part (b)): for the non-cofinal inclusion
`({0} : Set ℕ) → ℕ`, there exists a directed system of additive commutative groups over `ℕ` (with
`G_0 = {0}` and `G_{n+1} = ℤ`) whose target colimit is nontrivial while
`PaperLib.DirectLimit.reindex` is not surjective. -/
theorem not_surjective_reindex_int_zero_singleton :
    let φ : ({0} : Set ℕ) → ℕ := Subtype.val
    let hφ : Monotone φ := Subtype.mono_coe _
    ∃ (G : ℕ → Type) (_ : ∀ n, AddCommGroup (G n))
      (f : ∀ m n : ℕ, m ≤ n → G m →+ G n) (_ : DirectedSystem G (f · · ·)),
      ¬ IsCofinal (Set.range φ) ∧ Nontrivial (DirectLimit G f) ∧
        ¬ Function.Surjective (reindex f hφ) := by
  intro φ hφ
  have hne : (⟦⟨1, (1 : ℤ)⟩⟧ : DirectLimit zeroBotOrInt zeroBotOrIntHom) ≠ ⟦⟨1, (0 : ℤ)⟩⟧ :=
    fun h ↦ by
      obtain ⟨n, h₁, _, heq⟩ := Quotient.eq.mp h
      cases n with
      | zero => exact Nat.not_succ_le_zero 0 h₁
      | succ _ => change (1 : ℤ) = 0 at heq; omega
  refine ⟨zeroBotOrInt, inferInstance, zeroBotOrIntHom, inferInstance,
    fun hc ↦ by obtain ⟨_, ⟨⟨_, rfl⟩, rfl⟩, hle⟩ := hc 1; simp [φ] at hle,
    ⟨⟨_, _, hne⟩⟩, fun hsurj ↦ ?_⟩
  obtain ⟨u, hu⟩ := hsurj ⟦⟨1, (1 : ℤ)⟩⟧
  induction u using DirectLimit.induction with
  | _ k x =>
    simp only [reindex_mk] at hu; rcases k with ⟨_, rfl⟩; dsimp [φ] at x hu
    obtain rfl : x = 0 := Subsingleton.elim x 0
    exact hne ((eq_of_le (f := zeroBotOrIntHom) ⟨0, 0⟩ 1 (Nat.zero_le 1)).symm.trans hu).symm
end DirectLimit

end

end PaperLib
