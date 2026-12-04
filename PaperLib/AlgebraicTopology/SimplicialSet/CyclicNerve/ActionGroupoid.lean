module

public import PaperLib.AlgebraicTopology.SimplicialSet.CyclicNerve.ConjugacyTrace
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Nerve

import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Groupoid
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Simplicial Isomorphism Between the Conjugation Action Groupoid Nerve and the Cyclic Nerve

For a group `G` acting on itself on the left by conjugation via `ConjAct G`, a degree-`n` simplex
of the nerve `CategoryTheory.nerve (CategoryTheory.ActionCategory (ConjAct G) G)` is a composable
chain of `n` conjugation arrows `x₀ ⟶ x₁ ⟶ ⋯ ⟶ xₙ` (`x_{k+1} = gₖ xₖ gₖ⁻¹`), parameterized via
`TauCeti.ActionGroupoid.nerveEquiv (ConjAct G) G n` by `(x₀, g) : G × (Fin n → ConjAct G)`.

This module constructs the closing-holonomy coordinate shear equivalence
`PaperLib.Monoid.closingHolonomyEquiv G n : (G × (Fin n → ConjAct G)) ≃ (Fin (n + 1) → G)` sending
`(x₀, g)` to `((g_{n-1} ⋯ g₀) x₀, g₀⁻¹, …, g_{n-1}⁻¹)` with explicit inverse
`a ↦ (a₁ ⋯ aₙ a₀, a₁⁻¹, …, aₙ⁻¹)`, proves the terminal and initial vertex holonomy formulas, shows
strict commutation with all simplicial faces and degeneracies without reversing simplex orientation,
and assembles the natural isomorphism of simplicial sets
`PaperLib.Monoid.conjActionNerveIso G :`
`CategoryTheory.nerve (CategoryTheory.ActionCategory (ConjAct G) G) ≅`
`PaperLib.Monoid.cyclicNerve G`.
Transporting `CategoryTheory.nerve.kanComplex` across this isomorphism yields the Kan complex
instance `PaperLib.Monoid.instKanComplexCyclicNerve` on `PaperLib.Monoid.cyclicNerve G` for every
group `G`, complemented by a concrete non-abelian shear witness on `Equiv.Perm (Fin 3)` and a
negative witness proving `¬ SSet.KanComplex (PaperLib.Monoid.cyclicNerve (Multiplicative ℕ))`.

## Main definitions

* `PaperLib.MonoidHom.toConjActMulActionHom`: equivariant conjugation action homomorphism induced
  by a group homomorphism `f : G →* H`.
* `PaperLib.CategoryTheory.ActionCategory.conjActMap`: induced functor
  `ActionCategory (ConjAct G) G ⥤ ActionCategory (ConjAct H) H` on conjugation action groupoids.
* `PaperLib.Monoid.closingHolonomyEquiv`: explicit coordinate shear equivalence
  `(G × (Fin n → ConjAct G)) ≃ (Fin (n + 1) → G)` between action-string coordinates and cyclic
  nerve tuples, with inverse `a ↦ (a₁ ⋯ aₙ a₀, a₁⁻¹, …, aₙ⁻¹)`.
* `PaperLib.Monoid.conjActionNerveEquiv`: degree-`n` equivalence
  `(CategoryTheory.nerve (CategoryTheory.ActionCategory (ConjAct G) G)) _⦋n⦌ ≃`
  `(PaperLib.Monoid.cyclicNerve G) _⦋n⦌` obtained by composing `TauCeti.ActionGroupoid.nerveEquiv`
  with `PaperLib.Monoid.closingHolonomyEquiv`.
* `PaperLib.Monoid.conjActionNerveIso`: bundled simplicial isomorphism
  `CategoryTheory.nerve (CategoryTheory.ActionCategory (ConjAct G) G) ≅`
  `PaperLib.Monoid.cyclicNerve G`.
* `PaperLib.Monoid.instKanComplexCyclicNerve`: `SSet.KanComplex (PaperLib.Monoid.cyclicNerve G)`
  instance for every group `G`.

## Main results

* `PaperLib.Monoid.closingHolonomyEquiv_apply_zero`,
  `PaperLib.Monoid.closingHolonomyEquiv_apply_succ`,
  `PaperLib.Monoid.closingHolonomyEquiv_symm_fst`, `PaperLib.Monoid.closingHolonomyEquiv_symm_snd`,
  `PaperLib.Monoid.closingHolonomyEquiv_comp`: component evaluation and group-homomorphism
  equivariance APIs for `PaperLib.Monoid.closingHolonomyEquiv`.
* `PaperLib.Monoid.back_obj_last_eq_cyclicHolonomy`,
  `PaperLib.Monoid.back_obj_zero_eq_cyclicHolonomy_symm`: identities expressing the terminal vertex
  `(F.obj (Fin.last n)).back` as the ordered holonomy
  `PaperLib.Monoid.cyclicHolonomy (PaperLib.Monoid.conjActionNerveEquiv G n F)` and the initial
  vertex `(F.obj 0).back` as the cyclically shifted holonomy
  `PaperLib.Monoid.cyclicHolonomy` of
  `(PaperLib.Monoid.cyclicRotation G n).symm (PaperLib.Monoid.conjActionNerveEquiv G n F)`.
* `PaperLib.Monoid.conjActionNerveEquiv_δ`, `PaperLib.Monoid.conjActionNerveEquiv_σ`: exact
  commutation of `PaperLib.Monoid.conjActionNerveEquiv` with all simplicial faces `δ i` and
  degeneracies `σ j`.
* `PaperLib.Monoid.nerveMap_conjAct_comp_conjActionNerveIso`,
  `PaperLib.Monoid.nerveMap_conjActMap_comp_conjActionNerveIso`: naturality of
  `PaperLib.Monoid.conjActionNerveIso` with respect to group homomorphisms `f : G →* H`.
* `PaperLib.SSet.KanComplex.ofIso`, `PaperLib.SSet.KanComplex.congr`: transport of the
  `SSet.KanComplex` property along simplicial isomorphisms.
* `PaperLib.Monoid.exists_closingHolonomyEquiv_shear_perm_fin_three`,
  `PaperLib.Monoid.not_kanComplex_cyclicNerve_multiplicative_nat`: `[Nontrivial]` non-abelian shear
  witness on `Equiv.Perm (Fin 3)` and negative monoid witness showing that
  `PaperLib.Monoid.cyclicNerve M` is not a Kan complex in general when `M` is not a group.

## References

* D. Burghelea, *The cyclic homology of the group rings*, Comment. Math. Helv. 60 (1985), 354–365.
  DOI: 10.1007/bf02567420.
* J.-L. Loday, *Cyclic Homology*, Grundlehren der mathematischen Wissenschaften, vol. 301,
  Springer-Verlag, Berlin, 1992. DOI: 10.1007/978-3-662-21739-9.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics, vol. 38, Cambridge University Press, 1994. DOI: 10.1017/cbo9781139644136.
-/

public section

universe u v

open CategoryTheory Opposite Simplicial
open scoped SSet.modelCategoryQuillen

/-! ### Transport of Kan complexes across simplicial isomorphisms -/

namespace PaperLib.SSet

/-- Transport the `SSet.KanComplex` property across an isomorphism of simplicial sets `X ≅ Y`. -/
theorem KanComplex.ofIso {X Y : _root_.SSet.{u}} (e : X ≅ Y) [_root_.SSet.KanComplex X] :
    _root_.SSet.KanComplex Y :=
  HomotopicalAlgebra.isFibrant_of_fibration (X := Y) (Y := X) e.inv

/-- Isomorphic simplicial sets are simultaneously Kan complexes. -/
theorem KanComplex.congr {X Y : _root_.SSet.{u}} (e : X ≅ Y) :
    _root_.SSet.KanComplex X ↔ _root_.SSet.KanComplex Y :=
  ⟨fun _ ↦ KanComplex.ofIso e, fun _ ↦ KanComplex.ofIso e.symm⟩

end PaperLib.SSet

/-! ### Equivariant conjugation action homomorphisms and action-groupoid functoriality -/

namespace PaperLib.MonoidHom

/-- Every group homomorphism `f : G →* H` is equivariant with respect to the induced homomorphism
`ConjAct.toConjAct.toMonoidHom.comp (f.comp ConjAct.ofConjAct.toMonoidHom) :
ConjAct G →* ConjAct H` on conjugation actions. -/
def toConjActMulActionHom {G : Type u} {H : Type v} [Group G] [Group H] (f : G →* H) :
    G →ₑ[ConjAct.toConjAct.toMonoidHom.comp (f.comp ConjAct.ofConjAct.toMonoidHom)] H where
  toFun := f
  map_smul' m x := by
    simp [ConjAct.smul_def, map_mul, map_inv]

/-- Evaluating `PaperLib.MonoidHom.toConjActMulActionHom f` at `x : G` returns `f x`. -/
@[simp, grind =]
theorem toConjActMulActionHom_apply {G : Type u} {H : Type v} [Group G] [Group H]
    (f : G →* H) (x : G) :
    toConjActMulActionHom f x = f x :=
  (rfl)

end PaperLib.MonoidHom

namespace PaperLib.CategoryTheory.ActionCategory

open _root_.CategoryTheory.ActionCategory

/-- The functor `ActionCategory (ConjAct G) G ⥤ ActionCategory (ConjAct H) H` between conjugation
action groupoids induced by a group homomorphism `f : G →* H`. -/
def conjActMap {G : Type u} {H : Type v} [Group G] [Group H] (f : G →* H) :
    ActionCategory (ConjAct G) G ⥤ ActionCategory (ConjAct H) H :=
  map (ConjAct.toConjAct.toMonoidHom.comp (f.comp ConjAct.ofConjAct.toMonoidHom))
    (PaperLib.MonoidHom.toConjActMulActionHom f)

/-- Definitional equation for `PaperLib.CategoryTheory.ActionCategory.conjActMap f`. -/
theorem conjActMap_def {G : Type u} {H : Type v} [Group G] [Group H] (f : G →* H) :
    conjActMap f =
      map (ConjAct.toConjAct.toMonoidHom.comp (f.comp ConjAct.ofConjAct.toMonoidHom))
        (PaperLib.MonoidHom.toConjActMulActionHom f) :=
  (rfl)

/-- On objects, `conjActMap f` applies `f` to the underlying element `a.back`. -/
@[simp]
theorem back_conjActMap_obj {G : Type u} {H : Type v} [Group G] [Group H] (f : G →* H)
    (a : ActionCategory (ConjAct G) G) :
    ((conjActMap f).obj a).back = f a.back := by
  rw [conjActMap_def, back_map_obj, PaperLib.MonoidHom.toConjActMulActionHom_apply]

/-- On morphisms, `conjActMap f` applies `f` to the conjugation group element `g.hom`. -/
@[simp]
theorem conjActMap_map_hom {G : Type u} {H : Type v} [Group G] [Group H] (f : G →* H)
    {a b : ActionCategory (ConjAct G) G} (g : a ⟶ b) :
    ((conjActMap f).map g).hom = ConjAct.toConjAct (f (ConjAct.ofConjAct g.hom)) := by
  rw [conjActMap_def, map_map_hom]
  rfl

/-- `conjActMap` sends the identity group homomorphism to the identity functor. -/
@[simp]
theorem conjActMap_id (G : Type u) [Group G] :
    conjActMap (MonoidHom.id G) = 𝟭 (ActionCategory (ConjAct G) G) := by
  have h : ∀ {φ : ConjAct G →* ConjAct G} (f : G →ₑ[φ] G),
      φ = MonoidHom.id _ → (∀ x, f x = x) → map φ f = 𝟭 _ := by
    rintro _ f rfl hf
    rw [show f = MulActionHom.id _ from MulActionHom.ext hf, map_id]
  exact h _ (by ext; rfl) fun _ ↦ rfl

/-- `conjActMap` sends composition of group homomorphisms to functor composition. -/
@[simp]
theorem conjActMap_comp {G H K : Type*} [Group G] [Group H] [Group K]
    (f : G →* H) (g : H →* K) :
    conjActMap (g.comp f) = conjActMap f ⋙ conjActMap g := by
  have : MonoidHom.CompTriple
      (ConjAct.toConjAct.toMonoidHom.comp (f.comp ConjAct.ofConjAct.toMonoidHom))
      (ConjAct.toConjAct.toMonoidHom.comp (g.comp ConjAct.ofConjAct.toMonoidHom))
      (ConjAct.toConjAct.toMonoidHom.comp ((g.comp f).comp ConjAct.ofConjAct.toMonoidHom)) :=
    ⟨by ext; rfl⟩
  exact (map_comp _ (PaperLib.MonoidHom.toConjActMulActionHom f)
    (PaperLib.MonoidHom.toConjActMulActionHom g)).symm

end PaperLib.CategoryTheory.ActionCategory

/-! ### Closing-holonomy coordinates and the conjugation action nerve isomorphism -/

namespace PaperLib.Monoid

section ClosingHolonomy

/-- Unpacked composite arrow label `g_{n-1} ⋯ g₀ ∈ G` of a tuple `g : Fin n → ConjAct G`. -/
private def conjArrowProd {G : Type u} [Group G] {n : ℕ} (g : Fin n → ConjAct G) : G :=
  ConjAct.ofConjAct (Fin.partialProd (fun k ↦ MulOpposite.op (g k)) (Fin.last n)).unop

private theorem conjArrowProd_zero {G : Type u} [Group G] (g : Fin 0 → ConjAct G) :
    conjArrowProd g = 1 := by
  simp [conjArrowProd]

private theorem conjArrowProd_succ {G : Type u} [Group G] {n : ℕ} (g : Fin (n + 1) → ConjAct G) :
    conjArrowProd g = conjArrowProd (Fin.tail g) * ConjAct.ofConjAct (g 0) := by
  simp only [conjArrowProd, Fin.partialProd_last_eq_mul_tail, MulOpposite.unop_mul,
    MulOpposite.unop_op, map_mul, Fin.tail]

private theorem conjArrowProd_succ_last {G : Type u} [Group G] {n : ℕ}
    (g : Fin (n + 1) → ConjAct G) :
    conjArrowProd g = ConjAct.ofConjAct (g (Fin.last n)) * conjArrowProd (Fin.init g) := by
  have hinit : Fin.init (fun k ↦ MulOpposite.op (g k)) =
      fun k ↦ MulOpposite.op (Fin.init g k) := rfl
  simp only [conjArrowProd, Fin.partialProd_last_eq_init_mul, hinit, MulOpposite.unop_mul,
    MulOpposite.unop_op, map_mul]

private theorem conjArrowProd_inv_eq_prod_ofFn_inv {G : Type u} [Group G] {n : ℕ}
    (g : Fin n → ConjAct G) :
    (List.ofFn (fun k : Fin n ↦ (ConjAct.ofConjAct (g k))⁻¹)).prod = (conjArrowProd g)⁻¹ := by
  induction n with
  | zero => simp [conjArrowProd_zero]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, conjArrowProd_succ, mul_inv_rev]
    exact congrArg ((ConjAct.ofConjAct (g 0))⁻¹ * ·) (ih (Fin.tail g))

private theorem conjArrowProd_toConjAct_inv {G : Type u} [Group G] {n : ℕ} (b : Fin n → G) :
    conjArrowProd (fun k : Fin n ↦ ConjAct.toConjAct (b k)⁻¹) = ((List.ofFn b).prod)⁻¹ := by
  have h := conjArrowProd_inv_eq_prod_ofFn_inv (fun k : Fin n ↦ ConjAct.toConjAct (b k)⁻¹)
  simp only [ConjAct.ofConjAct_toConjAct, inv_inv] at h
  exact inv_injective (by rw [inv_inv, h])

private theorem conjArrowProd_contractNth_castSucc {G : Type u} [Group G] {n : ℕ}
    (j : Fin n) (g : Fin (n + 1) → ConjAct G) :
    conjArrowProd (Fin.contractNth j.castSucc (fun a b ↦ b * a) g) = conjArrowProd g := by
  have hfn : (fun k ↦ MulOpposite.op (Fin.contractNth j.castSucc (fun a b ↦ b * a) g k)) =
      Fin.contractNth j.castSucc (· * ·) (fun k ↦ MulOpposite.op (g k)) := by
    funext k
    simp only [Fin.contractNth]
    split_ifs <;> rfl
  simp only [conjArrowProd, hfn, Fin.partialProd_contractNth_castSucc]

private theorem conjArrowProd_insertNth_one {G : Type u} [Group G] {n : ℕ}
    (j : Fin (n + 1)) (g : Fin n → ConjAct G) :
    conjArrowProd (Fin.insertNth j 1 g) = conjArrowProd g := by
  induction n with
  | zero =>
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    rw [conjArrowProd_succ]
    simp [conjArrowProd, Fin.tail]
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      rw [conjArrowProd_succ]
      have h0 : Fin.insertNth (α := fun _ ↦ ConjAct G) 0 1 g 0 = 1 :=
        Fin.insertNth_apply_same (α := fun _ ↦ ConjAct G) 0 1 g
      have htail : Fin.tail (Fin.insertNth (α := fun _ ↦ ConjAct G) 0 1 g) = g := by
        funext k
        rw [Fin.tail, ← Fin.succAbove_zero, Fin.insertNth_apply_succAbove]
      rw [h0, map_one, mul_one, htail]
    | succ j =>
      rw [conjArrowProd_succ, conjArrowProd_succ g]
      have h0 : Fin.insertNth (α := fun _ ↦ ConjAct G) j.succ 1 g 0 = g 0 :=
        Fin.insertNth_apply_zero_of_ne_zero (Fin.succ_ne_zero j) 1 g
      have htail : Fin.tail (Fin.insertNth (α := fun _ ↦ ConjAct G) j.succ 1 g) =
          Fin.insertNth j 1 (Fin.tail g) := by
        rw [← Fin.cons_self_tail g, Fin.insertNth_succ_cons, Fin.tail_cons, Fin.tail_cons]
      rw [h0, htail, ih j (Fin.tail g)]

private theorem conjArrowProd_comp {G : Type u} {H : Type v} [Group G] [Group H]
    (f : G →* H) {n : ℕ} (g : Fin n → ConjAct G) :
    conjArrowProd
        (ConjAct.toConjAct.toMonoidHom.comp (f.comp ConjAct.ofConjAct.toMonoidHom) ∘ g) =
      f (conjArrowProd g) := by
  induction n with
  | zero => simp [conjArrowProd_zero]
  | succ n ih =>
    rw [conjArrowProd_succ, conjArrowProd_succ, map_mul]
    have htail : Fin.tail
        (ConjAct.toConjAct.toMonoidHom.comp (f.comp ConjAct.ofConjAct.toMonoidHom) ∘ g) =
        ConjAct.toConjAct.toMonoidHom.comp (f.comp ConjAct.ofConjAct.toMonoidHom) ∘ Fin.tail g :=
      rfl
    rw [htail, ih (Fin.tail g)]
    simp

/-- The closing-holonomy coordinate shear equivalence `Φₙ : (G × Gⁿ) ≃ Gⁿ⁺¹` between strings of `n`
composable conjugation arrows `(x₀; g₀, …, g_{n-1}) : G × (Fin n → ConjAct G)` and `(n + 1)`-tuples
in `G`, sending `(x₀, g)` to `((g_{n-1} ⋯ g₀) x₀, g₀⁻¹, …, g_{n-1}⁻¹)` with inverse
`Ψₙ(a₀, a₁, …, aₙ) = (a₁ ⋯ aₙ a₀, a₁⁻¹, …, aₙ⁻¹)`. -/
def closingHolonomyEquiv (G : Type u) [Group G] (n : ℕ) :
    (G × (Fin n → ConjAct G)) ≃ (Fin (n + 1) → G) where
  toFun p := Fin.cons
    (ConjAct.ofConjAct (Fin.partialProd (fun k ↦ MulOpposite.op (p.2 k)) (Fin.last n)).unop * p.1)
    (fun k : Fin n ↦ (ConjAct.ofConjAct (p.2 k))⁻¹)
  invFun a := ((List.ofFn (fun k : Fin n ↦ a k.succ)).prod * a 0,
    fun k : Fin n ↦ ConjAct.toConjAct (a k.succ)⁻¹)
  left_inv p := by
    rcases p with ⟨x₀, g⟩
    ext
    · dsimp only [Fin.cons_zero, Fin.cons_succ]
      change (List.ofFn (fun k : Fin n ↦ (ConjAct.ofConjAct (g k))⁻¹)).prod *
        (conjArrowProd g * x₀) = x₀
      rw [conjArrowProd_inv_eq_prod_ofFn_inv, inv_mul_cancel_left]
    · simp
  right_inv a := by
    funext i
    cases i using Fin.cases with
    | zero =>
      dsimp only [Fin.cons_zero]
      change conjArrowProd (fun k : Fin n ↦ ConjAct.toConjAct (a k.succ)⁻¹) *
        ((List.ofFn (fun k : Fin n ↦ a k.succ)).prod * a 0) = a 0
      rw [conjArrowProd_toConjAct_inv, inv_mul_cancel_left]
    | succ k =>
      simp

/-- Definitional formula for `Monoid.closingHolonomyEquiv G n p`. -/
theorem closingHolonomyEquiv_def {G : Type u} [Group G] {n : ℕ}
    (p : G × (Fin n → ConjAct G)) :
    closingHolonomyEquiv G n p = Fin.cons
      (ConjAct.ofConjAct
        (Fin.partialProd (fun k ↦ MulOpposite.op (p.2 k)) (Fin.last n)).unop * p.1)
      (fun k : Fin n ↦ (ConjAct.ofConjAct (p.2 k))⁻¹) :=
  (rfl)

/-- Definitional formula for `(Monoid.closingHolonomyEquiv G n).symm a`. -/
theorem closingHolonomyEquiv_symm_def {G : Type u} [Group G] {n : ℕ}
    (a : Fin (n + 1) → G) :
    (closingHolonomyEquiv G n).symm a =
      ((List.ofFn (fun k : Fin n ↦ a k.succ)).prod * a 0,
        fun k : Fin n ↦ ConjAct.toConjAct (a k.succ)⁻¹) :=
  (rfl)

/-- Coordinate `0` of `Monoid.closingHolonomyEquiv G n p` is the closing product
`(g_{n-1} ⋯ g₀) * p.1`. -/
@[simp, grind =]
theorem closingHolonomyEquiv_apply_zero {G : Type u} [Group G] {n : ℕ}
    (p : G × (Fin n → ConjAct G)) :
    closingHolonomyEquiv G n p 0 =
      ConjAct.ofConjAct
        (Fin.partialProd (fun k ↦ MulOpposite.op (p.2 k)) (Fin.last n)).unop * p.1 :=
  (rfl)

/-- Coordinate `k.succ` of `Monoid.closingHolonomyEquiv G n p` is `(ConjAct.ofConjAct (p.2 k))⁻¹`.
-/
@[simp, grind =]
theorem closingHolonomyEquiv_apply_succ {G : Type u} [Group G] {n : ℕ}
    (p : G × (Fin n → ConjAct G)) (k : Fin n) :
    closingHolonomyEquiv G n p k.succ = (ConjAct.ofConjAct (p.2 k))⁻¹ :=
  (rfl)

/-- First component of `(Monoid.closingHolonomyEquiv G n).symm a` is the rotated product
`a₁ ⋯ aₙ a₀`. -/
@[simp, grind =]
theorem closingHolonomyEquiv_symm_fst {G : Type u} [Group G] {n : ℕ}
    (a : Fin (n + 1) → G) :
    ((closingHolonomyEquiv G n).symm a).1 = (List.ofFn (fun k : Fin n ↦ a k.succ)).prod * a 0 :=
  (rfl)

/-- Coordinate `k` of the second component of `(Monoid.closingHolonomyEquiv G n).symm a` is
`ConjAct.toConjAct (a k.succ)⁻¹`. -/
@[simp, grind =]
theorem closingHolonomyEquiv_symm_snd {G : Type u} [Group G] {n : ℕ}
    (a : Fin (n + 1) → G) (k : Fin n) :
    ((closingHolonomyEquiv G n).symm a).2 k = ConjAct.toConjAct (a k.succ)⁻¹ :=
  (rfl)

/-- `Monoid.closingHolonomyEquiv` commutes with group homomorphisms `f : G →* H`. -/
theorem closingHolonomyEquiv_comp {G : Type u} {H : Type v} [Group G] [Group H]
    (f : G →* H) {n : ℕ} (p : G × (Fin n → ConjAct G)) :
    closingHolonomyEquiv H n
        (f p.1, ConjAct.toConjAct.toMonoidHom.comp (f.comp ConjAct.ofConjAct.toMonoidHom) ∘ p.2) =
      f ∘ closingHolonomyEquiv G n p := by
  funext i
  cases i using Fin.cases with
  | zero =>
    change conjArrowProd
        (ConjAct.toConjAct.toMonoidHom.comp (f.comp ConjAct.ofConjAct.toMonoidHom) ∘ p.2) *
        f p.1 = f (conjArrowProd p.2 * p.1)
    rw [conjArrowProd_comp, map_mul]
  | succ k =>
    simp [map_inv]

/-- Under `(closingHolonomyEquiv G n).symm`, the initial coordinate `x₀` of the action string
associated to `a : Fin (n + 1) → G` equals the cyclically shifted holonomy
`a₁ ⋯ aₙ a₀ = cyclicHolonomy ((cyclicRotation G n).symm a)`. -/
theorem closingHolonomyEquiv_symm_fst_eq_cyclicHolonomy {G : Type u} [Group G] {n : ℕ}
    (a : Fin (n + 1) → G) :
    ((closingHolonomyEquiv G n).symm a).1 =
      cyclicHolonomy ((cyclicRotation G n).symm a) := by
  rw [closingHolonomyEquiv_symm_fst]
  have hsnoc : (cyclicRotation G n).symm a = Fin.snoc (Fin.tail a) (a 0) := by
    funext i
    cases i using Fin.lastCases with
    | last => rw [cyclicRotation_symm_last_apply, Fin.snoc_last]
    | cast k => rw [cyclicRotation_symm_castSucc_apply, Fin.snoc_castSucc, Fin.tail]
  cases n with
  | zero =>
    rw [cyclicHolonomy_zero, cyclicRotation_symm_apply, Function.comp_apply, finRotate_one]
    simp
  | succ n =>
    rw [hsnoc, cyclicHolonomy_snoc, ← cyclicHolonomy_def]
    rfl

/-- Applying `cyclicHolonomy` after `closingHolonomyEquiv G n` computes the conjugated terminal
point `(g_{n-1} ⋯ g₀) • x₀ = Pₙ(g) x₀ Pₙ(g)⁻¹` of the action string `(x₀, g)`. -/
theorem cyclicHolonomy_closingHolonomyEquiv {G : Type u} [Group G] {n : ℕ}
    (p : G × (Fin n → ConjAct G)) :
    cyclicHolonomy (closingHolonomyEquiv G n p) =
      (Fin.partialProd (fun k ↦ MulOpposite.op (p.2 k)) (Fin.last n)).unop • p.1 := by
  rw [ConjAct.smul_def, closingHolonomyEquiv_def]
  change cyclicHolonomy
      (Fin.cons (conjArrowProd p.2 * p.1) (fun k : Fin n ↦ (ConjAct.ofConjAct (p.2 k))⁻¹)) =
    conjArrowProd p.2 * p.1 * (conjArrowProd p.2)⁻¹
  cases n with
  | zero =>
    have h0 : Fin.cons (conjArrowProd p.2 * p.1)
        (fun k : Fin 0 ↦ (ConjAct.ofConjAct (p.2 k))⁻¹) =
        fun _ ↦ conjArrowProd p.2 * p.1 := by
      funext i
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      rfl
    rw [h0, cyclicHolonomy_zero, conjArrowProd_zero, inv_one, mul_one]
  | succ n =>
    rw [cyclicHolonomy_cons, cyclicHolonomy_def, conjArrowProd_inv_eq_prod_ofFn_inv]

end ClosingHolonomy

/-! ### Action-nerve equivalence, vertex holonomy identities, and simplicial commutation -/

section SimplicialIso

/-- Degree-`n` equivalence between simplices of the nerve of the conjugation action groupoid
`ActionCategory (ConjAct G) G` and `n`-simplices of `Monoid.cyclicNerve G`, obtained by composing
`TauCeti.ActionGroupoid.nerveEquiv (ConjAct G) G n` with `Monoid.closingHolonomyEquiv G n`. -/
noncomputable def conjActionNerveEquiv (G : Type u) [Group G] (n : ℕ) :
    (CategoryTheory.nerve (CategoryTheory.ActionCategory (ConjAct G) G)) _⦋n⦌ ≃
      (Monoid.cyclicNerve G) _⦋n⦌ :=
  (TauCeti.ActionGroupoid.nerveEquiv (ConjAct G) G n).trans (closingHolonomyEquiv G n)

/-- Definitional decomposition of `Monoid.conjActionNerveEquiv G n`. -/
theorem conjActionNerveEquiv_def (G : Type u) [Group G] (n : ℕ) :
    conjActionNerveEquiv G n =
      (TauCeti.ActionGroupoid.nerveEquiv (ConjAct G) G n).trans (closingHolonomyEquiv G n) :=
  (rfl)

/-- Evaluating `Monoid.conjActionNerveEquiv G n` applies `closingHolonomyEquiv` after
`TauCeti.ActionGroupoid.nerveEquiv`. -/
@[simp]
theorem conjActionNerveEquiv_apply {G : Type u} [Group G] {n : ℕ}
    (F : (CategoryTheory.nerve (CategoryTheory.ActionCategory (ConjAct G) G)) _⦋n⦌) :
    conjActionNerveEquiv G n F =
      closingHolonomyEquiv G n (TauCeti.ActionGroupoid.nerveEquiv (ConjAct G) G n F) :=
  (rfl)

/-- Evaluating `(Monoid.conjActionNerveEquiv G n).symm` applies
`(TauCeti.ActionGroupoid.nerveEquiv).symm` after `(closingHolonomyEquiv G n).symm`. -/
@[simp]
theorem conjActionNerveEquiv_symm_apply {G : Type u} [Group G] {n : ℕ}
    (a : (Monoid.cyclicNerve G) _⦋n⦌) :
    (conjActionNerveEquiv G n).symm a =
      (TauCeti.ActionGroupoid.nerveEquiv (ConjAct G) G n).symm
        ((closingHolonomyEquiv G n).symm a) :=
  (rfl)

/-- Terminal-vertex holonomy formula: for any `n`-simplex `F` of
`nerve (ActionCategory (ConjAct G) G)`, its terminal vertex `(F.obj (Fin.last n)).back` equals the
ordered holonomy `Monoid.cyclicHolonomy (Monoid.conjActionNerveEquiv G n F)`. -/
theorem back_obj_last_eq_cyclicHolonomy {G : Type u} [Group G] {n : ℕ}
    (F : (CategoryTheory.nerve (CategoryTheory.ActionCategory (ConjAct G) G)) _⦋n⦌) :
    (F.obj (Fin.last n)).back = cyclicHolonomy (conjActionNerveEquiv G n F) := by
  let F' : ComposableArrows (CategoryTheory.ActionCategory (ConjAct G) G) n := F
  have hF : F' = (TauCeti.ActionGroupoid.nerveEquiv (ConjAct G) G n).symm
      (TauCeti.ActionGroupoid.nerveEquiv (ConjAct G) G n F') :=
    ((TauCeti.ActionGroupoid.nerveEquiv (ConjAct G) G n).symm_apply_apply F').symm
  calc
    (F'.obj (Fin.last n)).back
        = (((TauCeti.ActionGroupoid.nerveEquiv (ConjAct G) G n).symm
            (TauCeti.ActionGroupoid.nerveEquiv (ConjAct G) G n F')).obj (Fin.last n)).back :=
          congrArg (fun H : ComposableArrows _ n ↦ (H.obj (Fin.last n)).back) hF
    _ = (Fin.partialProd
          (fun k ↦ MulOpposite.op ((TauCeti.ActionGroupoid.nerveEquiv (ConjAct G) G n F').2 k))
          (Fin.last n)).unop •
          (TauCeti.ActionGroupoid.nerveEquiv (ConjAct G) G n F').1 :=
          TauCeti.ActionGroupoid.back_obj_nerveEquiv_symm _ _
    _ = cyclicHolonomy (conjActionNerveEquiv G n F) :=
          (cyclicHolonomy_closingHolonomyEquiv _).symm

/-- Initial-vertex holonomy formula: for any `n`-simplex `F` of
`nerve (ActionCategory (ConjAct G) G)`, its initial vertex `(F.obj 0).back` equals the cyclically
shifted holonomy `a₁ ⋯ aₙ a₀ = Monoid.cyclicHolonomy
((Monoid.cyclicRotation G n).symm (Monoid.conjActionNerveEquiv G n F))`. -/
theorem back_obj_zero_eq_cyclicHolonomy_symm {G : Type u} [Group G] {n : ℕ}
    (F : (CategoryTheory.nerve (CategoryTheory.ActionCategory (ConjAct G) G)) _⦋n⦌) :
    (F.obj 0).back =
      cyclicHolonomy ((cyclicRotation G n).symm (conjActionNerveEquiv G n F)) := by
  let F' : ComposableArrows (CategoryTheory.ActionCategory (ConjAct G) G) n := F
  let p := TauCeti.ActionGroupoid.nerveEquiv (ConjAct G) G n F'
  have hp0 : (F.obj 0).back = p.1 :=
    (congrArg Prod.fst (TauCeti.ActionGroupoid.nerveEquiv_apply F')).symm
  rw [hp0, ← (closingHolonomyEquiv G n).symm_apply_apply p,
    closingHolonomyEquiv_symm_fst_eq_cyclicHolonomy]
  rfl

/-- Inverse terminal-vertex holonomy formula: the terminal vertex of the action string
`((conjActionNerveEquiv G n).symm a)` associated to `a : Fin (n + 1) → G` is `cyclicHolonomy a`. -/
theorem back_obj_conjActionNerveEquiv_symm_last {G : Type u} [Group G] {n : ℕ}
    (a : (Monoid.cyclicNerve G) _⦋n⦌) :
    (((conjActionNerveEquiv G n).symm a).obj (Fin.last n)).back = cyclicHolonomy a := by
  rw [back_obj_last_eq_cyclicHolonomy, Equiv.apply_symm_apply]

/-- Inverse initial-vertex holonomy formula: the initial vertex of the action string
`((conjActionNerveEquiv G n).symm a)` associated to `a : Fin (n + 1) → G` is
`cyclicHolonomy ((cyclicRotation G n).symm a)`. -/
theorem back_obj_conjActionNerveEquiv_symm_zero {G : Type u} [Group G] {n : ℕ}
    (a : (Monoid.cyclicNerve G) _⦋n⦌) :
    (((conjActionNerveEquiv G n).symm a).obj 0).back =
      cyclicHolonomy ((cyclicRotation G n).symm a) := by
  rw [back_obj_zero_eq_cyclicHolonomy_symm, Equiv.apply_symm_apply]

private theorem hom_map_homOfLE_eq {M X : Type*} [Monoid M] [MulAction M X] {n : ℕ}
    (F : ComposableArrows (CategoryTheory.ActionCategory M X) n)
    {i i' j j' : Fin (n + 1)} (hi : i = i') (hj : j = j') (hij : i ≤ j) (hij' : i' ≤ j') :
    (F.map (homOfLE hij)).hom = (F.map (homOfLE hij')).hom := by
  subst hi hj
  rfl

private theorem nerve_δ_map_hom {M X : Type*} [Monoid M] [MulAction M X] {n : ℕ}
    (i : Fin (n + 2))
    (F : ComposableArrows (CategoryTheory.ActionCategory M X) (n + 1)) (k : Fin n) :
    (((CategoryTheory.nerve (CategoryTheory.ActionCategory M X)).δ i F :
        ComposableArrows (CategoryTheory.ActionCategory M X) n).map
      (homOfLE k.castSucc_le_succ)).hom =
      (F.map (homOfLE ((Fin.strictMono_succAbove i).monotone k.castSucc_le_succ))).hom := by
  let H : ComposableArrows (CategoryTheory.ActionCategory M X) n :=
    (CategoryTheory.nerve (CategoryTheory.ActionCategory M X)).δ i F
  have h : H.totalArrow k.castSucc k.succ k.castSucc_le_succ =
      F.totalArrow (i.succAbove k.castSucc) (i.succAbove k.succ)
        ((Fin.strictMono_succAbove i).monotone k.castSucc_le_succ) :=
    F.totalArrow_whiskerLeft
      (SimplexCategory.toCat.map (SimplexCategory.δ i)).toFunctor
      k.castSucc k.succ k.castSucc_le_succ
  rw [ComposableArrows.totalArrow_def, ComposableArrows.totalArrow_def] at h
  exact congrArg (fun t ↦ t.hom.hom) h

private theorem nerve_σ_map_hom {M X : Type*} [Monoid M] [MulAction M X] {n : ℕ}
    (j : Fin (n + 1))
    (F : ComposableArrows (CategoryTheory.ActionCategory M X) n) (k : Fin (n + 1)) :
    (((CategoryTheory.nerve (CategoryTheory.ActionCategory M X)).σ j F :
        ComposableArrows (CategoryTheory.ActionCategory M X) (n + 1)).map
      (homOfLE k.castSucc_le_succ)).hom =
      (F.map (homOfLE ((Fin.predAbove_right_monotone j) k.castSucc_le_succ))).hom := by
  let H : ComposableArrows (CategoryTheory.ActionCategory M X) (n + 1) :=
    (CategoryTheory.nerve (CategoryTheory.ActionCategory M X)).σ j F
  have h : H.totalArrow k.castSucc k.succ k.castSucc_le_succ =
      F.totalArrow (j.predAbove k.castSucc) (j.predAbove k.succ)
        ((Fin.predAbove_right_monotone j) k.castSucc_le_succ) :=
    F.totalArrow_whiskerLeft
      (SimplexCategory.toCat.map (SimplexCategory.σ j)).toFunctor
      k.castSucc k.succ k.castSucc_le_succ
  rw [ComposableArrows.totalArrow_def, ComposableArrows.totalArrow_def] at h
  exact congrArg (fun t ↦ t.hom.hom) h

private theorem nerveEquiv_δ_zero {M X : Type*} [Monoid M] [MulAction M X] {n : ℕ}
    (F : ComposableArrows (CategoryTheory.ActionCategory M X) (n + 1)) :
    TauCeti.ActionGroupoid.nerveEquiv M X n
        ((CategoryTheory.nerve (CategoryTheory.ActionCategory M X)).δ 0 F) =
      ((TauCeti.ActionGroupoid.nerveEquiv M X (n + 1) F).2 0 •
          (TauCeti.ActionGroupoid.nerveEquiv M X (n + 1) F).1,
        Fin.tail (TauCeti.ActionGroupoid.nerveEquiv M X (n + 1) F).2) := by
  let H : ComposableArrows (CategoryTheory.ActionCategory M X) n :=
    (CategoryTheory.nerve (CategoryTheory.ActionCategory M X)).δ 0 F
  change TauCeti.ActionGroupoid.nerveEquiv M X n H = _
  rw [TauCeti.ActionGroupoid.nerveEquiv_apply, TauCeti.ActionGroupoid.nerveEquiv_apply]
  refine Prod.ext ?_ (funext fun k ↦ ?_)
  · dsimp only [H]
    rw [CategoryTheory.nerve.δ_obj, ComposableArrows.back_obj_eq_smul F]
    exact congrArg (· • (F.obj 0).back) (hom_map_homOfLE_eq F rfl (by simp) _ _)
  · dsimp only [H, Fin.tail]
    rw [nerve_δ_map_hom]
    exact hom_map_homOfLE_eq F (by simp) (by simp) _ _

private theorem nerveEquiv_δ_last {M X : Type*} [Monoid M] [MulAction M X] {n : ℕ}
    (F : ComposableArrows (CategoryTheory.ActionCategory M X) (n + 1)) :
    TauCeti.ActionGroupoid.nerveEquiv M X n
        ((CategoryTheory.nerve (CategoryTheory.ActionCategory M X)).δ (Fin.last (n + 1)) F) =
      ((TauCeti.ActionGroupoid.nerveEquiv M X (n + 1) F).1,
        Fin.init (TauCeti.ActionGroupoid.nerveEquiv M X (n + 1) F).2) := by
  let H : ComposableArrows (CategoryTheory.ActionCategory M X) n :=
    (CategoryTheory.nerve (CategoryTheory.ActionCategory M X)).δ (Fin.last (n + 1)) F
  change TauCeti.ActionGroupoid.nerveEquiv M X n H = _
  rw [TauCeti.ActionGroupoid.nerveEquiv_apply, TauCeti.ActionGroupoid.nerveEquiv_apply]
  refine Prod.ext ?_ (funext fun k ↦ ?_)
  · dsimp only [H]
    rw [CategoryTheory.nerve.δ_obj, Fin.succAbove_last, Fin.castSucc_zero]
  · dsimp only [H, Fin.init]
    rw [nerve_δ_map_hom]
    exact hom_map_homOfLE_eq F (by simp) (by simp) _ _

private theorem nerveEquiv_δ_succ_castSucc {M X : Type*} [Monoid M] [MulAction M X] {n : ℕ}
    (j : Fin n) (F : ComposableArrows (CategoryTheory.ActionCategory M X) (n + 1)) :
    TauCeti.ActionGroupoid.nerveEquiv M X n
        ((CategoryTheory.nerve (CategoryTheory.ActionCategory M X)).δ j.succ.castSucc F) =
      ((TauCeti.ActionGroupoid.nerveEquiv M X (n + 1) F).1,
        Fin.contractNth j.castSucc (fun a b ↦ b * a)
          (TauCeti.ActionGroupoid.nerveEquiv M X (n + 1) F).2) := by
  let H : ComposableArrows (CategoryTheory.ActionCategory M X) n :=
    (CategoryTheory.nerve (CategoryTheory.ActionCategory M X)).δ j.succ.castSucc F
  change TauCeti.ActionGroupoid.nerveEquiv M X n H = _
  rw [TauCeti.ActionGroupoid.nerveEquiv_apply, TauCeti.ActionGroupoid.nerveEquiv_apply]
  refine Prod.ext ?_ (funext fun k ↦ ?_)
  · dsimp only [H]
    rw [CategoryTheory.nerve.δ_obj,
      Fin.succAbove_ne_zero_zero (Fin.castSucc_ne_zero_iff.mpr (Fin.succ_ne_zero j))]
  · dsimp only [H]
    rw [nerve_δ_map_hom]
    rcases lt_trichotomy k j with hkj | rfl | hkj
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ hkj]
      exact hom_map_homOfLE_eq F
        (Fin.succAbove_castSucc_of_lt j.succ k.castSucc (Fin.castSucc_lt_succ_iff.mpr hkj.le))
        ((Fin.succAbove_castSucc_of_lt j.succ k.succ (Fin.succ_lt_succ_iff.mpr hkj)).trans
          (Fin.succ_castSucc k).symm)
        _ _
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl]
      have hle : k.castSucc.castSucc ≤ k.succ.castSucc :=
        Fin.castSucc_le_castSucc_iff.mpr k.castSucc_le_succ
      rw [hom_map_homOfLE_eq F
        (Fin.succAbove_castSucc_of_lt k.succ k.castSucc k.castSucc_lt_succ)
        (Fin.succAbove_castSucc_self k.succ)
        _ (hle.trans k.succ.castSucc_le_succ), ComposableArrows.hom_map_homOfLE_succ F hle]
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ hkj]
      exact hom_map_homOfLE_eq F
        ((Fin.succAbove_castSucc_of_le j.succ k.castSucc (Fin.succ_le_castSucc_iff.mpr hkj)).trans
          (Fin.succ_castSucc k))
        (Fin.succAbove_castSucc_of_le j.succ k.succ (Fin.succ_le_succ_iff.mpr hkj.le))
        _ _

private theorem nerveEquiv_σ {M X : Type*} [Monoid M] [MulAction M X] {n : ℕ}
    (j : Fin (n + 1)) (F : ComposableArrows (CategoryTheory.ActionCategory M X) n) :
    TauCeti.ActionGroupoid.nerveEquiv M X (n + 1)
        ((CategoryTheory.nerve (CategoryTheory.ActionCategory M X)).σ j F) =
      ((TauCeti.ActionGroupoid.nerveEquiv M X n F).1,
        Fin.insertNth j 1 (TauCeti.ActionGroupoid.nerveEquiv M X n F).2) := by
  let H : ComposableArrows (CategoryTheory.ActionCategory M X) (n + 1) :=
    (CategoryTheory.nerve (CategoryTheory.ActionCategory M X)).σ j F
  change TauCeti.ActionGroupoid.nerveEquiv M X (n + 1) H = _
  rw [TauCeti.ActionGroupoid.nerveEquiv_apply, TauCeti.ActionGroupoid.nerveEquiv_apply]
  refine Prod.ext ?_ ?_
  · dsimp only [H]
    rw [CategoryTheory.nerve.σ_obj]
    exact congrArg (fun a ↦ (F.obj a).back) (by ext; rw [Fin.val_predAbove]; simp)
  · symm
    rw [Fin.insertNth_eq_iff]
    refine ⟨?_, ?_⟩
    · dsimp only [H]
      rw [nerve_σ_map_hom, hom_map_homOfLE_eq F
        (Fin.predAbove_castSucc_self j) (Fin.predAbove_succ_self j) _ (le_refl j),
        ComposableArrows.hom_map_homOfLE_refl]
    · funext k
      rw [Fin.removeNth_apply]
      dsimp only [H]
      rw [nerve_σ_map_hom]
      have h1 : j.predAbove (j.succAbove k).castSucc = k.castSucc := by
        apply Fin.ext
        rw [Fin.val_predAbove, Fin.val_castSucc, Fin.val_succAbove, Fin.val_castSucc]
        split_ifs <;> omega
      have h2 : j.predAbove (j.succAbove k).succ = k.succ := by
        apply Fin.ext
        rw [Fin.val_predAbove, Fin.val_succ, Fin.val_succAbove, Fin.val_succ]
        split_ifs <;> omega
      exact (hom_map_homOfLE_eq F h1 h2 _ _).symm

/-- `Monoid.conjActionNerveEquiv` commutes strictly with every simplicial face `δ i`
(`0 ≤ i ≤ n + 1`). -/
theorem conjActionNerveEquiv_δ {G : Type u} [Group G] {n : ℕ} (i : Fin (n + 2))
    (F : (CategoryTheory.nerve (CategoryTheory.ActionCategory (ConjAct G) G)) _⦋n + 1⦌) :
    conjActionNerveEquiv G n
        ((CategoryTheory.nerve (CategoryTheory.ActionCategory (ConjAct G) G)).δ i F) =
      (Monoid.cyclicNerve G).δ i (conjActionNerveEquiv G (n + 1) F) := by
  let F' : ComposableArrows (CategoryTheory.ActionCategory (ConjAct G) G) (n + 1) := F
  let p := TauCeti.ActionGroupoid.nerveEquiv (ConjAct G) G (n + 1) F'
  let a : Fin (n + 2) → G := closingHolonomyEquiv G (n + 1) p
  have hrhs : (Monoid.cyclicNerve G).δ i (conjActionNerveEquiv G (n + 1) F) =
      TauCeti.hochschildFace i a := Monoid.cyclicNerve_δ G i a
  rw [hrhs, conjActionNerveEquiv_apply]
  change closingHolonomyEquiv G n
      (TauCeti.ActionGroupoid.nerveEquiv (ConjAct G) G n
        ((CategoryTheory.nerve (CategoryTheory.ActionCategory (ConjAct G) G)).δ i F')) =
    TauCeti.hochschildFace i a
  induction i using Fin.lastCases with
  | last =>
    rw [nerveEquiv_δ_last F', TauCeti.hochschildFace_last]
    funext m
    cases m using Fin.cases with
    | zero =>
      rw [closingHolonomyEquiv_apply_zero, Fin.cons_zero]
      change conjArrowProd (Fin.init p.2) * p.1 =
        closingHolonomyEquiv G (n + 1) p (Fin.last (n + 1)) *
          closingHolonomyEquiv G (n + 1) p 0
      rw [← Fin.succ_last, closingHolonomyEquiv_apply_succ, closingHolonomyEquiv_apply_zero]
      change conjArrowProd (Fin.init p.2) * p.1 =
        (ConjAct.ofConjAct (p.2 (Fin.last n)))⁻¹ * (conjArrowProd p.2 * p.1)
      rw [conjArrowProd_succ_last p.2]
      simp [mul_assoc]
    | succ k =>
      rw [closingHolonomyEquiv_apply_succ, Fin.cons_succ]
      change (ConjAct.ofConjAct (Fin.init p.2 k))⁻¹ =
        closingHolonomyEquiv G (n + 1) p k.castSucc.succ
      rw [closingHolonomyEquiv_apply_succ, Fin.init]
  | cast i' =>
    cases i' using Fin.cases with
    | zero =>
      rw [TauCeti.hochschildFace_castSucc, Fin.castSucc_zero, nerveEquiv_δ_zero F']
      have ha_cons : a = Fin.cons (conjArrowProd p.2 * p.1)
          (fun k : Fin (n + 1) ↦ (ConjAct.ofConjAct (p.2 k))⁻¹) := rfl
      rw [ha_cons, Fin.contractNth_zero_cons]
      funext m
      cases m using Fin.cases with
      | zero =>
        rw [closingHolonomyEquiv_apply_zero, Fin.cons_zero]
        change conjArrowProd (Fin.tail p.2) * (p.2 0 • p.1) =
          (conjArrowProd p.2 * p.1) * (ConjAct.ofConjAct (p.2 0))⁻¹
        rw [ConjAct.smul_def, conjArrowProd_succ p.2]
        simp [mul_assoc]
      | succ k =>
        rw [closingHolonomyEquiv_apply_succ, Fin.cons_succ, Fin.tail]
        rfl
    | succ j =>
      rw [TauCeti.hochschildFace_castSucc, nerveEquiv_δ_succ_castSucc j F']
      have ha_cons : a = Fin.cons (conjArrowProd p.2 * p.1)
          (fun k : Fin (n + 1) ↦ (ConjAct.ofConjAct (p.2 k))⁻¹) := rfl
      rw [ha_cons, ← Fin.succ_castSucc, Fin.contractNth_succ_cons]
      funext m
      cases m using Fin.cases with
      | zero =>
        rw [closingHolonomyEquiv_apply_zero, Fin.cons_zero]
        change conjArrowProd (Fin.contractNth j.castSucc (fun x y ↦ y * x) p.2) * p.1 =
          conjArrowProd p.2 * p.1
        rw [conjArrowProd_contractNth_castSucc]
      | succ k =>
        rw [closingHolonomyEquiv_apply_succ, Fin.cons_succ]
        change (ConjAct.ofConjAct (Fin.contractNth j.castSucc (fun x y ↦ y * x) p.2 k))⁻¹ =
          Fin.contractNth j.castSucc (· * ·)
            (fun l : Fin (n + 1) ↦ (ConjAct.ofConjAct (p.2 l))⁻¹) k
        dsimp only [Fin.contractNth]
        split_ifs
        · rfl
        · rw [map_mul, mul_inv_rev]
        · rfl

/-- `Monoid.conjActionNerveEquiv` commutes strictly with every simplicial degeneracy `σ j`
(`0 ≤ j ≤ n`). -/
theorem conjActionNerveEquiv_σ {G : Type u} [Group G] {n : ℕ} (j : Fin (n + 1))
    (F : (CategoryTheory.nerve (CategoryTheory.ActionCategory (ConjAct G) G)) _⦋n⦌) :
    conjActionNerveEquiv G (n + 1)
        ((CategoryTheory.nerve (CategoryTheory.ActionCategory (ConjAct G) G)).σ j F) =
      (Monoid.cyclicNerve G).σ j (conjActionNerveEquiv G n F) := by
  let F' : ComposableArrows (CategoryTheory.ActionCategory (ConjAct G) G) n := F
  let p := TauCeti.ActionGroupoid.nerveEquiv (ConjAct G) G n F'
  let a : Fin (n + 1) → G := closingHolonomyEquiv G n p
  have hrhs : (Monoid.cyclicNerve G).σ j (conjActionNerveEquiv G n F) =
      Fin.insertNth j.succ 1 a :=
    (Monoid.cyclicNerve_σ G j a).trans (Monoid.cyclicDegeneracy_def j a)
  rw [hrhs, conjActionNerveEquiv_apply]
  change closingHolonomyEquiv G (n + 1)
      (TauCeti.ActionGroupoid.nerveEquiv (ConjAct G) G (n + 1)
        ((CategoryTheory.nerve (CategoryTheory.ActionCategory (ConjAct G) G)).σ j F')) =
    Fin.insertNth (α := fun _ ↦ G) j.succ 1 a
  rw [nerveEquiv_σ j F']
  have ha_cons : a = Fin.cons (conjArrowProd p.2 * p.1)
      (fun k : Fin n ↦ (ConjAct.ofConjAct (p.2 k))⁻¹) := rfl
  rw [ha_cons, Fin.insertNth_succ_cons]
  funext m
  cases m using Fin.cases with
  | zero =>
    rw [closingHolonomyEquiv_apply_zero, Fin.cons_zero]
    change conjArrowProd (Fin.insertNth j 1 p.2) * p.1 = conjArrowProd p.2 * p.1
    rw [conjArrowProd_insertNth_one]
  | succ k =>
    rw [closingHolonomyEquiv_apply_succ, Fin.cons_succ]
    revert k
    rw [← funext_iff]
    symm
    rw [Fin.insertNth_eq_iff]
    refine ⟨by simp, ?_⟩
    funext k
    rw [Fin.removeNth_apply]
    dsimp only
    rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ConjAct G)]

private theorem conjActionNerveEquiv_map {G : Type u} [Group G]
    {Δ Δ' : SimplexCategory} (f : Δ ⟶ Δ')
    (F : (CategoryTheory.nerve (CategoryTheory.ActionCategory (ConjAct G) G)).obj (op Δ')) :
    conjActionNerveEquiv G Δ.len
        ((CategoryTheory.nerve (CategoryTheory.ActionCategory (ConjAct G) G)).map f.op F) =
      (Monoid.cyclicNerve G).map f.op (conjActionNerveEquiv G Δ'.len F) := by
  let W : MorphismProperty SimplexCategory := fun A B g ↦
    ∀ x : (CategoryTheory.nerve (CategoryTheory.ActionCategory (ConjAct G) G)).obj (op B),
      conjActionNerveEquiv G A.len
          ((CategoryTheory.nerve (CategoryTheory.ActionCategory (ConjAct G) G)).map g.op x) =
        (Monoid.cyclicNerve G).map g.op (conjActionNerveEquiv G B.len x)
  have hmult : W.IsMultiplicative :=
    { id_mem A x := by
        rw [op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
        rfl
      comp_mem {A B C} g₁ g₂ hg₁ hg₂ x := by
        rw [op_comp, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
        change conjActionNerveEquiv G A.len
          ((CategoryTheory.nerve (CategoryTheory.ActionCategory (ConjAct G) G)).map g₁.op
            ((CategoryTheory.nerve (CategoryTheory.ActionCategory (ConjAct G) G)).map g₂.op x)) =
          (Monoid.cyclicNerve G).map g₁.op
            ((Monoid.cyclicNerve G).map g₂.op (conjActionNerveEquiv G C.len x))
        rw [hg₁, hg₂] }
  have hW : W = ⊤ := SimplexCategory.morphismProperty_eq_top W
    (fun i x ↦ conjActionNerveEquiv_δ i x)
    (fun j x ↦ conjActionNerveEquiv_σ j x)
  exact (hW ▸ trivial : W f) F

/-- Bundled isomorphism of simplicial sets
`nerve (ActionCategory (ConjAct G) G) ≅ Monoid.cyclicNerve G` between the nerve of the conjugation
action groupoid of a group `G` and its cyclic nerve `B^cyc_•(G)`. -/
noncomputable def conjActionNerveIso (G : Type u) [Group G] :
    CategoryTheory.nerve (CategoryTheory.ActionCategory (ConjAct G) G) ≅ Monoid.cyclicNerve G :=
  NatIso.ofComponents
    (fun Δ ↦ Equiv.toIso (conjActionNerveEquiv G Δ.unop.len))
    (fun f ↦ by
      ext F
      exact conjActionNerveEquiv_map f.unop F)

/-- In degree `n`, the forward component of `Monoid.conjActionNerveIso G` acts as
`Monoid.conjActionNerveEquiv G n`. -/
@[simp]
theorem conjActionNerveIso_hom_app_mk (G : Type u) [Group G] (n : ℕ)
    (F : (CategoryTheory.nerve (CategoryTheory.ActionCategory (ConjAct G) G)) _⦋n⦌) :
    (conjActionNerveIso G).hom.app (op ⦋n⦌) F = conjActionNerveEquiv G n F :=
  (rfl)

/-- In degree `n`, the inverse component of `Monoid.conjActionNerveIso G` acts as
`(Monoid.conjActionNerveEquiv G n).symm`. -/
@[simp]
theorem conjActionNerveIso_inv_app_mk (G : Type u) [Group G] (n : ℕ)
    (a : (Monoid.cyclicNerve G) _⦋n⦌) :
    (conjActionNerveIso G).inv.app (op ⦋n⦌) a = (conjActionNerveEquiv G n).symm a :=
  (rfl)

private theorem nerveEquiv_mapComposableArrows_map {M N X Y : Type*} [Monoid M] [Monoid N]
    [MulAction M X] [MulAction N Y] (φ : M →* N) (f : X →ₑ[φ] Y) (n : ℕ)
    (F : ComposableArrows (CategoryTheory.ActionCategory M X) n) :
    TauCeti.ActionGroupoid.nerveEquiv N Y n
        (((CategoryTheory.ActionCategory.map φ f).mapComposableArrows n).obj F) =
      (f (TauCeti.ActionGroupoid.nerveEquiv M X n F).1,
        φ ∘ (TauCeti.ActionGroupoid.nerveEquiv M X n F).2) := by
  rw [TauCeti.ActionGroupoid.nerveEquiv_apply, TauCeti.ActionGroupoid.nerveEquiv_apply]
  refine Prod.ext (CategoryTheory.ActionCategory.back_map_obj φ f (F.obj 0)) (funext fun k ↦ ?_)
  exact CategoryTheory.ActionCategory.map_map_hom φ f (F.map (homOfLE k.castSucc_le_succ))

/-- Naturality of `PaperLib.Monoid.conjActionNerveIso` with respect to group homomorphisms
`f : G →* H` expressed via `CategoryTheory.nerveMap` of `CategoryTheory.ActionCategory.map`. -/
theorem nerveMap_conjAct_comp_conjActionNerveIso {G H : Type u} [Group G] [Group H]
    (f : G →* H) :
    CategoryTheory.nerveMap
        (CategoryTheory.ActionCategory.map
          (ConjAct.toConjAct.toMonoidHom.comp (f.comp ConjAct.ofConjAct.toMonoidHom))
          (PaperLib.MonoidHom.toConjActMulActionHom f)) ≫
        (conjActionNerveIso H).hom =
      (conjActionNerveIso G).hom ≫ Monoid.cyclicNerveMap f := by
  ext Δ : 2
  induction Δ using Opposite.rec with | op Δ =>
  cases Δ using SimplexCategory.rec with | _ n =>
  ext F
  let F' : ComposableArrows (CategoryTheory.ActionCategory (ConjAct G) G) n := F
  let G' : (CategoryTheory.nerve (CategoryTheory.ActionCategory (ConjAct H) H)) _⦋n⦌ :=
    ((CategoryTheory.ActionCategory.map
        (ConjAct.toConjAct.toMonoidHom.comp (f.comp ConjAct.ofConjAct.toMonoidHom))
        (PaperLib.MonoidHom.toConjActMulActionHom f)).mapComposableArrows n).obj F'
  change conjActionNerveEquiv H n G' = f ∘ conjActionNerveEquiv G n F
  rw [conjActionNerveEquiv_apply, conjActionNerveEquiv_apply]
  have hmap := nerveEquiv_mapComposableArrows_map
    (ConjAct.toConjAct.toMonoidHom.comp (f.comp ConjAct.ofConjAct.toMonoidHom))
    (PaperLib.MonoidHom.toConjActMulActionHom f) n F'
  exact (congrArg (closingHolonomyEquiv H n) hmap).trans
    (closingHolonomyEquiv_comp f (TauCeti.ActionGroupoid.nerveEquiv (ConjAct G) G n F'))

/-- Naturality of `PaperLib.Monoid.conjActionNerveIso` phrased in terms of the bundled functor
`PaperLib.CategoryTheory.ActionCategory.conjActMap f`. -/
theorem nerveMap_conjActMap_comp_conjActionNerveIso {G H : Type u} [Group G] [Group H]
    (f : G →* H) :
    CategoryTheory.nerveMap (PaperLib.CategoryTheory.ActionCategory.conjActMap f) ≫
        (conjActionNerveIso H).hom =
      (conjActionNerveIso G).hom ≫ Monoid.cyclicNerveMap f :=
  nerveMap_conjAct_comp_conjActionNerveIso f

/-- For every group `G`, its cyclic nerve `PaperLib.Monoid.cyclicNerve G` is a Kan complex. -/
instance instKanComplexCyclicNerve (G : Type u) [Group G] :
    _root_.SSet.KanComplex (Monoid.cyclicNerve G) :=
  PaperLib.SSet.KanComplex.ofIso (conjActionNerveIso G)

end SimplicialIso

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` non-abelian witness on `Equiv.Perm (Fin 3)`: at degree `n = 1` for the
non-commuting transpositions `σ = (0 1)` and `τ = (1 2)`, the closing-holonomy shear
`closingHolonomyEquiv (Equiv.Perm (Fin 3)) 1 (σ, fun _ ↦ ConjAct.toConjAct τ)` has initial entry
`τ * σ` strictly distinct from both the base point `σ` and the reversed product `σ * τ`. -/
theorem exists_closingHolonomyEquiv_shear_perm_fin_three :
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let p : Equiv.Perm (Fin 3) × (Fin 1 → ConjAct (Equiv.Perm (Fin 3))) :=
      (σ, fun _ ↦ ConjAct.toConjAct τ)
    closingHolonomyEquiv (Equiv.Perm (Fin 3)) 1 p 0 = τ * σ ∧
      closingHolonomyEquiv (Equiv.Perm (Fin 3)) 1 p 0 ≠ σ ∧
      closingHolonomyEquiv (Equiv.Perm (Fin 3)) 1 p 0 ≠ σ * τ := by
  intro σ τ p
  have h0 : closingHolonomyEquiv (Equiv.Perm (Fin 3)) 1 p 0 = τ * σ := by
    change conjArrowProd p.2 * p.1 = τ * σ
    rw [conjArrowProd_succ, conjArrowProd_zero]
    simp [p]
  refine ⟨h0, ?_, ?_⟩
  · rw [h0]
    intro h
    have h1 := Equiv.Perm.ext_iff.mp h 2
    revert h1; decide
  · rw [h0]
    intro h
    have h0' := Equiv.Perm.ext_iff.mp h 0
    revert h0'; decide

/-- Sharpness witness for the group hypothesis in `PaperLib.Monoid.instKanComplexCyclicNerve`: on
the nontrivial commutative monoid `Multiplicative ℕ`,
`PaperLib.Monoid.cyclicNerve (Multiplicative ℕ)` is **not** a Kan complex, because the `1`-simplex
`(0, 1)` cannot admit a right inverse in a `2`-simplex filler (`1 + x = 0` has no solution in `ℕ`).
-/
theorem not_kanComplex_cyclicNerve_multiplicative_nat :
    ¬ _root_.SSet.KanComplex (Monoid.cyclicNerve (Multiplicative ℕ)) := by
  intro hKan
  let x₀ : Fin 1 → Multiplicative ℕ := fun _ ↦ Multiplicative.ofAdd (1 : ℕ)
  let edgeFun : Fin 2 → Multiplicative ℕ :=
    Fin.cons (Multiplicative.ofAdd (0 : ℕ)) (fun _ ↦ Multiplicative.ofAdd (1 : ℕ))
  have hsrc : (Monoid.cyclicNerve (Multiplicative ℕ)).δ 1 edgeFun = x₀ := by
    rw [Monoid.cyclicNerve_δ]
    funext k
    obtain rfl : k = 0 := Fin.fin_one_eq_zero k
    change TauCeti.hochschildFace (Fin.last 1) edgeFun 0 = x₀ 0
    rw [TauCeti.hochschildFace_last]
    rfl
  have htgt : (Monoid.cyclicNerve (Multiplicative ℕ)).δ 0 edgeFun = x₀ := by
    rw [Monoid.cyclicNerve_δ, ← Fin.castSucc_zero, TauCeti.hochschildFace_castSucc,
      Fin.castSucc_zero]
    funext k
    obtain rfl : k = 0 := Fin.fin_one_eq_zero k
    rfl
  let e : _root_.SSet.Edge (X := Monoid.cyclicNerve (Multiplicative ℕ)) x₀ x₀ :=
    _root_.SSet.Edge.mk edgeFun hsrc htgt
  let I := (_root_.SSet.Edge.isEquivalence_of_kanComplex e).invStruct
  let s : Fin 3 → Multiplicative ℕ := I.homInvId.simplex
  have hd₂ : (Monoid.cyclicNerve (Multiplicative ℕ)).δ 2 s = edgeFun := I.homInvId.d₂
  have hd₁ : (Monoid.cyclicNerve (Multiplicative ℕ)).δ 1 s =
      (Monoid.cyclicNerve (Multiplicative ℕ)).σ 0 x₀ := I.homInvId.d₁
  rw [Monoid.cyclicNerve_δ] at hd₂ hd₁
  rw [Monoid.cyclicNerve_σ] at hd₁
  have hd₂_at := congrFun hd₂ (Fin.succ 0)
  have hd₁_at := congrFun hd₁ 1
  have hs₁ : s 1 = Multiplicative.ofAdd (1 : ℕ) := by
    change TauCeti.hochschildFace (Fin.last 2) s (Fin.succ 0) = edgeFun (Fin.succ 0) at hd₂_at
    rw [TauCeti.hochschildFace_last, Fin.cons_succ] at hd₂_at
    exact hd₂_at
  have hprod : s 1 * s 2 = 1 := by
    change TauCeti.hochschildFace (1 : Fin 2).castSucc s 1 =
      Monoid.cyclicDegeneracy 0 x₀ 1 at hd₁_at
    rw [TauCeti.hochschildFace_castSucc, Fin.contractNth_apply_of_eq _ _ _ _ rfl] at hd₁_at
    exact hd₁_at.trans (Monoid.cyclicDegeneracy_succ_self 0 x₀)
  rw [hs₁] at hprod
  have hadd : 1 + Multiplicative.toAdd (s 2) = 0 :=
    congrArg Multiplicative.toAdd hprod
  omega

end Witnesses

end PaperLib.Monoid
