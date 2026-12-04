module

public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Hom.BoundedLattice
public import PaperLib.Algebra.Order.SkewBoolean.SkewLattice

/-!
# Noncommutative Heyting Algebras, Noncommutative Frames, and Green's $\mathcal{D}$-Functor

This module develops noncommutative Heyting algebras and complete noncommutative Heyting algebras
(noncommutative frames with a distinguished top element) on top of
`PaperLib.Algebra.Order.SkewBoolean.SkewLattice`:

- **Noncommutative Heyting algebras & structural isomorphisms**:
  `PaperLib.NoncommutativeHeytingAlgebra`,
  `PaperLib.NoncommutativeHeytingAlgebra.PrincipalCone.instHeytingAlgebra`,
  `PaperLib.NoncommutativeHeytingAlgebra.greensDQuotientHeytingAlgebra`,
  `PaperLib.NoncommutativeHeytingAlgebra.principalConeOrderIsoQuotient`,
  `PaperLib.NoncommutativeHeytingAlgebra.principalConeOrderIso`,
  `PaperLib.NoncommutativeHeytingAlgebra.principalConeOrderIso_map_himp`, and
  `PaperLib.NoncommutativeHeytingAlgebra.ofTopHeytingAlgebra`.
- **Complete noncommutative Heyting algebras & Green's $\mathcal{D}$-functor**:
  `PaperLib.CompleteNoncommutativeHeytingAlgebra`,
  `PaperLib.CompleteNoncommutativeHeytingAlgebra.PrincipalCone.instFrame`,
  `PaperLib.CompleteNoncommutativeHeytingAlgebra.greensDQuotientFrame`, `PaperLib.NcHAHom`,
  `PaperLib.NcHAEquiv`, `PaperLib.NcHACat`, `PaperLib.CompleteHeytingCat`,
  `PaperLib.NcHACat.greensDFunctor`, and `PaperLib.FlatTopSkewHeyting`.

## Main definitions

- `PaperLib.NoncommutativeHeytingAlgebra`,
  `PaperLib.NoncommutativeHeytingAlgebra.ofTopHeytingAlgebra`: noncommutative Heyting algebras
  `(H, ⊓, ⊔, ⇨, ⊥, distTop)` and construction from a Heyting structure on
  `PaperLib.SkewLattice.PrincipalCone distTop`.
- `PaperLib.NoncommutativeHeytingAlgebra.PrincipalCone.instHeytingAlgebra`,
  `PaperLib.NoncommutativeHeytingAlgebra.greensDQuotientHeytingAlgebra`,
  `PaperLib.NoncommutativeHeytingAlgebra.principalConeOrderIsoQuotient`,
  `PaperLib.NoncommutativeHeytingAlgebra.principalConeOrderIso`: principal-cone Heyting structure,
  commutative shadow $H / \mathcal{D}$, and sandwich order isomorphism between top cones.
- `PaperLib.CompleteNoncommutativeHeytingAlgebra`,
  `PaperLib.CompleteNoncommutativeHeytingAlgebra.PrincipalCone.instFrame`,
  `PaperLib.CompleteNoncommutativeHeytingAlgebra.greensDQuotientFrame`: complete noncommutative
  Heyting algebras and their frame shadows.
- `PaperLib.NcHAHom`, `PaperLib.NcHAEquiv`, `PaperLib.NcHACat`, `PaperLib.CompleteHeytingCat`,
  `PaperLib.NcHACat.greensDFunctor`, `PaperLib.FlatTopSkewHeyting`: morphisms, categories
  $\mathbf{ncHA}$ and $\mathbf{cHA}$, Green's $\mathcal{D}$-functor
  $/\mathcal{D} : \mathbf{ncHA} \to \mathbf{cHA}$, and flat-top skew lattices with non-commuting
  top elements.

## Main results

- `PaperLib.NoncommutativeHeytingAlgebra.proj_himp`,
  `PaperLib.NoncommutativeHeytingAlgebra.principalConeOrderIso_greensD`,
  `PaperLib.NoncommutativeHeytingAlgebra.principalConeOrderIso_map_himp`: Green's
  $\mathcal{D}$-projection preserves Heyting implication, and sandwiching between top principal
  cones preserves $\mathcal{D}$-classes and intertwines `⇨`.
- `PaperLib.CompleteNoncommutativeHeytingAlgebra.PrincipalCone.instFrame_toHeytingAlgebra_eq`,
  `PaperLib.CompleteNoncommutativeHeytingAlgebra.greensDQuotientFrame_toHeytingAlgebra_eq`:
  coherence of the frame Heyting algebra structures on the principal cone and commutative shadow.
- `PaperLib.NcHAHom.map_natLE`, `PaperLib.NcHAHom.map_isTopElem`,
  `PaperLib.NcHAHom.quotientLatticeHom_proj`: `PaperLib.NcHAHom` morphisms preserve the natural
  partial order and the top $\mathcal{D}$-class, and induce bounded lattice homomorphisms on
  $H / \mathcal{D}$.
- `PaperLib.FlatTopSkewHeyting.exists_noncomm_topElem`: `PaperLib.FlatTopSkewHeyting Bool`
  admits distinct non-commuting top elements.

## References

- Jonathan Leech, *Skew Boolean algebras*, Algebra Universalis (1990),
  doi:10.1007/bf01188995.
- Jonathan Leech, *Recent developments in the theory of skew lattices*, Semigroup Forum **52**
  (1996), no. 1, 7–24, doi:10.1007/bf02574077.
- Ganna Kudryavtseva, *A refinement of Stone duality to skew Boolean algebras*, Algebra Universalis
  (2012), doi:10.1007/s00012-012-0192-1.
- John M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press (1995),
  ISBN 0-19-851194-9, doi:10.1093/oso/9780198511946.001.0001.
-/

public section

namespace PaperLib

universe u

/-! ### 1. Noncommutative Heyting algebras -/

/-- A noncommutative Heyting algebra `(H, ⊓, ⊔, ⇨, ⊥, distTop)` consists of a strongly
distributive skew lattice with bottom element `⊥`, distinguished top element `distTop`, and Heyting
implication `⇨` satisfying `(NH1)`–`(NH5)` and Green's $\mathcal{D}$-compatibility. -/
class NoncommutativeHeytingAlgebra (H : Type*) extends
    StronglyDistributiveSkewLattice H where
  /-- Underlying bottom element `⊥`. -/
  toBot : Bot H := by infer_instance
  /-- Underlying Heyting implication `⇨`. -/
  toHImp : HImp H := by infer_instance
  /-- Distinguished element in the top $\mathcal{D}$-class. -/
  distTop : H
  /-- Left bottom annihilation: `⊥ ⊓ x = ⊥`. -/
  bot_inf : ∀ x : H, @Min.min H toMin (@Bot.bot H toBot) x = @Bot.bot H toBot
  /-- Right bottom annihilation: `x ⊓ ⊥ = ⊥`. -/
  inf_bot : ∀ x : H, @Min.min H toMin x (@Bot.bot H toBot) = @Bot.bot H toBot
  /-- Left bottom identity for `⊔`: `⊥ ⊔ x = x`. -/
  bot_sup : ∀ x : H, @Max.max H toMax (@Bot.bot H toBot) x = x
  /-- Right bottom identity for `⊔`: `x ⊔ ⊥ = x`. -/
  sup_bot : ∀ x : H, @Max.max H toMax x (@Bot.bot H toBot) = x
  /-- `distTop` lies in the top $\mathcal{D}$-class. -/
  isTopElem_distTop : @SkewLattice.IsTopElem H toMin distTop
  /-- `(NH1)`: `x ⇨ y = (y ⊔ (t ⊓ x ⊓ t) ⊔ y) ⇨ y`. -/
  nh1 : ∀ x y : H,
    @HImp.himp H toHImp x y =
      @HImp.himp H toHImp
        (@Max.max H toMax
          (@Max.max H toMax y
            (@Min.min H toMin (@Min.min H toMin distTop x) distTop))
          y)
        y
  /-- `(NH2)`: `x ⇨ x = x ⊔ t ⊔ x`. -/
  nh2 : ∀ x : H,
    @HImp.himp H toHImp x x =
      @Max.max H toMax (@Max.max H toMax x distTop) x
  /-- `(NH3)`: `x ⊓ (x ⇨ y) ⊓ x = x ⊓ y ⊓ x`. -/
  nh3 : ∀ x y : H,
    @Min.min H toMin (@Min.min H toMin x (@HImp.himp H toHImp x y)) x =
      @Min.min H toMin (@Min.min H toMin x y) x
  /-- `(NH4a)`: `y ⊓ (x ⇨ y) = y`. -/
  nh4_left : ∀ x y : H, @Min.min H toMin y (@HImp.himp H toHImp x y) = y
  /-- `(NH4b)`: `(x ⇨ y) ⊓ y = y`. -/
  nh4_right : ∀ x y : H, @Min.min H toMin (@HImp.himp H toHImp x y) y = y
  /-- `(NH5)`: `x ⇨ (t ⊓ (y ⊓ z) ⊓ t) = (x ⇨ (t ⊓ y ⊓ t)) ⊓ (x ⇨ (t ⊓ z ⊓ t))`. -/
  nh5 : ∀ x y z : H,
    @HImp.himp H toHImp x
      (@Min.min H toMin (@Min.min H toMin distTop (@Min.min H toMin y z)) distTop) =
      @Min.min H toMin
        (@HImp.himp H toHImp x
          (@Min.min H toMin (@Min.min H toMin distTop y) distTop))
        (@HImp.himp H toHImp x
          (@Min.min H toMin (@Min.min H toMin distTop z) distTop))
  /-- Quotient compatibility of implication with Green's $\mathcal{D}$-relation. -/
  himp_greensD_distTop : ∀ x y : H,
    @SkewLattice.GreensD H toMin
      (@HImp.himp H toHImp x y)
      (@HImp.himp H toHImp x (@Min.min H toMin (@Min.min H toMin distTop y) distTop))

/-- Underlying `Bot` of a `NoncommutativeHeytingAlgebra` (scoped to `PaperLib`). -/
@[expose, instance_reducible] def NoncommutativeHeytingAlgebra.instBot
    {H : Type*} [h : NoncommutativeHeytingAlgebra H] : Bot H :=
  h.toBot

scoped[PaperLib] attribute [instance 100] NoncommutativeHeytingAlgebra.instBot

/-- Underlying `HImp` of a `NoncommutativeHeytingAlgebra` (scoped to `PaperLib`). -/
@[expose, instance_reducible] def NoncommutativeHeytingAlgebra.instHImp
    {H : Type*} [h : NoncommutativeHeytingAlgebra H] : HImp H :=
  h.toHImp

scoped[PaperLib] attribute [instance 100] NoncommutativeHeytingAlgebra.instHImp

namespace NoncommutativeHeytingAlgebra

section Basic
variable {H : Type*} [NoncommutativeHeytingAlgebra H]

open SkewLattice
open StronglyDistributiveSkewLattice (skew_sup_inf_right skew_inf_sup_left)

@[simp, grind =] theorem bot_inf_eq (x : H) : (⊥ : H) ⊓ x = ⊥ :=
  NoncommutativeHeytingAlgebra.bot_inf x
@[simp, grind =] theorem inf_bot_eq (x : H) : x ⊓ (⊥ : H) = ⊥ :=
  NoncommutativeHeytingAlgebra.inf_bot x
@[simp, grind =] theorem bot_sup_eq (x : H) : (⊥ : H) ⊔ x = x :=
  NoncommutativeHeytingAlgebra.bot_sup x
@[simp, grind =] theorem sup_bot_eq (x : H) : x ⊔ (⊥ : H) = x :=
  NoncommutativeHeytingAlgebra.sup_bot x

/-- Every element `x` satisfies `⊥ ≤ x` in the natural order. -/
theorem bot_natLE (x : H) : NatLE ⊥ x := ⟨bot_inf_eq x, inf_bot_eq x⟩

/-- For any element `x` in the distinguished principal cone `PrincipalCone distTop`,
`x ⇨ x = distTop`. -/
theorem himp_self_of_natLE {x : H} (hx : NatLE x distTop) : x ⇨ x = distTop := by
  rw [nh2, (natLE_iff_sup.mp hx).1, (natLE_iff_sup.mp hx).2]

/-- For any `x ∈ PrincipalCone distTop`, `x ⇨ distTop = distTop`. -/
theorem himp_distTop_of_natLE {x : H} (hx : NatLE x distTop) : x ⇨ distTop = distTop := by
  have h1 : distTop ⊓ x ⊓ distTop = x := by rw [hx.2, hx.1]
  rw [nh1, h1, (natLE_iff_sup.mp hx).2, SkewLattice.sup_self distTop,
    himp_self_of_natLE (NatLE.refl distTop)]

/-- For any `x, y ∈ PrincipalCone distTop`, the Heyting implication `x ⇨ y` lies in
`PrincipalCone distTop`. -/
theorem himp_natLE_distTop {x y : H} (hx : NatLE x distTop) (hy : NatLE y distTop) :
    NatLE (x ⇨ y) distTop := by
  have hy1 : distTop ⊓ y ⊓ distTop = y := by rw [hy.2, hy.1]
  have ht1 : (distTop : H) ⊓ distTop ⊓ distTop = distTop := by
    rw [SkewLattice.inf_self distTop, SkewLattice.inf_self distTop]
  have hright : (x ⇨ y) ⊓ distTop = x ⇨ y := by
    have h5 := nh5 x y distTop
    rw [hy.1, hy1, ht1, himp_distTop_of_natLE hx] at h5
    exact h5.symm
  have hleft : distTop ⊓ (x ⇨ y) = x ⇨ y := by
    have h5 := nh5 x distTop y
    rw [hy.2, hy.1, ht1, himp_distTop_of_natLE hx, hy1] at h5
    exact h5.symm
  exact ⟨hright, hleft⟩

/-- Principal-cone Heyting algebra: `(distTop_↓, ⊓, ⊔, ⇨, ⊥, distTop)` is a `HeytingAlgebra`. -/
instance PrincipalCone.instHeytingAlgebra :
    HeytingAlgebra (PrincipalCone (distTop : H)) where
  __ := PrincipalCone.instDistribLattice (distTop : H)
  top := ⟨distTop, NatLE.refl distTop⟩
  le_top u := u.2
  bot := ⟨⊥, bot_natLE distTop⟩
  bot_le u := bot_natLE u.1
  himp u v := ⟨u.1 ⇨ v.1, himp_natLE_distTop u.2 v.2⟩
  compl u := ⟨u.1 ⇨ ⊥, himp_natLE_distTop u.2 (bot_natLE distTop)⟩
  himp_bot _ := rfl
  le_himp_iff u v w := by
    change NatLE u.1 (v.1 ⇨ w.1) ↔ NatLE (u.1 ⊓ v.1) w.1
    have hvw : NatLE (v.1 ⇨ w.1) distTop := himp_natLE_distTop v.2 w.2
    constructor
    · intro huv
      have h1 : u.1 ⊓ v.1 = (u.1 ⊓ (v.1 ⇨ w.1)) ⊓ v.1 := by rw [huv.1]
      have h2 : (v.1 ⇨ w.1) ⊓ v.1 = v.1 ⊓ (v.1 ⇨ w.1) := inf_comm_of_natLE hvw v.2
      have h3 : v.1 ⊓ (v.1 ⇨ w.1) = v.1 ⊓ w.1 := by
        have hnh3 := nh3 v.1 w.1
        have hl : (v.1 ⊓ (v.1 ⇨ w.1)) ⊓ v.1 = v.1 ⊓ (v.1 ⇨ w.1) := by
          calc (v.1 ⊓ (v.1 ⇨ w.1)) ⊓ v.1
              = v.1 ⊓ ((v.1 ⇨ w.1) ⊓ v.1) := skew_inf_assoc v.1 (v.1 ⇨ w.1) v.1
            _ = v.1 ⊓ (v.1 ⊓ (v.1 ⇨ w.1)) :=
              congrArg (v.1 ⊓ ·) (inf_comm_of_natLE hvw v.2)
            _ = (v.1 ⊓ v.1) ⊓ (v.1 ⇨ w.1) := (skew_inf_assoc v.1 v.1 (v.1 ⇨ w.1)).symm
            _ = v.1 ⊓ (v.1 ⇨ w.1) := congrArg (· ⊓ (v.1 ⇨ w.1)) (SkewLattice.inf_self v.1)
        have hr : (v.1 ⊓ w.1) ⊓ v.1 = v.1 ⊓ w.1 := by
          calc (v.1 ⊓ w.1) ⊓ v.1
              = v.1 ⊓ (w.1 ⊓ v.1) := skew_inf_assoc v.1 w.1 v.1
            _ = v.1 ⊓ (v.1 ⊓ w.1) := congrArg (v.1 ⊓ ·) (inf_comm_of_natLE w.2 v.2)
            _ = (v.1 ⊓ v.1) ⊓ w.1 := (skew_inf_assoc v.1 v.1 w.1).symm
            _ = v.1 ⊓ w.1 := congrArg (· ⊓ w.1) (SkewLattice.inf_self v.1)
        exact hl.symm.trans (hnh3.trans hr)
      have heq : u.1 ⊓ v.1 = u.1 ⊓ (v.1 ⊓ w.1) := by rw [h1, skew_inf_assoc, h2, h3]
      have hle : (u.1 ⊓ v.1) ⊓ w.1 = u.1 ⊓ v.1 := by
        rw [heq, skew_inf_assoc, skew_inf_assoc, SkewLattice.inf_self]
      have huvw : NatLE (u.1 ⊓ v.1) distTop :=
        ⟨by rw [skew_inf_assoc, v.2.1], by rw [← skew_inf_assoc, u.2.2]⟩
      exact ⟨hle, (inf_comm_of_natLE w.2 huvw).trans hle⟩
    · intro huvw
      have huw : u.1 ⊓ v.1 = (u.1 ⊓ v.1) ⊓ w.1 := huvw.1.symm
      have hv_proj : distTop ⊓ v.1 ⊓ distTop = v.1 := by rw [v.2.2, v.2.1]
      have h5a := nh5 v.1 (u.1 ⊓ v.1) w.1
      have h5b := nh5 v.1 u.1 v.1
      have huv_proj : distTop ⊓ (u.1 ⊓ v.1) ⊓ distTop = u.1 ⊓ v.1 := by
        rw [← skew_inf_assoc, u.2.2, skew_inf_assoc, v.2.1]
      have hu_proj : distTop ⊓ u.1 ⊓ distTop = u.1 := by rw [u.2.2, u.2.1]
      have hw_proj : distTop ⊓ w.1 ⊓ distTop = w.1 := by rw [w.2.2, w.2.1]
      have huw_proj : distTop ⊓ (u.1 ⊓ v.1 ⊓ w.1) ⊓ distTop = u.1 ⊓ v.1 := by
        rw [← huw, huv_proj]
      rw [huv_proj, hu_proj, hv_proj, himp_self_of_natLE v.2,
        (himp_natLE_distTop v.2 u.2).1] at h5b
      rw [huw_proj, huv_proj, hw_proj, h5b] at h5a
      have hu_le_vu : NatLE u.1 (v.1 ⇨ u.1) :=
        ⟨nh4_left v.1 u.1, nh4_right v.1 u.1⟩
      have hle : u.1 ⊓ (v.1 ⇨ w.1) = u.1 := by
        calc u.1 ⊓ (v.1 ⇨ w.1) = (u.1 ⊓ (v.1 ⇨ u.1)) ⊓ (v.1 ⇨ w.1) := by rw [hu_le_vu.1]
          _ = u.1 ⊓ ((v.1 ⇨ u.1) ⊓ (v.1 ⇨ w.1)) := by rw [skew_inf_assoc]
          _ = u.1 ⊓ (v.1 ⇨ u.1) := by rw [← h5a]
          _ = u.1 := hu_le_vu.1
      exact ⟨hle, (inf_comm_of_natLE hvw u.2).trans hle⟩

@[simp, grind =] theorem PrincipalCone.coe_top :
    (⊤ : PrincipalCone (distTop : H)).1 = distTop := rfl
@[simp, grind =] theorem PrincipalCone.coe_bot :
    (⊥ : PrincipalCone (distTop : H)).1 = ⊥ := rfl
@[simp, grind =] theorem PrincipalCone.coe_himp (u v : PrincipalCone (distTop : H)) :
    (u ⇨ v).1 = u.1 ⇨ v.1 := rfl

end Basic

/-- Canonical order isomorphism `PrincipalCone distTop ≃o SkewLattice.Quotient H` identifying the
distinguished principal cone $t_\downarrow$ with the commutative shadow $H / \mathcal{D}$. -/
@[expose] def principalConeOrderIsoQuotient (H : Type*) [NoncommutativeHeytingAlgebra H] :
    SkewLattice.PrincipalCone (distTop : H) ≃o SkewLattice.Quotient H where
  toFun u := SkewLattice.proj u.1
  invFun q := _root_.Quotient.liftOn q (SkewLattice.sandwichCone (distTop : H))
    (fun x y hxy ↦ Subtype.ext <| by
      have hd : SkewLattice.GreensD (distTop ⊓ x ⊓ distTop) (distTop ⊓ y ⊓ distTop) :=
        SkewLattice.greensD_trans (SkewLattice.greensD_sandwichCone isTopElem_distTop x)
          (SkewLattice.greensD_trans hxy
            (SkewLattice.greensD_symm (SkewLattice.greensD_sandwichCone isTopElem_distTop y)))
      exact SkewLattice.eq_of_greensD_of_comm hd
        (SkewLattice.inf_comm_of_natLE (SkewLattice.sandwichCone distTop x).2
          (SkewLattice.sandwichCone distTop y).2))
  left_inv u := Subtype.ext <| by change distTop ⊓ u.1 ⊓ distTop = u.1; rw [u.2.2, u.2.1]
  right_inv q := by
    induction q using SkewLattice.Quotient.ind with
    | h x =>
      exact SkewLattice.proj_eq_iff.mpr
        (SkewLattice.greensD_sandwichCone isTopElem_distTop x)
  map_rel_iff' {u v} := by
    constructor
    · intro h
      have hd : SkewLattice.GreensD (u.1 ⊓ v.1) u.1 := SkewLattice.proj_le_iff.mp h
      have huv : SkewLattice.NatLE (u.1 ⊓ v.1) distTop :=
        ⟨by rw [SkewLattice.skew_inf_assoc, v.2.1],
          by rw [← SkewLattice.skew_inf_assoc, u.2.2]⟩
      have heq : u.1 ⊓ v.1 = u.1 :=
        SkewLattice.eq_of_greensD_of_comm hd (SkewLattice.inf_comm_of_natLE huv u.2)
      exact ⟨heq, (SkewLattice.inf_comm_of_natLE v.2 u.2).trans heq⟩
    · exact SkewLattice.proj_mono

section Basic
variable {H : Type*} [NoncommutativeHeytingAlgebra H]

open SkewLattice
open StronglyDistributiveSkewLattice (skew_sup_inf_right skew_inf_sup_left)

/-- The commutative shadow $H / \mathcal{D}$ carries a canonical `HeytingAlgebra` structure,
making `principalConeOrderIsoQuotient H` an isomorphism of Heyting algebras. -/
instance greensDQuotientHeytingAlgebra : HeytingAlgebra (SkewLattice.Quotient H) where
  __ := SkewLattice.Quotient.instDistribLattice
  top := proj distTop
  le_top q := by
    induction q using SkewLattice.Quotient.ind with
    | h x =>
      rw [proj_le_iff]
      refine ⟨?_, ?_⟩
      · calc ((x ⊓ distTop) ⊓ x) ⊓ (x ⊓ distTop)
            = x ⊓ (x ⊓ distTop) := congrArg (· ⊓ (x ⊓ distTop)) (isTopElem_distTop x)
          _ = (x ⊓ x) ⊓ distTop := (skew_inf_assoc x x distTop).symm
          _ = x ⊓ distTop := congrArg (· ⊓ distTop) (SkewLattice.inf_self x)
      · calc (x ⊓ (x ⊓ distTop)) ⊓ x
            = ((x ⊓ x) ⊓ distTop) ⊓ x :=
              congrArg (· ⊓ x) (skew_inf_assoc x x distTop).symm
          _ = x ⊓ distTop ⊓ x := congrArg (· ⊓ distTop ⊓ x) (SkewLattice.inf_self x)
          _ = x := isTopElem_distTop x
  bot := proj ⊥
  bot_le q := by
    induction q using SkewLattice.Quotient.ind with
    | h x =>
      rw [proj_le_iff, bot_inf_eq]
      exact greensD_refl ⊥
  himp q₁ q₂ := principalConeOrderIsoQuotient H
    ((principalConeOrderIsoQuotient H).symm q₁ ⇨ (principalConeOrderIsoQuotient H).symm q₂)
  compl q := principalConeOrderIsoQuotient H ((principalConeOrderIsoQuotient H).symm q)ᶜ
  himp_bot q := by
    have hbot : (principalConeOrderIsoQuotient H).symm (proj (⊥ : H)) = ⊥ :=
      Subtype.ext (by
        change distTop ⊓ (⊥ : H) ⊓ distTop = ⊥
        rw [inf_bot_eq, bot_inf_eq])
    rw [hbot, himp_bot]
  le_himp_iff q₁ q₂ q₃ := by
    let e := principalConeOrderIsoQuotient H
    change q₁ ≤ e (e.symm q₂ ⇨ e.symm q₃) ↔ q₁ ⊓ q₂ ≤ q₃
    rw [← e.symm_apply_le, le_himp_iff, ← map_inf, e.symm_apply_le, OrderIso.apply_symm_apply]

@[simp, grind =] theorem proj_top : proj (distTop : H) = ⊤ := rfl
@[simp, grind =] theorem proj_bot : proj (⊥ : H) = ⊥ := rfl

@[simp, grind =] theorem proj_himp (x y : H) : proj (x ⇨ y) = proj x ⇨ proj y := by
  let e := principalConeOrderIsoQuotient H
  change proj (x ⇨ y) = e (e.symm (proj x) ⇨ e.symm (proj y))
  apply proj_eq_iff.mpr
  have hd : GreensD (distTop ⊓ (x ⇨ y) ⊓ distTop)
      ((distTop ⊓ x ⊓ distTop) ⇨ (distTop ⊓ y ⊓ distTop)) := by
    have h1' : (distTop ⊓ x ⊓ distTop) ⇨ (distTop ⊓ y ⊓ distTop) =
        x ⇨ (distTop ⊓ y ⊓ distTop) := by
      have hsx : distTop ⊓ (distTop ⊓ x ⊓ distTop) ⊓ distTop = distTop ⊓ x ⊓ distTop := by
        rw [← skew_inf_assoc, ← skew_inf_assoc, SkewLattice.inf_self,
          skew_inf_assoc, SkewLattice.inf_self]
      rw [nh1 (distTop ⊓ x ⊓ distTop), hsx, ← nh1 x]
    rw [h1']
    exact greensD_trans (greensD_sandwichCone isTopElem_distTop (x ⇨ y))
      (himp_greensD_distTop x y)
  have heq : sandwichCone distTop (x ⇨ y) =
      sandwichCone distTop x ⇨ sandwichCone distTop y :=
    Subtype.ext <| eq_of_greensD_of_comm hd
      (inf_comm_of_natLE (sandwichCone distTop (x ⇨ y)).2
        (himp_natLE_distTop (sandwichCone distTop x).2 (sandwichCone distTop y).2))
  have hval : (e.symm (proj x) ⇨ e.symm (proj y)).1 =
      distTop ⊓ (x ⇨ y) ⊓ distTop := congrArg Subtype.val heq.symm
  rw [hval]
  exact greensD_symm (greensD_sandwichCone isTopElem_distTop (x ⇨ y))

/-- Order isomorphism `PrincipalCone distTop ≃o PrincipalCone t'` for any top element `t'`,
preserving Green's $\mathcal{D}$-relation and intertwining `⇨` with `u, v ↦ t' ⊓ (u ⇨ v) ⊓ t'`. -/
@[expose] def principalConeOrderIso {t' : H} (ht' : IsTopElem t') :
    PrincipalCone (distTop : H) ≃o PrincipalCone t' :=
  principalConeOrderIsoOfTop isTopElem_distTop ht'

theorem principalConeOrderIso_greensD {t' : H} (ht' : IsTopElem t')
    (u : PrincipalCone (distTop : H)) :
    GreensD u.1 (principalConeOrderIso ht' u).1 :=
  greensD_symm (greensD_sandwichCone ht' u.1)

theorem principalConeOrderIso_map_himp {t' : H} (ht' : IsTopElem t')
    (u v : PrincipalCone (distTop : H)) :
    (principalConeOrderIso ht' (u ⇨ v)).1 =
      t' ⊓ ((principalConeOrderIso ht' u).1 ⇨ (principalConeOrderIso ht' v).1) ⊓ t' := by
  have hd : GreensD ((principalConeOrderIso ht' u).1 ⇨ (principalConeOrderIso ht' v).1)
      (u.1 ⇨ v.1) := by
    rw [← proj_eq_iff, proj_himp, proj_himp,
      proj_eq_iff.mpr (greensD_symm (principalConeOrderIso_greensD ht' u)),
      proj_eq_iff.mpr (greensD_symm (principalConeOrderIso_greensD ht' v))]
  have hd2 := greensD_trans (greensD_sandwichCone ht' _)
    (greensD_trans hd (principalConeOrderIso_greensD ht' (u ⇨ v)))
  exact (eq_of_greensD_of_comm hd2
    (inf_comm_of_natLE (sandwichCone t' _).2 (principalConeOrderIso ht' (u ⇨ v)).2)).symm

end Basic

section Construction
open SkewLattice
open StronglyDistributiveSkewLattice (skew_sup_inf_right skew_inf_sup_left)

/-- Transfer a `HeytingAlgebra` structure along an order isomorphism `e : PrincipalCone t ≃o α`,
keeping the underlying skew-lattice `⊓` and `⊔` on `PrincipalCone t` definitionally unchanged. -/
@[expose, instance_reducible]
def PrincipalCone.heytingAlgebraOfOrderIso {H : Type*} [StronglyDistributiveSkewLattice H]
    {t : H} {α : Type*} [HeytingAlgebra α] (e : PrincipalCone t ≃o α) :
    HeytingAlgebra (PrincipalCone t) where
  __ := PrincipalCone.instDistribLattice t
  top := e.symm ⊤
  le_top u := by
    rw [← e.symm_apply_apply u, e.symm.map_rel_iff]
    exact le_top
  bot := e.symm ⊥
  bot_le u := by
    rw [← e.symm_apply_apply u, e.symm.map_rel_iff]
    exact bot_le
  himp u v := e.symm (e u ⇨ e v)
  compl u := e.symm (e u)ᶜ
  himp_bot u := by
    rw [e.apply_symm_apply, himp_bot]
  le_himp_iff u v w := by
    change u ≤ e.symm (e v ⇨ e w) ↔ u ⊓ v ≤ w
    rw [← e.map_rel_iff, e.apply_symm_apply, le_himp_iff, ← map_inf, e.map_rel_iff]

/-- Construct a `NoncommutativeHeytingAlgebra H` from a `StronglyDistributiveSkewLattice H`
with bottom `⊥`, distinguished top element `distTop`, and a `HeytingAlgebra` on
`PrincipalCone distTop`. -/
@[expose, instance_reducible]
def ofTopHeytingAlgebra {H : Type*} [StronglyDistributiveSkewLattice H] [Bot H]
    (distTop : H) (bot_inf : ∀ x : H, ⊥ ⊓ x = ⊥) (inf_bot : ∀ x : H, x ⊓ ⊥ = ⊥)
    (bot_sup : ∀ x : H, ⊥ ⊔ x = x) (sup_bot : ∀ x : H, x ⊔ ⊥ = x)
    (isTopElem_distTop : IsTopElem distTop)
    (coneHA : HeytingAlgebra (PrincipalCone distTop))
    (cone_inf : ∀ u v : PrincipalCone distTop, (@min _ coneHA.toMin u v).1 = u.1 ⊓ v.1)
    (cone_sup : ∀ u v : PrincipalCone distTop, (@max _ coneHA.toMax u v).1 = u.1 ⊔ v.1)
    (cone_top : (@Top.top _ coneHA.toTop).1 = distTop) :
    NoncommutativeHeytingAlgebra H where
  toBot := inferInstance
  toHImp := ⟨fun x y ↦
    y ⊔ (@HImp.himp _ coneHA.toHImp (sandwichCone distTop x) (sandwichCone distTop y)).1 ⊔ y⟩
  distTop := distTop
  bot_inf := bot_inf
  inf_bot := inf_bot
  bot_sup := bot_sup
  sup_bot := sup_bot
  isTopElem_distTop := isTopElem_distTop
  nh1 x y := by
    let : HeytingAlgebra (PrincipalCone distTop) := coneHA
    have hs : sandwichCone distTop (y ⊔ (distTop ⊓ x ⊓ distTop) ⊔ y) =
        sandwichCone distTop y ⊔ sandwichCone distTop x := by
      apply Subtype.ext
      have hd : GreensD (distTop ⊓ (y ⊔ (distTop ⊓ x ⊓ distTop) ⊔ y) ⊓ distTop)
          ((sandwichCone distTop y ⊔ sandwichCone distTop x).1) := by
        rw [cone_sup]
        have h1 := greensD_sandwichCone isTopElem_distTop (y ⊔ (distTop ⊓ x ⊓ distTop) ⊔ y)
        have h2 : GreensD (y ⊔ (distTop ⊓ x ⊓ distTop) ⊔ y)
            ((distTop ⊓ y ⊓ distTop) ⊔ (distTop ⊓ x ⊓ distTop)) := by
          have hya := greensD_symm (greensD_sandwichCone isTopElem_distTop y)
          have h1' : GreensD (y ⊔ (distTop ⊓ x ⊓ distTop) ⊔ y)
              ((distTop ⊓ y ⊓ distTop) ⊔ (distTop ⊓ x ⊓ distTop) ⊔ (distTop ⊓ y ⊓ distTop)) :=
            greensD_sup (greensD_sup_right hya _) hya
          have h2' : ((distTop ⊓ y ⊓ distTop) ⊔ (distTop ⊓ x ⊓ distTop)) ⊔
              (distTop ⊓ y ⊓ distTop) =
              (distTop ⊓ y ⊓ distTop) ⊔ (distTop ⊓ x ⊓ distTop) := by
            have hc := sup_comm_of_natLE (sandwichCone distTop y).2 (sandwichCone distTop x).2
            rw [sandwichCone_coe, sandwichCone_coe] at hc
            rw [hc, skew_sup_assoc, SkewLattice.sup_self]
          rwa [h2'] at h1'
        exact greensD_trans h1 h2
      exact eq_of_greensD_of_comm hd
        (inf_comm_of_natLE (sandwichCone distTop _).2
          (sandwichCone distTop y ⊔ sandwichCone distTop x).2)
    have hh : (sandwichCone distTop y ⊔ sandwichCone distTop x) ⇨ sandwichCone distTop y =
        sandwichCone distTop x ⇨ sandwichCone distTop y := by
      apply le_antisymm
      · exact himp_le_himp_right le_sup_right
      · rw [le_himp_iff, inf_comm, ← le_himp_iff]
        exact sup_le (le_himp_iff.mpr inf_le_left)
          (le_himp_iff.mpr ((le_of_eq (inf_comm _ _)).trans (le_himp_iff.mp le_rfl)))
    change y ⊔ ((sandwichCone distTop x ⇨ sandwichCone distTop y).1) ⊔ y =
      y ⊔ ((sandwichCone distTop (y ⊔ (distTop ⊓ x ⊓ distTop) ⊔ y) ⇨
        sandwichCone distTop y).1) ⊔ y
    rw [hs, hh]
  nh2 x := by
    let : HeytingAlgebra (PrincipalCone distTop) := coneHA
    have htop : (sandwichCone distTop x ⇨ sandwichCone distTop x).1 = distTop := by
      rw [himp_self, cone_top]
    change x ⊔ ((sandwichCone distTop x ⇨ sandwichCone distTop x).1) ⊔ x = x ⊔ distTop ⊔ x
    rw [htop]
  nh3 x y := by
    let : HeytingAlgebra (PrincipalCone distTop) := coneHA
    let h := sandwichCone distTop x ⇨ sandwichCone distTop y
    have hle : sandwichCone distTop x ⊓ h = sandwichCone distTop x ⊓ sandwichCone distTop y :=
      inf_himp_self _ _
    have hval : (distTop ⊓ x ⊓ distTop) ⊓ h.1 =
        (distTop ⊓ x ⊓ distTop) ⊓ (distTop ⊓ y ⊓ distTop) := by
      have := congrArg Subtype.val hle
      rwa [cone_inf, cone_inf] at this
    have hx_h : x ⊓ h.1 ⊓ x = x ⊓ y ⊓ x := by
      have hp : proj (x ⊓ h.1 ⊓ x) = proj (x ⊓ y ⊓ x) := by
        rw [proj_inf, proj_inf, proj_inf, proj_inf,
          ← proj_eq_iff.mpr (greensD_sandwichCone isTopElem_distTop x),
          ← proj_eq_iff.mpr (greensD_sandwichCone isTopElem_distTop y),
          ← proj_inf, ← proj_inf, hval, proj_inf, proj_inf]
      have h1 : NatLE (x ⊓ h.1 ⊓ x) x := by
        refine ⟨by rw [skew_inf_assoc, SkewLattice.inf_self], ?_⟩
        calc x ⊓ ((x ⊓ h.1) ⊓ x) = (x ⊓ (x ⊓ h.1)) ⊓ x := (skew_inf_assoc x (x ⊓ h.1) x).symm
          _ = ((x ⊓ x) ⊓ h.1) ⊓ x := congrArg (· ⊓ x) (skew_inf_assoc x x h.1).symm
          _ = x ⊓ h.1 ⊓ x := congrArg (· ⊓ h.1 ⊓ x) (SkewLattice.inf_self x)
      have h2 : NatLE (x ⊓ y ⊓ x) x := by
        refine ⟨by rw [skew_inf_assoc, SkewLattice.inf_self], ?_⟩
        calc x ⊓ ((x ⊓ y) ⊓ x) = (x ⊓ (x ⊓ y)) ⊓ x := (skew_inf_assoc x (x ⊓ y) x).symm
          _ = ((x ⊓ x) ⊓ y) ⊓ x := congrArg (· ⊓ x) (skew_inf_assoc x x y).symm
          _ = x ⊓ y ⊓ x := congrArg (· ⊓ y ⊓ x) (SkewLattice.inf_self x)
      exact eq_of_greensD_of_comm (proj_eq_iff.mp hp) (inf_comm_of_natLE h1 h2)
    change x ⊓ (y ⊔ h.1 ⊔ y) ⊓ x = x ⊓ y ⊓ x
    calc x ⊓ (y ⊔ h.1 ⊔ y) ⊓ x
        = ((x ⊓ y) ⊔ (x ⊓ h.1) ⊔ (x ⊓ y)) ⊓ x := by
          rw [skew_inf_sup_left, skew_inf_sup_left]
      _ = (x ⊓ y ⊓ x) ⊔ (x ⊓ h.1 ⊓ x) ⊔ (x ⊓ y ⊓ x) := by
          rw [skew_sup_inf_right, skew_sup_inf_right]
      _ = x ⊓ y ⊓ x := by rw [hx_h, SkewLattice.sup_self, SkewLattice.sup_self]
  nh4_left x y := by
    change y ⊓ (y ⊔ _ ⊔ y) = y
    rw [skew_sup_assoc, skew_inf_sup_self_left]
  nh4_right x y := skew_sup_inf_self_right _ _
  nh5 x y z := by
    let : HeytingAlgebra (PrincipalCone distTop) := coneHA
    have hs : ∀ w : H, sandwichCone distTop (distTop ⊓ w ⊓ distTop) = sandwichCone distTop w :=
      fun w ↦ Subtype.ext <| by
        change distTop ⊓ (distTop ⊓ w ⊓ distTop) ⊓ distTop = distTop ⊓ w ⊓ distTop
        rw [← skew_inf_assoc, ← skew_inf_assoc, SkewLattice.inf_self,
          skew_inf_assoc, SkewLattice.inf_self]
    have hinf : sandwichCone distTop (y ⊓ z) = sandwichCone distTop y ⊓ sandwichCone distTop z :=
      Subtype.ext <| by
        rw [cone_inf]
        have hcone_inf :
            NatLE ((sandwichCone distTop y).1 ⊓ (sandwichCone distTop z).1) distTop := by
          rw [← cone_inf]
          exact (sandwichCone distTop y ⊓ sandwichCone distTop z).2
        exact eq_of_greensD_of_comm
          (greensD_trans (greensD_sandwichCone isTopElem_distTop (y ⊓ z))
            (greensD_inf (greensD_symm (greensD_sandwichCone isTopElem_distTop y))
              (greensD_symm (greensD_sandwichCone isTopElem_distTop z))))
          (inf_comm_of_natLE (sandwichCone distTop _).2 hcone_inf)
    have hcollapse : ∀ w : H,
        (distTop ⊓ w ⊓ distTop) ⊔ (sandwichCone distTop x ⇨ sandwichCone distTop w).1 ⊔
          (distTop ⊓ w ⊓ distTop) = (sandwichCone distTop x ⇨ sandwichCone distTop w).1 := by
      intro w
      let u := sandwichCone distTop w
      let v := sandwichCone distTop x ⇨ u
      have huv : u ≤ v := le_himp_iff.mpr inf_le_left
      have huv_nat : NatLE u.1 v.1 := by
        have heq : (u ⊓ v).1 = u.1 := congrArg Subtype.val (inf_of_le_left huv)
        rw [cone_inf] at heq
        exact ⟨heq, (inf_comm_of_natLE v.2 u.2).trans heq⟩
      have hsup1 := natLE_iff_sup.mp huv_nat
      change u.1 ⊔ v.1 ⊔ u.1 = v.1
      rw [hsup1.1, hsup1.2]
    have hhimp_inf : (sandwichCone distTop x ⇨
          (sandwichCone distTop y ⊓ sandwichCone distTop z)) =
        (sandwichCone distTop x ⇨ sandwichCone distTop y) ⊓
          (sandwichCone distTop x ⇨ sandwichCone distTop z) := by
      apply le_antisymm
      · exact le_inf (himp_le_himp_left inf_le_left) (himp_le_himp_left inf_le_right)
      · rw [le_himp_iff]
        exact le_inf (le_himp_iff.mp inf_le_left) (le_himp_iff.mp inf_le_right)
    change (distTop ⊓ (y ⊓ z) ⊓ distTop) ⊔
        (sandwichCone distTop x ⇨ sandwichCone distTop (distTop ⊓ (y ⊓ z) ⊓ distTop)).1 ⊔
        (distTop ⊓ (y ⊓ z) ⊓ distTop) =
      ((distTop ⊓ y ⊓ distTop) ⊔
        (sandwichCone distTop x ⇨ sandwichCone distTop (distTop ⊓ y ⊓ distTop)).1 ⊔
        (distTop ⊓ y ⊓ distTop)) ⊓
      ((distTop ⊓ z ⊓ distTop) ⊔
        (sandwichCone distTop x ⇨ sandwichCone distTop (distTop ⊓ z ⊓ distTop)).1 ⊔
        (distTop ⊓ z ⊓ distTop))
    rw [hs, hs, hs, hcollapse (y ⊓ z), hcollapse y, hcollapse z, hinf, hhimp_inf, cone_inf]
  himp_greensD_distTop x y := by
    let : HeytingAlgebra (PrincipalCone distTop) := coneHA
    have hs : sandwichCone distTop (distTop ⊓ y ⊓ distTop) = sandwichCone distTop y :=
      Subtype.ext <| by
        change distTop ⊓ (distTop ⊓ y ⊓ distTop) ⊓ distTop = distTop ⊓ y ⊓ distTop
        rw [← skew_inf_assoc, ← skew_inf_assoc, SkewLattice.inf_self,
          skew_inf_assoc, SkewLattice.inf_self]
    let u := sandwichCone distTop y
    let v := sandwichCone distTop x ⇨ u
    have huv : u ≤ v := le_himp_iff.mpr inf_le_left
    have huv_nat : NatLE u.1 v.1 := by
      have heq : (u ⊓ v).1 = u.1 := congrArg Subtype.val (inf_of_le_left huv)
      rw [cone_inf] at heq
      exact ⟨heq, (inf_comm_of_natLE v.2 u.2).trans heq⟩
    have hsup1 := natLE_iff_sup.mp huv_nat
    have hcollapse : (distTop ⊓ y ⊓ distTop) ⊔ v.1 ⊔ (distTop ⊓ y ⊓ distTop) = v.1 := by
      change u.1 ⊔ v.1 ⊔ u.1 = v.1
      rw [hsup1.1, hsup1.2]
    change GreensD (y ⊔ v.1 ⊔ y)
      ((distTop ⊓ y ⊓ distTop) ⊔ (sandwichCone distTop x ⇨
        sandwichCone distTop (distTop ⊓ y ⊓ distTop)).1 ⊔ (distTop ⊓ y ⊓ distTop))
    rw [hs, hcollapse]
    have h1 := greensD_sup (greensD_sup_right (greensD_sandwichCone isTopElem_distTop y) v.1)
      (greensD_sandwichCone isTopElem_distTop y)
    rw [hcollapse] at h1
    exact greensD_symm h1

end Construction
end NoncommutativeHeytingAlgebra

/-! ### 2. Complete noncommutative Heyting algebras and Green's $\mathcal{D}$-functor -/

/-- A complete noncommutative Heyting algebra (noncommutative frame with distinguished top element)
is a noncommutative Heyting algebra in which every commuting subset admits suprema and infima in
the natural order `SkewLattice.NatLE`, satisfying the two-sided infinite distributive laws. -/
class CompleteNoncommutativeHeytingAlgebra (H : Type*) extends NoncommutativeHeytingAlgebra H where
  /-- Supremum of a commuting subset in the natural partial order. -/
  cSup : Set H → H
  /-- Infimum of a commuting subset in the natural partial order. -/
  cInf : Set H → H
  /-- `cSup s` is the least upper bound of `s` with respect to `SkewLattice.NatLE`. -/
  isLUB_cSup : ∀ {s : Set H}, SkewLattice.Commuting s →
    @IsLUB H (SkewLattice.toPartialOrder H).toLE s (cSup s)
  /-- `cInf s` is the greatest lower bound of a nonempty commuting subset `s` with respect to
  `SkewLattice.NatLE`. -/
  isGLB_cInf : ∀ {s : Set H}, s.Nonempty → SkewLattice.Commuting s →
    @IsGLB H (SkewLattice.toPartialOrder H).toLE s (cInf s)
  /-- Right infinite distributivity over commuting suprema. -/
  cSup_inf_right : ∀ {s : Set H} (y : H), SkewLattice.Commuting s →
    SkewLattice.Commuting ((· ⊓ y) '' s) ∧ cSup s ⊓ y = cSup ((· ⊓ y) '' s)
  /-- Left infinite distributivity over commuting suprema. -/
  inf_cSup_left : ∀ (x : H) {s : Set H}, SkewLattice.Commuting s →
    SkewLattice.Commuting ((x ⊓ ·) '' s) ∧ x ⊓ cSup s = cSup ((x ⊓ ·) '' s)

namespace CompleteNoncommutativeHeytingAlgebra

section Complete
variable {H : Type*} [CompleteNoncommutativeHeytingAlgebra H]

open SkewLattice NoncommutativeHeytingAlgebra

/-- Every subset of `PrincipalCone distTop` is commuting in `H`. -/
theorem commuting_val_image (S : Set (PrincipalCone (distTop : H))) :
    SkewLattice.Commuting (Subtype.val '' S) := by
  rintro _ _ ⟨u, _, rfl⟩ ⟨v, _, rfl⟩
  exact inf_comm_of_natLE u.2 v.2

/-- Complete lattice structure on `PrincipalCone distTop` induced by `cSup`. -/
instance PrincipalCone.instCompleteLattice :
    CompleteLattice (PrincipalCone (distTop : H)) where
  __ := PrincipalCone.instHeytingAlgebra
  sSup S := ⟨cSup (Subtype.val '' S),
    (isLUB_cSup (commuting_val_image S)).2 <| by
      rintro _ ⟨u, _, rfl⟩; exact u.2⟩
  sInf S := ⟨cSup (Subtype.val '' { u : PrincipalCone (distTop : H) | ∀ v ∈ S, u ≤ v }),
    (isLUB_cSup (commuting_val_image _)).2 <| by
      rintro _ ⟨u, _, rfl⟩; exact u.2⟩
  isLUB_sSup S := by
    refine ⟨fun u hu ↦ (isLUB_cSup (commuting_val_image S)).1 ⟨u, hu, rfl⟩,
      fun u hu ↦ (isLUB_cSup (commuting_val_image S)).2 ?_⟩
    rintro _ ⟨v, hv, rfl⟩; exact hu hv
  isGLB_sInf S := by
    let L : Set (PrincipalCone (distTop : H)) := { u | ∀ v ∈ S, u ≤ v }
    have hL : IsLUB L ⟨cSup (Subtype.val '' L),
        (isLUB_cSup (commuting_val_image L)).2 <| by rintro _ ⟨u, _, rfl⟩; exact u.2⟩ :=
      ⟨fun u hu ↦ (isLUB_cSup (commuting_val_image L)).1 ⟨u, hu, rfl⟩,
       fun u hu ↦ (isLUB_cSup (commuting_val_image L)).2 <| by
         rintro _ ⟨v, hv, rfl⟩; exact hu hv⟩
    exact ⟨fun v hv ↦ hL.2 fun u hu ↦ hu v hv, fun u hu ↦ hL.1 hu⟩

/-- The distinguished principal cone `PrincipalCone distTop` of a complete noncommutative Heyting
algebra is an `Order.Frame` (complete Heyting algebra), sharing the exact `HeytingAlgebra`
and `CompleteLattice` fields of `PrincipalCone.instHeytingAlgebra` and
`PrincipalCone.instCompleteLattice`. -/
instance PrincipalCone.instFrame : Order.Frame (PrincipalCone (distTop : H)) where
  __ := @PrincipalCone.instCompleteLattice H _
  __ := @PrincipalCone.instHeytingAlgebra H
    (@CompleteNoncommutativeHeytingAlgebra.toNoncommutativeHeytingAlgebra H _)
  himp_bot u := (@PrincipalCone.instHeytingAlgebra H
    (@CompleteNoncommutativeHeytingAlgebra.toNoncommutativeHeytingAlgebra H _)).himp_bot u
  le_himp_iff u v w := (@PrincipalCone.instHeytingAlgebra H
    (@CompleteNoncommutativeHeytingAlgebra.toNoncommutativeHeytingAlgebra H _)).le_himp_iff u v w

/-- Complete lattice structure on `SkewLattice.Quotient H` transferred across
`principalConeOrderIsoQuotient H`. -/
@[expose, instance_reducible]
def greensDQuotientCompleteLattice : CompleteLattice (SkewLattice.Quotient H) where
  __ := SkewLattice.Quotient.instDistribLattice
  top := proj (distTop : H)
  le_top := (@greensDQuotientHeytingAlgebra H
    (@CompleteNoncommutativeHeytingAlgebra.toNoncommutativeHeytingAlgebra H _)).le_top
  bot := proj (⊥ : H)
  bot_le := (@greensDQuotientHeytingAlgebra H
    (@CompleteNoncommutativeHeytingAlgebra.toNoncommutativeHeytingAlgebra H _)).bot_le
  sSup S := principalConeOrderIsoQuotient H (sSup (principalConeOrderIsoQuotient H ⁻¹' S))
  sInf S := principalConeOrderIsoQuotient H (sInf (principalConeOrderIsoQuotient H ⁻¹' S))
  isLUB_sSup S :=
    ⟨fun q hq ↦ (principalConeOrderIsoQuotient H).symm_apply_le.mp <|
        le_sSup (s := principalConeOrderIsoQuotient H ⁻¹' S)
          (show principalConeOrderIsoQuotient H ((principalConeOrderIsoQuotient H).symm q) ∈ S by
            simpa using hq),
     fun q hq ↦ (principalConeOrderIsoQuotient H).le_symm_apply.mp <|
        sSup_le fun u hu ↦ (principalConeOrderIsoQuotient H).le_symm_apply.mpr (hq hu)⟩
  isGLB_sInf S :=
    ⟨fun q hq ↦ (principalConeOrderIsoQuotient H).le_symm_apply.mp <|
        sInf_le (s := principalConeOrderIsoQuotient H ⁻¹' S)
          (show principalConeOrderIsoQuotient H ((principalConeOrderIsoQuotient H).symm q) ∈ S by
            simpa using hq),
     fun q hq ↦ (principalConeOrderIsoQuotient H).symm_apply_le.mp <|
        le_sInf fun u hu ↦ (principalConeOrderIsoQuotient H).symm_apply_le.mpr (hq hu)⟩

/-- The commutative shadow $H / \mathcal{D}$ of a complete noncommutative Heyting algebra is an
`Order.Frame` (complete Heyting algebra), sharing the exact `HeytingAlgebra` and
`CompleteLattice` fields of `greensDQuotientHeytingAlgebra` and
`greensDQuotientCompleteLattice`. -/
instance greensDQuotientFrame : Order.Frame (SkewLattice.Quotient H) where
  __ := @greensDQuotientCompleteLattice H _
  __ := @greensDQuotientHeytingAlgebra H
    (@CompleteNoncommutativeHeytingAlgebra.toNoncommutativeHeytingAlgebra H _)
  himp_bot q := (@greensDQuotientHeytingAlgebra H
    (@CompleteNoncommutativeHeytingAlgebra.toNoncommutativeHeytingAlgebra H _)).himp_bot q
  le_himp_iff q₁ q₂ q₃ := (@greensDQuotientHeytingAlgebra H
    (@CompleteNoncommutativeHeytingAlgebra.toNoncommutativeHeytingAlgebra H _)).le_himp_iff
      q₁ q₂ q₃

theorem PrincipalCone.instFrame_toHeytingAlgebra_eq :
    (@PrincipalCone.instFrame H _).toHeytingAlgebra =
      @PrincipalCone.instHeytingAlgebra H
        (@CompleteNoncommutativeHeytingAlgebra.toNoncommutativeHeytingAlgebra H _) := rfl

theorem greensDQuotientFrame_toHeytingAlgebra_eq :
    (@greensDQuotientFrame H _).toHeytingAlgebra =
      @greensDQuotientHeytingAlgebra H
        (@CompleteNoncommutativeHeytingAlgebra.toNoncommutativeHeytingAlgebra H _) := rfl

end Complete
end CompleteNoncommutativeHeytingAlgebra

/-! ### 3. Morphisms, categories, Green's $\mathcal{D}$-functor, and separation witness -/

/-- A morphism of complete noncommutative Heyting algebras preserves `⊓`, `⊔`, `⇨`, `⊥`, and the
distinguished top element `distTop`. -/
structure NcHAHom (H₁ H₂ : Type*) [CompleteNoncommutativeHeytingAlgebra H₁]
    [CompleteNoncommutativeHeytingAlgebra H₂] where
  /-- Underlying function. -/
  toFun : H₁ → H₂
  /-- Preservation of `⊓`. -/
  map_inf' : ∀ x y : H₁, toFun (x ⊓ y) = toFun x ⊓ toFun y
  /-- Preservation of `⊔`. -/
  map_sup' : ∀ x y : H₁, toFun (x ⊔ y) = toFun x ⊔ toFun y
  /-- Preservation of `⇨`. -/
  map_himp' : ∀ x y : H₁, toFun (x ⇨ y) = toFun x ⇨ toFun y
  /-- Preservation of `⊥`. -/
  map_bot' : toFun ⊥ = ⊥
  /-- Preservation of the distinguished top element `distTop`. -/
  map_distTop' : toFun NoncommutativeHeytingAlgebra.distTop = NoncommutativeHeytingAlgebra.distTop

namespace NcHAHom

section Ops
variable {H₁ H₂ H₃ : Type*} [CompleteNoncommutativeHeytingAlgebra H₁]
  [CompleteNoncommutativeHeytingAlgebra H₂] [CompleteNoncommutativeHeytingAlgebra H₃]

instance instFunLike : FunLike (NcHAHom H₁ H₂) H₁ H₂ where
  coe := NcHAHom.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {f g : NcHAHom H₁ H₂} (h : ∀ x : H₁, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =] theorem map_inf (f : NcHAHom H₁ H₂) (x y : H₁) :
    f (x ⊓ y) = f x ⊓ f y := f.map_inf' x y
@[simp, grind =] theorem map_sup (f : NcHAHom H₁ H₂) (x y : H₁) :
    f (x ⊔ y) = f x ⊔ f y := f.map_sup' x y
@[simp, grind =] theorem map_himp (f : NcHAHom H₁ H₂) (x y : H₁) :
    f (x ⇨ y) = f x ⇨ f y := f.map_himp' x y
@[simp, grind =] theorem map_bot (f : NcHAHom H₁ H₂) : f ⊥ = ⊥ := f.map_bot'
@[simp, grind =] theorem map_distTop (f : NcHAHom H₁ H₂) :
    f NoncommutativeHeytingAlgebra.distTop = NoncommutativeHeytingAlgebra.distTop :=
  f.map_distTop'

/-- Every morphism of complete noncommutative Heyting algebras preserves the natural partial
order `SkewLattice.NatLE`. -/
theorem map_natLE (f : NcHAHom H₁ H₂) {x y : H₁} (h : SkewLattice.NatLE x y) :
    SkewLattice.NatLE (f x) (f y) :=
  ⟨by rw [← map_inf, h.1], by rw [← map_inf, h.2]⟩

/-- Every morphism of complete noncommutative Heyting algebras maps top elements to top elements. -/
theorem map_isTopElem (f : NcHAHom H₁ H₂) {t : H₁} (ht : SkewLattice.IsTopElem t) :
    SkewLattice.IsTopElem (f t) := by
  have hd : SkewLattice.GreensD t NoncommutativeHeytingAlgebra.distTop :=
    ht.greensD NoncommutativeHeytingAlgebra.isTopElem_distTop
  have hfd : SkewLattice.GreensD (f t) NoncommutativeHeytingAlgebra.distTop := by
    rw [← f.map_distTop]
    exact ⟨by rw [← map_inf, ← map_inf, hd.1], by rw [← map_inf, ← map_inf, hd.2]⟩
  exact SkewLattice.isTopElem_of_greensD
    NoncommutativeHeytingAlgebra.isTopElem_distTop (SkewLattice.greensD_symm hfd)

/-- Identity morphism on a complete noncommutative Heyting algebra. -/
@[expose] def id (H : Type*) [CompleteNoncommutativeHeytingAlgebra H] : NcHAHom H H where
  toFun x := x
  map_inf' _ _ := rfl
  map_sup' _ _ := rfl
  map_himp' _ _ := rfl
  map_bot' := rfl
  map_distTop' := rfl

@[simp, grind =] theorem id_apply {H : Type*} [CompleteNoncommutativeHeytingAlgebra H] (x : H) :
    NcHAHom.id H x = x := rfl

/-- Composition of morphisms of complete noncommutative Heyting algebras. -/
@[expose] def comp (g : NcHAHom H₂ H₃) (f : NcHAHom H₁ H₂) : NcHAHom H₁ H₃ where
  toFun x := g (f x)
  map_inf' x y := by rw [f.map_inf, g.map_inf]
  map_sup' x y := by rw [f.map_sup, g.map_sup]
  map_himp' x y := by rw [f.map_himp, g.map_himp]
  map_bot' := by rw [f.map_bot, g.map_bot]
  map_distTop' := by rw [f.map_distTop, g.map_distTop]

@[simp, grind =] theorem comp_apply (g : NcHAHom H₂ H₃) (f : NcHAHom H₁ H₂) (x : H₁) :
    g.comp f x = g (f x) := rfl

/-- Induced bounded lattice homomorphism $H_1 / \mathcal{D} \to H_2 / \mathcal{D}$ on Green's
$\mathcal{D}$-quotients. -/
@[expose] def quotientLatticeHom (f : NcHAHom H₁ H₂) :
    BoundedLatticeHom (SkewLattice.Quotient H₁) (SkewLattice.Quotient H₂) where
  toFun q := _root_.Quotient.liftOn q (fun x ↦ SkewLattice.proj (f x))
    (fun x y hxy ↦ SkewLattice.proj_eq_iff.mpr
      ⟨by rw [← map_inf, ← map_inf, hxy.1], by rw [← map_inf, ← map_inf, hxy.2]⟩)
  map_sup' q₁ q₂ := by
    induction q₁, q₂ using SkewLattice.Quotient.ind₂ with
    | h x y =>
      change SkewLattice.proj (f (x ⊔ y)) = SkewLattice.proj (f x) ⊔ SkewLattice.proj (f y)
      exact congrArg SkewLattice.proj (f.map_sup x y)
  map_inf' q₁ q₂ := by
    induction q₁, q₂ using SkewLattice.Quotient.ind₂ with
    | h x y =>
      change SkewLattice.proj (f (x ⊓ y)) = SkewLattice.proj (f x) ⊓ SkewLattice.proj (f y)
      exact congrArg SkewLattice.proj (f.map_inf x y)
  map_top' := by
    change SkewLattice.proj (f NoncommutativeHeytingAlgebra.distTop) = ⊤
    exact congrArg SkewLattice.proj f.map_distTop
  map_bot' := by
    change SkewLattice.proj (f ⊥) = ⊥
    exact congrArg SkewLattice.proj f.map_bot

@[simp, grind =] theorem quotientLatticeHom_proj (f : NcHAHom H₁ H₂) (x : H₁) :
    f.quotientLatticeHom (SkewLattice.proj x) = SkewLattice.proj (f x) := rfl

end Ops
end NcHAHom

/-- An isomorphism of complete noncommutative Heyting algebras. -/
structure NcHAEquiv (H₁ H₂ : Type*) [CompleteNoncommutativeHeytingAlgebra H₁]
    [CompleteNoncommutativeHeytingAlgebra H₂] extends H₁ ≃ H₂ where
  /-- Preservation of `⊓`. -/
  map_inf' : ∀ x y : H₁, toEquiv (x ⊓ y) = toEquiv x ⊓ toEquiv y
  /-- Preservation of `⊔`. -/
  map_sup' : ∀ x y : H₁, toEquiv (x ⊔ y) = toEquiv x ⊔ toEquiv y
  /-- Preservation of `⇨`. -/
  map_himp' : ∀ x y : H₁, toEquiv (x ⇨ y) = toEquiv x ⇨ toEquiv y
  /-- Preservation of `⊥`. -/
  map_bot' : toEquiv ⊥ = ⊥
  /-- Preservation of `distTop`. -/
  map_distTop' : toEquiv NoncommutativeHeytingAlgebra.distTop = NoncommutativeHeytingAlgebra.distTop

/-- Bundled category $\mathbf{ncHA}$ of complete noncommutative Heyting algebras and
`NcHAHom` morphisms. -/
structure NcHACat : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Complete noncommutative Heyting algebra structure. -/
  [str : CompleteNoncommutativeHeytingAlgebra carrier]

attribute [instance] NcHACat.str

namespace NcHACat

instance instCoeSort : CoeSort NcHACat.{u} (Type u) := ⟨NcHACat.carrier⟩

/-- Package a type equipped with `CompleteNoncommutativeHeytingAlgebra` as an object of
`NcHACat`. -/
@[expose] def of (H : Type u) [CompleteNoncommutativeHeytingAlgebra H] : NcHACat.{u} := ⟨H⟩

instance instCategory : CategoryTheory.Category.{u} NcHACat.{u} where
  Hom H₁ H₂ := NcHAHom H₁ H₂
  id H := NcHAHom.id H
  comp f g := g.comp f

instance instConcreteCategory : CategoryTheory.ConcreteCategory NcHACat.{u}
    (fun H₁ H₂ ↦ NcHAHom H₁ H₂) where
  hom f := f
  ofHom f := f

end NcHACat

/-- Bundled category $\mathbf{cHA}$ of complete Heyting algebras (`Order.Frame`) and
`BoundedLatticeHom` morphisms. -/
structure CompleteHeytingCat : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Complete Heyting algebra (`Order.Frame`) structure. -/
  [str : Order.Frame carrier]

attribute [instance] CompleteHeytingCat.str

namespace CompleteHeytingCat

instance instCoeSort : CoeSort CompleteHeytingCat.{u} (Type u) := ⟨CompleteHeytingCat.carrier⟩

/-- Package an `Order.Frame` as an object of `CompleteHeytingCat`. -/
@[expose] def of (H : Type u) [Order.Frame H] : CompleteHeytingCat.{u} := ⟨H⟩

instance instCategory : CategoryTheory.Category.{u} CompleteHeytingCat.{u} where
  Hom H₁ H₂ := BoundedLatticeHom H₁ H₂
  id H := BoundedLatticeHom.id H
  comp f g := g.comp f

instance instConcreteCategory : CategoryTheory.ConcreteCategory CompleteHeytingCat.{u}
    (fun H₁ H₂ ↦ BoundedLatticeHom H₁ H₂) where
  hom f := f
  ofHom f := f

/-- Lift a `BoundedLatticeHom` to a morphism in `CompleteHeytingCat`. -/
@[expose] def ofHom {H₁ H₂ : Type u} [Order.Frame H₁] [Order.Frame H₂]
    (f : BoundedLatticeHom H₁ H₂) : CompleteHeytingCat.of H₁ ⟶ CompleteHeytingCat.of H₂ := f

/-- View a morphism in `CompleteHeytingCat` as a `BoundedLatticeHom`. -/
@[expose] def hom {X Y : CompleteHeytingCat.{u}} (f : X ⟶ Y) : BoundedLatticeHom X Y := f

@[ext] theorem hom_ext {X Y : CompleteHeytingCat.{u}} {f g : X ⟶ Y}
    (h : ∀ x : X, hom f x = hom g x) : f = g :=
  BoundedLatticeHom.ext h

end CompleteHeytingCat

section Functor
open CategoryTheory

/-- Green's $\mathcal{D}$-quotient covariant functor $/\mathcal{D} : \mathbf{ncHA} \to \mathbf{cHA}$
sending a complete noncommutative Heyting algebra `H` to `SkewLattice.Quotient H`. -/
@[expose] def NcHACat.greensDFunctor : NcHACat.{u} ⥤ CompleteHeytingCat.{u} where
  obj H := CompleteHeytingCat.of (SkewLattice.Quotient H)
  map f := CompleteHeytingCat.ofHom f.quotientLatticeHom
  map_id H :=
    CompleteHeytingCat.hom_ext fun q ↦ by
      induction q using SkewLattice.Quotient.ind with
      | h x => rfl
  map_comp f g :=
    CompleteHeytingCat.hom_ext fun q ↦ by
      induction q using SkewLattice.Quotient.ind with
      | h x => rfl

end Functor

/-! ### 4. Nontrivial flat-top noncommutative Heyting algebra witness -/

/-- Flat-top noncommutative Heyting algebra `Option P` (`{0} ∪ P`) on a pointed set `(P, d)`,
with left-zero meet and right-zero join on `P`, bottom `none`, and distinguished top `some d`. -/
@[expose] def FlatTopSkewHeyting (P : Type u) : Type u := Option P

namespace FlatTopSkewHeyting

/-- Left-zero meet extended by `none` as zero on `FlatTopSkewHeyting P`. -/
@[expose] def infOp {P : Type u} :
    FlatTopSkewHeyting P → FlatTopSkewHeyting P → FlatTopSkewHeyting P
  | none, _ => none
  | _, none => none
  | some p, _ => some p

/-- Right-zero join extended by `none` as bottom on `FlatTopSkewHeyting P`. -/
@[expose] def supOp {P : Type u} :
    FlatTopSkewHeyting P → FlatTopSkewHeyting P → FlatTopSkewHeyting P
  | none, y => y
  | x, none => x
  | _, some q => some q

instance instStronglyDistributiveSkewLattice (P : Type u) :
    StronglyDistributiveSkewLattice (FlatTopSkewHeyting P) where
  toMin := ⟨infOp⟩
  toMax := ⟨supOp⟩
  skew_inf_idem x := by cases x <;> rfl
  skew_sup_idem x := by cases x <;> rfl
  skew_inf_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  skew_sup_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  skew_inf_sup_self_left x y := by cases x <;> cases y <;> rfl
  skew_sup_inf_self_left x y := by cases x <;> cases y <;> rfl
  skew_inf_sup_self_right x y := by cases x <;> cases y <;> rfl
  skew_sup_inf_self_right x y := by cases x <;> cases y <;> rfl
  skew_sup_inf_right x y z := by cases x <;> cases y <;> cases z <;> rfl
  skew_inf_sup_left x y z := by cases x <;> cases y <;> cases z <;> rfl

/-- On `FlatTopSkewHeyting Bool`, `some true` and `some false` are distinct top elements that
do not commute under `⊓` or `⊔`. -/
theorem exists_noncomm_topElem :
    ∃ x y : FlatTopSkewHeyting Bool,
      SkewLattice.IsTopElem x ∧ SkewLattice.IsTopElem y ∧ x ⊓ y ≠ y ⊓ x := by
  refine ⟨some true, some false, ?_, ?_, fun h ↦ by injection h with h'; cases h'⟩
  · intro z; cases z <;> rfl
  · intro z; cases z <;> rfl

end FlatTopSkewHeyting

end PaperLib
