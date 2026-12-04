module

public import PaperLib.GroupTheory.GroupAction.GhostMap
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import TauCeti.RepresentationTheory.RepresentationRing.Basic

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Rep.OfMulAction

/-!
# Permutation Linearization into the Representation Ring and the Klein Four-Group Kernel

Building on `PaperLib.GroupTheory.GroupAction.GhostMap` and
`TauCeti.RepresentationTheory.RepresentationRing.Basic`, this module constructs the canonical
permutation linearization ring homomorphism $\mathrm{lin}_{k, G} : B(G) \to+* R_k(G)$ from
`PaperLib.MonoidBurnsideRing G` (and its finite-group counterpart on `BurnsideRing G`) into the
split representation ring `TauCeti.repRing k G` over any field $k$ and monoid $G$, establishes the
virtual-character / cyclic-mark bridge
$\chi(\mathrm{lin}_{k, G}(x))(g) = \Phi_{\langle g \rangle}(x)$ for groups, proves injectivity of
$\mathrm{lin}_{k, G}$ for finite cyclic groups over fields of characteristic zero, and exhibits an
explicit nonzero element in the kernel of $\mathrm{lin}_{k, V_4}$ over any field $k$ with
$(2 : k) \neq 0$ via an explicit $6 \times 6$ change-of-basis isomorphism of permutation `FDRep`
modules over the Klein four-group $V_4$.

## Main definitions

- `PaperLib.MonoidBurnsideRing.toRepRing` and `PaperLib.BurnsideRing.toRepRing`: canonical
  permutation linearization ring homomorphisms $B(G) \to+* R_k(G)$ sending $[X]$ to the split
  Grothendieck class of `FDRep.of (Representation.ofMulAction k G X)`.
- `PaperLib.MonoidBurnsideRing.KleinFourGroup`, `PaperLib.MonoidBurnsideRing.kleinFourSub₁`,
  `PaperLib.MonoidBurnsideRing.kleinFourSub₂`, `PaperLib.MonoidBurnsideRing.kleinFourSub₃`, and
  `PaperLib.MonoidBurnsideRing.kleinFourKernelElem`: the multiplicative Klein four-group
  $V_4 = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z})$, its three
  order-$2$ subgroups $H_1, H_2, H_3$, and the nonzero kernel witness
  $\delta = [V_4 \mathbin{/} \{1\}] + 2[V_4 \mathbin{/} V_4] -
  ([V_4 \mathbin{/} H_1] + [V_4 \mathbin{/} H_2] + [V_4 \mathbin{/} H_3])$.
- `PaperLib.MonoidBurnsideRing.kleinFourPermFDRepIso`: explicit `FDRep` isomorphism between
  $k[V_4 \sqcup * \sqcup *]$ and
  $k[(V_4 \mathbin{/} H_1) \sqcup (V_4 \mathbin{/} H_2) \sqcup (V_4 \mathbin{/} H_3)]$ whenever
  $(2 : k) \neq 0$.

## Main results

- `PaperLib.MonoidBurnsideRing.repRingCharacter_toRepRing_apply` and
  `PaperLib.BurnsideRing.repRingCharacter_burnsideToRepRing_apply`: virtual-character / cyclic-mark
  bridge identifying `TauCeti.repRingCharacter k G (toRepRing k G x) g` with
  `(markHom G (Subgroup.zpowers g) x : k)` for any `[Field k] [Group G]`.
- `PaperLib.MonoidBurnsideRing.toRepRing_injective_of_isCyclic` and
  `PaperLib.BurnsideRing.burnsideToRepRing_injective_of_isCyclic`: injectivity of permutation
  linearization for finite cyclic groups $G$ over fields $k$ of characteristic zero.
- `PaperLib.MonoidBurnsideRing.markHom_top_kleinFourKernelElem`,
  `PaperLib.MonoidBurnsideRing.kleinFourKernelElem_ne_zero`,
  `PaperLib.MonoidBurnsideRing.toRepRing_kleinFourKernelElem`,
  `PaperLib.MonoidBurnsideRing.not_injective_toRepRing_kleinFour`, and
  `PaperLib.MonoidBurnsideRing.not_injective_toRepRing_kleinFour_of_charZero`: proof that
  $\Phi_{V_4}(\delta) = 2 \neq 0$, vanishing $\mathrm{lin}_{k, V_4}(\delta) = 0$, and
  non-injectivity of $\mathrm{lin}_{k, V_4}$ whenever $(2 : k) \neq 0$.

## References

- Jean-Pierre Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42,
  Springer, 1977, DOI:10.1007/978-1-4684-9458-7.
- Tammo tom Dieck, *Transformation Groups*, De Gruyter Studies in Mathematics 8, De Gruyter, 1987,
  DOI:10.1515/9783110858372.
-/

public section

open CategoryTheory Limits MonoidalCategory
open scoped MonoidAlgebra PaperLib.MulActionEquiv

universe u v

namespace PaperLib

namespace MonoidBurnsideRing

/-! ### Permutation Linearization into the Representation Ring -/

section Linearization

private noncomputable def fdRepProdBicone {k : Type u} [Field k] {G : Type v} [Monoid G]
    {V W : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W) :
    BinaryBicone (FDRep.of ρ) (FDRep.of σ) where
  pt := FDRep.of (ρ.prod σ)
  fst := (FDRep.forget₂HomLinearEquiv (FDRep.of (ρ.prod σ)) (FDRep.of ρ))
    (Rep.ofHom ⟨LinearMap.fst k V W, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩)
  snd := (FDRep.forget₂HomLinearEquiv (FDRep.of (ρ.prod σ)) (FDRep.of σ))
    (Rep.ofHom ⟨LinearMap.snd k V W, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩)
  inl := (FDRep.forget₂HomLinearEquiv (FDRep.of ρ) (FDRep.of (ρ.prod σ)))
    (Rep.ofHom ⟨LinearMap.inl k V W, fun g ↦ LinearMap.ext fun v ↦ by
      change (ρ g v, 0) = (ρ g v, σ g 0)
      rw [map_zero]⟩)
  inr := (FDRep.forget₂HomLinearEquiv (FDRep.of σ) (FDRep.of (ρ.prod σ)))
    (Rep.ofHom ⟨LinearMap.inr k V W, fun g ↦ LinearMap.ext fun w ↦ by
      change (0, σ g w) = (ρ g 0, σ g w)
      rw [map_zero]⟩)
  inl_fst := (forget₂ (FDRep k G) (Rep k G)).map_injective (by ext; rfl)
  inl_snd := (forget₂ (FDRep k G) (Rep k G)).map_injective (by ext; rfl)
  inr_fst := (forget₂ (FDRep k G) (Rep k G)).map_injective (by ext; rfl)
  inr_snd := (forget₂ (FDRep k G) (Rep k G)).map_injective (by ext; rfl)

private noncomputable def fdRepProdIsoBiprod {k : Type u} [Field k] {G : Type v} [Monoid G]
    {V W : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W) :
    FDRep.of (ρ.prod σ) ≅ (FDRep.of ρ ⊞ FDRep.of σ) :=
  biprod.uniqueUpToIso _ _ (isBinaryBilimitOfTotal (fdRepProdBicone ρ σ) <| by
    apply (forget₂ (FDRep k G) (Rep k G)).map_injective
    ext1
    rw [Functor.map_add, Rep.add_hom, Functor.map_comp, Functor.map_comp]
    ext ⟨v, w⟩
    exact Prod.fst_add_snd (v, w))

private noncomputable def fdRepOfMulActionCongr {k : Type u} [Field k] {G : Type v} [Monoid G]
    {X Y : Type u} [MulAction G X] [Finite X] [MulAction G Y] [Finite Y] (e : X ≃[G] Y) :
    FDRep.of (Representation.ofMulAction k G X) ≅ FDRep.of (Representation.ofMulAction k G Y) :=
  let φ := TauCeti.ofMulActionEquivCongr k e.toEquiv (map_smul e)
  φ.toLinearEquiv.toFDRepIso fun g x ↦ by
    simpa using LinearMap.congr_fun (φ.isIntertwining' g) x

private noncomputable def fdRepTensorMulActionIso {k : Type u} [Field k] {G : Type v} [Monoid G]
    (X Y : Type u) [MulAction G X] [Finite X] [MulAction G Y] [Finite Y] :
    (FDRep.of (Representation.ofMulAction k G X) ⊗
      FDRep.of (Representation.ofMulAction k G Y)) ≅
      FDRep.of (Representation.ofMulAction k G (X × Y)) :=
  (MonoidAlgebra.tensorEquiv k).toFDRepIso fun g z ↦ by
    have h : ((MonoidAlgebra.tensorEquiv k).toLinearMap ∘ₗ
        TensorProduct.map (Representation.ofMulAction k G X g)
          (Representation.ofMulAction k G Y g)) =
        (Representation.ofMulAction k G (X × Y) g ∘ₗ
          (MonoidAlgebra.tensorEquiv k).toLinearMap) := by
      refine TensorProduct.ext <| MonoidAlgebra.lhom_ext' fun x ↦ LinearMap.ext_ring <|
        MonoidAlgebra.lhom_ext' fun y ↦ LinearMap.ext_ring ?_
      simp [Representation.ofMulAction_single]
    exact DFunLike.congr_fun h z

/-- Semiring homomorphism $\mathcal{A}_+(G) \to+* R_k(G)$ sending the isomorphism class of a finite
$G$-set to the split Grothendieck class of its permutation representation over $k$. -/
private noncomputable def isoToRepRingHom (k : Type u) (G : Type v) [Field k] [Monoid G] :
    FiniteGSetIso G →+* TauCeti.repRing k G :=
  FiniteGSetIso.liftHom.{u} (R := TauCeti.repRing k G)
    (fun X _ _ ↦ (TauCeti.SplitK0.of (FDRep.of (Representation.ofMulAction k G X)) :
      TauCeti.repRing k G))
    (fun _ _ _ _ _ _ e ↦ TauCeti.SplitK0.of_congr (fdRepOfMulActionCongr e))
    (fun X _ hEmp ↦ by
      have _ : Subsingleton k[X] :=
        ⟨fun _ _ ↦ MonoidAlgebra.ext (Finsupp.ext fun x ↦ hEmp.elim x)⟩
      apply TauCeti.SplitK0.of_eq_zero_of_isZero
      rw [Limits.IsZero.iff_id_eq_zero]
      apply (forget₂ (FDRep k G) (Rep k G)).map_injective
      ext v
      exact Subsingleton.elim (α := k[X]) _ _)
    (fun X _ _ ↦ by
      have hUnit : 𝟙_ (FDRep k G) = FDRep.of (Representation.trivial k G k) := rfl
      rw [TauCeti.SplitK0.one_def, hUnit]
      have φ : (Representation.ofMulAction k G X).Equiv (Representation.trivial k G k) :=
        Representation.Equiv.mk
          ((MonoidAlgebra.coeffLinearEquiv k).trans (Finsupp.uniqueLinearEquiv k k default))
          fun g ↦ MonoidAlgebra.lhom_ext' fun z ↦ LinearMap.ext_ring <| by
            simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply,
              Representation.ofMulAction_single]
            rw [Subsingleton.elim (g • z) default, Subsingleton.elim z default]
            simp
      exact TauCeti.SplitK0.of_congr <|
        φ.toLinearEquiv.toFDRepIso fun g x ↦ by
          simpa using LinearMap.congr_fun (φ.isIntertwining' g) x)
    (fun X Y _ _ _ _ ↦ by
      have φSum := TauCeti.ofMulActionSumEquiv k (G := G) (X := X) (Y := Y)
      have isoSumProd : FDRep.of (Representation.ofMulAction k G (X ⊕ Y)) ≅
          FDRep.of ((Representation.ofMulAction k G X).prod (Representation.ofMulAction k G Y)) :=
        φSum.toLinearEquiv.toFDRepIso fun g v ↦ by
          simpa using LinearMap.congr_fun (φSum.isIntertwining' g) v
      have h1 : (TauCeti.SplitK0.of (FDRep.of (Representation.ofMulAction k G (X ⊕ Y))) :
            TauCeti.repRing k G) =
          TauCeti.SplitK0.of
            (FDRep.of ((Representation.ofMulAction k G X).prod
              (Representation.ofMulAction k G Y))) :=
        TauCeti.SplitK0.of_congr isoSumProd
      have h2 : (TauCeti.SplitK0.of
            (FDRep.of ((Representation.ofMulAction k G X).prod
              (Representation.ofMulAction k G Y))) : TauCeti.repRing k G) =
          TauCeti.SplitK0.of (FDRep.of (Representation.ofMulAction k G X) ⊞
            FDRep.of (Representation.ofMulAction k G Y)) :=
        TauCeti.SplitK0.of_congr
          (fdRepProdIsoBiprod (Representation.ofMulAction k G X)
            (Representation.ofMulAction k G Y))
      exact h1.trans (h2.trans (TauCeti.SplitK0.of_biprod _ _)))
    (fun X Y _ _ _ _ ↦ by
      have h1 : (TauCeti.SplitK0.of (FDRep.of (Representation.ofMulAction k G X) ⊗
            FDRep.of (Representation.ofMulAction k G Y)) : TauCeti.repRing k G) =
          TauCeti.SplitK0.of (FDRep.of (Representation.ofMulAction k G (X × Y))) :=
        TauCeti.SplitK0.of_congr (fdRepTensorMulActionIso X Y)
      exact h1.symm.trans (TauCeti.SplitK0.of_mul_of _ _).symm)

/-- Canonical permutation linearization ring homomorphism $\mathrm{lin}_{k, G} : B(G) \to+* R_k(G)$
sending the Burnside class $[X]$ of each finite $G$-set to the split Grothendieck class $[k[X]]$ of
its finite-dimensional $k$-linear permutation representation. -/
noncomputable def toRepRing (k : Type u) (G : Type v) [Field k] [Monoid G] :
    MonoidBurnsideRing G →+* TauCeti.repRing k G :=
  liftRingHom (isoToRepRingHom k G)

/-- On any finite $G$-set `X : Type u` in the universe of `k`, `toRepRing k G` sends `of G X` to
the class of `FDRep.of (Representation.ofMulAction k G X)`. -/
@[simp, grind =]
theorem toRepRing_of (k : Type u) {G : Type v} [Field k] [Monoid G]
    (X : Type u) [MulAction G X] [Finite X] :
    toRepRing k G (of G X) = TauCeti.SplitK0.of (FDRep.of (Representation.ofMulAction k G X)) := by
  rw [toRepRing, liftRingHom_of, isoToRepRingHom, FiniteGSetIso.liftHom_ofType]

/-- Virtual-character / cyclic-mark bridge: for a group $G$, field $k$, Burnside element
$x \in B(G)$, and element $g \in G$, the virtual character of $\mathrm{lin}_{k, G}(x)$ at $g$
equals the cyclic-subgroup mark $\Phi_{\langle g \rangle}(x)$ cast into $k$. -/
@[simp, grind =]
theorem repRingCharacter_toRepRing_apply (k : Type u) {G : Type v} [Field k] [Group G]
    (x : MonoidBurnsideRing G) (g : G) :
    TauCeti.repRingCharacter k G (toRepRing k G x) g =
      (markHom G (Subgroup.zpowers g) x : k) := by
  have hExt :
      (Pi.evalRingHom (fun _ : G ↦ k) g).comp
          ((TauCeti.repRingCharacter k G).comp (toRepRing k G)) =
        (Int.castRingHom k).comp (markHom G (Subgroup.zpowers g)) := by
    refine RingHom.toAddMonoidHom_injective (addHom_ext.{v, u} fun X _ _ ↦ ?_)
    simp only [AddMonoidHom.coe_ofClass, RingHom.comp_apply, Pi.evalRingHom_apply, toRepRing_of,
      TauCeti.repRingCharacter_of, FDRep.character_of, TauCeti.char_ofMulAction, markHom_of,
      Int.coe_castRingHom, Int.cast_natCast]
    congr 1
    refine Nat.card_congr (Equiv.subtypeEquivRight fun z ↦ ?_)
    constructor
    · intro hz ⟨m, hm⟩
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hm
      exact MulAction.mem_fixedBy_zpow hz n
    · intro hz
      exact hz ⟨g, Subgroup.mem_zpowers g⟩
  exact DFunLike.congr_fun hExt x

/-- Cyclic injectivity of permutation linearization: if $G$ is a finite cyclic group and $k$ is a
field of characteristic zero, then $\mathrm{lin}_{k, G} : B(G) \to+* R_k(G)$ is injective. -/
theorem toRepRing_injective_of_isCyclic (k : Type u) (G : Type v) [Field k] [CharZero k]
    [Group G] [Finite G] [IsCyclic G] :
    Function.Injective (MonoidBurnsideRing.toRepRing k G) := by
  refine (RingHom.injective_iff_ker_eq_bot (toRepRing k G)).mpr (eq_bot_iff.mpr fun x hx ↦ ?_)
  rw [RingHom.mem_ker] at hx
  apply ghostMap_injective
  rw [map_zero]
  ext H
  have _ : IsCyclic H := Subgroup.isCyclic H
  obtain ⟨⟨gH, hgH⟩, hGen⟩ := IsCyclic.exists_generator (α := H)
  have hSubEq : H = Subgroup.zpowers gH := by
    ext y
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := hGen ⟨y, hy⟩
      exact ⟨n, congrArg Subtype.val hn⟩
    · intro hy
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      exact H.zpow_mem hgH n
  rw [ghostMap_apply, Pi.zero_apply, hSubEq]
  have hChar := repRingCharacter_toRepRing_apply k x gH
  rw [hx, map_zero, Pi.zero_apply] at hChar
  exact Int.cast_injective (α := k) (by simpa using hChar.symm)

end Linearization

/-! ### Explicit Klein Four-Group Kernel Witness -/

section KleinFour

/-- Abbreviation for the multiplicative Klein four-group
$V_4 = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z})$. -/
abbrev KleinFourGroup : Type := Multiplicative (ZMod 2 × ZMod 2)

/-- First projection character $V_4 \to* \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ reading
the second coordinate, with kernel $H_1 = \{(0, 0), (1, 0)\}$. -/
def kleinFourChar₁ : KleinFourGroup →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd (Multiplicative.toAdd g).2
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Second projection character $V_4 \to* \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ reading
the first coordinate, with kernel $H_2 = \{(0, 0), (0, 1)\}$. -/
def kleinFourChar₂ : KleinFourGroup →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd (Multiplicative.toAdd g).1
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Diagonal sum character $V_4 \to* \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ reading the
sum of coordinates, with kernel $H_3 = \{(0, 0), (1, 1)\}$. -/
def kleinFourChar₃ : KleinFourGroup →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd ((Multiplicative.toAdd g).1 + (Multiplicative.toAdd g).2)
  map_one' := by simp
  map_mul' _ _ := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ← ofAdd_add]
    congr 1
    ring

/-- The first order-$2$ subgroup $H_1 = \{(0, 0), (1, 0)\} \le V_4$. -/
def kleinFourSub₁ : Subgroup KleinFourGroup := kleinFourChar₁.ker

/-- The second order-$2$ subgroup $H_2 = \{(0, 0), (0, 1)\} \le V_4$. -/
def kleinFourSub₂ : Subgroup KleinFourGroup := kleinFourChar₂.ker

/-- The diagonal order-$2$ subgroup $H_3 = \{(0, 0), (1, 1)\} \le V_4$. -/
def kleinFourSub₃ : Subgroup KleinFourGroup := kleinFourChar₃.ker

/-- The positive $6$-element $V_4$-set $X = V_4 \sqcup * \sqcup *$ lifted to universe $u$. -/
abbrev KleinFourPosSet : Type u :=
  ULift.{u} (KleinFourGroup ⊕ PUnit.{1} ⊕ PUnit.{1})

/-- The negative $6$-element $V_4$-set
$Y = (V_4 \mathbin{/} H_1) \sqcup (V_4 \mathbin{/} H_2) \sqcup (V_4 \mathbin{/} H_3)$ lifted to
universe $u$. -/
abbrev KleinFourNegSet : Type u :=
  ULift.{u} ((KleinFourGroup ⧸ kleinFourSub₁) ⊕
    (KleinFourGroup ⧸ kleinFourSub₂) ⊕ (KleinFourGroup ⧸ kleinFourSub₃))

/-- Induced $V_4$-action on `KleinFourPosSet`. -/
instance instMulActionKleinFourPosSet : MulAction KleinFourGroup KleinFourPosSet.{u} where
  smul g x := ULift.up (g • x.down)
  one_smul x := congrArg ULift.up (one_smul _ x.down)
  mul_smul g h x := congrArg ULift.up (mul_smul g h x.down)

/-- Induced $V_4$-action on `KleinFourNegSet`. -/
instance instMulActionKleinFourNegSet : MulAction KleinFourGroup KleinFourNegSet.{u} where
  smul g x := ULift.up (g • x.down)
  one_smul x := congrArg ULift.up (one_smul _ x.down)
  mul_smul g h x := congrArg ULift.up (mul_smul g h x.down)

/-- The explicit nonzero kernel witness in $B(V_4)$:
$\delta = [V_4 \mathbin{/} \{1\}] + 2[V_4 \mathbin{/} V_4] -
([V_4 \mathbin{/} H_1] + [V_4 \mathbin{/} H_2] + [V_4 \mathbin{/} H_3])$. -/
noncomputable def kleinFourKernelElem : MonoidBurnsideRing KleinFourGroup :=
  of KleinFourGroup (KleinFourGroup ⧸ (⊥ : Subgroup KleinFourGroup)) +
    2 * of KleinFourGroup (KleinFourGroup ⧸ (⊤ : Subgroup KleinFourGroup)) -
    (of KleinFourGroup (KleinFourGroup ⧸ kleinFourSub₁) +
      of KleinFourGroup (KleinFourGroup ⧸ kleinFourSub₂) +
      of KleinFourGroup (KleinFourGroup ⧸ kleinFourSub₃))

/-- Definitional expansion of `kleinFourKernelElem` in terms of coset classes of `KleinFourGroup`.
-/
theorem kleinFourKernelElem_def :
    kleinFourKernelElem =
      of KleinFourGroup (KleinFourGroup ⧸ (⊥ : Subgroup KleinFourGroup)) +
        2 * of KleinFourGroup (KleinFourGroup ⧸ (⊤ : Subgroup KleinFourGroup)) -
        (of KleinFourGroup (KleinFourGroup ⧸ kleinFourSub₁) +
          of KleinFourGroup (KleinFourGroup ⧸ kleinFourSub₂) +
          of KleinFourGroup (KleinFourGroup ⧸ kleinFourSub₃)) := (rfl)

/-- Expresses `kleinFourKernelElem` as the difference `[KleinFourPosSet] - [KleinFourNegSet]` of
two $6$-element $V_4$-sets. -/
theorem kleinFourKernelElem_eq_pos_sub_neg :
    kleinFourKernelElem =
      of KleinFourGroup KleinFourPosSet.{u} - of KleinFourGroup KleinFourNegSet.{u} := by
  have ePos : KleinFourPosSet.{u} ≃[KleinFourGroup]
      (KleinFourGroup ⊕ PUnit.{1} ⊕ PUnit.{1}) :=
    ⟨Equiv.ulift, fun _ _ ↦ rfl⟩
  have eNeg : KleinFourNegSet.{u} ≃[KleinFourGroup]
      ((KleinFourGroup ⧸ kleinFourSub₁) ⊕
        (KleinFourGroup ⧸ kleinFourSub₂) ⊕ (KleinFourGroup ⧸ kleinFourSub₃)) :=
    ⟨Equiv.ulift, fun _ _ ↦ rfl⟩
  have eBot : (KleinFourGroup ⧸ (⊥ : Subgroup KleinFourGroup)) ≃[KleinFourGroup] KleinFourGroup :=
    ⟨QuotientGroup.quotientBot.toEquiv, TauCeti.quotientBot_equivariant⟩
  have _ : Subsingleton (KleinFourGroup ⧸ (⊤ : Subgroup KleinFourGroup)) :=
    QuotientGroup.subsingleton_quotient_top
  rw [of_congr ePos, of_congr eNeg, kleinFourKernelElem_def, of_congr eBot,
    of_subsingleton_eq_one (KleinFourGroup ⧸ (⊤ : Subgroup KleinFourGroup)),
    of_sum, of_sum, of_punit, of_sum, of_sum]
  ring

private lemma isEmpty_fixedPoints_top_of_surjective_char
    (f : KleinFourGroup →* Multiplicative (ZMod 2)) (hf : ∃ g : KleinFourGroup, f g ≠ 1) :
    IsEmpty (MulAction.fixedPoints (⊤ : Subgroup KleinFourGroup) (KleinFourGroup ⧸ f.ker)) := by
  refine ⟨fun ⟨q, hq⟩ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨g, hg⟩ := hf
  have hfix : g • (QuotientGroup.mk x : KleinFourGroup ⧸ f.ker) = QuotientGroup.mk x :=
    hq ⟨g, trivial⟩
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq, MonoidHom.mem_ker, map_mul,
    map_inv, map_mul, mul_inv_rev] at hfix
  have h1 : (f g)⁻¹ = 1 := by
    calc (f g)⁻¹ = (f g)⁻¹ * ((f x)⁻¹ * f x) := by rw [inv_mul_cancel, mul_one]
      _ = (f x)⁻¹ * (f g)⁻¹ * f x := by rw [← mul_assoc, mul_comm (f g)⁻¹ (f x)⁻¹]
      _ = 1 := hfix
  exact hg (inv_eq_one.mp h1)

/-- On the whole group $V_4$, the mark of `kleinFourKernelElem` is $\Phi_{V_4}(\delta) = 2$. -/
@[simp, grind =]
theorem markHom_top_kleinFourKernelElem :
    markHom KleinFourGroup ⊤ kleinFourKernelElem = 2 := by
  have _ : IsEmpty (MulAction.fixedPoints (⊤ : Subgroup KleinFourGroup)
      (KleinFourGroup ⧸ (⊥ : Subgroup KleinFourGroup))) := by
    refine ⟨fun ⟨q, hq⟩ ↦ ?_⟩
    let g10 : KleinFourGroup := Multiplicative.ofAdd (1, 0)
    have hfix : g10 • q = q := hq ⟨g10, trivial⟩
    rw [TauCeti.quotientBot_smul_eq_self_iff] at hfix
    exact one_ne_zero (congrArg Prod.fst (congrArg Multiplicative.toAdd hfix))
  have _ : IsEmpty (MulAction.fixedPoints (⊤ : Subgroup KleinFourGroup)
      (KleinFourGroup ⧸ kleinFourSub₁)) :=
    isEmpty_fixedPoints_top_of_surjective_char kleinFourChar₁
      ⟨Multiplicative.ofAdd (0, 1), fun h ↦ one_ne_zero (congrArg Multiplicative.toAdd h)⟩
  have _ : IsEmpty (MulAction.fixedPoints (⊤ : Subgroup KleinFourGroup)
      (KleinFourGroup ⧸ kleinFourSub₂)) :=
    isEmpty_fixedPoints_top_of_surjective_char kleinFourChar₂
      ⟨Multiplicative.ofAdd (1, 0), fun h ↦ one_ne_zero (congrArg Multiplicative.toAdd h)⟩
  have _ : IsEmpty (MulAction.fixedPoints (⊤ : Subgroup KleinFourGroup)
      (KleinFourGroup ⧸ kleinFourSub₃)) :=
    isEmpty_fixedPoints_top_of_surjective_char kleinFourChar₃
      ⟨Multiplicative.ofAdd (1, 0), fun h ↦ one_ne_zero (congrArg Multiplicative.toAdd h)⟩
  have _ : Subsingleton (KleinFourGroup ⧸ (⊤ : Subgroup KleinFourGroup)) :=
    QuotientGroup.subsingleton_quotient_top
  rw [kleinFourKernelElem_def]
  simp only [map_sub, map_add, map_mul, map_ofNat, markHom_of,
    of_subsingleton_eq_one (KleinFourGroup ⧸ (⊤ : Subgroup KleinFourGroup)), map_one,
    Nat.card_of_isEmpty]
  norm_num

/-- The element `kleinFourKernelElem` is nonzero in the Burnside ring $B(V_4)$. -/
theorem kleinFourKernelElem_ne_zero : kleinFourKernelElem ≠ 0 := by
  intro h0
  have hm := markHom_top_kleinFourKernelElem
  rw [h0, map_zero] at hm
  omega

private def kleinPosEquivFin6 : (KleinFourGroup ⊕ PUnit.{1} ⊕ PUnit.{1}) ≃ Fin 6 where
  toFun
    | .inl g =>
      match (Multiplicative.toAdd g).1.val, (Multiplicative.toAdd g).2.val with
      | 0, 0 => 0
      | 1, 0 => 1
      | 0, 1 => 2
      | _, _ => 3
    | .inr (.inl _) => 4
    | .inr (.inr _) => 5
  invFun i :=
    match i with
    | 0 => .inl (Multiplicative.ofAdd (0, 0))
    | 1 => .inl (Multiplicative.ofAdd (1, 0))
    | 2 => .inl (Multiplicative.ofAdd (0, 1))
    | 3 => .inl (Multiplicative.ofAdd (1, 1))
    | 4 => .inr (.inl PUnit.unit)
    | 5 => .inr (.inr PUnit.unit)
  left_inv x := by
    rcases x with g | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · obtain ⟨a, b, rfl⟩ : ∃ a b : ZMod 2, g = Multiplicative.ofAdd (a, b) :=
        ⟨(Multiplicative.toAdd g).1, (Multiplicative.toAdd g).2, rfl⟩
      fin_cases a <;> fin_cases b <;> rfl
    · rfl
    · rfl
  right_inv i := by fin_cases i <;> rfl

private def quotKerEquivFin2 (f : KleinFourGroup →* Multiplicative (ZMod 2))
    (sec : ZMod 2 → KleinFourGroup)
    (hsec : ∀ z, Multiplicative.toAdd (f (sec z)) = z) : KleinFourGroup ⧸ f.ker ≃ Fin 2 where
  toFun := Quotient.lift (fun g ↦ (ZMod.finEquiv 2).symm (Multiplicative.toAdd (f g)))
    fun a b h ↦ by
      have hab : a⁻¹ * b ∈ f.ker := QuotientGroup.leftRel_apply.mp h
      rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hab
      rw [hab]
  invFun i := QuotientGroup.mk (sec (ZMod.finEquiv 2 i))
  left_inv q := by
    induction q using QuotientGroup.induction_on with
    | H g =>
      apply QuotientGroup.eq.mpr
      rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
      apply Multiplicative.toAdd.injective
      simp [hsec]
  right_inv i := by simp [hsec]

private def kleinNegEquivFin6 :
    ((KleinFourGroup ⧸ kleinFourSub₁) ⊕
      (KleinFourGroup ⧸ kleinFourSub₂) ⊕ (KleinFourGroup ⧸ kleinFourSub₃)) ≃ Fin 6 :=
  let e1 := quotKerEquivFin2 kleinFourChar₁ (fun z ↦ Multiplicative.ofAdd (0, z)) (fun _ ↦ rfl)
  let e2 := quotKerEquivFin2 kleinFourChar₂ (fun z ↦ Multiplicative.ofAdd (z, 0)) (fun _ ↦ rfl)
  let e3 := quotKerEquivFin2 kleinFourChar₃ (fun z ↦ Multiplicative.ofAdd (z, 0))
    (by simp [kleinFourChar₃])
  (Equiv.sumCongr e1 (Equiv.sumCongr e2 e3)).trans
    ((Equiv.sumCongr (Equiv.refl (Fin 2)) finSumFinEquiv).trans finSumFinEquiv)

private def kleinPosTable (a b : ZMod 2) (i : Fin 6) : Fin 6 :=
  match a.val, b.val, i with
  | 0, 0, i => i
  | 1, 0, 0 => 1 | 1, 0, 1 => 0 | 1, 0, 2 => 3 | 1, 0, 3 => 2 | 1, 0, i => i
  | 0, 1, 0 => 2 | 0, 1, 1 => 3 | 0, 1, 2 => 0 | 0, 1, 3 => 1 | 0, 1, i => i
  | _, _, 0 => 3 | _, _, 1 => 2 | _, _, 2 => 1 | _, _, 3 => 0 | _, _, i => i

private def kleinNegTable (a b : ZMod 2) (j : Fin 6) : Fin 6 :=
  match a.val, b.val, j with
  | 0, 0, j => j
  | 1, 0, 2 => 3 | 1, 0, 3 => 2 | 1, 0, 4 => 5 | 1, 0, 5 => 4 | 1, 0, j => j
  | 0, 1, 0 => 1 | 0, 1, 1 => 0 | 0, 1, 4 => 5 | 0, 1, 5 => 4 | 0, 1, j => j
  | _, _, 0 => 1 | _, _, 1 => 0 | _, _, 2 => 3 | _, _, 3 => 2 | _, _, j => j

private lemma kleinPosPerm_eq (a b : ZMod 2) (i : Fin 6) :
    kleinPosEquivFin6 (Multiplicative.ofAdd (a, b) • kleinPosEquivFin6.symm i) =
      kleinPosTable a b i := by
  fin_cases a <;> fin_cases b <;> fin_cases i <;> rfl

private lemma kleinNegPerm_eq (a b : ZMod 2) (j : Fin 6) :
    kleinNegEquivFin6 (Multiplicative.ofAdd (a, b) • kleinNegEquivFin6.symm j) =
      kleinNegTable a b j := by
  fin_cases a <;> fin_cases b <;> fin_cases j <;> rfl

private def kleinMatA : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun j i ↦
    match j, i with
    | 0, 0 => 2 | 0, 1 => 2
    | 1, 2 => 2 | 1, 3 => 2
    | 2, 4 => 4 | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => 1 | 2, 3 => -1
    | 3, 4 => 4 | 3, 0 => -1 | 3, 1 => 1 | 3, 2 => -1 | 3, 3 => 1
    | 4, 5 => 4 | 4, 0 => 1 | 4, 1 => -1 | 4, 2 => -1 | 4, 3 => 1
    | 5, 5 => 4 | 5, 0 => -1 | 5, 1 => 1 | 5, 2 => 1 | 5, 3 => -1
    | _, _ => 0

private def kleinMatB : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 2 | 0, 2 => 1 | 0, 3 => -1 | 0, 4 => 1 | 0, 5 => -1
    | 1, 0 => 2 | 1, 2 => -1 | 1, 3 => 1 | 1, 4 => -1 | 1, 5 => 1
    | 2, 1 => 2 | 2, 2 => 1 | 2, 3 => -1 | 2, 4 => -1 | 2, 5 => 1
    | 3, 1 => 2 | 3, 2 => -1 | 3, 3 => 1 | 3, 4 => 1 | 3, 5 => -1
    | 4, 2 => 1 | 4, 3 => 1
    | 5, 4 => 1 | 5, 5 => 1
    | _, _ => 0

private lemma kleinMatA_mul_B :
    kleinMatA * kleinMatB = (8 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma kleinMatB_mul_A :
    kleinMatB * kleinMatA = (8 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma kleinMatA_intertwines (a b : ZMod 2) (j i : Fin 6) :
    kleinMatA j (kleinPosTable a b i) = kleinMatA (kleinNegTable a b j) i := by
  fin_cases a <;> fin_cases b <;> fin_cases j <;> fin_cases i <;> rfl

private def kleinSixLinearEquiv (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    (Fin 6 → k) ≃ₗ[k] (Fin 6 → k) := by
  let c : k := (2 : k)⁻¹
  have hc8 : (c ^ 3) * (8 : k) = 1 := by
    have h8 : (8 : k) = 2 ^ 3 := by norm_num
    rw [h8, ← mul_pow, inv_mul_cancel₀ h2, one_pow]
  let A_k : Matrix (Fin 6) (Fin 6) k := kleinMatA.map (Int.castRingHom k)
  let B_k : Matrix (Fin 6) (Fin 6) k := (c ^ 3) • kleinMatB.map (Int.castRingHom k)
  have hAB : A_k * B_k = 1 := by
    dsimp only [A_k, B_k]
    rw [Matrix.mul_smul, ← Matrix.map_mul, kleinMatA_mul_B]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Int.coe_castRingHom, Int.cast_mul,
      Int.cast_ofNat, smul_eq_mul, Matrix.one_apply, Int.cast_ite, Int.cast_one, Int.cast_zero]
    by_cases hij : i = j
    · subst hij; simp [hc8]
    · simp [hij]
  have hBA : B_k * A_k = 1 := by
    dsimp only [A_k, B_k]
    rw [Matrix.smul_mul, ← Matrix.map_mul, kleinMatB_mul_A]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Int.coe_castRingHom, Int.cast_mul,
      Int.cast_ofNat, smul_eq_mul, Matrix.one_apply, Int.cast_ite, Int.cast_one, Int.cast_zero]
    by_cases hij : i = j
    · subst hij; simp [hc8]
    · simp [hij]
  exact LinearEquiv.ofLinearMap (Matrix.mulVecLin A_k) (Matrix.mulVecLin B_k)
    (by rw [← Matrix.mulVecLin_mul, hAB, Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul, hBA, Matrix.mulVecLin_one])

/-- Explicit `FDRep` isomorphism over any field $k$ with $(2 : k) \neq 0$ between the
$6$-dimensional permutation representations $k[V_4 \sqcup * \sqcup *]$ and
$k[(V_4 \mathbin{/} H_1) \sqcup (V_4 \mathbin{/} H_2) \sqcup (V_4 \mathbin{/} H_3)]$. -/
noncomputable def kleinFourPermFDRepIso (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    FDRep.of (Representation.ofMulAction k KleinFourGroup KleinFourPosSet.{u}) ≅
      FDRep.of (Representation.ofMulAction k KleinFourGroup KleinFourNegSet.{u}) := by
  let eP : KleinFourPosSet.{u} ≃ Fin 6 := Equiv.ulift.trans kleinPosEquivFin6
  let eN : KleinFourNegSet.{u} ≃ Fin 6 := Equiv.ulift.trans kleinNegEquivFin6
  let LP : k[KleinFourPosSet.{u}] ≃ₗ[k] (Fin 6 → k) :=
    (MonoidAlgebra.coeffLinearEquiv k).trans
      ((Finsupp.domLCongr eP).trans (Finsupp.linearEquivFunOnFinite k k (Fin 6)))
  let LN : k[KleinFourNegSet.{u}] ≃ₗ[k] (Fin 6 → k) :=
    (MonoidAlgebra.coeffLinearEquiv k).trans
      ((Finsupp.domLCongr eN).trans (Finsupp.linearEquivFunOnFinite k k (Fin 6)))
  let L : k[KleinFourPosSet.{u}] ≃ₗ[k] k[KleinFourNegSet.{u}] :=
    LP.trans ((kleinSixLinearEquiv k h2).trans LN.symm)
  refine L.toFDRepIso fun g z ↦ ?_
  have h : (LN.toLinearMap ∘ₗ L.toLinearMap ∘ₗ
      Representation.ofMulAction k KleinFourGroup KleinFourPosSet.{u} g) =
      (LN.toLinearMap ∘ₗ Representation.ofMulAction k KleinFourGroup KleinFourNegSet.{u} g ∘ₗ
        L.toLinearMap) := by
    refine MonoidAlgebra.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
    obtain ⟨a, b, rfl⟩ : ∃ a b : ZMod 2, g = Multiplicative.ofAdd (a, b) :=
      ⟨(Multiplicative.toAdd g).1, (Multiplicative.toAdd g).2, rfl⟩
    let i : Fin 6 := eP x
    have hx : x = eP.symm i := (eP.symm_apply_apply x).symm
    rw [hx]
    ext j
    simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply,
      Representation.ofMulAction_single, LinearEquiv.coe_toLinearMap]
    have hLHS : LN (L (MonoidAlgebra.single (Multiplicative.ofAdd (a, b) • eP.symm i) 1)) j =
        (kleinMatA j (kleinPosTable a b i) : k) := by
      have hPerm : eP (Multiplicative.ofAdd (a, b) • eP.symm i) = kleinPosTable a b i :=
        kleinPosPerm_eq a b i
      simp only [L, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
      have hLP : LP (MonoidAlgebra.single (Multiplicative.ofAdd (a, b) • eP.symm i) 1) =
          Pi.single (kleinPosTable a b i) 1 := by
        ext m
        simp [LP, Finsupp.single_apply, Pi.single_apply, ← hPerm, eq_comm]
      rw [hLP]
      simp [kleinSixLinearEquiv]
    have hRHS : LN (Representation.ofMulAction k KleinFourGroup KleinFourNegSet.{u}
          (Multiplicative.ofAdd (a, b)) (L (MonoidAlgebra.single (eP.symm i) 1))) j =
        (kleinMatA (kleinNegTable a b j) i : k) := by
      have hInv : (Multiplicative.ofAdd (a, b))⁻¹ = Multiplicative.ofAdd (a, b) := by
        rw [← ofAdd_neg]
        congr 1
        fin_cases a <;> fin_cases b <;> decide
      have hLP : LP (MonoidAlgebra.single (eP.symm i) 1) = Pi.single i 1 := by
        ext m
        simp [LP, Finsupp.single_apply, Pi.single_apply, eq_comm]
      have hCoeff : ∀ y : KleinFourNegSet.{u},
          (L (MonoidAlgebra.single (eP.symm i) 1)).coeff y =
            kleinSixLinearEquiv k h2 (LP (MonoidAlgebra.single (eP.symm i) 1)) (eN y) := by
        intro y
        let w := kleinSixLinearEquiv k h2 (LP (MonoidAlgebra.single (eP.symm i) 1))
        have hy : LN (LN.symm w) (eN y) = w (eN y) := congrFun (LN.apply_symm_apply w) (eN y)
        have hLN_y : ∀ v : k[KleinFourNegSet.{u}], LN v (eN y) = v.coeff y := fun v ↦ by
          simp [LN]
        rw [hLN_y] at hy
        exact hy
      have hLN : ∀ v : k[KleinFourNegSet.{u}], LN v j = v.coeff (eN.symm j) := fun v ↦ by
        simp [LN]
      rw [hLN, Representation.coeff_ofMulAction, hInv, hCoeff, hLP]
      have hNPerm : eN (Multiplicative.ofAdd (a, b) • eN.symm j) = kleinNegTable a b j :=
        kleinNegPerm_eq a b j
      rw [hNPerm]
      simp [kleinSixLinearEquiv]
    rw [hLHS, hRHS, kleinMatA_intertwines]
  exact LN.injective (DFunLike.congr_fun h z)

/-- Over any field $k$ with $(2 : k) \neq 0$, `kleinFourKernelElem` lies in the kernel of the
permutation linearization homomorphism $\mathrm{lin}_{k, V_4} : B(V_4) \to+* R_k(V_4)$. -/
@[simp, grind =]
theorem toRepRing_kleinFourKernelElem (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    toRepRing k KleinFourGroup kleinFourKernelElem = 0 := by
  rw [kleinFourKernelElem_eq_pos_sub_neg.{u}, map_sub, toRepRing_of, toRepRing_of,
    TauCeti.SplitK0.of_congr.{u} (kleinFourPermFDRepIso k h2), sub_self]

/-- **Klein Four-Group Non-Injectivity**: over any field $k$ with $(2 : k) \neq 0$, the permutation
linearization ring homomorphism $\mathrm{lin}_{k, V_4} : B(V_4) \to+* R_k(V_4)$ is not injective. -/
theorem not_injective_toRepRing_kleinFour (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    ¬ Function.Injective (toRepRing k KleinFourGroup) := by
  intro hinj
  refine kleinFourKernelElem_ne_zero (hinj ?_)
  rw [toRepRing_kleinFourKernelElem k h2, map_zero]

/-- In particular, over any field $k$ of characteristic zero, the permutation linearization ring
homomorphism $\mathrm{lin}_{k, V_4} : B(V_4) \to+* R_k(V_4)$ is not injective. -/
theorem not_injective_toRepRing_kleinFour_of_charZero (k : Type u) [Field k] [CharZero k] :
    ¬ Function.Injective (toRepRing k KleinFourGroup) :=
  not_injective_toRepRing_kleinFour k two_ne_zero

end KleinFour

end MonoidBurnsideRing

namespace BurnsideRing

section Companion

/-- Companion permutation linearization ring homomorphism `BurnsideRing G →+* TauCeti.repRing k G`
for a finite group $G$, obtained by transporting `PaperLib.MonoidBurnsideRing.toRepRing` along
`PaperLib.MonoidBurnsideRing.equivBurnsideRing`. -/
noncomputable def toRepRing (k : Type u) (G : Type v) [Field k] [Group G] [Finite G] :
    _root_.BurnsideRing G →+* TauCeti.repRing k G :=
  (MonoidBurnsideRing.toRepRing k G).comp (MonoidBurnsideRing.equivBurnsideRing G).symm.toRingHom

/-- Definitional formula for `PaperLib.BurnsideRing.toRepRing k G` via
`PaperLib.MonoidBurnsideRing.toRepRing` and
`(PaperLib.MonoidBurnsideRing.equivBurnsideRing G).symm`. -/
theorem toRepRing_def (k : Type u) (G : Type v) [Field k] [Group G] [Finite G] :
    toRepRing k G =
      (MonoidBurnsideRing.toRepRing k G).comp
        (MonoidBurnsideRing.equivBurnsideRing G).symm.toRingHom := (rfl)

/-- `PaperLib.BurnsideRing.toRepRing` sends `BurnsideRing.ofMulAction X` to the split Grothendieck
class of `FDRep.of (Representation.ofMulAction k G X)`. -/
@[simp, grind =]
theorem toRepRing_ofMulAction (k : Type u) {G : Type v} [Field k] [Group G] [Finite G]
    (X : Type u) [MulAction G X] [Finite X] :
    toRepRing k G (_root_.BurnsideRing.ofMulAction X) =
      TauCeti.SplitK0.of (FDRep.of (Representation.ofMulAction k G X)) := by
  rw [toRepRing_def, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    MonoidBurnsideRing.equivBurnsideRing_symm_ofMulAction, MonoidBurnsideRing.toRepRing_of]

/-- Virtual-character / cyclic-mark bridge for `PaperLib.BurnsideRing.toRepRing` on a finite
group $G$. -/
@[simp, grind =]
theorem repRingCharacter_burnsideToRepRing_apply (k : Type u) {G : Type v} [Field k] [Group G]
    [Finite G] (a : _root_.BurnsideRing G) (g : G) :
    TauCeti.repRingCharacter k G (toRepRing k G a) g =
      (_root_.BurnsideRing.markRingHom (OrbitType.mk (Subgroup.zpowers g)) a : k) := by
  rw [toRepRing_def, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    MonoidBurnsideRing.repRingCharacter_toRepRing_apply,
    MonoidBurnsideRing.markHom_equivBurnsideRing_symm]

/-- For a finite cyclic group $G$ and field $k$ of characteristic zero, the permutation
linearization homomorphism `PaperLib.BurnsideRing.toRepRing k G` is injective. -/
theorem burnsideToRepRing_injective_of_isCyclic (k : Type u) (G : Type v) [Field k] [CharZero k]
    [Group G] [Finite G] [IsCyclic G] :
    Function.Injective (PaperLib.BurnsideRing.toRepRing k G) :=
  (MonoidBurnsideRing.toRepRing_injective_of_isCyclic k G).comp
    (MonoidBurnsideRing.equivBurnsideRing G).symm.injective

end Companion

end BurnsideRing

end PaperLib
