module

public import PaperLib.AlgebraicGeometry.Stack.QuotientInertia
public import PaperLib.RingTheory.WittVector.Truncated
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.NNRat.Lemmas

import Mathlib.Algebra.CharP.Quotient
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic

/-!
# Commuting Quotient Groupoids, Drinfeld–Witt Stacks, and Teichmüller–Verschiebung Splittings

Associativity of double additive quotient groupoids $[Q_B / C] \simeq [Q_C / B]$ arising from
commuting short exact sequences on an abelian group $A$, applied to the Drinfeld–Witt quotient
equivalence $[\mathbb{G}_a(R) / W(R)[F^m]] \simeq [F_*^m W(R) / F_* W(R)]$, its Bökstedt
specialization at $m = 0$, the Teichmüller–Verschiebung product splitting
$[F_*^m W(R) / F_* W(R)] \simeq \mathrm{Discrete}(R) \times \mathsf{B}(W(R)[F^m])$ over semiperfect
rings of characteristic $p$, and explicit strict-inclusion and semiperfect nontriviality witnesses
for $W(R)[F^n] \subsetneq W(R)[F^{n+1}]$.

## Main declarations

- **Commuting additive quotient groupoids**: `addTransMulAction`, `doubleAddTransMulAction`,
  `trivialStabilizerActionGrpdEquivDiscrete`, `surjectiveActionGrpdEquivClassifying`,
  `doubleActionGrpdEquivLeft`, `doubleActionGrpdSwapEquiv`, `doubleActionGrpdEquivRight`,
  `commutingQuotientGrpdEquiv`, `actionGrpdProdSplitEquiv`.
- **Witt Frobenius iterates and exactness**: `wittFrobeniusIter`, `wittFrobeniusKernel`,
  `wittFrobeniusIter_verschiebung`, `wittFrobeniusIter_succ_verschiebung`,
  `wittFrobeniusIter_surjective`, `ker_wittConstantCoeff_eq_range_verschiebung`,
  `ker_wittFrobeniusIter_rangeRestrict`.
- **Drinfeld–Witt quotient equivalences**: `wittQuotientRangeEquiv`, `wittQuotientGrpdEquiv`,
  `bokstedtQuotientGrpdEquiv`.
- **Teichmüller–Verschiebung splitting**: `teichmullerVerschiebungEquiv`,
  `teichmuller_add_verschiebung_add_verschiebung`,
  `teichmuller_add_verschiebung_add_frobeniusIter_verschiebung`,
  `wittQuotientSplitEquiv`, `wittKernelQuotientSplitEquiv`.
- **Strict-inclusion & semiperfect nontriviality witnesses**: `wittFrobeniusKernel_strictMono`,
  `polyTruncIdeal`, `teichmuller_mem_wittFrobeniusKernel_succ`,
  `teichmuller_not_mem_wittFrobeniusKernel`, `wittFrobeniusKernel_lt_succ_polyQuot`,
  `nnRatTruncIdeal`, `SemiperfectTruncRing`, `semiperfectTruncRing_frobenius_surjective`,
  `nontrivial_wittFrobeniusKernel_semiperfectTruncRing`.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

open CategoryTheory
open PaperLib.AlgebraicGeometry

/-! ### 1. General Commuting Additive Quotient Groupoid Associativity -/

section AdditiveActions

/-- Left translation action of `Multiplicative G` on an additive commutative group `X` along an
additive homomorphism `f : G →+ X`, given by `g • x = x + f (toAdd g)`. -/
@[instance_reducible]
def addTransMulAction {G X : Type u} [AddCommGroup G] [AddCommGroup X] (f : G →+ X) :
    MulAction (Multiplicative G) X where
  smul g x := x + f (Multiplicative.toAdd g)
  one_smul x := by change x + f 0 = x; rw [map_zero, add_zero]
  mul_smul g₁ g₂ x := by
    change x + f (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂) =
      (x + f (Multiplicative.toAdd g₂)) + f (Multiplicative.toAdd g₁)
    rw [map_add, add_assoc, add_comm (f (Multiplicative.toAdd g₂))]

/-- Definitional evaluation of `addTransMulAction`. -/
lemma addTransMulAction_smul {G X : Type u} [AddCommGroup G] [AddCommGroup X] (f : G →+ X)
    (g : Multiplicative G) (x : X) :
    @HSMul.hSMul (Multiplicative G) X X (@instHSMul _ _ (addTransMulAction f).toSMul) g x =
      x + f (Multiplicative.toAdd g) := rfl

/-- Left translation action of `Multiplicative (B × C)` on `A` along `φ : B →+ A` and `ψ : C →+ A`,
given by `(b, c) • a = a + φ b + ψ c`. -/
@[instance_reducible]
def doubleAddTransMulAction {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (φ : B →+ A) (ψ : C →+ A) : MulAction (Multiplicative (B × C)) A :=
  addTransMulAction (φ.coprod ψ)

/-- Definitional evaluation of `doubleAddTransMulAction`. -/
lemma doubleAddTransMulAction_smul {A B C : Type u} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (φ : B →+ A) (ψ : C →+ A) (bc : Multiplicative (B × C)) (a : A) :
    @HSMul.hSMul (Multiplicative (B × C)) A A
      (@instHSMul _ _ (doubleAddTransMulAction φ ψ).toSMul) bc a =
      a + φ (Multiplicative.toAdd bc).1 + ψ (Multiplicative.toAdd bc).2 := by
  change a + (φ (Multiplicative.toAdd bc).1 + ψ (Multiplicative.toAdd bc).2) = _; rw [add_assoc]

end AdditiveActions

section OneSidedGroupoidEquiv

/-- One-sided trivial-stabilizer equivalence: if `φ : B →+ A` is injective and `π : A →+ Q` is
surjective with `π.ker = φ.range`, then `[A / B] ≃ Discrete Q`. -/
noncomputable def trivialStabilizerActionGrpdEquivDiscrete {A B Q : Type u}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup Q] (φ : B →+ A) (π : A →+ Q)
    (hφ : Function.Injective φ) (hπ : Function.Surjective π) (hex : π.ker = φ.range) :
    @ActionGrpd (Multiplicative B) _ A (addTransMulAction φ) ≌ Discrete Q := by
  let _ : MulAction (Multiplicative B) A := addTransMulAction φ
  let s : Q → A := fun q ↦ (hπ q).choose
  have hs (q : Q) : π (s q) = q := (hπ q).choose_spec
  have hker (a : A) : π a = 0 ↔ ∃ b : B, φ b = a := by
    rw [← AddMonoidHom.mem_ker, hex, AddMonoidHom.mem_range]
  have hshift (a : A) : ∃ b : B, a + φ b = s (π a) := by
    obtain ⟨b, hb⟩ := (hker (s (π a) - a)).mp (by rw [map_sub, hs, sub_self])
    exact ⟨b, by rw [hb, add_sub_cancel]⟩
  let shiftB : A → B := fun a ↦ (hshift a).choose
  have hshiftB (a : A) : a + φ (shiftB a) = s (π a) := (hshift a).choose_spec
  exact
    { functor :=
        { obj := fun x ↦ Discrete.mk (π x.obj)
          map := fun {x y} f ↦ Discrete.eqToHom (by
            have hf : x.obj + φ (Multiplicative.toAdd f.1) = y.obj := f.2
            have hφ0 : π (φ (Multiplicative.toAdd f.1)) = 0 := (hker _).mpr ⟨_, rfl⟩
            have hπf := congrArg π hf; rwa [map_add, hφ0, add_zero] at hπf) }
      inverse :=
        { obj := fun q ↦ ⟨s q.as⟩
          map := fun {q₁ q₂} e ↦ ⟨1, by rw [Discrete.eq_of_hom e]; exact one_smul _ _⟩
          map_id := fun _ ↦ ActionGrpd.hom_ext rfl
          map_comp := fun _ _ ↦ ActionGrpd.hom_ext (mul_one 1).symm }
      unitIso := NatIso.ofComponents
        (fun x ↦
          { hom := ⟨Multiplicative.ofAdd (shiftB x.obj), hshiftB x.obj⟩
            inv := ⟨(Multiplicative.ofAdd (shiftB x.obj))⁻¹, by
              change s (π x.obj) + φ (-shiftB x.obj) = x.obj
              rw [map_neg, ← hshiftB x.obj, add_neg_cancel_right]⟩
            hom_inv_id := ActionGrpd.hom_ext (inv_mul_cancel _)
            inv_hom_id := ActionGrpd.hom_ext (mul_inv_cancel _) })
        (fun {x y} f ↦ ActionGrpd.hom_ext <| Multiplicative.toAdd.injective <| hφ <| by
          have hf : x.obj + φ (Multiplicative.toAdd f.1) = y.obj := f.2
          have hπxy : π x.obj = π y.obj := by
            have hφ0 : π (φ (Multiplicative.toAdd f.1)) = 0 := (hker _).mpr ⟨_, rfl⟩
            have := congrArg π hf; rwa [map_add, hφ0, add_zero] at this
          change φ (shiftB y.obj + Multiplicative.toAdd f.1) = φ (0 + shiftB x.obj)
          rw [map_add, zero_add, add_comm (φ (shiftB y.obj))]
          have h1 : x.obj + (φ (Multiplicative.toAdd f.1) + φ (shiftB y.obj)) = s (π x.obj) := by
            rw [← add_assoc, hf, hshiftB y.obj, hπxy]
          exact add_left_cancel (h1.trans (hshiftB x.obj).symm))
      counitIso := NatIso.ofComponents (fun q ↦ eqToIso (Discrete.ext (hs q.as)))
        (fun _ ↦ Subsingleton.elim _ _)
      functor_unitIso_comp := fun _ ↦ Subsingleton.elim _ _ }

/-- Forward object formula for `trivialStabilizerActionGrpdEquivDiscrete`. -/
lemma trivialStabilizerActionGrpdEquivDiscrete_functor_obj {A B Q : Type u}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup Q] (φ : B →+ A) (π : A →+ Q)
    (hφ : Function.Injective φ) (hπ : Function.Surjective π) (hex : π.ker = φ.range)
    (x : @ActionGrpd (Multiplicative B) _ A (addTransMulAction φ)) :
    (trivialStabilizerActionGrpdEquivDiscrete φ π hφ hπ hex).functor.obj x =
      Discrete.mk (π (@ActionGrpd.obj (Multiplicative B) _ A (addTransMulAction φ) x)) := rfl

/-- One-sided transitive-action equivalence: if `ψ : C →+ A` is surjective with kernel `K = ψ.ker`,
then `[A / C] ≃ SingleObj (Multiplicative K)`. -/
noncomputable def surjectiveActionGrpdEquivClassifying {A C : Type u}
    [AddCommGroup A] [AddCommGroup C] (ψ : C →+ A) (hψ : Function.Surjective ψ) :
    @ActionGrpd (Multiplicative C) _ A (addTransMulAction ψ) ≌
      SingleObj (Multiplicative ψ.ker) := by
  let _ : MulAction (Multiplicative C) A := addTransMulAction ψ
  let liftC : A → C := fun a ↦ (hψ a).choose
  have hliftC (a : A) : ψ (liftC a) = a := (hψ a).choose_spec
  exact
    { functor :=
        { obj := fun _ ↦ SingleObj.star (Multiplicative ψ.ker)
          map := fun {x y} f ↦
            (Multiplicative.ofAdd ⟨Multiplicative.toAdd f.1 + liftC x.obj - liftC y.obj, by
                rw [AddMonoidHom.mem_ker, map_sub, map_add, hliftC, hliftC]
                have hf : x.obj + ψ (Multiplicative.toAdd f.1) = y.obj := f.2
                rw [add_comm, hf, sub_self]⟩ : Multiplicative ψ.ker)
          map_id := fun x ↦ Multiplicative.toAdd.injective <| Subtype.ext <| by
            change (0 : C) + liftC x.obj - liftC x.obj = 0; rw [zero_add, sub_self]
          map_comp := fun {x y z} f k ↦ Multiplicative.toAdd.injective <| Subtype.ext <| by
            change Multiplicative.toAdd k.1 + Multiplicative.toAdd f.1 + liftC x.obj - liftC z.obj =
              (Multiplicative.toAdd k.1 + liftC y.obj - liftC z.obj) +
                (Multiplicative.toAdd f.1 + liftC x.obj - liftC y.obj); abel }
      inverse :=
        { obj := fun _ ↦ ⟨0⟩
          map := fun k ↦ let k' : ψ.ker := Multiplicative.toAdd k;
            ⟨Multiplicative.ofAdd k'.1, by
              change (0 : A) + ψ k'.1 = 0; rw [zero_add, AddMonoidHom.mem_ker.mp k'.2]⟩
          map_id := fun _ ↦ ActionGrpd.hom_ext rfl
          map_comp := fun _ _ ↦ ActionGrpd.hom_ext rfl }
      unitIso := NatIso.ofComponents
        (fun x ↦
          { hom := ⟨Multiplicative.ofAdd (-liftC x.obj), by
              change x.obj + ψ (-liftC x.obj) = 0; rw [map_neg, hliftC, add_neg_cancel]⟩
            inv := ⟨Multiplicative.ofAdd (liftC x.obj), by
              change (0 : A) + ψ (liftC x.obj) = x.obj; rw [zero_add, hliftC]⟩
            hom_inv_id := ActionGrpd.hom_ext <| Multiplicative.toAdd.injective <| by
              change liftC x.obj + (-liftC x.obj) = 0; exact add_neg_cancel _
            inv_hom_id := ActionGrpd.hom_ext <| Multiplicative.toAdd.injective <| by
              change (-liftC x.obj) + liftC x.obj = 0; exact neg_add_cancel _ })
        (fun {x y} f ↦ ActionGrpd.hom_ext <| Multiplicative.toAdd.injective <| by
          change (-liftC y.obj) + Multiplicative.toAdd f.1 =
            (Multiplicative.toAdd f.1 + liftC x.obj - liftC y.obj) + (-liftC x.obj); abel)
      counitIso := NatIso.ofComponents
        (fun _ ↦
          { hom := (Multiplicative.ofAdd ⟨liftC 0, hliftC 0⟩ : Multiplicative ψ.ker)
            inv := (Multiplicative.ofAdd ⟨-liftC 0, by
              rw [AddMonoidHom.mem_ker, map_neg, hliftC, neg_zero]⟩ : Multiplicative ψ.ker)
            hom_inv_id := Multiplicative.toAdd.injective <| Subtype.ext <| by
              change (-liftC 0) + liftC 0 = 0; exact neg_add_cancel _
            inv_hom_id := Multiplicative.toAdd.injective <| Subtype.ext <| by
              change liftC 0 + (-liftC 0) = 0; exact add_neg_cancel _ })
        (fun k ↦ Multiplicative.toAdd.injective <| Subtype.ext <| by
          let k' : ψ.ker := Multiplicative.toAdd k
          change liftC 0 + (k'.1 + liftC 0 - liftC 0) = k'.1 + liftC 0; abel)
      functor_unitIso_comp := fun x ↦ Multiplicative.toAdd.injective <| Subtype.ext <| by
        change liftC 0 + ((-liftC x.obj) + liftC x.obj - liftC 0) = 0; abel }

/-- Morphism formula for the inverse functor of `surjectiveActionGrpdEquivClassifying`. -/
lemma surjectiveActionGrpdEquivClassifying_inverse_map_val {A C : Type u}
    [AddCommGroup A] [AddCommGroup C] (ψ : C →+ A) (hψ : Function.Surjective ψ)
    {x y : SingleObj (Multiplicative ψ.ker)} (k : x ⟶ y) :
    ((surjectiveActionGrpdEquivClassifying ψ hψ).inverse.map k).1 =
      Multiplicative.ofAdd (Multiplicative.toAdd (k : Multiplicative ψ.ker)).1 := rfl

end OneSidedGroupoidEquiv

section DoubleQuotientEquiv

variable {A B C Q_B Q_C : Type u}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup Q_B] [AddCommGroup Q_C]

/-- Left reduction of a commuting double additive action groupoid: if `φ : B →+ A` is injective
and `π_B : A →+ Q_B` is surjective with `π_B.ker = φ.range`, then
`[A / (B × C)] ≃ [Q_B / C]` where `C` acts on `Q_B` via `π_B ∘ ψ`. -/
noncomputable def doubleActionGrpdEquivLeft (φ : B →+ A) (ψ : C →+ A) (π_B : A →+ Q_B)
    (hφ : Function.Injective φ) (hπ_B : Function.Surjective π_B) (hex_B : π_B.ker = φ.range) :
    @ActionGrpd (Multiplicative (B × C)) _ A (doubleAddTransMulAction φ ψ) ≌
      @ActionGrpd (Multiplicative C) _ Q_B (addTransMulAction (π_B.comp ψ)) := by
  let _ : MulAction (Multiplicative (B × C)) A := doubleAddTransMulAction φ ψ
  let _ : MulAction (Multiplicative C) Q_B := addTransMulAction (π_B.comp ψ)
  let s : Q_B → A := fun q ↦ (hπ_B q).choose
  have hs (q : Q_B) : π_B (s q) = q := (hπ_B q).choose_spec
  have hker (a : A) : π_B a = 0 ↔ ∃ b : B, φ b = a := by
    rw [← AddMonoidHom.mem_ker, hex_B, AddMonoidHom.mem_range]
  have hlift (q₁ q₂ : Q_B) (c : C) (hc : q₁ + π_B (ψ c) = q₂) :
      ∃ b : B, s q₁ + φ b + ψ c = s q₂ := by
    obtain ⟨b, hb⟩ := (hker (s q₂ - s q₁ - ψ c)).mp (by
      rw [map_sub, map_sub, hs, hs, ← hc]; abel)
    exact ⟨b, by rw [hb]; abel⟩
  let liftB (q₁ q₂ : Q_B) (c : C) (hc : q₁ + π_B (ψ c) = q₂) : B := (hlift q₁ q₂ c hc).choose
  have hliftB (q₁ q₂ : Q_B) (c : C) (hc : q₁ + π_B (ψ c) = q₂) :
      s q₁ + φ (liftB q₁ q₂ c hc) + ψ c = s q₂ := (hlift q₁ q₂ c hc).choose_spec
  have hunit (a : A) : ∃ b : B, a + φ b + ψ 0 = s (π_B a) := by
    obtain ⟨b, hb⟩ := (hker (s (π_B a) - a)).mp (by rw [map_sub, hs, sub_self])
    exact ⟨b, by rw [hb, map_zero, add_zero, add_sub_cancel]⟩
  let unitB (a : A) : B := (hunit a).choose
  have hunitB (a : A) : a + φ (unitB a) + ψ 0 = s (π_B a) := (hunit a).choose_spec
  exact
    { functor :=
        { obj := fun x ↦ ⟨π_B x.obj⟩
          map := fun {x y} f ↦
            ⟨Multiplicative.ofAdd (Multiplicative.toAdd f.1).2, by
              have hf : x.obj + φ (Multiplicative.toAdd f.1).1 +
                  ψ (Multiplicative.toAdd f.1).2 = y.obj := by
                simpa [doubleAddTransMulAction_smul] using f.2
              have hφ0 : π_B (φ (Multiplicative.toAdd f.1).1) = 0 := (hker _).mpr ⟨_, rfl⟩
              have hπf := congrArg π_B hf; rwa [map_add, map_add, hφ0, add_zero] at hπf⟩
          map_id := fun _ ↦ ActionGrpd.hom_ext rfl
          map_comp := fun _ _ ↦ ActionGrpd.hom_ext rfl }
      inverse :=
        { obj := fun q ↦ ⟨s q.obj⟩
          map := fun {q₁ q₂} f ↦
            let c : C := Multiplicative.toAdd f.1
            ⟨Multiplicative.ofAdd (liftB q₁.obj q₂.obj c f.2, c), by
              change s q₁.obj + (φ (liftB q₁.obj q₂.obj c f.2) + ψ c) = s q₂.obj
              rw [← add_assoc]; exact hliftB q₁.obj q₂.obj c f.2⟩
          map_id := fun q ↦ ActionGrpd.hom_ext <| Multiplicative.toAdd.injective <| Prod.ext
            (hφ <| by
              have hc0 : q.obj + π_B (ψ 0) = q.obj := by rw [map_zero, map_zero, add_zero]
              have h := hliftB q.obj q.obj 0 hc0
              have h' : s q.obj + φ (liftB q.obj q.obj 0 hc0) = s q.obj := by
                calc s q.obj + φ (liftB q.obj q.obj 0 hc0)
                    = s q.obj + φ (liftB q.obj q.obj 0 hc0) + ψ 0 := by rw [map_zero, add_zero]
                  _ = s q.obj := h
              change φ (liftB q.obj q.obj 0 hc0) = φ 0
              exact (add_left_cancel (h'.trans (add_zero (s q.obj)).symm)).trans (map_zero φ).symm)
            rfl
          map_comp := fun {q₁ q₂ q₃} f k ↦ ActionGrpd.hom_ext <| Multiplicative.toAdd.injective <|
            Prod.ext (hφ <| by
              let cf : C := Multiplicative.toAdd f.1
              let ck : C := Multiplicative.toAdd k.1
              have hfk := hliftB q₁.obj q₃.obj (ck + cf) (f ≫ k).2
              have hf := hliftB q₁.obj q₂.obj cf f.2
              have hk := hliftB q₂.obj q₃.obj ck k.2
              change φ (liftB q₁.obj q₃.obj (ck + cf) (f ≫ k).2) =
                φ (liftB q₂.obj q₃.obj ck k.2 + liftB q₁.obj q₂.obj cf f.2)
              rw [map_add]
              apply add_left_cancel (a := s q₁.obj)
              apply add_right_cancel (b := ψ (ck + cf))
              rw [hfk, map_add, ← hk, ← hf]; abel)
            rfl }
      unitIso := NatIso.ofComponents
        (fun x ↦
          { hom := ⟨Multiplicative.ofAdd (unitB x.obj, (0 : C)), by
              change x.obj + (φ (unitB x.obj) + ψ 0) = s (π_B x.obj)
              rw [← add_assoc]; exact hunitB x.obj⟩
            inv := ⟨Multiplicative.ofAdd (-unitB x.obj, (0 : C)), by
              change s (π_B x.obj) + (φ (-unitB x.obj) + ψ 0) = x.obj
              rw [map_neg, map_zero, add_zero, ← hunitB x.obj, map_zero, add_zero,
                add_neg_cancel_right]⟩
            hom_inv_id := ActionGrpd.hom_ext <| Multiplicative.toAdd.injective <|
              Prod.ext (neg_add_cancel _) (add_zero _)
            inv_hom_id := ActionGrpd.hom_ext <| Multiplicative.toAdd.injective <|
              Prod.ext (add_neg_cancel _) (add_zero _) })
        (fun {x y} f ↦ ActionGrpd.hom_ext <| Multiplicative.toAdd.injective <| Prod.ext
          (hφ <| by
            let bf : B := (Multiplicative.toAdd f.1).1
            let cf : C := (Multiplicative.toAdd f.1).2
            have hf : x.obj + φ bf + ψ cf = y.obj := by
              simpa [doubleAddTransMulAction_smul] using f.2
            have hπf : π_B x.obj + π_B (ψ cf) = π_B y.obj := by
              have hφ0 : π_B (φ bf) = 0 := (hker _).mpr ⟨bf, rfl⟩
              have h := congrArg π_B hf; rwa [map_add, map_add, hφ0, add_zero] at h
            have hl := hliftB (π_B x.obj) (π_B y.obj) cf hπf
            have hux := hunitB x.obj; have huy := hunitB y.obj
            rw [map_zero, add_zero] at hux huy
            change φ (unitB y.obj + bf) = φ (liftB (π_B x.obj) (π_B y.obj) cf hπf + unitB x.obj)
            rw [map_add, map_add]
            apply add_left_cancel (a := x.obj)
            apply add_right_cancel (b := ψ cf)
            calc x.obj + (φ (unitB y.obj) + φ bf) + ψ cf
                = (x.obj + φ bf + ψ cf) + φ (unitB y.obj) := by abel
              _ = s (π_B y.obj) := by rw [hf, huy]
              _ = s (π_B x.obj) + φ (liftB (π_B x.obj) (π_B y.obj) cf hπf) + ψ cf := hl.symm
              _ = x.obj + (φ (liftB (π_B x.obj) (π_B y.obj) cf hπf) + φ (unitB x.obj)) +
                    ψ cf := by rw [← hux]; abel)
          (by change (0 : C) + (Multiplicative.toAdd f.1).2 = (Multiplicative.toAdd f.1).2 + 0
              rw [zero_add, add_zero]))
      counitIso := NatIso.ofComponents
        (fun q ↦
          { hom := ⟨1, by change π_B (s q.obj) + π_B (ψ 0) = q.obj; rw [hs, map_zero, map_zero,
              add_zero]⟩
            inv := ⟨1, by change q.obj + π_B (ψ 0) = π_B (s q.obj); rw [hs, map_zero, map_zero,
              add_zero]⟩
            hom_inv_id := ActionGrpd.hom_ext (mul_one 1)
            inv_hom_id := ActionGrpd.hom_ext (mul_one 1) })
        (fun {q₁ q₂} f ↦ ActionGrpd.hom_ext <| by
          change (1 : Multiplicative C) * f.1 = f.1 * 1; rw [one_mul, mul_one])
      functor_unitIso_comp := fun _ ↦ ActionGrpd.hom_ext (mul_one 1) }

/-- Forward object formula for `doubleActionGrpdEquivLeft`. -/
lemma doubleActionGrpdEquivLeft_functor_obj (φ : B →+ A) (ψ : C →+ A)
    (π_B : A →+ Q_B) (hφ : Function.Injective φ) (hπ_B : Function.Surjective π_B)
    (hex_B : π_B.ker = φ.range)
    (x : @ActionGrpd (Multiplicative (B × C)) _ A (doubleAddTransMulAction φ ψ)) :
    @ActionGrpd.obj (Multiplicative C) _ Q_B (addTransMulAction (π_B.comp ψ))
        ((doubleActionGrpdEquivLeft φ ψ π_B hφ hπ_B hex_B).functor.obj x) =
      π_B (@ActionGrpd.obj (Multiplicative (B × C)) _ A (doubleAddTransMulAction φ ψ) x) := rfl

/-- Forward morphism formula for `doubleActionGrpdEquivLeft`. -/
lemma doubleActionGrpdEquivLeft_functor_map_val (φ : B →+ A) (ψ : C →+ A)
    (π_B : A →+ Q_B) (hφ : Function.Injective φ) (hπ_B : Function.Surjective π_B)
    (hex_B : π_B.ker = φ.range)
    {x y : @ActionGrpd (Multiplicative (B × C)) _ A (doubleAddTransMulAction φ ψ)} (f : x ⟶ y) :
    ((doubleActionGrpdEquivLeft φ ψ π_B hφ hπ_B hex_B).functor.map f).1 =
      Multiplicative.ofAdd (Multiplicative.toAdd f.1).2 := rfl

/-- Swap equivalence `[A / (B × C)] ≃ [A / (C × B)]` for commuting double additive actions. -/
def doubleActionGrpdSwapEquiv (φ : B →+ A) (ψ : C →+ A) :
    @ActionGrpd (Multiplicative (B × C)) _ A (doubleAddTransMulAction φ ψ) ≌
      @ActionGrpd (Multiplicative (C × B)) _ A (doubleAddTransMulAction ψ φ) := by
  let _ : MulAction (Multiplicative (B × C)) A := doubleAddTransMulAction φ ψ
  let _ : MulAction (Multiplicative (C × B)) A := doubleAddTransMulAction ψ φ
  exact
    { functor :=
        { obj := fun x ↦ ⟨x.obj⟩
          map := fun {x y} f ↦
            ⟨Multiplicative.ofAdd (Multiplicative.toAdd f.1).swap, by
              have hf : x.obj + φ (Multiplicative.toAdd f.1).1 +
                  ψ (Multiplicative.toAdd f.1).2 = y.obj := by
                simpa [doubleAddTransMulAction_smul] using f.2
              change x.obj + (ψ (Multiplicative.toAdd f.1).2 + φ (Multiplicative.toAdd f.1).1) =
                y.obj
              rw [add_comm (ψ _), ← add_assoc]; exact hf⟩
          map_id := fun _ ↦ ActionGrpd.hom_ext rfl
          map_comp := fun _ _ ↦ ActionGrpd.hom_ext rfl }
      inverse :=
        { obj := fun x ↦ ⟨x.obj⟩
          map := fun {x y} f ↦
            ⟨Multiplicative.ofAdd (Multiplicative.toAdd f.1).swap, by
              have hf : x.obj + ψ (Multiplicative.toAdd f.1).1 +
                  φ (Multiplicative.toAdd f.1).2 = y.obj := by
                simpa [doubleAddTransMulAction_smul] using f.2
              change x.obj + (φ (Multiplicative.toAdd f.1).2 + ψ (Multiplicative.toAdd f.1).1) =
                y.obj
              rw [add_comm (φ _), ← add_assoc]; exact hf⟩
          map_id := fun _ ↦ ActionGrpd.hom_ext rfl
          map_comp := fun _ _ ↦ ActionGrpd.hom_ext rfl }
      unitIso := NatIso.ofComponents (fun x ↦ Iso.refl x) fun {x y} f ↦ ActionGrpd.hom_ext <| by
        change (1 : Multiplicative (B × C)) * f.1 = f.1 * 1; rw [one_mul, mul_one]
      counitIso := NatIso.ofComponents (fun x ↦ Iso.refl x) fun {x y} f ↦ ActionGrpd.hom_ext <| by
        change (1 : Multiplicative (C × B)) * f.1 = f.1 * 1; rw [one_mul, mul_one]
      functor_unitIso_comp := fun _ ↦ ActionGrpd.hom_ext (mul_one 1) }

/-- Right reduction of a commuting double additive action groupoid: if `ψ : C →+ A` is injective
and `π_C : A →+ Q_C` is surjective with `π_C.ker = ψ.range`, then
`[A / (B × C)] ≃ [Q_C / B]` where `B` acts on `Q_C` via `π_C ∘ φ`. -/
noncomputable def doubleActionGrpdEquivRight (φ : B →+ A) (ψ : C →+ A) (π_C : A →+ Q_C)
    (hψ : Function.Injective ψ) (hπ_C : Function.Surjective π_C) (hex_C : π_C.ker = ψ.range) :
    @ActionGrpd (Multiplicative (B × C)) _ A (doubleAddTransMulAction φ ψ) ≌
      @ActionGrpd (Multiplicative B) _ Q_C (addTransMulAction (π_C.comp φ)) :=
  (doubleActionGrpdSwapEquiv φ ψ).trans (doubleActionGrpdEquivLeft ψ φ π_C hψ hπ_C hex_C)

/-- Forward object formula for `doubleActionGrpdEquivRight`. -/
lemma doubleActionGrpdEquivRight_functor_obj (φ : B →+ A) (ψ : C →+ A)
    (π_C : A →+ Q_C) (hψ : Function.Injective ψ) (hπ_C : Function.Surjective π_C)
    (hex_C : π_C.ker = ψ.range)
    (x : @ActionGrpd (Multiplicative (B × C)) _ A (doubleAddTransMulAction φ ψ)) :
    @ActionGrpd.obj (Multiplicative B) _ Q_C (addTransMulAction (π_C.comp φ))
        ((doubleActionGrpdEquivRight φ ψ π_C hψ hπ_C hex_C).functor.obj x) =
      π_C (@ActionGrpd.obj (Multiplicative (B × C)) _ A (doubleAddTransMulAction φ ψ) x) := rfl

/-- Forward morphism formula for `doubleActionGrpdEquivRight`. -/
lemma doubleActionGrpdEquivRight_functor_map_val (φ : B →+ A) (ψ : C →+ A)
    (π_C : A →+ Q_C) (hψ : Function.Injective ψ) (hπ_C : Function.Surjective π_C)
    (hex_C : π_C.ker = ψ.range)
    {x y : @ActionGrpd (Multiplicative (B × C)) _ A (doubleAddTransMulAction φ ψ)} (f : x ⟶ y) :
    ((doubleActionGrpdEquivRight φ ψ π_C hψ hπ_C hex_C).functor.map f).1 =
      Multiplicative.ofAdd (Multiplicative.toAdd f.1).1 := rfl

/-- **Commuting additive quotient groupoid associativity (`[Q_B / C] ≃ [Q_C / B]`)**:
given two short exact sequences `0 → B →[φ] A →[π_B] Q_B → 0` and `0 → C →[ψ] A →[π_C] Q_C → 0` of
abelian groups, the induced quotient action groupoids `[Q_B / C]` and `[Q_C / B]` are canonically
equivalent via `[A / (B × C)]`. -/
noncomputable def commutingQuotientGrpdEquiv (φ : B →+ A) (ψ : C →+ A)
    (π_B : A →+ Q_B) (π_C : A →+ Q_C)
    (hφ : Function.Injective φ) (hπ_B : Function.Surjective π_B) (hex_B : π_B.ker = φ.range)
    (hψ : Function.Injective ψ) (hπ_C : Function.Surjective π_C) (hex_C : π_C.ker = ψ.range) :
    @ActionGrpd (Multiplicative C) _ Q_B (addTransMulAction (π_B.comp ψ)) ≌
      @ActionGrpd (Multiplicative B) _ Q_C (addTransMulAction (π_C.comp φ)) :=
  (doubleActionGrpdEquivLeft φ ψ π_B hφ hπ_B hex_B).symm.trans
    (doubleActionGrpdEquivRight φ ψ π_C hψ hπ_C hex_C)

end DoubleQuotientEquiv

/-! ### 2. Witt Frobenius Iterates, Exact Sequences, and Drinfeld–Witt Equivalences -/

section WittExactness

variable (p : ℕ) [hp : Fact p.Prime] (R : Type u) [CommRing R]

/-- The `m`-fold iterate of the Witt vector Frobenius ring endomorphism
`F^m : WittVector p R →+* WittVector p R`. -/
noncomputable def wittFrobeniusIter : ℕ → (WittVector p R →+* WittVector p R)
  | 0 => RingHom.id (WittVector p R)
  | m + 1 => (WittVector.frobenius : WittVector p R →+* WittVector p R).comp
      (wittFrobeniusIter m)

@[simp, grind =] lemma wittFrobeniusIter_zero :
    wittFrobeniusIter p R 0 = RingHom.id (WittVector p R) := rfl

@[simp, grind =] lemma wittFrobeniusIter_succ (m : ℕ) :
    wittFrobeniusIter p R (m + 1) =
      (WittVector.frobenius : WittVector p R →+* WittVector p R).comp
        (wittFrobeniusIter p R m) := rfl

@[grind =] lemma wittFrobeniusIter_apply (m : ℕ) (x : WittVector p R) :
    wittFrobeniusIter p R m x = (WittVector.frobenius (p := p) (R := R))^[m] x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [wittFrobeniusIter_succ, RingHom.comp_apply, ih, Function.iterate_succ_apply']

/-- The additive kernel `W(R)[F^m] = ker(F^m : W(R) →+ W(R))`. -/
noncomputable def wittFrobeniusKernel (m : ℕ) : AddSubgroup (WittVector p R) :=
  (wittFrobeniusIter p R m).toAddMonoidHom.ker

/-- Definitional unfolding of `wittFrobeniusKernel`. -/
lemma wittFrobeniusKernel_def (m : ℕ) :
    wittFrobeniusKernel p R m = (wittFrobeniusIter p R m).toAddMonoidHom.ker := rfl

@[simp, grind =] lemma mem_wittFrobeniusKernel_iff (m : ℕ) (x : WittVector p R) :
    x ∈ wittFrobeniusKernel p R m ↔ wittFrobeniusIter p R m x = 0 := Iff.rfl

@[simp, grind =] lemma wittFrobeniusKernel_zero :
    wittFrobeniusKernel p R 0 = ⊥ := by ext x; simp

/-- Monotonicity of the Frobenius kernel filtration: `n ≤ m → W(R)[F^n] ≤ W(R)[F^m]`. -/
theorem wittFrobeniusKernel_mono {n m : ℕ} (hnm : n ≤ m) :
    wittFrobeniusKernel p R n ≤ wittFrobeniusKernel p R m := by
  intro x hx; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm; clear hnm
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [mem_wittFrobeniusKernel_iff] at ih ⊢
    rw [← Nat.add_assoc, wittFrobeniusIter_succ, RingHom.comp_apply, ih, map_zero]

/-- Exactness of `0 → W(R) →[V] W(R) →[coeff_0] R → 0`: the additive kernel of `constantCoeff`
equals the range of `WittVector.verschiebung`. -/
theorem ker_wittConstantCoeff_eq_range_verschiebung :
    (WittVector.constantCoeff (p := p) (R := R)).toAddMonoidHom.ker =
      (WittVector.verschiebung (p := p) (R := R)).range := by
  ext x; rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  refine ⟨fun hx ↦ ?_, fun ⟨u, hu⟩ ↦ hu ▸ WittVector.verschiebung_coeff_zero u⟩
  obtain ⟨u, hu⟩ := WittVector.exists_eq_teichmuller_add_verschiebung x
  have hx0 : x.coeff 0 = 0 := hx
  rw [hx0, WittVector.teichmuller_zero, zero_add] at hu; exact ⟨u, hu.symm⟩

/-- Unconditional kernel exactness for `F^m` onto its subring range:
`ker(F^m.rangeRestrict) = range(W(R)[F^m].subtype)`. -/
theorem ker_wittFrobeniusIter_rangeRestrict (m : ℕ) :
    ((wittFrobeniusIter p R m).rangeRestrict).toAddMonoidHom.ker =
      (wittFrobeniusKernel p R m).subtype.range := by
  ext x; rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  exact ⟨fun hx ↦ ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ Subtype.ext y.2⟩

section CharP
variable [CharP R p]
@[simp, grind =] lemma coeff_wittFrobeniusIter (m : ℕ) (x : WittVector p R) (k : ℕ) :
    (wittFrobeniusIter p R m x).coeff k = x.coeff k ^ p ^ m := by
  rw [wittFrobeniusIter_apply, WittVector.iterate_frobenius_coeff]

/-- In characteristic `p`, `F^m ∘ V = V ∘ F^m` on `WittVector p R`. -/
@[simp, grind =] theorem wittFrobeniusIter_verschiebung (m : ℕ) (x : WittVector p R) :
    wittFrobeniusIter p R m (WittVector.verschiebung x) =
      WittVector.verschiebung (wittFrobeniusIter p R m x) := by
  rw [wittFrobeniusIter_apply, wittFrobeniusIter_apply]
  exact WittVector.verschiebung_frobenius_comm.symm.iterate_left m x

/-- For all `m : ℕ` in characteristic `p`, `F^{m+1}(V x) = p * F^m(x)`. -/
theorem wittFrobeniusIter_succ_verschiebung (m : ℕ) (x : WittVector p R) :
    wittFrobeniusIter p R (m + 1) (WittVector.verschiebung x) =
      (p : WittVector p R) * wittFrobeniusIter p R m x := by
  rw [wittFrobeniusIter_verschiebung, wittFrobeniusIter_succ, RingHom.comp_apply,
    WittVector.verschiebung_frobenius, mul_comm]

/-- If Frobenius `r ↦ r ^ p` is surjective on `R` (semiperfect `R`), then every iterate
`F^m : W(R) →+* W(R)` is surjective. -/
theorem wittFrobeniusIter_surjective (hF : Function.Surjective (frobenius R p)) (m : ℕ) :
    Function.Surjective (wittFrobeniusIter p R m) := by
  induction m with
  | zero => exact Function.surjective_id
  | succ m ih =>
    have hF1 : Function.Surjective (WittVector.frobenius (p := p) (R := R)) := fun y ↦
      ⟨WittVector.mk p fun n ↦ (hF (y.coeff n)).choose, WittVector.ext fun n ↦ by
        rw [WittVector.coeff_frobenius_charP, WittVector.coeff_mk]
        exact (hF (y.coeff n)).choose_spec⟩
    exact hF1.comp ih

/-- **Unconditional Drinfeld–Witt quotient equivalence**: for every commutative ring `R` of
characteristic `p` and every `m : ℕ`,
`[R / W(R)[F^m]] ≃ [range(F^m) / W(R)]`,
where `W(R)[F^m]` acts on `R` by `x ↦ x₀` and `W(R)` acts on `range(F^m)` by `w ↦ F^m(V w)`. -/
noncomputable def wittQuotientRangeEquiv (m : ℕ) :
    @ActionGrpd (Multiplicative (wittFrobeniusKernel p R m)) _ R
      (addTransMulAction ((WittVector.constantCoeff (p := p) (R := R)).toAddMonoidHom.comp
        (wittFrobeniusKernel p R m).subtype)) ≌
    @ActionGrpd (Multiplicative (WittVector p R)) _ (wittFrobeniusIter p R m).range
      (addTransMulAction (((wittFrobeniusIter p R m).rangeRestrict).toAddMonoidHom.comp
        WittVector.verschiebung)) :=
  commutingQuotientGrpdEquiv
    (A := WittVector p R) (B := WittVector p R) (C := wittFrobeniusKernel p R m)
    (Q_B := R) (Q_C := (wittFrobeniusIter p R m).range)
    (WittVector.verschiebung (p := p) (R := R)) (wittFrobeniusKernel p R m).subtype
    (WittVector.constantCoeff (p := p) (R := R)).toAddMonoidHom
    ((wittFrobeniusIter p R m).rangeRestrict).toAddMonoidHom
    (WittVector.verschiebung_injective p R) (WittVector.constantCoeff_surjective p)
    (ker_wittConstantCoeff_eq_range_verschiebung p R) Subtype.val_injective
    (wittFrobeniusIter p R m).rangeRestrict_surjective (ker_wittFrobeniusIter_rangeRestrict p R m)

/-- **Full Drinfeld–Witt quotient stack equivalence (`[𝔾_a / W[F^m]] ≃ [F_*^m W / F_* W]`)**:
whenever `R` is a semiperfect commutative ring of characteristic `p` (surjective Frobenius),
for every `m : ℕ` there is a canonical equivalence of action groupoids
`[R / W(R)[F^m]] ≃ [W(R) / W(R)]`,
where `W(R)[F^m]` translates `R` via `constantCoeff` and `W(R)` translates `W(R)` via
`w ↦ F^m(V w) = V(F^m w)` (equaling `p * F^{m-1} w` for `m ≥ 1` and `V w` for `m = 0`). -/
noncomputable def wittQuotientGrpdEquiv (hF : Function.Surjective (frobenius R p)) (m : ℕ) :
    @ActionGrpd (Multiplicative (wittFrobeniusKernel p R m)) _ R
      (addTransMulAction ((WittVector.constantCoeff (p := p) (R := R)).toAddMonoidHom.comp
        (wittFrobeniusKernel p R m).subtype)) ≌
    @ActionGrpd (Multiplicative (WittVector p R)) _ (WittVector p R)
      (addTransMulAction ((wittFrobeniusIter p R m).toAddMonoidHom.comp
        WittVector.verschiebung)) :=
  commutingQuotientGrpdEquiv
    (A := WittVector p R) (B := WittVector p R) (C := wittFrobeniusKernel p R m)
    (Q_B := R) (Q_C := WittVector p R)
    (WittVector.verschiebung (p := p) (R := R)) (wittFrobeniusKernel p R m).subtype
    (WittVector.constantCoeff (p := p) (R := R)).toAddMonoidHom
    (wittFrobeniusIter p R m).toAddMonoidHom
    (WittVector.verschiebung_injective p R) (WittVector.constantCoeff_surjective p)
    (ker_wittConstantCoeff_eq_range_verschiebung p R) Subtype.val_injective
    (wittFrobeniusIter_surjective p R hF m)
    (by
      ext x; rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
      exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩)
end CharP

/-- **Bökstedt specialization at `m = 0`**: for EVERY commutative ring `R` (no characteristic or
semiperfectness hypothesis needed), `Discrete R ≃ [W(R) / W(R)]` under the Verschiebung
translation action `w • x = x + V w`. -/
noncomputable def bokstedtQuotientGrpdEquiv :
    Discrete R ≌
      @ActionGrpd (Multiplicative (WittVector p R)) _ (WittVector p R)
        (addTransMulAction (WittVector.verschiebung (p := p) (R := R))) :=
  (trivialStabilizerActionGrpdEquivDiscrete
    (WittVector.verschiebung (p := p) (R := R))
    (WittVector.constantCoeff (p := p) (R := R)).toAddMonoidHom
    (WittVector.verschiebung_injective p R)
    (WittVector.constantCoeff_surjective p)
    (ker_wittConstantCoeff_eq_range_verschiebung p R)).symm

end WittExactness

/-! ### 3. Teichmüller–Verschiebung Splitting `[F_*^m W / F_* W] ≃ 𝔸¹ × B(W[F^m])` -/

section TeichmullerSplitting

variable (p : ℕ) [hp : Fact p.Prime] (R : Type u) [CommRing R]

/-- Explicit Teichmüller–Verschiebung bijection `R × W(R) ≃ W(R)` sending
`(r, y) ↦ [r] + V y`, with inverse `x ↦ (x₀, (x₁, x₂, …))`. -/
noncomputable def teichmullerVerschiebungEquiv : R × WittVector p R ≃ WittVector p R where
  toFun ry := WittVector.teichmuller p ry.1 + WittVector.verschiebung ry.2
  invFun x := (x.coeff 0, WittVector.mk p fun n ↦ x.coeff (n + 1))
  left_inv ry := Prod.ext (WittVector.teichmuller_add_verschiebung_coeff_zero ry.1 ry.2) <|
    WittVector.ext fun n ↦ by
      rw [WittVector.coeff_mk, WittVector.teichmuller_add_verschiebung_coeff_succ]
  right_inv x := WittVector.ext fun n ↦ by
    cases n with
    | zero => exact WittVector.teichmuller_add_verschiebung_coeff_zero _ _
    | succ k => rw [WittVector.teichmuller_add_verschiebung_coeff_succ, WittVector.coeff_mk]

/-- Definitional forward formula for `teichmullerVerschiebungEquiv`. -/
lemma teichmullerVerschiebungEquiv_def (ry : R × WittVector p R) :
    teichmullerVerschiebungEquiv p R ry =
      WittVector.teichmuller p ry.1 + WittVector.verschiebung ry.2 := rfl

@[simp, grind =] lemma teichmullerVerschiebungEquiv_apply (r : R) (y : WittVector p R) :
    teichmullerVerschiebungEquiv p R (r, y) =
      WittVector.teichmuller p r + WittVector.verschiebung y := rfl

@[simp, grind =] lemma teichmullerVerschiebungEquiv_symm_fst (x : WittVector p R) :
    ((teichmullerVerschiebungEquiv p R).symm x).1 = x.coeff 0 := rfl

@[simp, grind =] lemma teichmullerVerschiebungEquiv_symm_snd_coeff (x : WittVector p R) (n : ℕ) :
    ((teichmullerVerschiebungEquiv p R).symm x).2.coeff n = x.coeff (n + 1) := rfl

/-- Equivariance identity for the Teichmüller–Verschiebung decomposition: translating `[r] + V y`
by `V z` leaves the Teichmüller coordinate `r` fixed and translates `y` by `z`. -/
theorem teichmuller_add_verschiebung_add_verschiebung (r : R) (y z : WittVector p R) :
    WittVector.teichmuller p r + WittVector.verschiebung y + WittVector.verschiebung z =
      WittVector.teichmuller p r + WittVector.verschiebung (y + z) := by
  rw [add_assoc, map_add]

/-- Product-action equivalence: when `G` acts trivially on `X` and via `MulAction G Y` on `Y`,
`[(X × Y) / G] ≃ Discrete X × [Y / G]` (transported along an equivariant bijection `e : X × Y ≃ Z`).
-/
def actionGrpdProdSplitEquiv {G X Y Z : Type u} [Group G] [MulAction G Y] [MulAction G Z]
    (e : X × Y ≃ Z) (he : ∀ (g : G) (x : X) (y : Y), g • e (x, y) = e (x, g • y)) :
    ActionGrpd G Z ≌ Discrete X × ActionGrpd G Y where
  functor :=
    { obj := fun z ↦ (Discrete.mk (e.symm z.obj).1, ⟨(e.symm z.obj).2⟩)
      map := fun {z₁ z₂} f ↦
        have hpair : ((e.symm z₁.obj).1, f.1 • (e.symm z₁.obj).2) = e.symm z₂.obj :=
          e.injective <| by
            rw [← he f.1 (e.symm z₁.obj).1 (e.symm z₁.obj).2, Prod.mk.eta, e.apply_symm_apply,
              e.apply_symm_apply, f.2]
        (Discrete.eqToHom (by simpa using congrArg Prod.fst hpair),
          ⟨f.1, by simpa using congrArg Prod.snd hpair⟩)
      map_id := fun _ ↦ Prod.ext (Subsingleton.elim _ _) (ActionGrpd.hom_ext rfl)
      map_comp := fun _ _ ↦ Prod.ext (Subsingleton.elim _ _) (ActionGrpd.hom_ext rfl) }
  inverse :=
    { obj := fun p ↦ ⟨e (p.1.as, p.2.obj)⟩
      map := fun {p₁ p₂} f ↦
        ⟨f.2.1, by rw [he f.2.1 p₁.1.as p₁.2.obj, Discrete.eq_of_hom f.1, f.2.2]⟩
      map_id := fun _ ↦ ActionGrpd.hom_ext rfl
      map_comp := fun _ _ ↦ ActionGrpd.hom_ext rfl }
  unitIso := NatIso.ofComponents
    (fun z ↦ eqToIso (ActionGrpd.ext (by
      change z.obj = e ((e.symm z.obj).1, (e.symm z.obj).2); rw [Prod.mk.eta, e.apply_symm_apply])))
    (fun {z₁ z₂} f ↦ ActionGrpd.hom_ext <| by
      have hEq : ∀ {A B : ActionGrpd G Z} (h : A = B), (eqToHom h).1 = 1 := by
        rintro A _ rfl; rfl
      simp only [Functor.id_map, Functor.comp_map, ActionGrpd.comp_val, eqToIso.hom, hEq,
        one_mul, mul_one])
  counitIso := NatIso.ofComponents
    (fun p ↦ eqToIso (Prod.ext
      (Discrete.ext (by change (e.symm (e (p.1.as, p.2.obj))).1 = p.1.as; rw [e.symm_apply_apply]))
      (ActionGrpd.ext (by
        change (e.symm (e (p.1.as, p.2.obj))).2 = p.2.obj; rw [e.symm_apply_apply]))))
    (fun {p₁ p₂} f ↦ Prod.ext (Subsingleton.elim _ _) (ActionGrpd.hom_ext <| by
      have hEq : ∀ {A B : Discrete X × ActionGrpd G Y} (h : A = B), (eqToHom h).2.1 = 1 := by
        rintro A _ rfl; rfl
      have hp (p : Discrete X × ActionGrpd G Y) :
          (Discrete.mk (e.symm (e (p.1.as, p.2.obj))).1,
            (⟨(e.symm (e (p.1.as, p.2.obj))).2⟩ : ActionGrpd G Y)) = p :=
        Prod.ext (Discrete.ext (by rw [e.symm_apply_apply]))
          (ActionGrpd.ext (by rw [e.symm_apply_apply]))
      change (eqToHom (hp p₂)).2.1 * f.2.1 = f.2.1 * (eqToHom (hp p₁)).2.1
      rw [hEq (hp p₁), hEq (hp p₂), one_mul, mul_one]))
  functor_unitIso_comp := fun z ↦ Prod.ext (Subsingleton.elim _ _) (ActionGrpd.hom_ext <| by
    have hEq₁ : ∀ {A B : ActionGrpd G Z} (h : A = B), (eqToHom h).1 = 1 := by
      rintro A _ rfl; rfl
    have hEq₂ : ∀ {A B : Discrete X × ActionGrpd G Y} (h : A = B), (eqToHom h).2.1 = 1 := by
      rintro A _ rfl; rfl
    have hz₁ : z = ⟨e ((e.symm z.obj).1, (e.symm z.obj).2)⟩ :=
      ActionGrpd.ext (by rw [Prod.mk.eta, e.apply_symm_apply])
    have hz₂ : (Discrete.mk (e.symm (e ((e.symm z.obj).1, (e.symm z.obj).2))).1,
        (⟨(e.symm (e ((e.symm z.obj).1, (e.symm z.obj).2))).2⟩ : ActionGrpd G Y)) =
        (Discrete.mk (e.symm z.obj).1, ⟨(e.symm z.obj).2⟩) :=
      Prod.ext (Discrete.ext (by rw [e.symm_apply_apply]))
        (ActionGrpd.ext (by rw [e.symm_apply_apply]))
    change (eqToHom hz₂).2.1 * (eqToHom hz₁).1 = 1; rw [hEq₁, hEq₂, mul_one])

section CharP
variable [CharP R p]
/-- Equivariance identity for `[r] + V y` under the `F^m ∘ V = V ∘ F^m` action in
characteristic `p`. -/
theorem teichmuller_add_verschiebung_add_frobeniusIter_verschiebung (m : ℕ)
    (r : R) (y w : WittVector p R) :
    WittVector.teichmuller p r + WittVector.verschiebung y +
        wittFrobeniusIter p R m (WittVector.verschiebung w) =
      WittVector.teichmuller p r + WittVector.verschiebung (y + wittFrobeniusIter p R m w) := by
  rw [wittFrobeniusIter_verschiebung, teichmuller_add_verschiebung_add_verschiebung]

/-- **Teichmüller–Verschiebung splitting (`[F_*^m W / F_* W] ≃ Discrete R × B(W[F^m])`)**:
for any semiperfect commutative ring `R` of characteristic `p` and any `m : ℕ`, the action
groupoid `[W(R) / W(R)]` under `w ↦ F^m(V w)` splits canonically as
`Discrete R × SingleObj (Multiplicative (wittFrobeniusKernel p R m))`. -/
noncomputable def wittQuotientSplitEquiv (hF : Function.Surjective (frobenius R p)) (m : ℕ) :
    @ActionGrpd (Multiplicative (WittVector p R)) _ (WittVector p R)
      (addTransMulAction ((wittFrobeniusIter p R m).toAddMonoidHom.comp
        WittVector.verschiebung)) ≌
    Discrete R × SingleObj (Multiplicative (wittFrobeniusKernel p R m)) :=
  let split1 :=
    @actionGrpdProdSplitEquiv
      (Multiplicative (WittVector p R)) R (WittVector p R) (WittVector p R) _
      (addTransMulAction (wittFrobeniusIter p R m).toAddMonoidHom)
      (addTransMulAction ((wittFrobeniusIter p R m).toAddMonoidHom.comp WittVector.verschiebung))
      (teichmullerVerschiebungEquiv p R)
      (fun g r y ↦ teichmuller_add_verschiebung_add_frobeniusIter_verschiebung p R m r y
        (Multiplicative.toAdd g))
  let split2 :=
    surjectiveActionGrpdEquivClassifying
      (wittFrobeniusIter p R m).toAddMonoidHom
      (wittFrobeniusIter_surjective p R hF m)
  split1.trans (CategoryTheory.Equivalence.prod CategoryTheory.Equivalence.refl split2)

/-- Forward first-component formula for `wittQuotientSplitEquiv`: extracts `x.coeff 0`. -/
lemma wittQuotientSplitEquiv_functor_obj_fst
    (hF : Function.Surjective (frobenius R p)) (m : ℕ)
    (x : @ActionGrpd (Multiplicative (WittVector p R)) _ (WittVector p R)
      (addTransMulAction ((wittFrobeniusIter p R m).toAddMonoidHom.comp
        WittVector.verschiebung))) :
    ((wittQuotientSplitEquiv p R hF m).functor.obj x).1 =
      Discrete.mk ((@ActionGrpd.obj (Multiplicative (WittVector p R)) _ (WittVector p R)
        (addTransMulAction ((wittFrobeniusIter p R m).toAddMonoidHom.comp
          WittVector.verschiebung)) x).coeff 0) := rfl

/-- **Combined Drinfeld–Witt splitting (`[𝔾_a(R) / W(R)[F^m]] ≃ Discrete R × B(W(R)[F^m])`)**:
composing `wittQuotientGrpdEquiv` with `wittQuotientSplitEquiv` over any semiperfect
characteristic-`p` ring `R`. -/
noncomputable def wittKernelQuotientSplitEquiv (hF : Function.Surjective (frobenius R p)) (m : ℕ) :
    @ActionGrpd (Multiplicative (wittFrobeniusKernel p R m)) _ R
      (addTransMulAction ((WittVector.constantCoeff (p := p) (R := R)).toAddMonoidHom.comp
        (wittFrobeniusKernel p R m).subtype)) ≌
    Discrete R × SingleObj (Multiplicative (wittFrobeniusKernel p R m)) :=
  (wittQuotientGrpdEquiv p R hF m).trans (wittQuotientSplitEquiv p R hF m)
end CharP

end TeichmullerSplitting

/-! ### 4. Strict Separation `W[F^n] ⊂ W[F^{n+1}]` and Semiperfect Witnesses -/

section SeparationWitnesses

variable (p : ℕ) [hp : Fact p.Prime]

/-- The ideal `(X^{p^{n+1}}) ⊆ 𝔽_p[X]` used to construct explicit Witt Frobenius kernel
separation witnesses. -/
noncomputable def polyTruncIdeal (n : ℕ) : Ideal (Polynomial (ZMod p)) :=
  Ideal.span {Polynomial.X ^ p ^ (n + 1)}

/-- Definitional unfolding of `polyTruncIdeal`. -/
lemma polyTruncIdeal_def (n : ℕ) :
    polyTruncIdeal p n = Ideal.span {Polynomial.X ^ p ^ (n + 1)} := rfl

private lemma one_not_mem_polyTruncIdeal (n : ℕ) :
    (1 : Polynomial (ZMod p)) ∉ polyTruncIdeal p n := by
  intro h1; rw [polyTruncIdeal_def, Ideal.mem_span_singleton] at h1
  have hdeg := Polynomial.natDegree_le_of_dvd h1 one_ne_zero
  rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow] at hdeg
  have hgt : 1 < p ^ (n + 1) := one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero n)
  omega

/-- The quotient `𝔽_p[X] / (X^{p^{n+1}})` has characteristic `p`. -/
instance instCharPPolyTruncQuot (n : ℕ) :
    CharP (Polynomial (ZMod p) ⧸ polyTruncIdeal p n) p := by
  refine CharP.quotient' p (polyTruncIdeal p n) fun k hk ↦ ?_
  by_contra hne
  have hzk : (k : ZMod p) ≠ 0 := fun h0 ↦
    hne (by rw [← Polynomial.C_eq_natCast, h0, map_zero])
  have hu : IsUnit (k : Polynomial (ZMod p)) := by
    rw [← Polynomial.C_eq_natCast]; exact (IsUnit.mk0 (k : ZMod p) hzk).map Polynomial.C
  exact one_not_mem_polyTruncIdeal p n (Ideal.eq_top_of_isUnit_mem _ hk hu ▸ Submodule.mem_top)

/-- Over `R = 𝔽_p[X] / (X^{p^{n+1}})`, the Teichmüller lift `[X̄]` lies in `W(R)[F^{n+1}]`. -/
theorem teichmuller_mem_wittFrobeniusKernel_succ (n : ℕ) :
    WittVector.teichmuller p
        (Ideal.Quotient.mk (polyTruncIdeal p n) (Polynomial.X : Polynomial (ZMod p))) ∈
      wittFrobeniusKernel p (Polynomial (ZMod p) ⧸ polyTruncIdeal p n) (n + 1) := by
  rw [mem_wittFrobeniusKernel_iff]; ext k
  rw [coeff_wittFrobeniusIter, WittVector.zero_coeff]
  cases k with
  | zero =>
    rw [WittVector.teichmuller_coeff_zero, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  | succ j =>
    rw [WittVector.teichmuller_coeff_pos p _ _ (Nat.succ_pos j),
      zero_pow (pow_ne_zero _ hp.out.ne_zero)]

/-- Over `R = 𝔽_p[X] / (X^{p^{n+1}})`, the Teichmüller lift `[X̄]` does NOT lie in `W(R)[F^n]`. -/
theorem teichmuller_not_mem_wittFrobeniusKernel (n : ℕ) :
    WittVector.teichmuller p
        (Ideal.Quotient.mk (polyTruncIdeal p n) (Polynomial.X : Polynomial (ZMod p))) ∉
      wittFrobeniusKernel p (Polynomial (ZMod p) ⧸ polyTruncIdeal p n) n := by
  intro hmem; rw [mem_wittFrobeniusKernel_iff] at hmem
  have h0 := congrArg (fun w : WittVector p _ ↦ w.coeff 0) hmem
  rw [coeff_wittFrobeniusIter, WittVector.teichmuller_coeff_zero, WittVector.zero_coeff,
    ← map_pow, Ideal.Quotient.eq_zero_iff_mem, polyTruncIdeal_def, Ideal.mem_span_singleton] at h0
  have hdeg := Polynomial.natDegree_le_of_dvd h0 (pow_ne_zero _ Polynomial.X_ne_zero)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow] at hdeg
  have hlt : p ^ n < p ^ (n + 1) := Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self n)
  omega

/-- Strict inclusion `W(R)[F^n] < W(R)[F^{n+1}]` over `R = 𝔽_p[X] / (X^{p^{n+1}})` for every
prime `p` and every `n : ℕ`. -/
theorem wittFrobeniusKernel_lt_succ_polyQuot (n : ℕ) :
    wittFrobeniusKernel p (Polynomial (ZMod p) ⧸ polyTruncIdeal p n) n <
      wittFrobeniusKernel p (Polynomial (ZMod p) ⧸ polyTruncIdeal p n) (n + 1) :=
  lt_of_le_of_ne (wittFrobeniusKernel_mono p _ (Nat.le_succ n))
    (fun heq ↦ teichmuller_not_mem_wittFrobeniusKernel p n
      (heq ▸ teichmuller_mem_wittFrobeniusKernel_succ p n))

/-- Strict filtration separation theorem: for every prime `p` and every `n : ℕ`, there exists a
nontrivial characteristic-`p` ring `R` such that `W(R)[F^n] < W(R)[F^{n+1}]`. -/
theorem wittFrobeniusKernel_strictMono (n : ℕ) :
    ∃ (R : Type) (_ : CommRing R) (_ : CharP R p) (_ : Nontrivial R),
      wittFrobeniusKernel p R n < wittFrobeniusKernel p R (n + 1) :=
  ⟨Polynomial (ZMod p) ⧸ polyTruncIdeal p n, inferInstance, inferInstance,
    ⟨⟨0, Ideal.Quotient.mk _ 1, fun h ↦
      one_not_mem_polyTruncIdeal p n (Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using h.symm))⟩⟩,
    wittFrobeniusKernel_lt_succ_polyQuot p n⟩

/-- The ideal in `AddMonoidAlgebra (ZMod p) ℚ≥0` consisting of elements vanishing on all exponents
strictly below `p^{n+1}`. -/
def nnRatTruncIdeal (n : ℕ) : Ideal (AddMonoidAlgebra (ZMod p) NNRat) where
  carrier := {f | ∀ q : NNRat, q < (p ^ (n + 1) : NNRat) → f.coeff q = 0}
  add_mem' {a b} ha hb q hq := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha q hq, hb q hq, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c {x} hx q hq := by
    change (c * x).coeff q = 0; rw [AddMonoidAlgebra.coeff_mul]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    dsimp only; split_ifs with hab
    · have hbq : b < (p ^ (n + 1) : NNRat) := lt_of_le_of_lt (by rw [← hab]; exact le_add_self) hq
      rw [hx b hbq, mul_zero]
    · rfl

/-- Membership characterization for `nnRatTruncIdeal`. -/
lemma mem_nnRatTruncIdeal_iff (n : ℕ) (f : AddMonoidAlgebra (ZMod p) NNRat) :
    f ∈ nnRatTruncIdeal p n ↔ ∀ q : NNRat, q < (p ^ (n + 1) : NNRat) → f.coeff q = 0 := Iff.rfl

/-- Concrete semiperfect `𝔽_p`-algebra `𝔽_p[t^{ℚ≥0}] / (t^{\ge p^{n+1}})` whose Frobenius is
surjective and whose Witt Frobenius kernel `W(R)[F^{n+1}]` strictly contains `W(R)[F^n]`. -/
abbrev SemiperfectTruncRing (n : ℕ) : Type :=
  AddMonoidAlgebra (ZMod p) NNRat ⧸ nnRatTruncIdeal p n

private lemma addMonoidAlgebra_natCast (k : ℕ) :
    (k : AddMonoidAlgebra (ZMod p) NNRat) = AddMonoidAlgebra.single 0 (k : ZMod p) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, ih, Nat.cast_succ, AddMonoidAlgebra.single_add]; rfl

private instance instCharPAddMonoidAlgebraNNRat :
    CharP (AddMonoidAlgebra (ZMod p) NNRat) p where
  cast_eq_zero_iff k := by
    rw [addMonoidAlgebra_natCast p k, ← ZMod.natCast_eq_zero_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, AddMonoidAlgebra.single_zero]⟩
    have h0 := congrArg (fun f : AddMonoidAlgebra (ZMod p) NNRat ↦ f.coeff 0) h
    simpa [AddMonoidAlgebra.coeff_single] using h0

/-- `SemiperfectTruncRing p n` is nontrivial. -/
instance instNontrivialSemiperfectTruncRing (n : ℕ) :
    Nontrivial (SemiperfectTruncRing p n) := by
  refine ⟨⟨Ideal.Quotient.mk (nnRatTruncIdeal p n) (AddMonoidAlgebra.single 0 1), 0, fun h ↦ ?_⟩⟩
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_nnRatTruncIdeal_iff] at h
  have h0 := h 0 (pow_pos (Nat.cast_pos.mpr hp.out.pos) (n + 1))
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h0; exact one_ne_zero h0

/-- `SemiperfectTruncRing p n` has characteristic `p`. -/
instance instCharPSemiperfectTruncRing (n : ℕ) :
    CharP (SemiperfectTruncRing p n) p := by
  refine CharP.quotient' p (nnRatTruncIdeal p n) fun k hk ↦ ?_
  rw [mem_nnRatTruncIdeal_iff] at hk
  have h0 := hk 0 (pow_pos (Nat.cast_pos.mpr hp.out.pos) (n + 1))
  rw [addMonoidAlgebra_natCast p k, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h0
  rw [addMonoidAlgebra_natCast p k, h0, AddMonoidAlgebra.single_zero]

private lemma addMonoidAlgebra_single_pow_p (q : NNRat) (c : ZMod p) :
    (AddMonoidAlgebra.single (q / (p : NNRat)) c : AddMonoidAlgebra (ZMod p) NNRat) ^ p =
      AddMonoidAlgebra.single q c := by
  have hp0 : (p : NNRat) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpow : ∀ k : ℕ,
      (AddMonoidAlgebra.single (q / (p : NNRat)) c : AddMonoidAlgebra (ZMod p) NNRat) ^ k =
        AddMonoidAlgebra.single (k • (q / (p : NNRat))) (c ^ k) := fun k ↦ by
    induction k with
    | zero => simp only [pow_zero, zero_smul]; rfl
    | succ k ih => rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, succ_nsmul, pow_succ]
  rw [hpow p, ZMod.pow_card, nsmul_eq_mul, mul_div_cancel₀ q hp0]

/-- Frobenius on `SemiperfectTruncRing p n` is surjective (making it a concrete semiperfect
characteristic-`p` ring). -/
theorem semiperfectTruncRing_frobenius_surjective (n : ℕ) :
    Function.Surjective (frobenius (SemiperfectTruncRing p n) p) := by
  intro y; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hsurj : ∃ g : AddMonoidAlgebra (ZMod p) NNRat, g ^ p = f := by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, zero_pow hp.out.ne_zero⟩
    | add f₁ f₂ ih₁ ih₂ =>
      obtain ⟨g₁, rfl⟩ := ih₁; obtain ⟨g₂, rfl⟩ := ih₂
      exact ⟨g₁ + g₂, add_pow_char g₁ g₂ p⟩
    | single q c =>
      exact ⟨AddMonoidAlgebra.single (q / (p : NNRat)) c, addMonoidAlgebra_single_pow_p p q c⟩
  obtain ⟨g, hg⟩ := hsurj
  exact ⟨Ideal.Quotient.mk (nnRatTruncIdeal p n) g, by rw [frobenius_def, ← map_pow, hg]⟩

/-- Over the semiperfect ring `R = SemiperfectTruncRing p n`, the Witt Frobenius kernel
`W(R)[F^{n+1}]` strictly contains `W(R)[F^n]` and is therefore nontrivial (with explicit
Teichmüller witness `[t̄] ∈ W(R)[F^{n+1}] \ W(R)[F^n]`). -/
theorem nontrivial_wittFrobeniusKernel_semiperfectTruncRing (n : ℕ) :
    wittFrobeniusKernel p (SemiperfectTruncRing p n) n <
      wittFrobeniusKernel p (SemiperfectTruncRing p n) (n + 1) ∧
    Nontrivial (wittFrobeniusKernel p (SemiperfectTruncRing p n) (n + 1)) := by
  let t : SemiperfectTruncRing p n :=
    Ideal.Quotient.mk (nnRatTruncIdeal p n) (AddMonoidAlgebra.single (1 : NNRat) (1 : ZMod p))
  have ht_pow : ∀ k : ℕ, t ^ k =
      Ideal.Quotient.mk (nnRatTruncIdeal p n)
        (AddMonoidAlgebra.single (k : NNRat) (1 : ZMod p)) := fun k ↦ by
    induction k with
    | zero => simp only [pow_zero, Nat.cast_zero]; rfl
    | succ k ih =>
      rw [pow_succ, ih, ← map_mul, AddMonoidAlgebra.single_mul_single, one_mul, Nat.cast_succ]
  have hmem : WittVector.teichmuller p t ∈
      wittFrobeniusKernel p (SemiperfectTruncRing p n) (n + 1) := by
    rw [mem_wittFrobeniusKernel_iff]; ext k
    rw [coeff_wittFrobeniusIter, WittVector.zero_coeff]
    cases k with
    | zero =>
      rw [WittVector.teichmuller_coeff_zero, ht_pow, Ideal.Quotient.eq_zero_iff_mem,
        mem_nnRatTruncIdeal_iff]
      intro q hq
      have hne : q ≠ ((p ^ (n + 1) : ℕ) : NNRat) := by push_cast at hq ⊢; exact ne_of_lt hq
      rw [AddMonoidAlgebra.coeff_single]; exact Finsupp.single_eq_of_ne hne
    | succ j =>
      rw [WittVector.teichmuller_coeff_pos p _ _ (Nat.succ_pos j),
        zero_pow (pow_ne_zero _ hp.out.ne_zero)]
  have hnot : WittVector.teichmuller p t ∉
      wittFrobeniusKernel p (SemiperfectTruncRing p n) n := by
    intro h; rw [mem_wittFrobeniusKernel_iff] at h
    have h0 := congrArg (fun w : WittVector p _ ↦ w.coeff 0) h
    rw [coeff_wittFrobeniusIter, WittVector.teichmuller_coeff_zero, WittVector.zero_coeff,
      ht_pow, Ideal.Quotient.eq_zero_iff_mem, mem_nnRatTruncIdeal_iff] at h0
    have hlt : ((p ^ n : ℕ) : NNRat) < (p ^ (n + 1) : NNRat) := by
      push_cast; exact_mod_cast Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self n)
    have hval := h0 ((p ^ n : ℕ) : NNRat) hlt
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hval; exact one_ne_zero hval
  have hlt : wittFrobeniusKernel p (SemiperfectTruncRing p n) n <
      wittFrobeniusKernel p (SemiperfectTruncRing p n) (n + 1) :=
    lt_of_le_of_ne (wittFrobeniusKernel_mono p _ (Nat.le_succ n)) (fun heq ↦ hnot (heq ▸ hmem))
  refine ⟨hlt, ⟨⟨⟨WittVector.teichmuller p t, hmem⟩, 0, fun heq ↦ hnot ?_⟩⟩⟩
  have hval : WittVector.teichmuller p t = 0 := congrArg Subtype.val heq
  rw [hval]; exact zero_mem _

end SeparationWitnesses

end AlgebraicGeometry
