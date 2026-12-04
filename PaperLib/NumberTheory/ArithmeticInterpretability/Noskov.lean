module

public import PaperLib.NumberTheory.ArithmeticInterpretability.RingGroupInterpretability

import PaperLib.NumberTheory.ArithmeticInterpretability.FreeIntRing
import PaperLib.NumberTheory.ArithmeticInterpretability.SolvableReduction

/-!
# Noskov's Solvable Group Arithmetic Interpretability Theorem and Consequences

This module proves G. A. Noskov's 1983 arithmetic interpretability theorem for finitely generated
non-virtually-abelian solvable groups under standard Lean axioms (`noskov_solvable_group_int`),
and derives its
unconditional consequences across arbitrary universes, transitivity transfers, finite-rank free
$\mathbb{Z}$-rings, rings of algebraic integers, non-virtually-abelian subgroups, injective and
surjective group homomorphisms, and direct products.

Base-case (under standard Lean axioms) witnesses (injective interpretability of $\mathbb{Z}$ and
`NumberField.RingOfIntegers K` in `BaumslagSolitarOne k` for every $k > 1$) and virtual-abelianity
sharpness separation (`BaumslagSolitarOne k` is virtually abelian iff $k = 1$) are proved
unconditionally in `PaperLib.NumberTheory.ArithmeticInterpretability.BaumslagSolitar` and
`PaperLib.NumberTheory.ArithmeticInterpretability.RingGroupInterpretability`
(`PaperLib.NumberTheory.ArithmeticInterpretability.BaumslagSolitarOne.*`).

## Main declarations

- Main theorem:
  - `noskov_solvable_group_int`
- Unconditional consequences:
  - `interpretable_int_of_fg_solvable_not_virtuallyAbelian`
  - `isVirtuallyAbelian_of_not_interpretable_int`
  - `isVirtuallyAbelian_or_interpretable_int`
  - `interpretable_of_interpretable_int_solvable_group`
  - `interpretable_free_finite_ring_of_fg_solvable`
  - `interpretable_ringOfIntegers_of_fg_solvable`
  - `interpretable_int_of_subgroup_not_virtuallyAbelian`
  - `interpretable_int_of_injective_not_virtuallyAbelian`
  - `interpretable_int_of_surjective_not_virtuallyAbelian`
  - `interpretable_int_prod_left`
  - `interpretable_int_prod_right`
-/

@[expose] public section

/-! ### Main Theorem -/

section MainTheorem

open FirstOrder FirstOrder.Language
open scoped PaperLib.NumberTheory.ArithmeticInterpretability

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- **Noskov's solvable group interpretability theorem** (G. A. Noskov, 1983, *Izv. Akad. Nauk SSSR
Ser. Mat.* 47(3), 498–517; English transl. *Math. USSR Izv.* 22(3), 1984, 465–482): for every
finitely generated solvable group `G : Type` (`Group.FG G`, `Group.IsSolvable G`) that is not
virtually abelian (`¬ Group.IsVirtuallyAbelian G`), the ring of integers $\mathbb{Z}$
(`FirstOrder.Language.ring`) is interpretable with parameters in $G$
(`FirstOrder.Language.group`). -/
theorem noskov_solvable_group_int :
    ∀ (G : Type) [Group G] [Group.FG G] [Group.IsSolvable G],
      ¬ Group.IsVirtuallyAbelian G → Interpretable Language.ring ℤ Language.group G :=
  Group.noskov_solvable_group_int_proof

end MainTheorem

/-! ### Unconditional Standard Corollaries -/

section UnconditionalCorollaries

/- Allow groups, rings, number fields, and interpreted structures to inhabit independent universes
`u` and `v`. -/
universe u v

open FirstOrder FirstOrder.Language
open scoped PaperLib.NumberTheory.ArithmeticInterpretability

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private lemma isVirtuallyAbelian_of_surjective {G : Type u} {Q : Type v}
    [Group G] [Group Q] (f : G →* Q) (hf : Function.Surjective f)
    (hG : Group.IsVirtuallyAbelian G) : Group.IsVirtuallyAbelian Q := by
  obtain ⟨H, hcomm, hfi⟩ := hG
  have : H.FiniteIndex := hfi
  have hcommMap : IsMulCommutative (H.map f) := by
    refine ⟨⟨fun x y ↦ ?_⟩⟩
    obtain ⟨a, ha, hax⟩ := x.2
    obtain ⟨b, hb, hby⟩ := y.2
    have hab : a * b = b * a :=
      congrArg Subtype.val (hcomm.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
    apply Subtype.ext
    calc
      (x : Q) * (y : Q) = f a * f b := by rw [← hax, ← hby]
      _ = f (a * b) := (map_mul f a b).symm
      _ = f (b * a) := by rw [hab]
      _ = f b * f a := map_mul f b a
      _ = (y : Q) * (x : Q) := by rw [hax, hby]
  let qMap : G ⧸ H → Q ⧸ H.map f :=
    Quotient.lift (fun g : G ↦ (f g : Q ⧸ H.map f)) fun g₁ g₂ hrel ↦ by
      have hmem : g₁⁻¹ * g₂ ∈ H := (QuotientGroup.leftRel_apply).mp hrel
      apply QuotientGroup.eq.mpr
      exact ⟨g₁⁻¹ * g₂, hmem, by rw [map_mul, map_inv]⟩
  have hsurj : Function.Surjective qMap := by
    intro q
    refine Quotient.inductionOn' q fun y ↦ ?_
    obtain ⟨g, rfl⟩ := hf y
    exact ⟨(g : G ⧸ H), rfl⟩
  have : Finite (Q ⧸ H.map f) := Finite.of_surjective qMap hsurj
  exact ⟨H.map f, hcommMap, Subgroup.finiteIndex_of_finite_quotient⟩

/-- Unconditional universe-polymorphic form of Noskov's theorem: for every finitely generated
solvable group `G : Type u` that is not virtually abelian, the ring of integers $\mathbb{Z}$
(`Language.ring`) is interpretable with parameters in `G` (`Language.group`). -/
theorem interpretable_int_of_fg_solvable_not_virtuallyAbelian
    (G : Type u) [Group G] [Group.FG G] [Group.IsSolvable G]
    (hG : ¬ Group.IsVirtuallyAbelian G) :
    Interpretable Language.ring ℤ Language.group G := by
  obtain ⟨G₀, hGrp, hFG, hSolv, hG₀, ⟨eG⟩⟩ :=
    PaperLib.NumberTheory.ArithmeticInterpretability.exists_small_fg_solvable_mulEquiv G hG
  let : Group G₀ := hGrp
  have : Group.FG G₀ := hFG
  have : Group.IsSolvable G₀ := hSolv
  exact (FirstOrder.Ring.interpretable_group_congr (RingEquiv.refl ℤ) eG).mp
    (noskov_solvable_group_int G₀ hG₀)

/-- Contrapositive form of Noskov's theorem: any finitely generated solvable group `G : Type u`
that does not interpret the ring of integers $\mathbb{Z}$ with parameters is virtually abelian. -/
theorem isVirtuallyAbelian_of_not_interpretable_int
    (G : Type u) [Group G] [Group.FG G] [Group.IsSolvable G]
    (h : ¬ Interpretable Language.ring ℤ Language.group G) :
    Group.IsVirtuallyAbelian G :=
  by_contra fun hG ↦ h (interpretable_int_of_fg_solvable_not_virtuallyAbelian G hG)

/-- Dichotomy for finitely generated solvable groups: every finitely generated solvable group
`G : Type u` is either virtually abelian or interprets the ring of integers $\mathbb{Z}$ with
parameters. -/
theorem isVirtuallyAbelian_or_interpretable_int
    (G : Type u) [Group G] [Group.FG G] [Group.IsSolvable G] :
    Group.IsVirtuallyAbelian G ∨ Interpretable Language.ring ℤ Language.group G :=
  (Classical.em (Group.IsVirtuallyAbelian G)).imp_right
    (interpretable_int_of_fg_solvable_not_virtuallyAbelian G)

/-- Transitivity transfer from arithmetic: any first-order structure `(L, N)` interpretable with
parameters in the ring $\mathbb{Z}$ is interpretable with parameters in every finitely generated
non-virtually-abelian solvable group `G : Type u`. -/
theorem interpretable_of_interpretable_int_solvable_group
    {L : Language} {N : Type v} [L.Structure N]
    (G : Type u) [Group G] [Group.FG G] [Group.IsSolvable G]
    (hG : ¬ Group.IsVirtuallyAbelian G)
    (hN : Interpretable L N Language.ring ℤ) :
    Interpretable L N Language.group G :=
  hN.trans (interpretable_int_of_fg_solvable_not_virtuallyAbelian G hG)

/-- Every ring `R : Type v` whose underlying additive group is a finitely generated free
$\mathbb{Z}$-module is interpretable with parameters in `Language.ring` inside every finitely
generated non-virtually-abelian solvable group `G : Type u`. -/
theorem interpretable_free_finite_ring_of_fg_solvable
    (R : Type v) [Ring R] [Module.Free ℤ R] [Module.Finite ℤ R]
    (G : Type u) [Group G] [Group.FG G] [Group.IsSolvable G]
    (hG : ¬ Group.IsVirtuallyAbelian G) :
    Interpretable Language.ring R Language.group G :=
  interpretable_of_interpretable_int_solvable_group G hG
    (Interpretable.of_emptyInterpretable
      (FirstOrder.Ring.injectiveEmptyInterpretable_int_of_free_finite R).emptyInterpretable)

/-- For every algebraic number field `K : Type v`, its ring of algebraic integers
`NumberField.RingOfIntegers K` (`Language.ring`) is interpretable with parameters in every finitely
generated non-virtually-abelian solvable group `G : Type u` (`Language.group`). -/
theorem interpretable_ringOfIntegers_of_fg_solvable
    (K : Type v) [Field K] [NumberField K]
    (G : Type u) [Group G] [Group.FG G] [Group.IsSolvable G]
    (hG : ¬ Group.IsVirtuallyAbelian G) :
    Interpretable Language.ring (NumberField.RingOfIntegers K) Language.group G :=
  interpretable_free_finite_ring_of_fg_solvable (NumberField.RingOfIntegers K) G hG

/-- Any finitely generated solvable group `G : Type u` admitting a subgroup `K` that is not
virtually abelian interprets the ring of integers $\mathbb{Z}$ with parameters. -/
theorem interpretable_int_of_subgroup_not_virtuallyAbelian
    (G : Type u) [Group G] [Group.FG G] [Group.IsSolvable G]
    (K : Subgroup G) (hK : ¬ Group.IsVirtuallyAbelian K) :
    Interpretable Language.ring ℤ Language.group G :=
  interpretable_int_of_fg_solvable_not_virtuallyAbelian G fun hG ↦ hK (hG.subgroup K)

/-- Any finitely generated solvable group `G : Type u` receiving an injective group homomorphism
`f : H →* G` from a non-virtually-abelian group `H : Type v` interprets the ring of integers
$\mathbb{Z}$ with parameters. -/
theorem interpretable_int_of_injective_not_virtuallyAbelian
    {H : Type v} [Group H] (G : Type u) [Group G] [Group.FG G] [Group.IsSolvable G]
    (f : H →* G) (hf : Function.Injective f) (hH : ¬ Group.IsVirtuallyAbelian H) :
    Interpretable Language.ring ℤ Language.group G :=
  interpretable_int_of_subgroup_not_virtuallyAbelian G f.range fun hR ↦
    hH (((MulEquiv.ofBijective f.rangeRestrict
      ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
      ).isVirtuallyAbelian_iff).mpr hR)

/-- Any finitely generated solvable group `G : Type u` mapping surjectively via `f : G →* Q` onto a
non-virtually-abelian group `Q : Type v` interprets the ring of integers $\mathbb{Z}$ with
parameters. -/
theorem interpretable_int_of_surjective_not_virtuallyAbelian
    {Q : Type v} [Group Q] (G : Type u) [Group G] [Group.FG G] [Group.IsSolvable G]
    (f : G →* Q) (hf : Function.Surjective f) (hQ : ¬ Group.IsVirtuallyAbelian Q) :
    Interpretable Language.ring ℤ Language.group G :=
  interpretable_int_of_fg_solvable_not_virtuallyAbelian G fun hG ↦
    hQ (isVirtuallyAbelian_of_surjective f hf hG)

/-- The direct product `G × H` of finitely generated solvable groups `G : Type u` and `H : Type v`
interprets the ring of integers $\mathbb{Z}$ with parameters whenever the left factor `G` is not
virtually abelian. -/
theorem interpretable_int_prod_left
    (G : Type u) (H : Type v) [Group G] [Group.FG G] [Group.IsSolvable G]
    [Group H] [Group.FG H] [Group.IsSolvable H]
    (hG : ¬ Group.IsVirtuallyAbelian G) :
    Interpretable Language.ring ℤ Language.group (G × H) :=
  interpretable_int_of_surjective_not_virtuallyAbelian (G × H) (MonoidHom.fst G H)
    Prod.fst_surjective hG

/-- The direct product `G × H` of finitely generated solvable groups `G : Type u` and `H : Type v`
interprets the ring of integers $\mathbb{Z}$ with parameters whenever the right factor `H` is not
virtually abelian. -/
theorem interpretable_int_prod_right
    (G : Type u) (H : Type v) [Group G] [Group.FG G] [Group.IsSolvable G]
    [Group H] [Group.FG H] [Group.IsSolvable H]
    (hH : ¬ Group.IsVirtuallyAbelian H) :
    Interpretable Language.ring ℤ Language.group (G × H) :=
  interpretable_int_of_surjective_not_virtuallyAbelian (G × H) (MonoidHom.snd G H)
    Prod.snd_surjective hH

end UnconditionalCorollaries
