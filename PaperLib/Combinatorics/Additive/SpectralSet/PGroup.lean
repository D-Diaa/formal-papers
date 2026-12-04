module

public import PaperLib.Combinatorics.Additive.SpectralSet.Defs
public import Mathlib.GroupTheory.PGroup

import PaperLib.Combinatorics.Additive.SpectralSet.Squarefree

/-!
# Tile-to-Spectral Conjecture for Finite Abelian $p$-Groups

This module formulates the open **tile-to-spectral conjecture for finite abelian $p$-groups**
(`PaperLib.AddCommGroup.TileToSpectralPGroupConjecture`) on top of the canonical discrete
spectral-set interface in `PaperLib.Combinatorics.Additive.SpectralSet.Defs`
(`PaperLib.AddCommGroup.TileToSpectral`) and Mathlib's `IsPGroup`.

## Mathematical background

While Fuglede's conjecture fails in both directions in $\mathbb{R}^d$ ($d \ge 3$) and in both
directions in sufficiently large non-$p$-groups (such as $\mathbb{Z}_{24}^3$), all known
counterexamples in finite abelian $p$-groups violate only the spectral-to-tiling (**S-T**)
direction. The reverse **tile-to-spectral** (**T-S**) direction remains open for general finite
abelian $p$-groups and holds unconditionally in cyclic groups of prime order
(`PaperLib.ZMod.tileToSpectral_of_prime`).

## Main declarations

* `PaperLib.AddCommGroup.TileToSpectralPGroupConjecture` — open conjecture asserting
  `TileToSpectral G` for every finite abelian $p$-group `G`.
* `PaperLib.AddCommGroup.tileToSpectralPGroupConjecture_def`,
  `PaperLib.AddCommGroup.tileToSpectralPGroupConjecture_iff` — definitional characterization
  lemmas.
* `PaperLib.AddCommGroup.TileToSpectralPGroupConjecture.tileToSpectral`,
  `PaperLib.AddCommGroup.TileToSpectralPGroupConjecture.isSpectralSet_of_isTranslationalTile` —
  specialization lemmas under the conjecture hypothesis.
* `PaperLib.AddCommGroup.isPGroup_multiplicative_zmod_prime`,
  `PaperLib.AddCommGroup.tileToSpectral_of_isPGroup_zmod_prime`,
  `PaperLib.AddCommGroup.tileToSpectral_of_subsingleton_isPGroup` — verified base cases for
  cyclic groups of prime order and subsingleton abelian $p$-groups.
-/

public section

namespace PaperLib

namespace AddCommGroup

section PGroupConjecture

/-- The **tile-to-spectral (`T-S`) conjecture for finite abelian $p$-groups**: for every prime $p$
(`Fact p.Prime`) and every finite commutative additive group $G$ whose multiplicative counterpart
`Multiplicative G` is a $p$-group (`IsPGroup p (Multiplicative G)`), every finite translational
tile $A \subseteq G$ is a spectral set (`TileToSpectral G`).

Conjectured for finite abelian $p$-groups in connection with Shi (2019, *Fuglede's conjecture holds
on cyclic groups $\mathbb{Z}_{pqr}$*, Discrete Anal., Paper No. 14) and Malikiosis (2022); stated
strictly as a canonical `Prop` under standard Lean axioms. -/
@[expose] def TileToSpectralPGroupConjecture.{u} : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G] [Finite G],
    IsPGroup p (Multiplicative G) → TileToSpectral G

theorem tileToSpectralPGroupConjecture_def.{u} :
    TileToSpectralPGroupConjecture.{u} =
      ∀ (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G] [Finite G],
        IsPGroup p (Multiplicative G) → TileToSpectral G := rfl

@[grind =]
theorem tileToSpectralPGroupConjecture_iff.{u} :
    TileToSpectralPGroupConjecture.{u} ↔
      ∀ (p : ℕ) [Fact p.Prime] (G : Type u) [AddCommGroup G] [Finite G],
        IsPGroup p (Multiplicative G) → TileToSpectral G := Iff.rfl

/-- Under `TileToSpectralPGroupConjecture.{u}`, every finite abelian $p$-group `G : Type u`
satisfies `TileToSpectral G`. -/
theorem TileToSpectralPGroupConjecture.tileToSpectral.{u}
    (h : TileToSpectralPGroupConjecture.{u}) (p : ℕ) [Fact p.Prime] (G : Type u)
    [AddCommGroup G] [Finite G] (hpG : IsPGroup p (Multiplicative G)) :
    TileToSpectral G :=
  h p G hpG

/-- Under `TileToSpectralPGroupConjecture.{u}`, any translational tile `A : Finset G` in a finite
abelian $p$-group `G : Type u` is a spectral set. -/
theorem TileToSpectralPGroupConjecture.isSpectralSet_of_isTranslationalTile.{u}
    (h : TileToSpectralPGroupConjecture.{u}) {p : ℕ} [Fact p.Prime] {G : Type u}
    [AddCommGroup G] [Finite G] (hpG : IsPGroup p (Multiplicative G))
    {A : Finset G} (hA : IsTranslationalTile A) :
    IsSpectralSet A :=
  (h.tileToSpectral p G hpG) A hA

end PGroupConjecture

section BaseCases

/-- For every prime $p$, `Multiplicative (ZMod p)` is a $p$-group (`IsPGroup p`). -/
theorem isPGroup_multiplicative_zmod_prime (p : ℕ) [hp : Fact p.Prime] :
    IsPGroup p (Multiplicative (ZMod p)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  exact isPGroup_iff_card_dvd_pow.mpr ⟨1, by simp⟩

/-- Verified prime-cyclic base case of `TileToSpectralPGroupConjecture` (unconditional under
standard Lean axioms): `Multiplicative (ZMod p)` is a $p$-group and `TileToSpectral (ZMod p)`
holds for every prime $p$. -/
theorem tileToSpectral_of_isPGroup_zmod_prime (p : ℕ) [hp : Fact p.Prime] :
    IsPGroup p (Multiplicative (ZMod p)) ∧ TileToSpectral (ZMod p) :=
  ⟨isPGroup_multiplicative_zmod_prime p, PaperLib.ZMod.tileToSpectral_of_prime hp.out⟩

/-- Unconditional subsingleton case: every subsingleton abelian $p$-group satisfies
`TileToSpectral G`. -/
theorem tileToSpectral_of_subsingleton_isPGroup {p : ℕ} {G : Type*}
    [AddCommGroup G] [Subsingleton G] :
    IsPGroup p (Multiplicative G) ∧ TileToSpectral G :=
  ⟨IsPGroup.of_subsingleton p (Multiplicative G), tileToSpectral_of_subsingleton⟩

end BaseCases

end AddCommGroup

end PaperLib
