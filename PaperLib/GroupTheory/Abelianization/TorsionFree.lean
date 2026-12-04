/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import PaperLib.GroupTheory.AsymptoticRigidity.LowerCentralRank

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.GroupTheory.Abelianization.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Torsion-Free Abelianization

This module develops the torsion-free abelianization
$G^{\mathrm{ab}}_{\mathrm{tf}} := G^{\mathrm{ab}} / \mathrm{tors}(G^{\mathrm{ab}})$ of an
arbitrary group `G`, its universal factoring property for homomorphisms into torsion-free
commutative groups (including additive and positive-real characters), its structure theorem as a
finitely generated free abelian group when `[Group.FG G]`, and the coordinate character pairing
identifying real additive characters with $\mathbb{R}^k$, all proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Abelianization.TorsionFree`, `PaperLib.Abelianization.toTorsionFree`:
  the torsion-free abelianization quotient $G^{\mathrm{ab}} / \mathrm{tors}(G^{\mathrm{ab}})$ and
  its canonical surjective projection.
- `PaperLib.Abelianization.TorsionFree.lift`, `PaperLib.Abelianization.TorsionFree.liftEquiv`,
  `PaperLib.Abelianization.TorsionFree.liftAddReal`,
  `PaperLib.Abelianization.TorsionFree.addRealHomEquiv`,
  `PaperLib.Abelianization.TorsionFree.liftPosRealSub`,
  `PaperLib.Abelianization.TorsionFree.liftPosReal`:
  universal factoring maps and equivalences for homomorphisms into torsion-free commutative groups,
  additive real characters, and positive-real multiplicative characters.
- `PaperLib.Abelianization.torsionFreeRank`, `PaperLib.Abelianization.torsionFreeAddEquivPiInt`,
  `PaperLib.Abelianization.torsionFreeMulEquivPiInt`,
  `PaperLib.Abelianization.TorsionFree.coordAddRealHom`,
  `PaperLib.Abelianization.TorsionFree.coordAddRealEquiv`:
  torsion-free abelianization rank, integral coordinate isomorphisms for finitely generated groups,
  and the coordinate character pairing
  $(\mathrm{Fin}\ k \to \mathbb{R}) \simeq^+ (\mathrm{Additive}\ G \to^+ \mathbb{R})$.
- `PaperLib.Abelianization.torsionFreeMulEquivIntOfProdZModTwo`:
  explicit identification of `TorsionFree (Multiplicative ℤ × Multiplicative (ZMod 2))` with
  `Multiplicative ℤ`.

## Main results

- `PaperLib.Abelianization.toTorsionFree_surjective`, `PaperLib.Abelianization.ker_toTorsionFree`,
  `PaperLib.Abelianization.mem_ker_toTorsionFree_iff`,
  `PaperLib.Abelianization.TorsionFree.hom_ext`:
  surjectivity, kernel characterization, and epimorphism extensionality for `toTorsionFree`.
- `PaperLib.Abelianization.TorsionFree.eq_one_of_pow_eq_one`,
  `PaperLib.Abelianization.TorsionFree.isTorsionFree_int_additive`,
  `PaperLib.Abelianization.TorsionFree.lift_toTorsionFree`,
  `PaperLib.Abelianization.TorsionFree.lift_comp_toTorsionFree`,
  `PaperLib.Abelianization.TorsionFree.lift_unique`,
  `PaperLib.Abelianization.TorsionFree.liftAddReal_toTorsionFree`,
  `PaperLib.Abelianization.TorsionFree.liftAddReal_unique`,
  `PaperLib.Abelianization.TorsionFree.liftPosReal_pos`,
  `PaperLib.Abelianization.TorsionFree.liftPosReal_toTorsionFree`,
  `PaperLib.Abelianization.TorsionFree.liftPosReal_unique`:
  torsion-freeness and universal factoring theorems.
- `PaperLib.Abelianization.fg_abelianization`, `PaperLib.Abelianization.fg_torsionFree`,
  `PaperLib.Abelianization.moduleFinite_additive_torsionFree`,
  `PaperLib.Abelianization.moduleFree_additive_torsionFree`,
  `PaperLib.Abelianization.torsionFreeRank_congr`,
  `PaperLib.Abelianization.torsionFreeRank_eq_finrank`:
  finite generation, $\mathbb{Z}$-freeness, isomorphism invariance, and rank identification.
- `PaperLib.Abelianization.nontrivial_torsionFree_int_prod_zmod_two`,
  `PaperLib.Abelianization.not_injective_toTorsionFree_int_prod_zmod_two`,
  `PaperLib.Abelianization.torsionFreeRank_int_prod_zmod_two`,
  `PaperLib.Abelianization.subsingleton_torsionFree_perm_fin_three`,
  `PaperLib.Abelianization.torsionFreeRank_perm_fin_three`:
  torsion annihilation and free-factor survival results on
  `Multiplicative ℤ × Multiplicative (ZMod 2)` and `Equiv.Perm (Fin 3)`.

## References

* S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics, vol. 211, Springer-Verlag,
  New York, 2002, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in Mathematics,
  vol. 80, Springer-Verlag, New York, 1996, doi:10.1007/978-1-4419-8594-1.
* J. J. Rotman, *An Introduction to the Theory of Groups*, 4th ed., Graduate Texts in Mathematics,
  vol. 148, Springer-Verlag, New York, 1995, doi:10.1007/978-1-4612-4176-8.
-/

public section

universe u v

namespace PaperLib.Abelianization

/-! ### 1. Carrier and Canonical Projection -/

section Basic

variable (G : Type u) [Group G]

/-- The torsion-free abelianization
$G^{\mathrm{ab}}_{\mathrm{tf}} = G^{\mathrm{ab}} / \mathrm{tors}(G^{\mathrm{ab}})$ of a group `G`,
obtained by quotienting `Group.Abelianization G` by its torsion subgroup. -/
abbrev TorsionFree : Type u :=
  Group.Abelianization G ⧸ CommGroup.torsion (Group.Abelianization G)

/-- The canonical surjective projection `G →* TorsionFree G` factoring through
`Group.Abelianization.of`. -/
@[expose] def toTorsionFree : G →* TorsionFree G :=
  (QuotientGroup.mk' (CommGroup.torsion (Group.Abelianization G))).comp Group.Abelianization.of

/-- Definitional unfolding of `PaperLib.Abelianization.toTorsionFree`. -/
theorem toTorsionFree_def :
    toTorsionFree G =
      (QuotientGroup.mk' (CommGroup.torsion (Group.Abelianization G))).comp
        Group.Abelianization.of :=
  rfl

/-- Pointwise evaluation of `PaperLib.Abelianization.toTorsionFree`. -/
theorem toTorsionFree_apply (g : G) :
    toTorsionFree G g = QuotientGroup.mk (Group.Abelianization.of g) :=
  rfl

/-- The canonical projection `toTorsionFree G : G →* TorsionFree G` is surjective. -/
theorem toTorsionFree_surjective : Function.Surjective (toTorsionFree G) :=
  (QuotientGroup.mk'_surjective (CommGroup.torsion (Group.Abelianization G))).comp
    (QuotientGroup.mk'_surjective (commutator G))

/-- The kernel of `toTorsionFree G` is the preimage of `CommGroup.torsion (Group.Abelianization G)`
under `Group.Abelianization.of`. -/
theorem ker_toTorsionFree :
    (toTorsionFree G).ker =
      (CommGroup.torsion (Group.Abelianization G)).comap Group.Abelianization.of := by
  ext g
  simp [toTorsionFree_def, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]

end Basic

section BasicImplicit

variable {G : Type u} [Group G]

/-- An element `g : G` lies in `(toTorsionFree G).ker` if and only if `Group.Abelianization.of g`
has finite order in `Group.Abelianization G`. -/
@[grind =]
theorem mem_ker_toTorsionFree_iff {g : G} :
    g ∈ (toTorsionFree G).ker ↔ IsOfFinOrder (Group.Abelianization.of g) := by
  rw [ker_toTorsionFree, Subgroup.mem_comap, CommGroup.mem_torsion]

/-- Two homomorphisms out of `TorsionFree G` agree if and only if they agree after precomposition
with `toTorsionFree G`. -/
theorem TorsionFree.hom_ext {M : Type v} [Monoid M] {φ ψ : TorsionFree G →* M}
    (h : φ.comp (toTorsionFree G) = ψ.comp (toTorsionFree G)) : φ = ψ := by
  refine MonoidHom.ext fun x ↦ ?_
  obtain ⟨g, rfl⟩ := toTorsionFree_surjective G x
  exact DFunLike.congr_fun h g

end BasicImplicit

/-! ### 2. Torsion-Freeness and Universal Property -/

namespace TorsionFree

section Universal

variable {G : Type u} [Group G]

/-- `TorsionFree G` is torsion-free: if `x ^ n = 1` with `n ≠ 0`, then `x = 1`. -/
theorem eq_one_of_pow_eq_one {x : TorsionFree G} {n : ℕ} (hpow : x ^ n = 1) (hn : n ≠ 0) :
    x = 1 :=
  pow_left_injective hn (hpow.trans (one_pow n).symm)

/-- The additive commutative group `Additive (TorsionFree G)` is a torsion-free `ℤ`-module. -/
theorem isTorsionFree_int_additive :
    Module.IsTorsionFree ℤ (Additive (TorsionFree G)) :=
  inferInstance

/-- Universal factoring of a homomorphism `f : G →* H` into a torsion-free commutative group `H`
across `toTorsionFree G : G →* TorsionFree G`. -/
@[expose] def lift {H : Type v} [CommGroup H]
    (hH : ∀ (y : H) (n : ℕ), n ≠ 0 → y ^ n = 1 → y = 1) (f : G →* H) :
    TorsionFree G →* H :=
  QuotientGroup.lift (CommGroup.torsion (Group.Abelianization G))
    (Group.Abelianization.lift f) fun x hx ↦ by
    obtain ⟨n, hn_pos, hpow⟩ := hx.exists_pow_eq_one
    refine hH _ n hn_pos.ne' ?_
    rw [← map_pow, hpow, map_one]

/-- Evaluating `TorsionFree.lift hH f` on `toTorsionFree G g` recovers `f g`. -/
@[simp, grind =]
theorem lift_toTorsionFree {H : Type v} [CommGroup H]
    (hH : ∀ (y : H) (n : ℕ), n ≠ 0 → y ^ n = 1 → y = 1) (f : G →* H) (g : G) :
    lift hH f (toTorsionFree G g) = f g :=
  rfl

/-- Composing `TorsionFree.lift hH f` with `toTorsionFree G` recovers `f`. -/
@[simp]
theorem lift_comp_toTorsionFree {H : Type v} [CommGroup H]
    (hH : ∀ (y : H) (n : ℕ), n ≠ 0 → y ^ n = 1 → y = 1) (f : G →* H) :
    (lift hH f).comp (toTorsionFree G) = f :=
  MonoidHom.ext (lift_toTorsionFree hH f)

/-- Uniqueness of the universal factorization through `toTorsionFree G`. -/
theorem lift_unique {H : Type v} [CommGroup H]
    (hH : ∀ (y : H) (n : ℕ), n ≠ 0 → y ^ n = 1 → y = 1) (f : G →* H)
    (φ : TorsionFree G →* H) (hφ : ∀ g : G, φ (toTorsionFree G g) = f g) :
    φ = lift hH f :=
  hom_ext (MonoidHom.ext hφ)

/-- Bundled universal equivalence `(G →* H) ≃ (TorsionFree G →* H)` for any torsion-free
commutative group `H`. -/
@[expose] def liftEquiv {H : Type v} [CommGroup H]
    (hH : ∀ (y : H) (n : ℕ), n ≠ 0 → y ^ n = 1 → y = 1) :
    (G →* H) ≃ (TorsionFree G →* H) where
  toFun := lift hH
  invFun φ := φ.comp (toTorsionFree G)
  left_inv f := lift_comp_toTorsionFree hH f
  right_inv φ := (lift_unique hH (φ.comp (toTorsionFree G)) φ fun _ ↦ rfl).symm

/-- Forward evaluation of `TorsionFree.liftEquiv`. -/
@[simp, grind =]
theorem liftEquiv_apply {H : Type v} [CommGroup H]
    (hH : ∀ (y : H) (n : ℕ), n ≠ 0 → y ^ n = 1 → y = 1) (f : G →* H) :
    liftEquiv hH f = lift hH f :=
  rfl

/-- Inverse evaluation of `TorsionFree.liftEquiv`. -/
@[simp, grind =]
theorem liftEquiv_symm_apply {H : Type v} [CommGroup H]
    (hH : ∀ (y : H) (n : ℕ), n ≠ 0 → y ^ n = 1 → y = 1) (φ : TorsionFree G →* H) :
    (liftEquiv hH).symm φ = φ.comp (toTorsionFree G) :=
  rfl

end Universal

/-! ### 3. Additive Real and Positive-Real Character Factorizations -/

section RealCharacters

variable {G : Type u} [Group G]

/-- Factorization of an additive real character `χ : Additive G →+ ℝ` across
`Additive (TorsionFree G)`. -/
@[expose] noncomputable def liftAddReal (χ : Additive G →+ ℝ) : Additive (TorsionFree G) →+ ℝ :=
  MonoidHom.toAdditiveLeft
    (lift (fun _ _ hn hpow ↦ pow_left_injective hn (hpow.trans (one_pow _).symm))
      (MonoidHom.toAdditiveLeft.symm χ))

/-- Evaluating `TorsionFree.liftAddReal χ` on `Additive.ofMul (toTorsionFree G g)` yields
`χ (Additive.ofMul g)`. -/
@[simp, grind =]
theorem liftAddReal_toTorsionFree (χ : Additive G →+ ℝ) (g : G) :
    liftAddReal χ (Additive.ofMul (toTorsionFree G g)) = χ (Additive.ofMul g) :=
  rfl

/-- Uniqueness of `TorsionFree.liftAddReal`. -/
theorem liftAddReal_unique (χ : Additive G →+ ℝ) (ψ : Additive (TorsionFree G) →+ ℝ)
    (hψ : ∀ g : G, ψ (Additive.ofMul (toTorsionFree G g)) = χ (Additive.ofMul g)) :
    ψ = liftAddReal χ := by
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨g, hg⟩ := toTorsionFree_surjective G (Additive.toMul x)
  have hx : x = Additive.ofMul (toTorsionFree G g) := by
    rw [hg]; rfl
  rw [hx, hψ g, liftAddReal_toTorsionFree]

/-- Additive equivalence `(Additive G →+ ℝ) ≃+ (Additive (TorsionFree G) →+ ℝ)` induced by
precomposition with `toTorsionFree G`. -/
@[expose] noncomputable def addRealHomEquiv :
    (Additive G →+ ℝ) ≃+ (Additive (TorsionFree G) →+ ℝ) where
  toFun := liftAddReal
  invFun ψ := ψ.comp (MonoidHom.toAdditive (toTorsionFree G))
  left_inv χ := AddMonoidHom.ext fun x ↦ liftAddReal_toTorsionFree χ (Additive.toMul x)
  right_inv ψ := (liftAddReal_unique (ψ.comp (MonoidHom.toAdditive (toTorsionFree G))) ψ
    fun _ ↦ rfl).symm
  map_add' χ₁ χ₂ :=
    (liftAddReal_unique (χ₁ + χ₂) (liftAddReal χ₁ + liftAddReal χ₂) fun g ↦ by
      rw [AddMonoidHom.add_apply, AddMonoidHom.add_apply, liftAddReal_toTorsionFree,
        liftAddReal_toTorsionFree]).symm

/-- Forward evaluation of `TorsionFree.addRealHomEquiv`. -/
@[simp, grind =]
theorem addRealHomEquiv_apply (χ : Additive G →+ ℝ) :
    addRealHomEquiv χ = liftAddReal χ :=
  rfl

/-- Inverse evaluation of `TorsionFree.addRealHomEquiv`. -/
@[simp, grind =]
theorem addRealHomEquiv_symm_apply (ψ : Additive (TorsionFree G) →+ ℝ) :
    addRealHomEquiv.symm ψ = ψ.comp (MonoidHom.toAdditive (toTorsionFree G)) :=
  rfl

/-- Factorization of a positive-real multiplicative homomorphism `f : G →* ℝ` (satisfying
`∀ g, 0 < f g`) into the positive reals `{ x : ℝ // 0 < x }` across `toTorsionFree G`. -/
@[expose] noncomputable def liftPosRealSub (f : G →* ℝ) (hf : ∀ g, 0 < f g) :
    TorsionFree G →* { x : ℝ // 0 < x } :=
  lift (fun _ _ hn hpow ↦ pow_left_injective hn (hpow.trans (one_pow _).symm))
    { toFun := fun g ↦ ⟨f g, hf g⟩
      map_one' := Subtype.ext f.map_one
      map_mul' := fun g₁ g₂ ↦ Subtype.ext (f.map_mul g₁ g₂) }

/-- Evaluating `TorsionFree.liftPosRealSub f hf` on `toTorsionFree G g` yields `⟨f g, hf g⟩`. -/
@[simp, grind =]
theorem liftPosRealSub_toTorsionFree (f : G →* ℝ) (hf : ∀ g, 0 < f g) (g : G) :
    liftPosRealSub f hf (toTorsionFree G g) = ⟨f g, hf g⟩ :=
  rfl

/-- Factorization of a positive-real multiplicative homomorphism `f : G →* ℝ` (satisfying
`∀ g, 0 < f g`) across `toTorsionFree G : G →* TorsionFree G`. -/
@[expose] noncomputable def liftPosReal (f : G →* ℝ) (hf : ∀ g, 0 < f g) : TorsionFree G →* ℝ :=
  { toFun := fun x ↦ (liftPosRealSub f hf x : ℝ)
    map_one' := congrArg Subtype.val (liftPosRealSub f hf).map_one
    map_mul' := fun x y ↦ congrArg Subtype.val ((liftPosRealSub f hf).map_mul x y) }

/-- Definitional unfolding of `PaperLib.Abelianization.TorsionFree.liftPosReal`. -/
theorem liftPosReal_def (f : G →* ℝ) (hf : ∀ g, 0 < f g) (x : TorsionFree G) :
    liftPosReal f hf x = (liftPosRealSub f hf x : ℝ) :=
  rfl

/-- Every value of `TorsionFree.liftPosReal f hf` is strictly positive. -/
theorem liftPosReal_pos (f : G →* ℝ) (hf : ∀ g, 0 < f g) (x : TorsionFree G) :
    0 < liftPosReal f hf x :=
  (liftPosRealSub f hf x).2

/-- Evaluating `TorsionFree.liftPosReal f hf` on `toTorsionFree G g` recovers `f g`. -/
@[simp, grind =]
theorem liftPosReal_toTorsionFree (f : G →* ℝ) (hf : ∀ g, 0 < f g) (g : G) :
    liftPosReal f hf (toTorsionFree G g) = f g :=
  rfl

/-- Uniqueness of `TorsionFree.liftPosReal`. -/
theorem liftPosReal_unique (f : G →* ℝ) (hf : ∀ g, 0 < f g) (φ : TorsionFree G →* ℝ)
    (hφ : ∀ g : G, φ (toTorsionFree G g) = f g) :
    φ = liftPosReal f hf :=
  hom_ext (MonoidHom.ext hφ)

end RealCharacters

end TorsionFree

/-! ### 4. Finitely Generated Structure Theorem and Coordinate Pairing -/

section FinitelyGenerated

variable (G : Type u) [Group G]

/-- The abelianization of a finitely generated group is finitely generated. -/
theorem fg_abelianization [Group.FG G] : Group.FG (Group.Abelianization G) :=
  Group.fg_of_surjective (f := Group.Abelianization.of) (QuotientGroup.mk'_surjective _)

/-- The torsion-free abelianization of a finitely generated group is finitely generated. -/
theorem fg_torsionFree [Group.FG G] : Group.FG (TorsionFree G) :=
  Group.fg_of_surjective (f := toTorsionFree G) (toTorsionFree_surjective G)

/-- For a finitely generated group `G`, `Additive (TorsionFree G)` is a finite `ℤ`-module. -/
theorem moduleFinite_additive_torsionFree [Group.FG G] :
    Module.Finite ℤ (Additive (TorsionFree G)) :=
  Module.Finite.iff_addGroup_fg.mpr (GroupFG.iff_add_fg.mp (fg_torsionFree G))

/-- For a finitely generated group `G`, `Additive (TorsionFree G)` is a free `ℤ`-module. -/
theorem moduleFree_additive_torsionFree [Group.FG G] :
    Module.Free ℤ (Additive (TorsionFree G)) := by
  have := moduleFinite_additive_torsionFree G
  exact Module.free_of_finite_type_torsion_free'

/-- The torsion-free rank of `Group.Abelianization G`, reusing `Group.mulTorsionFreeRank`. -/
@[expose] noncomputable def torsionFreeRank : ℕ :=
  Group.mulTorsionFreeRank (Group.Abelianization G)

/-- Definitional unfolding of `PaperLib.Abelianization.torsionFreeRank`. -/
theorem torsionFreeRank_def :
    torsionFreeRank G = Group.mulTorsionFreeRank (Group.Abelianization G) :=
  rfl

/-- Group isomorphism invariance of `PaperLib.Abelianization.torsionFreeRank`. -/
theorem torsionFreeRank_congr {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    torsionFreeRank G₁ = torsionFreeRank G₂ :=
  Group.mulTorsionFreeRank_congr e.abelianizationCongr

private theorem mulTorsionFreeRank_eq_of_fg [Group.FG G] :
    Group.mulTorsionFreeRank (Group.Abelianization G) =
      Group.mulTorsionFreeRank (TorsionFree G) := by
  have := fg_abelianization G
  obtain ⟨T, _, _, ⟨e⟩⟩ := Group.exists_mulEquiv_pi_int_prod_finite (Group.Abelianization G)
  have hbot : CommGroup.torsion (Fin (Group.mulTorsionFreeRank (Group.Abelianization G)) →
      Multiplicative ℤ) = ⊥ :=
    CommGroup.isMulTorsionFree_iff_torsion_eq_bot.mp inferInstance
  have htor : CommGroup.torsion ((Fin (Group.mulTorsionFreeRank (Group.Abelianization G)) →
      Multiplicative ℤ) × T) = (⊥ : Subgroup _).prod ⊤ := by
    rw [CommGroup.torsion_prod, hbot,
      CommGroup.torsion_eq_top_iff.mpr (isMulTorsion_of_finite (G := T))]
  have eQ : TorsionFree G ≃* ((Fin (Group.mulTorsionFreeRank (Group.Abelianization G)) →
      Multiplicative ℤ) × T) ⧸ ((⊥ : Subgroup _).prod (⊤ : Subgroup T)) :=
    QuotientGroup.congr (CommGroup.torsion (Group.Abelianization G)) _ e
      (by rw [e.map_torsion, htor])
  have eFst : (((Fin (Group.mulTorsionFreeRank (Group.Abelianization G)) → Multiplicative ℤ) × T) ⧸
      ((⊥ : Subgroup _).prod (⊤ : Subgroup T))) ≃*
      (Fin (Group.mulTorsionFreeRank (Group.Abelianization G)) → Multiplicative ℤ) := by
    refine (QuotientGroup.quotientMulEquivOfEq ?_).trans
      (QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.fst _ _) Prod.fst_surjective)
    ext ⟨a, b⟩
    simp [Subgroup.mem_prod]
  rw [Group.mulTorsionFreeRank_congr (eQ.trans eFst),
    Group.mulTorsionFreeRank_pi_multiplicative_int]

private noncomputable def torsionFreeAddEquivFinrank [Group.FG G] :
    Additive (TorsionFree G) ≃+
      (Fin (Module.finrank ℤ (Additive (TorsionFree G))) → ℤ) := by
  have := moduleFinite_additive_torsionFree G
  have := moduleFree_additive_torsionFree G
  let b := Module.Free.chooseBasis ℤ (Additive (TorsionFree G))
  let _ : Fintype (Module.Free.ChooseBasisIndex ℤ (Additive (TorsionFree G))) :=
    Module.Free.ChooseBasisIndex.fintype ℤ (Additive (TorsionFree G))
  let eIdx : Module.Free.ChooseBasisIndex ℤ (Additive (TorsionFree G)) ≃
      Fin (Module.finrank ℤ (Additive (TorsionFree G))) :=
    (Fintype.equivFin _).trans
      (finCongr (Module.finrank_eq_card_chooseBasisIndex ℤ (Additive (TorsionFree G))).symm)
  exact b.equivFun.toAddEquiv.trans (AddEquiv.arrowCongr eIdx (AddEquiv.refl ℤ))

/-- When `G` is finitely generated, `PaperLib.Abelianization.torsionFreeRank G` coincides with the
free `ℤ`-module rank `Module.finrank ℤ (Additive (TorsionFree G))`. -/
theorem torsionFreeRank_eq_finrank [Group.FG G] :
    torsionFreeRank G = Module.finrank ℤ (Additive (TorsionFree G)) := by
  let eMul : TorsionFree G ≃*
      (Fin (Module.finrank ℤ (Additive (TorsionFree G))) → Multiplicative ℤ) :=
    (AddEquiv.toMultiplicativeRight (torsionFreeAddEquivFinrank G)).trans
      (MulEquiv.piMultiplicative fun _ ↦ ℤ)
  rw [torsionFreeRank_def, mulTorsionFreeRank_eq_of_fg G, Group.mulTorsionFreeRank_congr eMul,
    Group.mulTorsionFreeRank_pi_multiplicative_int]

/-- For a finitely generated group `G`, an additive group isomorphism between
`Additive (TorsionFree G)` and `Fin (torsionFreeRank G) → ℤ`. -/
noncomputable def torsionFreeAddEquivPiInt [Group.FG G] :
    Additive (TorsionFree G) ≃+ (Fin (torsionFreeRank G) → ℤ) :=
  (torsionFreeAddEquivFinrank G).trans
    (AddEquiv.arrowCongr (finCongr (torsionFreeRank_eq_finrank G).symm) (AddEquiv.refl ℤ))

/-- For a finitely generated group `G`, a multiplicative group isomorphism between `TorsionFree G`
and `Multiplicative (Fin (torsionFreeRank G) → ℤ)`. -/
@[expose] noncomputable def torsionFreeMulEquivPiInt [Group.FG G] :
    TorsionFree G ≃* Multiplicative (Fin (torsionFreeRank G) → ℤ) :=
  AddEquiv.toMultiplicativeRight (torsionFreeAddEquivPiInt G)

/-- Definitional unfolding of `PaperLib.Abelianization.torsionFreeMulEquivPiInt`. -/
theorem torsionFreeMulEquivPiInt_def [Group.FG G] :
    torsionFreeMulEquivPiInt G = AddEquiv.toMultiplicativeRight (torsionFreeAddEquivPiInt G) :=
  rfl

/-- Pointwise evaluation of `PaperLib.Abelianization.torsionFreeMulEquivPiInt` via
`PaperLib.Abelianization.torsionFreeAddEquivPiInt`. -/
@[simp, grind =]
theorem torsionFreeMulEquivPiInt_apply [Group.FG G] (x : TorsionFree G) :
    Multiplicative.toAdd (torsionFreeMulEquivPiInt G x) =
      torsionFreeAddEquivPiInt G (Additive.ofMul x) :=
  rfl

end FinitelyGenerated

section CoordPairing

variable {G : Type u} [Group G]

namespace TorsionFree

/-- The additive character `Additive G →+ ℝ` associated to a coordinate vector `v : Fin k → ℝ`
and an integral coordinate isomorphism `e : TorsionFree G ≃* Multiplicative (Fin k → ℤ)`. -/
@[expose] noncomputable def coordAddRealHom {k : ℕ}
    (e : TorsionFree G ≃* Multiplicative (Fin k → ℤ)) (v : Fin k → ℝ) : Additive G →+ ℝ where
  toFun g :=
    ∑ i : Fin k, v i * (Multiplicative.toAdd (e (toTorsionFree G (Additive.toMul g))) i : ℝ)
  map_zero' := by simp
  map_add' g₁ g₂ := by
    simp only [toMul_add, map_mul, toAdd_mul, Pi.add_apply, Int.cast_add, mul_add,
      Finset.sum_add_distrib]

/-- Pointwise evaluation of `PaperLib.Abelianization.TorsionFree.coordAddRealHom`. -/
@[simp, grind =]
theorem coordAddRealHom_apply {k : ℕ}
    (e : TorsionFree G ≃* Multiplicative (Fin k → ℤ)) (v : Fin k → ℝ) (g : Additive G) :
    coordAddRealHom e v g =
      ∑ i : Fin k, v i * (Multiplicative.toAdd (e (toTorsionFree G (Additive.toMul g))) i : ℝ) :=
  rfl

/-- Given an integral coordinate isomorphism `e : TorsionFree G ≃* Multiplicative (Fin k → ℤ)`,
the coordinate pairing `v ↦ (g ↦ ∑ i, v i * (Multiplicative.toAdd (e (toTorsionFree G g)) i : ℝ))`
induces an additive equivalence `(Fin k → ℝ) ≃+ (Additive G →+ ℝ)`. -/
@[expose] noncomputable def coordAddRealEquiv {k : ℕ}
    (e : TorsionFree G ≃* Multiplicative (Fin k → ℤ)) :
    (Fin k → ℝ) ≃+ (Additive G →+ ℝ) where
  toFun := coordAddRealHom e
  invFun χ i :=
    liftAddReal χ (Additive.ofMul (e.symm (Multiplicative.ofAdd (Pi.single i (1 : ℤ)))))
  left_inv v := by
    funext i
    dsimp only
    let ψ : Additive (TorsionFree G) →+ ℝ :=
      { toFun := fun x ↦
          ∑ j : Fin k, v j * (Multiplicative.toAdd (e (Additive.toMul x)) j : ℝ)
        map_zero' := by simp
        map_add' := fun x₁ x₂ ↦ by
          simp only [toMul_add, map_mul, toAdd_mul, Pi.add_apply, Int.cast_add, mul_add,
            Finset.sum_add_distrib] }
    have hval : liftAddReal (coordAddRealHom e v) = ψ :=
      (liftAddReal_unique (coordAddRealHom e v) ψ fun _ ↦ rfl).symm
    rw [hval]
    have hψ : ψ (Additive.ofMul (e.symm (Multiplicative.ofAdd (Pi.single i (1 : ℤ))))) =
        ∑ j : Fin k, v j * ((Pi.single i (1 : ℤ) : Fin k → ℤ) j : ℝ) := by
      simp [ψ]
    rw [hψ, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  right_inv χ := by
    refine AddMonoidHom.ext fun g ↦ ?_
    set c : Fin k → ℤ := Multiplicative.toAdd (e (toTorsionFree G (Additive.toMul g)))
    have hsum : ∑ i : Fin k, c i • Pi.single i (1 : ℤ) = c := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have he_inv :
        Additive.ofMul (toTorsionFree G (Additive.toMul g)) =
          ∑ i : Fin k,
            c i • Additive.ofMul (e.symm (Multiplicative.ofAdd (Pi.single i (1 : ℤ)))) := by
      let eAdd : (Fin k → ℤ) ≃+ Additive (TorsionFree G) := MulEquiv.toAdditiveRight e.symm
      have hmap := congrArg eAdd hsum
      rw [map_sum] at hmap
      have hmap' :
          ∑ i : Fin k, c i • eAdd (Pi.single i (1 : ℤ)) = eAdd c := by
        simpa only [map_zsmul] using hmap
      have hec : eAdd c = Additive.ofMul (toTorsionFree G (Additive.toMul g)) := by
        simp [eAdd, c]
      rw [hec] at hmap'
      exact hmap'.symm
    have hcalc := congrArg (liftAddReal χ) he_inv
    rw [liftAddReal_toTorsionFree, map_sum] at hcalc
    have hsum_eq :
        ∑ i : Fin k,
            liftAddReal χ
              (Additive.ofMul (e.symm (Multiplicative.ofAdd (Pi.single i (1 : ℤ))))) *
              (c i : ℝ) =
          χ (Additive.ofMul (Additive.toMul g)) := by
      simpa [zsmul_eq_mul, mul_comm] using hcalc.symm
    exact hsum_eq
  map_add' v₁ v₂ := by
    refine AddMonoidHom.ext fun g ↦ ?_
    simp [coordAddRealHom, add_mul, Finset.sum_add_distrib]

/-- Forward evaluation of `PaperLib.Abelianization.TorsionFree.coordAddRealEquiv`. -/
@[simp, grind =]
theorem coordAddRealEquiv_apply {k : ℕ}
    (e : TorsionFree G ≃* Multiplicative (Fin k → ℤ)) (v : Fin k → ℝ) (g : Additive G) :
    coordAddRealEquiv e v g =
      ∑ i : Fin k, v i * (Multiplicative.toAdd (e (toTorsionFree G (Additive.toMul g))) i : ℝ) :=
  rfl

/-- Inverse evaluation of `PaperLib.Abelianization.TorsionFree.coordAddRealEquiv`. -/
@[simp, grind =]
theorem coordAddRealEquiv_symm_apply {k : ℕ}
    (e : TorsionFree G ≃* Multiplicative (Fin k → ℤ)) (χ : Additive G →+ ℝ) (i : Fin k) :
    (coordAddRealEquiv e).symm χ i =
      liftAddReal χ (Additive.ofMul (e.symm (Multiplicative.ofAdd (Pi.single i (1 : ℤ))))) :=
  rfl

end TorsionFree

end CoordPairing

/-! ### 5. Concrete Quotients and Rank Computations -/

section ConcreteExamples

/-- Quotienting `Multiplicative ℤ × Multiplicative (ZMod 2)` by torsion annihilates the
`ZMod 2` factor while preserving the infinite cyclic factor `Multiplicative ℤ`. -/
@[expose] def torsionFreeMulEquivIntOfProdZModTwo :
    TorsionFree (Multiplicative ℤ × Multiplicative (ZMod 2)) ≃* Multiplicative ℤ where
  toFun :=
    TorsionFree.lift
      (fun _ _ hn hpow ↦ pow_left_injective hn (hpow.trans (one_pow _).symm))
      (MonoidHom.fst (Multiplicative ℤ) (Multiplicative (ZMod 2)))
  invFun a := toTorsionFree (Multiplicative ℤ × Multiplicative (ZMod 2)) (a, 1)
  left_inv x := by
    obtain ⟨⟨a, b⟩, rfl⟩ := toTorsionFree_surjective _ x
    simp only [TorsionFree.lift_toTorsionFree]
    have hdiv : toTorsionFree (Multiplicative ℤ × Multiplicative (ZMod 2)) (a, 1) *
        (toTorsionFree (Multiplicative ℤ × Multiplicative (ZMod 2)) (a, b))⁻¹ = 1 := by
      rw [← map_inv, ← map_mul]
      have hsq : (toTorsionFree (Multiplicative ℤ × Multiplicative (ZMod 2))
          ((a, 1) * (a, b)⁻¹)) ^ 2 = 1 := by
        rw [← map_pow]
        have hpair :
            ((a, 1) * (a, b)⁻¹ : Multiplicative ℤ × Multiplicative (ZMod 2)) ^ 2 = 1 := by
          apply Prod.ext
          · simp
          · change (1 * b⁻¹) ^ 2 = (1 : Multiplicative (ZMod 2))
            rw [one_mul, inv_pow]
            have hb2 : b ^ 2 = (1 : Multiplicative (ZMod 2)) := by
              apply Multiplicative.toAdd.injective
              have h2 : (2 : ℕ) • Multiplicative.toAdd b = (0 : ZMod 2) := by
                rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
              simpa using h2
            rw [hb2, inv_one]
        rw [hpair, map_one]
      exact TorsionFree.eq_one_of_pow_eq_one hsq two_ne_zero
    exact mul_inv_eq_one.mp hdiv
  right_inv _ := rfl
  map_mul' := map_mul _

/-- Forward evaluation of `PaperLib.Abelianization.torsionFreeMulEquivIntOfProdZModTwo` on images
of `toTorsionFree`. -/
@[simp, grind =]
theorem torsionFreeMulEquivIntOfProdZModTwo_toTorsionFree
    (p : Multiplicative ℤ × Multiplicative (ZMod 2)) :
    torsionFreeMulEquivIntOfProdZModTwo (toTorsionFree _ p) = p.1 :=
  rfl

/-- Inverse evaluation of `PaperLib.Abelianization.torsionFreeMulEquivIntOfProdZModTwo`. -/
@[simp, grind =]
theorem torsionFreeMulEquivIntOfProdZModTwo_symm_apply (a : Multiplicative ℤ) :
    torsionFreeMulEquivIntOfProdZModTwo.symm a =
      toTorsionFree (Multiplicative ℤ × Multiplicative (ZMod 2)) (a, 1) :=
  rfl

/-- `Multiplicative ℤ × Multiplicative (ZMod 2)` has nontrivial torsion-free abelianization. -/
theorem nontrivial_torsionFree_int_prod_zmod_two :
    Nontrivial (TorsionFree (Multiplicative ℤ × Multiplicative (ZMod 2))) := by
  have : Nontrivial (Multiplicative ℤ) :=
    ⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, fun h ↦ by
      have h01 : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd h
      exact zero_ne_one h01⟩
  exact torsionFreeMulEquivIntOfProdZModTwo.toEquiv.nontrivial

/-- `toTorsionFree` is not generally injective, even on commutative groups: in
`Multiplicative ℤ × Multiplicative (ZMod 2)`, the nontrivial 2-torsion element `(1, ofAdd 1)` lies
in the kernel of `toTorsionFree`. -/
theorem not_injective_toTorsionFree_int_prod_zmod_two :
    ¬ Function.Injective (toTorsionFree (Multiplicative ℤ × Multiplicative (ZMod 2))) := by
  intro hinj
  let g : Multiplicative ℤ × Multiplicative (ZMod 2) := (1, Multiplicative.ofAdd (1 : ZMod 2))
  have hg_ne : g ≠ 1 := by
    intro h
    have h2 : (1 : ZMod 2) = 0 := congrArg (fun p ↦ Multiplicative.toAdd p.2) h
    exact one_ne_zero h2
  have hg_ker : toTorsionFree _ g = toTorsionFree _ 1 :=
    torsionFreeMulEquivIntOfProdZModTwo.injective rfl
  exact hg_ne (hinj hg_ker)

/-- `Multiplicative ℤ × Multiplicative (ZMod 2)` has torsion-free abelianization rank `1`. -/
@[simp]
theorem torsionFreeRank_int_prod_zmod_two :
    torsionFreeRank (Multiplicative ℤ × Multiplicative (ZMod 2)) = 1 := by
  rw [torsionFreeRank_def, mulTorsionFreeRank_eq_of_fg,
    Group.mulTorsionFreeRank_congr torsionFreeMulEquivIntOfProdZModTwo,
    Group.mulTorsionFreeRank_multiplicative_int]

/-- The symmetric group `Equiv.Perm (Fin 3)` is a nontrivial group whose torsion-free
abelianization is trivial (`Subsingleton`). -/
theorem subsingleton_torsionFree_perm_fin_three :
    Subsingleton (TorsionFree (Equiv.Perm (Fin 3))) := by
  refine (subsingleton_iff_forall_eq 1).mpr fun x ↦ ?_
  obtain ⟨σ, rfl⟩ := toTorsionFree_surjective (Equiv.Perm (Fin 3)) x
  rw [← MonoidHom.mem_ker, mem_ker_toTorsionFree_iff]
  exact isOfFinOrder_of_finite (Group.Abelianization.of σ)

/-- The symmetric group `Equiv.Perm (Fin 3)` has torsion-free abelianization rank `0`. -/
@[simp]
theorem torsionFreeRank_perm_fin_three :
    torsionFreeRank (Equiv.Perm (Fin 3)) = 0 := by
  rw [torsionFreeRank_def, Group.mulTorsionFreeRank_eq_zero_of_finite]

private theorem torsionFree_nondegeneracy_witness :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      Subsingleton (TorsionFree (Equiv.Perm (Fin 3))) ∧
      torsionFreeRank (Equiv.Perm (Fin 3)) = 0 ∧
      Nontrivial (TorsionFree (Multiplicative ℤ × Multiplicative (ZMod 2))) ∧
      torsionFreeRank (Multiplicative ℤ × Multiplicative (ZMod 2)) = 1 ∧
      ¬ Function.Injective (toTorsionFree (Multiplicative ℤ × Multiplicative (ZMod 2))) :=
  ⟨⟨1, Equiv.swap 0 1, by decide⟩, subsingleton_torsionFree_perm_fin_three,
    torsionFreeRank_perm_fin_three, nontrivial_torsionFree_int_prod_zmod_two,
    torsionFreeRank_int_prod_zmod_two, not_injective_toTorsionFree_int_prod_zmod_two⟩

end ConcreteExamples

end PaperLib.Abelianization
