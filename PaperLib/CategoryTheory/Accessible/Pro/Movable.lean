module

public import PaperLib.CategoryTheory.Accessible.Pro.Basic
public import Mathlib.Basic.Countable.Basic
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Directed
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Union

/-!
# Movable and Uniformly Movable Inverse Systems in Pro-Categories

Building on `TauCeti.Pro` and the stage-morphism and cone-family calculus in
`PaperLib.CategoryTheory.Accessible.Pro.Basic`, this module develops movability and uniform
movability for cofiltered inverse systems (Mardešić and Segal, *Shape Theory — The Inverse System
Approach*, North-Holland, 1982, Chapter II, §§ 6–7, pp. 159–173 and p. 255):

1. **Movability and uniform movability**: Definitions of `IsMovableSystem` and
   `IsUniformlyMovableSystem` for arbitrary small cofiltered diagrams `F : J ⥤ C`, cone-family
   characterization `isUniformlyMovableSystem_iff_cone` via
   `PaperLib.CategoryTheory.Pro.constHomMkEquiv`, the implication
   `IsUniformlyMovableSystem.isMovableSystem`, and specializations `isMovableSystem_op_iff` and
   `isUniformlyMovableSystem_op_iff` to nonempty directed preorders `F : Λᵒᵖ ⥤ C`.
2. **Invariance under pro-isomorphism**: Proofs (`isMovableSystem_of_iso`,
   `isMovableSystem_iff_of_iso`, `isUniformlyMovableSystem_of_iso`,
   `isUniformlyMovableSystem_iff_of_iso`) that both movability and uniform movability depend only
   on the isomorphism class of `Pro.mk F` in `Pro C`.
3. **Sequential equivalence**: Mardešić and Segal's theorem
   (`isUniformlyMovableSystem_asSmallNatOp_iff` in arbitrary morphism universe `v` and
   `isUniformlyMovableSystem_natOp_iff` in `Category.{0}`) showing that for inverse sequences
   indexed by `ℕᵒᵖ`, movability and uniform movability coincide.
4. **Waterhouse's counterexample**: Explicit construction
   `waterhouseSystem Ω : (Finset Ω)ᵒᵖ ⥤ Type v` of finite-domain injections into `ULift.{v} ℕ` with
   surjective restriction maps, proving that `waterhouseSystem Ω` is always movable
   (`isMovableSystem_waterhouseSystem`) but fails to be uniformly movable whenever `¬ Countable Ω`
   (`not_isUniformlyMovableSystem_waterhouseSystem`), yielding the existential separation
   `exists_isMovableSystem_not_isUniformlyMovableSystem`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.CategoryTheory.Pro.IsMovableSystem`: movability predicate for a small cofiltered
  diagram `F : J ⥤ C`.
* `PaperLib.CategoryTheory.Pro.IsUniformlyMovableSystem`: uniform movability predicate for
  `F : J ⥤ C`.
* `PaperLib.CategoryTheory.Pro.waterhouseSystem`: Waterhouse's inverse system of finite-domain
  injections into `ULift.{v} ℕ` over `(Finset Ω)ᵒᵖ`.

## Main results

* `PaperLib.CategoryTheory.Pro.isUniformlyMovableSystem_iff_cone`: characterization of uniform
  movability via compatible cone families in `C`.
* `PaperLib.CategoryTheory.Pro.IsUniformlyMovableSystem.isMovableSystem`: every uniformly movable
  inverse system is movable.
* `PaperLib.CategoryTheory.Pro.isMovableSystem_op_iff`,
  `PaperLib.CategoryTheory.Pro.isUniformlyMovableSystem_op_iff`: specializations to diagrams
  `F : Λᵒᵖ ⥤ C` indexed by nonempty directed preorders.
* `PaperLib.CategoryTheory.Pro.isMovableSystem_of_iso`,
  `PaperLib.CategoryTheory.Pro.isMovableSystem_iff_of_iso`,
  `PaperLib.CategoryTheory.Pro.isUniformlyMovableSystem_of_iso`,
  `PaperLib.CategoryTheory.Pro.isUniformlyMovableSystem_iff_of_iso`: invariance of movability and
  uniform movability under isomorphism in `Pro C`.
* `PaperLib.CategoryTheory.Pro.isUniformlyMovableSystem_asSmallNatOp_iff`,
  `PaperLib.CategoryTheory.Pro.isUniformlyMovableSystem_natOp_iff`: equivalence of uniform
  movability and movability for inverse sequences.
* `PaperLib.CategoryTheory.Pro.waterhouseSystem_obj`,
  `PaperLib.CategoryTheory.Pro.waterhouseSystem_map_apply`,
  `PaperLib.CategoryTheory.Pro.isMovableSystem_waterhouseSystem`,
  `PaperLib.CategoryTheory.Pro.not_isUniformlyMovableSystem_waterhouseSystem`,
  `PaperLib.CategoryTheory.Pro.exists_isMovableSystem_not_isUniformlyMovableSystem`: Waterhouse's
  movable but non-uniformly-movable inverse system over finite subsets of an uncountable set.

## References

* S. Mardešić and J. Segal, *Shape Theory — The Inverse System Approach*, North-Holland
  Mathematical Library 26, North-Holland, Amsterdam, 1982, Chapter II, §§ 6–7,
  doi:10.1016/c2009-0-07328-0.
* J. Dydak and J. Segal, *Shape Theory*, Lecture Notes in Mathematics 688, Springer-Verlag,
  Berlin, 1978, doi:10.1007/bfb0067572.
* W. C. Waterhouse, *An empty inverse limit*, Proceedings of the American Mathematical Society 36
  (1972), no. 2, 618, doi:10.1090/s0002-9939-1972-0309047-x.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TauCeti

namespace PaperLib.CategoryTheory.Pro

universe v u

/-! ### Definitions, cone characterizations, and directed-preorder specializations -/

section Definitions

variable {C : Type u} [Category.{v} C] {J : Type v} [SmallCategory J] [IsCofiltered J]

/-- An inverse system `F : J ⥤ C` indexed by a small cofiltered category `J` is *movable* if
every stage `i : J` admits a stage `m : J` and an arrow `u : m ⟶ i` such that every arrow
`v : k ⟶ i` admits a lift `r : F.obj m ⟶ F.obj k` in `C` satisfying `r ≫ F.map v = F.map u`. -/
@[expose]
def IsMovableSystem (F : J ⥤ C) : Prop :=
  ∀ i : J, ∃ (m : J) (u : m ⟶ i),
    ∀ (k : J) (v : k ⟶ i), ∃ r : F.obj m ⟶ F.obj k, r ≫ F.map v = F.map u

/-- An inverse system `F : J ⥤ C` indexed by a small cofiltered category `J` is *uniformly movable*
if every stage `i : J` admits a stage `m : J`, an arrow `u : m ⟶ i`, and a pro-morphism
`r : Pro.const.obj (F.obj m) ⟶ Pro.mk F` satisfying `r ≫ Pro.π F i = Pro.const.map (F.map u)`. -/
@[expose]
def IsUniformlyMovableSystem (F : J ⥤ C) : Prop :=
  ∀ i : J, ∃ (m : J) (u : m ⟶ i) (r : Pro.const.obj (F.obj m) ⟶ Pro.mk F),
    r ≫ Pro.π F i = Pro.const.map (F.map u)

omit [IsCofiltered J] in
/-- Unfolding characterization of `IsMovableSystem`. -/
theorem isMovableSystem_iff (F : J ⥤ C) :
    IsMovableSystem F ↔
      ∀ i : J, ∃ (m : J) (u : m ⟶ i),
        ∀ (k : J) (v : k ⟶ i), ∃ r : F.obj m ⟶ F.obj k, r ≫ F.map v = F.map u :=
  Iff.rfl

/-- Unfolding characterization of `IsUniformlyMovableSystem`. -/
theorem isUniformlyMovableSystem_iff (F : J ⥤ C) :
    IsUniformlyMovableSystem F ↔
      ∀ i : J, ∃ (m : J) (u : m ⟶ i) (r : Pro.const.obj (F.obj m) ⟶ Pro.mk F),
        r ≫ Pro.π F i = Pro.const.map (F.map u) :=
  Iff.rfl

/-- An inverse system `F : J ⥤ C` is uniformly movable if and only if every stage `i : J` admits
`m : J`, `u : m ⟶ i`, and a compatible cone family `c : ∀ k : J, F.obj m ⟶ F.obj k` in `C` with
`c i = F.map u`. -/
theorem isUniformlyMovableSystem_iff_cone (F : J ⥤ C) :
    IsUniformlyMovableSystem F ↔
      ∀ i : J, ∃ (m : J) (u : m ⟶ i) (c : ∀ k : J, F.obj m ⟶ F.obj k),
        (∀ ⦃k₁ k₂ : J⦄ (a : k₁ ⟶ k₂), c k₁ ≫ F.map a = c k₂) ∧ c i = F.map u := by
  constructor
  · intro hF i
    obtain ⟨m, u, r, hr⟩ := hF i
    refine ⟨m, u, (constHomMkEquiv (F.obj m) F r).1, (constHomMkEquiv (F.obj m) F r).2, ?_⟩
    apply Pro.const.fullyFaithful.map_injective
    rw [const_map_constHomMkEquiv_coe, hr]
  · intro hF i
    obtain ⟨m, u, c, hc, hci⟩ := hF i
    refine ⟨m, u, (constHomMkEquiv (F.obj m) F).symm ⟨c, hc⟩, ?_⟩
    rw [constHomMkEquiv_symm_comp_π]
    exact congrArg Pro.const.map hci

/-- Every uniformly movable inverse system is movable. -/
theorem IsUniformlyMovableSystem.isMovableSystem {F : J ⥤ C} (hF : IsUniformlyMovableSystem F) :
    IsMovableSystem F := by
  rw [isUniformlyMovableSystem_iff_cone] at hF
  intro i
  obtain ⟨m, u, c, hc, hci⟩ := hF i
  exact ⟨m, u, fun k v ↦ ⟨c k, (hc v).trans hci⟩⟩

/-- Specialization of `IsMovableSystem` to an inverse system `F : Λᵒᵖ ⥤ C` indexed by the opposite
of a preordered type `(Λ, ≤)`. -/
theorem isMovableSystem_op_iff {Λ : Type v} [Preorder Λ] (F : Λᵒᵖ ⥤ C) :
    IsMovableSystem F ↔
      ∀ lam : Λ, ∃ (m : Λ) (hlm : lam ≤ m),
        ∀ (k : Λ) (hlk : lam ≤ k),
          ∃ r : F.obj (op m) ⟶ F.obj (op k),
            r ≫ F.map (homOfLE hlk).op = F.map (homOfLE hlm).op := by
  constructor
  · intro hF lam
    obtain ⟨m, u, hu⟩ := hF (op lam)
    have hlm : lam ≤ m.unop := leOfHom u.unop
    have hu_eq : (homOfLE hlm).op = u := Subsingleton.elim _ _
    refine ⟨m.unop, hlm, fun k hlk ↦ ?_⟩
    obtain ⟨r, hr⟩ := hu (op k) (homOfLE hlk).op
    exact ⟨r, by simpa [hu_eq] using hr⟩
  · intro hF i
    obtain ⟨m, hlm, hm⟩ := hF i.unop
    refine ⟨op m, (homOfLE hlm).op, fun k v ↦ ?_⟩
    have hlk : i.unop ≤ k.unop := leOfHom v.unop
    have hv_eq : (homOfLE hlk).op = v := Subsingleton.elim _ _
    obtain ⟨r, hr⟩ := hm k.unop hlk
    exact ⟨r, by simpa [hv_eq] using hr⟩

/-- Specialization of `IsUniformlyMovableSystem` to an inverse system `F : Λᵒᵖ ⥤ C` indexed by
the opposite of a nonempty directed preorder `(Λ, ≤)`. -/
theorem isUniformlyMovableSystem_op_iff {Λ : Type v} [Preorder Λ] [IsDirected Λ (· ≤ ·)]
    [Nonempty Λ] (F : Λᵒᵖ ⥤ C) :
    IsUniformlyMovableSystem F ↔
      ∀ lam : Λ, ∃ (m : Λ) (hlm : lam ≤ m)
        (c : ∀ k : Λ, F.obj (op m) ⟶ F.obj (op k)),
        (∀ ⦃k₁ k₂ : Λ⦄ (hk : k₂ ≤ k₁), c k₁ ≫ F.map (homOfLE hk).op = c k₂) ∧
          c lam = F.map (homOfLE hlm).op := by
  rw [isUniformlyMovableSystem_iff_cone]
  constructor
  · intro hF lam
    obtain ⟨m, u, c, hc, hci⟩ := hF (op lam)
    have hlm : lam ≤ m.unop := leOfHom u.unop
    have hu_eq : (homOfLE hlm).op = u := Subsingleton.elim _ _
    refine ⟨m.unop, hlm, fun k ↦ c (op k), fun k₁ k₂ hk ↦ hc (homOfLE hk).op, ?_⟩
    simpa [hu_eq] using hci
  · intro hF i
    obtain ⟨m, hlm, c, hc, hci⟩ := hF i.unop
    refine ⟨op m, (homOfLE hlm).op, fun k ↦ c k.unop, ?_, ?_⟩
    · intro k₁ k₂ a
      have ha : (homOfLE (leOfHom a.unop)).op = a := Subsingleton.elim _ _
      simpa [ha] using hc (leOfHom a.unop)
    · simpa using hci

end Definitions

/-! ### Invariance under isomorphism in `Pro C` -/

section IsoInvariance

variable {C : Type u} [Category.{v} C]
variable {I : Type v} [SmallCategory I] [IsCofiltered I]
variable {J : Type v} [SmallCategory J] [IsCofiltered J]

private theorem exists_stage_bridge {F : I ⥤ C} {G : J ⥤ C} (e : Pro.mk F ≅ Pro.mk G)
    (j : J) (i : I) (f : F.obj i ⟶ G.obj j)
    (hf : e.hom ≫ Pro.π G j = Pro.π F i ≫ Pro.const.map f)
    (m : I) (u : m ⟶ i) :
    ∃ (n : J) (b : n ⟶ j) (j₁ : J) (a₁ : n ⟶ j₁) (g : G.obj j₁ ⟶ F.obj m),
      G.map a₁ ≫ g ≫ F.map u ≫ f = G.map b := by
  obtain ⟨j₁, g, hg⟩ := hom_const_exists_eq_π_comp_const_map (e.inv ≫ Pro.π F m)
  let j₂ : J := IsCofiltered.min j j₁
  let w₀ : j₂ ⟶ j := IsCofiltered.minToLeft j j₁
  let w₁ : j₂ ⟶ j₁ := IsCofiltered.minToRight j j₁
  have hπj₂ : Pro.π G j₂ ≫ Pro.const.map (G.map w₁ ≫ g ≫ F.map u ≫ f) =
      Pro.π G j₂ ≫ Pro.const.map (G.map w₀) := by
    calc
      Pro.π G j₂ ≫ Pro.const.map (G.map w₁ ≫ g ≫ F.map u ≫ f)
          = (Pro.π G j₂ ≫ Pro.const.map (G.map w₁)) ≫
              Pro.const.map g ≫ Pro.const.map (F.map u) ≫ Pro.const.map f := by
            simp [Functor.map_comp]
      _ = Pro.π G j₁ ≫ Pro.const.map g ≫ Pro.const.map (F.map u) ≫ Pro.const.map f := by
            rw [Pro.π_naturality]
      _ = (Pro.π G j₁ ≫ Pro.const.map g) ≫ Pro.const.map (F.map u) ≫ Pro.const.map f := by
            rw [← Category.assoc, ← Category.assoc]
      _ = (e.inv ≫ Pro.π F m) ≫ Pro.const.map (F.map u) ≫ Pro.const.map f := by
            rw [← hg]
      _ = e.inv ≫ (Pro.π F m ≫ Pro.const.map (F.map u)) ≫ Pro.const.map f := by
            rw [Category.assoc, Category.assoc]
      _ = e.inv ≫ (Pro.π F i ≫ Pro.const.map f) := by
            rw [Pro.π_naturality]
      _ = (e.inv ≫ e.hom) ≫ Pro.π G j := by
            rw [← hf, Category.assoc]
      _ = Pro.π G j := by simp
      _ = Pro.π G j₂ ≫ Pro.const.map (G.map w₀) := (Pro.π_naturality G w₀).symm
  obtain ⟨n, z, hz⟩ := (π_comp_const_map_eq_iff' G _ _).mp hπj₂
  refine ⟨n, z ≫ w₀, j₁, z ≫ w₁, g, ?_⟩
  simpa [Functor.map_comp, Category.assoc] using hz

/-- If `Pro.mk F ≅ Pro.mk G` in `Pro C` and `F` is movable, then `G` is movable. -/
theorem isMovableSystem_of_iso {F : I ⥤ C} {G : J ⥤ C} (e : Pro.mk F ≅ Pro.mk G)
    (hF : IsMovableSystem F) : IsMovableSystem G := by
  intro j
  obtain ⟨i, f, hf⟩ := hom_const_exists_eq_π_comp_const_map (e.hom ≫ Pro.π G j)
  obtain ⟨m, u, hu⟩ := hF i
  obtain ⟨n, b, j₁, a₁, g, hbridge⟩ := exists_stage_bridge e j i f hf m u
  refine ⟨n, b, fun j' c ↦ ?_⟩
  obtain ⟨i', f', hf'⟩ := hom_const_exists_eq_π_comp_const_map (e.hom ≫ Pro.π G j')
  have hπF : Pro.π F i' ≫ Pro.const.map (f' ≫ G.map c) = Pro.π F i ≫ Pro.const.map f := by
    calc
      Pro.π F i' ≫ Pro.const.map (f' ≫ G.map c)
          = (Pro.π F i' ≫ Pro.const.map f') ≫ Pro.const.map (G.map c) := by
            simp [Functor.map_comp]
      _ = e.hom ≫ Pro.π G j' ≫ Pro.const.map (G.map c) := by
            rw [← hf', Category.assoc]
      _ = e.hom ≫ Pro.π G j := by
            rw [Pro.π_naturality]
      _ = Pro.π F i ≫ Pro.const.map f := hf
  obtain ⟨k, v', v, hvv'⟩ := (π_comp_const_map_eq_iff F _ _).mp hπF
  obtain ⟨r, hr⟩ := hu k v
  refine ⟨G.map a₁ ≫ g ≫ r ≫ F.map v' ≫ f', ?_⟩
  calc
    (G.map a₁ ≫ g ≫ r ≫ F.map v' ≫ f') ≫ G.map c
        = G.map a₁ ≫ g ≫ r ≫ (F.map v' ≫ f' ≫ G.map c) := by
          simp [Category.assoc]
    _ = G.map a₁ ≫ g ≫ (r ≫ F.map v) ≫ f := by
          simp [Category.assoc, hvv']
    _ = G.map a₁ ≫ g ≫ F.map u ≫ f := by
          rw [hr]
    _ = G.map b := hbridge

/-- Movability is invariant under isomorphism in `Pro C`. -/
theorem isMovableSystem_iff_of_iso {F : I ⥤ C} {G : J ⥤ C} (e : Pro.mk F ≅ Pro.mk G) :
    IsMovableSystem F ↔ IsMovableSystem G :=
  ⟨isMovableSystem_of_iso e, isMovableSystem_of_iso e.symm⟩

/-- If `Pro.mk F ≅ Pro.mk G` in `Pro C` and `F` is uniformly movable, then `G` is uniformly
movable. -/
theorem isUniformlyMovableSystem_of_iso {F : I ⥤ C} {G : J ⥤ C} (e : Pro.mk F ≅ Pro.mk G)
    (hF : IsUniformlyMovableSystem F) : IsUniformlyMovableSystem G := by
  intro j
  obtain ⟨i, f, hf⟩ := hom_const_exists_eq_π_comp_const_map (e.hom ≫ Pro.π G j)
  obtain ⟨m, u, r, hr⟩ := hF i
  obtain ⟨n, b, j₁, a₁, g, hbridge⟩ := exists_stage_bridge e j i f hf m u
  refine ⟨n, b, Pro.const.map (G.map a₁ ≫ g) ≫ r ≫ e.hom, ?_⟩
  calc
    (Pro.const.map (G.map a₁ ≫ g) ≫ r ≫ e.hom) ≫ Pro.π G j
        = Pro.const.map (G.map a₁ ≫ g) ≫ (r ≫ Pro.π F i) ≫ Pro.const.map f := by
          rw [Category.assoc, Category.assoc, hf, Category.assoc]
    _ = Pro.const.map (G.map a₁ ≫ g) ≫ Pro.const.map (F.map u) ≫ Pro.const.map f := by
          rw [hr]
    _ = Pro.const.map (G.map a₁ ≫ g ≫ F.map u ≫ f) := by
          simp [Functor.map_comp]
    _ = Pro.const.map (G.map b) := by
          rw [hbridge]

/-- Uniform movability is invariant under isomorphism in `Pro C`. -/
theorem isUniformlyMovableSystem_iff_of_iso {F : I ⥤ C} {G : J ⥤ C} (e : Pro.mk F ≅ Pro.mk G) :
    IsUniformlyMovableSystem F ↔ IsUniformlyMovableSystem G :=
  ⟨isUniformlyMovableSystem_of_iso e, isUniformlyMovableSystem_of_iso e.symm⟩

end IsoInvariance

/-! ### Mardešić–Segal equivalence for inverse sequences -/

section Sequential

private abbrev natAsSmallIdx (n : ℕ) : AsSmall.{v} ℕᵒᵖ :=
  AsSmall.up.obj (op n)

private theorem natAsSmallIdx_down (k : AsSmall.{v} ℕᵒᵖ) :
    natAsSmallIdx.{v} (AsSmall.down.obj k).unop = k :=
  ULift.ext rfl

private def natAsSmallBond {C : Type u} [Category.{v} C] (F : AsSmall.{v} ℕᵒᵖ ⥤ C)
    {m n : ℕ} (h : m ≤ n) : F.obj (natAsSmallIdx.{v} n) ⟶ F.obj (natAsSmallIdx.{v} m) :=
  F.map (AsSmall.up.map (homOfLE h).op)

private theorem natAsSmallBond_refl {C : Type u} [Category.{v} C] (F : AsSmall.{v} ℕᵒᵖ ⥤ C)
    (n : ℕ) : natAsSmallBond F (le_refl n) = 𝟙 _ := by
  dsimp [natAsSmallBond]
  simp

private theorem natAsSmallBond_comp {C : Type u} [Category.{v} C] (F : AsSmall.{v} ℕᵒᵖ ⥤ C)
    {k l m : ℕ} (hkl : k ≤ l) (hlm : l ≤ m) :
    natAsSmallBond F hlm ≫ natAsSmallBond F hkl = natAsSmallBond F (hkl.trans hlm) := by
  dsimp [natAsSmallBond]
  rw [← Functor.map_comp]
  have heq : AsSmall.up.map (homOfLE hlm).op ≫ AsSmall.up.map (homOfLE hkl).op =
      AsSmall.up.map (homOfLE (hkl.trans hlm)).op :=
    ULift.ext (Subsingleton.elim _ _)
  rw [heq]

private def seqStage (μ : ℕ → ℕ) (n₀ : ℕ) : ℕ → ℕ
  | 0 => n₀
  | t + 1 => max (μ (seqStage μ n₀ t)) (seqStage μ n₀ t + 1)

private def seqChain {C : Type u} [Category.{v} C] (F : AsSmall.{v} ℕᵒᵖ ⥤ C)
    (m : ℕ → ℕ) (d : ∀ t : ℕ, F.obj (natAsSmallIdx.{v} (m (t + 1))) ⟶
      F.obj (natAsSmallIdx.{v} (m (t + 2)))) :
    ∀ t : ℕ, F.obj (natAsSmallIdx.{v} (m 1)) ⟶ F.obj (natAsSmallIdx.{v} (m (t + 1)))
  | 0 => 𝟙 _
  | t + 1 => seqChain F m d t ≫ d t

/-- Mardešić–Segal Sequential Equivalence in arbitrary morphism universe `v`: an inverse sequence
`F : AsSmall.{v} ℕᵒᵖ ⥤ C` is uniformly movable if and only if it is movable. -/
theorem isUniformlyMovableSystem_asSmallNatOp_iff {C : Type u} [Category.{v} C]
    (F : AsSmall.{v} ℕᵒᵖ ⥤ C) :
    IsUniformlyMovableSystem F ↔ IsMovableSystem F := by
  refine ⟨IsUniformlyMovableSystem.isMovableSystem, fun hF ↦ ?_⟩
  have hStep : ∀ n : ℕ, ∃ (m : ℕ) (hnm : n ≤ m),
      ∀ (k : ℕ) (hnk : n ≤ k),
        ∃ r : F.obj (natAsSmallIdx.{v} m) ⟶ F.obj (natAsSmallIdx.{v} k),
          r ≫ natAsSmallBond F hnk = natAsSmallBond F hnm := by
    intro n
    obtain ⟨m, u, hu⟩ := hF (natAsSmallIdx.{v} n)
    have hnm : n ≤ (AsSmall.down.obj m).unop := leOfHom (AsSmall.down.map u).unop
    have hm_eq : natAsSmallIdx.{v} (AsSmall.down.obj m).unop = m := natAsSmallIdx_down m
    have hu_eq : AsSmall.up.map (homOfLE hnm).op = eqToHom hm_eq ≫ u :=
      ULift.ext (Subsingleton.elim _ _)
    refine ⟨(AsSmall.down.obj m).unop, hnm, fun k hnk ↦ ?_⟩
    obtain ⟨r, hr⟩ := hu (natAsSmallIdx.{v} k) (AsSmall.up.map (homOfLE hnk).op)
    refine ⟨eqToHom (congrArg F.obj hm_eq) ≫ r, ?_⟩
    dsimp only [natAsSmallBond]
    rw [Category.assoc, hr, hu_eq, Functor.map_comp, eqToHom_map]
  let μ : ℕ → ℕ := fun n ↦ Classical.choose (hStep n)
  have hμ_le : ∀ n : ℕ, n ≤ μ n := fun n ↦ (Classical.choose_spec (hStep n)).1
  have hμ_lift : ∀ (n : ℕ) (k : ℕ) (hnk : n ≤ k),
      ∃ r : F.obj (natAsSmallIdx.{v} (μ n)) ⟶ F.obj (natAsSmallIdx.{v} k),
        r ≫ natAsSmallBond F hnk = natAsSmallBond F (hμ_le n) :=
    fun n ↦ (Classical.choose_spec (hStep n)).2
  rw [isUniformlyMovableSystem_iff_cone]
  intro i
  let n₀ : ℕ := (AsSmall.down.obj i).unop
  let m : ℕ → ℕ := seqStage μ n₀
  have hm_step : ∀ t : ℕ, m t ≤ m (t + 1) :=
    fun t ↦ le_trans (Nat.le_succ _) (le_max_right _ _)
  have hm_mono : Monotone m := monotone_nat_of_le_succ hm_step
  have hm_ge_add : ∀ t : ℕ, n₀ + t ≤ m t := by
    intro t
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      calc
        n₀ + (t + 1) = (n₀ + t) + 1 := by omega
        _ ≤ m t + 1 := Nat.add_le_add_right ih 1
        _ ≤ m (t + 1) := le_max_right _ _
  have hk_le_mk : ∀ k : ℕ, k ≤ m k :=
    fun k ↦ le_trans (Nat.le_add_left k n₀) (hm_ge_add k)
  have hμ_le_m : ∀ t : ℕ, μ (m t) ≤ m (t + 1) :=
    fun t ↦ le_max_left _ _
  have hd_ex : ∀ t : ℕ,
      ∃ d : F.obj (natAsSmallIdx.{v} (m (t + 1))) ⟶ F.obj (natAsSmallIdx.{v} (m (t + 2))),
        d ≫ natAsSmallBond F (hm_mono (Nat.le_add_right t 2)) =
          natAsSmallBond F (hm_step t) := by
    intro t
    obtain ⟨d₀, hd₀⟩ := hμ_lift (m t) (m (t + 2)) (hm_mono (Nat.le_add_right t 2))
    refine ⟨natAsSmallBond F (hμ_le_m t) ≫ d₀, ?_⟩
    rw [Category.assoc, hd₀, natAsSmallBond_comp]
  let d : ∀ t : ℕ, F.obj (natAsSmallIdx.{v} (m (t + 1))) ⟶ F.obj (natAsSmallIdx.{v} (m (t + 2))) :=
    fun t ↦ Classical.choose (hd_ex t)
  have hd_spec : ∀ t : ℕ,
      d t ≫ natAsSmallBond F (hm_mono (Nat.le_add_right t 2)) =
        natAsSmallBond F (hm_step t) :=
    fun t ↦ Classical.choose_spec (hd_ex t)
  let q : ∀ t : ℕ, F.obj (natAsSmallIdx.{v} (m 1)) ⟶ F.obj (natAsSmallIdx.{v} (m (t + 1))) :=
    seqChain F m d
  let c : ∀ t : ℕ, F.obj (natAsSmallIdx.{v} (m 1)) ⟶ F.obj (natAsSmallIdx.{v} (m t)) :=
    fun t ↦ q t ≫ natAsSmallBond F (hm_step t)
  have hc_zero : c 0 = natAsSmallBond F (hm_step 0) :=
    Category.id_comp _
  have hc_succ : ∀ t : ℕ, c (t + 1) ≫ natAsSmallBond F (hm_step t) = c t := by
    intro t
    dsimp [c, q, seqChain]
    rw [Category.assoc, Category.assoc, natAsSmallBond_comp, hd_spec]
  have hc_mono : ∀ {t s : ℕ} (hts : t ≤ s), c s ≫ natAsSmallBond F (hm_mono hts) = c t := by
    intro t s hts
    induction hts with
    | refl =>
      rw [natAsSmallBond_refl, Category.comp_id]
    | @step s hts ih =>
      rw [← natAsSmallBond_comp F (hm_mono hts) (hm_step s), ← Category.assoc, hc_succ, ih]
  let r : ∀ k : ℕ, F.obj (natAsSmallIdx.{v} (m 1)) ⟶ F.obj (natAsSmallIdx.{v} k) :=
    fun k ↦ c k ≫ natAsSmallBond F (hk_le_mk k)
  have hr_compat : ∀ {k l : ℕ} (hkl : k ≤ l), r l ≫ natAsSmallBond F hkl = r k := by
    intro k l hkl
    dsimp [r]
    rw [Category.assoc, natAsSmallBond_comp,
      ← natAsSmallBond_comp F (hk_le_mk k) (hm_mono hkl), ← Category.assoc, hc_mono hkl]
  have hr_n₀ : r n₀ = natAsSmallBond F (hm_step 0) :=
    (hc_mono (Nat.zero_le n₀)).trans hc_zero
  have hi_eq : natAsSmallIdx.{v} n₀ = i := natAsSmallIdx_down i
  refine ⟨natAsSmallIdx.{v} (m 1), AsSmall.up.map (homOfLE (hm_step 0)).op ≫ eqToHom hi_eq,
    fun k ↦ r (AsSmall.down.obj k).unop ≫
      eqToHom (congrArg F.obj (natAsSmallIdx_down k)),
    ?_, ?_⟩
  · intro k₁ k₂ a
    have hle : (AsSmall.down.obj k₂).unop ≤ (AsSmall.down.obj k₁).unop :=
      leOfHom (AsSmall.down.map a).unop
    have hk₁ : natAsSmallIdx.{v} (AsSmall.down.obj k₁).unop = k₁ := natAsSmallIdx_down k₁
    have hk₂ : natAsSmallIdx.{v} (AsSmall.down.obj k₂).unop = k₂ := natAsSmallIdx_down k₂
    have ha_eq : eqToHom hk₁ ≫ a = AsSmall.up.map (homOfLE hle).op ≫ eqToHom hk₂ :=
      ULift.ext (Subsingleton.elim _ _)
    rw [Category.assoc, ← eqToHom_map F hk₁, ← Functor.map_comp, ha_eq, Functor.map_comp,
      eqToHom_map F hk₂, ← Category.assoc]
    exact congrArg (· ≫ eqToHom (congrArg F.obj hk₂)) (hr_compat hle)
  · dsimp only
    rw [hr_n₀]
    dsimp only [natAsSmallBond]
    rw [Functor.map_comp]
    exact congrArg (F.map (AsSmall.up.map (homOfLE (hm_step 0)).op) ≫ ·) (eqToHom_map F hi_eq).symm

/-- Mardešić–Segal Sequential Equivalence: an inverse sequence `F : ℕᵒᵖ ⥤ C` in a `Category.{0}`
is uniformly movable if and only if it is movable. -/
theorem isUniformlyMovableSystem_natOp_iff {C : Type u} [Category.{0} C] (F : ℕᵒᵖ ⥤ C) :
    IsUniformlyMovableSystem F ↔ IsMovableSystem F := by
  refine ⟨IsUniformlyMovableSystem.isMovableSystem, fun hF ↦ ?_⟩
  have hMovSmall : IsMovableSystem (AsSmall.down ⋙ F) := by
    intro i
    obtain ⟨m, u, hu⟩ := hF (AsSmall.down.obj i)
    refine ⟨AsSmall.up.obj m, AsSmall.up.map u, fun k v ↦ ?_⟩
    obtain ⟨r, hr⟩ := hu (AsSmall.down.obj k) (AsSmall.down.map v)
    exact ⟨r, hr⟩
  have hUnifSmall : IsUniformlyMovableSystem (AsSmall.down ⋙ F) :=
    (isUniformlyMovableSystem_asSmallNatOp_iff (AsSmall.down ⋙ F)).mpr hMovSmall
  rw [isUniformlyMovableSystem_iff_cone] at hUnifSmall ⊢
  intro i
  obtain ⟨m, u, c, hc, hci⟩ := hUnifSmall (AsSmall.up.obj i)
  exact ⟨AsSmall.down.obj m, AsSmall.down.map u, fun k ↦ c (AsSmall.up.obj k),
    fun k₁ k₂ a ↦ hc (AsSmall.up.map a), hci⟩

end Sequential

/-! ### Waterhouse's counterexample over uncountable sets -/

section Waterhouse

/-- Waterhouse's inverse system `waterhouseSystem Ω : (Finset Ω)ᵒᵖ ⥤ Type v`, assigning to each
finite subset `A : Finset Ω` the set of injective maps `A → ULift.{v} ℕ` and to each inclusion
`A ⊆ B` the restriction map. -/
@[expose]
def waterhouseSystem (Ω : Type v) : (Finset Ω)ᵒᵖ ⥤ Type v where
  obj A := { s : A.unop → ULift.{v} ℕ // Function.Injective s }
  map {A B} f := TypeCat.ofHom fun s ↦
    ⟨fun x ↦ s.1 ⟨x.1, leOfHom f.unop x.2⟩, fun x y hxy ↦
      Subtype.ext (Subtype.mk.inj (s.2 hxy))⟩

/-- Stage description of `waterhouseSystem`. -/
theorem waterhouseSystem_obj (Ω : Type v) (A : (Finset Ω)ᵒᵖ) :
    (waterhouseSystem Ω).obj A = { s : A.unop → ULift.{v} ℕ // Function.Injective s } :=
  rfl

/-- Action of transition morphisms in `waterhouseSystem` by restriction. -/
@[simp]
theorem waterhouseSystem_map_apply (Ω : Type v) {A B : (Finset Ω)ᵒᵖ} (f : A ⟶ B)
    (s : (waterhouseSystem Ω).obj A) (x : B.unop) :
    ((waterhouseSystem Ω).map f s).1 x = s.1 ⟨x.1, leOfHom f.unop x.2⟩ :=
  rfl

private theorem waterhouseSystem_nonempty (Ω : Type v) (A : Finset Ω) :
    Nonempty ((waterhouseSystem Ω).obj (op A)) := by
  let e : A ≃ Fin A.card := A.equivFin
  refine ⟨⟨fun x ↦ ULift.up (e x).val, fun x y hxy ↦ e.injective (Fin.ext ?_)⟩⟩
  exact congrArg ULift.down hxy

private theorem waterhouseSystem_map_surjective (Ω : Type v) {A B : Finset Ω} (hAB : A ≤ B) :
    Function.Surjective ((waterhouseSystem Ω).map (homOfLE hAB).op) := by
  classical
  intro s
  let M : Finset ℕ := Finset.univ.image (fun x : A ↦ (s.1 x).down)
  let N : ℕ := M.sup id + 1
  have hltN : ∀ x : A, (s.1 x).down < N := by
    intro x
    have hmem : (s.1 x).down ∈ M := Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
    have hle : (s.1 x).down ≤ M.sup id := Finset.le_sup (f := id) hmem
    omega
  let e : (B \ A : Finset Ω) ≃ Fin (B \ A).card := (B \ A).equivFin
  let s' : B → ULift.{v} ℕ := fun x ↦
    if hx : x.1 ∈ A then s.1 ⟨x.1, hx⟩
    else ULift.up (N + (e ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).val)
  have hs'_inj : Function.Injective s' := by
    intro x y hxy
    by_cases hx : x.1 ∈ A <;> by_cases hy : y.1 ∈ A
    · have hxy' : s.1 ⟨x.1, hx⟩ = s.1 ⟨y.1, hy⟩ := by
        simpa [s', hx, hy] using hxy
      exact Subtype.ext (Subtype.mk.inj (s.2 hxy'))
    · have hxy' : s.1 ⟨x.1, hx⟩ = ULift.up (N + (e ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩).val) := by
        simpa [s', hx, hy] using hxy
      have hval : (s.1 ⟨x.1, hx⟩).down = N + (e ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩).val :=
        congrArg ULift.down hxy'
      have hlt := hltN ⟨x.1, hx⟩
      omega
    · have hxy' : ULift.up (N + (e ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).val) = s.1 ⟨y.1, hy⟩ := by
        simpa [s', hx, hy] using hxy
      have hval : N + (e ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).val = (s.1 ⟨y.1, hy⟩).down :=
        congrArg ULift.down hxy'
      have hlt := hltN ⟨y.1, hy⟩
      omega
    · have hxy' : ULift.up.{v} (N + (e ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).val) =
          ULift.up.{v} (N + (e ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩).val) := by
        simpa [s', hx, hy] using hxy
      have hd : N + (e ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).val =
          N + (e ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩).val :=
        congrArg ULift.down hxy'
      have hval : (e ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).val =
          (e ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩).val := by
        omega
      have heq := e.injective (Fin.ext hval)
      exact Subtype.ext (Subtype.mk.inj heq)
  refine ⟨⟨s', hs'_inj⟩, Subtype.ext (funext fun x ↦ ?_)⟩
  change s' ⟨x.1, hAB x.2⟩ = s.1 x
  simp [s']

/-- Waterhouse's inverse system `waterhouseSystem Ω` is movable for every type `Ω : Type v`. -/
theorem isMovableSystem_waterhouseSystem (Ω : Type v) :
    IsMovableSystem (waterhouseSystem Ω) := by
  rw [isMovableSystem_op_iff]
  intro A
  refine ⟨A, le_rfl, fun B hAB ↦ ?_⟩
  let r : (waterhouseSystem Ω).obj (op A) ⟶ (waterhouseSystem Ω).obj (op B) :=
    TypeCat.ofHom fun s ↦ Classical.choose (waterhouseSystem_map_surjective Ω hAB s)
  refine ⟨r, ?_⟩
  apply ConcreteCategory.hom_ext
  intro s
  have hspec : (waterhouseSystem Ω).map (homOfLE hAB).op (r s) = s :=
    Classical.choose_spec (waterhouseSystem_map_surjective Ω hAB s)
  simpa [r] using hspec

/-- Whenever `Ω : Type v` is not countable, Waterhouse's inverse system `waterhouseSystem Ω` fails
to be uniformly movable. -/
theorem not_isUniformlyMovableSystem_waterhouseSystem {Ω : Type v} (hΩ : ¬ Countable Ω) :
    ¬ IsUniformlyMovableSystem (waterhouseSystem Ω) := by
  classical
  intro hum
  rw [isUniformlyMovableSystem_op_iff] at hum
  obtain ⟨M, _, c, hc, _⟩ := hum ∅
  obtain ⟨t₀⟩ := waterhouseSystem_nonempty Ω M
  let g : Ω → ℕ := fun ω ↦ ((c {ω} t₀).1 ⟨ω, Finset.mem_singleton_self ω⟩).down
  have hg_inj : Function.Injective g := by
    intro ω₁ ω₂ hg
    let B : Finset Ω := {ω₁} ∪ {ω₂}
    have h₁ : ({ω₁} : Finset Ω) ≤ B := Finset.subset_union_left
    have h₂ : ({ω₂} : Finset Ω) ≤ B := Finset.subset_union_right
    have hc₁ : (c B ≫ (waterhouseSystem Ω).map (homOfLE h₁).op) t₀ = c {ω₁} t₀ :=
      congrArg (fun f ↦ f t₀) (hc h₁)
    have hc₂ : (c B ≫ (waterhouseSystem Ω).map (homOfLE h₂).op) t₀ = c {ω₂} t₀ :=
      congrArg (fun f ↦ f t₀) (hc h₂)
    have hv₁ : (c B t₀).1 ⟨ω₁, h₁ (Finset.mem_singleton_self ω₁)⟩ =
        (c {ω₁} t₀).1 ⟨ω₁, Finset.mem_singleton_self ω₁⟩ :=
      congrArg (fun u ↦ u.1 ⟨ω₁, Finset.mem_singleton_self ω₁⟩) hc₁
    have hv₂ : (c B t₀).1 ⟨ω₂, h₂ (Finset.mem_singleton_self ω₂)⟩ =
        (c {ω₂} t₀).1 ⟨ω₂, Finset.mem_singleton_self ω₂⟩ :=
      congrArg (fun u ↦ u.1 ⟨ω₂, Finset.mem_singleton_self ω₂⟩) hc₂
    have heq : (c B t₀).1 ⟨ω₁, h₁ (Finset.mem_singleton_self ω₁)⟩ =
        (c B t₀).1 ⟨ω₂, h₂ (Finset.mem_singleton_self ω₂)⟩ := by
      apply ULift.down_injective
      rw [hv₁, hv₂]
      exact hg
    exact Subtype.mk.inj ((c B t₀).2 heq)
  exact hΩ (Function.Injective.countable hg_inj)

private theorem not_countable_ulift_nat_to_bool : ¬ Countable (ULift.{v} (ℕ → Bool)) := by
  classical
  intro hc
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (ULift.{v} (ℕ → Bool))
  let d : ℕ → Bool := fun n ↦
    ! (if h : ∃ x : ULift.{v} (ℕ → Bool), f x = n then (Classical.choose h).down n else false)
  let x₀ : ULift.{v} (ℕ → Bool) := ULift.up d
  have hex : ∃ x : ULift.{v} (ℕ → Bool), f x = f x₀ := ⟨x₀, rfl⟩
  have hch : Classical.choose hex = x₀ := hf (Classical.choose_spec hex)
  have hbit : d (f x₀) = ! x₀.down (f x₀) := by
    conv_lhs => dsimp only [d]
    simp only [hex, ↓reduceDIte, hch]
  cases hval : d (f x₀) <;> simp [x₀, hval] at hbit

/-- In `Type v`, there exists a small cofiltered category `J : Type v` and an inverse system
`F : J ⥤ Type v` that is movable but not uniformly movable. -/
theorem exists_isMovableSystem_not_isUniformlyMovableSystem :
    ∃ (J : Type v) (_ : SmallCategory J) (_ : IsCofiltered J) (F : J ⥤ Type v),
      IsMovableSystem F ∧ ¬ IsUniformlyMovableSystem F :=
  ⟨(Finset (ULift.{v} (ℕ → Bool)))ᵒᵖ, inferInstance, inferInstance,
    waterhouseSystem (ULift.{v} (ℕ → Bool)),
    isMovableSystem_waterhouseSystem _,
    not_isUniformlyMovableSystem_waterhouseSystem not_countable_ulift_nat_to_bool⟩

end Waterhouse

end PaperLib.CategoryTheory.Pro
