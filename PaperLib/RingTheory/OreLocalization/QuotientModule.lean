/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.OreLocalization.GabrielTopology

import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Gabriel Modules and Rings of Quotients

This file constructs the direct limit $M_{\mathscr{L}} = \varinjlim_{I \in \mathscr{L}}
\mathrm{Hom}_R(I, M)$ and the module of quotients $Q_\kappa(M) = (M / \kappa(M))_{\mathscr{L}}$
associated with a Gabriel topology $\mathscr{L}$ on a ring $R$. It establishes the ring structure
on $R_{\mathscr{L}}$ and $Q_\kappa(R)$, the corresponding module and scalar-tower structures on
$M_{\mathscr{L}}$ and $Q_\kappa(M)$, functoriality, the $\kappa$-closedness of $Q_\kappa(M)$,
Goldman's characterization of $\kappa$-closed modules, and the canonical $R$-linear isomorphism
$Q_S(M) \simeq_R S^{-1} M$ for any left Ore set $S \subseteq R$. All results are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `TorsionTheory.FilterPair`, `TorsionTheory.FilterQuotient`: pairs `(I, f)` with `I ∈ 𝓛` and
  `f : I →ₗ[R] M`, and their direct limit $M_{\mathscr{L}}$.
- `TorsionTheory.toFilterQuotientRingHom`, `TorsionTheory.toFilterQuotient`,
  `TorsionTheory.FilterQuotient.map`: canonical homomorphisms $\varphi_R : R \to R_{\mathscr{L}}$
  and $\varphi_M : M \to M_{\mathscr{L}}$, and functoriality of $M_{\mathscr{L}}$.
- `TorsionTheory.QuotientModule`, `TorsionTheory.toQuotientModule`,
  `TorsionTheory.toQuotientModuleRingHom`, `TorsionTheory.QuotientModule.map`: the module of
  quotients $Q_\kappa(M)$, the ring of quotients $Q_\kappa(R)$, their module and scalar-tower
  structures, and functoriality.
- `TorsionTheory.QuotientModule.equivOfIsTorsionFree`,
  `TorsionTheory.equivQuotientModuleOfIsKappaClosed`, `TorsionTheory.oreQuotientEquiv`:
  canonical $R$-linear isomorphisms $Q_\kappa(M) \simeq_R M_{\mathscr{L}}$ for torsion-free $M$,
  $M \simeq_R Q_\kappa(M)$ for $\kappa$-closed $M$, and $Q_S(M) \simeq_R S^{-1} M$ for a left
  Ore set $S \subseteq R$.

## Main results

- `TorsionTheory.ker_toFilterQuotient`, `TorsionTheory.isTorsion_coker_toFilterQuotient`,
  `TorsionTheory.isKappaClosed_filterQuotient_of_isTorsionFree`: kernel, torsion cokernel, and
  $\kappa$-closedness of $M_{\mathscr{L}}$ when $M$ is $\mathscr{L}$-torsion-free.
- `TorsionTheory.ker_toQuotientModule`, `TorsionTheory.isTorsion_coker_toQuotientModule`,
  `TorsionTheory.isKappaClosed_quotientModule`: kernel, torsion cokernel, and $\kappa$-closedness
  of $Q_\kappa(M)$.
- `TorsionTheory.bijective_of_isKappaClosed_of_isTorsion_coker`,
  `TorsionTheory.bijective_toQuotientModule_iff`: Goldman's characterization of $\kappa$-closed
  modules.
- `TorsionTheory.oreQuotientEquiv_toQuotientModule`: compatibility of $Q_S(M) \simeq_R S^{-1} M$
  with the canonical localization maps.

## References

- O. Goldman, *Rings and modules of quotients*, J. Algebra 13 (1969), 10–47,
  doi:10.1016/0021-8693(69)90004-0 (Section 3, Proposition 3.4).
- B. Stenström, *Rings of Quotients*, Grundlehren der mathematischen Wissenschaften 217,
  Springer-Verlag, Berlin–Heidelberg–New York (1975), ISBN 978-3-642-66068-9,
  doi:10.1007/978-3-642-66066-5, MR0389953 (Chapter IX).

## Tags

Gabriel topology, ring of quotients, module of quotients, torsion theory, Ore localization
-/

universe u v w

public section

namespace TorsionTheory

/-! ### Direct limit `M_𝓛 = colim_{I ∈ 𝓛} Hom_R(I, M)` -/

section FilterQuotientDef

variable {R : Type u} [Ring R]

/-- A pair `(I, f)` consisting of a left ideal `I` in a Gabriel topology `𝓛` and an `R`-linear
map `f : I →ₗ[R] M`. -/
structure FilterPair (𝓛 : GabrielTopology R) (M : Type v) [AddCommGroup M] [Module R M] where
  /-- The domain left ideal in `𝓛`. -/
  ideal : Ideal R
  /-- Proof that the domain left ideal belongs to `𝓛`. -/
  mem : ideal ∈ 𝓛
  /-- The `R`-linear map from `ideal` into `M`. -/
  hom : ideal →ₗ[R] M

section FilterPairRel

variable {𝓛 : GabrielTopology R} {M : Type v} [AddCommGroup M] [Module R M]

/-- Two pairs `(I, f)` and `(J, g)` in `FilterPair 𝓛 M` are equivalent if `f` and `g` agree on
some left ideal `K ∈ 𝓛` contained in `I ⊓ J`. -/
def FilterPair.Rel (p q : FilterPair 𝓛 M) : Prop :=
  ∃ J ∈ 𝓛, ∃ hJ : J ≤ p.ideal ⊓ q.ideal,
    ∀ x (hx : x ∈ J), p.hom ⟨x, (hJ hx).1⟩ = q.hom ⟨x, (hJ hx).2⟩

/-- Definitional unfolding of `FilterPair.Rel`. -/
theorem FilterPair.rel_def (p q : FilterPair 𝓛 M) :
    FilterPair.Rel p q ↔ ∃ J ∈ 𝓛, ∃ hJ : J ≤ p.ideal ⊓ q.ideal,
      ∀ x (hx : x ∈ J), p.hom ⟨x, (hJ hx).1⟩ = q.hom ⟨x, (hJ hx).2⟩ := Iff.rfl

private lemma filterPair_rel_refl (p : FilterPair 𝓛 M) : FilterPair.Rel p p :=
  ⟨p.ideal, p.mem, le_inf le_rfl le_rfl, fun _ _ ↦ rfl⟩

private lemma filterPair_rel_symm {p q : FilterPair 𝓛 M} (h : FilterPair.Rel p q) :
    FilterPair.Rel q p := by
  rcases h with ⟨J, hJ, hle, heq⟩
  exact ⟨J, hJ, le_inf (hle.trans inf_le_right) (hle.trans inf_le_left),
    fun x hx ↦ (heq x hx).symm⟩

private lemma filterPair_rel_trans {p q r : FilterPair 𝓛 M}
    (hpq : FilterPair.Rel p q) (hqr : FilterPair.Rel q r) : FilterPair.Rel p r := by
  rcases hpq with ⟨J₁, hJ₁, hle₁, heq₁⟩
  rcases hqr with ⟨J₂, hJ₂, hle₂, heq₂⟩
  refine ⟨J₁ ⊓ J₂, 𝓛.inf_mem hJ₁ hJ₂,
    le_inf (inf_le_left.trans (hle₁.trans inf_le_left))
      (inf_le_right.trans (hle₂.trans inf_le_right)), fun x hx ↦ ?_⟩
  exact (heq₁ x hx.1).trans (heq₂ x hx.2)

end FilterPairRel

/-- The equivalence relation on `FilterPair 𝓛 M` defining the direct limit `FilterQuotient 𝓛 M`. -/
def FilterPair.setoid (𝓛 : GabrielTopology R) (M : Type v) [AddCommGroup M] [Module R M] :
    Setoid (FilterPair 𝓛 M) where
  r := FilterPair.Rel
  iseqv := ⟨filterPair_rel_refl, filterPair_rel_symm, filterPair_rel_trans⟩

/-- The direct limit `M_𝓛 = colim_{I ∈ 𝓛} Hom_R(I, M)` of linear maps from left ideals in a
Gabriel topology `𝓛` into a left `R`-module `M`. -/
def FilterQuotient (𝓛 : GabrielTopology R) (M : Type v) [AddCommGroup M] [Module R M] :
    Type max u v :=
  Quotient (FilterPair.setoid 𝓛 M)

section FilterQuotientOps

variable {𝓛 : GabrielTopology R} {M : Type v} [AddCommGroup M] [Module R M]

/-- The equivalence class `[I, f]` in `FilterQuotient 𝓛 M` represented by `f : I →ₗ[R] M` with
`I ∈ 𝓛`. -/
def FilterQuotient.mk (I : Ideal R) (hI : I ∈ 𝓛) (f : I →ₗ[R] M) : FilterQuotient 𝓛 M :=
  Quotient.mk (FilterPair.setoid 𝓛 M) ⟨I, hI, f⟩

/-- Induction principle for `FilterQuotient 𝓛 M`. -/
@[elab_as_elim]
theorem FilterQuotient.induction_on {P : FilterQuotient 𝓛 M → Prop}
    (ξ : FilterQuotient 𝓛 M) (h : ∀ (I : Ideal R) (hI : I ∈ 𝓛) (f : I →ₗ[R] M),
      P (FilterQuotient.mk I hI f)) : P ξ :=
  Quotient.inductionOn ξ fun p ↦ h p.ideal p.mem p.hom

/-- Equality criterion in `FilterQuotient 𝓛 M`: two classes `[I, f]` and `[J, g]` coincide iff
`f` and `g` agree on some left ideal `K ∈ 𝓛` with `K ≤ I ⊓ J`. -/
theorem FilterQuotient.mk_eq_mk_iff {I J : Ideal R} {hI : I ∈ 𝓛} {hJ : J ∈ 𝓛}
    {f : I →ₗ[R] M} {g : J →ₗ[R] M} :
    FilterQuotient.mk I hI f = FilterQuotient.mk J hJ g ↔
      ∃ K ∈ 𝓛, ∃ hK : K ≤ I ⊓ J, ∀ x (hx : x ∈ K), f ⟨x, (hK hx).1⟩ = g ⟨x, (hK hx).2⟩ :=
  Quotient.eq (r := FilterPair.setoid 𝓛 M)

private def pairAdd (p q : FilterPair 𝓛 M) : FilterPair 𝓛 M where
  ideal := p.ideal ⊓ q.ideal
  mem := 𝓛.inf_mem p.mem q.mem
  hom := p.hom.comp (Submodule.inclusion inf_le_left) +
    q.hom.comp (Submodule.inclusion inf_le_right)

private lemma pairAdd_rel {p₁ p₂ q₁ q₂ : FilterPair 𝓛 M}
    (hp : FilterPair.Rel p₁ p₂) (hq : FilterPair.Rel q₁ q₂) :
    FilterPair.Rel (pairAdd p₁ q₁) (pairAdd p₂ q₂) := by
  rcases hp with ⟨J₁, hJ₁, hle₁, heq₁⟩
  rcases hq with ⟨J₂, hJ₂, hle₂, heq₂⟩
  refine ⟨J₁ ⊓ J₂, 𝓛.inf_mem hJ₁ hJ₂,
    le_inf (le_inf (inf_le_left.trans (hle₁.trans inf_le_left))
      (inf_le_right.trans (hle₂.trans inf_le_left)))
      (le_inf (inf_le_left.trans (hle₁.trans inf_le_right))
        (inf_le_right.trans (hle₂.trans inf_le_right))), fun x hx ↦ ?_⟩
  change p₁.hom ⟨x, _⟩ + q₁.hom ⟨x, _⟩ = p₂.hom ⟨x, _⟩ + q₂.hom ⟨x, _⟩
  rw [heq₁ x hx.1, heq₂ x hx.2]

private def pairNeg (p : FilterPair 𝓛 M) : FilterPair 𝓛 M where
  ideal := p.ideal
  mem := p.mem
  hom := -p.hom

private lemma pairNeg_rel {p q : FilterPair 𝓛 M} (hp : FilterPair.Rel p q) :
    FilterPair.Rel (pairNeg p) (pairNeg q) := by
  rcases hp with ⟨J, hJ, hle, heq⟩
  exact ⟨J, hJ, hle, fun x hx ↦ congr_arg Neg.neg (heq x hx)⟩

/-- Addition on `FilterQuotient 𝓛 M`. -/
def FilterQuotient.add (a b : FilterQuotient 𝓛 M) : FilterQuotient 𝓛 M :=
  Quotient.lift₂ (fun p q ↦ Quotient.mk (FilterPair.setoid 𝓛 M) (pairAdd p q))
    (fun _ _ _ _ hp hq ↦ Quotient.sound (pairAdd_rel hp hq)) a b

/-- Negation on `FilterQuotient 𝓛 M`. -/
def FilterQuotient.neg (a : FilterQuotient 𝓛 M) : FilterQuotient 𝓛 M :=
  Quotient.lift (fun p ↦ Quotient.mk (FilterPair.setoid 𝓛 M) (pairNeg p))
    (fun _ _ hp ↦ Quotient.sound (pairNeg_rel hp)) a

/-- Additive commutative group structure on `FilterQuotient 𝓛 M`. -/
instance instAddCommGroupFilterQuotient : AddCommGroup (FilterQuotient 𝓛 M) where
  zero := FilterQuotient.mk ⊤ 𝓛.top_mem 0
  add := FilterQuotient.add
  neg := FilterQuotient.neg
  nsmul := @nsmulRec _ ⟨FilterQuotient.mk ⊤ 𝓛.top_mem 0⟩ ⟨FilterQuotient.add⟩
  zsmul := @zsmulRec _ ⟨FilterQuotient.mk ⊤ 𝓛.top_mem 0⟩ ⟨FilterQuotient.add⟩
    ⟨FilterQuotient.neg⟩ (@nsmulRec _ ⟨FilterQuotient.mk ⊤ 𝓛.top_mem 0⟩ ⟨FilterQuotient.add⟩)
  add_assoc a b c := by
    induction a using FilterQuotient.induction_on with | h I hI f =>
    induction b using FilterQuotient.induction_on with | h J hJ g =>
    induction c using FilterQuotient.induction_on with | h K hK h =>
    refine FilterQuotient.mk_eq_mk_iff.mpr ⟨(I ⊓ J) ⊓ K, 𝓛.inf_mem (𝓛.inf_mem hI hJ) hK,
      le_inf le_rfl (le_inf (inf_le_left.trans inf_le_left)
        (le_inf (inf_le_left.trans inf_le_right) inf_le_right)), fun x hx ↦ ?_⟩
    exact add_assoc (f ⟨x, hx.1.1⟩) (g ⟨x, hx.1.2⟩) (h ⟨x, hx.2⟩)
  zero_add a := by
    induction a using FilterQuotient.induction_on with | h I hI f =>
    refine FilterQuotient.mk_eq_mk_iff.mpr ⟨I, hI, le_inf (le_inf le_top le_rfl) le_rfl,
      fun x hx ↦ ?_⟩
    exact zero_add (f ⟨x, hx⟩)
  add_zero a := by
    induction a using FilterQuotient.induction_on with | h I hI f =>
    refine FilterQuotient.mk_eq_mk_iff.mpr ⟨I, hI, le_inf (le_inf le_rfl le_top) le_rfl,
      fun x hx ↦ ?_⟩
    exact add_zero (f ⟨x, hx⟩)
  add_comm a b := by
    induction a using FilterQuotient.induction_on with | h I hI f =>
    induction b using FilterQuotient.induction_on with | h J hJ g =>
    refine FilterQuotient.mk_eq_mk_iff.mpr ⟨I ⊓ J, 𝓛.inf_mem hI hJ,
      le_inf le_rfl (le_inf inf_le_right inf_le_left), fun x hx ↦ ?_⟩
    exact add_comm (f ⟨x, hx.1⟩) (g ⟨x, hx.2⟩)
  neg_add_cancel a := by
    induction a using FilterQuotient.induction_on with | h I hI f =>
    refine FilterQuotient.mk_eq_mk_iff.mpr ⟨I, hI, le_inf (le_inf le_rfl le_rfl) le_top,
      fun x hx ↦ ?_⟩
    exact neg_add_cancel (f ⟨x, hx⟩)

/-- The zero element of `FilterQuotient 𝓛 M` is represented by `(⊤, 0)`. -/
theorem FilterQuotient.zero_def :
    (0 : FilterQuotient 𝓛 M) = FilterQuotient.mk ⊤ 𝓛.top_mem 0 := rfl

/-- Any zero linear map on an ideal `I ∈ 𝓛` represents `0` in `FilterQuotient 𝓛 M`. -/
@[simp]
theorem FilterQuotient.mk_zero (I : Ideal R) (hI : I ∈ 𝓛) :
    FilterQuotient.mk I hI (0 : I →ₗ[R] M) = 0 :=
  FilterQuotient.mk_eq_mk_iff.mpr ⟨I, hI, le_inf le_rfl le_top, fun _ _ ↦ rfl⟩

/-- Addition of classes in `FilterQuotient 𝓛 M` is given by pointwise addition on `I ⊓ J`. -/
@[simp]
theorem FilterQuotient.mk_add_mk {I J : Ideal R} (hI : I ∈ 𝓛) (hJ : J ∈ 𝓛)
    (f : I →ₗ[R] M) (g : J →ₗ[R] M) :
    FilterQuotient.mk I hI f + FilterQuotient.mk J hJ g =
      FilterQuotient.mk (I ⊓ J) (𝓛.inf_mem hI hJ)
        (f.comp (Submodule.inclusion inf_le_left) +
          g.comp (Submodule.inclusion inf_le_right)) := by rfl

/-- Negation of a class in `FilterQuotient 𝓛 M` negates its representing linear map. -/
@[simp]
theorem FilterQuotient.neg_mk {I : Ideal R} (hI : I ∈ 𝓛) (f : I →ₗ[R] M) :
    -FilterQuotient.mk I hI f = FilterQuotient.mk I hI (-f) := by rfl

private def preimageIdeal {I J : Ideal R} (f : I →ₗ[R] R) : Ideal R :=
  (J.comap f).map I.subtype

private lemma mem_preimageIdeal_iff {I J : Ideal R} {f : I →ₗ[R] R} {x : R} :
    x ∈ preimageIdeal (J := J) f ↔ ∃ hx : x ∈ I, f ⟨x, hx⟩ ∈ J := by
  constructor
  · rintro ⟨⟨y, hy⟩, hyJ, rfl⟩; exact ⟨hy, hyJ⟩
  · rintro ⟨hx, hfx⟩; exact ⟨⟨x, hx⟩, hfx, rfl⟩

private def pairSmul (p : FilterPair 𝓛 R) (q : FilterPair 𝓛 M) : FilterPair 𝓛 M where
  ideal := preimageIdeal (J := q.ideal) p.hom
  mem := 𝓛.preimage_mem p.mem q.mem p.hom
  hom :=
    { toFun := fun x ↦
        have hx := mem_preimageIdeal_iff.mp x.2
        q.hom ⟨p.hom ⟨x.1, hx.1⟩, hx.2⟩
      map_add' := fun x y ↦ by
        have hx := mem_preimageIdeal_iff.mp x.2
        have hy := mem_preimageIdeal_iff.mp y.2
        have hxy := mem_preimageIdeal_iff.mp (x + y).2
        have heq : (⟨p.hom ⟨(x + y).1, hxy.1⟩, hxy.2⟩ : q.ideal) =
            ⟨p.hom ⟨x.1, hx.1⟩, hx.2⟩ + ⟨p.hom ⟨y.1, hy.1⟩, hy.2⟩ := by
          apply Subtype.ext
          change p.hom (⟨x.1, hx.1⟩ + ⟨y.1, hy.1⟩) = p.hom ⟨x.1, hx.1⟩ + p.hom ⟨y.1, hy.1⟩
          exact map_add p.hom _ _
        simp only [heq, map_add]
      map_smul' := fun r x ↦ by
        have hx := mem_preimageIdeal_iff.mp x.2
        have hrx := mem_preimageIdeal_iff.mp (r • x).2
        have heq : (⟨p.hom ⟨(r • x).1, hrx.1⟩, hrx.2⟩ : q.ideal) =
            r • ⟨p.hom ⟨x.1, hx.1⟩, hx.2⟩ := by
          apply Subtype.ext
          change p.hom (r • ⟨x.1, hx.1⟩) = r • p.hom ⟨x.1, hx.1⟩
          exact map_smul p.hom _ _
        simp only [heq, map_smul, RingHom.id_apply] }

private lemma pairSmul_rel {p₁ p₂ : FilterPair 𝓛 R} {q₁ q₂ : FilterPair 𝓛 M}
    (hp : FilterPair.Rel p₁ p₂) (hq : FilterPair.Rel q₁ q₂) :
    FilterPair.Rel (pairSmul p₁ q₁) (pairSmul p₂ q₂) := by
  rcases hp with ⟨Kf, hKf, hle_f, heq_f⟩
  rcases hq with ⟨Kg, hKg, hle_g, heq_g⟩
  let f₁ : Kf →ₗ[R] R := p₁.hom.comp (Submodule.inclusion (hle_f.trans inf_le_left))
  let L : Ideal R := preimageIdeal (J := Kg) f₁
  have hL : L ∈ 𝓛 := 𝓛.preimage_mem hKf hKg f₁
  have hL_le : L ≤ (pairSmul p₁ q₁).ideal ⊓ (pairSmul p₂ q₂).ideal := by
    intro x hx
    rcases mem_preimageIdeal_iff.mp hx with ⟨hxK, hfx⟩
    have h1 : p₁.hom ⟨x, (hle_f hxK).1⟩ ∈ Kg := hfx
    have h2 : p₂.hom ⟨x, (hle_f hxK).2⟩ ∈ Kg := by rwa [← heq_f x hxK]
    exact ⟨mem_preimageIdeal_iff.mpr ⟨(hle_f hxK).1, (hle_g h1).1⟩,
      mem_preimageIdeal_iff.mpr ⟨(hle_f hxK).2, (hle_g h2).2⟩⟩
  refine ⟨L, hL, hL_le, fun x hx ↦ ?_⟩
  rcases mem_preimageIdeal_iff.mp hx with ⟨hxK, hfx⟩
  change q₁.hom ⟨p₁.hom ⟨x, _⟩, _⟩ = q₂.hom ⟨p₂.hom ⟨x, _⟩, _⟩
  calc q₁.hom ⟨p₁.hom ⟨x, (hle_f hxK).1⟩, (hle_g hfx).1⟩
      = q₂.hom ⟨p₁.hom ⟨x, (hle_f hxK).1⟩, (hle_g hfx).2⟩ := heq_g _ hfx
    _ = q₂.hom ⟨p₂.hom ⟨x, (hle_f hxK).2⟩, _⟩ := by
        congr 1; exact Subtype.ext (heq_f x hxK)

/-- Scalar action of `FilterQuotient 𝓛 R` on `FilterQuotient 𝓛 M` given by
`[I, f] • [J, g] = [f⁻¹(J), g ∘ f]`. -/
def FilterQuotient.smul (a : FilterQuotient 𝓛 R) (b : FilterQuotient 𝓛 M) :
    FilterQuotient 𝓛 M :=
  Quotient.lift₂ (fun p q ↦ Quotient.mk (FilterPair.setoid 𝓛 M) (pairSmul p q))
    (fun _ _ _ _ hp hq ↦ Quotient.sound (pairSmul_rel hp hq)) a b

private lemma fqSmul_one (a : FilterQuotient 𝓛 M) :
    FilterQuotient.smul (FilterQuotient.mk ⊤ 𝓛.top_mem (⊤ : Ideal R).subtype) a = a := by
  induction a using FilterQuotient.induction_on with | h J hJ g =>
  refine FilterQuotient.mk_eq_mk_iff.mpr ⟨J, hJ, le_inf ?_ le_rfl, fun x hx ↦ rfl⟩
  intro x hx; exact mem_preimageIdeal_iff.mpr ⟨trivial, hx⟩

private lemma fqSmul_right_one (a : FilterQuotient 𝓛 R) :
    FilterQuotient.smul a (FilterQuotient.mk ⊤ 𝓛.top_mem (⊤ : Ideal R).subtype) = a := by
  induction a using FilterQuotient.induction_on with | h I hI f =>
  refine FilterQuotient.mk_eq_mk_iff.mpr ⟨I, hI, le_inf ?_ le_rfl, fun x hx ↦ rfl⟩
  intro x hx; exact mem_preimageIdeal_iff.mpr ⟨hx, trivial⟩

private lemma fqSmul_assoc (a b : FilterQuotient 𝓛 R) (c : FilterQuotient 𝓛 M) :
    FilterQuotient.smul (FilterQuotient.smul a b) c =
      FilterQuotient.smul a (FilterQuotient.smul b c) := by
  induction a using FilterQuotient.induction_on with | h I hI f =>
  induction b using FilterQuotient.induction_on with | h J hJ g =>
  induction c using FilterQuotient.induction_on with | h K hK h =>
  let p : FilterPair 𝓛 R := ⟨I, hI, f⟩
  let q : FilterPair 𝓛 R := ⟨J, hJ, g⟩
  let r : FilterPair 𝓛 M := ⟨K, hK, h⟩
  have hle : (pairSmul (pairSmul p q) r).ideal ≤ (pairSmul p (pairSmul q r)).ideal := by
    intro x hx
    rcases mem_preimageIdeal_iff.mp hx with ⟨hx1, hx2⟩
    rcases mem_preimageIdeal_iff.mp hx1 with ⟨hxI, hfxJ⟩
    exact mem_preimageIdeal_iff.mpr ⟨hxI, mem_preimageIdeal_iff.mpr ⟨hfxJ, hx2⟩⟩
  exact FilterQuotient.mk_eq_mk_iff.mpr
    ⟨(pairSmul (pairSmul p q) r).ideal, (pairSmul (pairSmul p q) r).mem, le_inf le_rfl hle,
      fun _ _ ↦ rfl⟩

private lemma fqSmul_zero (a : FilterQuotient 𝓛 R) :
    FilterQuotient.smul a (0 : FilterQuotient 𝓛 M) = 0 := by
  induction a using FilterQuotient.induction_on with | h I hI f =>
  refine FilterQuotient.mk_eq_mk_iff.mpr ⟨I, hI, le_inf ?_ le_top, fun _ _ ↦ rfl⟩
  intro x hx; exact mem_preimageIdeal_iff.mpr ⟨hx, trivial⟩

private lemma fqZero_smul (a : FilterQuotient 𝓛 M) :
    FilterQuotient.smul (0 : FilterQuotient 𝓛 R) a = 0 := by
  induction a using FilterQuotient.induction_on with | h J hJ g =>
  refine FilterQuotient.mk_eq_mk_iff.mpr ⟨⊤, 𝓛.top_mem, le_inf ?_ le_rfl, fun _ _ ↦ ?_⟩
  · intro x _; exact mem_preimageIdeal_iff.mpr ⟨trivial, J.zero_mem⟩
  · exact map_zero g

private lemma fqSmul_add (a : FilterQuotient 𝓛 R) (b c : FilterQuotient 𝓛 M) :
    FilterQuotient.smul a (b + c) = FilterQuotient.smul a b + FilterQuotient.smul a c := by
  induction a using FilterQuotient.induction_on with | h I hI f =>
  induction b using FilterQuotient.induction_on with | h J₁ hJ₁ g₁ =>
  induction c using FilterQuotient.induction_on with | h J₂ hJ₂ g₂ =>
  let p : FilterPair 𝓛 R := ⟨I, hI, f⟩
  let q₁ : FilterPair 𝓛 M := ⟨J₁, hJ₁, g₁⟩
  let q₂ : FilterPair 𝓛 M := ⟨J₂, hJ₂, g₂⟩
  have hle : (pairSmul p (pairAdd q₁ q₂)).ideal ≤
      (pairSmul p q₁).ideal ⊓ (pairSmul p q₂).ideal := by
    intro x hx
    rcases mem_preimageIdeal_iff.mp hx with ⟨hxI, hfx⟩
    exact ⟨mem_preimageIdeal_iff.mpr ⟨hxI, hfx.1⟩, mem_preimageIdeal_iff.mpr ⟨hxI, hfx.2⟩⟩
  exact FilterQuotient.mk_eq_mk_iff.mpr
    ⟨(pairSmul p (pairAdd q₁ q₂)).ideal, (pairSmul p (pairAdd q₁ q₂)).mem, le_inf le_rfl hle,
      fun _ _ ↦ rfl⟩

private lemma fqAdd_smul (a b : FilterQuotient 𝓛 R) (c : FilterQuotient 𝓛 M) :
    FilterQuotient.smul (a + b) c = FilterQuotient.smul a c + FilterQuotient.smul b c := by
  induction a using FilterQuotient.induction_on with | h I₁ hI₁ f₁ =>
  induction b using FilterQuotient.induction_on with | h I₂ hI₂ f₂ =>
  induction c using FilterQuotient.induction_on with | h J hJ g =>
  let p₁ : FilterPair 𝓛 R := ⟨I₁, hI₁, f₁⟩
  let p₂ : FilterPair 𝓛 R := ⟨I₂, hI₂, f₂⟩
  let q : FilterPair 𝓛 M := ⟨J, hJ, g⟩
  let K : Ideal R := (pairSmul p₁ q).ideal ⊓ (pairSmul p₂ q).ideal
  have hK : K ∈ 𝓛 := 𝓛.inf_mem (pairSmul p₁ q).mem (pairSmul p₂ q).mem
  have hle : K ≤ (pairSmul (pairAdd p₁ p₂) q).ideal := by
    intro x hx
    rcases mem_preimageIdeal_iff.mp hx.1 with ⟨hx₁, hfx₁⟩
    rcases mem_preimageIdeal_iff.mp hx.2 with ⟨hx₂, hfx₂⟩
    exact mem_preimageIdeal_iff.mpr ⟨⟨hx₁, hx₂⟩, J.add_mem hfx₁ hfx₂⟩
  refine FilterQuotient.mk_eq_mk_iff.mpr ⟨K, hK, le_inf hle le_rfl, fun x hx ↦ ?_⟩
  rcases mem_preimageIdeal_iff.mp hx.1 with ⟨hx₁, hfx₁⟩
  rcases mem_preimageIdeal_iff.mp hx.2 with ⟨hx₂, hfx₂⟩
  change g (⟨f₁ ⟨x, hx₁⟩, hfx₁⟩ + ⟨f₂ ⟨x, hx₂⟩, hfx₂⟩) =
    g ⟨f₁ ⟨x, hx₁⟩, hfx₁⟩ + g ⟨f₂ ⟨x, hx₂⟩, hfx₂⟩
  exact map_add g _ _

/-- Ring structure on `FilterQuotient 𝓛 R` with multiplication `[I, f] * [J, g] = [f⁻¹(J), g ∘ f]`
and identity `[⊤, subtype]`. -/
instance instRingFilterQuotient : Ring (FilterQuotient 𝓛 R) :=
  { instAddCommGroupFilterQuotient (𝓛 := 𝓛) (M := R) with
    one := FilterQuotient.mk ⊤ 𝓛.top_mem (⊤ : Ideal R).subtype
    mul := FilterQuotient.smul
    mul_assoc := by exact fqSmul_assoc
    one_mul := by exact fqSmul_one
    mul_one := by exact fqSmul_right_one
    zero_mul := by exact fqZero_smul
    mul_zero := by exact fqSmul_zero
    left_distrib := by exact fqSmul_add
    right_distrib := by exact fqAdd_smul }

/-- The multiplicative identity of `FilterQuotient 𝓛 R` is represented by `(⊤, ⊤.subtype)`. -/
theorem FilterQuotient.one_def :
    (1 : FilterQuotient 𝓛 R) = FilterQuotient.mk ⊤ 𝓛.top_mem (⊤ : Ideal R).subtype := rfl

/-- Left `FilterQuotient 𝓛 R`-module structure on `FilterQuotient 𝓛 M`. -/
instance instModuleFilterQuotient : Module (FilterQuotient 𝓛 R) (FilterQuotient 𝓛 M) where
  smul := FilterQuotient.smul
  one_smul := by exact fqSmul_one
  mul_smul := by exact fqSmul_assoc
  smul_zero := by exact fqSmul_zero
  smul_add := by exact fqSmul_add
  add_smul := by exact fqAdd_smul
  zero_smul := by exact fqZero_smul

private def rightMulLinearMap (r : R) : (⊤ : Ideal R) →ₗ[R] R where
  toFun x := x.1 * r
  map_add' x y := add_mul x.1 y.1 r
  map_smul' c x := by change (c * x.1) * r = c * (x.1 * r); rw [mul_assoc]

/-- The canonical ring homomorphism `φ_R : R →+* FilterQuotient 𝓛 R` sending `r` to
`[⊤, x ↦ x * r]`. -/
def toFilterQuotientRingHom (𝓛 : GabrielTopology R) : R →+* FilterQuotient 𝓛 R where
  toFun r := FilterQuotient.mk ⊤ 𝓛.top_mem (rightMulLinearMap r)
  map_one' := FilterQuotient.mk_eq_mk_iff.mpr
    ⟨⊤, 𝓛.top_mem, le_inf le_rfl le_rfl, fun x _ ↦ mul_one x⟩
  map_mul' a b := FilterQuotient.mk_eq_mk_iff.mpr
    ⟨⊤, 𝓛.top_mem, le_inf le_rfl (fun _ _ ↦ mem_preimageIdeal_iff.mpr ⟨trivial, trivial⟩),
      fun x _ ↦ (mul_assoc x a b).symm⟩
  map_zero' := FilterQuotient.mk_eq_mk_iff.mpr
    ⟨⊤, 𝓛.top_mem, le_inf le_rfl le_rfl, fun x _ ↦ mul_zero x⟩
  map_add' a b := FilterQuotient.mk_eq_mk_iff.mpr
    ⟨⊤, 𝓛.top_mem, le_inf le_rfl (le_inf le_rfl le_rfl), fun x _ ↦ mul_add x a b⟩

/-- Left `R`-module structure on `FilterQuotient 𝓛 M`, induced via `toFilterQuotientRingHom 𝓛`. -/
instance instModuleRFilterQuotient : Module R (FilterQuotient 𝓛 M) :=
  Module.compHom (FilterQuotient 𝓛 M) (toFilterQuotientRingHom 𝓛)

/-- Scalar-tower compatibility between `R`, `FilterQuotient 𝓛 R`, and `FilterQuotient 𝓛 M`. -/
instance instIsScalarTowerFilterQuotient :
    IsScalarTower R (FilterQuotient 𝓛 R) (FilterQuotient 𝓛 M) where
  smul_assoc r x y := by
    change (toFilterQuotientRingHom 𝓛 r * x) • y = (toFilterQuotientRingHom 𝓛 r) • (x • y)
    exact mul_smul (toFilterQuotientRingHom 𝓛 r) x y

private def smulTopLinearMap (m : M) : (⊤ : Ideal R) →ₗ[R] M where
  toFun x := x.1 • m
  map_add' x y := add_smul x.1 y.1 m
  map_smul' c x := by change (c * x.1) • m = c • (x.1 • m); rw [mul_smul]

end FilterQuotientOps

/-! ### Canonical homomorphism `φ_M : M → M_𝓛` and `κ`-closedness -/

/-- The canonical `R`-linear homomorphism `φ_M : M →ₗ[R] FilterQuotient 𝓛 M` sending `m` to
`[⊤, x ↦ x • m]`. -/
def toFilterQuotient (𝓛 : GabrielTopology R) (M : Type v) [AddCommGroup M] [Module R M] :
    M →ₗ[R] FilterQuotient 𝓛 M where
  toFun m := FilterQuotient.mk ⊤ 𝓛.top_mem (smulTopLinearMap m)
  map_add' m₁ m₂ := FilterQuotient.mk_eq_mk_iff.mpr
    ⟨⊤, 𝓛.top_mem, le_inf le_rfl (le_inf le_rfl le_rfl), fun x _ ↦ smul_add x m₁ m₂⟩
  map_smul' r m := FilterQuotient.mk_eq_mk_iff.mpr
    ⟨⊤, 𝓛.top_mem, le_inf le_rfl (fun _ _ ↦ mem_preimageIdeal_iff.mpr ⟨trivial, trivial⟩),
      fun x _ ↦ (mul_smul x r m).symm⟩

/-- On `R`, the ring homomorphism `toFilterQuotientRingHom` agrees pointwise with the linear map
`toFilterQuotient`. -/
theorem toFilterQuotientRingHom_eq_toFilterQuotient (𝓛 : GabrielTopology R) (r : R) :
    toFilterQuotientRingHom 𝓛 r = toFilterQuotient 𝓛 R r := by rfl

/-- The kernel of `toFilterQuotient 𝓛 M` is the `𝓛`-torsion submodule of `M`. -/
theorem ker_toFilterQuotient (𝓛 : GabrielTopology R) (M : Type v) [AddCommGroup M] [Module R M] :
    LinearMap.ker (toFilterQuotient 𝓛 M) = torsionSubmodule 𝓛.toLeftIdealFilter M := by
  ext m
  rw [LinearMap.mem_ker, mem_torsionSubmodule_iff]
  change FilterQuotient.mk ⊤ 𝓛.top_mem (smulTopLinearMap m) = FilterQuotient.mk ⊤ 𝓛.top_mem 0 ↔ _
  rw [FilterQuotient.mk_eq_mk_iff]
  refine ⟨fun ⟨K, hK, _, hKm⟩ ↦ ⟨K, hK, hKm⟩,
    fun ⟨K, hK, hKm⟩ ↦ ⟨K, hK, le_inf le_top le_top, hKm⟩⟩

/-- If `M` is `𝓛`-torsion-free, then `toFilterQuotient 𝓛 M` is injective. -/
theorem toFilterQuotient_injective_of_isTorsionFree {𝓛 : GabrielTopology R} {M : Type v}
    [AddCommGroup M] [Module R M] (hM : IsTorsionFree 𝓛.toLeftIdealFilter M) :
    Function.Injective (toFilterQuotient 𝓛 M) :=
  LinearMap.ker_eq_bot.mp (by rw [ker_toFilterQuotient, (isTorsionFree_def _ _).mp hM])

/-- For `[I, f] ∈ FilterQuotient 𝓛 M` and `a ∈ I`, scalar multiplication satisfies
`a • [I, f] = toFilterQuotient 𝓛 M (f a)`. -/
theorem smul_mk_eq_toFilterQuotient {𝓛 : GabrielTopology R} {M : Type v}
    [AddCommGroup M] [Module R M] {I : Ideal R} {hI : I ∈ 𝓛} {f : I →ₗ[R] M} {a : R}
    (ha : a ∈ I) :
    a • FilterQuotient.mk I hI f = toFilterQuotient 𝓛 M (f ⟨a, ha⟩) := by
  refine FilterQuotient.mk_eq_mk_iff.mpr ⟨⊤, 𝓛.top_mem, le_inf ?_ le_rfl, fun x _ ↦ ?_⟩
  · intro x _; exact mem_preimageIdeal_iff.mpr ⟨trivial, I.mul_mem_left x ha⟩
  · change f (x • ⟨a, ha⟩) = x • f ⟨a, ha⟩; exact map_smul f x ⟨a, ha⟩

/-- Every element `ξ ∈ FilterQuotient 𝓛 M` is multiplied into the range of `toFilterQuotient 𝓛 M`
by some ideal `I ∈ 𝓛`. -/
theorem exists_ideal_smul_mem_range_toFilterQuotient {𝓛 : GabrielTopology R} {M : Type v}
    [AddCommGroup M] [Module R M] (ξ : FilterQuotient 𝓛 M) :
    ∃ I ∈ 𝓛, ∀ a ∈ I, a • ξ ∈ LinearMap.range (toFilterQuotient 𝓛 M) := by
  induction ξ using FilterQuotient.induction_on with
  | h I hI f =>
    exact ⟨I, hI, fun a ha ↦ ⟨f ⟨a, ha⟩, (smul_mk_eq_toFilterQuotient ha).symm⟩⟩

/-- The cokernel of `toFilterQuotient 𝓛 M` is `𝓛`-torsion. -/
theorem isTorsion_coker_toFilterQuotient (𝓛 : GabrielTopology R) (M : Type v)
    [AddCommGroup M] [Module R M] :
    IsTorsion 𝓛.toLeftIdealFilter
      (FilterQuotient 𝓛 M ⧸ LinearMap.range (toFilterQuotient 𝓛 M)) := by
  rw [isTorsion_iff]
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ ξ =>
    rcases exists_ideal_smul_mem_range_toFilterQuotient ξ with ⟨I, hI, hIξ⟩
    exact ⟨I, hI, fun a ha ↦ by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact hIξ a ha⟩

section FilterQuotientClosed

variable {𝓛 : GabrielTopology R} {M : Type v} [AddCommGroup M] [Module R M]

/-- If `M` is `𝓛`-torsion-free, then `FilterQuotient 𝓛 M` is `𝓛`-torsion-free. -/
theorem isTorsionFree_filterQuotient_of_isTorsionFree
    (hM : IsTorsionFree 𝓛.toLeftIdealFilter M) :
    IsTorsionFree 𝓛.toLeftIdealFilter (FilterQuotient 𝓛 M) := by
  rw [isTorsionFree_iff]
  intro ξ ⟨J, hJ, hJξ⟩
  induction ξ using FilterQuotient.induction_on with
  | h I hI f =>
    refine FilterQuotient.mk_eq_mk_iff.mpr
      ⟨I ⊓ J, 𝓛.inf_mem hI hJ, le_inf inf_le_left le_top, fun a ha ↦ ?_⟩
    apply toFilterQuotient_injective_of_isTorsionFree hM
    change toFilterQuotient 𝓛 M (f ⟨a, ha.1⟩) = toFilterQuotient 𝓛 M 0
    rw [map_zero, ← smul_mk_eq_toFilterQuotient ha.1]
    exact hJξ a ha.2

/-- If `M` is `𝓛`-torsion-free, then `FilterQuotient 𝓛 M` is `κ`-injective. -/
theorem isKappaInjective_filterQuotient_of_isTorsionFree
    (hM : IsTorsionFree 𝓛.toLeftIdealFilter M) :
    IsKappaInjective 𝓛.toLeftIdealFilter (FilterQuotient 𝓛 M) := by
  rw [isKappaInjective_iff_ideal_extend]
  intro I hI φ
  have hinj : Function.Injective (toFilterQuotient 𝓛 M) :=
    toFilterQuotient_injective_of_isTorsionFree hM
  -- Step 1: Pull back `range (toFilterQuotient 𝓛 M)` along `φ` and show `K ∈ 𝓛` by idempotence.
  let K : Ideal R := ((LinearMap.range (toFilterQuotient 𝓛 M)).comap φ).map I.subtype
  have hK_le : K ≤ I := by rintro x ⟨y, _, rfl⟩; exact y.2
  have hK_mem_iff : ∀ {x : R}, x ∈ K ↔ ∃ hx : x ∈ I,
      φ ⟨x, hx⟩ ∈ LinearMap.range (toFilterQuotient 𝓛 M) := by
    intro x
    constructor
    · rintro ⟨⟨y, hy⟩, hyR, rfl⟩; exact ⟨hy, hyR⟩
    · rintro ⟨hx, hR⟩; exact ⟨⟨x, hx⟩, hR, rfl⟩
  have hK : K ∈ 𝓛 := by
    refine 𝓛.idempotent ⟨I, hI, fun a ha ↦ ?_⟩
    rcases exists_ideal_smul_mem_range_toFilterQuotient (φ ⟨a, ha⟩) with ⟨J, hJ, hJa⟩
    refine 𝓛.le_mem hJ fun r hr ↦ mem_leftResidual_iff.mpr ?_
    refine hK_mem_iff.mpr ⟨I.mul_mem_left r ha, ?_⟩
    have hmul : (⟨r * a, I.mul_mem_left r ha⟩ : I) = r • ⟨a, ha⟩ := rfl
    rw [hmul, map_smul]; exact hJa r hr
  -- Step 2: Lift `φ|_K` along the injective map `toFilterQuotient 𝓛 M` to `g : K →ₗ[R] M`.
  let gFun : K → M := fun x ↦ Classical.choose (hK_mem_iff.mp x.2).2
  have hgFun : ∀ x : K, toFilterQuotient 𝓛 M (gFun x) = φ ⟨x.1, hK_le x.2⟩ :=
    fun x ↦ Classical.choose_spec (hK_mem_iff.mp x.2).2
  let g : K →ₗ[R] M :=
    { toFun := gFun
      map_add' := fun x y ↦ hinj <| by
        rw [map_add, hgFun, hgFun, hgFun, ← map_add]; rfl
      map_smul' := fun r x ↦ hinj <| by
        rw [map_smul, hgFun, hgFun, ← map_smul]; rfl }
  -- Step 3: Verify that `r ↦ r • [K, g]` extends `φ` on `I` using torsion-freeness.
  let ξ : FilterQuotient 𝓛 M := FilterQuotient.mk K hK g
  refine ⟨LinearMap.toSpanSingleton R (FilterQuotient 𝓛 M) ξ, ?_⟩
  ext ⟨a, ha⟩
  change a • ξ = φ ⟨a, ha⟩
  rw [← sub_eq_zero]
  refine (isTorsionFree_iff.mp (isTorsionFree_filterQuotient_of_isTorsionFree hM)) _
    ⟨leftResidual K a, 𝓛.leftResidual_mem hK a, fun r hr ↦ ?_⟩
  have hra : r * a ∈ K := mem_leftResidual_iff.mp hr
  rw [smul_sub, ← mul_smul, smul_mk_eq_toFilterQuotient hra, sub_eq_zero]
  change toFilterQuotient 𝓛 M (gFun ⟨r * a, hra⟩) = r • φ ⟨a, ha⟩
  rw [hgFun, ← map_smul]; rfl

/-- If `M` is `𝓛`-torsion-free, then `FilterQuotient 𝓛 M` is `κ`-closed. -/
theorem isKappaClosed_filterQuotient_of_isTorsionFree
    (hM : IsTorsionFree 𝓛.toLeftIdealFilter M) :
    IsKappaClosed 𝓛.toLeftIdealFilter (FilterQuotient 𝓛 M) :=
  isKappaClosed_iff.mpr
    ⟨isKappaInjective_filterQuotient_of_isTorsionFree hM,
      isTorsionFree_filterQuotient_of_isTorsionFree hM⟩

/-! ### Functoriality of `M_𝓛` -/

section FilterQuotientMap

variable {N : Type w} [AddCommGroup N] [Module R N]

private def pairMap (f : M →ₗ[R] N) (p : FilterPair 𝓛 M) : FilterPair 𝓛 N where
  ideal := p.ideal
  mem := p.mem
  hom := f.comp p.hom

private lemma pairMap_rel (f : M →ₗ[R] N) {p q : FilterPair 𝓛 M} (h : FilterPair.Rel p q) :
    FilterPair.Rel (pairMap f p) (pairMap f q) := by
  rcases h with ⟨J, hJ, hle, heq⟩
  exact ⟨J, hJ, hle, fun x hx ↦ congr_arg f (heq x hx)⟩

/-- Functorial action of an `R`-linear map `f : M →ₗ[R] N` on `FilterQuotient`. -/
def FilterQuotient.map (𝓛 : GabrielTopology R) (f : M →ₗ[R] N) :
    FilterQuotient 𝓛 M →ₗ[R] FilterQuotient 𝓛 N where
  toFun := Quotient.lift (fun p ↦ Quotient.mk (FilterPair.setoid 𝓛 N) (pairMap f p))
    fun _ _ h ↦ Quotient.sound (pairMap_rel f h)
  map_add' a b := by
    induction a using FilterQuotient.induction_on with | h I hI g₁ =>
    induction b using FilterQuotient.induction_on with | h J hJ g₂ =>
    refine FilterQuotient.mk_eq_mk_iff.mpr
      ⟨I ⊓ J, 𝓛.inf_mem hI hJ, le_inf le_rfl le_rfl, fun x hx ↦ ?_⟩
    exact map_add f (g₁ ⟨x, hx.1⟩) (g₂ ⟨x, hx.2⟩)
  map_smul' r a := by
    induction a using FilterQuotient.induction_on with | h I hI g =>
    refine FilterQuotient.mk_eq_mk_iff.mpr
      ⟨leftResidual I r, 𝓛.leftResidual_mem hI r, le_inf ?_ ?_, fun _ _ ↦ rfl⟩
    · intro x hx; exact mem_preimageIdeal_iff.mpr ⟨trivial, mem_leftResidual_iff.mp hx⟩
    · intro x hx; exact mem_preimageIdeal_iff.mpr ⟨trivial, mem_leftResidual_iff.mp hx⟩

/-- Evaluation of `FilterQuotient.map 𝓛 f` on a class `[I, g]`. -/
@[simp]
theorem FilterQuotient.map_apply (f : M →ₗ[R] N) (I : Ideal R) (hI : I ∈ 𝓛) (g : I →ₗ[R] M) :
    FilterQuotient.map 𝓛 f (FilterQuotient.mk I hI g) =
      FilterQuotient.mk I hI (f.comp g) := by rfl

/-- `FilterQuotient.map` preserves composition of `R`-linear maps. -/
@[simp]
theorem FilterQuotient.map_comp {P : Type*} [AddCommGroup P] [Module R P]
    (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    FilterQuotient.map 𝓛 (g.comp f) =
      (FilterQuotient.map 𝓛 g).comp (FilterQuotient.map 𝓛 f) := by
  ext ξ
  induction ξ using FilterQuotient.induction_on with
  | h I hI h => simp only [LinearMap.comp_apply, FilterQuotient.map_apply, LinearMap.comp_assoc]

/-- Naturality of `toFilterQuotient` with respect to `FilterQuotient.map`. -/
@[simp]
theorem FilterQuotient.map_toFilterQuotient (f : M →ₗ[R] N) (m : M) :
    FilterQuotient.map 𝓛 f (toFilterQuotient 𝓛 M m) = toFilterQuotient 𝓛 N (f m) := by
  refine FilterQuotient.mk_eq_mk_iff.mpr
    ⟨⊤, 𝓛.top_mem, le_inf le_rfl le_rfl, fun x _ ↦ map_smul f x m⟩

end FilterQuotientMap

end FilterQuotientClosed

/-- `FilterQuotient.map` preserves the identity `R`-linear map. -/
@[simp]
theorem FilterQuotient.map_id (𝓛 : GabrielTopology R) (M : Type v) [AddCommGroup M] [Module R M] :
    FilterQuotient.map 𝓛 (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  ext ξ
  induction ξ using FilterQuotient.induction_on with
  | h I hI g => simp only [FilterQuotient.map_apply, LinearMap.id_comp, LinearMap.id_apply]

end FilterQuotientDef

/-! ### Gabriel module and ring of quotients `Q_κ(M)` -/

section QuotientModuleDef

variable {R : Type u} [Ring R]

/-- The Gabriel module of quotients `Q_κ(M) = (M / κ(M))_𝓛` of a left `R`-module `M` with
respect to a Gabriel topology `𝓛`. -/
def QuotientModule (𝓛 : GabrielTopology R) (M : Type v) [AddCommGroup M] [Module R M] :
    Type max u v :=
  FilterQuotient 𝓛 (M ⧸ torsionSubmodule 𝓛.toLeftIdealFilter M)

/-- Additive commutative group structure on `QuotientModule 𝓛 M`. -/
instance instAddCommGroupQuotientModule {𝓛 : GabrielTopology R} {M : Type v}
    [AddCommGroup M] [Module R M] : AddCommGroup (QuotientModule 𝓛 M) :=
  inferInstanceAs (AddCommGroup (FilterQuotient 𝓛 (M ⧸ torsionSubmodule 𝓛.toLeftIdealFilter M)))

/-- Left `R`-module structure on `QuotientModule 𝓛 M`. -/
instance instModuleRQuotientModule {𝓛 : GabrielTopology R} {M : Type v}
    [AddCommGroup M] [Module R M] : Module R (QuotientModule 𝓛 M) :=
  inferInstanceAs (Module R (FilterQuotient 𝓛 (M ⧸ torsionSubmodule 𝓛.toLeftIdealFilter M)))

/-- The canonical `R`-linear homomorphism `M →ₗ[R] QuotientModule 𝓛 M`. -/
def toQuotientModule (𝓛 : GabrielTopology R) (M : Type v) [AddCommGroup M] [Module R M] :
    M →ₗ[R] QuotientModule 𝓛 M where
  toFun m := toFilterQuotient 𝓛 (M ⧸ torsionSubmodule 𝓛.toLeftIdealFilter M)
    (Submodule.Quotient.mk m)
  map_add' m₁ m₂ :=
    map_add ((toFilterQuotient 𝓛 (M ⧸ torsionSubmodule 𝓛.toLeftIdealFilter M)).comp
      (Submodule.mkQ (torsionSubmodule 𝓛.toLeftIdealFilter M))) m₁ m₂
  map_smul' r m :=
    map_smul ((toFilterQuotient 𝓛 (M ⧸ torsionSubmodule 𝓛.toLeftIdealFilter M)).comp
      (Submodule.mkQ (torsionSubmodule 𝓛.toLeftIdealFilter M))) r m

/-- The kernel of `toQuotientModule 𝓛 M` is the `𝓛`-torsion submodule of `M`. -/
theorem ker_toQuotientModule (𝓛 : GabrielTopology R) (M : Type v) [AddCommGroup M] [Module R M] :
    LinearMap.ker (toQuotientModule 𝓛 M) = torsionSubmodule 𝓛.toLeftIdealFilter M := by
  have hinj : Function.Injective
      (toFilterQuotient 𝓛 (M ⧸ torsionSubmodule 𝓛.toLeftIdealFilter M)) :=
    toFilterQuotient_injective_of_isTorsionFree (isTorsionFree_quotient_torsionSubmodule 𝓛 M)
  ext m
  rw [LinearMap.mem_ker]
  change toFilterQuotient 𝓛 (M ⧸ torsionSubmodule 𝓛.toLeftIdealFilter M)
    (Submodule.Quotient.mk m) = 0 ↔ m ∈ torsionSubmodule 𝓛.toLeftIdealFilter M
  rw [map_eq_zero_iff _ hinj, Submodule.Quotient.mk_eq_zero]

/-- The cokernel of `toQuotientModule 𝓛 M` is `𝓛`-torsion. -/
theorem isTorsion_coker_toQuotientModule (𝓛 : GabrielTopology R) (M : Type v)
    [AddCommGroup M] [Module R M] :
    IsTorsion 𝓛.toLeftIdealFilter
      (QuotientModule 𝓛 M ⧸ LinearMap.range (toQuotientModule 𝓛 M)) := by
  rw [isTorsion_iff]
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ ξ =>
    have hξ := exists_ideal_smul_mem_range_toFilterQuotient
      (𝓛 := 𝓛) (M := M ⧸ torsionSubmodule 𝓛.toLeftIdealFilter M) ξ
    rcases hξ with ⟨I, hI, hIξ⟩
    refine ⟨I, hI, fun a ha ↦ ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    rcases hIξ a ha with ⟨y, hy⟩
    induction y using Submodule.Quotient.induction_on with
    | _ m => exact ⟨m, hy⟩

/-- The Gabriel module of quotients `QuotientModule 𝓛 M` is `κ`-closed. -/
theorem isKappaClosed_quotientModule (𝓛 : GabrielTopology R) (M : Type v)
    [AddCommGroup M] [Module R M] :
    IsKappaClosed 𝓛.toLeftIdealFilter (QuotientModule 𝓛 M) :=
  isKappaClosed_filterQuotient_of_isTorsionFree (isTorsionFree_quotient_torsionSubmodule 𝓛 M)

/-! ### Universal extension from `QuotientModule` into `κ`-closed modules -/

private lemma eq_of_comp_toQuotientModule_eq {𝓛 : GabrielTopology R} {M : Type*} {E : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]
    (hE : IsTorsionFree 𝓛.toLeftIdealFilter E)
    {φ₁ φ₂ : QuotientModule 𝓛 M →ₗ[R] E}
    (h : ∀ m : M, φ₁ (toQuotientModule 𝓛 M m) = φ₂ (toQuotientModule 𝓛 M m)) : φ₁ = φ₂ := by
  let d : (QuotientModule 𝓛 M ⧸ LinearMap.range (toQuotientModule 𝓛 M)) →ₗ[R] E :=
    Submodule.liftQ (LinearMap.range (toQuotientModule 𝓛 M)) (φ₁ - φ₂) fun y hy ↦ by
      rcases hy with ⟨m, rfl⟩; exact sub_eq_zero.mpr (h m)
  have hd : d = 0 :=
    linearMap_eq_zero_of_isTorsion_of_isTorsionFree (isTorsion_coker_toQuotientModule 𝓛 M) hE d
  ext q
  exact sub_eq_zero.mp (LinearMap.congr_fun hd (Submodule.Quotient.mk q))

private noncomputable def factorThroughRangeToQuotientModule {𝓛 : GabrielTopology R}
    {M : Type*} {E : Type*} [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]
    (f : M →ₗ[R] E) (hker : LinearMap.ker (toQuotientModule 𝓛 M) ≤ LinearMap.ker f) :
    LinearMap.range (toQuotientModule 𝓛 M) →ₗ[R] E :=
  (Submodule.liftQ (LinearMap.ker (toQuotientModule 𝓛 M)) f hker).comp
    (LinearMap.quotKerEquivRange (toQuotientModule 𝓛 M)).symm.toLinearMap

private lemma factorThroughRangeToQuotientModule_apply {𝓛 : GabrielTopology R}
    {M : Type*} {E : Type*} [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]
    (f : M →ₗ[R] E) (hker : LinearMap.ker (toQuotientModule 𝓛 M) ≤ LinearMap.ker f) (m : M) :
    factorThroughRangeToQuotientModule f hker ⟨toQuotientModule 𝓛 M m, ⟨m, rfl⟩⟩ = f m := by
  have hq : (LinearMap.quotKerEquivRange (toQuotientModule 𝓛 M)).symm
      ⟨toQuotientModule 𝓛 M m, ⟨m, rfl⟩⟩ = Submodule.Quotient.mk m :=
    (LinearMap.quotKerEquivRange (toQuotientModule 𝓛 M)).injective (by
      rw [LinearEquiv.apply_symm_apply]
      exact Subtype.ext (LinearMap.quotKerEquivRange_apply_mk _ _).symm)
  simp only [factorThroughRangeToQuotientModule, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, hq, Submodule.liftQ_apply]

private noncomputable def extendFromQuotientModule {𝓛 : GabrielTopology R}
    {M : Type*} {E : Type*} [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]
    (hE : IsKappaClosed 𝓛.toLeftIdealFilter E)
    (f : M →ₗ[R] E) (hker : LinearMap.ker (toQuotientModule 𝓛 M) ≤ LinearMap.ker f) :
    QuotientModule 𝓛 M →ₗ[R] E :=
  Classical.choose
    (hE.extend_unique_any (LinearMap.range (toQuotientModule 𝓛 M))
      (isTorsion_coker_toQuotientModule 𝓛 M)
      (factorThroughRangeToQuotientModule f hker)).exists

private lemma extendFromQuotientModule_toQuotientModule {𝓛 : GabrielTopology R}
    {M : Type*} {E : Type*} [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]
    (hE : IsKappaClosed 𝓛.toLeftIdealFilter E)
    (f : M →ₗ[R] E) (hker : LinearMap.ker (toQuotientModule 𝓛 M) ≤ LinearMap.ker f) (m : M) :
    extendFromQuotientModule hE f hker (toQuotientModule 𝓛 M m) = f m := by
  have hspec := Classical.choose_spec
    (hE.extend_unique_any (LinearMap.range (toQuotientModule 𝓛 M))
      (isTorsion_coker_toQuotientModule 𝓛 M)
      (factorThroughRangeToQuotientModule f hker)).exists
  have h1 := LinearMap.congr_fun hspec ⟨toQuotientModule 𝓛 M m, ⟨m, rfl⟩⟩
  exact h1.trans (factorThroughRangeToQuotientModule_apply f hker m)

section QuotientModuleAlg

variable {𝓛 : GabrielTopology R} {M : Type v} [AddCommGroup M] [Module R M]

private lemma ker_toQuotientModule_le_toSpanSingleton {E : Type w} [AddCommGroup E] [Module R E]
    (hTF : IsTorsionFree 𝓛.toLeftIdealFilter E) (x : E) :
    LinearMap.ker (toQuotientModule 𝓛 R) ≤
      LinearMap.ker (LinearMap.toSpanSingleton R E x) := by
  intro r hr
  rw [ker_toQuotientModule, mem_torsionSubmodule_iff] at hr
  rcases hr with ⟨I, hI, hIr⟩
  rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
  exact (isTorsionFree_iff.mp hTF) (r • x)
    ⟨I, hI, fun a ha ↦ by rw [← mul_smul, ← smul_eq_mul, hIr a ha, zero_smul]⟩

private noncomputable def kappaClosedActLinear {E : Type w} [AddCommGroup E] [Module R E]
    (hE : IsKappaClosed 𝓛.toLeftIdealFilter E) (x : E) : QuotientModule 𝓛 R →ₗ[R] E :=
  extendFromQuotientModule hE (LinearMap.toSpanSingleton R E x)
    (ker_toQuotientModule_le_toSpanSingleton (isKappaClosed_iff.mp hE).2 x)

private lemma kappaClosedActLinear_toQuotientModule {E : Type w} [AddCommGroup E] [Module R E]
    (hE : IsKappaClosed 𝓛.toLeftIdealFilter E) (x : E) (r : R) :
    kappaClosedActLinear hE x (toQuotientModule 𝓛 R r) = r • x :=
  extendFromQuotientModule_toQuotientModule hE (LinearMap.toSpanSingleton R E x)
    (ker_toQuotientModule_le_toSpanSingleton (isKappaClosed_iff.mp hE).2 x) r

/-- Canonical scalar action of the Gabriel ring of quotients `QuotientModule 𝓛 R` on
`QuotientModule 𝓛 M`, uniquely characterized by `toQuotientModule 𝓛 R r • x = r • x`. -/
noncomputable def QuotientModule.smul (q : QuotientModule 𝓛 R) (x : QuotientModule 𝓛 M) :
    QuotientModule 𝓛 M :=
  kappaClosedActLinear (isKappaClosed_quotientModule 𝓛 M) x q

private lemma qmSmul_toQuotientModule (r : R) (x : QuotientModule 𝓛 M) :
    QuotientModule.smul (toQuotientModule 𝓛 R r) x = r • x :=
  kappaClosedActLinear_toQuotientModule (isKappaClosed_quotientModule 𝓛 M) x r

private lemma qmSmul_add (q : QuotientModule 𝓛 R) (x y : QuotientModule 𝓛 M) :
    QuotientModule.smul q (x + y) = QuotientModule.smul q x + QuotientModule.smul q y := by
  have hTF := (isKappaClosed_iff.mp (isKappaClosed_quotientModule 𝓛 M)).2
  have heq : kappaClosedActLinear (isKappaClosed_quotientModule 𝓛 M) (x + y) =
      kappaClosedActLinear (isKappaClosed_quotientModule 𝓛 M) x +
        kappaClosedActLinear (isKappaClosed_quotientModule 𝓛 M) y :=
    eq_of_comp_toQuotientModule_eq hTF fun r ↦ by
      simp only [LinearMap.add_apply, kappaClosedActLinear_toQuotientModule, smul_add]
  exact LinearMap.congr_fun heq q

private lemma qmSmul_zero (q : QuotientModule 𝓛 R) :
    QuotientModule.smul q (0 : QuotientModule 𝓛 M) = 0 := by
  have hTF := (isKappaClosed_iff.mp (isKappaClosed_quotientModule 𝓛 M)).2
  have heq : kappaClosedActLinear (isKappaClosed_quotientModule 𝓛 M) (0 : QuotientModule 𝓛 M) = 0 :=
    eq_of_comp_toQuotientModule_eq hTF fun r ↦ by
      simp only [LinearMap.zero_apply, kappaClosedActLinear_toQuotientModule, smul_zero]
  exact LinearMap.congr_fun heq q

private lemma qmAdd_smul (q₁ q₂ : QuotientModule 𝓛 R) (x : QuotientModule 𝓛 M) :
    QuotientModule.smul (q₁ + q₂) x = QuotientModule.smul q₁ x + QuotientModule.smul q₂ x :=
  map_add (kappaClosedActLinear (isKappaClosed_quotientModule 𝓛 M) x) q₁ q₂

private lemma qmZero_smul (x : QuotientModule 𝓛 M) :
    QuotientModule.smul (0 : QuotientModule 𝓛 R) x = 0 :=
  map_zero (kappaClosedActLinear (isKappaClosed_quotientModule 𝓛 M) x)

private lemma qmOne_smul (x : QuotientModule 𝓛 M) :
    QuotientModule.smul (toQuotientModule 𝓛 R 1) x = x := by
  rw [qmSmul_toQuotientModule, one_smul]

private lemma qmSmul_one (q : QuotientModule 𝓛 R) :
    QuotientModule.smul q (toQuotientModule 𝓛 R 1) = q := by
  have hTF := (isKappaClosed_iff.mp (isKappaClosed_quotientModule 𝓛 R)).2
  have heq : kappaClosedActLinear (isKappaClosed_quotientModule 𝓛 R) (toQuotientModule 𝓛 R 1) =
      LinearMap.id :=
    eq_of_comp_toQuotientModule_eq hTF fun r ↦ by
      rw [kappaClosedActLinear_toQuotientModule, ← map_smul, smul_eq_mul, mul_one,
        LinearMap.id_apply]
  exact LinearMap.congr_fun heq q

private lemma qmMul_smul (q₁ q₂ : QuotientModule 𝓛 R) (x : QuotientModule 𝓛 M) :
    QuotientModule.smul (QuotientModule.smul q₁ q₂) x =
      QuotientModule.smul q₁ (QuotientModule.smul q₂ x) := by
  have hTF := (isKappaClosed_iff.mp (isKappaClosed_quotientModule 𝓛 M)).2
  have heq : (kappaClosedActLinear (isKappaClosed_quotientModule 𝓛 M) x).comp
      (kappaClosedActLinear (isKappaClosed_quotientModule 𝓛 R) q₂) =
      kappaClosedActLinear (isKappaClosed_quotientModule 𝓛 M) (QuotientModule.smul q₂ x) :=
    eq_of_comp_toQuotientModule_eq hTF fun r ↦ by
      simp only [LinearMap.comp_apply, kappaClosedActLinear_toQuotientModule, map_smul,
        QuotientModule.smul]
  exact LinearMap.congr_fun heq q₁

/-- Ring structure on the Gabriel ring of quotients `QuotientModule 𝓛 R`. -/
noncomputable instance instRingQuotientModule : Ring (QuotientModule 𝓛 R) :=
  { instAddCommGroupQuotientModule (𝓛 := 𝓛) (M := R) with
    one := toQuotientModule 𝓛 R 1
    mul := QuotientModule.smul
    mul_assoc := by exact qmMul_smul
    one_mul := by exact qmOne_smul
    mul_one := by exact qmSmul_one
    zero_mul := by exact qmZero_smul
    mul_zero := by exact qmSmul_zero
    left_distrib := by exact qmSmul_add
    right_distrib := by exact qmAdd_smul }

/-- Left `QuotientModule 𝓛 R`-module structure on `QuotientModule 𝓛 M`. -/
noncomputable instance instModuleQuotientModule :
    Module (QuotientModule 𝓛 R) (QuotientModule 𝓛 M) where
  smul := QuotientModule.smul
  one_smul := by exact qmOne_smul
  mul_smul := by exact qmMul_smul
  smul_zero := by exact qmSmul_zero
  smul_add := by exact qmSmul_add
  add_smul := by exact qmAdd_smul
  zero_smul := by exact qmZero_smul

/-- Scalar-tower compatibility between `R`, `QuotientModule 𝓛 R`, and `QuotientModule 𝓛 M`. -/
instance instIsScalarTowerQuotientModule :
    IsScalarTower R (QuotientModule 𝓛 R) (QuotientModule 𝓛 M) where
  smul_assoc r q x := by
    exact map_smul (kappaClosedActLinear (isKappaClosed_quotientModule 𝓛 M) x) r q

/-- Scalar multiplication by `toQuotientModule 𝓛 R r` agrees with the `R`-module action. -/
@[simp]
theorem toQuotientModule_smul (r : R) (x : QuotientModule 𝓛 M) :
    toQuotientModule 𝓛 R r • x = r • x :=
  qmSmul_toQuotientModule r x

/-- The canonical ring homomorphism `R →+* QuotientModule 𝓛 R`. -/
noncomputable def toQuotientModuleRingHom (𝓛 : GabrielTopology R) : R →+* QuotientModule 𝓛 R where
  toFun := toQuotientModule 𝓛 R
  map_one' := rfl
  map_mul' a b := by
    change toQuotientModule 𝓛 R (a * b) = toQuotientModule 𝓛 R a • toQuotientModule 𝓛 R b
    rw [toQuotientModule_smul, ← map_smul, smul_eq_mul]
  map_zero' := map_zero (toQuotientModule 𝓛 R)
  map_add' := map_add (toQuotientModule 𝓛 R)

/-- Evaluation of `toQuotientModuleRingHom 𝓛` agrees pointwise with `toQuotientModule 𝓛 R`. -/
@[simp]
theorem toQuotientModuleRingHom_apply (𝓛 : GabrielTopology R) (r : R) :
    toQuotientModuleRingHom 𝓛 r = toQuotientModule 𝓛 R r := by rfl

section QuotientModuleMap

variable {N : Type w} [AddCommGroup N] [Module R N]

/-- Functorial action of an `R`-linear map `f : M →ₗ[R] N` on `QuotientModule`. -/
def QuotientModule.map (𝓛 : GabrielTopology R) (f : M →ₗ[R] N) :
    QuotientModule 𝓛 M →ₗ[R] QuotientModule 𝓛 N :=
  let φ := FilterQuotient.map 𝓛
    (Submodule.mapQ (torsionSubmodule 𝓛.toLeftIdealFilter M)
      (torsionSubmodule 𝓛.toLeftIdealFilter N) f
      (Submodule.map_le_iff_le_comap.mp (map_torsionSubmodule_le 𝓛.toLeftIdealFilter f)))
  { toFun := φ
    map_add' := φ.map_add
    map_smul' := φ.map_smul }

/-- `QuotientModule.map` preserves composition of `R`-linear maps. -/
@[simp]
theorem QuotientModule.map_comp {P : Type*} [AddCommGroup P] [Module R P]
    (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    QuotientModule.map 𝓛 (g.comp f) =
      (QuotientModule.map 𝓛 g).comp (QuotientModule.map 𝓛 f) := by
  have hmapQ : Submodule.mapQ (torsionSubmodule 𝓛.toLeftIdealFilter M)
      (torsionSubmodule 𝓛.toLeftIdealFilter P) (g.comp f)
      (Submodule.map_le_iff_le_comap.mp (map_torsionSubmodule_le 𝓛.toLeftIdealFilter (g.comp f))) =
      (Submodule.mapQ (torsionSubmodule 𝓛.toLeftIdealFilter N)
        (torsionSubmodule 𝓛.toLeftIdealFilter P) g
        (Submodule.map_le_iff_le_comap.mp (map_torsionSubmodule_le 𝓛.toLeftIdealFilter g))).comp
      (Submodule.mapQ (torsionSubmodule 𝓛.toLeftIdealFilter M)
        (torsionSubmodule 𝓛.toLeftIdealFilter N) f
        (Submodule.map_le_iff_le_comap.mp (map_torsionSubmodule_le 𝓛.toLeftIdealFilter f))) := by
    ext x; rfl
  ext ξ
  change FilterQuotient.map 𝓛 _ ξ = FilterQuotient.map 𝓛 _ (FilterQuotient.map 𝓛 _ ξ)
  rw [hmapQ, FilterQuotient.map_comp]; rfl

/-- Naturality of `toQuotientModule` with respect to `QuotientModule.map`. -/
@[simp]
theorem QuotientModule.map_toQuotientModule (f : M →ₗ[R] N) (m : M) :
    QuotientModule.map 𝓛 f (toQuotientModule 𝓛 M m) = toQuotientModule 𝓛 N (f m) := by
  change FilterQuotient.map 𝓛 _ (toFilterQuotient 𝓛 _ (Submodule.Quotient.mk m)) =
    toFilterQuotient 𝓛 _ (Submodule.Quotient.mk (f m))
  rw [FilterQuotient.map_toFilterQuotient, Submodule.mapQ_apply]

end QuotientModuleMap

end QuotientModuleAlg

/-- `QuotientModule.map` preserves the identity `R`-linear map. -/
@[simp]
theorem QuotientModule.map_id (𝓛 : GabrielTopology R) (M : Type v)
    [AddCommGroup M] [Module R M] :
    QuotientModule.map 𝓛 (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  have hmapQ : Submodule.mapQ (torsionSubmodule 𝓛.toLeftIdealFilter M)
      (torsionSubmodule 𝓛.toLeftIdealFilter M) LinearMap.id
      (Submodule.map_le_iff_le_comap.mp (map_torsionSubmodule_le 𝓛.toLeftIdealFilter LinearMap.id))
      = LinearMap.id := by
    ext x; rfl
  ext ξ
  change FilterQuotient.map 𝓛 _ ξ = ξ
  rw [hmapQ, FilterQuotient.map_id]; rfl

section QuotientModuleTorsionFree

variable {𝓛 : GabrielTopology R} {M : Type v} [AddCommGroup M] [Module R M]

/-- For an `𝓛`-torsion-free module `M`, the module of quotients `QuotientModule 𝓛 M` is
canonically `R`-linearly isomorphic to `FilterQuotient 𝓛 M`. -/
def QuotientModule.equivOfIsTorsionFree (hM : IsTorsionFree 𝓛.toLeftIdealFilter M) :
    QuotientModule 𝓛 M ≃ₗ[R] FilterQuotient 𝓛 M :=
  let e : (M ⧸ torsionSubmodule 𝓛.toLeftIdealFilter M) ≃ₗ[R] M :=
    Submodule.quotEquivOfEqBot _ ((isTorsionFree_def _ _).mp hM)
  let fwd := FilterQuotient.map 𝓛 e.toLinearMap
  let bwd := FilterQuotient.map 𝓛 e.symm.toLinearMap
  { toFun := fwd
    map_add' := fwd.map_add
    map_smul' := fwd.map_smul
    invFun := bwd
    left_inv := fun ξ ↦ by
      have h : bwd.comp fwd = LinearMap.id := by
        rw [← FilterQuotient.map_comp, LinearEquiv.symm_comp, FilterQuotient.map_id]
      exact LinearMap.congr_fun h ξ
    right_inv := fun ξ ↦ by
      have h : fwd.comp bwd = LinearMap.id := by
        rw [← FilterQuotient.map_comp, LinearEquiv.comp_symm, FilterQuotient.map_id]
      exact LinearMap.congr_fun h ξ }

/-- `QuotientModule.equivOfIsTorsionFree` sends `toQuotientModule 𝓛 M m` to
`toFilterQuotient 𝓛 M m`. -/
@[simp]
theorem QuotientModule.equivOfIsTorsionFree_toQuotientModule
    (hM : IsTorsionFree 𝓛.toLeftIdealFilter M) (m : M) :
    QuotientModule.equivOfIsTorsionFree hM (toQuotientModule 𝓛 M m) =
      toFilterQuotient 𝓛 M m := by
  change FilterQuotient.map 𝓛
      (Submodule.quotEquivOfEqBot _ ((isTorsionFree_def _ _).mp hM)).toLinearMap
      (toFilterQuotient 𝓛 _ (Submodule.Quotient.mk m)) = toFilterQuotient 𝓛 M m
  rw [FilterQuotient.map_toFilterQuotient]
  rfl

/-- The inverse of `QuotientModule.equivOfIsTorsionFree` sends `toFilterQuotient 𝓛 M m` to
`toQuotientModule 𝓛 M m`. -/
@[simp]
theorem QuotientModule.equivOfIsTorsionFree_symm_toFilterQuotient
    (hM : IsTorsionFree 𝓛.toLeftIdealFilter M) (m : M) :
    (QuotientModule.equivOfIsTorsionFree hM).symm (toFilterQuotient 𝓛 M m) =
      toQuotientModule 𝓛 M m := by
  apply (QuotientModule.equivOfIsTorsionFree hM).injective
  rw [LinearEquiv.apply_symm_apply, QuotientModule.equivOfIsTorsionFree_toQuotientModule]

end QuotientModuleTorsionFree

end QuotientModuleDef

/-! ### Goldman's characterization of `κ`-closed modules -/

section GoldmanCharacterization

variable {R : Type u} [Ring R]

private lemma isKappaClosed_of_linearEquiv {𝓛 : LeftIdealFilter R}
    {M : Type v} {N : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (hN : IsKappaClosed 𝓛 N) : IsKappaClosed 𝓛 M := by
  rw [isKappaClosed_def]
  intro P _ _ Q hT f
  rcases hN.extend_unique_any Q hT (e.toLinearMap.comp f) with ⟨g, hg, huniq⟩
  refine ⟨e.symm.toLinearMap.comp g, ?_, fun g' hg' ↦ ?_⟩
  · ext x; simpa using congr_arg e.symm (LinearMap.congr_fun hg x)
  · have heq : e.toLinearMap.comp g' = g := huniq (e.toLinearMap.comp g') (by
      dsimp only; rw [LinearMap.comp_assoc, hg'])
    ext x; simpa using congr_arg e.symm (LinearMap.congr_fun heq x)

/-- Goldman's characterization of `κ`-closed modules (Goldman 1969, Prop. 3.4): an injective
`R`-linear map `f : M →ₗ[R] N` from a `κ`-closed module `M` into an `𝓛`-torsion-free module `N`
with `𝓛`-torsion cokernel is bijective. -/
theorem bijective_of_isKappaClosed_of_isTorsion_coker {𝓛 : GabrielTopology R}
    {M : Type v} {N : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hM : IsKappaClosed 𝓛.toLeftIdealFilter M) (hN : IsTorsionFree 𝓛.toLeftIdealFilter N)
    (f : M →ₗ[R] N) (hinj : Function.Injective f)
    (htor : IsTorsion 𝓛.toLeftIdealFilter (N ⧸ LinearMap.range f)) : Function.Bijective f := by
  refine ⟨hinj, fun y ↦ ?_⟩
  let g₀ : LinearMap.range f →ₗ[R] M := (LinearEquiv.ofInjective f hinj).symm.toLinearMap
  rcases (hM.extend_unique_any (LinearMap.range f) htor g₀).exists with ⟨g, hg⟩
  have hgf : ∀ m : M, g (f m) = m := fun m ↦ by
    have h1 := LinearMap.congr_fun hg ⟨f m, ⟨m, rfl⟩⟩
    change g (f m) = (LinearEquiv.ofInjective f hinj).symm ⟨f m, ⟨m, rfl⟩⟩ at h1
    rw [h1]
    exact (LinearEquiv.ofInjective f hinj).symm_apply_apply m
  let d : (N ⧸ LinearMap.range f) →ₗ[R] N :=
    Submodule.liftQ (LinearMap.range f) (f.comp g - LinearMap.id) fun z hz ↦ by
      rcases hz with ⟨m, rfl⟩
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
        hgf m, sub_self]
  have hd : d = 0 := linearMap_eq_zero_of_isTorsion_of_isTorsionFree htor hN d
  exact ⟨g y, sub_eq_zero.mp (LinearMap.congr_fun hd (Submodule.Quotient.mk y))⟩

/-- A module `M` is `κ`-closed if and only if the canonical map `toQuotientModule 𝓛 M` is
bijective. -/
theorem bijective_toQuotientModule_iff (𝓛 : GabrielTopology R) (M : Type v)
    [AddCommGroup M] [Module R M] :
    Function.Bijective (toQuotientModule 𝓛 M) ↔ IsKappaClosed 𝓛.toLeftIdealFilter M := by
  constructor
  · intro hbij
    exact isKappaClosed_of_linearEquiv (LinearEquiv.ofBijective (toQuotientModule 𝓛 M) hbij)
      (isKappaClosed_quotientModule 𝓛 M)
  · intro hM
    have hinj : Function.Injective (toQuotientModule 𝓛 M) :=
      LinearMap.ker_eq_bot.mp (by rw [ker_toQuotientModule,
        (isTorsionFree_def _ _).mp (isKappaClosed_iff.mp hM).2])
    exact bijective_of_isKappaClosed_of_isTorsion_coker hM
      (isKappaClosed_iff.mp (isKappaClosed_quotientModule 𝓛 M)).2
      (toQuotientModule 𝓛 M) hinj (isTorsion_coker_toQuotientModule 𝓛 M)

/-- Canonical `R`-linear isomorphism `M ≃ₗ[R] QuotientModule 𝓛 M` for a `κ`-closed module `M`. -/
noncomputable def equivQuotientModuleOfIsKappaClosed {𝓛 : GabrielTopology R} {M : Type v}
    [AddCommGroup M] [Module R M] (hM : IsKappaClosed 𝓛.toLeftIdealFilter M) :
    M ≃ₗ[R] QuotientModule 𝓛 M :=
  LinearEquiv.ofBijective (toQuotientModule 𝓛 M) ((bijective_toQuotientModule_iff 𝓛 M).mpr hM)

/-- Evaluation of `equivQuotientModuleOfIsKappaClosed hM` agrees with `toQuotientModule 𝓛 M`. -/
@[simp]
theorem equivQuotientModuleOfIsKappaClosed_apply {𝓛 : GabrielTopology R} {M : Type v}
    [AddCommGroup M] [Module R M] (hM : IsKappaClosed 𝓛.toLeftIdealFilter M) (m : M) :
    equivQuotientModuleOfIsKappaClosed hM m = toQuotientModule 𝓛 M m := by rfl

end GoldmanCharacterization

/-! ### Identification with left Ore localization -/

section OreEquivalence

variable {R : Type u} [Ring R]

private def toOreLinearMap (S : Submonoid R) [OreLocalization.OreSet S]
    (M : Type v) [AddCommGroup M] [Module R M] : M →ₗ[R] OreLocalization S M where
  toFun m := m /ₒ (1 : S)
  map_add' _ _ := OreLocalization.add_oreDiv.symm
  map_smul' r m := (OreLocalization.smul_oreDiv_one r m).symm

private lemma ker_toOreLinearMap (S : Submonoid R) [OreLocalization.OreSet S]
    (M : Type v) [AddCommGroup M] [Module R M] :
    LinearMap.ker (toOreLinearMap S M) =
      torsionSubmodule (oreGabrielTopology S).toLeftIdealFilter M := by
  ext m
  rw [LinearMap.mem_ker, mem_torsionSubmodule_oreGabrielTopology_iff]
  change m /ₒ (1 : S) = 0 ↔ _
  rw [OreLocalization.zero_def, OreLocalization.oreDiv_eq_iff]
  constructor
  · rintro ⟨u, v, huv, hmul⟩
    have hv : v = u := by simpa using hmul.symm
    refine ⟨u.1, u.2, ?_⟩
    rw [← hv, ← huv, smul_zero]
  · rintro ⟨s, hs, hsm⟩
    exact ⟨⟨s, hs⟩, s, by rw [smul_zero, hsm], rfl⟩

private lemma ker_toQuotientModule_le_ker_toOreLinearMap (S : Submonoid R)
    [OreLocalization.OreSet S] (M : Type v) [AddCommGroup M] [Module R M] :
    LinearMap.ker (toQuotientModule (oreGabrielTopology S) M) ≤
      LinearMap.ker (toOreLinearMap S M) := by
  rw [ker_toQuotientModule, ker_toOreLinearMap]

private noncomputable def oreQuotientHom (S : Submonoid R) [OreLocalization.OreSet S]
    (M : Type v) [AddCommGroup M] [Module R M] :
    QuotientModule (oreGabrielTopology S) M →ₗ[R] OreLocalization S M :=
  extendFromQuotientModule (isKappaClosed_of_module_oreLocalization S (OreLocalization S M))
    (toOreLinearMap S M) (ker_toQuotientModule_le_ker_toOreLinearMap S M)

private lemma oreQuotientHom_toQuotientModule (S : Submonoid R) [OreLocalization.OreSet S]
    (M : Type v) [AddCommGroup M] [Module R M] (m : M) :
    oreQuotientHom S M (toQuotientModule (oreGabrielTopology S) M m) = m /ₒ (1 : S) :=
  extendFromQuotientModule_toQuotientModule
    (isKappaClosed_of_module_oreLocalization S (OreLocalization S M))
    (toOreLinearMap S M) (ker_toQuotientModule_le_ker_toOreLinearMap S M) m

private lemma oreQuotientHom_injective (S : Submonoid R) [OreLocalization.OreSet S]
    (M : Type v) [AddCommGroup M] [Module R M] :
    Function.Injective (oreQuotientHom S M) := by
  let 𝓛 := oreGabrielTopology S
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  rcases (isTorsion_iff.mp (isTorsion_coker_toQuotientModule 𝓛 M)) (Submodule.Quotient.mk q)
    with ⟨I, hI, hIq⟩
  rcases (mem_oreGabrielTopology_iff S).mp hI with ⟨s, hs, hsI⟩
  have hsq_mem : s • q ∈ LinearMap.range (toQuotientModule 𝓛 M) := by
    simpa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] using hIq s hsI
  rcases hsq_mem with ⟨m, hm⟩
  have hm0 : toOreLinearMap S M m = 0 := by
    change m /ₒ (1 : S) = 0
    rw [← oreQuotientHom_toQuotientModule S M m, hm, map_smul, LinearMap.mem_ker.mp hq, smul_zero]
  have hm_ker : m ∈ LinearMap.ker (toQuotientModule 𝓛 M) := by
    rw [ker_toQuotientModule, ← ker_toOreLinearMap]; exact hm0
  have hsq0 : s • q = 0 := by rw [← hm]; exact LinearMap.mem_ker.mp hm_ker
  have hq_tor : q ∈ torsionSubmodule 𝓛.toLeftIdealFilter (QuotientModule 𝓛 M) :=
    (mem_torsionSubmodule_oreGabrielTopology_iff S).mpr ⟨s, hs, hsq0⟩
  rw [(isTorsionFree_def _ _).mp
    (isKappaClosed_iff.mp (isKappaClosed_quotientModule 𝓛 M)).2] at hq_tor
  exact hq_tor

private lemma isTorsion_coker_oreQuotientHom (S : Submonoid R) [OreLocalization.OreSet S]
    (M : Type v) [AddCommGroup M] [Module R M] :
    IsTorsion (oreGabrielTopology S).toLeftIdealFilter
      (OreLocalization S M ⧸ LinearMap.range (oreQuotientHom S M)) := by
  let 𝓛 := oreGabrielTopology S
  rw [isTorsion_iff]
  intro y
  induction y using Submodule.Quotient.induction_on with
  | _ x =>
    induction x using OreLocalization.ind with
    | _ m s =>
      have hsm : (s : R) • (m /ₒ s) = oreQuotientHom S M (toQuotientModule 𝓛 M m) := by
        rw [oreQuotientHom_toQuotientModule S M m,
          ← OreLocalization.oreDiv_one_smul (s : R) (m /ₒ s), OreLocalization.smul_cancel]
      refine ⟨Ideal.span {(s : R)}, (mem_oreGabrielTopology_iff S).mpr
        ⟨s.1, s.2, Ideal.subset_span rfl⟩, fun r hr ↦ ?_⟩
      rcases Ideal.mem_span_singleton'.mp hr with ⟨a, rfl⟩
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mul_smul, hsm, ← map_smul]
      exact ⟨a • toQuotientModule 𝓛 M m, rfl⟩

/-- Canonical `R`-linear isomorphism between the Gabriel module of quotients with respect to a
left Ore set `S` and the Ore localization `OreLocalization S M`. -/
noncomputable def oreQuotientEquiv (S : Submonoid R) [OreLocalization.OreSet S]
    (M : Type v) [AddCommGroup M] [Module R M] :
    QuotientModule (oreGabrielTopology S) M ≃ₗ[R] OreLocalization S M :=
  LinearEquiv.ofBijective (oreQuotientHom S M)
    (bijective_of_isKappaClosed_of_isTorsion_coker
      (isKappaClosed_quotientModule (oreGabrielTopology S) M)
      (isKappaClosed_iff.mp (isKappaClosed_of_module_oreLocalization S (OreLocalization S M))).2
      (oreQuotientHom S M) (oreQuotientHom_injective S M) (isTorsion_coker_oreQuotientHom S M))

/-- `oreQuotientEquiv S M` intertwines `toQuotientModule` with the Ore localization map
`m ↦ m /ₒ 1`. -/
@[simp]
theorem oreQuotientEquiv_toQuotientModule (S : Submonoid R) [OreLocalization.OreSet S]
    (M : Type v) [AddCommGroup M] [Module R M] (m : M) :
    oreQuotientEquiv S M (toQuotientModule (oreGabrielTopology S) M m) = m /ₒ (1 : S) :=
  oreQuotientHom_toQuotientModule S M m

end OreEquivalence

end TorsionTheory
