/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.LeftIdealCategory

/-!
# Principal Cones, Isomorphism Loci, and Normal Factorizations

This module complements `PaperLib.GroupTheory.Semigroup.LeftIdealCategory` with general results
on isomorphism loci of cones, explicit normal factorizations in the left principal ideal category
$\mathbb{L}(S)$, characterizations of principal cones of regular semigroups, and fullness and
faithfulness of normal category isomorphisms:

1. **Cone isomorphism loci**: definition, membership characterization, nonemptiness, and membership
   of the vertex of an idempotent cone in a normal category.
2. **Explicit normal factorizations in $\mathbb{L}(S)$**: inclusion criteria, retraction and
   isomorphism criteria for right-translation morphisms $r(e, u, f)$, and explicit normal
   factorizations witnessing `HasNormalFactorization`.
3. **Principal cone characterization**: explicit description of $(r^a)(S e)$ via
   `LeftIdealCat.rMor`, characterization of $M_{r^a}$ via $\mathcal{R}$-classes of idempotents,
   and idempotency of $r^a$ iff $a \in E(S)$.
4. **Normal category isomorphisms**: fullness and faithfulness of the forward functor of any
   `Semigroup.NormalCatIso`.

## Main definitions

* `Semigroup.Cone.isoSet`: isomorphism locus $\{c \in C \mid \mathrm{IsIso}(\gamma(c))\}$ of a
  cone $\gamma$ in a category with subobjects.

## Main results

* `Semigroup.Cone.isoSet_nonempty`, `Semigroup.Cone.vertex_mem_isoSet_of_isIdempotentElem`:
  nonemptiness of $M_\gamma$ and vertex membership for idempotent cones in a normal category.
* `Semigroup.LeftIdealCat.subLE_mkObj_of_mul_eq_left`,
  `Semigroup.LeftIdealCat.subLE_mkObj_of_greenL`,
  `Semigroup.LeftIdealCat.isRetraction_rMor_of_mul_eq`,
  `Semigroup.LeftIdealCat.isIso_rMor_of_greenR_greenL`,
  `Semigroup.LeftIdealCat.normalFactorization_rMor`,
  `Semigroup.LeftIdealCat.hasNormalFactorization_rMor_of_greenR_greenL`: explicit normal
  factorizations of right-translation morphisms in $\mathbb{L}(S)$.
* `Semigroup.principalCone_app_mkObj_eq_rMor`, `Semigroup.mem_isoSet_principalCone_iff`,
  `Semigroup.isoSet_principalCone`, `Semigroup.isIdempotentElem_principalCone_iff`:
  isomorphism-locus and idempotency characterizations of principal cones in regular semigroups.
* `Semigroup.NormalCatIso.full_functor`, `Semigroup.NormalCatIso.faithful_functor`: fullness and
  faithfulness of the forward functor of a `Semigroup.NormalCatIso`.

## References

* K. S. S. Nambooripad, *Theory of Cross-Connections* (1994), Publication No. 28,
  Centre for Mathematical Sciences, Trivandrum, Chapters I–III.

## Tags

semigroup, regular semigroup, normal category, principal cone, isomorphism locus, normal
factorization, Nambooripad
-/

public section

namespace Semigroup

open CategoryTheory

universe u v u₁ v₁ u₂ v₂

/-! ### 1. Cone Isomorphism Loci -/

section ConeIsoSet

variable {C : Type u} [Category.{v} C] [SubobjectCategory C]

/-- The *isomorphism locus* $M_\gamma = \{c \in C \mid \mathrm{IsIso}(\gamma(c))\}$ of a cone
$\gamma$ in a category with subobjects $C$. -/
@[expose] def Cone.isoSet (γ : Cone C) : Set C :=
  {c : C | IsIso (γ.app c)}

/-- Definitional unfolding of `Semigroup.Cone.isoSet`. -/
lemma Cone.isoSet_def (γ : Cone C) : γ.isoSet = {c : C | IsIso (γ.app c)} := rfl

/-- Membership in the isomorphism locus of a cone $\gamma$. -/
@[simp, grind =] theorem Cone.mem_isoSet_iff {γ : Cone C} {c : C} :
    c ∈ γ.isoSet ↔ IsIso (γ.app c) := Iff.rfl

/-- Every cone $\gamma$ in a category with subobjects has a nonempty isomorphism locus. -/
theorem Cone.isoSet_nonempty (γ : Cone C) : γ.isoSet.Nonempty := γ.exists_isIso

end ConeIsoSet

section ConeIsoSetNormal

/-- The vertex of any idempotent cone $\mu$ in a normal category lies in its isomorphism locus
$M_\mu$. -/
theorem Cone.vertex_mem_isoSet_of_isIdempotentElem {C : Type u} [Category.{v} C]
    [NormalCategory C] {μ : Cone C} (hμ : IsIdempotentElem μ) : μ.vertex ∈ μ.isoSet := by
  rw [Cone.mem_isoSet_iff, isIdempotentElem_cone_iff.mp hμ]
  exact IsIso.id μ.vertex

end ConeIsoSetNormal

/-! ### 2. Explicit Normal Factorizations in `LeftIdealCat S` -/

section LeftIdealNormalFactorization

namespace LeftIdealCat

variable {S : Type u} [Semigroup S]

/-- Right absorption $g e = g$ on idempotents yields $S g \subseteq S e$ in `LeftIdealCat S`. -/
theorem subLE_mkObj_of_mul_eq_left {g e : S} (hg : IsIdempotentElem g)
    (he : IsIdempotentElem e) (hge : g * e = g) : subLE (mkObj hg) (mkObj he) :=
  (subLE_mkObj_iff hg he).mpr (hge ▸ greenLLE_mul_left g e)

/-- If $e u f = u$ and $h \mathrel{\mathcal{L}} u$ for idempotents $f, h \in E(S)$, then
$S h \subseteq S f$ in `LeftIdealCat S`. -/
theorem subLE_mkObj_of_greenL {e f h u : S}
    (hf : IsIdempotentElem f) (hh : IsIdempotentElem h)
    (hu : e * u * f = u) (hLu : GreenL h u) : subLE (mkObj hh) (mkObj hf) := by
  have huf : u * f = u := by rw [← hu, mul_assoc, hf.eq, hu]
  exact (subLE_mkObj_iff hh hf).mpr (hLu.1.trans (huf ▸ greenLLE_mul_left u f))

/-- Whenever idempotents $g, e \in E(S)$ satisfy $g e = g$ and $e g = g$, the right-translation
morphism $r(e, g, g) : S e \to S g$ is a retraction in `LeftIdealCat S`. -/
theorem isRetraction_rMor_of_mul_eq {e g : S} (he : IsIdempotentElem e)
    (hg : IsIdempotentElem g) (hge : g * e = g) (heg : e * g = g) :
    IsRetraction (rMor he hg g (by rw [heg, hg.eq])) := by
  have hsub : subLE (mkObj hg) (mkObj he) := subLE_mkObj_of_mul_eq_left hg he hge
  refine ⟨hsub, ?_⟩
  rw [incl_mkObj_eq_rMor hg he hsub, rMor_comp_rMor, ← rMor_self hg, rMor_eq_rMor_same_iff]
  exact hg.eq

/-- Whenever idempotents $g, h \in E(S)$ satisfy $g \mathrel{\mathcal{R}} u$ and
$h \mathrel{\mathcal{L}} u$, the morphism $r(g, u, h) : S g \to S h$ is an isomorphism in
`LeftIdealCat S`. -/
theorem isIso_rMor_of_greenR_greenL {g h u : S} (hg : IsIdempotentElem g)
    (hh : IsIdempotentElem h) (hRu : GreenR g u) (hLu : GreenL h u) :
    IsIso (rMor hg hh u
      (by rw [hg.mul_eq_right_of_greenRLE hRu.2, hh.mul_eq_left_of_greenLLE hLu.2])) :=
  (isIso_rMor_iff hg hh _).mpr ⟨hRu.symm, hLu.symm⟩

/-- Explicit normal factorization of $r(e, u, f) : S e \to S f$ in $\mathbb{L}(S)$ from any
idempotents $g \le_{\mathcal{E}} e$ with $g \mathrel{\mathcal{R}} u$ and $h \in E(S)$ with
$h \mathrel{\mathcal{L}} u$. -/
theorem normalFactorization_rMor {e f g h u : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hg : IsIdempotentElem g) (hh : IsIdempotentElem h)
    (hu : e * u * f = u) (hge : g * e = g) (heg : e * g = g)
    (hRu : GreenR g u) (hLu : GreenL h u) :
    subLE (mkObj hg) (mkObj he) ∧
      ∃ hhf : subLE (mkObj hh) (mkObj hf),
        IsRetraction (rMor he hg g (by rw [heg, hg.eq])) ∧
        IsIso (rMor hg hh u
          (by rw [hg.mul_eq_right_of_greenRLE hRu.2, hh.mul_eq_left_of_greenLLE hLu.2])) ∧
        rMor he hf u hu =
          rMor he hg g (by rw [heg, hg.eq]) ≫
            rMor hg hh u
              (by rw [hg.mul_eq_right_of_greenRLE hRu.2, hh.mul_eq_left_of_greenLLE hLu.2]) ≫
            incl hhf := by
  have hhf : subLE (mkObj hh) (mkObj hf) := subLE_mkObj_of_greenL hf hh hu hLu
  refine ⟨subLE_mkObj_of_mul_eq_left hg he hge, hhf,
    isRetraction_rMor_of_mul_eq he hg hge heg, isIso_rMor_of_greenR_greenL hg hh hRu hLu, ?_⟩
  rw [incl_mkObj_eq_rMor hh hf hhf, rMor_comp_rMor, rMor_comp_rMor, rMor_eq_rMor_same_iff,
    hh.mul_eq_left_of_greenLLE hLu.2, hg.mul_eq_right_of_greenRLE hRu.2]

/-- Existence of idempotents $g \le_{\mathcal{E}} e$ with $g \mathrel{\mathcal{R}} u$ and
$h \in E(S)$ with $h \mathrel{\mathcal{L}} u$ witnesses `HasNormalFactorization (rMor he hf u hu)`.
-/
theorem hasNormalFactorization_rMor_of_greenR_greenL {e f g h u : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hg : IsIdempotentElem g) (hh : IsIdempotentElem h)
    (hu : e * u * f = u) (hge : g * e = g) (heg : e * g = g)
    (hRu : GreenR g u) (hLu : GreenL h u) : HasNormalFactorization (rMor he hf u hu) := by
  obtain ⟨-, hhf, hret, hiso, hfac⟩ := normalFactorization_rMor he hf hg hh hu hge heg hRu hLu
  exact ⟨mkObj hg, mkObj hh, _, _, hhf, hret, hiso, hfac⟩

end LeftIdealCat

end LeftIdealNormalFactorization

/-! ### 3. Principal Cone Characterization -/

section PrincipalConeCharacterization

private lemma greenLLE_cases {S : Type u} [Semigroup S] {x a : S} (h : GreenLLE x a) :
    x = a ∨ ∃ s : S, s * a = x := by
  rcases greenLLE_iff.mp h with ⟨_ | s, hw⟩
  · exact Or.inl (WithOne.coe_inj.mp ((one_mul _).symm.trans hw)).symm
  · exact Or.inr ⟨s, WithOne.coe_inj.mp ((WithOne.coe_mul s a).trans hw)⟩

private lemma greenRLE_cases {S : Type u} [Semigroup S] {x a : S} (h : GreenRLE x a) :
    x = a ∨ ∃ s : S, a * s = x := by
  rcases greenRLE_iff.mp h with ⟨_ | s, hw⟩
  · exact Or.inl (WithOne.coe_inj.mp ((mul_one _).symm.trans hw)).symm
  · exact Or.inr ⟨s, WithOne.coe_inj.mp ((WithOne.coe_mul a s).trans hw)⟩

private lemma exists_idem_greenR_greenL {S : Type u} [Semigroup S] {e₀ a s w : S}
    (hsa : s * (e₀ * a) = a) (hw : e₀ * a * w = e₀) :
    ∃ (e : S) (_ : IsIdempotentElem e), GreenR e a ∧ GreenL e e₀ := by
  let e : S := s * e₀
  have haw : a * w = e := by rw [← hsa, mul_assoc, hw]
  have he₀e : e₀ * e = e₀ := by rw [← haw, ← mul_assoc, hw]
  have he : IsIdempotentElem e := isIdempotentElem_iff.mpr (by dsimp [e]; rw [mul_assoc, he₀e])
  have hea : e * a = a := by dsimp [e]; rw [mul_assoc, hsa]
  exact ⟨e, he, ⟨haw ▸ greenRLE_mul_right a w, hea ▸ greenRLE_mul_right e a⟩,
    ⟨greenLLE_mul_left s e₀, he₀e ▸ greenLLE_mul_left e₀ e⟩⟩

variable {S : Type u} [Semigroup S] [IsRegularSemigroup S]

/-- For an element $a$ of a regular semigroup $S$, an idempotent $f \mathrel{\mathcal{L}} a$, and
any idempotent $e \in E(S)$, the component of the principal cone $r^a$ at $S e$ transported along
the vertex equality $S a = S f$ equals $r(e, e a, f)$. -/
theorem principalCone_app_mkObj_eq_rMor {a e f : S} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hLf : GreenL f a) :
    (principalCone a).app (LeftIdealCat.mkObj he) ≫
        eqToHom ((principalCone_vertex a).trans
          (LeftIdealCat.idealObj_eq_mkObj_of_greenL hf hLf.symm)) =
      LeftIdealCat.rMor he hf (e * a) (by
        calc e * (e * a) * f = (e * e) * (a * f) := by simp only [mul_assoc]
          _ = e * a := by rw [he.eq, hf.mul_eq_left_of_greenLLE hLf.2]) :=
  LeftIdealCat.Hom.ext_val fun x ↦ by
    rw [LeftIdealCat.comp_toFun, LeftIdealCat.eqToHom_toFun_coe, principalCone_app_toFun_coe,
      LeftIdealCat.rMor_toFun_coe, ← mul_assoc,
      he.mul_eq_left_of_greenLLE (mem_leftPrincipalIdeal_iff.mp x.2)]

/-- Isomorphism locus characterization for a principal cone $r^a \in \widehat{\mathbb{L}(S)}$:
$I \in M_{r^a}$ if and only if $I = S e$ for some idempotent $e \in E(S)$ with
$e \mathrel{\mathcal{R}} a$. -/
theorem mem_isoSet_principalCone_iff {a : S} {I : LeftIdealCat S} :
    I ∈ (principalCone a).isoSet ↔
      ∃ (e : S) (he : IsIdempotentElem e), GreenR e a ∧ I = LeftIdealCat.mkObj he := by
  obtain ⟨f, hf, hLf⟩ := IsRegularSemigroup.isRegular.exists_isIdempotentElem_greenL a
  have hv : (principalCone a).vertex = LeftIdealCat.mkObj hf :=
    (principalCone_vertex a).trans (LeftIdealCat.idealObj_eq_mkObj_of_greenL hf hLf.symm)
  have haf : a * f = a := hf.mul_eq_left_of_greenLLE hLf.2
  constructor
  · -- Step 1: Identify `I = S e₀` and deduce Green's relations on `e₀ * a` from `IsIso`.
    intro hIso
    rw [Cone.mem_isoSet_iff] at hIso
    let e₀ := I.gen
    have he₀ : IsIdempotentElem e₀ := I.isIdempotentElem_gen
    have hI : I = LeftIdealCat.mkObj he₀ := I.mkObj_gen.symm
    have hIso₀ : IsIso ((principalCone a).app (LeftIdealCat.mkObj he₀)) := hI ▸ hIso
    have hu₀ : e₀ * (e₀ * a) * f = e₀ * a := by rw [← mul_assoc, he₀.eq, mul_assoc, haf]
    have happ_eq : (principalCone a).app (LeftIdealCat.mkObj he₀) ≫ eqToHom hv =
        LeftIdealCat.rMor he₀ hf (e₀ * a) hu₀ :=
      principalCone_app_mkObj_eq_rMor he₀ hf hLf
    have hIso_r₀ : IsIso (LeftIdealCat.rMor he₀ hf (e₀ * a) hu₀) := by
      rw [← happ_eq]
      exact IsIso.comp_isIso
    obtain ⟨hRe₀, hLf₀⟩ := (LeftIdealCat.isIso_rMor_iff he₀ hf hu₀).mp hIso_r₀
    have hLa : GreenL (e₀ * a) a := hLf₀.trans hLf
    -- Step 2: Construct `e ∈ E(S)` with `e ℛ a` and `e ℒ e₀` (so `S e₀ = S e`).
    rcases greenLLE_cases hLa.2 with ha_eq | ⟨s, hsa⟩
    · exact ⟨e₀, he₀, ha_eq.symm ▸ hRe₀.symm, hI⟩
    · obtain ⟨w, hw⟩ : ∃ w : S, (e₀ * a) * w = e₀ :=
        (greenRLE_cases hRe₀.2).elim (fun h ↦ ⟨e₀, h ▸ he₀.eq⟩) id
      obtain ⟨e, he, hRea, hLee₀⟩ := exists_idem_greenR_greenL hsa hw
      exact ⟨e, he, hRea, hI.trans ((LeftIdealCat.mkObj_eq_mkObj_iff he₀ he).mpr hLee₀.symm)⟩
  · -- Step 3: Conversely, express `(principalCone a).app (mkObj he)` via `rMor he hf a hu`.
    rintro ⟨e, he, hRea, rfl⟩
    rw [Cone.mem_isoSet_iff]
    have hu : e * a * f = a := by rw [he.mul_eq_right_of_greenRLE hRea.2, haf]
    have hIso_r : IsIso (LeftIdealCat.rMor he hf a hu) :=
      (LeftIdealCat.isIso_rMor_iff he hf hu).mpr ⟨hRea.symm, hLf.symm⟩
    have happ_eq : (principalCone a).app (LeftIdealCat.mkObj he) =
        LeftIdealCat.rMor he hf a hu ≫ eqToHom hv.symm :=
      LeftIdealCat.Hom.ext_val fun x ↦ by
        rw [LeftIdealCat.comp_toFun, LeftIdealCat.eqToHom_toFun_coe, LeftIdealCat.rMor_toFun_coe,
          principalCone_app_toFun_coe]
    rw [happ_eq]
    exact IsIso.comp_isIso

/-- Set equality form of the isomorphism locus $M_{r^a}$ of a principal cone. -/
theorem isoSet_principalCone (a : S) :
    (principalCone a).isoSet =
      {I : LeftIdealCat S |
        ∃ (e : S) (he : IsIdempotentElem e), GreenR e a ∧ I = LeftIdealCat.mkObj he} :=
  Set.ext fun _ ↦ mem_isoSet_principalCone_iff

/-- A principal cone $r^a \in \widehat{\mathbb{L}(S)}$ of a regular semigroup $S$ is idempotent
if and only if $a \in E(S)$. -/
@[simp, grind =] theorem isIdempotentElem_principalCone_iff {a : S} :
    IsIdempotentElem (principalCone a) ↔ IsIdempotentElem a := by
  refine ⟨fun h ↦ ?_, isIdempotentElem_principalCone⟩
  have hvertex := isIdempotentElem_cone_iff.mp h
  let xa : (principalCone a).vertex.carrier :=
    ⟨a, mem_leftPrincipalIdeal_iff.mpr (GreenLLE.refl a)⟩
  exact congrArg Subtype.val (congrFun (congrArg LeftIdealCat.Hom.toFun hvertex) xa)

end PrincipalConeCharacterization

/-! ### 4. Fullness and Faithfulness of `NormalCatIso` -/

section NormalCatIsoFullFaithful

/-- The forward functor of any `NormalCatIso` is full. -/
theorem NormalCatIso.full_functor {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] [SubobjectCategory C] [SubobjectCategory D]
    (e : NormalCatIso C D) : e.functor.Full where
  map_surjective {a b} g := by
    refine ⟨eqToHom (e.inv_obj_functor a).symm ≫ e.inverse.map g ≫
      eqToHom (e.inv_obj_functor b), ?_⟩
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact e.functor_map_inv g

/-- The forward functor of any `NormalCatIso` is faithful. -/
theorem NormalCatIso.faithful_functor {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] [SubobjectCategory C] [SubobjectCategory D]
    (e : NormalCatIso C D) : e.functor.Faithful where
  map_injective {_ _} f g hfg := by
    rw [← e.inv_map_functor f, ← e.inv_map_functor g, hfg]

end NormalCatIsoFullFaithful

end Semigroup
