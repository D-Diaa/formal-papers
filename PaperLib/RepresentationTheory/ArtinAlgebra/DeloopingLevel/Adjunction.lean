module

public import PaperLib.CategoryTheory.Localization.ObjectProperty.Approximation
public import PaperLib.RepresentationTheory.ArtinAlgebra.DeloopingLevel.Defs

/-!
# Left Projective Approximations, Algebraic Suspension Adjunction, and Gélinas's Criterion

Over a two-sided Noetherian ring `A` (`[IsNoetherianRing A] [IsNoetherianRing Aᵐᵒᵖ]`), the loop
(syzygy) endofunctor `Ω = stableModuleLoop A` on `stableModuleCategory A` is rarely an equivalence
when `A` is not self-injective, yet it always admits an additive **left adjoint**
`Σ = PaperLib.FGModuleCat.stableModuleSuspension A` (Gélinas, *The depth, the delooping level and
the finitistic dimension*, Adv. Math. **394** (2022), 108052, Section 1). Specifically, for any
finitely generated right `A`-module `X`, its dual `Hom_A(X, A_A)` is a finitely generated left
`A`-module because `A` is left Noetherian; choosing finite left `A`-generators `φ₁, …, φᵣ` yields a
**left projective approximation** `ι_X : X ⟶ A^r` (i.e.
`(CategoryTheory.isProjective _).IsLeftApproximation ι_X`), whose cokernel `C_X = coker(ι_X)`
represents `Σ [X]` in `stableModuleCategory A` with a canonical Hom-bijection
`Hom([C_X], Z) ≃ Hom([X], Ω Z)` natural in `Z`.

Iterating the adjunction `Σ ⊣ Ω` yields `Σ^(n + 1) ⊣ Ω^(n + 1)` and proves **Gélinas's Theorem
1.10**: for every `M : FGModuleCat Aᵐᵒᵖ` and `n : ℕ`, `dell M ≤ n` if and only if `Ω^n [M]` is a
retract in `stableModuleCategory A` of the single canonical test object `Ω^(n + 1) Σ^(n + 1) Ω^n
[M]`, eliminating the existential quantifier over all finitely generated modules `N`.

## Main definitions

- `PaperLib.CategoryTheory.Adjunction.retractRightLeft`: for any adjunction `L ⊣ R`, a retract
  of `R.obj W` factors through the unit `adj.unit.app Z : Z ⟶ R.obj (L.obj Z)`.
- `PaperLib.FGModuleCat.stableModuleSuspension`,
  `PaperLib.FGModuleCat.stableModuleSuspensionAdjunction`,
  `PaperLib.FGModuleCat.instAdditiveStableModuleSuspension`: the additive algebraic suspension
  functor `Σ : stableModuleCategory A ⥤ stableModuleCategory A` and the adjunction `Σ ⊣ Ω`.
- `PaperLib.FGModuleCat.stableModuleSuspensionObjIso`,
  `PaperLib.FGModuleCat.loopSuspensionObjIso`,
  `PaperLib.FGModuleCat.loopSuspensionObjIsoRange`: for any left projective approximation sequence
  `X --ι--> Q --π--> C --> 0`, canonical stable isomorphisms `Σ [X] ≅ [C]` and `Ω Σ [X] ≅ [im ι]`.

## Main results

- `PaperLib.CategoryTheory.Adjunction.nonempty_retract_obj_right_iff`: for any adjunction `L ⊣ R`,
  `Z` is a retract of `R.obj W` for some `W` if and only if `Z` is a retract of `R.obj (L.obj Z)`.
- `PaperLib.FGModuleCat.isLeftApproximation_isProjective_of_regular`: reduction of the left
  projective approximation property `(CategoryTheory.isProjective _).IsLeftApproximation ι` in
  `FGModuleCat Aᵐᵒᵖ` to morphisms into the rank-one regular module `FGModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ`.
- `PaperLib.FGModuleCat.exists_leftProjectiveApproximation`: over a left Noetherian ring `A`, every
  finitely generated right `A`-module admits a left projective approximation into a finite free
  module.
- `PaperLib.FGModuleCat.deloopingLevel_le_natCast_iff_retract_loop_suspension`,
  `PaperLib.FGModuleCat.deloopingLevel_eq_zero_iff_retract_loop_suspension`: Gélinas's Theorem 1.10
  characterizing `dell M ≤ n` (and `dell M = 0`) by a single canonical unit retract.

## References

- V. Gélinas, *The depth, the delooping level and the finitistic dimension*, Adv. Math. **394**
  (2022), 108052, doi:10.1016/j.aim.2021.108052.
- M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  University Press, 1995, doi:10.1017/cbo9780511623608.
- D. Happel, *Triangulated Categories in the Representation of Finite Dimensional Algebras*,
  Cambridge University Press, 1988, doi:10.1017/cbo9780511629228.
-/

public section

universe u v₁ v₂ u₁ u₂

namespace PaperLib

/-! ### 1. Universal retract witness for an adjunction -/

namespace CategoryTheory.Adjunction

open _root_.CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {L : C ⥤ D} {R : D ⥤ C}

/-- Given an adjunction `adj : L ⊣ R`, any retract `Z` of `R.obj W` factors through the adjunction
unit `adj.unit.app Z : Z ⟶ R.obj (L.obj Z)`, exhibiting `Z` as a retract of `R.obj (L.obj Z)`. -/
@[expose, simps]
def retractRightLeft (adj : L ⊣ R) {Z : C} {W : D} (h : Retract Z (R.obj W)) :
    Retract Z (R.obj (L.obj Z)) where
  i := adj.unit.app Z
  r := R.map ((adj.homEquiv Z W).symm h.i) ≫ h.r
  retract := by
    rw [← Category.assoc, ← adj.homEquiv_unit, Equiv.apply_symm_apply, h.retract]

/-- Under an adjunction `adj : L ⊣ R`, an object `Z : C` is a retract of `R.obj W` for some `W : D`
if and only if `Z` is a retract of `R.obj (L.obj Z)`. -/
theorem nonempty_retract_obj_right_iff (adj : L ⊣ R) (Z : C) :
    (∃ W : D, Nonempty (Retract Z (R.obj W))) ↔ Nonempty (Retract Z (R.obj (L.obj Z))) :=
  ⟨fun ⟨_, ⟨h⟩⟩ ↦ ⟨retractRightLeft adj h⟩, fun ⟨h⟩ ↦ ⟨L.obj Z, ⟨h⟩⟩⟩

end CategoryTheory.Adjunction

/-! ### 2. Left projective approximations of finitely generated right modules -/

namespace FGModuleCat

open _root_.CategoryTheory _root_.CategoryTheory.Limits MulOpposite TauCeti TauCeti.FGModuleCat
open PaperLib.CategoryTheory.ObjectProperty (IsLeftApproximation)

section LeftProjectiveApprox

variable {A : Type u} [Ring A]

/-- To verify `IsLeftApproximation (CategoryTheory.isProjective (FGModuleCat.{u} Aᵐᵒᵖ)) ι` for a
morphism `ι : X ⟶ Q` with `Projective Q`, it suffices that every morphism
`f : X ⟶ FGModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ` into the rank-one free right `A`-module factors through `ι`.
-/
theorem isLeftApproximation_isProjective_of_regular {X Q : _root_.FGModuleCat.{u} Aᵐᵒᵖ}
    (ι : X ⟶ Q) [Projective Q]
    (hreg : ∀ f : X ⟶ _root_.FGModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ,
      ∃ g : Q ⟶ _root_.FGModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ, ι ≫ g = f) :
    IsLeftApproximation (_root_.CategoryTheory.isProjective (_root_.FGModuleCat.{u} Aᵐᵒᵖ)) ι := by
  refine ⟨inferInstance, fun P hP f ↦ ?_⟩
  have : Projective P := hP
  obtain ⟨m, pLin, hp⟩ := Module.Finite.exists_fin' Aᵐᵒᵖ P
  let F : _root_.FGModuleCat.{u} Aᵐᵒᵖ := _root_.FGModuleCat.of Aᵐᵒᵖ (Fin m → Aᵐᵒᵖ)
  let p : F ⟶ P := _root_.FGModuleCat.ofHom pLin
  have : Epi p := ConcreteCategory.epi_of_surjective p hp
  let s : P ⟶ F := Projective.factorThru (𝟙 P) p
  have hs : s ≫ p = 𝟙 P := Projective.factorThru_comp (𝟙 P) p
  let proj (k : Fin m) : F ⟶ _root_.FGModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ :=
    _root_.FGModuleCat.ofHom (LinearMap.proj k)
  choose g hg using fun k : Fin m ↦ hreg (f ≫ s ≫ proj k)
  let G : Q ⟶ F := _root_.FGModuleCat.ofHom (LinearMap.pi fun k ↦ (g k).hom.hom)
  have hιG : ι ≫ G = f ≫ s := by
    ext x k
    change (g k).hom.hom (ι.hom.hom x) = (f ≫ s ≫ proj k).hom.hom x
    exact congrArg (fun φ : X ⟶ _root_.FGModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ ↦ φ.hom.hom x) (hg k)
  exact ⟨G ≫ p, by rw [← Category.assoc, hιG, Category.assoc, hs, Category.comp_id]⟩

private def opOpRingEquiv (R : Type u) [Ring R] : R ≃+* (Rᵐᵒᵖ)ᵐᵒᵖ where
  toFun a := op (op a)
  invFun z := z.unop.unop
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private def unopLinearEquiv (R : Type u) [Ring R] : Rᵐᵒᵖ ≃ₗ[Rᵐᵒᵖ] R where
  toFun s := s.unop
  invFun r := op r
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Over a left Noetherian ring `A`, every finitely generated right `A`-module `X` admits a left
projective approximation `ι : X ⟶ Q` into a finitely generated free right `A`-module `Q`. -/
theorem exists_leftProjectiveApproximation [IsNoetherianRing A]
    (X : _root_.FGModuleCat.{u} Aᵐᵒᵖ) :
    ∃ (Q : _root_.FGModuleCat.{u} Aᵐᵒᵖ) (ι : X ⟶ Q),
      IsLeftApproximation (_root_.CategoryTheory.isProjective
        (_root_.FGModuleCat.{u} Aᵐᵒᵖ)) ι := by
  let R := Aᵐᵒᵖ
  have hNoeth : IsNoetherianRing Rᵐᵒᵖ :=
    isNoetherianRing_of_ringEquiv A (opOpRingEquiv A)
  have hFinR : Module.Finite Rᵐᵒᵖ R :=
    Module.Finite.equiv (unopLinearEquiv R)
  obtain ⟨d, p, hp⟩ := Module.Finite.exists_fin' R X
  let emb : (X →ₗ[R] R) →ₗ[Rᵐᵒᵖ] (Fin d → R) :=
    { toFun := fun φ k ↦ φ (p (Pi.single k 1))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker : LinearMap.ker emb = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro φ₁ φ₂ hEq
    ext x
    obtain ⟨v, rfl⟩ := hp x
    have hv : v = ∑ k : Fin d, v k • Pi.single k (1 : R) := by
      funext j
      simp [Pi.single_apply]
    rw [hv, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]
    exact congrArg (v k • ·) (congrFun hEq k)
  have hNoethDual : IsNoetherian Rᵐᵒᵖ (X →ₗ[R] R) := isNoetherian_of_ker_bot emb hker
  obtain ⟨r, Φ, hΦ⟩ := Module.Finite.exists_fin' Rᵐᵒᵖ (X →ₗ[R] R)
  let φ (i : Fin r) : X →ₗ[R] R := Φ (Pi.single i 1)
  let Q : _root_.FGModuleCat.{u} R := _root_.FGModuleCat.of R (Fin r → R)
  have : Projective Q := _root_.FGModuleCat.projective_of_free R Q
  let ι : X ⟶ Q := _root_.FGModuleCat.ofHom (LinearMap.pi φ)
  refine ⟨Q, ι, isLeftApproximation_isProjective_of_regular ι fun f ↦ ?_⟩
  obtain ⟨c, hc⟩ := hΦ f.hom.hom
  have hcSum : c = ∑ i : Fin r, c i • Pi.single i (1 : Rᵐᵒᵖ) := by
    funext j
    simp [Pi.single_apply]
  let gLin : (Fin r → R) →ₗ[R] R :=
    { toFun := fun w ↦ ∑ i : Fin r, c i • w i
      map_add' := fun w₁ w₂ ↦ by simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun s w ↦ by
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact smul_comm (c i) s (w i) }
  refine ⟨_root_.FGModuleCat.ofHom gLin, ?_⟩
  ext x
  change ∑ i : Fin r, c i • φ i x = f.hom.hom x
  have hΦc : Φ c x = ∑ i : Fin r, c i • φ i x := by
    conv_lhs => rw [hcSum, map_sum]
    simp [φ, LinearMap.sum_apply]
  rw [← hΦc, hc]

end LeftProjectiveApprox

/-! ### 3. The algebraic suspension functor `Σ` and the adjunction `Σ ⊣ Ω` -/

section ExactDesc

variable {A : Type u} [Ring A]

private theorem comp_eq_zero_of_range_eq_ker {X Q C : _root_.FGModuleCat.{u} Aᵐᵒᵖ}
    {ι : X ⟶ Q} {π : Q ⟶ C} (hex : LinearMap.range ι.hom.hom = LinearMap.ker π.hom.hom) :
    ι ≫ π = 0 := by
  ext x
  change π.hom.hom (ι.hom.hom x) = 0
  rw [← LinearMap.mem_ker, ← hex]
  exact LinearMap.mem_range_self _ x

private theorem exists_desc_of_exact_surjective {X Q C W : _root_.FGModuleCat.{u} Aᵐᵒᵖ}
    {ι : X ⟶ Q} {π : Q ⟶ C} (hex : LinearMap.range ι.hom.hom = LinearMap.ker π.hom.hom)
    (hπ : Function.Surjective π.hom.hom) (f : Q ⟶ W) (hf : ι ≫ f = 0) :
    ∃ u : C ⟶ W, π ≫ u = f := by
  have hle : LinearMap.ker π.hom.hom ≤ LinearMap.ker f.hom.hom := by
    rw [← hex]
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    exact congrArg (fun φ : X ⟶ W ↦ φ.hom.hom x) hf
  let e : (Q ⧸ LinearMap.ker π.hom.hom) ≃ₗ[Aᵐᵒᵖ] C :=
    LinearMap.quotKerEquivOfSurjective π.hom.hom hπ
  let uLin : C →ₗ[Aᵐᵒᵖ] W :=
    ((LinearMap.ker π.hom.hom).liftQ f.hom.hom hle) ∘ₗ e.symm.toLinearMap
  refine ⟨_root_.FGModuleCat.ofHom uLin, ?_⟩
  ext q
  change uLin (π.hom.hom q) = f.hom.hom q
  have hq : e.symm (π.hom.hom q) = Submodule.Quotient.mk q := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  simp [uLin, hq]

end ExactDesc

section StableSuspension

variable {A : Type u} [Ring A] [IsNoetherianRing Aᵐᵒᵖ]

private abbrev enoughProj (R : Type u) [Ring R] [IsNoetherianRing Rᵐᵒᵖ] :
    (ExactStructure.abelian (_root_.FGModuleCat.{u} Rᵐᵒᵖ)).EnoughProjectives :=
  ExactStructure.abelian_enoughProjectives (A := _root_.FGModuleCat.{u} Rᵐᵒᵖ)

/-- Two morphisms `u : C ⟶ Y` and `v : X ⟶ Ω₀ Y` are related across an approximation sequence
`X --ι--> Q --π--> C` and the chosen loop presentation `0 ⟶ Ω₀ Y ⟶ P_Y ⟶ Y ⟶ 0` when some middle
map `b : Q ⟶ P_Y` makes both squares commute. -/
private def RelApprox {X Q C : _root_.FGModuleCat.{u} Aᵐᵒᵖ} (ι : X ⟶ Q) (π : Q ⟶ C)
    (Y : _root_.FGModuleCat.{u} Aᵐᵒᵖ) (u : C ⟶ Y) (v : X ⟶ (enoughProj A).loopObj Y) : Prop :=
  ∃ b : Q ⟶ (enoughProj A).loopProjective Y,
    b ≫ (enoughProj A).loopDeflation Y = π ≫ u ∧
      v ≫ (enoughProj A).loopInflation Y = ι ≫ b

private theorem relApprox_exists_right {X Q C : _root_.FGModuleCat.{u} Aᵐᵒᵖ}
    {ι : X ⟶ Q} {π : Q ⟶ C}
    (hι : IsLeftApproximation
      (_root_.CategoryTheory.isProjective (_root_.FGModuleCat.{u} Aᵐᵒᵖ)) ι)
    (hex : LinearMap.range ι.hom.hom = LinearMap.ker π.hom.hom)
    (Y : _root_.FGModuleCat.{u} Aᵐᵒᵖ) (u : C ⟶ Y) :
    ∃ v : X ⟶ (enoughProj A).loopObj Y, RelApprox ι π Y u v := by
  have : Projective Q := hι.prop
  let PY := (enoughProj A).projectivePresentation Y
  let hkc :=
    (ExactStructure.abelian (_root_.FGModuleCat.{u} Aᵐᵒᵖ)).isKernelCokernelPair _ PY.conflation
  have : Epi ((enoughProj A).loopDeflation Y) := hkc.epi_g
  let b : Q ⟶ (enoughProj A).loopProjective Y :=
    Projective.factorThru (π ≫ u) ((enoughProj A).loopDeflation Y)
  have hb : b ≫ (enoughProj A).loopDeflation Y = π ≫ u :=
    Projective.factorThru_comp (π ≫ u) ((enoughProj A).loopDeflation Y)
  have hzero : (ι ≫ b) ≫ (enoughProj A).loopDeflation Y = 0 := by
    rw [Category.assoc, hb, ← Category.assoc, comp_eq_zero_of_range_eq_ker hex, zero_comp]
  exact ⟨hkc.lift (ι ≫ b) hzero, b, hb, hkc.lift_f (ι ≫ b) hzero⟩

private theorem relApprox_exists_left {X Q C : _root_.FGModuleCat.{u} Aᵐᵒᵖ}
    {ι : X ⟶ Q} {π : Q ⟶ C}
    (hι : IsLeftApproximation
      (_root_.CategoryTheory.isProjective (_root_.FGModuleCat.{u} Aᵐᵒᵖ)) ι)
    (hex : LinearMap.range ι.hom.hom = LinearMap.ker π.hom.hom)
    (hπ : Function.Surjective π.hom.hom)
    (Y : _root_.FGModuleCat.{u} Aᵐᵒᵖ) (v : X ⟶ (enoughProj A).loopObj Y) :
    ∃ u : C ⟶ Y, RelApprox ι π Y u v := by
  have hPY : Projective ((enoughProj A).loopProjective Y) :=
    (ExactStructure.abelian_isProjective_iff _).mp ((enoughProj A).isProjective_loopProjective Y)
  obtain ⟨b, hb⟩ := hι.exists_comp_eq hPY (v ≫ (enoughProj A).loopInflation Y)
  have hzero : ι ≫ (b ≫ (enoughProj A).loopDeflation Y) = 0 := by
    rw [← Category.assoc, hb, Category.assoc, (enoughProj A).loopInflation_comp_loopDeflation,
      comp_zero]
  obtain ⟨u, hu⟩ := exists_desc_of_exact_surjective hex hπ (b ≫ (enoughProj A).loopDeflation Y)
    hzero
  exact ⟨u, b, hu.symm, hb.symm⟩

private theorem relApprox_map_eq_zero_iff {X Q C : _root_.FGModuleCat.{u} Aᵐᵒᵖ}
    {ι : X ⟶ Q} {π : Q ⟶ C}
    (hι : IsLeftApproximation
      (_root_.CategoryTheory.isProjective (_root_.FGModuleCat.{u} Aᵐᵒᵖ)) ι)
    (hex : LinearMap.range ι.hom.hom = LinearMap.ker π.hom.hom)
    (hπ : Function.Surjective π.hom.hom)
    {Y : _root_.FGModuleCat.{u} Aᵐᵒᵖ} {u : C ⟶ Y} {v : X ⟶ (enoughProj A).loopObj Y}
    (hrel : RelApprox ι π Y u v) :
    (stableModuleFunctor A).map u = 0 ↔ (stableModuleFunctor A).map v = 0 := by
  obtain ⟨b, hb, hv⟩ := hrel
  have hQ : Projective Q := hι.prop
  have hPY : Projective ((enoughProj A).loopProjective Y) :=
    (ExactStructure.abelian_isProjective_iff _).mp ((enoughProj A).isProjective_loopProjective Y)
  let PY := (enoughProj A).projectivePresentation Y
  let hkc :=
    (ExactStructure.abelian (_root_.FGModuleCat.{u} Aᵐᵒᵖ)).isKernelCokernelPair _ PY.conflation
  have : Mono ((enoughProj A).loopInflation Y) := hkc.mono_f
  have : Epi ((enoughProj A).loopDeflation Y) := hkc.epi_g
  have : Epi π := ConcreteCategory.epi_of_surjective π hπ
  constructor
  · intro hu
    rw [stableModuleFunctor_map_eq_zero_iff_exists_lift ((enoughProj A).loopDeflation Y)] at hu
    obtain ⟨s, hs⟩ := hu
    have hker : (b - π ≫ s) ≫ (enoughProj A).loopDeflation Y = 0 := by
      rw [Preadditive.sub_comp, hb, Category.assoc, hs, sub_self]
    let t : Q ⟶ (enoughProj A).loopObj Y := hkc.lift (b - π ≫ s) hker
    have ht : t ≫ (enoughProj A).loopInflation Y = b - π ≫ s := hkc.lift_f _ hker
    have hvt : v = ι ≫ t := by
      rw [← cancel_mono ((enoughProj A).loopInflation Y), hv, Category.assoc, ht,
        Preadditive.comp_sub, ← Category.assoc, comp_eq_zero_of_range_eq_ker hex, zero_comp,
        sub_zero]
    exact (stableModuleFunctor_map_eq_zero_iff v).mpr ⟨Q, hQ, ι, t, hvt⟩
  · intro hv0
    obtain ⟨P₀, hP₀, i₀, r₀, rfl⟩ := (stableModuleFunctor_map_eq_zero_iff v).mp hv0
    obtain ⟨h, hh⟩ := hι.exists_comp_eq hP₀ i₀
    let t : Q ⟶ (enoughProj A).loopObj Y := h ≫ r₀
    have hιt : ι ≫ t = i₀ ≫ r₀ := by rw [← Category.assoc, hh]
    have hzero : ι ≫ (b - t ≫ (enoughProj A).loopInflation Y) = 0 := by
      rw [Preadditive.comp_sub, ← Category.assoc, hιt, ← hv, sub_self]
    obtain ⟨s, hs⟩ := exists_desc_of_exact_surjective hex hπ
      (b - t ≫ (enoughProj A).loopInflation Y) hzero
    have hus : u = s ≫ (enoughProj A).loopDeflation Y := by
      rw [← cancel_epi π, ← hb, ← Category.assoc, hs, Preadditive.sub_comp, Category.assoc,
        (enoughProj A).loopInflation_comp_loopDeflation, comp_zero, sub_zero]
    exact (stableModuleFunctor_map_eq_zero_iff u).mpr
      ⟨(enoughProj A).loopProjective Y, hPY, s, (enoughProj A).loopDeflation Y, hus⟩

private theorem relApprox_sub {X Q C Y : _root_.FGModuleCat.{u} Aᵐᵒᵖ} {ι : X ⟶ Q} {π : Q ⟶ C}
    {u₁ u₂ : C ⟶ Y} {v₁ v₂ : X ⟶ (enoughProj A).loopObj Y}
    (h₁ : RelApprox ι π Y u₁ v₁) (h₂ : RelApprox ι π Y u₂ v₂) :
    RelApprox ι π Y (u₁ - u₂) (v₁ - v₂) := by
  obtain ⟨b₁, hb₁, hv₁⟩ := h₁
  obtain ⟨b₂, hb₂, hv₂⟩ := h₂
  refine ⟨b₁ - b₂, ?_, ?_⟩
  · rw [Preadditive.sub_comp, Preadditive.comp_sub, hb₁, hb₂]
  · rw [Preadditive.sub_comp, Preadditive.comp_sub, hv₁, hv₂]

private theorem relApprox_add {X Q C Y : _root_.FGModuleCat.{u} Aᵐᵒᵖ} {ι : X ⟶ Q} {π : Q ⟶ C}
    {u₁ u₂ : C ⟶ Y} {v₁ v₂ : X ⟶ (enoughProj A).loopObj Y}
    (h₁ : RelApprox ι π Y u₁ v₁) (h₂ : RelApprox ι π Y u₂ v₂) :
    RelApprox ι π Y (u₁ + u₂) (v₁ + v₂) := by
  obtain ⟨b₁, hb₁, hv₁⟩ := h₁
  obtain ⟨b₂, hb₂, hv₂⟩ := h₂
  refine ⟨b₁ + b₂, ?_, ?_⟩
  · rw [Preadditive.add_comp, Preadditive.comp_add, hb₁, hb₂]
  · rw [Preadditive.add_comp, Preadditive.comp_add, hv₁, hv₂]

private theorem relApprox_map_eq_iff {X Q C Y : _root_.FGModuleCat.{u} Aᵐᵒᵖ}
    {ι : X ⟶ Q} {π : Q ⟶ C}
    (hι : IsLeftApproximation
      (_root_.CategoryTheory.isProjective (_root_.FGModuleCat.{u} Aᵐᵒᵖ)) ι)
    (hex : LinearMap.range ι.hom.hom = LinearMap.ker π.hom.hom)
    (hπ : Function.Surjective π.hom.hom)
    {u₁ u₂ : C ⟶ Y} {v₁ v₂ : X ⟶ (enoughProj A).loopObj Y}
    (h₁ : RelApprox ι π Y u₁ v₁) (h₂ : RelApprox ι π Y u₂ v₂) :
    (stableModuleFunctor A).map u₁ = (stableModuleFunctor A).map u₂ ↔
      (stableModuleFunctor A).map v₁ = (stableModuleFunctor A).map v₂ := by
  rw [← sub_eq_zero, ← Functor.map_sub, ← sub_eq_zero (a := (stableModuleFunctor A).map v₁),
    ← Functor.map_sub]
  exact relApprox_map_eq_zero_iff hι hex hπ (relApprox_sub h₁ h₂)

private theorem relApprox_comp_right {X Q C Y Y' : _root_.FGModuleCat.{u} Aᵐᵒᵖ}
    {ι : X ⟶ Q} {π : Q ⟶ C} {u : C ⟶ Y} {v : X ⟶ (enoughProj A).loopObj Y}
    (hrel : RelApprox ι π Y u v) (g : Y ⟶ Y') :
    RelApprox ι π Y' (u ≫ g) (v ≫ (enoughProj A).loopMap g) := by
  obtain ⟨b, hb, hv⟩ := hrel
  refine ⟨b ≫ (enoughProj A).loopMiddleMap g, ?_, ?_⟩
  · rw [Category.assoc, (enoughProj A).loopMiddleMap_comp_loopDeflation, ← Category.assoc, hb,
      Category.assoc]
  · rw [Category.assoc, (enoughProj A).loopMap_comp_loopInflation, ← Category.assoc, hv,
      Category.assoc]

/-- Canonical Hom-equivalence `([C] ⟶ Z) ≃ ([X] ⟶ Ω Z)` in `stableModuleCategory A` attached to
any left projective approximation sequence `X --ι--> Q --π--> C --> 0`. -/
private noncomputable def approxHomEquiv {X Q C : _root_.FGModuleCat.{u} Aᵐᵒᵖ}
    {ι : X ⟶ Q} {π : Q ⟶ C}
    (hι : IsLeftApproximation
      (_root_.CategoryTheory.isProjective (_root_.FGModuleCat.{u} Aᵐᵒᵖ)) ι)
    (hex : LinearMap.range ι.hom.hom = LinearMap.ker π.hom.hom)
    (hπ : Function.Surjective π.hom.hom) (Z : stableModuleCategory A) :
    ((stableModuleFunctor A).obj C ⟶ Z) ≃
      ((stableModuleFunctor A).obj X ⟶ (stableModuleLoop A).obj Z) where
  toFun uBar :=
    let u : C ⟶ Z.as := ((stableModuleFunctor A).map_surjective uBar).choose
    let v : X ⟶ (enoughProj A).loopObj Z.as :=
      (relApprox_exists_right hι hex Z.as u).choose
    (stableModuleFunctor A).map v ≫
      eqToHom ((enoughProj A).stableLoop_obj_projectiveStableFunctor_obj Z.as).symm
  invFun vBar :=
    let v' : (stableModuleFunctor A).obj X ⟶
        (stableModuleFunctor A).obj ((enoughProj A).loopObj Z.as) :=
      vBar ≫ eqToHom ((enoughProj A).stableLoop_obj_projectiveStableFunctor_obj Z.as)
    let v : X ⟶ (enoughProj A).loopObj Z.as :=
      ((stableModuleFunctor A).map_surjective v').choose
    let u : C ⟶ Z.as := (relApprox_exists_left hι hex hπ Z.as v).choose
    (stableModuleFunctor A).map u
  left_inv uBar := by
    set u₁ : C ⟶ Z.as := ((stableModuleFunctor A).map_surjective uBar).choose
    have hu₁ : (stableModuleFunctor A).map u₁ = uBar :=
      ((stableModuleFunctor A).map_surjective uBar).choose_spec
    set v₁ : X ⟶ (enoughProj A).loopObj Z.as :=
      (relApprox_exists_right hι hex Z.as u₁).choose
    have hrel₁ : RelApprox ι π Z.as u₁ v₁ :=
      (relApprox_exists_right hι hex Z.as u₁).choose_spec
    set v' := ((stableModuleFunctor A).map v₁ ≫
      eqToHom ((enoughProj A).stableLoop_obj_projectiveStableFunctor_obj Z.as).symm) ≫
      eqToHom ((enoughProj A).stableLoop_obj_projectiveStableFunctor_obj Z.as)
    have hv' : v' = (stableModuleFunctor A).map v₁ := by simp [v']
    set v₂ : X ⟶ (enoughProj A).loopObj Z.as :=
      ((stableModuleFunctor A).map_surjective v').choose
    have hv₂ : (stableModuleFunctor A).map v₂ = (stableModuleFunctor A).map v₁ :=
      (((stableModuleFunctor A).map_surjective v').choose_spec).trans hv'
    set u₂ : C ⟶ Z.as := (relApprox_exists_left hι hex hπ Z.as v₂).choose
    have hrel₂ : RelApprox ι π Z.as u₂ v₂ :=
      (relApprox_exists_left hι hex hπ Z.as v₂).choose_spec
    exact ((relApprox_map_eq_iff hι hex hπ hrel₂ hrel₁).mpr hv₂).trans hu₁
  right_inv vBar := by
    set v' := vBar ≫ eqToHom ((enoughProj A).stableLoop_obj_projectiveStableFunctor_obj Z.as)
    set v₁ : X ⟶ (enoughProj A).loopObj Z.as :=
      ((stableModuleFunctor A).map_surjective v').choose
    have hv₁ : (stableModuleFunctor A).map v₁ = v' :=
      ((stableModuleFunctor A).map_surjective v').choose_spec
    set u₁ : C ⟶ Z.as := (relApprox_exists_left hι hex hπ Z.as v₁).choose
    have hrel₁ : RelApprox ι π Z.as u₁ v₁ :=
      (relApprox_exists_left hι hex hπ Z.as v₁).choose_spec
    set u₂ : C ⟶ Z.as :=
      ((stableModuleFunctor A).map_surjective ((stableModuleFunctor A).map u₁)).choose
    have hu₂ : (stableModuleFunctor A).map u₂ = (stableModuleFunctor A).map u₁ :=
      ((stableModuleFunctor A).map_surjective ((stableModuleFunctor A).map u₁)).choose_spec
    set v₂ : X ⟶ (enoughProj A).loopObj Z.as :=
      (relApprox_exists_right hι hex Z.as u₂).choose
    have hrel₂ : RelApprox ι π Z.as u₂ v₂ :=
      (relApprox_exists_right hι hex Z.as u₂).choose_spec
    have hv₂₁ : (stableModuleFunctor A).map v₂ = (stableModuleFunctor A).map v₁ :=
      (relApprox_map_eq_iff hι hex hπ hrel₂ hrel₁).mp hu₂
    change (stableModuleFunctor A).map v₂ ≫
      eqToHom ((enoughProj A).stableLoop_obj_projectiveStableFunctor_obj Z.as).symm = vBar
    rw [hv₂₁, hv₁]
    simp [v']

private theorem approxHomEquiv_apply_of_relApprox {X Q C : _root_.FGModuleCat.{u} Aᵐᵒᵖ}
    {ι : X ⟶ Q} {π : Q ⟶ C}
    (hι : IsLeftApproximation
      (_root_.CategoryTheory.isProjective (_root_.FGModuleCat.{u} Aᵐᵒᵖ)) ι)
    (hex : LinearMap.range ι.hom.hom = LinearMap.ker π.hom.hom)
    (hπ : Function.Surjective π.hom.hom) {Z : stableModuleCategory A}
    {u : C ⟶ Z.as} {v : X ⟶ (enoughProj A).loopObj Z.as}
    (hrel : RelApprox ι π Z.as u v) :
    approxHomEquiv hι hex hπ Z ((stableModuleFunctor A).map u) =
      (stableModuleFunctor A).map v ≫
        eqToHom ((enoughProj A).stableLoop_obj_projectiveStableFunctor_obj Z.as).symm := by
  dsimp only [approxHomEquiv]
  set u₀ := ((stableModuleFunctor A).map_surjective ((stableModuleFunctor A).map u)).choose
  have hu₀ : (stableModuleFunctor A).map u₀ = (stableModuleFunctor A).map u :=
    ((stableModuleFunctor A).map_surjective ((stableModuleFunctor A).map u)).choose_spec
  set v₀ := (relApprox_exists_right hι hex Z.as u₀).choose
  have hrel₀ : RelApprox ι π Z.as u₀ v₀ :=
    (relApprox_exists_right hι hex Z.as u₀).choose_spec
  have hv₀ : (stableModuleFunctor A).map v₀ = (stableModuleFunctor A).map v :=
    (relApprox_map_eq_iff hι hex hπ hrel₀ hrel).mp hu₀
  change (stableModuleFunctor A).map v₀ ≫ _ = _
  rw [hv₀]

private theorem approxHomEquiv_naturality_right {X Q C : _root_.FGModuleCat.{u} Aᵐᵒᵖ}
    {ι : X ⟶ Q} {π : Q ⟶ C}
    (hι : IsLeftApproximation
      (_root_.CategoryTheory.isProjective (_root_.FGModuleCat.{u} Aᵐᵒᵖ)) ι)
    (hex : LinearMap.range ι.hom.hom = LinearMap.ker π.hom.hom)
    (hπ : Function.Surjective π.hom.hom)
    (Z Z' : stableModuleCategory A) (gBar : Z ⟶ Z')
    (uBar : (stableModuleFunctor A).obj C ⟶ Z) :
    approxHomEquiv hι hex hπ Z' (uBar ≫ gBar) =
      approxHomEquiv hι hex hπ Z uBar ≫ (stableModuleLoop A).map gBar := by
  obtain ⟨u, rfl⟩ := (stableModuleFunctor A).map_surjective uBar
  obtain ⟨g, rfl⟩ := (stableModuleFunctor A).map_surjective gBar
  obtain ⟨v, hrel⟩ := relApprox_exists_right hι hex Z.as u
  rw [← (stableModuleFunctor A).map_comp,
    approxHomEquiv_apply_of_relApprox hι hex hπ hrel,
    approxHomEquiv_apply_of_relApprox hι hex hπ (relApprox_comp_right hrel g)]
  have hmap := (enoughProj A).stableLoop_map_projectiveStableFunctor_map g
  change _ = _ ≫ (enoughProj A).stableLoop.map ((stableModuleFunctor A).map g)
  rw [hmap]
  simp

private theorem approxHomEquiv_add {X Q C : _root_.FGModuleCat.{u} Aᵐᵒᵖ}
    {ι : X ⟶ Q} {π : Q ⟶ C}
    (hι : IsLeftApproximation
      (_root_.CategoryTheory.isProjective (_root_.FGModuleCat.{u} Aᵐᵒᵖ)) ι)
    (hex : LinearMap.range ι.hom.hom = LinearMap.ker π.hom.hom)
    (hπ : Function.Surjective π.hom.hom)
    (Z : stableModuleCategory A) (uBar₁ uBar₂ : (stableModuleFunctor A).obj C ⟶ Z) :
    approxHomEquiv hι hex hπ Z (uBar₁ + uBar₂) =
      approxHomEquiv hι hex hπ Z uBar₁ + approxHomEquiv hι hex hπ Z uBar₂ := by
  obtain ⟨u₁, rfl⟩ := (stableModuleFunctor A).map_surjective uBar₁
  obtain ⟨u₂, rfl⟩ := (stableModuleFunctor A).map_surjective uBar₂
  obtain ⟨v₁, h₁⟩ := relApprox_exists_right hι hex Z.as u₁
  obtain ⟨v₂, h₂⟩ := relApprox_exists_right hι hex Z.as u₂
  rw [← (stableModuleFunctor A).map_add,
    approxHomEquiv_apply_of_relApprox hι hex hπ h₁,
    approxHomEquiv_apply_of_relApprox hι hex hπ h₂,
    approxHomEquiv_apply_of_relApprox hι hex hπ (relApprox_add h₁ h₂),
    Functor.map_add, Preadditive.add_comp]

private theorem approxHomEquiv_symm_add {X Q C : _root_.FGModuleCat.{u} Aᵐᵒᵖ}
    {ι : X ⟶ Q} {π : Q ⟶ C}
    (hι : IsLeftApproximation
      (_root_.CategoryTheory.isProjective (_root_.FGModuleCat.{u} Aᵐᵒᵖ)) ι)
    (hex : LinearMap.range ι.hom.hom = LinearMap.ker π.hom.hom)
    (hπ : Function.Surjective π.hom.hom)
    (Z : stableModuleCategory A)
    (vBar₁ vBar₂ : (stableModuleFunctor A).obj X ⟶ (stableModuleLoop A).obj Z) :
    (approxHomEquiv hι hex hπ Z).symm (vBar₁ + vBar₂) =
      (approxHomEquiv hι hex hπ Z).symm vBar₁ + (approxHomEquiv hι hex hπ Z).symm vBar₂ := by
  apply (approxHomEquiv hι hex hπ Z).injective
  rw [Equiv.apply_symm_apply, approxHomEquiv_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end StableSuspension

section ChosenApproxData

variable (A : Type u) [Ring A] [IsNoetherianRing A]

private noncomputable def chosenApproxTarget (X : _root_.FGModuleCat.{u} Aᵐᵒᵖ) :
    _root_.FGModuleCat.{u} Aᵐᵒᵖ :=
  (exists_leftProjectiveApproximation X).choose

private noncomputable def chosenApproxMap (X : _root_.FGModuleCat.{u} Aᵐᵒᵖ) :
    X ⟶ chosenApproxTarget A X :=
  (exists_leftProjectiveApproximation X).choose_spec.choose

private theorem chosenApproxMap_spec (X : _root_.FGModuleCat.{u} Aᵐᵒᵖ) :
    IsLeftApproximation (_root_.CategoryTheory.isProjective (_root_.FGModuleCat.{u} Aᵐᵒᵖ))
      (chosenApproxMap A X) :=
  (exists_leftProjectiveApproximation X).choose_spec.choose_spec

private noncomputable def chosenApproxCoker (X : _root_.FGModuleCat.{u} Aᵐᵒᵖ) :
    _root_.FGModuleCat.{u} Aᵐᵒᵖ :=
  _root_.FGModuleCat.of Aᵐᵒᵖ
    (chosenApproxTarget A X ⧸ LinearMap.range (chosenApproxMap A X).hom.hom)

private noncomputable def chosenApproxProj (X : _root_.FGModuleCat.{u} Aᵐᵒᵖ) :
    chosenApproxTarget A X ⟶ chosenApproxCoker A X :=
  _root_.FGModuleCat.ofHom (LinearMap.range (chosenApproxMap A X).hom.hom).mkQ

private theorem chosenApprox_exact (X : _root_.FGModuleCat.{u} Aᵐᵒᵖ) :
    LinearMap.range (chosenApproxMap A X).hom.hom =
      LinearMap.ker (chosenApproxProj A X).hom.hom :=
  (Submodule.ker_mkQ (LinearMap.range (chosenApproxMap A X).hom.hom)).symm

private theorem chosenApproxProj_surjective (X : _root_.FGModuleCat.{u} Aᵐᵒᵖ) :
    Function.Surjective (chosenApproxProj A X).hom.hom :=
  Submodule.mkQ_surjective _

end ChosenApproxData

section ChosenSuspension

variable (A : Type u) [Ring A] [IsNoetherianRing A] [IsNoetherianRing Aᵐᵒᵖ]

private noncomputable def suspensionHomEquiv (W Z : stableModuleCategory A) :
    ((stableModuleFunctor A).obj (chosenApproxCoker A W.as) ⟶ Z) ≃
      (W ⟶ (stableModuleLoop A).obj Z) :=
  approxHomEquiv (chosenApproxMap_spec A W.as) (chosenApprox_exact A W.as)
    (chosenApproxProj_surjective A W.as) Z

private theorem suspensionHomEquiv_naturality (W Z Z' : stableModuleCategory A) (g : Z ⟶ Z')
    (h : (stableModuleFunctor A).obj (chosenApproxCoker A W.as) ⟶ Z) :
    suspensionHomEquiv A W Z' (h ≫ g) =
      suspensionHomEquiv A W Z h ≫ (stableModuleLoop A).map g :=
  approxHomEquiv_naturality_right (chosenApproxMap_spec A W.as) (chosenApprox_exact A W.as)
    (chosenApproxProj_surjective A W.as) Z Z' g h

/-- The **algebraic suspension** endofunctor `Σ` on `stableModuleCategory A` over a two-sided
Noetherian ring `A`, constructed as the left adjoint to `stableModuleLoop A` (`Ω`) via cokernels of
left projective approximations (Gélinas, Adv. Math. **394** (2022), 108052, Section 1). -/
noncomputable def stableModuleSuspension : stableModuleCategory A ⥤ stableModuleCategory A :=
  _root_.CategoryTheory.Adjunction.leftAdjointOfEquiv (G := stableModuleLoop A)
    (F_obj := fun W ↦ (stableModuleFunctor A).obj (chosenApproxCoker A W.as))
    (suspensionHomEquiv A) (suspensionHomEquiv_naturality A)

/-- The canonical adjunction `Σ ⊣ Ω` (`stableModuleSuspension A ⊣ stableModuleLoop A`) on the
projective stable module category over a two-sided Noetherian ring `A`. -/
noncomputable def stableModuleSuspensionAdjunction :
    stableModuleSuspension A ⊣ stableModuleLoop A :=
  _root_.CategoryTheory.Adjunction.adjunctionOfEquivLeft (G := stableModuleLoop A)
    (F_obj := fun W ↦ (stableModuleFunctor A).obj (chosenApproxCoker A W.as))
    (suspensionHomEquiv A) (suspensionHomEquiv_naturality A)

/-- `stableModuleSuspension A` is an additive functor. -/
noncomputable instance instAdditiveStableModuleSuspension :
    (stableModuleSuspension A).Additive where
  map_add {W W'} {f₁ f₂} := by
    dsimp only [stableModuleSuspension, _root_.CategoryTheory.Adjunction.leftAdjointOfEquiv_map,
      suspensionHomEquiv]
    rw [Preadditive.add_comp, approxHomEquiv_symm_add]
    rfl

variable {A}

/-- For **any** left projective approximation `ι : X ⟶ Q` and exact sequence
`X --ι--> Q --π--> C --> 0` in `FGModuleCat Aᵐᵒᵖ`, `(stableModuleSuspension A).obj [X]` is
canonically isomorphic to `[C]` in `stableModuleCategory A`. -/
noncomputable def stableModuleSuspensionObjIso {X Q C : _root_.FGModuleCat.{u} Aᵐᵒᵖ}
    (ι : X ⟶ Q) (π : Q ⟶ C)
    (hι : IsLeftApproximation
      (_root_.CategoryTheory.isProjective (_root_.FGModuleCat.{u} Aᵐᵒᵖ)) ι)
    (hex : LinearMap.range ι.hom.hom = LinearMap.ker π.hom.hom)
    (hπ : Function.Surjective π.hom.hom) :
    (stableModuleSuspension A).obj ((stableModuleFunctor A).obj X) ≅
      (stableModuleFunctor A).obj C where
  hom :=
    ((stableModuleSuspensionAdjunction A).homEquiv ((stableModuleFunctor A).obj X)
      ((stableModuleFunctor A).obj C)).symm
      (approxHomEquiv hι hex hπ ((stableModuleFunctor A).obj C) (𝟙 _))
  inv :=
    (approxHomEquiv hι hex hπ
      ((stableModuleSuspension A).obj ((stableModuleFunctor A).obj X))).symm
      ((stableModuleSuspensionAdjunction A).homEquiv ((stableModuleFunctor A).obj X)
        ((stableModuleSuspension A).obj ((stableModuleFunctor A).obj X)) (𝟙 _))
  hom_inv_id := by
    apply ((stableModuleSuspensionAdjunction A).homEquiv ((stableModuleFunctor A).obj X)
      ((stableModuleSuspension A).obj ((stableModuleFunctor A).obj X))).injective
    rw [(stableModuleSuspensionAdjunction A).homEquiv_naturality_right,
      Equiv.apply_symm_apply,
      ← approxHomEquiv_naturality_right hι hex hπ ((stableModuleFunctor A).obj C)
        ((stableModuleSuspension A).obj ((stableModuleFunctor A).obj X)),
      Category.id_comp, Equiv.apply_symm_apply]
  inv_hom_id := by
    apply (approxHomEquiv hι hex hπ ((stableModuleFunctor A).obj C)).injective
    rw [approxHomEquiv_naturality_right hι hex hπ
        ((stableModuleSuspension A).obj ((stableModuleFunctor A).obj X))
        ((stableModuleFunctor A).obj C),
      Equiv.apply_symm_apply,
      ← (stableModuleSuspensionAdjunction A).homEquiv_naturality_right,
      Category.id_comp, Equiv.apply_symm_apply]

/-- Given a left projective approximation sequence `X --ι--> Q --π--> C --> 0` and an embedding
`j : I ⟶ Q` with `range j = ker π`, the composite `Ω Σ [X]` in `stableModuleCategory A` is
canonically isomorphic to `[I]`. -/
noncomputable def loopSuspensionObjIso {X Q C I : _root_.FGModuleCat.{u} Aᵐᵒᵖ}
    (ι : X ⟶ Q) (π : Q ⟶ C) (j : I ⟶ Q)
    (hι : IsLeftApproximation
      (_root_.CategoryTheory.isProjective (_root_.FGModuleCat.{u} Aᵐᵒᵖ)) ι)
    (hex : LinearMap.range ι.hom.hom = LinearMap.ker π.hom.hom)
    (hπ : Function.Surjective π.hom.hom)
    (hj : Function.Injective j.hom.hom)
    (hjex : LinearMap.range j.hom.hom = LinearMap.ker π.hom.hom) :
    (stableModuleLoop A).obj
        ((stableModuleSuspension A).obj ((stableModuleFunctor A).obj X)) ≅
      (stableModuleFunctor A).obj I := by
  have hzero : j ≫ π = 0 := comp_eq_zero_of_range_eq_ker hjex
  let S : ShortComplex (_root_.FGModuleCat.{u} Aᵐᵒᵖ) := ShortComplex.mk j π hzero
  have hSE : S.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_
      (ConcreteCategory.mono_of_injective j hj)
      (ConcreteCategory.epi_of_surjective π hπ)
    rw [← ShortComplex.exact_map_iff_of_faithful S
        (forget₂ (_root_.FGModuleCat.{u} Aᵐᵒᵖ) (ModuleCat.{u} Aᵐᵒᵖ)),
      ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact LinearMap.exact_iff.mpr hjex.symm
  let pres : (ExactStructure.abelian (_root_.FGModuleCat.{u} Aᵐᵒᵖ)).ProjectivePresentation C :=
    { K := I
      P := Q
      i := j
      p := π
      zero := hzero
      conflation := (ExactStructure.abelian_conflation S).mpr hSE
      isProjective := (ExactStructure.abelian_isProjective_iff Q).mpr hι.prop }
  exact (stableModuleLoop A).mapIso (stableModuleSuspensionObjIso ι π hι hex hπ) ≪≫
    (enoughProj A).stableLoopObjIso pres

/-- Specializing `loopSuspensionObjIso` to `I = range ι`: for any left projective approximation
`ι : X ⟶ Q` with cokernel `π : Q ⟶ C`, `Ω Σ [X] ≅ [range ι]` in `stableModuleCategory A`. -/
noncomputable def loopSuspensionObjIsoRange {X Q C : _root_.FGModuleCat.{u} Aᵐᵒᵖ}
    (ι : X ⟶ Q) (π : Q ⟶ C)
    (hι : IsLeftApproximation
      (_root_.CategoryTheory.isProjective (_root_.FGModuleCat.{u} Aᵐᵒᵖ)) ι)
    (hex : LinearMap.range ι.hom.hom = LinearMap.ker π.hom.hom)
    (hπ : Function.Surjective π.hom.hom) :
    (stableModuleLoop A).obj
        ((stableModuleSuspension A).obj ((stableModuleFunctor A).obj X)) ≅
      (stableModuleFunctor A).obj (_root_.FGModuleCat.of Aᵐᵒᵖ (LinearMap.range ι.hom.hom)) :=
  loopSuspensionObjIso ι π
    (_root_.FGModuleCat.ofHom (LinearMap.range ι.hom.hom).subtype) hι hex hπ
    (Submodule.subtype_injective _)
    ((Submodule.range_subtype (LinearMap.range ι.hom.hom)).trans hex)

/-! ### 4. Gélinas's Theorem 1.10 -/

/-- **Gélinas's Theorem 1.10** (Adv. Math. **394** (2022), 108052): over a two-sided Noetherian ring
`A`, a finitely generated right `A`-module `M` satisfies `dell M ≤ n` if and only if `Ω^n [M]` is a
retract in `stableModuleCategory A` of `Ω^(n + 1) Σ^(n + 1) Ω^n [M]`. -/
theorem deloopingLevel_le_natCast_iff_retract_loop_suspension
    (M : _root_.FGModuleCat.{u} Aᵐᵒᵖ) (n : ℕ) :
    deloopingLevel A M ≤ (n : ℕ∞) ↔
      Nonempty (Retract
        ((PaperLib.CategoryTheory.Functor.iter (stableModuleLoop A) n).obj
          ((stableModuleFunctor A).obj M))
        ((PaperLib.CategoryTheory.Functor.iter (stableModuleLoop A) (n + 1)).obj
          ((PaperLib.CategoryTheory.Functor.iter (stableModuleSuspension A) (n + 1)).obj
            ((PaperLib.CategoryTheory.Functor.iter (stableModuleLoop A) n).obj
              ((stableModuleFunctor A).obj M))))) := by
  rw [deloopingLevel_le_natCast_iff]
  let Z := (PaperLib.CategoryTheory.Functor.iter (stableModuleLoop A) n).obj
    ((stableModuleFunctor A).obj M)
  let adj := PaperLib.CategoryTheory.Adjunction.iter (stableModuleSuspensionAdjunction A) (n + 1)
  constructor
  · rintro ⟨N, ⟨r⟩⟩
    exact ⟨PaperLib.CategoryTheory.Adjunction.retractRightLeft adj r⟩
  · rintro ⟨r⟩
    let W := (PaperLib.CategoryTheory.Functor.iter (stableModuleSuspension A) (n + 1)).obj Z
    exact ⟨W.as, ⟨r⟩⟩

/-- Degree-zero specialization of Gélinas's Theorem 1.10: `dell M = 0` if and only if `[M]` is a
retract of `Ω Σ [M]` in `stableModuleCategory A`. -/
theorem deloopingLevel_eq_zero_iff_retract_loop_suspension (M : _root_.FGModuleCat.{u} Aᵐᵒᵖ) :
    deloopingLevel A M = 0 ↔
      Nonempty (Retract
        ((stableModuleFunctor A).obj M)
        ((stableModuleLoop A).obj
          ((stableModuleSuspension A).obj ((stableModuleFunctor A).obj M)))) := by
  simpa [← nonpos_iff_eq_zero] using
    deloopingLevel_le_natCast_iff_retract_loop_suspension M 0

end ChosenSuspension

end FGModuleCat

end PaperLib
