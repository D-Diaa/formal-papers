module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RingTheory.StrictHenselization.Map

import PaperLib.RingTheory.Henselization.Reduced
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.LocalProperties.Reduced
import TauCeti.RingTheory.Smooth.Lifting
import TauCeti.RingTheory.StrictHenselization.Etale
import TauCeti.RingTheory.StrictHenselization.IndEtale

/-!
# Reducedness, Nilradicals, and Reduction Base Change for Pointed Étale Colimits

For any commutative ring `R` and `R`-algebra `Ω`, this module establishes how reducedness,
nilradicals, and quotienting by nilradicals behave along the pointed étale colimit
`TauCeti.StrictHenselization.algebra R Ω` (and, in particular, along strict henselizations of
local rings):

1. **Reducedness ascent and local descent**: Whenever `R` is reduced, `algebra R Ω` is reduced
   without any local, field, or separability hypothesis on `R` or `Ω`
   (`PaperLib.StrictHenselization.isReduced`), inherited from ind-étale permanence
   (`TauCeti.Algebra.IndEtale.isReduced`). Conversely, when `R → algebra R Ω` is faithfully flat
   (in particular whenever `R` and `Ω` are local rings and `algebraMap R Ω` is a local
   homomorphism), `algebra R Ω` is reduced if and only if `R` is reduced
   (`PaperLib.StrictHenselization.isReduced_iff_of_faithfullyFlat`,
   `PaperLib.StrictHenselization.isReduced_iff`).
2. **Unconditional nilradical extension and contraction**: Without local, field, or Noetherian
   hypotheses, the nilradical of `algebra R Ω` is the extension of `nilradical R`
   (`PaperLib.StrictHenselization.nilradical_eq_map`), and contracts back to `nilradical R`
   whenever `R → algebra R Ω` is faithfully flat or local
   (`PaperLib.StrictHenselization.comap_nilradical_of_faithfullyFlat`,
   `PaperLib.StrictHenselization.comap_nilradical`).
3. **Reduction base change without local or separability hypotheses**: For any reduced target `Ω`
   (such as any field `Ω`), `nilradical R` lies in `RingHom.ker (algebraMap R Ω)`, endowing `Ω`
   with a canonical compatible `(R ⧸ nilradical R)`-algebra structure
   (`PaperLib.StrictHenselization.quotientNilradicalAlgebra`). More generally, for any commutative
   ring `Ω` carrying a compatible `(R ⧸ nilradical R)`-algebra structure over `R`, the functorial
   map along `(Ideal.Quotient.mk (nilradical R), RingHom.id Ω)` descends to a canonical
   `(R ⧸ nilradical R)`-algebra equivalence between `algebra R Ω ⧸ nilradical (algebra R Ω)` and
   `algebra (R ⧸ nilradical R) Ω` (`PaperLib.StrictHenselization.reductionAlgEquiv`, together with
   the self-contained ring equivalence `PaperLib.StrictHenselization.reductionRingEquiv` for any
   reduced `Ω`), proved by lifting pointed étale `(R ⧸ nilradical R)`-algebras along the
   surjection `R → R ⧸ nilradical R` and invoking unramified uniqueness modulo the Jacobson
   radical.
4. **Non-vacuity and sharpness witnesses**: Concrete witnesses establish nontrivial reducedness on
   `ℤ_(5)` pointed locally in `ZMod 5`, a nonzero proper nilradical on `ZMod 9` pointed locally in
   `ZMod 3`, failure of reducedness descent on the non-local product `ZMod 4 × ZMod 5` pointed in
   `ZMod 5`, and failure of reducedness descent even for a *local* non-reduced base ring
   `(ℚ[X, Y] ⧸ (X ^ 2, X * Y))_(X, Y)` equipped with a non-local homomorphism into `ℚ(Y)`.

## Main definitions

- `PaperLib.StrictHenselization.quotientNilradicalColimitAlgebra`: canonical
  `(R ⧸ nilradical R)`-algebra structure on `algebra R Ω ⧸ nilradical (algebra R Ω)`.
- `PaperLib.StrictHenselization.quotientNilradicalAlgebra`: canonical `(R ⧸ nilradical R)`-algebra
  structure on any reduced `R`-algebra `Ω`.
- `PaperLib.StrictHenselization.reductionHom`: forward `(R ⧸ nilradical R)`-algebra homomorphism
  from `algebra R Ω ⧸ nilradical (algebra R Ω)` to `algebra (R ⧸ nilradical R) Ω`.
- `PaperLib.StrictHenselization.reductionAlgEquiv`: canonical `(R ⧸ nilradical R)`-algebra
  equivalence `(algebra R Ω ⧸ nilradical (algebra R Ω)) ≃ₐ[R ⧸ nilradical R]`
  `algebra (R ⧸ nilradical R) Ω`.
- `PaperLib.StrictHenselization.reductionRingEquiv`: self-contained ring equivalence for any
  reduced `R`-algebra `Ω` (in particular any field `Ω`).

## Main results

- `PaperLib.StrictHenselization.isReduced`,
  `PaperLib.StrictHenselization.isReduced_iff_of_faithfullyFlat`,
  `PaperLib.StrictHenselization.isReduced_iff`: reducedness ascent and faithfully flat / local
  descent for pointed étale colimits.
- `PaperLib.StrictHenselization.nilradical_eq_map`,
  `PaperLib.StrictHenselization.comap_nilradical_of_faithfullyFlat`,
  `PaperLib.StrictHenselization.comap_nilradical`,
  `PaperLib.StrictHenselization.algebraMap_quotientNilradical_mk`: unconditional extension and
  faithfully flat / local contraction of the nilradical.
- `PaperLib.StrictHenselization.nilradical_le_ker_algebraMap`,
  `PaperLib.StrictHenselization.quotientNilradicalAlgebra_def`,
  `PaperLib.StrictHenselization.isScalarTower_quotientNilradicalAlgebra`: properties of the
  canonical `(R ⧸ nilradical R)`-algebra structure on a reduced `R`-algebra `Ω`.
- `PaperLib.StrictHenselization.reductionHom_def`,
  `PaperLib.StrictHenselization.reductionHom_mk`,
  `PaperLib.StrictHenselization.reductionAlgEquiv_def`,
  `PaperLib.StrictHenselization.reductionAlgEquiv_mk`,
  `PaperLib.StrictHenselization.reductionAlgEquiv_algebraMap`,
  `PaperLib.StrictHenselization.toTarget_reductionAlgEquiv_mk`,
  `PaperLib.StrictHenselization.reductionAlgEquiv_symm_map`,
  `PaperLib.StrictHenselization.reductionAlgEquiv_symm_algebraMap`: evaluation API for
  `reductionHom` and `reductionAlgEquiv`.
- `PaperLib.StrictHenselization.reductionRingEquiv_def`,
  `PaperLib.StrictHenselization.reductionRingEquiv_mk`,
  `PaperLib.StrictHenselization.reductionRingEquiv_algebraMap`,
  `PaperLib.StrictHenselization.toTarget_reductionRingEquiv_mk`,
  `PaperLib.StrictHenselization.reductionRingEquiv_symm_map`,
  `PaperLib.StrictHenselization.reductionRingEquiv_symm_algebraMap`: evaluation API for
  `reductionRingEquiv`.
- `PaperLib.StrictHenselization.nontrivial_and_isReduced_atPrime_span_five_int`,
  `PaperLib.StrictHenselization.nilradical_zmod_nine_ne_bot_and_ne_top`,
  `PaperLib.StrictHenselization.not_isReduced_prod_and_isReduced_algebra`,
  `PaperLib.StrictHenselization.exists_isLocalRing_not_isReduced_and_isReduced_algebra`:
  non-vacuity and locality-sharpness witnesses.

## References

- Michel Raynaud, *Anneaux locaux henséliens*, Lecture Notes in Mathematics 169, Springer, 1970
  (DOI: 10.1007/bfb0069571).
- Siegfried Bosch, Werner Lütkebohmert, Michel Raynaud, *Néron Models*, Springer, 1990
  (DOI: 10.1007/978-3-642-51438-8).
- Alexander Grothendieck, Jean Dieudonné, *Éléments de géométrie algébrique: I. Le langage des
  schémas*, Grundlehren der mathematischen Wissenschaften 166, Springer, 1971
  (ISBN: 978-3-540-05113-8).
- Hideyuki Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics 8,
  Cambridge University Press, 1987 (DOI: 10.1017/cbo9781139171762).
-/

public section

open scoped Polynomial TensorProduct

universe u

namespace PaperLib.StrictHenselization

open TauCeti.StrictHenselization

/-! ### Reducedness ascent and local descent -/

section AscentAndDescent

variable (R Ω : Type u) [CommRing R] [CommRing Ω] [Algebra R Ω]

/-- Over a reduced commutative ring `R`, the pointed étale colimit `algebra R Ω` is reduced for
any commutative `R`-algebra `Ω`, without local, field, or separability hypotheses. -/
scoped instance isReduced [IsReduced R] : IsReduced (algebra R Ω) :=
  TauCeti.Algebra.IndEtale.isReduced (R := R)

/-- When `R → algebra R Ω` is faithfully flat, `algebra R Ω` is reduced if and only if `R` is
reduced. -/
theorem isReduced_iff_of_faithfullyFlat [Module.FaithfullyFlat R (algebra R Ω)] :
    IsReduced (algebra R Ω) ↔ IsReduced R :=
  TauCeti.Algebra.IndEtale.isReduced_iff_of_faithfullyFlat (R := R) (S := algebra R Ω)

/-- For local rings `R` and `Ω` connected by a local homomorphism `algebraMap R Ω`, the pointed
étale colimit `algebra R Ω` is reduced if and only if `R` is reduced. -/
theorem isReduced_iff [IsLocalRing R] [IsLocalRing Ω] [IsLocalHom (algebraMap R Ω)] :
    IsReduced (algebra R Ω) ↔ IsReduced R := by
  have : Module.FaithfullyFlat R (algebra R Ω) := .of_flat_of_isLocalHom
  exact isReduced_iff_of_faithfullyFlat R Ω

end AscentAndDescent

/-! ### Nilradical extension and contraction -/

section Nilradical

variable (R Ω : Type u) [CommRing R] [CommRing Ω] [Algebra R Ω]

/-- Unconditionally (without local, field, or Noetherian hypotheses), the nilradical of the pointed
étale colimit `algebra R Ω` is the extension of `nilradical R`. -/
@[simp]
theorem nilradical_eq_map :
    nilradical (algebra R Ω) = (nilradical R).map (algebraMap R (algebra R Ω)) :=
  TauCeti.Algebra.IndEtale.nilradical_eq_map (R := R) (S := algebra R Ω)

/-- When `R → algebra R Ω` is faithfully flat, the nilradical of `algebra R Ω` contracts along
`algebraMap R (algebra R Ω)` to `nilradical R`. -/
theorem comap_nilradical_of_faithfullyFlat [Module.FaithfullyFlat R (algebra R Ω)] :
    (nilradical (algebra R Ω)).comap (algebraMap R (algebra R Ω)) = nilradical R := by
  rw [nilradical_eq_map]
  exact Ideal.comap_map_eq_self_of_faithfullyFlat (nilradical R)

/-- For local rings `R` and `Ω` connected by a local homomorphism `algebraMap R Ω`, the nilradical
of `algebra R Ω` contracts along `algebraMap R (algebra R Ω)` to `nilradical R`. -/
theorem comap_nilradical [IsLocalRing R] [IsLocalRing Ω] [IsLocalHom (algebraMap R Ω)] :
    (nilradical (algebra R Ω)).comap (algebraMap R (algebra R Ω)) = nilradical R := by
  have : Module.FaithfullyFlat R (algebra R Ω) := .of_flat_of_isLocalHom
  exact comap_nilradical_of_faithfullyFlat R Ω

/-- Canonical `(R ⧸ nilradical R)`-algebra structure on
`algebra R Ω ⧸ nilradical (algebra R Ω)`
induced by `algebraMap R (algebra R Ω)`. -/
noncomputable scoped instance quotientNilradicalColimitAlgebra :
    Algebra (R ⧸ nilradical R) (algebra R Ω ⧸ nilradical (algebra R Ω)) :=
  Ideal.Quotient.algebraQuotientOfLEComap fun _ hr ↦
    mem_nilradical.mpr ((mem_nilradical.mp hr).map (algebraMap R (algebra R Ω)))

/-- The canonical `(R ⧸ nilradical R)`-algebra structure on
`algebra R Ω ⧸ nilradical (algebra R Ω)` forms a scalar tower over `R`. -/
scoped instance isScalarTower_quotientNilradicalColimitAlgebra :
    IsScalarTower R (R ⧸ nilradical R) (algebra R Ω ⧸ nilradical (algebra R Ω)) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- Evaluating `algebraMap (R ⧸ nilradical R) (algebra R Ω ⧸ nilradical (algebra R Ω))` on the
residue class of `r : R` gives the residue class of `algebraMap R (algebra R Ω) r`. -/
@[simp]
theorem algebraMap_quotientNilradical_mk (r : R) :
    algebraMap (R ⧸ nilradical R) (algebra R Ω ⧸ nilradical (algebra R Ω))
        (Ideal.Quotient.mk (nilradical R) r) =
      Ideal.Quotient.mk (nilradical (algebra R Ω)) (algebraMap R (algebra R Ω) r) :=
  rfl

end Nilradical

/-! ### Canonical `(R ⧸ nilradical R)`-algebra structure on reduced targets -/

section QuotientNilradicalTarget

variable (R Ω : Type u) [CommRing R] [CommRing Ω] [IsReduced Ω] [Algebra R Ω]

/-- When the target `R`-algebra `Ω` is reduced (in particular when `Ω` is a field), `nilradical R`
lies in the kernel of `algebraMap R Ω`. -/
theorem nilradical_le_ker_algebraMap :
    nilradical R ≤ RingHom.ker (algebraMap R Ω) :=
  fun _ hr ↦
    RingHom.mem_ker.mpr (IsNilpotent.eq_zero ((mem_nilradical.mp hr).map (algebraMap R Ω)))

/-- Canonical `(R ⧸ nilradical R)`-algebra structure on any reduced `R`-algebra `Ω` (such as any
field `Ω`), obtained by factoring `algebraMap R Ω` through `R ⧸ nilradical R`. -/
@[expose, instance_reducible]
noncomputable def quotientNilradicalAlgebra : Algebra (R ⧸ nilradical R) Ω :=
  (Ideal.Quotient.lift (nilradical R) (algebraMap R Ω)
    (fun _ hr ↦ RingHom.mem_ker.mp (nilradical_le_ker_algebraMap R Ω hr))).toAlgebra

/-- Explicit description of `quotientNilradicalAlgebra` via `Ideal.Quotient.lift`. -/
theorem quotientNilradicalAlgebra_def :
    quotientNilradicalAlgebra R Ω =
      (Ideal.Quotient.lift (nilradical R) (algebraMap R Ω)
        (fun _ hr ↦ RingHom.mem_ker.mp (nilradical_le_ker_algebraMap R Ω hr))).toAlgebra :=
  rfl

/-- `quotientNilradicalAlgebra R Ω` forms a scalar tower `R → R ⧸ nilradical R → Ω`. -/
theorem isScalarTower_quotientNilradicalAlgebra :
    @IsScalarTower R (R ⧸ nilradical R) Ω _
      (quotientNilradicalAlgebra R Ω).toSMul _ := by
  let _ : Algebra (R ⧸ nilradical R) Ω := quotientNilradicalAlgebra R Ω
  exact IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

end QuotientNilradicalTarget

/-! ### Reduction base change `(R^{sh,Ω})_{red} ≃ (R_{red})^{sh,Ω}` -/

section ReductionAlgEquiv

variable (R Ω : Type u) [CommRing R] [CommRing Ω] [Algebra R Ω]
  [Algebra (R ⧸ nilradical R) Ω] [IsScalarTower R (R ⧸ nilradical R) Ω]

/-- The quotient map `R → R ⧸ nilradical R` and `RingHom.id Ω` form a commuting square of
pointed rings whenever `Ω` carries a compatible `(R ⧸ nilradical R)`-algebra structure. -/
theorem id_comp_algebraMap_eq_comp_mk_nilradical :
    (RingHom.id Ω).comp (algebraMap R Ω) =
      (algebraMap (R ⧸ nilradical R) Ω).comp (Ideal.Quotient.mk (nilradical R)) := by
  rw [RingHom.id_comp, IsScalarTower.algebraMap_eq R (R ⧸ nilradical R) Ω,
    Ideal.Quotient.algebraMap_eq]

/-- The functorial map along `(Ideal.Quotient.mk (nilradical R), RingHom.id Ω)` vanishes on
`nilradical (algebra R Ω)`. -/
theorem nilradical_algebra_le_ker_map :
    nilradical (algebra R Ω) ≤
      RingHom.ker (map (Ideal.Quotient.mk (nilradical R)) (RingHom.id Ω)
        (id_comp_algebraMap_eq_comp_mk_nilradical R Ω)) := by
  rw [nilradical_eq_map, Ideal.map_le_iff_le_comap]
  intro r hr
  simp [Ideal.Quotient.eq_zero_iff_mem.mpr hr]

private theorem nilradical_algebra_le_ker_toTarget :
    nilradical (algebra R Ω) ≤ RingHom.ker (toTarget R Ω).toRingHom := by
  rw [nilradical_eq_map, Ideal.map_le_iff_le_comap]
  intro r hr
  simp [IsScalarTower.algebraMap_apply R (R ⧸ nilradical R) Ω,
    Ideal.Quotient.eq_zero_iff_mem.mpr hr]

/-- Forward `(R ⧸ nilradical R)`-algebra homomorphism from
`algebra R Ω ⧸ nilradical (algebra R Ω)`
to `algebra (R ⧸ nilradical R) Ω` descended from the functorial map along
`(Ideal.Quotient.mk (nilradical R), RingHom.id Ω)`. -/
noncomputable def reductionHom :
    (algebra R Ω ⧸ nilradical (algebra R Ω)) →ₐ[R ⧸ nilradical R]
      algebra (R ⧸ nilradical R) Ω where
  toRingHom := Ideal.Quotient.lift _ _ fun _ hx ↦ nilradical_algebra_le_ker_map R Ω hx
  commutes' q := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact map_algebraMap _ _ _ r

/-- Explicit definition of `reductionHom` on underlying ring homomorphisms via
`Ideal.Quotient.lift`. -/
theorem reductionHom_def :
    (reductionHom R Ω).toRingHom =
      Ideal.Quotient.lift (nilradical (algebra R Ω))
        (map (Ideal.Quotient.mk (nilradical R)) (RingHom.id Ω)
          (id_comp_algebraMap_eq_comp_mk_nilradical R Ω))
        (fun _ hx ↦ nilradical_algebra_le_ker_map R Ω hx) := by
  simp [reductionHom]

/-- On quotient classes of elements of `algebra R Ω`, `reductionHom` evaluates to the functorial
map along `(Ideal.Quotient.mk (nilradical R), RingHom.id Ω)`. -/
@[simp, grind =]
theorem reductionHom_mk (x : algebra R Ω) :
    reductionHom R Ω (Ideal.Quotient.mk (nilradical (algebra R Ω)) x) =
      map (Ideal.Quotient.mk (nilradical R)) (RingHom.id Ω)
        (id_comp_algebraMap_eq_comp_mk_nilradical R Ω) x := by
  change (reductionHom R Ω).toRingHom (Ideal.Quotient.mk (nilradical (algebra R Ω)) x) = _
  rw [reductionHom_def]
  rfl

private noncomputable def reductionToTarget :
    (algebra R Ω ⧸ nilradical (algebra R Ω)) →ₐ[R ⧸ nilradical R] Ω where
  toRingHom := Ideal.Quotient.lift _ (toTarget R Ω).toRingHom
    fun _ hx ↦ nilradical_algebra_le_ker_toTarget R Ω hx
  commutes' q := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    change toTarget R Ω (algebraMap R (algebra R Ω) r) =
      algebraMap (R ⧸ nilradical R) Ω (Ideal.Quotient.mk (nilradical R) r)
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R (R ⧸ nilradical R) Ω,
      Ideal.Quotient.algebraMap_eq]

private theorem reductionToTarget_mk (x : algebra R Ω) :
    reductionToTarget R Ω (Ideal.Quotient.mk (nilradical (algebra R Ω)) x) =
      toTarget R Ω x :=
  rfl

private theorem ker_reductionToTarget_le_jacobson :
    RingHom.ker (reductionToTarget R Ω).toRingHom ≤
      Ideal.jacobson (⊥ : Ideal (algebra R Ω ⧸ nilradical (algebra R Ω))) := by
  intro q hq
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hx0 : toTarget R Ω x = 0 := hq
  rw [Ideal.jacobson_bot]
  refine Ring.mem_jacobson_iff.mpr fun y ↦ ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hu : IsUnit (x * z + 1) := by
    rw [isUnit_iff_isUnit_toTarget]
    simp [hx0]
  simpa using hu.map (Ideal.Quotient.mk (nilradical (algebra R Ω)))

private theorem reductionStageLift_exists (C : Neighbourhood (R ⧸ nilradical R) Ω) :
    ∃ f : C.obj.left →ₐ[R ⧸ nilradical R] (algebra R Ω ⧸ nilradical (algebra R Ω)),
      (reductionToTarget R Ω).comp f = C.point := by
  obtain ⟨C₀, instRingC₀, instAlgC₀, instEtaleC₀, ⟨e⟩⟩ :=
    Algebra.Etale.exists_tensorProduct_algEquiv_of_surjective R (R ⧸ nilradical R) C.obj.left
      Ideal.Quotient.mk_surjective
  let incl : C₀ →ₐ[R] (R ⧸ nilradical R) ⊗[R] C₀ := Algebra.TensorProduct.includeRight
  let pt₀ : C₀ →ₐ[R] Ω :=
    ((C.point.comp e.toAlgHom).restrictScalars R).comp incl
  obtain ⟨ψ₀, hψ₀⟩ := (toTarget_comp_bijective R Ω C₀).2 pt₀
  let qmap : C₀ →ₐ[R] (algebra R Ω ⧸ nilradical (algebra R Ω)) :=
    (Ideal.Quotient.mkₐ R (nilradical (algebra R Ω))).comp ψ₀
  let tmap : (R ⧸ nilradical R) ⊗[R] C₀ →ₐ[R ⧸ nilradical R]
      (algebra R Ω ⧸ nilradical (algebra R Ω)) :=
    Algebra.TensorProduct.lift
      (Algebra.ofId (R ⧸ nilradical R) (algebra R Ω ⧸ nilradical (algebra R Ω)))
      qmap (fun _ _ ↦ .all _ _)
  refine ⟨tmap.comp e.symm.toAlgHom, ?_⟩
  have htmap : (reductionToTarget R Ω).comp tmap = C.point.comp e.toAlgHom := by
    refine Algebra.TensorProduct.ext (by ext) ?_
    ext c₀
    have ht : tmap (1 ⊗ₜ[R] c₀) =
        Ideal.Quotient.mk (nilradical (algebra R Ω)) (ψ₀ c₀) := by
      dsimp only [tmap]
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl
    change reductionToTarget R Ω (tmap (1 ⊗ₜ[R] c₀)) = pt₀ c₀
    rw [ht, reductionToTarget_mk]
    exact DFunLike.congr_fun hψ₀ c₀
  ext c
  simpa using DFunLike.congr_fun htmap (e.symm c)

private theorem reductionStageLift_ext {A : Type*} [CommRing A] [Algebra (R ⧸ nilradical R) A]
    [Algebra.EssFiniteType (R ⧸ nilradical R) A]
    [Algebra.FormallyUnramified (R ⧸ nilradical R) A]
    {f g : A →ₐ[R ⧸ nilradical R] (algebra R Ω ⧸ nilradical (algebra R Ω))}
    (h : (reductionToTarget R Ω).comp f = (reductionToTarget R Ω).comp g) :
    f = g := by
  refine TauCeti.Algebra.FormallyUnramified.ext_of_quotient_eq (R ⧸ nilradical R) A
    (RingHom.ker (reductionToTarget R Ω).toRingHom) (ker_reductionToTarget_le_jacobson R Ω) ?_
  ext a
  rw [AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact DFunLike.congr_fun h a

private noncomputable def reductionStageLift (C : Neighbourhood (R ⧸ nilradical R) Ω) :
    C.obj.left →ₐ[R ⧸ nilradical R] (algebra R Ω ⧸ nilradical (algebra R Ω)) :=
  (reductionStageLift_exists R Ω C).choose

private theorem reductionToTarget_comp_reductionStageLift
    (C : Neighbourhood (R ⧸ nilradical R) Ω) :
    (reductionToTarget R Ω).comp (reductionStageLift R Ω C) = C.point :=
  (reductionStageLift_exists R Ω C).choose_spec

private theorem reductionStageLift_comp
    {B C : Neighbourhood (R ⧸ nilradical R) Ω} (f : B ⟶ C) :
    (reductionStageLift R Ω C).comp f.hom.left.hom = reductionStageLift R Ω B := by
  apply reductionStageLift_ext R Ω
  rw [← AlgHom.comp_assoc, reductionToTarget_comp_reductionStageLift,
    reductionToTarget_comp_reductionStageLift, Neighbourhood.point_comp_hom]

private noncomputable def reductionInv :
    algebra (R ⧸ nilradical R) Ω →ₐ[R ⧸ nilradical R]
      (algebra R Ω ⧸ nilradical (algebra R Ω)) :=
  descOfCompatible (R ⧸ nilradical R) Ω
    (reductionStageLift R Ω) (fun f ↦ reductionStageLift_comp R Ω f)

private theorem reductionToTarget_comp_reductionInv :
    (reductionToTarget R Ω).comp (reductionInv R Ω) = toTarget (R ⧸ nilradical R) Ω := by
  apply hom_ext (R ⧸ nilradical R) Ω
  intro C
  rw [AlgHom.comp_assoc, reductionInv, descOfCompatible_comp_stage,
    reductionToTarget_comp_reductionStageLift, toTarget_comp_stage]

/-- **Reduction base change for pointed étale colimits.** For any commutative ring `R` and any
commutative `R`-algebra `Ω` equipped with a compatible `(R ⧸ nilradical R)`-algebra structure
(such as any field or reduced `R`-algebra via `quotientNilradicalAlgebra`), the functorial map
along `(Ideal.Quotient.mk (nilradical R), RingHom.id Ω)` descends to a canonical
`(R ⧸ nilradical R)`-algebra equivalence
`(algebra R Ω ⧸ nilradical (algebra R Ω)) ≃ₐ[R ⧸ nilradical R]`
`algebra (R ⧸ nilradical R) Ω`,
without any local or separability hypothesis on `R` or `Ω`. -/
noncomputable def reductionAlgEquiv :
    (algebra R Ω ⧸ nilradical (algebra R Ω)) ≃ₐ[R ⧸ nilradical R]
      algebra (R ⧸ nilradical R) Ω :=
  AlgEquiv.ofAlgHom (reductionHom R Ω) (reductionInv R Ω)
    (by
      apply AlgHom.toRingHom_injective
      have h := map_unique (RingHom.id (R ⧸ nilradical R)) (RingHom.id Ω) (by simp)
        ((reductionHom R Ω).comp (reductionInv R Ω) : _ →+* _)
        (by ext q; simp)
        (by
          ext y
          change toTarget (R ⧸ nilradical R) Ω (reductionHom R Ω (reductionInv R Ω y)) =
            toTarget (R ⧸ nilradical R) Ω y
          obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (reductionInv R Ω y)
          have h1 : toTarget (R ⧸ nilradical R) Ω (reductionHom R Ω (reductionInv R Ω y)) =
              reductionToTarget R Ω (reductionInv R Ω y) := by
            rw [← hx]
            exact toTarget_map _ _ _ x
          rw [h1, ← AlgHom.comp_apply, reductionToTarget_comp_reductionInv])
      rw [h, map_id, AlgHom.id_toRingHom])
    (by
      apply AlgHom.toRingHom_injective
      apply Ideal.Quotient.ringHom_ext
      let lhs : algebra R Ω →ₐ[R] (algebra R Ω ⧸ nilradical (algebra R Ω)) :=
        (((reductionInv R Ω).comp (reductionHom R Ω)).restrictScalars R).comp
          (Ideal.Quotient.mkₐ R (nilradical (algebra R Ω)))
      let rhs : algebra R Ω →ₐ[R] (algebra R Ω ⧸ nilradical (algebra R Ω)) :=
        Ideal.Quotient.mkₐ R (nilradical (algebra R Ω))
      suffices lhs = rhs from congrArg AlgHom.toRingHom this
      apply hom_ext R Ω
      intro B
      refine TauCeti.Algebra.FormallyUnramified.ext_of_quotient_eq R B.obj.left
        (RingHom.ker (reductionToTarget R Ω).toRingHom) (ker_reductionToTarget_le_jacobson R Ω) ?_
      ext b
      change Ideal.Quotient.mk (RingHom.ker (reductionToTarget R Ω).toRingHom)
          (lhs (stage R Ω B b)) =
        Ideal.Quotient.mk (RingHom.ker (reductionToTarget R Ω).toRingHom)
          (rhs (stage R Ω B b))
      rw [Ideal.Quotient.eq, RingHom.mem_ker, map_sub, sub_eq_zero]
      change reductionToTarget R Ω (lhs (stage R Ω B b)) =
        reductionToTarget R Ω (rhs (stage R Ω B b))
      have h1 : reductionToTarget R Ω (lhs (stage R Ω B b)) =
          toTarget (R ⧸ nilradical R) Ω (reductionHom R Ω
            (Ideal.Quotient.mk (nilradical (algebra R Ω)) (stage R Ω B b))) :=
        DFunLike.congr_fun (reductionToTarget_comp_reductionInv R Ω) _
      have h2 : reductionToTarget R Ω (rhs (stage R Ω B b)) =
          toTarget R Ω (stage R Ω B b) := rfl
      rw [h1, h2]
      exact toTarget_map _ _ _ (stage R Ω B b))

/-- The forward algebra homomorphism of `reductionAlgEquiv` is `reductionHom`. -/
theorem reductionAlgEquiv_def :
    (reductionAlgEquiv R Ω).toAlgHom = reductionHom R Ω := by
  ext
  simp [reductionAlgEquiv]

/-- On quotient classes of elements of `algebra R Ω`, `reductionAlgEquiv` evaluates to the
functorial map along `(Ideal.Quotient.mk (nilradical R), RingHom.id Ω)`. -/
@[simp, grind =]
theorem reductionAlgEquiv_mk (x : algebra R Ω) :
    reductionAlgEquiv R Ω (Ideal.Quotient.mk (nilradical (algebra R Ω)) x) =
      map (Ideal.Quotient.mk (nilradical R)) (RingHom.id Ω)
        (id_comp_algebraMap_eq_comp_mk_nilradical R Ω) x := by
  simp [reductionAlgEquiv]

/-- On images of elements of `R`, `reductionAlgEquiv` commutes with the quotient map
`R → R ⧸ nilradical R` and the colimit structure maps. -/
@[simp, grind =]
theorem reductionAlgEquiv_algebraMap (r : R) :
    reductionAlgEquiv R Ω (algebraMap R (algebra R Ω ⧸ nilradical (algebra R Ω)) r) =
      algebraMap (R ⧸ nilradical R) (algebra (R ⧸ nilradical R) Ω)
        (Ideal.Quotient.mk (nilradical R) r) := by
  rw [IsScalarTower.algebraMap_apply R (algebra R Ω)
    (algebra R Ω ⧸ nilradical (algebra R Ω)) r,
    Ideal.Quotient.algebraMap_eq, reductionAlgEquiv_mk, map_algebraMap]

/-- `reductionAlgEquiv` intertwines the target evaluation `toTarget (R ⧸ nilradical R) Ω` with
`toTarget R Ω`. -/
@[grind =]
theorem toTarget_reductionAlgEquiv_mk (x : algebra R Ω) :
    toTarget (R ⧸ nilradical R) Ω
        (reductionAlgEquiv R Ω (Ideal.Quotient.mk (nilradical (algebra R Ω)) x)) =
      toTarget R Ω x := by
  rw [reductionAlgEquiv_mk, toTarget_map, RingHom.id_apply]

/-- Evaluation of `(reductionAlgEquiv R Ω).symm` on functorial images of elements of
`algebra R Ω`. -/
@[simp, grind =]
theorem reductionAlgEquiv_symm_map (x : algebra R Ω) :
    (reductionAlgEquiv R Ω).symm
        (map (Ideal.Quotient.mk (nilradical R)) (RingHom.id Ω)
          (id_comp_algebraMap_eq_comp_mk_nilradical R Ω) x) =
      Ideal.Quotient.mk (nilradical (algebra R Ω)) x := by
  rw [← reductionAlgEquiv_mk, AlgEquiv.symm_apply_apply]

/-- On structure-map images of `R ⧸ nilradical R`, `(reductionAlgEquiv R Ω).symm` recovers the
residue class of `algebraMap R (algebra R Ω) r`. -/
@[grind =]
theorem reductionAlgEquiv_symm_algebraMap (r : R) :
    (reductionAlgEquiv R Ω).symm
        (algebraMap (R ⧸ nilradical R) (algebra (R ⧸ nilradical R) Ω)
          (Ideal.Quotient.mk (nilradical R) r)) =
      Ideal.Quotient.mk (nilradical (algebra R Ω)) (algebraMap R (algebra R Ω) r) := by
  rw [← map_algebraMap (Ideal.Quotient.mk (nilradical R)) (RingHom.id Ω)
      (id_comp_algebraMap_eq_comp_mk_nilradical R Ω) r,
    reductionAlgEquiv_symm_map]

end ReductionAlgEquiv

section ReductionRingEquiv

variable (R Ω : Type u) [CommRing R] [CommRing Ω] [IsReduced Ω] [Algebra R Ω]

/-- Self-contained ring equivalence identifying `algebra R Ω ⧸ nilradical (algebra R Ω)` with
the pointed étale colimit of `R ⧸ nilradical R` with respect to `quotientNilradicalAlgebra R Ω`,
requiring only `[CommRing R] [CommRing Ω] [IsReduced Ω] [Algebra R Ω]` (and hence applying
directly to any `[Field Ω]`). -/
noncomputable def reductionRingEquiv :
    let _ : Algebra (R ⧸ nilradical R) Ω := quotientNilradicalAlgebra R Ω
    (algebra R Ω ⧸ nilradical (algebra R Ω)) ≃+* algebra (R ⧸ nilradical R) Ω := by
  let _ : Algebra (R ⧸ nilradical R) Ω := quotientNilradicalAlgebra R Ω
  have : IsScalarTower R (R ⧸ nilradical R) Ω := isScalarTower_quotientNilradicalAlgebra R Ω
  exact (reductionAlgEquiv R Ω).toRingEquiv

/-- Explicit description of `reductionRingEquiv` as the underlying `RingEquiv` of
`reductionAlgEquiv` with respect to `quotientNilradicalAlgebra R Ω`. -/
theorem reductionRingEquiv_def :
    reductionRingEquiv R Ω =
      (let _ : Algebra (R ⧸ nilradical R) Ω := quotientNilradicalAlgebra R Ω
       have : IsScalarTower R (R ⧸ nilradical R) Ω :=
         isScalarTower_quotientNilradicalAlgebra R Ω
       (reductionAlgEquiv R Ω).toRingEquiv) := by
  ext
  simp [reductionRingEquiv]

/-- On quotient classes of elements of `algebra R Ω`, `reductionRingEquiv` evaluates to the
functorial map along `(Ideal.Quotient.mk (nilradical R), RingHom.id Ω)`. -/
@[simp, grind =]
theorem reductionRingEquiv_mk (x : algebra R Ω) :
    reductionRingEquiv R Ω (Ideal.Quotient.mk (nilradical (algebra R Ω)) x) =
      (let _ : Algebra (R ⧸ nilradical R) Ω := quotientNilradicalAlgebra R Ω
       have : IsScalarTower R (R ⧸ nilradical R) Ω :=
         isScalarTower_quotientNilradicalAlgebra R Ω
       map (Ideal.Quotient.mk (nilradical R)) (RingHom.id Ω)
         (id_comp_algebraMap_eq_comp_mk_nilradical R Ω) x) := by
  simp [reductionRingEquiv]

/-- On images of elements of `R`, `reductionRingEquiv` commutes with the quotient map
`R → R ⧸ nilradical R` and the colimit structure maps. -/
@[simp, grind =]
theorem reductionRingEquiv_algebraMap (r : R) :
    reductionRingEquiv R Ω (algebraMap R (algebra R Ω ⧸ nilradical (algebra R Ω)) r) =
      (let _ : Algebra (R ⧸ nilradical R) Ω := quotientNilradicalAlgebra R Ω
       algebraMap (R ⧸ nilradical R) (algebra (R ⧸ nilradical R) Ω)
         (Ideal.Quotient.mk (nilradical R) r)) := by
  let _ : Algebra (R ⧸ nilradical R) Ω := quotientNilradicalAlgebra R Ω
  have : IsScalarTower R (R ⧸ nilradical R) Ω := isScalarTower_quotientNilradicalAlgebra R Ω
  exact reductionAlgEquiv_algebraMap R Ω r

/-- `reductionRingEquiv` intertwines `toTarget (R ⧸ nilradical R) Ω` with `toTarget R Ω`. -/
@[grind =]
theorem toTarget_reductionRingEquiv_mk (x : algebra R Ω) :
    (let _ : Algebra (R ⧸ nilradical R) Ω := quotientNilradicalAlgebra R Ω
     toTarget (R ⧸ nilradical R) Ω
       (reductionRingEquiv R Ω (Ideal.Quotient.mk (nilradical (algebra R Ω)) x))) =
      toTarget R Ω x := by
  let _ : Algebra (R ⧸ nilradical R) Ω := quotientNilradicalAlgebra R Ω
  have : IsScalarTower R (R ⧸ nilradical R) Ω := isScalarTower_quotientNilradicalAlgebra R Ω
  exact toTarget_reductionAlgEquiv_mk R Ω x

/-- Evaluation of `(reductionRingEquiv R Ω).symm` on functorial images of elements of
`algebra R Ω`. -/
@[simp, grind =]
theorem reductionRingEquiv_symm_map (x : algebra R Ω) :
    (reductionRingEquiv R Ω).symm
        (let _ : Algebra (R ⧸ nilradical R) Ω := quotientNilradicalAlgebra R Ω
         have : IsScalarTower R (R ⧸ nilradical R) Ω :=
           isScalarTower_quotientNilradicalAlgebra R Ω
         map (Ideal.Quotient.mk (nilradical R)) (RingHom.id Ω)
           (id_comp_algebraMap_eq_comp_mk_nilradical R Ω) x) =
      Ideal.Quotient.mk (nilradical (algebra R Ω)) x := by
  let _ : Algebra (R ⧸ nilradical R) Ω := quotientNilradicalAlgebra R Ω
  have : IsScalarTower R (R ⧸ nilradical R) Ω := isScalarTower_quotientNilradicalAlgebra R Ω
  exact reductionAlgEquiv_symm_map R Ω x

/-- On structure-map images of `R ⧸ nilradical R`, `(reductionRingEquiv R Ω).symm` recovers the
residue class of `algebraMap R (algebra R Ω) r`. -/
@[simp, grind =]
theorem reductionRingEquiv_symm_algebraMap (r : R) :
    (reductionRingEquiv R Ω).symm
        (let _ : Algebra (R ⧸ nilradical R) Ω := quotientNilradicalAlgebra R Ω
         algebraMap (R ⧸ nilradical R) (algebra (R ⧸ nilradical R) Ω)
           (Ideal.Quotient.mk (nilradical R) r)) =
      Ideal.Quotient.mk (nilradical (algebra R Ω)) (algebraMap R (algebra R Ω) r) := by
  let _ : Algebra (R ⧸ nilradical R) Ω := quotientNilradicalAlgebra R Ω
  have : IsScalarTower R (R ⧸ nilradical R) Ω := isScalarTower_quotientNilradicalAlgebra R Ω
  exact reductionAlgEquiv_symm_algebraMap R Ω r

end ReductionRingEquiv

/-! ### Non-vacuity and locality-sharpness witnesses -/

section Witnesses

/-- Positive non-vacuity witness: for the local ring `Localization.AtPrime (Ideal.span {(5 : ℤ)})`
pointed locally in the residue field `ZMod 5`, the pointed étale colimit is both nontrivial and
reduced. -/
theorem nontrivial_and_isReduced_atPrime_span_five_int :
    ∃ (_ : (Ideal.span {(5 : ℤ)}).IsPrime)
      (_ : Algebra (Localization.AtPrime (Ideal.span {(5 : ℤ)})) (ZMod 5)),
      IsLocalHom (algebraMap (Localization.AtPrime (Ideal.span {(5 : ℤ)})) (ZMod 5)) ∧
        Nontrivial (algebra (Localization.AtPrime (Ideal.span {(5 : ℤ)})) (ZMod 5)) ∧
        IsReduced (algebra (Localization.AtPrime (Ideal.span {(5 : ℤ)})) (ZMod 5)) := by
  have h5 : (Ideal.span {(5 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by decide : (5 : ℤ) ≠ 0)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by decide))
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let R := Localization.AtPrime (Ideal.span {(5 : ℤ)})
  have hm_compl (s : (Ideal.span {(5 : ℤ)}).primeCompl) :
      IsUnit ((Int.castRingHom (ZMod 5)) s.1) := by
    refine isUnit_iff_ne_zero.mpr fun hs0 ↦ s.2 ?_
    exact Ideal.mem_span_singleton.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd s.1 5).mp hs0)
  let _ : Algebra R (ZMod 5) := (IsLocalization.lift hm_compl).toAlgebra
  refine ⟨h5, inferInstance, ⟨fun r hr ↦ ?_⟩,
    (toTarget R (ZMod 5)).toRingHom.domain_nontrivial, inferInstance⟩
  by_contra hnr
  have hrmax : r ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.mem_maximalIdeal r).mpr (mem_nonunits_iff.mpr hnr)
  obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj (Ideal.span {(5 : ℤ)}).primeCompl r
  have hamax : algebraMap ℤ R a ∈ IsLocalRing.maximalIdeal R :=
    has ▸ Ideal.mul_mem_right _ _ hrmax
  have ham : a ∈ Ideal.span {(5 : ℤ)} :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff R (Ideal.span {(5 : ℤ)}) a).mp hamax
  have ha0 : (Int.castRingHom (ZMod 5)) a = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mpr (Ideal.mem_span_singleton.mp ham)
  have hprod : algebraMap R (ZMod 5) r * (Int.castRingHom (ZMod 5)) s.1 = 0 := by
    have h1 := congrArg (algebraMap R (ZMod 5)) has
    rw [map_mul] at h1
    have hlift_s : algebraMap R (ZMod 5) (algebraMap ℤ R s.1) = (Int.castRingHom (ZMod 5)) s.1 :=
      IsLocalization.lift_eq hm_compl s.1
    have hlift_a : algebraMap R (ZMod 5) (algebraMap ℤ R a) = (Int.castRingHom (ZMod 5)) a :=
      IsLocalization.lift_eq hm_compl a
    rw [hlift_s, hlift_a, ha0] at h1
    exact h1
  exact hr.ne_zero ((hm_compl s).mul_left_eq_zero.mp hprod)

private theorem isLocalHom_zmod_nine_three :
    IsLocalHom (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) :=
  ⟨fun x hx ↦ by
    revert x hx
    decide⟩

/-- Proper nonzero nilradical witness: for the local ring `ZMod 9` equipped with its local residue
homomorphism `ZMod.castHom : ZMod 9 →+* ZMod 3`, the nilradical of `algebra (ZMod 9) (ZMod 3)` is
neither `⊥` nor `⊤`. -/
theorem nilradical_zmod_nine_ne_bot_and_ne_top :
    let _ : Algebra (ZMod 9) (ZMod 3) := (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)).toAlgebra
    nilradical (algebra (ZMod 9) (ZMod 3)) ≠ ⊥ ∧
      nilradical (algebra (ZMod 9) (ZMod 3)) ≠ ⊤ := by
  intro instAlg
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : IsLocalHom (algebraMap (ZMod 9) (ZMod 3)) := isLocalHom_zmod_nine_three
  have : IsLocalRing (ZMod 9) := (algebraMap (ZMod 9) (ZMod 3)).domain_isLocalRing
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have : IsReduced (algebra (ZMod 9) (ZMod 3)) := nilradical_eq_bot_iff.mp hbot
    have : IsReduced (ZMod 9) := (isReduced_iff (ZMod 9) (ZMod 3)).mp this
    have h3 : (3 : ZMod 9) = 0 := IsNilpotent.eq_zero ⟨2, by decide⟩
    exact absurd h3 (by decide)
  · have : Nontrivial (algebra (ZMod 9) (ZMod 3)) :=
      (toTarget (ZMod 9) (ZMod 3)).toRingHom.domain_nontrivial
    have h1 : (1 : algebra (ZMod 9) (ZMod 3)) ∈ nilradical (algebra (ZMod 9) (ZMod 3)) :=
      htop ▸ Submodule.mem_top
    obtain ⟨n, hn⟩ := mem_nilradical.mp h1
    exact one_ne_zero (by rwa [one_pow] at hn)

private theorem isReduced_of_exists_isUnit_mul_eq_zero {R Ω : Type u} [CommRing R]
    [CommRing Ω] [Algebra R Ω] (y : R) (hy : IsUnit (algebraMap R Ω y))
    (hkill : ∀ r ∈ nilradical R, r * y = 0) :
    IsReduced (algebra R Ω) := by
  rw [← nilradical_eq_bot_iff, nilradical_eq_map, Ideal.map_eq_bot_iff_le_ker]
  intro r hr
  have hy' : IsUnit (algebraMap R (algebra R Ω) y) :=
    (isUnit_iff_isUnit_toTarget R Ω _).mpr (by simpa using hy)
  have hprod : algebraMap R (algebra R Ω) r * algebraMap R (algebra R Ω) y = 0 := by
    rw [← map_mul, hkill r hr, map_zero]
  exact RingHom.mem_ker.mpr (hy'.mul_left_eq_zero.mp hprod)

/-- Non-local base sharpness witness: the product ring `ZMod 4 × ZMod 5` is not reduced, whereas
its pointed étale colimit along `RingHom.snd : ZMod 4 × ZMod 5 →+* ZMod 5` is both
nontrivial and
reduced. -/
theorem not_isReduced_prod_and_isReduced_algebra :
    let _ : Algebra (ZMod 4 × ZMod 5) (ZMod 5) := (RingHom.snd (ZMod 4) (ZMod 5)).toAlgebra
    ¬ IsReduced (ZMod 4 × ZMod 5) ∧
      Nontrivial (algebra (ZMod 4 × ZMod 5) (ZMod 5)) ∧
      IsReduced (algebra (ZMod 4 × ZMod 5) (ZMod 5)) := by
  intro instAlg
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨?_, (toTarget (ZMod 4 × ZMod 5) (ZMod 5)).toRingHom.domain_nontrivial, ?_⟩
  · intro hred
    have h2 : ((2 : ZMod 4), (0 : ZMod 5)) = 0 :=
      IsNilpotent.eq_zero ⟨2, Prod.ext (by decide : (2 : ZMod 4) ^ 2 = 0) (by simp)⟩
    have hfst : (2 : ZMod 4) = 0 := congrArg Prod.fst h2
    exact absurd hfst (by decide)
  · refine isReduced_of_exists_isUnit_mul_eq_zero ((0 : ZMod 4), (1 : ZMod 5)) isUnit_one ?_
    rintro ⟨a, b⟩ hab
    obtain ⟨n, hn⟩ := mem_nilradical.mp hab
    have hb : b = 0 := IsNilpotent.eq_zero ⟨n, by simpa using congrArg Prod.snd hn⟩
    subst hb
    ext <;> simp

private theorem poly_sub_C_coeff_zero_gen {S : Type*} [CommRing S] (p : S[X]) :
    p - Polynomial.C (p.coeff 0) = Polynomial.X * p.divX := by
  linear_combination -(Polynomial.X_mul_divX_add p)

private noncomputable def sharpIdeal : Ideal (ℚ[X][X]) :=
  Ideal.span {Polynomial.X ^ 2, Polynomial.C (Polynomial.X : ℚ[X]) * Polynomial.X}

private def SharpQuot : Type := ℚ[X][X] ⧸ sharpIdeal

private noncomputable instance instCommRingSharpQuot : CommRing SharpQuot :=
  Ideal.Quotient.commRing sharpIdeal

private noncomputable def sharpMk : ℚ[X][X] →+* SharpQuot :=
  Ideal.Quotient.mk sharpIdeal

private theorem sharpIdeal_coeff {f : ℚ[X][X]} (hf : f ∈ sharpIdeal) :
    f.coeff 0 = 0 ∧ (Polynomial.X : ℚ[X]) ∣ f.coeff 1 := by
  refine Submodule.span_induction
    (p := fun f _ ↦ f.coeff 0 = 0 ∧ (Polynomial.X : ℚ[X]) ∣ f.coeff 1)
    ?_ ⟨Polynomial.coeff_zero 0, dvd_zero _⟩
    (fun f₁ f₂ _ _ h₁ h₂ ↦ ⟨by rw [Polynomial.coeff_add, h₁.1, h₂.1, add_zero],
      by rw [Polynomial.coeff_add]; exact dvd_add h₁.2 h₂.2⟩)
    (fun g f _ hf01 ↦ ?_) hf
  · rintro f (rfl | rfl)
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, ⟨1, by simp⟩⟩
  · rw [smul_eq_mul]
    refine ⟨by rw [Polynomial.mul_coeff_zero, hf01.1, mul_zero], ?_⟩
    have hf_eq : f = Polynomial.X * f.divX := by
      simpa [hf01.1] using poly_sub_C_coeff_zero_gen f
    have h1_eq : f.coeff 1 = f.divX.coeff 0 := by
      conv_lhs => rw [hf_eq]
      simp
    have hgfx : (g * f).coeff 1 = g.coeff 0 * f.coeff 1 := by
      calc (g * f).coeff 1 = (g * (Polynomial.X * f.divX)).coeff 1 := by rw [← hf_eq]
        _ = (Polynomial.X * (g * f.divX)).coeff 1 := by ring_nf
        _ = (g * f.divX).coeff 0 := by simp
        _ = g.coeff 0 * f.divX.coeff 0 := Polynomial.mul_coeff_zero g f.divX
        _ = g.coeff 0 * f.coeff 1 := by rw [← h1_eq]
    rw [hgfx]
    exact dvd_mul_of_dvd_right hf01.2 _

private noncomputable def sharpToPoly : SharpQuot →+* ℚ[X] :=
  Ideal.Quotient.lift sharpIdeal (Polynomial.evalRingHom 0) fun f hf ↦ by
    change f.eval 0 = 0
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    exact (sharpIdeal_coeff hf).1

private noncomputable def sharpToRat : SharpQuot →+* ℚ :=
  (Polynomial.evalRingHom 0).comp sharpToPoly

private instance sharpKer_isPrime : (RingHom.ker sharpToRat).IsPrime :=
  RingHom.ker_isPrime sharpToRat

/-- Sharpness of the local-homomorphism hypothesis for reducedness descent over a *local* base
ring: there exist a non-reduced local ring `R` (`(ℚ[X, Y] ⧸ (X ^ 2, X * Y))_(X, Y)`) and a
field `Ω` (`ℚ(Y)`) equipped with a non-local `R`-algebra structure whose pointed étale colimit
`algebra R Ω` is both nontrivial and reduced. -/
theorem exists_isLocalRing_not_isReduced_and_isReduced_algebra :
    ∃ (R Ω : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : Field Ω) (_ : Algebra R Ω),
      ¬ IsLocalHom (algebraMap R Ω) ∧ ¬ IsReduced R ∧
        Nontrivial (algebra R Ω) ∧ IsReduced (algebra R Ω) := by
  let m : Ideal SharpQuot := RingHom.ker sharpToRat
  let R : Type := Localization.AtPrime m
  let Ω : Type := FractionRing ℚ[X]
  let φΩ : SharpQuot →+* Ω := (algebraMap ℚ[X] Ω).comp sharpToPoly
  have hm_compl (s : m.primeCompl) : IsUnit (φΩ s.1) := by
    refine isUnit_iff_ne_zero.mpr fun hs0 ↦ s.2 ?_
    have hp0 : sharpToPoly s.1 = 0 :=
      (IsFractionRing.injective ℚ[X] Ω) (by simpa [φΩ] using hs0)
    change Polynomial.eval 0 (sharpToPoly s.1) = 0
    rw [hp0, Polynomial.eval_zero]
  let α : R →+* Ω := IsLocalization.lift hm_compl
  let _ : Algebra R Ω := α.toAlgebra
  have halg : algebraMap R Ω = α := rfl
  let yA : SharpQuot := sharpMk (Polynomial.C Polynomial.X)
  let yR : R := algebraMap SharpQuot R yA
  have hy_mem : yA ∈ m := by
    change Polynomial.eval 0 (Polynomial.eval 0 (Polynomial.C (Polynomial.X : ℚ[X]))) = 0
    simp
  have hy_unit_Ω : IsUnit (algebraMap R Ω yR) := by
    rw [halg, IsLocalization.lift_eq hm_compl]
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
    have h1 : sharpToPoly yA = Polynomial.X := by
      change Polynomial.eval 0 (Polynomial.C (Polynomial.X : ℚ[X])) = Polynomial.X
      simp
    have hmap0 : algebraMap ℚ[X] Ω Polynomial.X = algebraMap ℚ[X] Ω 0 := by
      rw [map_zero, ← h1]
      exact h0
    exact Polynomial.X_ne_zero (IsFractionRing.injective ℚ[X] Ω hmap0)
  refine ⟨R, Ω, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_,
    (toTarget R Ω).toRingHom.domain_nontrivial, ?_⟩
  · intro hloc
    have hy_max : yR ∈ IsLocalRing.maximalIdeal R :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff R m yA).mpr hy_mem
    have hy_unit_R : IsUnit yR := isUnit_of_map_unit (algebraMap R Ω) yR hy_unit_Ω
    exact Ideal.notMem_of_isUnit (IsLocalRing.maximalIdeal R) hy_unit_R hy_max
  · intro hred
    let xA : SharpQuot := sharpMk Polynomial.X
    have hxA2 : xA ^ 2 = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem (I := sharpIdeal)).mpr
        (by rw [sharpIdeal]; exact Ideal.subset_span (by simp))
    have hxR2 : (algebraMap SharpQuot R xA) ^ 2 = 0 := by rw [← map_pow, hxA2, map_zero]
    have hxR0 : algebraMap SharpQuot R xA = 0 := IsNilpotent.eq_zero ⟨2, hxR2⟩
    obtain ⟨⟨s, hs⟩, hsx⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl R xA).mp hxR0
    obtain ⟨q, hq⟩ : ∃ q : ℚ[X][X], sharpMk q = s := Ideal.Quotient.mk_surjective s
    have hqx : q * Polynomial.X ∈ sharpIdeal := by
      apply (Ideal.Quotient.eq_zero_iff_mem (I := sharpIdeal)).mp
      change sharpMk (q * Polynomial.X) = 0
      rw [map_mul, hq]
      exact hsx
    obtain ⟨k, hk⟩ : (Polynomial.X : ℚ[X]) ∣ q.coeff 0 := by
      simpa using (sharpIdeal_coeff hqx).2
    apply hs
    rw [← hq]
    change Polynomial.eval 0 (q.eval 0) = 0
    have hq0 : q.eval 0 = q.coeff 0 := (Polynomial.coeff_zero_eq_eval_zero q).symm
    rw [hq0, hk]
    simp
  · refine isReduced_of_exists_isUnit_mul_eq_zero yR hy_unit_Ω fun r hr ↦ ?_
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj m.primeCompl r
    have hαr : α r = 0 := IsNilpotent.eq_zero ((mem_nilradical.mp hr).map α)
    have hφΩa : φΩ a = 0 := by
      have h1 := congrArg α has
      rw [map_mul, hαr, zero_mul, IsLocalization.lift_eq hm_compl] at h1
      exact h1.symm
    have hφPolya : sharpToPoly a = 0 :=
      (IsFractionRing.injective ℚ[X] Ω) (by simpa [φΩ] using hφΩa)
    obtain ⟨p, rfl⟩ : ∃ p : ℚ[X][X], sharpMk p = a := Ideal.Quotient.mk_surjective a
    have hp0 : p.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact hφPolya
    set d := p.divX
    have hp_eq : p = Polynomial.X * d := by
      simpa [hp0, d] using poly_sub_C_coeff_zero_gen p
    have hpy_mem : p * Polynomial.C (Polynomial.X : ℚ[X]) ∈ sharpIdeal := by
      have hgen : Polynomial.C (Polynomial.X : ℚ[X]) * Polynomial.X ∈ sharpIdeal := by
        rw [sharpIdeal]
        exact Ideal.subset_span (by simp)
      have heq : p * Polynomial.C (Polynomial.X : ℚ[X]) =
          d * (Polynomial.C (Polynomial.X : ℚ[X]) * Polynomial.X) := by
        rw [hp_eq]; ring
      rw [heq]
      exact Ideal.mul_mem_left sharpIdeal d hgen
    have hay : sharpMk p * yA = 0 := by
      change Ideal.Quotient.mk sharpIdeal p * Ideal.Quotient.mk sharpIdeal _ = 0
      rw [← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hpy_mem
    have hs_unit : IsUnit (algebraMap SharpQuot R s.1) := IsLocalization.map_units R s
    have hprod_s : (r * yR) * algebraMap SharpQuot R s.1 = 0 := by
      calc (r * yR) * algebraMap SharpQuot R s.1
          = (r * algebraMap SharpQuot R s.1) * yR := by ring
        _ = algebraMap SharpQuot R (sharpMk p) * yR := by rw [has]
        _ = algebraMap SharpQuot R (sharpMk p * yA) := by rw [← map_mul]
        _ = 0 := by rw [hay, map_zero]
    exact hs_unit.mul_left_eq_zero.mp hprod_s

end Witnesses

end PaperLib.StrictHenselization
