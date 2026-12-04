module

public import PaperLib.AlgebraicGeometry.ReductiveGroupTorsor.EssentialDimension.Basic

import PaperLib.AlgebraicGeometry.ReductiveGroupTorsor.PrimeClosure
import Mathlib.FieldTheory.KummerExtension
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Hom
import TauCeti.FieldTheory.ArtinSchreier.Basic
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension

/-!
# Essential Dimension and Essential $p$-Dimension: Subgroup Bounds, Vanishing, and Witnesses

Develops subgroup monotonicity and prime-to-$p$ subgroup invariance of essential ($p$-)dimension
for smooth finite commutative Hopf algebras, prime-to-$p$ vanishing and the divisibility lower
bound $\mathrm{ed}_F(H; p) \ge 1$ when $p \mid \dim_F H$, and exact computations and non-vacuity
witnesses for constant finite groups.

## Main declarations

- `AlgebraicGeometry.HopfTorsorClass.essentialDim_pushforward_le`,
  `AlgebraicGeometry.HopfTorsorClass.essentialDim_le_pushforward_of_surjective`,
  `AlgebraicGeometry.HopfTorsorClass.essentialDim_pushforward_eq_of_surjective`,
  `AlgebraicGeometry.HopfTorsorClass.surjective_pushforward_of_isPClosed`:
  pushforward invariance of torsor-class essential dimension along closed subgroup schemes and
  surjectivity of pushforward over $p$-closed fields for prime-to-$p$ index subgroups.
- `HopfAlgebra.essentialDim_le_of_surjective`, `HopfAlgebra.essentialDimAt_le_of_surjective`,
  `HopfAlgebra.essentialDimAt_eq_of_surjective`,
  `HopfAlgebra.essentialDim_coordinateRing_subgroup_le`,
  `HopfAlgebra.essentialDimAt_coordinateRing_subgroup_le`,
  `HopfAlgebra.essentialDimAt_coordinateRing_subgroup_eq`:
  subgroup monotonicity and prime-to-$p$ subgroup invariance for smooth finite group schemes and
  constant finite groups.
- `HopfAlgebra.essentialDimAt_eq_zero_of_not_dvd_finrank`,
  `HopfAlgebra.one_le_essentialDimAt_of_dvd_finrank`,
  `HopfAlgebra.essentialDimAt_eq_zero_iff_not_dvd_finrank`:
  prime-to-$p$ vanishing and divisibility lower bound $\mathrm{ed}_F(H; p) \ge 1$ when
  $p \mid \dim_F H$.
- `HopfAlgebra.essentialDim_coordinateRing_punit`,
  `HopfAlgebra.essentialDimAt_coordinateRing_punit`,
  `HopfAlgebra.essentialDimAt_coordinateRing_zmodThree_two`,
  `HopfAlgebra.essentialDim_coordinateRing_zmod_le_one_of_charP`,
  `HopfAlgebra.essentialDimAt_coordinateRing_zmod_eq_one_of_charP`,
  `HopfAlgebra.essentialDim_coordinateRing_zmod_eq_one_of_charP`,
  `HopfAlgebra.essentialDim_zmodTwo_witnesses`:
  exact computations and non-vacuity witnesses.
-/

public section

open scoped IntermediateField PaperLib.HopfAlgebra
open TauCeti
open PaperLib.HopfAlgebra (IsSmoothFinite)

universe u

/-! ### 1. Subgroup monotonicity and prime-to-$p$ subgroup invariance -/

namespace AlgebraicGeometry

section SubgroupInvariance

variable {F H H' K : Type u} [Field F]
  [CommRing H] [HopfAlgebra F H] [IsSmoothFinite F H]
  [CommRing H'] [HopfAlgebra F H'] [IsSmoothFinite F H']
  [Field K] [Algebra F K]

/-- Pushforward along any bialgebra morphism of smooth finite Hopf algebras does not increase
essential dimension. -/
theorem HopfTorsorClass.essentialDim_pushforward_le (φ : H →ₐc[F] H')
    (α : PaperLib.AlgebraicGeometry.HopfTorsorClass F H' K) :
    HopfTorsorClass.essentialDim (HopfTorsorClass.pushforward φ α) ≤
      HopfTorsorClass.essentialDim α := by
  obtain ⟨K₀, hdesc, htr⟩ := HopfTorsorClass.exists_descendsTo_essentialDim α
  obtain ⟨α₀, rfl⟩ :=
    (PaperLib.AlgebraicGeometry.HopfTorsorClass.descendsTo_iff _ _).mp hdesc
  refine (HopfTorsorClass.essentialDim_le_of_descendsTo (K₀ := K₀) <|
    (PaperLib.AlgebraicGeometry.HopfTorsorClass.descendsTo_iff _ _).mpr
    ⟨HopfTorsorClass.pushforward φ α₀,
      HopfTorsorClass.pushforward_baseChange φ K₀.val α₀⟩).trans htr.le

omit [IsSmoothFinite F H] [IsSmoothFinite F H'] in
private lemma sepClosedPointsMapDomain_injective {π : H →ₐc[F] H'}
    (hπ : Function.Surjective π) :
    Function.Injective (HopfAlgebra.sepClosedPointsMapDomain (K := K) π) := fun _ _ h ↦
  HopfAlgebra.SepClosedPoints.ext fun y ↦ let ⟨x, hx⟩ := hπ y; hx ▸ by
    simpa only [HopfAlgebra.toAlgHom_sepClosedPointsMapDomain, AlgHom.comp_apply,
      BialgHom.coe_toAlgHom] using
      congrArg (fun p : HopfAlgebra.SepClosedPoints F H K ↦ p.toAlgHom x) h

private lemma index_range_sepClosedPointsMapDomain {π : H →ₐc[F] H'}
    (hπ : Function.Surjective π) :
    (HopfAlgebra.sepClosedPointsMapDomain (K := K) π).toMonoidHom.range.index =
      Module.finrank F H / Module.finrank F H' := by
  let i := HopfAlgebra.sepClosedPointsMapDomain (K := K) π
  have hinj := sepClosedPointsMapDomain_injective (K := K) hπ
  have hcard_range : Nat.card i.toMonoidHom.range = Module.finrank F H' := by
    rw [Nat.card_congr (MulEquiv.ofBijective i.toMonoidHom.rangeRestrict
        ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), i.toMonoidHom.rangeRestrict_surjective⟩
        ).toEquiv.symm, HopfAlgebra.natCard_sepClosedPoints_eq_finrank]
  have hlag := Subgroup.index_mul_card i.toMonoidHom.range
  rw [hcard_range, HopfAlgebra.natCard_sepClosedPoints_eq_finrank] at hlag
  have : Nontrivial H' := (Bialgebra.counitAlgHom F H').domain_nontrivial
  exact Nat.eq_div_of_mul_eq_left Module.finrank_pos.ne' hlag

private lemma exists_twisted_cocycle_subgroup_lift {K₀ : Type u} [Field K₀] [Algebra F K₀]
    {π : H →ₐc[F] H'} (σ : K₀ →ₐ[F] K)
    (σs : let _ : Algebra K₀ K := σ.toRingHom.toAlgebra
      SeparableClosure K₀ →ₐ[K₀] SeparableClosure K)
    {α₀ : PaperLib.AlgebraicGeometry.HopfTorsorClass F H K₀}
    {α' : PaperLib.AlgebraicGeometry.HopfTorsorClass F H' K}
    (hα₀ : α₀.baseChange σ = HopfTorsorClass.pushforward π α') :
    let _ : Algebra K₀ K := σ.toRingHom.toAlgebra
    have _ : IsScalarTower F K₀ K := .of_algebraMap_eq fun r ↦ (σ.commutes r).symm
    have _ : IsScalarTower F K₀ (SeparableClosure K) := .of_algebraMap_eq fun r ↦ by
      rw [IsScalarTower.algebraMap_apply F K (SeparableClosure K),
        IsScalarTower.algebraMap_apply F K₀ K, ← IsScalarTower.algebraMap_apply K₀ K]
    ∃ (d : NonabelianH1.Cocycle (AbsoluteGaloisGroup K₀) (HopfAlgebra.SepClosedPoints F H K₀))
      (c' : NonabelianH1.Cocycle (AbsoluteGaloisGroup K) (HopfAlgebra.SepClosedPoints F H' K)),
      NonabelianH1.mk c' = hopfTorsorClassEquivNonabelianH1 F H' K α' ∧
      ∀ τ : AbsoluteGaloisGroup K,
        HopfAlgebra.sepClosedPointsMapValue (σs.restrictScalars F)
          (d (absoluteGaloisGroupMap σs τ)) =
          HopfAlgebra.sepClosedPointsMapDomain (K := K) π (c' τ) := by
  let _ : Algebra K₀ K := σ.toRingHom.toAlgebra
  have _ : IsScalarTower F K₀ K := .of_algebraMap_eq fun r ↦ (σ.commutes r).symm
  have _ : IsScalarTower F K₀ (SeparableClosure K) := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply F K (SeparableClosure K),
      IsScalarTower.algebraMap_apply F K₀ K, ← IsScalarTower.algebraMap_apply K₀ K]
  let res := absoluteGaloisGroupMap σs
  let jH := HopfAlgebra.sepClosedPointsMapValueEquiv (H₁ := H) (σs.restrictScalars F)
  let iK := HopfAlgebra.sepClosedPointsMapDomain (K := K) π
  obtain ⟨c₀, hc₀⟩ := NonabelianH1.mk_surjective (hopfTorsorClassEquivNonabelianH1 F H K₀ α₀)
  obtain ⟨c', hc'⟩ := NonabelianH1.mk_surjective (hopfTorsorClassEquivNonabelianH1 F H' K α')
  have hH1_eq : NonabelianH1.mk (c₀.map res
      (HopfAlgebra.sepClosedPointsMapValue (σs.restrictScalars F))
      (sepClosedPointsMapValue_absoluteGaloisGroupMap_smul σs)) =
      NonabelianH1.mk (c'.map (ContinuousMonoidHom.id _) iK
        (fun τ g ↦ by rw [ContinuousMonoidHom.coe_id, id_eq]
                      exact HopfAlgebra.sepClosedPointsMapDomain_smul π τ g)) := by
    have h1 := congrArg (hopfTorsorClassEquivNonabelianH1 F H K) hα₀
    rw [hopfTorsorClassEquivNonabelianH1_baseChange σ σs α₀, ← hc₀, NonabelianH1.map_mk] at h1
    change _ = hopfTorsorClassEquivNonabelianH1 F H K (HopfTorsorClass.pushforward π α') at h1
    rw [HopfTorsorClass.pushforward_def, Equiv.apply_symm_apply, ← hc', NonabelianH1.map_mk] at h1
    exact h1
  obtain ⟨g, hg⟩ := NonabelianH1.mk_eq_mk_iff.mp hH1_eq
  refine ⟨c₀.twist (jH.symm g), c', hc', fun τ ↦ ?_⟩
  have hτ := hg τ
  rw [NonabelianH1.Cocycle.map_apply, NonabelianH1.Cocycle.map_apply,
    ContinuousMonoidHom.coe_id, id_eq] at hτ
  rw [NonabelianH1.Cocycle.twist_apply, map_mul, map_mul, map_inv,
    sepClosedPointsMapValue_absoluteGaloisGroupMap_smul,
    ← HopfAlgebra.sepClosedPointsMapValueEquiv_apply, MulEquiv.apply_symm_apply, ← hτ]

private lemma exists_fixedField_embedding_of_cocycle {K₀ : Type u} [Field K₀] [Algebra F K₀]
    [Algebra K₀ K] [IsScalarTower F K₀ (SeparableClosure K)]
    {π : H →ₐc[F] H'} (σs : SeparableClosure K₀ →ₐ[K₀] SeparableClosure K)
    {d : NonabelianH1.Cocycle (AbsoluteGaloisGroup K₀) (HopfAlgebra.SepClosedPoints F H K₀)}
    {c' : NonabelianH1.Cocycle (AbsoluteGaloisGroup K) (HopfAlgebra.SepClosedPoints F H' K)}
    (hd_res : ∀ τ : AbsoluteGaloisGroup K,
      HopfAlgebra.sepClosedPointsMapValue (σs.restrictScalars F) (d (absoluteGaloisGroupMap σs τ)) =
        HopfAlgebra.sepClosedPointsMapDomain (K := K) π (c' τ)) :
    ∃ (L₀ : Type u) (_ : Field L₀) (_ : Algebra F L₀) (_ : Algebra K₀ L₀)
      (_ : IsScalarTower F K₀ L₀) (ι : L₀ →ₐ[K₀] SeparableClosure K₀) (φ : L₀ →ₐ[K₀] K),
      FiniteDimensional K₀ L₀ ∧
      (∀ τ ∈ ι.fieldRange.fixingSubgroup,
        d τ ∈ (HopfAlgebra.sepClosedPointsMapDomain (K := K₀) π).toMonoidHom.range) ∧
      ∀ x : L₀, algebraMap K (SeparableClosure K) (φ x) = σs (ι x) := by
  classical
  let res := absoluteGaloisGroupMap σs
  let jH := HopfAlgebra.sepClosedPointsMapValueEquiv (H₁ := H) (σs.restrictScalars F)
  let jH' := HopfAlgebra.sepClosedPointsMapValueEquiv (H₁ := H') (σs.restrictScalars F)
  let i₀ := HopfAlgebra.sepClosedPointsMapDomain (K := K₀) π
  let iK := HopfAlgebra.sepClosedPointsMapDomain (K := K) π
  let S₀ : Subgroup (HopfAlgebra.SepClosedPoints F H K₀) := i₀.toMonoidHom.range
  have hS₀_smul (τ : AbsoluteGaloisGroup K₀) {x : HopfAlgebra.SepClosedPoints F H K₀}
      (hx : x ∈ S₀) : τ • x ∈ S₀ :=
    let ⟨y, hy⟩ := hx
    ⟨τ • y, by
      change i₀ (τ • y) = τ • x
      rw [HopfAlgebra.sepClosedPointsMapDomain_smul]; exact congrArg (τ • ·) hy⟩
  let U : Subgroup (AbsoluteGaloisGroup K₀) :=
    { carrier := {τ | d τ ∈ S₀}
      one_mem' := by simp [NonabelianH1.Cocycle.apply_one]
      mul_mem' := fun h₁ h₂ ↦ by
        change d _ ∈ S₀; rw [NonabelianH1.Cocycle.apply_mul]; exact S₀.mul_mem h₁ (hS₀_smul _ h₂)
      inv_mem' := fun hτ ↦ by
        change d _ ∈ S₀; rw [NonabelianH1.Cocycle.apply_inv]; exact hS₀_smul _ (S₀.inv_mem hτ) }
  have hU_open : IsOpen (U : Set (AbsoluteGaloisGroup K₀)) := by
    change IsOpen (d ⁻¹' (S₀ : Set _)); exact (isOpen_discrete (S₀ : Set _)).preimage d.continuous
  have hcomm (y : HopfAlgebra.SepClosedPoints F H' K₀) : jH (i₀ y) = iK (jH' y) :=
    HopfAlgebra.SepClosedPoints.ext fun x ↦ by simp [jH, jH', i₀, iK]
  have hres_mem_U (τ : AbsoluteGaloisGroup K) : res τ ∈ U :=
    ⟨jH'.symm (c' τ), jH.injective <| by
      change jH (i₀ (jH'.symm (c' τ))) = jH (d (res τ))
      rw [hcomm, MulEquiv.apply_symm_apply, HopfAlgebra.sepClosedPointsMapValueEquiv_apply, hd_res]⟩
  let Uc : ClosedSubgroup (AbsoluteGaloisGroup K₀) := ⟨U, U.isClosed_of_isOpen hU_open⟩
  let L₀ : IntermediateField K₀ (SeparableClosure K₀) := IntermediateField.fixedField U
  have hfix : L₀.fixingSubgroup = U := InfiniteGalois.fixingSubgroup_fixedField Uc
  have hL₀_fin : FiniteDimensional K₀ L₀ :=
    (InfiniteGalois.isOpen_iff_finite L₀).mp (hfix.symm ▸ hU_open)
  have hmem_K (x : L₀) : σs x.1 ∈ Set.range (algebraMap K (SeparableClosure K)) := by
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro (τ : AbsoluteGaloisGroup K)
    change τ (σs x.1) = σs x.1
    rw [← absoluteGaloisGroupMap_commutes σs τ x.1]
    exact congrArg σs ((IntermediateField.mem_fixedField_iff U x.1).mp x.2 (res τ) (hres_mem_U τ))
  let φ : L₀ →ₐ[K₀] K :=
    { toFun := fun x ↦ (hmem_K x).choose
      map_one' := (algebraMap K (SeparableClosure K)).injective <| by
        rw [(hmem_K 1).choose_spec, map_one, OneMemClass.coe_one, map_one]
      map_mul' := fun x y ↦ (algebraMap K (SeparableClosure K)).injective <| by
        rw [map_mul, (hmem_K (x * y)).choose_spec, (hmem_K x).choose_spec, (hmem_K y).choose_spec,
          MulMemClass.coe_mul, map_mul]
      map_zero' := (algebraMap K (SeparableClosure K)).injective <| by
        rw [(hmem_K 0).choose_spec, map_zero, ZeroMemClass.coe_zero, map_zero]
      map_add' := fun x y ↦ (algebraMap K (SeparableClosure K)).injective <| by
        rw [map_add, (hmem_K (x + y)).choose_spec, (hmem_K x).choose_spec, (hmem_K y).choose_spec,
          AddMemClass.coe_add, map_add]
      commutes' := fun r ↦ (algebraMap K (SeparableClosure K)).injective <| by
        rw [(hmem_K (algebraMap K₀ L₀ r)).choose_spec]
        change σs (algebraMap K₀ (SeparableClosure K₀) r) =
          algebraMap K (SeparableClosure K) (algebraMap K₀ K r)
        rw [σs.commutes, IsScalarTower.algebraMap_apply K₀ K (SeparableClosure K)] }
  have hfr : L₀.val.fieldRange = L₀ := by
    ext y; exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩
  exact ⟨L₀, inferInstance, inferInstance, inferInstance, inferInstance, L₀.val, φ, hL₀_fin,
    fun τ hτ ↦ by rwa [hfr, hfix] at hτ, fun x ↦ (hmem_K x).choose_spec⟩

omit [IsSmoothFinite F H] [IsSmoothFinite F H'] in
private lemma exists_cocycle_on_fixedField {K₀ L₀ : Type u} [Field K₀] [Algebra F K₀]
    [Field L₀] [Algebra F L₀] [Algebra K₀ L₀] [IsScalarTower F K₀ L₀]
    {π : H →ₐc[F] H'} (hπ : Function.Surjective π)
    (d : NonabelianH1.Cocycle (AbsoluteGaloisGroup K₀) (HopfAlgebra.SepClosedPoints F H K₀))
    (ι : L₀ →ₐ[K₀] SeparableClosure K₀)
    (hfix_in : ∀ τ ∈ ι.fieldRange.fixingSubgroup,
      d τ ∈ (HopfAlgebra.sepClosedPointsMapDomain (K := K₀) π).toMonoidHom.range) :
    have _ : IsScalarTower F K₀ (SeparableClosure L₀) := IsScalarTower.of_algebraMap_eq fun r ↦ by
      rw [IsScalarTower.algebraMap_apply F L₀ (SeparableClosure L₀),
        IsScalarTower.algebraMap_apply F K₀ L₀, ← IsScalarTower.algebraMap_apply K₀ L₀]
    let sEquiv := separableClosureAlgEquiv K₀ L₀ ι
    ∃ d' : NonabelianH1.Cocycle (AbsoluteGaloisGroup L₀) (HopfAlgebra.SepClosedPoints F H' L₀),
      ∀ η : AbsoluteGaloisGroup L₀,
        HopfAlgebra.sepClosedPointsMapDomain (K := L₀) π (d' η) =
          HopfAlgebra.sepClosedPointsMapValue (sEquiv.toAlgHom.restrictScalars F)
            (d (absoluteGaloisGroupMap sEquiv.toAlgHom η)) := by
  classical
  have _ : IsScalarTower F K₀ (SeparableClosure L₀) := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply F L₀ (SeparableClosure L₀),
      IsScalarTower.algebraMap_apply F K₀ L₀, ← IsScalarTower.algebraMap_apply K₀ L₀]
  let sEquiv := separableClosureAlgEquiv K₀ L₀ ι
  let jL₀ := HopfAlgebra.sepClosedPointsMapValue (H₁ := H) (sEquiv.toAlgHom.restrictScalars F)
  let iL₀ := HopfAlgebra.sepClosedPointsMapDomain (K := L₀) π
  have hiL₀_inj := sepClosedPointsMapDomain_injective (K := L₀) hπ
  have hd_lift (η : AbsoluteGaloisGroup L₀) :
      ∃ y : HopfAlgebra.SepClosedPoints F H' L₀,
        iL₀ y = jL₀ (d (absoluteGaloisGroupMap sEquiv.toAlgHom η)) := by
    have h1 := DFunLike.congr_fun (absoluteGaloisGroupMap_separableClosureAlgEquiv K₀ L₀ ι) η
    change absoluteGaloisGroupMap sEquiv.toAlgHom η =
      (absoluteGaloisGroupEquivFixingSubgroup K₀ L₀ ι η : AbsoluteGaloisGroup K₀) at h1
    obtain ⟨y₀, hy₀⟩ := hfix_in _ (h1.symm ▸ (absoluteGaloisGroupEquivFixingSubgroup K₀ L₀ ι η).2)
    exact ⟨HopfAlgebra.sepClosedPointsMapValue (sEquiv.toAlgHom.restrictScalars F) y₀, by
      rw [← hy₀]; exact HopfAlgebra.SepClosedPoints.ext fun x ↦ by simp [iL₀, jL₀]⟩
  let d'Fun (η : AbsoluteGaloisGroup L₀) := (hd_lift η).choose
  have hd'_spec (η : AbsoluteGaloisGroup L₀) :
      iL₀ (d'Fun η) = jL₀ (d (absoluteGaloisGroupMap sEquiv.toAlgHom η)) := (hd_lift η).choose_spec
  have hd'_cont : Continuous d'Fun := by
    rw [continuous_discrete_rng]; intro y
    have hpre : d'Fun ⁻¹' {y} =
        (fun η ↦ jL₀ (d (absoluteGaloisGroupMap sEquiv.toAlgHom η))) ⁻¹' {iL₀ y} := by
      ext η; simp only [Set.mem_preimage, Set.mem_singleton_iff, ← hd'_spec η]
      exact hiL₀_inj.eq_iff.symm
    rw [hpre]
    exact (isOpen_discrete _).preimage (continuous_of_discreteTopology.comp
      (d.continuous.comp (absoluteGaloisGroupMap sEquiv.toAlgHom).continuous))
  exact ⟨⟨d'Fun, hd'_cont, fun η₁ η₂ ↦ hiL₀_inj <| by
    rw [map_mul, HopfAlgebra.sepClosedPointsMapDomain_smul, hd'_spec, hd'_spec, hd'_spec,
      map_mul (absoluteGaloisGroupMap sEquiv.toAlgHom), NonabelianH1.Cocycle.apply_mul, map_mul]
    congr 1; exact sepClosedPointsMapValue_absoluteGaloisGroupMap_smul sEquiv.toAlgHom η₁ _⟩,
    hd'_spec⟩

omit [IsSmoothFinite F H] in
private lemma baseChange_eq_of_cocycle_on_fixedField {K₀ L₀ : Type u} [Field K₀] [Algebra F K₀]
    [Algebra K₀ K] [IsScalarTower F K₀ K] [IsScalarTower F K₀ (SeparableClosure K)]
    [Field L₀] [Algebra F L₀] [Algebra K₀ L₀] [IsScalarTower F K₀ L₀]
    {π : H →ₐc[F] H'} (hπ : Function.Surjective π)
    (σs : SeparableClosure K₀ →ₐ[K₀] SeparableClosure K)
    {d : NonabelianH1.Cocycle (AbsoluteGaloisGroup K₀) (HopfAlgebra.SepClosedPoints F H K₀)}
    {c' : NonabelianH1.Cocycle (AbsoluteGaloisGroup K) (HopfAlgebra.SepClosedPoints F H' K)}
    (hd_res : ∀ τ : AbsoluteGaloisGroup K,
      HopfAlgebra.sepClosedPointsMapValue (σs.restrictScalars F) (d (absoluteGaloisGroupMap σs τ)) =
        HopfAlgebra.sepClosedPointsMapDomain (K := K) π (c' τ))
    (ι : L₀ →ₐ[K₀] SeparableClosure K₀) (φ : L₀ →ₐ[K₀] K)
    (hφ_spec : ∀ x : L₀, algebraMap K (SeparableClosure K) (φ x) = σs (ι x))
    (d' : NonabelianH1.Cocycle (AbsoluteGaloisGroup L₀) (HopfAlgebra.SepClosedPoints F H' L₀))
    (hd'_spec :
      have _ : IsScalarTower F K₀ (SeparableClosure L₀) := IsScalarTower.of_algebraMap_eq fun r ↦ by
        rw [IsScalarTower.algebraMap_apply F L₀ (SeparableClosure L₀),
          IsScalarTower.algebraMap_apply F K₀ L₀, ← IsScalarTower.algebraMap_apply K₀ L₀]
      let sEquiv := separableClosureAlgEquiv K₀ L₀ ι
      ∀ η : AbsoluteGaloisGroup L₀,
        HopfAlgebra.sepClosedPointsMapDomain (K := L₀) π (d' η) =
          HopfAlgebra.sepClosedPointsMapValue (sEquiv.toAlgHom.restrictScalars F)
            (d (absoluteGaloisGroupMap sEquiv.toAlgHom η))) :
    ((hopfTorsorClassEquivNonabelianH1 F H' L₀).symm (NonabelianH1.mk d')).baseChange
        (φ.restrictScalars F) =
      (hopfTorsorClassEquivNonabelianH1 F H' K).symm (NonabelianH1.mk c') := by
  have _ : IsScalarTower F K₀ (SeparableClosure L₀) := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply F L₀ (SeparableClosure L₀),
      IsScalarTower.algebraMap_apply F K₀ L₀, ← IsScalarTower.algebraMap_apply K₀ L₀]
  let _ : Algebra L₀ K := (φ.restrictScalars F).toRingHom.toAlgebra
  have _ : IsScalarTower F L₀ K := .of_algebraMap_eq fun r ↦ ((φ.restrictScalars F).commutes r).symm
  have _ : IsScalarTower F L₀ (SeparableClosure K) := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply F K (SeparableClosure K),
      IsScalarTower.algebraMap_apply F L₀ K, ← IsScalarTower.algebraMap_apply L₀ K]
  let sEquiv := separableClosureAlgEquiv K₀ L₀ ι
  let φs : SeparableClosure L₀ →ₐ[L₀] SeparableClosure K :=
    { toRingHom := σs.toRingHom.comp (separableClosureRingEquiv K₀ L₀ ι).toRingHom
      commutes' := fun x ↦ by
        change σs (separableClosureRingEquiv K₀ L₀ ι (algebraMap L₀ (SeparableClosure L₀) x)) =
          algebraMap K (SeparableClosure K) (φ x)
        rw [separableClosureRingEquiv_algebraMap, hφ_spec] }
  have hφs_s (y : SeparableClosure K₀) : φs (sEquiv.toAlgHom y) = σs y := by
    change σs (separableClosureRingEquiv K₀ L₀ ι (sEquiv y)) = σs y
    rw [separableClosureAlgEquiv_apply, RingEquiv.apply_symm_apply]
  have hres_comp (τ : AbsoluteGaloisGroup K) :
      absoluteGaloisGroupMap sEquiv.toAlgHom (absoluteGaloisGroupMap φs τ) =
        absoluteGaloisGroupMap σs τ := by
    rw [absoluteGaloisGroupMap_eq_iff]; intro y
    apply φs.injective
    change φs _ = φs _
    rw [absoluteGaloisGroupMap_commutes φs τ (sEquiv.toAlgHom y), hφs_s, hφs_s,
      absoluteGaloisGroupMap_commutes σs τ y]
  apply (hopfTorsorClassEquivNonabelianH1 F H' K).injective
  rw [hopfTorsorClassEquivNonabelianH1_baseChange (φ.restrictScalars F) φs,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, NonabelianH1.map_mk]
  congr 1; refine NonabelianH1.Cocycle.ext fun τ ↦ sepClosedPointsMapDomain_injective (K := K) hπ ?_
  rw [NonabelianH1.Cocycle.map_apply]
  have hcomm : HopfAlgebra.sepClosedPointsMapDomain (K := K) π
      (HopfAlgebra.sepClosedPointsMapValue (φs.restrictScalars F)
        (d' (absoluteGaloisGroupMap φs τ))) =
      HopfAlgebra.sepClosedPointsMapValue (φs.restrictScalars F)
        (HopfAlgebra.sepClosedPointsMapDomain (K := L₀) π (d' (absoluteGaloisGroupMap φs τ))) :=
    HopfAlgebra.SepClosedPoints.ext fun x ↦ by simp
  rw [hcomm, hd'_spec, hres_comp, ← hd_res]
  exact HopfAlgebra.SepClosedPoints.ext fun x ↦ by
    simp only [HopfAlgebra.toAlgHom_sepClosedPointsMapValue, AlgHom.comp_apply,
      AlgHom.coe_restrictScalars']; exact hφs_s _

private lemma essentialDim_le_pushforward_of_descends {E : Type u} [Field E] [Algebra F E]
    {π : H →ₐc[F] H'} (hπ : Function.Surjective π) (σ : E →ₐ[F] K)
    {α₀ : PaperLib.AlgebraicGeometry.HopfTorsorClass F H E}
    {α' : PaperLib.AlgebraicGeometry.HopfTorsorClass F H' K}
    (hα₀ : α₀.baseChange σ = HopfTorsorClass.pushforward π α') :
    HopfTorsorClass.essentialDim α' ≤ (Algebra.trdeg F E).toENat := by
  let _ : Algebra E K := σ.toRingHom.toAlgebra
  have _ : IsScalarTower F E K := .of_algebraMap_eq fun r ↦ (σ.commutes r).symm
  have _ : IsScalarTower F E (SeparableClosure K) := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply F K (SeparableClosure K),
      IsScalarTower.algebraMap_apply F E K, ← IsScalarTower.algebraMap_apply E K]
  let σs : SeparableClosure E →ₐ[E] SeparableClosure K := IsSepClosed.lift
  obtain ⟨d, c', hc', hd_res⟩ := exists_twisted_cocycle_subgroup_lift σ σs hα₀
  obtain ⟨L₀, _, _, _, _, ι, φ, hL₀_fin, hfix_in, hφ_spec⟩ :=
    exists_fixedField_embedding_of_cocycle σs hd_res
  obtain ⟨d', hd'_spec⟩ := exists_cocycle_on_fixedField hπ d ι hfix_in
  have hβ'_bc := baseChange_eq_of_cocycle_on_fixedField hπ σs hd_res ι φ hφ_spec d' hd'_spec
  rw [hc', Equiv.symm_apply_apply] at hβ'_bc
  let K₁ : IntermediateField F K := (φ.restrictScalars F).fieldRange
  let eL₀K₁ : L₀ ≃ₐ[F] K₁ := AlgEquiv.ofInjectiveField (φ.restrictScalars F)
  have hdesc' : α'.DescendsTo K₁ :=
    (PaperLib.AlgebraicGeometry.HopfTorsorClass.descendsTo_iff _ _).mpr
    ⟨((hopfTorsorClassEquivNonabelianH1 F H' L₀).symm (NonabelianH1.mk d')).baseChange
        eL₀K₁.toAlgHom, by
      rw [← PaperLib.AlgebraicGeometry.HopfTorsorClass.baseChange_comp,
        show K₁.val.comp eL₀K₁.toAlgHom = φ.restrictScalars F from AlgHom.ext fun _ ↦ rfl, hβ'_bc]⟩
  have htr_L₀ : Algebra.trdeg F L₀ = Algebra.trdeg F E := by
    rw [← trdeg_add_eq (A := L₀) F E, trdeg_eq_zero (R := E) (A := L₀), add_zero]
  calc HopfTorsorClass.essentialDim α'
      ≤ (Algebra.trdeg F K₁).toENat := HopfTorsorClass.essentialDim_le_of_descendsTo hdesc'
    _ = (Algebra.trdeg F L₀).toENat := by rw [AlgEquiv.trdeg_eq eL₀K₁]
    _ = (Algebra.trdeg F E).toENat := by rw [htr_L₀]

/-- For a surjective bialgebra morphism `π : H →ₐc[F] H'` (representing a closed subgroup scheme
$\mathrm{Spec}\,H' \subseteq \mathrm{Spec}\,H$), pushing forward a torsor class does not decrease
essential dimension. -/
theorem HopfTorsorClass.essentialDim_le_pushforward_of_surjective {π : H →ₐc[F] H'}
    (hπ : Function.Surjective π) (α' : PaperLib.AlgebraicGeometry.HopfTorsorClass F H' K) :
    HopfTorsorClass.essentialDim α' ≤
      HopfTorsorClass.essentialDim (HopfTorsorClass.pushforward π α') := by
  obtain ⟨K₀, hdesc, htr⟩ :=
    HopfTorsorClass.exists_descendsTo_essentialDim (HopfTorsorClass.pushforward π α')
  obtain ⟨α₀, hα₀⟩ :=
    (PaperLib.AlgebraicGeometry.HopfTorsorClass.descendsTo_iff _ _).mp hdesc
  exact (essentialDim_le_pushforward_of_descends hπ K₀.val hα₀).trans htr.le

/-- For a surjective bialgebra morphism `π : H →ₐc[F] H'` of smooth finite Hopf algebras,
pushforward preserves essential dimension of every torsor class. -/
theorem HopfTorsorClass.essentialDim_pushforward_eq_of_surjective {π : H →ₐc[F] H'}
    (hπ : Function.Surjective π) (α' : PaperLib.AlgebraicGeometry.HopfTorsorClass F H' K) :
    HopfTorsorClass.essentialDim (HopfTorsorClass.pushforward π α') =
      HopfTorsorClass.essentialDim α' :=
  le_antisymm (HopfTorsorClass.essentialDim_pushforward_le π α')
    (HopfTorsorClass.essentialDim_le_pushforward_of_surjective hπ α')

/-- Over a $p$-closed field $K/F$ ($p$ prime), if `π : H →ₐc[F] H'` is a surjective bialgebra
morphism of smooth finite Hopf algebras whose index $\dim_F H / \dim_F H'$ is not divisible by $p$,
then `HopfTorsorClass.pushforward π` is surjective onto $H^1(K, \mathrm{Spec}\,H)$. -/
theorem HopfTorsorClass.surjective_pushforward_of_isPClosed {p : ℕ} [Fact p.Prime]
    (hK : Field.IsPClosed p K) {π : H →ₐc[F] H'} (hπ : Function.Surjective π)
    (hndvd : ¬ p ∣ Module.finrank F H / Module.finrank F H') :
    Function.Surjective (HopfTorsorClass.pushforward (K := K) π) := by
  classical
  intro α
  let i := HopfAlgebra.sepClosedPointsMapDomain (K := K) π
  have hi_inj := sepClosedPointsMapDomain_injective (K := K) hπ
  let G := HopfAlgebra.SepClosedPoints F H K; let S : Subgroup G := i.toMonoidHom.range
  have hS_smul (σ : AbsoluteGaloisGroup K) {g : G} (hg : g ∈ S) : σ • g ∈ S :=
    let ⟨y, hy⟩ := hg
    ⟨σ • y, by
      change i (σ • y) = σ • g
      rw [HopfAlgebra.sepClosedPointsMapDomain_smul]; exact congrArg (σ • ·) hy⟩
  obtain ⟨c, hc⟩ := NonabelianH1.mk_surjective (hopfTorsorClassEquivNonabelianH1 F H K α)
  let actFun (σ : AbsoluteGaloisGroup K) : G ⧸ S → G ⧸ S :=
    Quotient.map' (fun g ↦ c σ * σ • g) fun g₁ g₂ h ↦ by
      rw [QuotientGroup.leftRel_apply] at h ⊢
      have h1 : (c σ * σ • g₁)⁻¹ * (c σ * σ • g₂) = σ • (g₁⁻¹ * g₂) := by
        rw [smul_mul', smul_inv']; group
      rw [h1]; exact hS_smul σ h
  let _ : MulAction (AbsoluteGaloisGroup K) (G ⧸ S) :=
    { smul := actFun
      one_smul := fun x ↦ QuotientGroup.induction_on x fun g ↦ by
        change ((c 1 * (1 : AbsoluteGaloisGroup K) • g : G) : G ⧸ S) = (g : G ⧸ S)
        rw [NonabelianH1.Cocycle.apply_one, one_smul, one_mul]
      mul_smul := fun σ τ x ↦ QuotientGroup.induction_on x fun g ↦ by
        change ((c (σ * τ) * (σ * τ) • g : G) : G ⧸ S) = ((c σ * σ • (c τ * τ • g) : G) : G ⧸ S)
        rw [NonabelianH1.Cocycle.apply_mul, smul_mul', mul_smul, mul_assoc] }
  let ρ := MulAction.toPermHom (AbsoluteGaloisGroup K) (G ⧸ S)
  have hker_open : IsOpen (ρ.ker : Set (AbsoluteGaloisGroup K)) := by
    have heq : (ρ.ker : Set (AbsoluteGaloisGroup K)) =
        ⋂ x : G ⧸ S, {σ : AbsoluteGaloisGroup K | σ • x = x} := by
      ext σ; simp [ρ, MonoidHom.mem_ker, Equiv.ext_iff]
    rw [heq]; refine isOpen_iInter_of_finite fun x ↦ ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact (isOpen_discrete ({(g : G ⧸ S)} : Set (G ⧸ S))).preimage
      (continuous_of_discreteTopology.comp (c.continuous.mul (continuous_id.smul continuous_const)))
  have hPGroup : IsPGroup p (AbsoluteGaloisGroup K ⧸ ρ.ker) :=
    (Field.isSepPClosed_iff_open_normal p K).mp hK.isSepPClosed ρ.ker hker_open
  let _ : MulAction (AbsoluteGaloisGroup K ⧸ ρ.ker) (G ⧸ S) :=
    MulAction.compHom (G ⧸ S) (QuotientGroup.lift ρ.ker ρ le_rfl)
  have hcard_coset : Nat.card (G ⧸ S) = Module.finrank F H / Module.finrank F H' := by
    rw [← Subgroup.index_eq_card, index_range_sepClosedPointsMapDomain (K := K) hπ]
  obtain ⟨x₀, hx₀⟩ :=
    hPGroup.nonempty_fixed_point_of_prime_not_dvd_card (G ⧸ S) (hcard_coset ▸ hndvd)
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective x₀
  have hfixed (σ : AbsoluteGaloisGroup K) : c.twist g₀ σ ∈ S := by
    have h2 : ((c σ * σ • g₀ : G) : G ⧸ S) = (g₀ : G ⧸ S) := hx₀ (QuotientGroup.mk σ)
    simpa only [NonabelianH1.Cocycle.twist_apply, mul_inv_rev, inv_inv, mul_assoc] using
      S.inv_mem (QuotientGroup.eq.mp h2)
  let c'Fun (σ : AbsoluteGaloisGroup K) := (hfixed σ).choose
  have hc'_spec (σ : AbsoluteGaloisGroup K) : i (c'Fun σ) = c.twist g₀ σ := (hfixed σ).choose_spec
  have hc'_cont : Continuous c'Fun := by
    rw [continuous_discrete_rng]; intro y
    have hpre : c'Fun ⁻¹' {y} = (c.twist g₀) ⁻¹' {i y} := by
      ext σ; simp only [Set.mem_preimage, Set.mem_singleton_iff, ← hc'_spec σ]
      exact hi_inj.eq_iff.symm
    rw [hpre]; exact (isOpen_discrete _).preimage (c.twist g₀).continuous
  let c' : NonabelianH1.Cocycle (AbsoluteGaloisGroup K) (HopfAlgebra.SepClosedPoints F H' K) :=
    ⟨c'Fun, hc'_cont, fun σ τ ↦ hi_inj <| by
      rw [map_mul, HopfAlgebra.sepClosedPointsMapDomain_smul, hc'_spec, hc'_spec, hc'_spec,
        NonabelianH1.Cocycle.apply_mul]⟩
  refine ⟨(hopfTorsorClassEquivNonabelianH1 F H' K).symm (NonabelianH1.mk c'), ?_⟩
  apply (hopfTorsorClassEquivNonabelianH1 F H K).injective
  rw [HopfTorsorClass.pushforward_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    NonabelianH1.map_mk, ← hc]
  have heq_coc : c'.map (ContinuousMonoidHom.id _) i
      (fun σ g ↦ by rw [ContinuousMonoidHom.coe_id, id_eq]
                    exact HopfAlgebra.sepClosedPointsMapDomain_smul π σ g) = c.twist g₀ :=
    NonabelianH1.Cocycle.ext fun σ ↦ by rw [NonabelianH1.Cocycle.map_apply]; exact hc'_spec σ
  rw [heq_coc, NonabelianH1.mk_twist]

end SubgroupInvariance

end AlgebraicGeometry

namespace HopfAlgebra

section SubgroupInvariance

variable {F H H' : Type u} [Field F]
  [CommRing H] [HopfAlgebra F H] [IsSmoothFinite F H]
  [CommRing H'] [HopfAlgebra F H'] [IsSmoothFinite F H']

/-- **Subgroup monotonicity of essential dimension**: for any surjective bialgebra morphism
`π : H →ₐc[F] H'` of smooth finite Hopf algebras, $\mathrm{ed}_F(H') \le \mathrm{ed}_F(H)$. -/
theorem essentialDim_le_of_surjective {π : H →ₐc[F] H'} (hπ : Function.Surjective π) :
    essentialDim F H' ≤ essentialDim F H := by
  rw [essentialDim_le_iff]; intro K _ _ α'
  rw [← AlgebraicGeometry.HopfTorsorClass.essentialDim_pushforward_eq_of_surjective hπ α']
  exact essentialDim_le_essentialDim _

/-- **Subgroup monotonicity of essential $p$-dimension**: for any surjective bialgebra morphism
`π : H →ₐc[F] H'` of smooth finite Hopf algebras, $\mathrm{ed}_F(H'; p) \le \mathrm{ed}_F(H; p)$. -/
theorem essentialDimAt_le_of_surjective {π : H →ₐc[F] H'} (hπ : Function.Surjective π) (p : ℕ) :
    essentialDimAt F H' p ≤ essentialDimAt F H p := by
  rw [essentialDimAt_le_iff]; intro K _ _ hK α'
  rw [← AlgebraicGeometry.HopfTorsorClass.essentialDim_pushforward_eq_of_surjective hπ α']
  exact essentialDim_le_essentialDimAt hK _

/-- **Prime-to-$p$ subgroup invariance of essential $p$-dimension**: if $p$ is prime and
`π : H →ₐc[F] H'` is a surjective bialgebra morphism of smooth finite Hopf algebras with
$p \nmid (\dim_F H / \dim_F H')$, then $\mathrm{ed}_F(H; p) = \mathrm{ed}_F(H'; p)$. -/
theorem essentialDimAt_eq_of_surjective {p : ℕ} [Fact p.Prime] {π : H →ₐc[F] H'}
    (hπ : Function.Surjective π) (hndvd : ¬ p ∣ Module.finrank F H / Module.finrank F H') :
    essentialDimAt F H p = essentialDimAt F H' p := by
  refine le_antisymm ?_ (essentialDimAt_le_of_surjective hπ p)
  rw [essentialDimAt_le_iff]; intro K _ _ hK α
  obtain ⟨α', rfl⟩ :=
    AlgebraicGeometry.HopfTorsorClass.surjective_pushforward_of_isPClosed hK hπ hndvd α
  exact (AlgebraicGeometry.HopfTorsorClass.essentialDim_pushforward_le π α').trans
    (essentialDim_le_essentialDimAt hK α')

end SubgroupInvariance

section ConstantGroupSubgroup

variable (F : Type u) [Field F] {Γ : Type} [Group Γ] [Finite Γ] (Γ' : Subgroup Γ)

private lemma surjective_coordinateBialgHom_subtype :
    Function.Surjective (ConstantGroup.coordinateBialgHom F Γ' Γ Γ'.subtype) := by
  classical
  intro y
  let f : Γ → F := fun g ↦ if hg : g ∈ Γ' then ConstantGroup.functionAlgEquiv F Γ' y ⟨g, hg⟩ else 0
  refine ⟨(ConstantGroup.functionAlgEquiv F Γ).symm f,
    (ConstantGroup.functionAlgEquiv F Γ').injective <| funext fun ⟨g, hg⟩ ↦ ?_⟩
  have hmap := DFunLike.congr_fun (ConstantGroup.coordinateBialgHom_toAlgHom F Γ' Γ Γ'.subtype)
    ((ConstantGroup.functionAlgEquiv F Γ).symm f)
  change ConstantGroup.functionAlgEquiv F Γ'
    ((ConstantGroup.coordinateBialgHom F Γ' Γ Γ'.subtype).toAlgHom
      ((ConstantGroup.functionAlgEquiv F Γ).symm f)) ⟨g, hg⟩ = _
  rw [hmap, ConstantGroup.functionAlgEquiv_coordinateMap_apply, AlgEquiv.apply_symm_apply]
  simp [f, hg]

private lemma finrank_coordinateRing_eq_natCard (G : Type) [Finite G] :
    Module.finrank F (ConstantGroup.coordinateRing F G) = Nat.card G := by
  classical
  let _ := Fintype.ofFinite G
  rw [(ConstantGroup.functionAlgEquiv F G).toLinearEquiv.finrank_eq, Module.finrank_pi,
    Nat.card_eq_fintype_card]

/-- Subgroup monotonicity of essential dimension for constant finite groups. -/
theorem essentialDim_coordinateRing_subgroup_le :
    essentialDim F (ConstantGroup.coordinateRing F Γ') ≤
      essentialDim F (ConstantGroup.coordinateRing F Γ) :=
  essentialDim_le_of_surjective (surjective_coordinateBialgHom_subtype F Γ')

/-- Subgroup monotonicity of essential $p$-dimension for constant finite groups. -/
theorem essentialDimAt_coordinateRing_subgroup_le (p : ℕ) :
    essentialDimAt F (ConstantGroup.coordinateRing F Γ') p ≤
      essentialDimAt F (ConstantGroup.coordinateRing F Γ) p :=
  essentialDimAt_le_of_surjective (surjective_coordinateBialgHom_subtype F Γ') p

/-- **Prime-to-$p$ subgroup invariance for constant finite groups**: if $p$ is prime and
$\Gamma' \le \Gamma$ has index coprime to $p$, then
$\mathrm{ed}_F(\Gamma; p) = \mathrm{ed}_F(\Gamma'; p)$. -/
theorem essentialDimAt_coordinateRing_subgroup_eq {p : ℕ} [Fact p.Prime] (hndvd : ¬ p ∣ Γ'.index) :
    essentialDimAt F (ConstantGroup.coordinateRing F Γ) p =
      essentialDimAt F (ConstantGroup.coordinateRing F Γ') p := by
  refine essentialDimAt_eq_of_surjective (surjective_coordinateBialgHom_subtype F Γ') ?_
  rw [finrank_coordinateRing_eq_natCard, finrank_coordinateRing_eq_natCard]
  rwa [← Subgroup.index_mul_card Γ', Nat.mul_div_cancel _ Nat.card_pos]

end ConstantGroupSubgroup

/-! ### 2. Prime-to-$p$ vanishing and divisibility lower bound -/

private lemma mem_range_of_isAlgebraic_of_isAlgClosed {A B C : Type u} [Field A] [Field B]
    [Field C] [IsAlgClosed B] [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    {z : C} (hz : IsAlgebraic A z) : z ∈ Set.range (algebraMap B C) := by
  have hmin0 : minpoly A z ≠ 0 := minpoly.ne_zero hz.isIntegral
  have hsplits : ((minpoly A z).map (algebraMap A B)).Splits := IsAlgClosed.splits _
  have heval1 : Polynomial.eval₂ (algebraMap B C) z ((minpoly A z).map (algebraMap A B)) = 0 := by
    rw [Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq A B C]; exact minpoly.aeval A z
  rw [hsplits.eq_prod_roots, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_multiset_prod] at heval1
  have hlc : algebraMap B C ((minpoly A z).map (algebraMap A B)).leadingCoeff ≠ 0 := by
    rw [map_ne_zero_iff _ (algebraMap B C).injective, Polynomial.leadingCoeff_ne_zero]
    exact Polynomial.map_ne_zero hmin0
  obtain ⟨q, hq_mem, hq0⟩ := Multiset.mem_map.mp
    (Multiset.prod_eq_zero_iff.mp ((mul_eq_zero.mp heval1).resolve_left hlc))
  obtain ⟨b, -, rfl⟩ := Multiset.mem_map.mp hq_mem
  exact ⟨b, (sub_eq_zero.mp (by simpa using hq0)).symm⟩

private lemma exists_galois_finrank_eq_prime_pClosure (F : Type u) [Field F] (p : ℕ)
    [Fact p.Prime] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra (Field.pClosure p (RatFunc (AlgebraicClosure F))) L),
      FiniteDimensional (Field.pClosure p (RatFunc (AlgebraicClosure F))) L ∧
      IsGalois (Field.pClosure p (RatFunc (AlgebraicClosure F))) L ∧
      Module.finrank (Field.pClosure p (RatFunc (AlgebraicClosure F))) L = p := by
  let Fbar := AlgebraicClosure F; let E := RatFunc Fbar; let K := Field.pClosure p E
  let t : K := algebraMap E K RatFunc.X
  by_cases hchar : CharP F p
  · have : CharP Fbar p := charP_of_injective_algebraMap (algebraMap F Fbar).injective p
    have : CharP E p := charP_of_injective_algebraMap (algebraMap Fbar E).injective p
    have : CharP K p := charP_of_injective_algebraMap (algebraMap E K).injective p
    have hu : ∀ w : K, w ^ p - w ≠ t := fun w hw ↦ by
      let f₀ : Polynomial E := Polynomial.X ^ p - Polynomial.X - Polynomial.C RatFunc.X
      have hf₀_irr : Irreducible f₀ :=
        TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C p
          (RatFunc.pow_sub_ne_X (Fact.out : p.Prime).ne_zero)
      have hf₀_monic : f₀.Monic :=
        (show Polynomial.X ^ p - (Polynomial.X + Polynomial.C RatFunc.X) = f₀ by
          dsimp only [f₀]; ring) ▸ Polynomial.monic_X_pow_sub (by
            rw [Polynomial.degree_X_add_C]; exact_mod_cast (Fact.out : p.Prime).one_lt)
      have hw_root : Polynomial.aeval w f₀ = 0 := by simp [f₀, t, hw]
      have hw_int : IsIntegral E w := ⟨f₀, hf₀_monic, hw_root⟩
      have hmin : minpoly E w = f₀ :=
        (minpoly.eq_of_irreducible_of_monic hf₀_irr hw_root hf₀_monic).symm
      have _ : FiniteDimensional E E⟮w⟯ := IntermediateField.adjoin.finiteDimensional hw_int
      have hndvd := Field.not_dvd_finrank_of_le_pClosure p (E := E) E⟮w⟯
      rw [IntermediateField.adjoin.finrank hw_int, hmin, show f₀.natDegree = p by
        dsimp only [f₀]
        rw [Polynomial.natDegree_sub_C,
          Polynomial.natDegree_X_pow_sub_X (Fact.out : p.Prime).one_lt]] at hndvd
      exact hndvd dvd_rfl
    let f : Polynomial K := Polynomial.X ^ p - Polynomial.X - Polynomial.C t
    have _ : Fact (Irreducible f) := ⟨TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C p hu⟩
    have hy : (AdjoinRoot.root f) ^ p - AdjoinRoot.root f = algebraMap K (AdjoinRoot f) t := by
      have h0 := AdjoinRoot.eval₂_root f; dsimp only [f] at h0
      rwa [Polynomial.eval₂_sub, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C, sub_eq_zero] at h0
    have hgen : K⟮AdjoinRoot.root f⟯ = ⊤ := IntermediateField.adjoin_root_eq_top f
    have hfin_eq : Module.finrank K (AdjoinRoot f) = p :=
      TauCeti.ArtinSchreier.finrank_eq hy hgen hu
    exact ⟨AdjoinRoot f, inferInstance, inferInstance,
      Module.finite_of_finrank_pos (hfin_eq.symm ▸ (Fact.out : p.Prime).pos),
      TauCeti.ArtinSchreier.isGalois hy hgen, hfin_eq⟩
  · have hp_ne : (p : F) ≠ 0 := fun h0 ↦ hchar <| by
      obtain ⟨q, hq⟩ := CharP.exists F
      rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd q ((CharP.cast_eq_zero_iff F q p).mp h0)
        with rfl | rfl
      · have h1 : ((1 : ℕ) : F) = 0 := (@CharP.cast_eq_zero_iff F _ 1 hq 1).mpr dvd_rfl
        exact False.elim (one_ne_zero (Nat.cast_one (R := F) ▸ h1))
      · exact hq
    have _ : NeZero (p : F) := ⟨hp_ne⟩
    have ⟨ζbar, hζbar⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Fbar p
    have hζ_ne : (primitiveRoots p K).Nonempty :=
      ⟨algebraMap E K (algebraMap Fbar E ζbar), (mem_primitiveRoots (Fact.out : p.Prime).pos).mpr <|
        (hζbar.map_of_injective (algebraMap Fbar E).injective).map_of_injective
          (algebraMap E K).injective⟩
    have hf₀_irr : Irreducible (Polynomial.X ^ p - Polynomial.C (RatFunc.X : E)) :=
      irreducible_X_pow_sub_C_of_prime Fact.out fun y hy ↦ by
        have hd0 : algebraMap (Polynomial Fbar) E y.denom ≠ 0 :=
          (map_ne_zero_iff _ (RatFunc.algebraMap_injective Fbar)).mpr y.denom_ne_zero
        have hpoly : y.num ^ p = Polynomial.X * y.denom ^ p := RatFunc.algebraMap_injective Fbar (by
          rw [map_pow, map_mul, map_pow, RatFunc.algebraMap_X, ← div_eq_iff (pow_ne_zero p hd0),
            ← div_pow, y.num_div_denom, hy])
        have hdeg := congrArg Polynomial.natDegree hpoly
        rw [Polynomial.natDegree_pow,
          Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero p y.denom_ne_zero),
          Polynomial.natDegree_X, Polynomial.natDegree_pow] at hdeg
        exact (Fact.out : p.Prime).not_dvd_one ⟨y.num.natDegree - y.denom.natDegree, by
          rw [Nat.mul_sub_left_distrib]; omega⟩
    have hf_irr : Irreducible (Polynomial.X ^ p - Polynomial.C t) :=
      irreducible_X_pow_sub_C_of_prime Fact.out fun w hw ↦ by
        have hf₀_monic : (Polynomial.X ^ p - Polynomial.C (RatFunc.X : E)).Monic :=
          Polynomial.monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero
        have hw_root : Polynomial.aeval w (Polynomial.X ^ p - Polynomial.C (RatFunc.X : E)) = 0 :=
          by simp [hw, t, E]
        have hw_int : IsIntegral E w := ⟨_, hf₀_monic, hw_root⟩
        have hmin : minpoly E w = Polynomial.X ^ p - Polynomial.C (RatFunc.X : E) :=
          (minpoly.eq_of_irreducible_of_monic hf₀_irr hw_root hf₀_monic).symm
        have _ : FiniteDimensional E E⟮w⟯ := IntermediateField.adjoin.finiteDimensional hw_int
        have hndvd := Field.not_dvd_finrank_of_le_pClosure p (E := E) E⟮w⟯
        rw [IntermediateField.adjoin.finrank hw_int, hmin,
          Polynomial.natDegree_X_pow_sub_C] at hndvd
        exact hndvd dvd_rfl
    let L := (Polynomial.X ^ p - Polynomial.C t).SplittingField
    exact ⟨L, inferInstance, inferInstance,
      Polynomial.IsSplittingField.finiteDimensional L (Polynomial.X ^ p - Polynomial.C t),
      isGalois_of_isSplittingField_X_pow_sub_C hζ_ne hf_irr L,
      finrank_of_isSplittingField_X_pow_sub_C hζ_ne hf_irr L⟩

private lemma exists_surj_hom_pClosure_zmod (F : Type u) [Field F] (p : ℕ) [Fact p.Prime] :
    ∃ χ : AbsoluteGaloisGroup (Field.pClosure p (RatFunc (AlgebraicClosure F))) →ₜ*
      Multiplicative (ZMod p), Function.Surjective χ := by
  let K := Field.pClosure p (RatFunc (AlgebraicClosure F))
  obtain ⟨L, _, _, hL_fin, hL_gal, hL_rank⟩ := exists_galois_finrank_eq_prime_pClosure F p
  have hcard_gal : Nat.card Gal(L/K) = p := (IsGalois.card_aut_eq_finrank K L).trans hL_rank
  let eGal : Gal(L/K) ≃* Multiplicative (ZMod p) :=
    (mulEquivOfPrimeCardEq (p := p)
      (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]) hcard_gal).symm
  let j : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let f : AbsoluteGaloisGroup K →* Multiplicative (ZMod p) :=
    eGal.toMonoidHom.comp j.restrictNormalHom
  have hker_open : IsOpen (f.ker : Set (AbsoluteGaloisGroup K)) := by
    have hker : f.ker = j.fieldRange.fixingSubgroup := by
      rw [← j.ker_restrictNormalHom]; ext g
      simp only [MonoidHom.mem_ker, f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        EmbeddingLike.map_eq_one_iff]
    rw [hker]
    exact (InfiniteGalois.isOpen_iff_finite j.fieldRange).mpr
      (Module.Finite.equiv (AlgEquiv.ofInjectiveField j).toLinearEquiv)
  exact ⟨⟨f, f.continuous_of_isOpen_ker hker_open⟩,
    eGal.surjective.comp j.restrictNormalHom_surjective⟩

private lemma eq_one_of_essentialDim_eq_zero_of_isAlgClosed_sub {F H Fbar K : Type u} [Field F]
    [CommRing H] [HopfAlgebra F H] [IsSmoothFinite F H] [Field Fbar] [IsAlgClosed Fbar]
    [Algebra F Fbar] [Field K] [Algebra F K] [Algebra Fbar K] [IsScalarTower F Fbar K]
    {α : PaperLib.AlgebraicGeometry.HopfTorsorClass F H K}
    (h0 : AlgebraicGeometry.HopfTorsorClass.essentialDim α = 0) : α = 1 := by
  obtain ⟨K₀, hdesc, hK₀_alg⟩ := AlgebraicGeometry.HopfTorsorClass.essentialDim_eq_zero_iff.mp h0
  obtain ⟨α₀, rfl⟩ := (PaperLib.AlgebraicGeometry.HopfTorsorClass.descendsTo_iff _ _).mp hdesc
  have hmem (x : K₀) : (x : K) ∈ Set.range (algebraMap Fbar K) := by
    obtain ⟨p, hp0, hp⟩ := hK₀_alg.isAlgebraic x
    have h1 := congrArg K₀.val hp; rw [← Polynomial.aeval_algHom_apply, map_zero] at h1
    exact mem_range_of_isAlgebraic_of_isAlgClosed (B := Fbar) ⟨p, hp0, h1⟩
  let σ : K₀ →ₐ[F] Fbar :=
    { toFun := fun x ↦ (hmem x).choose
      map_one' := (algebraMap Fbar K).injective <| by
        rw [(hmem 1).choose_spec, map_one, OneMemClass.coe_one]
      map_mul' := fun x y ↦ (algebraMap Fbar K).injective <| by
        rw [map_mul, (hmem (x * y)).choose_spec, (hmem x).choose_spec, (hmem y).choose_spec,
          MulMemClass.coe_mul]
      map_zero' := (algebraMap Fbar K).injective <| by
        rw [(hmem 0).choose_spec, map_zero, ZeroMemClass.coe_zero]
      map_add' := fun x y ↦ (algebraMap Fbar K).injective <| by
        rw [map_add, (hmem (x + y)).choose_spec, (hmem x).choose_spec, (hmem y).choose_spec,
          AddMemClass.coe_add]
      commutes' := fun r ↦ (algebraMap Fbar K).injective <| by
        rw [(hmem (algebraMap F K₀ r)).choose_spec, ← IsScalarTower.algebraMap_apply F Fbar K]
        rfl }
  have hcomp : (IsScalarTower.toAlgHom F Fbar K).comp σ = K₀.val :=
    AlgHom.ext fun x ↦ (hmem x).choose_spec
  rw [← hcomp, PaperLib.AlgebraicGeometry.HopfTorsorClass.baseChange_comp,
    Subsingleton.elim (α₀.baseChange σ) 1,
    PaperLib.AlgebraicGeometry.HopfTorsorClass.baseChange_one]

section VanishingAndLowerBound

variable {F H : Type u} [Field F] [CommRing H] [HopfAlgebra F H] [IsSmoothFinite F H]

/-- **Prime-to-$p$ vanishing**: if $p$ is prime and $p \nmid \dim_F H$ for a smooth finite
commutative Hopf algebra $H/F$, then $\mathrm{ed}_F(H; p) = 0$. -/
theorem essentialDimAt_eq_zero_of_not_dvd_finrank {p : ℕ} [Fact p.Prime]
    (hndvd : ¬ p ∣ Module.finrank F H) : essentialDimAt F H p = 0 := by
  have : IsSmoothFinite F F := ⟨⟩
  have hsurj : Function.Surjective (Bialgebra.counitBialgHom F H) := fun r ↦
    ⟨algebraMap F H r, by simp⟩
  rw [essentialDimAt_eq_of_surjective (π := Bialgebra.counitBialgHom F H) hsurj
      (by rwa [Module.finrank_self, Nat.div_one]), essentialDimAt_self]

/-- **Divisibility lower bound on essential $p$-dimension**: if $p$ is prime and $p \mid \dim_F H$
for a smooth finite commutative Hopf algebra $H/F$, then $1 \le \mathrm{ed}_F(H; p)$. -/
theorem one_le_essentialDimAt_of_dvd_finrank {p : ℕ} [Fact p.Prime]
    (hdvd : p ∣ Module.finrank F H) : 1 ≤ essentialDimAt F H p := by
  let Fbar := AlgebraicClosure F; let E := RatFunc Fbar; let K := Field.pClosure p E
  let _ : Algebra Fbar K := RingHom.toAlgebra ((algebraMap E K).comp (algebraMap Fbar E))
  let _ : Algebra F K := RingHom.toAlgebra ((algebraMap Fbar K).comp (algebraMap F Fbar))
  have _ : IsScalarTower F Fbar K := IsScalarTower.of_algebraMap_eq' rfl
  have hK_pclosed : Field.IsPClosed p K := Field.isPClosed_pClosure p E
  have htriv_act (σ : AbsoluteGaloisGroup K) (g : SepClosedPoints F H K) : σ • g = g := by
    let _ : Algebra Fbar (SeparableClosure K) :=
      RingHom.toAlgebra ((algebraMap K (SeparableClosure K)).comp (algebraMap Fbar K))
    have _ : IsScalarTower F Fbar (SeparableClosure K) := IsScalarTower.of_algebraMap_eq fun r ↦ by
      change algebraMap K (SeparableClosure K) (algebraMap F K r) =
        algebraMap K (SeparableClosure K) (algebraMap Fbar K (algebraMap F Fbar r))
      rw [IsScalarTower.algebraMap_apply F Fbar K]
    refine SepClosedPoints.ext fun x ↦ ?_
    rw [SepClosedPoints.toAlgHom_smul_apply]
    obtain ⟨b, hb⟩ := mem_range_of_isAlgebraic_of_isAlgClosed (B := Fbar)
      ((Algebra.IsIntegral.isIntegral (R := F) x |>.map g.toAlgHom).isAlgebraic)
    rw [← hb]; exact AlgEquiv.commutes σ (algebraMap Fbar K b)
  have hcard : p ∣ Nat.card (SepClosedPoints F H K) := by rwa [natCard_sepClosedPoints_eq_finrank]
  obtain ⟨γ, hγ_ord⟩ := exists_prime_orderOf_dvd_card' p hcard
  let ψ : Multiplicative (ZMod p) →* SepClosedPoints F H K :=
    { toFun := fun k ↦ γ ^ k.toAdd.val
      map_one' := by simp
      map_mul' := fun a b ↦ by
        change γ ^ (a.toAdd + b.toAdd).val = γ ^ a.toAdd.val * γ ^ b.toAdd.val
        rw [← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ (hγ_ord ▸ pow_orderOf_eq_one γ)] }
  have hψ_inj : Function.Injective ψ := fun a b hab ↦ by
    change γ ^ a.toAdd.val = γ ^ b.toAdd.val at hab
    have hmod : a.toAdd.val ≡ b.toAdd.val [MOD orderOf γ] := pow_eq_pow_iff_modEq.mp hab
    rw [hγ_ord, Nat.ModEq, Nat.mod_eq_of_lt a.toAdd.val_lt, Nat.mod_eq_of_lt b.toAdd.val_lt] at hmod
    exact Multiplicative.toAdd.injective (ZMod.val_injective p hmod)
  obtain ⟨χ, hχ_surj⟩ := exists_surj_hom_pClosure_zmod F p
  let c : NonabelianH1.Cocycle (AbsoluteGaloisGroup K) (SepClosedPoints F H K) :=
    ⟨fun σ ↦ ψ (χ σ), continuous_of_discreteTopology.comp χ.continuous, fun σ τ ↦ by
      rw [htriv_act, map_mul, map_mul]⟩
  let α : PaperLib.AlgebraicGeometry.HopfTorsorClass F H K :=
    (AlgebraicGeometry.hopfTorsorClassEquivNonabelianH1 F H K).symm (NonabelianH1.mk c)
  have hα_ne : α ≠ 1 := fun h1 ↦ by
    have hH1 : NonabelianH1.mk c = 1 := by
      simpa only [α, Equiv.apply_symm_apply, AlgebraicGeometry.hopfTorsorClassEquivNonabelianH1_one]
        using congrArg (AlgebraicGeometry.hopfTorsorClassEquivNonabelianH1 F H K) h1
    obtain ⟨a, ha⟩ := NonabelianH1.mk_eq_one_iff.mp hH1
    obtain ⟨σ, hσ⟩ := hχ_surj (Multiplicative.ofAdd (1 : ZMod p))
    have h2 := ha σ; rw [htriv_act, inv_mul_cancel] at h2
    have h3 : ψ (Multiplicative.ofAdd (1 : ZMod p)) = ψ 1 := by
      rw [map_one ψ]; simpa [c, hσ] using h2
    exact (one_ne_zero : (1 : ZMod p) ≠ 0) (congrArg Multiplicative.toAdd (hψ_inj h3))
  have hα_ed_ne : AlgebraicGeometry.HopfTorsorClass.essentialDim α ≠ 0 := fun h0 ↦
    hα_ne (eq_one_of_essentialDim_eq_zero_of_isAlgClosed_sub (Fbar := Fbar) h0)
  exact (Order.one_le_iff_ne_zero.mpr hα_ed_ne).trans (essentialDim_le_essentialDimAt hK_pclosed α)

/-- For a smooth finite commutative Hopf algebra $H/F$ and a prime $p$,
$\mathrm{ed}_F(H; p) = 0$ if and only if $p \nmid \dim_F H$. -/
theorem essentialDimAt_eq_zero_iff_not_dvd_finrank {p : ℕ} [Fact p.Prime] :
    essentialDimAt F H p = 0 ↔ ¬ p ∣ Module.finrank F H :=
  ⟨fun h0 hdvd ↦ not_le_of_gt (by decide : (0 : ℕ∞) < 1)
    (h0 ▸ one_le_essentialDimAt_of_dvd_finrank (F := F) (H := H) hdvd),
   essentialDimAt_eq_zero_of_not_dvd_finrank⟩

end VanishingAndLowerBound

/-! ### 3. Exact computations and non-vacuity witnesses -/

section Witnesses

/-- Essential dimension of the trivial constant group `PUnit` is `0`. -/
@[simp, grind =]
theorem essentialDim_coordinateRing_punit (F : Type u) [Field F] :
    essentialDim F (ConstantGroup.coordinateRing F PUnit) = 0 := by
  let e : ConstantGroup.coordinateRing F PUnit ≃ₐc[F] F :=
    BialgEquiv.ofBijective (Bialgebra.counitBialgHom F (ConstantGroup.coordinateRing F PUnit))
      ⟨fun a b h ↦ (ConstantGroup.functionAlgEquiv F PUnit).injective <| funext fun ⟨⟩ ↦ by
        rw [Bialgebra.counitBialgHom_apply, Bialgebra.counitBialgHom_apply,
          ConstantGroup.counit_apply, ConstantGroup.counit_apply] at h; exact h,
       fun r ↦ ⟨algebraMap F _ r, by simp⟩⟩
  rw [essentialDim_eq_of_bialgEquiv e, essentialDim_self]

/-- Essential $p$-dimension of the trivial constant group `PUnit` is `0`. -/
@[simp, grind =]
theorem essentialDimAt_coordinateRing_punit (F : Type u) [Field F] (p : ℕ) :
    essentialDimAt F (ConstantGroup.coordinateRing F PUnit) p = 0 :=
  nonpos_iff_eq_zero.mp <|
    (essentialDimAt_le_essentialDim F _ p).trans (essentialDim_coordinateRing_punit F).le

/-- Prime-to-$2$ vanishing witness on a nontrivial constant group:
$\mathrm{ed}_{\mathbb{F}_2}(\mathbb{Z}/3\mathbb{Z}; 2) = 0$. -/
theorem essentialDimAt_coordinateRing_zmodThree_two :
    essentialDimAt (ZMod 2)
      (ConstantGroup.coordinateRing (ZMod 2) (Multiplicative (ZMod 3))) 2 = 0 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine essentialDimAt_eq_zero_of_not_dvd_finrank ?_
  rw [finrank_coordinateRing_eq_natCard, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  decide

/-- Over any field $F$ of prime char. $p$, $\mathrm{ed}_F(\mathbb{Z}/p\mathbb{Z}) \le 1$. -/
theorem essentialDim_coordinateRing_zmod_le_one_of_charP (F : Type u) [Field F] (p : ℕ)
    [Fact p.Prime] [CharP F p] :
    essentialDim F (ConstantGroup.coordinateRing F (Multiplicative (ZMod p))) ≤ 1 := by
  rw [essentialDim_le_iff]; intro K _ _ α
  obtain ⟨K₀, hdesc, htr⟩ := ConstantGroup.exists_descendsTo_trdeg_le_one_of_charP p α
  exact (AlgebraicGeometry.HopfTorsorClass.essentialDim_le_of_descendsTo hdesc).trans
    (Cardinal.toENat_le_one.mpr htr)

/-- Over any field $F$ of prime char. $p$, $\mathrm{ed}_F(\mathbb{Z}/p\mathbb{Z}; p) = 1$. -/
theorem essentialDimAt_coordinateRing_zmod_eq_one_of_charP (F : Type u) [Field F] (p : ℕ)
    [Fact p.Prime] [CharP F p] :
    essentialDimAt F (ConstantGroup.coordinateRing F (Multiplicative (ZMod p))) p = 1 := by
  refine le_antisymm
    ((essentialDimAt_le_essentialDim F _ p).trans
      (essentialDim_coordinateRing_zmod_le_one_of_charP F p))
    (one_le_essentialDimAt_of_dvd_finrank ?_)
  rw [finrank_coordinateRing_eq_natCard, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Over any field $F$ of prime char. $p$, $\mathrm{ed}_F(\mathbb{Z}/p\mathbb{Z}) = 1$. -/
theorem essentialDim_coordinateRing_zmod_eq_one_of_charP (F : Type u) [Field F] (p : ℕ)
    [Fact p.Prime] [CharP F p] :
    essentialDim F (ConstantGroup.coordinateRing F (Multiplicative (ZMod p))) = 1 :=
  le_antisymm (essentialDim_coordinateRing_zmod_le_one_of_charP F p)
    ((essentialDimAt_coordinateRing_zmod_eq_one_of_charP F p).symm.le.trans
      (essentialDimAt_le_essentialDim F _ p))

/-- Concrete positive witnesses: $\mathrm{ed}_{\mathbb{F}_2}(\mathbb{Z}/2\mathbb{Z}; 2) = 1$ and
$\mathrm{ed}_{\overline{\mathbb{F}}_2}(\mathbb{Z}/2\mathbb{Z}) = 1$. -/
theorem essentialDim_zmodTwo_witnesses :
    essentialDimAt (ZMod 2)
      (ConstantGroup.coordinateRing (ZMod 2) (Multiplicative (ZMod 2))) 2 = 1 ∧
    essentialDim (AlgebraicClosure (ZMod 2))
      (ConstantGroup.coordinateRing (AlgebraicClosure (ZMod 2)) (Multiplicative (ZMod 2))) = 1 :=
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  ⟨essentialDimAt_coordinateRing_zmod_eq_one_of_charP (ZMod 2) 2,
   essentialDim_coordinateRing_zmod_eq_one_of_charP (AlgebraicClosure (ZMod 2)) 2⟩

end Witnesses

end HopfAlgebra

end
