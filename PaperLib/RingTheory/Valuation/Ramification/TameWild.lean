module

public import PaperLib.RingTheory.Valuation.Ramification.Unramified
public import Mathlib.FieldTheory.LinearDisjoint

import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.FieldTheory.SeparableClosure

/-!
# Absolute Inertia and Ramification Fields; Classification and Base Change

Constructs the absolute inertia field `K^i` and absolute ramification field `K^r` of a Henselian
valuation subring `A` inside any algebraic extension `Ω / K`, characterizes finite unramified,
tamely ramified, and purely wildly ramified extensions in terms of `K^i` and `K^r` (including
linear disjointness over `K`), and establishes Kuhlmann's base-change theorem `L₂^r = L₂ · K^r`
together with compositum stability.

All classification predicates, tower laws, and étale/smooth structure theorems from
`PaperLib.RingTheory.Valuation.Ramification.Unramified` are re-exported publicly.

## Main declarations

* `ValuationSubring.absInertiaField`, `ValuationSubring.absRamificationField`: absolute inertia and
  ramification fields `K^i ≤ K^r` inside an algebraic extension `Ω / K`, Galois over `K` when
  `Ω / K` is normal (`isGalois_absInertiaField`, `isGalois_absRamificationField`).
* `ValuationSubring.isUnramifiedValExt_iff_le_absInertiaField`,
  `ValuationSubring.isTameValExt_iff_le_absRamificationField`,
  `ValuationSubring.isPurelyWildValExt_tfae`: classification via `K^i` and `K^r`.
* `ValuationSubring.IsPurelyWildValExt.exists_finrank_eq_pow_ringExpChar`: `[L : K] = p ^ m` for
  finite purely wild `L / K`.
* `ValuationSubring.absRamificationField_baseChange_eq_sup`, `ValuationSubring.isTameValExt_sup`,
  `ValuationSubring.isUnramifiedValExt_sup_over_right`,
  `ValuationSubring.isTameValExt_sup_over_right`,
  `ValuationSubring.isPurelyWildValExt_over_inf_absRamificationField`: base change and composita.
-/

@[expose] public section

open IsLocalRing Polynomial WithZero
open scoped IntermediateField

namespace ValuationSubring

private def restrictEquiv {K L : Type*} [Field K] [Field L] [Algebra K L]
    {F E : IntermediateField K L} (h : F ≤ E) : F ≃ₐ[K] F.restrict h :=
  ⟨⟨fun x ↦ ⟨⟨x.1, h x.2⟩, (IntermediateField.mem_restrict h _).mpr x.2⟩,
    fun x ↦ ⟨x.1.1, (IntermediateField.mem_restrict h _).mp x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

private def extendEquiv {K L : Type*} [Field K] [Field L] [Algebra K L]
    {F E : IntermediateField K L} (h : F ≤ E) :
    let _ : Algebra F E := (IntermediateField.inclusion h).toAlgebra
    IntermediateField.extendScalars h ≃ₐ[F] E := by
  let _ : Algebra F E := (IntermediateField.inclusion h).toAlgebra
  exact ⟨⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

private noncomputable def adjoinValEquiv {K L : Type*} [Field K] [Field L] [Algebra K L]
    (N : IntermediateField K L) (z : N) : K⟮z⟯ ≃ₐ[K] K⟮(z : L)⟯ :=
  (IntermediateField.equivMap K⟮z⟯ N.val).trans (IntermediateField.equivOfEq
    (by rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl))

private theorem adjoin_simple_inv_eq {K L : Type*} [Field K] [Field L] [Algebra K L] (x : L) :
    K⟮x⁻¹⟯ = K⟮x⟯ :=
  le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr
    (inv_mem (IntermediateField.mem_adjoin_simple_self K x)))
    (IntermediateField.adjoin_simple_le_iff.mpr (by
      have h := inv_mem (IntermediateField.mem_adjoin_simple_self K x⁻¹); rwa [inv_inv] at h))

/-! ### 1. Absolute Inertia and Ramification Fields -/

section AbsoluteFields

variable {K : Type*} [Field K]

/-- The *absolute inertia field* `K^i` of a Henselian valuation subring `A` inside an algebraic
extension `Ω / K`. -/
noncomputable def absInertiaField (A : ValuationSubring K) [HenselianLocalRing A]
    (Ω : Type*) [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] : IntermediateField K Ω :=
  IntermediateField.map (separableClosure K Ω).val
    (inertiaField ((A.algebraicExtension Ω).comap (algebraMap (separableClosure K Ω) Ω)) K)

/-- The *absolute ramification field* `K^r` of a Henselian valuation subring `A` inside an
algebraic extension `Ω / K`. -/
noncomputable def absRamificationField (A : ValuationSubring K) [HenselianLocalRing A]
    (Ω : Type*) [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] : IntermediateField K Ω :=
  IntermediateField.map (separableClosure K Ω).val
    (ramificationField ((A.algebraicExtension Ω).comap (algebraMap (separableClosure K Ω) Ω)) K)

variable {Ω : Type*} [Field Ω] [Algebra K Ω]

/-- Defining formula for `ValuationSubring.absInertiaField`. -/
theorem absInertiaField_def [Algebra.IsAlgebraic K Ω] (A : ValuationSubring K)
    [HenselianLocalRing A] :
    absInertiaField A Ω = IntermediateField.map (separableClosure K Ω).val
      (inertiaField ((A.algebraicExtension Ω).comap (algebraMap (separableClosure K Ω) Ω)) K) := rfl

/-- Defining formula for `ValuationSubring.absRamificationField`. -/
theorem absRamificationField_def [Algebra.IsAlgebraic K Ω] (A : ValuationSubring K)
    [HenselianLocalRing A] :
    absRamificationField A Ω = IntermediateField.map (separableClosure K Ω).val
      (ramificationField
        ((A.algebraicExtension Ω).comap (algebraMap (separableClosure K Ω) Ω)) K) := rfl

/-- `K^i ≤ K^r` inside `Ω`. -/
theorem absInertiaField_le_absRamificationField [Algebra.IsAlgebraic K Ω] (A : ValuationSubring K)
    [HenselianLocalRing A] : absInertiaField A Ω ≤ absRamificationField A Ω :=
  IntermediateField.map_mono (separableClosure K Ω).val (inertiaField_le_ramificationField _ K)

/-- `K^r ≤ separableClosure K Ω`. -/
theorem absRamificationField_le_separableClosure [Algebra.IsAlgebraic K Ω] (A : ValuationSubring K)
    [HenselianLocalRing A] : absRamificationField A Ω ≤ separableClosure K Ω := by
  rintro x ⟨y, -, rfl⟩; exact y.2

/-- `K^i / K` is Galois whenever `Ω / K` is normal. -/
theorem isGalois_absInertiaField [Normal K Ω] (A : ValuationSubring K) [HenselianLocalRing A] :
    IsGalois K (absInertiaField A Ω) :=
  have := isGalois_inertiaField (comap_intermediateField (comap_algebraicExtension A)
    (separableClosure K Ω))
  IsGalois.of_algEquiv (IntermediateField.equivMap (inertiaField _ K) (separableClosure K Ω).val)

/-- `K^r / K` is Galois whenever `Ω / K` is normal. -/
theorem isGalois_absRamificationField [Normal K Ω] (A : ValuationSubring K) [HenselianLocalRing A] :
    IsGalois K (absRamificationField A Ω) :=
  have := isGalois_ramificationField (comap_intermediateField (comap_algebraicExtension A)
    (separableClosure K Ω))
  IsGalois.of_algEquiv (IntermediateField.equivMap (ramificationField _ K)
    (separableClosure K Ω).val)

private theorem le_inertiaField_of_isUnramifiedValExt {N : Type*} [Field N] [Algebra K N]
    [FiniteDimensional K N] {A : ValuationSubring K} [HenselianLocalRing A]
    {BN : ValuationSubring N} (hAN : BN.comap (algebraMap K N) = A)
    (L : IntermediateField K N) (hunr : IsUnramifiedValExt (comap_intermediateField hAN L)) :
    L ≤ inertiaField BN K := by
  let BL := BN.comap (algebraMap L N)
  let _ : Algebra A BL := (restrictAlgebraMap (comap_intermediateField hAN L)).toAlgebra
  obtain ⟨θ, f, -, -, hθ_aeval, hθ_der, hadjK_top, -, -, -⟩ :=
    exists_primitive_integral_generator_of_isUnramifiedValExt (comap_intermediateField hAN L) hunr
  have hθ_mem : (θ.1 : N) ∈ inertiaField BN K := fun σ ↦ by
    let ι : BL →+* BN := restrictAlgebraMap (B := BN) (A := BL) rfl
    let fN : BN[X] := f.map (restrictAlgebraMap hAN); let θN : BN := ι θ
    let σθN : BN := ⟨σ.1 θ.1, (algEquiv_mem_iff hAN σ.1).mpr θ.2⟩
    have hθN_eval : ∀ p : A[X], ι (aeval θ p) = (p.map (restrictAlgebraMap hAN)).eval θN :=
      fun p ↦ by rw [aeval_def, Polynomial.hom_eval₂, ← eval₂_eq_eval_map]; rfl
    have hθN_root : fN.eval θN = 0 := by rw [← hθN_eval f, hθ_aeval, map_zero]
    have hσθN_root : fN.eval σθN = 0 := BN.subtype_injective (by
      have h1 : eval₂ (BN.subtype.comp (restrictAlgebraMap hAN)) (θN : N) f = 0 := by
        have h0 := congrArg BN.subtype hθN_root
        rwa [map_zero, ← eval_map_apply, Polynomial.map_map, ← eval₂_eq_eval_map] at h0
      have h2 := congrArg σ.1.toRingHom h1
      rw [map_zero, Polynomial.hom_eval₂, show σ.1.toRingHom.comp
        (BN.subtype.comp (restrictAlgebraMap hAN)) = BN.subtype.comp (restrictAlgebraMap hAN) from
        by ext a; exact σ.1.commutes (a : K), eval₂_eq_eval_map, ← Polynomial.map_map] at h2
      rw [map_zero, ← eval_map_apply]; exact h2)
    have hder : IsUnit (fN.derivative.eval θN) :=
      (by rw [hθN_eval f.derivative, derivative_map] : fN.derivative.eval θN =
        ι (aeval θ f.derivative)) ▸ hθ_der.map ι
    have hsub : ¬ IsUnit (θN - σθN) := fun hu ↦ by
      rw [← neg_sub, IsUnit.neg_iff] at hu
      exact ne_of_lt ((mem_inertiaGroup_iff_valuation_lt_one hAN).mp σ.2 (θ.1 : N) θ.2)
        ((BN.valuation_eq_one_iff (σθN - θN)).mp hu)
    exact (congrArg Subtype.val
      (IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub hθN_root hσθN_root hsub hder)).symm
  exact fun x hx ↦ (Algebra.adjoin_le_iff.mpr (fun y hy ↦ (Set.mem_singleton_iff.mp hy) ▸ hθ_mem) :
    Algebra.adjoin K {(θ : L)} ≤ (inertiaField BN K).toSubalgebra.comap L.val)
    (hadjK_top ▸ Algebra.mem_top : (⟨x, hx⟩ : L) ∈ Algebra.adjoin K {(θ : L)})

private theorem le_ramificationField_of_isTameValExt {N : Type*} [Field N] [Algebra K N]
    [FiniteDimensional K N] [IsGalois K N] {A : ValuationSubring K} [HenselianLocalRing A]
    {BN : ValuationSubring N} (hAN : BN.comap (algebraMap K N) = A)
    (L : IntermediateField K N) (htame : IsTameValExt (comap_intermediateField hAN L)) :
    L ≤ ramificationField BN K := by
  let Kr := ramificationField BN K; let F : IntermediateField K N := L ⊓ Kr
  have hFL : F ≤ L := inf_le_left; have hFKr : F ≤ Kr := inf_le_right
  let _ : Algebra F L := (IntermediateField.inclusion hFL).toAlgebra
  let _ : Algebra F Kr := (IntermediateField.inclusion hFKr).toAlgebra
  have _ : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K F Kr := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower F L N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower F Kr N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := FiniteDimensional.right K F L; have := FiniteDimensional.right K F Kr
  have := isGalois_ramificationField hAN; have := IsGalois.tower_top_of_isGalois K F Kr
  let LF : IntermediateField F N := IntermediateField.extendScalars hFL
  let KrF : IntermediateField F N := IntermediateField.extendScalars hFKr
  have : IsGalois F KrF := IsGalois.of_algEquiv (extendEquiv hFKr).symm
  have : FiniteDimensional F KrF := (extendEquiv hFKr).symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional F LF := (extendEquiv hFL).symm.toLinearEquiv.finiteDimensional
  have hld : KrF.LinearDisjoint LF := IntermediateField.LinearDisjoint.of_inf_eq_bot (by
    ext x; simp only [IntermediateField.mem_inf, IntermediateField.mem_bot, Set.mem_range]
    exact ⟨fun ⟨h2, h1⟩ ↦ ⟨⟨x, h1, h2⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ ⟨y.2.2, y.2.1⟩⟩)
  obtain ⟨k, hk⟩ := exists_finrank_over_ramificationField_eq_pow_ringExpChar hAN
  have hFL_dvd : Module.finrank F L ∣ (ringExpChar (ResidueField A)) ^ k := by
    rw [← hk]; have hmul := Module.finrank_mul_finrank F (KrF ⊔ LF : IntermediateField F N) N
    rw [hld.finrank_sup, (extendEquiv hFKr).toLinearEquiv.finrank_eq,
      (extendEquiv hFL).toLinearEquiv.finrank_eq, ← Module.finrank_mul_finrank F Kr N,
      mul_assoc] at hmul
    exact ⟨_, (Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := F) (M := Kr)) hmul).symm⟩
  let BL := BN.comap (algebraMap L N)
  have hAL : BL.comap (algebraMap K L) = A := comap_intermediateField hAN L
  let _ : Algebra (ResidueField A) (ResidueField BL) := (residueFieldMap hAL).toAlgebra
  have := finiteDimensional_residueField_of_comap_eq hAL; have := htame.isSeparable_residueField
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element (ResidueField A) (ResidueField BL)
  obtain ⟨θ, -, -, -, -, -, -, -, hE_unr, hE_deg⟩ :=
    exists_hensel_lift_of_isSeparable_residue hAL β (Algebra.IsSeparable.isSeparable _ β)
  let EN : IntermediateField K N := IntermediateField.map L.val K⟮(θ : L)⟯
  have hEN_unr := (isUnramifiedValExt_iff_of_algEquiv (comap_intermediateField hAL K⟮(θ : L)⟯)
    (comap_intermediateField hAN EN) (IntermediateField.equivMap K⟮(θ : L)⟯ L.val)
    (by ext x; rfl)).mp hE_unr
  have hEN_le_F : EN ≤ F := le_inf (by rintro x ⟨y, -, rfl⟩; exact y.2)
    ((le_inertiaField_of_isUnramifiedValExt hAN EN hEN_unr).trans
      (inertiaField_le_ramificationField BN K))
  let _ : Algebra EN F := (IntermediateField.inclusion hEN_le_F).toAlgebra
  have _ : IsScalarTower K EN F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hf_EN : inertiaDegree (comap_intermediateField hAN EN) = inertiaDegree hAL := by
    rw [← hEN_unr.finrank_eq_inertiaDegree,
      ← (IntermediateField.equivMap K⟮(θ : L)⟯ L.val).toLinearEquiv.finrank_eq,
      hE_deg, ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral β), hβ,
      IntermediateField.finrank_top', inertiaDegree_def]
  have hf_FL : inertiaDegree (B := BL) (A := BN.comap (algebraMap F N)) (K := F) (L := L)
      (by ext x; rfl) = 1 := by
    have ht1 := inertiaDegree_tower (comap_intermediateField hAN F) (B := BN.comap (algebraMap F N))
      (C := BL) (by ext x; rfl) hAL
    rw [inertiaDegree_tower (comap_intermediateField hAN EN) (B := BN.comap (algebraMap EN N))
      (C := BN.comap (algebraMap F N)) (by ext x; rfl)
      (comap_intermediateField hAN F), hf_EN] at ht1
    exact (mul_eq_one.mp (Nat.eq_of_mul_eq_mul_left (inertiaDegree_pos hAL)
      (by rw [mul_one, ← mul_assoc, ← ht1]))).2
  have hFL_tame : IsTameValExt (B := BL) (A := BN.comap (algebraMap F N)) (K := F) (L := L)
      (by ext x; rfl) :=
    ((isTameValExt_tower (comap_intermediateField hAN F) (by ext x; rfl) hAL).mp htame).2
  have hcop : Nat.Coprime (ringExpChar (ResidueField A)) (Module.finrank F L) := by
    rw [hFL_tame.finrank_eq_mul, hf_FL, mul_one,
      ← ringExpChar_residueField_eq (comap_intermediateField hAN F)]; exact hFL_tame.coprime
  have hfin1 : Module.finrank F L = 1 := Nat.dvd_one.mp
    ((hcop.pow_left k).symm.dvd_of_dvd_mul_right (by simpa [one_mul] using hFL_dvd))
  have hsub : F.toSubmodule = L.toSubmodule := Submodule.eq_of_le_of_finrank_eq hFL (by
    change Module.finrank K F = Module.finrank K L
    rw [← Module.finrank_mul_finrank K F L, hfin1, mul_one])
  exact fun x hx ↦ ((SetLike.ext_iff.mp hsub x).mpr hx).2

private theorem map_fixedField_le {L : Type*} [Field L] [Algebra K L]
    (N : IntermediateField K L) [Normal K N] {G : Subgroup (L ≃ₐ[K] L)}
    {GN : Subgroup (N ≃ₐ[K] N)} (hres : ∀ σ ∈ G, σ.restrictNormal N ∈ GN) :
    IntermediateField.map N.val (IntermediateField.fixedField GN) ≤
      IntermediateField.fixedField G := by
  rintro x ⟨y, hy, rfl⟩ σ
  exact (AlgEquiv.restrictNormal_commutes σ.1 N y).symm.trans
    (congrArg Subtype.val (hy ⟨_, hres σ.1 σ.2⟩))

private theorem restrictNormal_mem_inertiaGroup {L : Type*} [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] {A : ValuationSubring K} [HenselianLocalRing A]
    {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A) (N : IntermediateField K L)
    [Normal K N] {σ : L ≃ₐ[K] L} (hσ : σ ∈ inertiaGroup B K) :
    σ.restrictNormal N ∈ inertiaGroup (B.comap (algebraMap N L)) K := by
  rw [mem_inertiaGroup_iff_valuation_lt_one (comap_intermediateField hAB N)]; intro z hz
  have hcomm : (σ.restrictNormal N z : L) = σ z.1 := AlgEquiv.restrictNormal_commutes σ N z
  rw [← map_one (B.comap (algebraMap N L)).valuation,
    ← valuation_algebraMap_lt_iff (B := B) (A := B.comap (algebraMap N L)) rfl]
  change B.valuation ((σ.restrictNormal N z : L) - z.1) < B.valuation 1
  rw [hcomm, map_one]; exact (mem_inertiaGroup_iff_valuation_lt_one hAB).mp hσ z.1 hz

private theorem restrictNormal_mem_ramificationGroup {L : Type*} [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] {A : ValuationSubring K} [HenselianLocalRing A]
    {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A) (N : IntermediateField K L)
    [Normal K N] {σ : L ≃ₐ[K] L} (hσ : σ ∈ ramificationGroup B K) :
    σ.restrictNormal N ∈ ramificationGroup (B.comap (algebraMap N L)) K := by
  rw [mem_ramificationGroup_iff_of_henselian (comap_intermediateField hAB N)]; intro z hz
  have hcomm : (σ.restrictNormal N z : L) = σ z.1 := AlgEquiv.restrictNormal_commutes σ N z
  rw [← valuation_algebraMap_lt_iff (B := B) (A := B.comap (algebraMap N L)) rfl]
  change B.valuation ((σ.restrictNormal N z : L) - z.1) < B.valuation z.1
  rw [hcomm]
  exact (mem_ramificationGroup_iff_of_henselian hAB).mp hσ z.1 (fun h ↦ hz (Subtype.ext h))

private theorem fixedField_separableClosure_eq [Normal K Ω]
    (P : IntermediateField K (separableClosure K Ω) → Prop) (hP_bot : P ⊥)
    (hP_le : ∀ {F E : IntermediateField K (separableClosure K Ω)} [FiniteDimensional K E],
      F ≤ E → P E → P F)
    (G : Subgroup (separableClosure K Ω ≃ₐ[K] separableClosure K Ω))
    (GN : ∀ N : IntermediateField K (separableClosure K Ω), Subgroup (N ≃ₐ[K] N))
    (hG_gal : ∀ (N : IntermediateField K (separableClosure K Ω)) [FiniteDimensional K N]
      [IsGalois K N], P (IntermediateField.map N.val (IntermediateField.fixedField (GN N))))
    (hP_fix : ∀ (N : IntermediateField K (separableClosure K Ω)) [FiniteDimensional K N]
      [IsGalois K N] (E : IntermediateField K (separableClosure K Ω)), E ≤ N → P E →
      E ≤ IntermediateField.map N.val (IntermediateField.fixedField (GN N)))
    (hmap_le : ∀ (N : IntermediateField K (separableClosure K Ω)) [FiniteDimensional K N]
      [IsGalois K N], IntermediateField.map N.val (IntermediateField.fixedField (GN N)) ≤
        IntermediateField.fixedField G)
    (hmem_G : ∀ σ : separableClosure K Ω ≃ₐ[K] separableClosure K Ω,
      (∀ (N : IntermediateField K (separableClosure K Ω)) [FiniteDimensional K N] [IsGalois K N],
        σ.restrictNormal N ∈ GN N) → σ ∈ G) :
    ∀ x : separableClosure K Ω, x ∈ IntermediateField.fixedField G ↔ P K⟮x⟯ := by
  let S := separableClosure K Ω
  have hbin : ∀ (x y z : S), P K⟮x⟯ → P K⟮y⟯ → (z = x + y ∨ z = x * y) → P K⟮z⟯ := by
    intro x y z hx hy hz
    have := IntermediateField.finiteDimensional_sup K⟮x⟯ K⟮y⟯
    let N := IntermediateField.normalClosure K (K⟮x⟯ ⊔ K⟮y⟯ : IntermediateField K S) S
    have : IsGalois K N := IsGalois.normalClosure_of_isSeparable K _ S
    let M := IntermediateField.map N.val (IntermediateField.fixedField (GN N))
    have : FiniteDimensional K M :=
      (IntermediateField.equivMap _ N.val).toLinearEquiv.finiteDimensional
    have hxM : x ∈ M := hP_fix N K⟮x⟯ (le_sup_left.trans (IntermediateField.le_normalClosure _)) hx
      (IntermediateField.mem_adjoin_simple_self K x)
    have hyM : y ∈ M := hP_fix N K⟮y⟯ (le_sup_right.trans (IntermediateField.le_normalClosure _)) hy
      (IntermediateField.mem_adjoin_simple_self K y)
    have hzM : z ∈ M := by rcases hz with rfl | rfl; exacts [M.add_mem hxM hyM, M.mul_mem hxM hyM]
    exact hP_le (IntermediateField.adjoin_simple_le_iff.mpr hzM) (hG_gal N)
  have hbot : ∀ s : S, s ∈ (⊥ : IntermediateField K S) → P K⟮s⟯ := fun s hs ↦ by
    rwa [IntermediateField.adjoin_simple_eq_bot_iff.mpr hs]
  let U : IntermediateField K S :=
    { carrier := {x : S | P K⟮x⟯}, add_mem' := fun hx hy ↦ hbin _ _ _ hx hy (Or.inl rfl)
      zero_mem' := hbot 0 (IntermediateField.zero_mem _)
      mul_mem' := fun hx hy ↦ hbin _ _ _ hx hy (Or.inr rfl)
      one_mem' := hbot 1 (IntermediateField.one_mem _)
      algebraMap_mem' := fun r ↦ hbot _ (IntermediateField.algebraMap_mem _ r)
      inv_mem' := fun {x} hx ↦ by change P K⟮x⁻¹⟯; rwa [adjoin_simple_inv_eq] }
  have hfix : U.fixingSubgroup ≤ G := fun σ hσ ↦ hmem_G σ fun N _ _ ↦ by
    rw [← IntermediateField.fixingSubgroup_fixedField (GN N),
      IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    have : FiniteDimensional K
        (IntermediateField.map N.val (IntermediateField.fixedField (GN N))) :=
      (IntermediateField.equivMap _ N.val).toLinearEquiv.finiteDimensional
    have hyM : y.1 ∈ IntermediateField.map N.val (IntermediateField.fixedField (GN N)) :=
      ⟨y, hy, rfl⟩
    exact N.val.injective ((AlgEquiv.restrictNormal_commutes σ N y).trans
      ((IntermediateField.mem_fixingSubgroup_iff U σ).mp hσ y.1
        (hP_le (IntermediateField.adjoin_simple_le_iff.mpr hyM) (hG_gal N))))
  exact fun x ↦ SetLike.ext_iff.mp (le_antisymm
    ((IntermediateField.fixedField_le hfix).trans (InfiniteGalois.fixedField_fixingSubgroup U).le)
    fun x hx ↦ by
      let N := IntermediateField.normalClosure K K⟮x⟯ S
      have : IsGalois K N := IsGalois.normalClosure_of_isSeparable K K⟮x⟯ S
      exact hmap_le N (hP_fix N K⟮x⟯ (IntermediateField.le_normalClosure _) hx
        (IntermediateField.mem_adjoin_simple_self K x))) x

private theorem inertiaField_separableClosure_eq [Normal K Ω] (A : ValuationSubring K)
    [HenselianLocalRing A] :
    let S := separableClosure K Ω
    let BS := (A.algebraicExtension Ω).comap (algebraMap S Ω)
    let hBS : BS.comap (algebraMap K S) = A :=
      comap_intermediateField (comap_algebraicExtension A) S
    ∀ x : S, x ∈ inertiaField BS K ↔ IsUnramifiedValExt (comap_intermediateField hBS K⟮x⟯) := by
  intro S BS hBS
  refine fixedField_separableClosure_eq (fun E ↦ IsUnramifiedValExt (comap_intermediateField hBS E))
    ((isUnramifiedValExt_iff_of_algEquiv (comap_algebraMap_self A) _
      (IntermediateField.botEquiv (F := K) (E := S)).symm
      (by ext r; exact SetLike.ext_iff.mp hBS r)).mp (isUnramifiedValExt_self A))
    (fun hle h ↦ isUnramifiedValExt_of_le hBS hle h)
    (inertiaGroup BS K) (fun N ↦ inertiaGroup (BS.comap (algebraMap N S)) K)
    (fun N _ _ ↦ (isUnramifiedValExt_iff_of_algEquiv _ _ (IntermediateField.equivMap _ N.val)
      (by ext w; rfl)).mp (isUnramifiedValExt_inertiaField (comap_intermediateField hBS N)))
    (fun N _ _ E hEN hE x hx ↦ ⟨⟨x, hEN hx⟩, le_inertiaField_of_isUnramifiedValExt
      (comap_intermediateField hBS N) (E.restrict hEN)
      ((isUnramifiedValExt_iff_of_algEquiv _ _ (restrictEquiv hEN) (by ext w; rfl)).mp hE)
      ((IntermediateField.mem_restrict hEN ⟨x, hEN hx⟩).mpr hx), rfl⟩)
    (fun N _ _ ↦ map_fixedField_le N fun _ ↦ restrictNormal_mem_inertiaGroup hBS N) fun σ hσ ↦ by
      rw [mem_inertiaGroup_iff_valuation_lt_one hBS]; intro x hx
      let N := IntermediateField.normalClosure K K⟮x⟯ S
      have : IsGalois K N := IsGalois.normalClosure_of_isSeparable K K⟮x⟯ S
      have hxN : x ∈ N :=
        IntermediateField.le_normalClosure K⟮x⟯ (IntermediateField.mem_adjoin_simple_self K x)
      have h1 := (mem_inertiaGroup_iff_valuation_lt_one (comap_intermediateField hBS N)).mp (hσ N)
        ⟨x, hxN⟩ hx
      rw [← map_one (BS.comap (algebraMap N S)).valuation] at h1
      have h2 := (valuation_algebraMap_lt_iff (B := BS) (A := BS.comap (algebraMap N S)) rfl).mpr h1
      have hcomm : (σ.restrictNormal N ⟨x, hxN⟩ : S) = σ x :=
        AlgEquiv.restrictNormal_commutes σ N ⟨x, hxN⟩
      change BS.valuation ((σ.restrictNormal N ⟨x, hxN⟩ : S) - x) < BS.valuation 1 at h2
      rwa [hcomm, map_one] at h2

private theorem ramificationField_separableClosure_eq [Normal K Ω] (A : ValuationSubring K)
    [HenselianLocalRing A] :
    let S := separableClosure K Ω
    let BS := (A.algebraicExtension Ω).comap (algebraMap S Ω)
    let hBS : BS.comap (algebraMap K S) = A :=
      comap_intermediateField (comap_algebraicExtension A) S
    ∀ x : S, x ∈ ramificationField BS K ↔ IsTameValExt (comap_intermediateField hBS K⟮x⟯) := by
  intro S BS hBS
  refine fixedField_separableClosure_eq (fun E ↦ IsTameValExt (comap_intermediateField hBS E))
    ((isTameValExt_iff_of_algEquiv (comap_algebraMap_self A) _
      (IntermediateField.botEquiv (F := K) (E := S)).symm
      (by ext r; exact SetLike.ext_iff.mp hBS r)).mp (isTameValExt_self A))
    (fun hle h ↦ isTameValExt_of_le hBS hle h)
    (ramificationGroup BS K) (fun N ↦ ramificationGroup (BS.comap (algebraMap N S)) K)
    (fun N _ _ ↦ (isTameValExt_iff_of_algEquiv _ _ (IntermediateField.equivMap _ N.val)
      (by ext w; rfl)).mp (isTameValExt_ramificationField (comap_intermediateField hBS N)))
    (fun N _ _ E hEN hE x hx ↦ ⟨⟨x, hEN hx⟩, le_ramificationField_of_isTameValExt
      (comap_intermediateField hBS N) (E.restrict hEN)
      ((isTameValExt_iff_of_algEquiv _ _ (restrictEquiv hEN) (by ext w; rfl)).mp hE)
      ((IntermediateField.mem_restrict hEN ⟨x, hEN hx⟩).mpr hx), rfl⟩)
    (fun N _ _ ↦ map_fixedField_le N fun _ ↦ restrictNormal_mem_ramificationGroup hBS N)
    fun σ hσ ↦ by
      rw [mem_ramificationGroup_iff_of_henselian hBS]; intro x hx
      let N := IntermediateField.normalClosure K K⟮x⟯ S
      have : IsGalois K N := IsGalois.normalClosure_of_isSeparable K K⟮x⟯ S
      have hxN : x ∈ N :=
        IntermediateField.le_normalClosure K⟮x⟯ (IntermediateField.mem_adjoin_simple_self K x)
      have h2 := (valuation_algebraMap_lt_iff (B := BS) (A := BS.comap (algebraMap N S)) rfl).mpr
        ((mem_ramificationGroup_iff_of_henselian (comap_intermediateField hBS N)).mp (hσ N)
          ⟨x, hxN⟩ fun h0 ↦ hx (congrArg Subtype.val h0))
      have hcomm : (σ.restrictNormal N ⟨x, hxN⟩ : S) = σ x :=
        AlgEquiv.restrictNormal_commutes σ N ⟨x, hxN⟩
      change BS.valuation ((σ.restrictNormal N ⟨x, hxN⟩ : S) - x) < BS.valuation x at h2
      rwa [hcomm] at h2

end AbsoluteFields

/-! ### 2. Classification Theorem and Base Change -/

section ClassificationAndBaseChange

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

private theorem mem_separableClosure_of_isSeparable {L : IntermediateField K Ω}
    [Algebra.IsSeparable K L] {x : Ω} (hx : x ∈ L) : x ∈ separableClosure K Ω := by
  rw [mem_separableClosure_iff (F := K) (E := Ω)]
  change (minpoly K (L.val ⟨x, hx⟩)).Separable
  rw [minpoly.algHom_eq L.val L.val.injective ⟨x, hx⟩]
  exact Algebra.IsSeparable.isSeparable K (⟨x, hx⟩ : L)

private theorem adjoin_simple_eq_of_primitive {L : IntermediateField K Ω} {α : L}
    (hα : K⟮α⟯ = ⊤) : K⟮(α : Ω)⟯ = L :=
  le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr α.2) fun z hz ↦ by
    have hmap : IntermediateField.map L.val K⟮α⟯ = K⟮(α : Ω)⟯ := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
    rw [← hmap]; exact ⟨⟨z, hz⟩, (hα.symm ▸ IntermediateField.mem_top : _ ∈ K⟮α⟯), rfl⟩

/-- **Characterization of finite unramified extensions via `absInertiaField`.** -/
theorem isUnramifiedValExt_iff_le_absInertiaField [Normal K Ω] (A : ValuationSubring K)
    [HenselianLocalRing A] (L : IntermediateField K Ω) [FiniteDimensional K L] :
    IsUnramifiedValExt (comap_intermediateField (comap_algebraicExtension A) L) ↔
      L ≤ absInertiaField A Ω := by
  let S := separableClosure K Ω; have hUi := inertiaField_separableClosure_eq (Ω := Ω) A
  refine ⟨fun hunr x hx ↦ ?_, fun hle ↦ ?_⟩
  · have := hunr.isSeparable; have hxS : x ∈ S := mem_separableClosure_of_isSeparable hx
    exact ⟨⟨x, hxS⟩, (hUi ⟨x, hxS⟩).mpr ((isUnramifiedValExt_iff_of_algEquiv _
      (comap_intermediateField (comap_algebraicExtension A) K⟮x⟯)
      (adjoinValEquiv S ⟨x, hxS⟩) (by ext w; rfl)).mpr
      (isUnramifiedValExt_of_le (comap_algebraicExtension A)
        (IntermediateField.adjoin_simple_le_iff.mpr hx) hunr)), rfl⟩
  · have : Algebra.IsSeparable K L := Algebra.IsSeparable.of_algHom K S
      (IntermediateField.inclusion (hle.trans ((absInertiaField_le_absRamificationField A).trans
        (absRamificationField_le_separableClosure A))))
    obtain ⟨α, hα⟩ := Field.exists_primitive_element K L; obtain ⟨y, hy, hyα⟩ := hle α.2
    exact (isUnramifiedValExt_iff_of_algEquiv _ _ ((adjoinValEquiv S y).trans
      (IntermediateField.equivOfEq (by
        rw [show (y : Ω) = α.1 from hyα]; exact adjoin_simple_eq_of_primitive hα)))
      (by ext w; rfl)).mp ((hUi y).mp hy)

/-- **Characterization of finite tamely ramified extensions via `absRamificationField`.** -/
theorem isTameValExt_iff_le_absRamificationField [Normal K Ω] (A : ValuationSubring K)
    [HenselianLocalRing A] (L : IntermediateField K Ω) [FiniteDimensional K L] :
    IsTameValExt (comap_intermediateField (comap_algebraicExtension A) L) ↔
      L ≤ absRamificationField A Ω := by
  let S := separableClosure K Ω; have hUr := ramificationField_separableClosure_eq (Ω := Ω) A
  refine ⟨fun htame x hx ↦ ?_, fun hle ↦ ?_⟩
  · have := htame.isSeparable; have hxS : x ∈ S := mem_separableClosure_of_isSeparable hx
    exact ⟨⟨x, hxS⟩, (hUr ⟨x, hxS⟩).mpr ((isTameValExt_iff_of_algEquiv _
      (comap_intermediateField (comap_algebraicExtension A) K⟮x⟯)
      (adjoinValEquiv S ⟨x, hxS⟩) (by ext w; rfl)).mpr
      (isTameValExt_of_le (comap_algebraicExtension A)
        (IntermediateField.adjoin_simple_le_iff.mpr hx) htame)), rfl⟩
  · have : Algebra.IsSeparable K L := Algebra.IsSeparable.of_algHom K S
      (IntermediateField.inclusion (hle.trans (absRamificationField_le_separableClosure A)))
    obtain ⟨α, hα⟩ := Field.exists_primitive_element K L; obtain ⟨y, hy, hyα⟩ := hle α.2
    exact (isTameValExt_iff_of_algEquiv _ _ ((adjoinValEquiv S y).trans
      (IntermediateField.equivOfEq (by
        rw [show (y : Ω) = α.1 from hyα]; exact adjoin_simple_eq_of_primitive hα)))
      (by ext w; rfl)).mp ((hUr y).mp hy)

/-- **Compatibility of `absInertiaField` with finite Galois subextensions.** -/
theorem absInertiaField_inf_eq_inertiaField [Normal K Ω] (A : ValuationSubring K)
    [HenselianLocalRing A] (N : IntermediateField K Ω) [FiniteDimensional K N] [IsGalois K N] :
    absInertiaField A Ω ⊓ N =
      IntermediateField.map N.val
        (inertiaField ((A.algebraicExtension Ω).comap (algebraMap N Ω)) K) := by
  have hAN := comap_intermediateField (comap_algebraicExtension A) N
  ext x; constructor
  · rintro ⟨hxI, hxN⟩; have hKx : K⟮x⟯ ≤ N := IntermediateField.adjoin_simple_le_iff.mpr hxN
    exact ⟨⟨x, hxN⟩, le_inertiaField_of_isUnramifiedValExt hAN (K⟮x⟯.restrict hKx)
      ((isUnramifiedValExt_iff_of_algEquiv _ (comap_intermediateField hAN (K⟮x⟯.restrict hKx))
        (restrictEquiv hKx) (by ext w; rfl)).mp
        ((isUnramifiedValExt_iff_le_absInertiaField A K⟮x⟯).mpr
          (IntermediateField.adjoin_simple_le_iff.mpr hxI)))
      ((IntermediateField.mem_restrict hKx ⟨x, hxN⟩).mpr
        (IntermediateField.mem_adjoin_simple_self K x)), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    let M := IntermediateField.map N.val
      (inertiaField ((A.algebraicExtension Ω).comap (algebraMap N Ω)) K)
    have : FiniteDimensional K M :=
      (IntermediateField.equivMap _ N.val).toLinearEquiv.finiteDimensional
    exact ⟨(isUnramifiedValExt_iff_le_absInertiaField A M).mp
      ((isUnramifiedValExt_iff_of_algEquiv _ _ (IntermediateField.equivMap _ N.val)
        (by ext w; rfl)).mp (isUnramifiedValExt_inertiaField hAN)) ⟨y, hy, rfl⟩, y.2⟩

/-- **Compatibility of `absRamificationField` with finite Galois subextensions.** -/
theorem absRamificationField_inf_eq_ramificationField [Normal K Ω] (A : ValuationSubring K)
    [HenselianLocalRing A] (N : IntermediateField K Ω) [FiniteDimensional K N] [IsGalois K N] :
    absRamificationField A Ω ⊓ N =
      IntermediateField.map N.val
        (ramificationField ((A.algebraicExtension Ω).comap (algebraMap N Ω)) K) := by
  have hAN := comap_intermediateField (comap_algebraicExtension A) N
  ext x; constructor
  · rintro ⟨hxR, hxN⟩; have hKx : K⟮x⟯ ≤ N := IntermediateField.adjoin_simple_le_iff.mpr hxN
    exact ⟨⟨x, hxN⟩, le_ramificationField_of_isTameValExt hAN (K⟮x⟯.restrict hKx)
      ((isTameValExt_iff_of_algEquiv _ (comap_intermediateField hAN (K⟮x⟯.restrict hKx))
        (restrictEquiv hKx) (by ext w; rfl)).mp
        ((isTameValExt_iff_le_absRamificationField A K⟮x⟯).mpr
          (IntermediateField.adjoin_simple_le_iff.mpr hxR)))
      ((IntermediateField.mem_restrict hKx ⟨x, hxN⟩).mpr
        (IntermediateField.mem_adjoin_simple_self K x)), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    let M := IntermediateField.map N.val
      (ramificationField ((A.algebraicExtension Ω).comap (algebraMap N Ω)) K)
    have : FiniteDimensional K M :=
      (IntermediateField.equivMap _ N.val).toLinearEquiv.finiteDimensional
    exact ⟨(isTameValExt_iff_le_absRamificationField A M).mp
      ((isTameValExt_iff_of_algEquiv _ _ (IntermediateField.equivMap _ N.val)
        (by ext w; rfl)).mp (isTameValExt_ramificationField hAN)) ⟨y, hy, rfl⟩, y.2⟩

private theorem linearDisjoint_of_isGalois_of_inf_eq_bot {G L : IntermediateField K Ω}
    [IsGalois K G] [FiniteDimensional K L] (h : G ⊓ L = ⊥) : G.LinearDisjoint L := by
  rw [IntermediateField.linearDisjoint_iff']; let b := Module.Free.chooseBasis K G
  refine Subalgebra.LinearDisjoint.of_basis_left G.toSubalgebra L.toSubalgebra b ?_
  rw [linearIndependent_iff']; intro s c hsum i hi
  let G₀ : IntermediateField K Ω := IntermediateField.map G.val
    (IntermediateField.normalClosure K (IntermediateField.adjoin K (b '' (s : Set _))) G)
  have hG₀_le : G₀ ≤ G := by rintro x ⟨y, -, rfl⟩; exact y.2
  have : FiniteDimensional K (IntermediateField.adjoin K (b '' (s : Set _))) :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  have : IsGalois K G₀ := IsGalois.of_algEquiv (IntermediateField.equivMap _ G.val)
  have : FiniteDimensional K G₀ :=
    (IntermediateField.equivMap _ G.val).toLinearEquiv.finiteDimensional
  have hld0 : G₀.LinearDisjoint L := IntermediateField.LinearDisjoint.of_inf_eq_bot
    (le_antisymm ((inf_le_inf_right L hG₀_le).trans h.le) bot_le)
  let b₀ : s → G₀ := fun j ↦ ⟨(b j.1 : Ω), ⟨b j.1, IntermediateField.le_normalClosure _
    (IntermediateField.subset_adjoin K _ ⟨j.1, j.2, rfl⟩), rfl⟩⟩
  have hb₀_li : LinearIndependent K b₀ :=
    (((b.linearIndependent.comp Subtype.val Subtype.val_injective).map' G.val.toLinearMap
      (LinearMap.ker_eq_bot.mpr G.val.injective) : LinearIndependent K (G₀.val ∘ b₀)).of_comp
      G₀.val.toLinearMap)
  have hli_L := hld0.linearIndependent_left hb₀_li; rw [linearIndependent_iff'] at hli_L
  exact hli_L Finset.univ (fun k ↦ c k.1)
    ((Finset.sum_coe_sort s (fun j ↦ c j • (b j : Ω))).trans hsum)
    ⟨i, hi⟩ (Finset.mem_univ _)

private theorem exists_finrank_eq_pow_of_inf_absRamificationField_eq_bot [Normal K Ω]
    (A : ValuationSubring K) [HenselianLocalRing A] (L : IntermediateField K Ω)
    [FiniteDimensional K L] (hinf : L ⊓ absRamificationField A Ω = ⊥) :
    ∃ m : ℕ, Module.finrank K L = (ringExpChar (ResidueField A)) ^ m := by
  let L₀ : IntermediateField K Ω := IntermediateField.map L.val (separableClosure K L)
  have hL₀L : L₀ ≤ L := by rintro x ⟨y, -, rfl⟩; exact y.2
  let _ : Algebra L₀ L := (IntermediateField.inclusion hL₀L).toAlgebra
  have _ : IsScalarTower K L₀ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := FiniteDimensional.left K L₀ L; have := FiniteDimensional.right K L₀ L
  have : Algebra.IsSeparable K L₀ := Algebra.IsSeparable.of_algHom K (separableClosure K L)
    (IntermediateField.equivMap (separableClosure K L) L.val).symm.toAlgHom
  have hpi : IsPurelyInseparable L₀ L := by
    let e0 := IntermediateField.equivMap (separableClosure K L) L.val
    have hp := (isPurelyInseparable_iff_pow_mem _ (ringExpChar (separableClosure K L))).mp
      (separableClosure.isPurelyInseparable K L)
    have : ExpChar L₀ (ringExpChar (separableClosure K L)) :=
      expChar_of_injective_ringHom (f := e0.toRingHom) e0.injective _
    rw [isPurelyInseparable_iff_pow_mem _ (ringExpChar (separableClosure K L))]
    intro x; obtain ⟨n, a, ha⟩ := hp x; exact ⟨n, e0 a, ha⟩
  obtain ⟨m₁, hm₁⟩ := @exists_finrank_eq_pow_ringExpChar_of_isPurelyInseparable L₀ L _ _ _ _ hpi
    ((A.algebraicExtension Ω).comap (algebraMap L₀ Ω))
  rw [ringExpChar_residueField_eq (comap_intermediateField (comap_algebraicExtension A) L₀)] at hm₁
  let N := IntermediateField.normalClosure K L₀ Ω
  have : IsGalois K N := IsGalois.normalClosure_of_isSeparable K L₀ Ω
  have hL₀N : L₀ ≤ N := IntermediateField.le_normalClosure L₀
  let L₀N : IntermediateField K N := L₀.restrict hL₀N
  let KrN := ramificationField ((A.algebraicExtension Ω).comap (algebraMap N Ω)) K
  have := isGalois_ramificationField (comap_intermediateField (comap_algebraicExtension A) N)
  have hld : KrN.LinearDisjoint L₀N := IntermediateField.LinearDisjoint.of_inf_eq_bot (by
    ext y; simp only [IntermediateField.mem_inf, IntermediateField.mem_bot, Set.mem_range]
    constructor
    · rintro ⟨hyKr, hyL₀⟩
      have hmem : (y : Ω) ∈ absRamificationField A Ω ⊓ N := by
        rw [absRamificationField_inf_eq_ramificationField A N]; exact ⟨y, hyKr, rfl⟩
      have hybot : (y : Ω) ∈ (⊥ : IntermediateField K Ω) := hinf ▸
        (⟨hL₀L ((IntermediateField.mem_restrict hL₀N y).mp hyL₀), hmem.1⟩ :
          (y : Ω) ∈ L ⊓ absRamificationField A Ω)
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hybot
      exact ⟨c, Subtype.ext hc⟩
    · rintro ⟨c, rfl⟩; exact ⟨KrN.algebraMap_mem c, L₀N.algebraMap_mem c⟩)
  obtain ⟨k, hk⟩ := exists_finrank_over_ramificationField_eq_pow_ringExpChar
    (comap_intermediateField (comap_algebraicExtension A) N)
  have hL₀_dvd : Module.finrank K L₀ ∣ (ringExpChar (ResidueField A)) ^ k := by
    rw [(restrictEquiv hL₀N).toLinearEquiv.finrank_eq, ← hk]
    have hmul := Module.finrank_mul_finrank K (KrN ⊔ L₀N : IntermediateField K N) N
    rw [hld.finrank_sup, ← Module.finrank_mul_finrank K KrN N, mul_assoc] at hmul
    exact ⟨_, (Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := K) (M := KrN)) hmul).symm⟩
  obtain ⟨m₂, hm₂⟩ : ∃ m₂ : ℕ, Module.finrank K L₀ = (ringExpChar (ResidueField A)) ^ m₂ := by
    rcases ringExpChar_cases (ResidueField A) with ⟨h1, _⟩ | ⟨hp, _⟩
    · rw [h1, one_pow, Nat.dvd_one] at hL₀_dvd; exact ⟨0, by rw [hL₀_dvd, pow_zero]⟩
    · obtain ⟨m₂, -, hm₂⟩ := (Nat.dvd_prime_pow hp).mp hL₀_dvd; exact ⟨m₂, hm₂⟩
  exact ⟨m₂ + m₁, by rw [← Module.finrank_mul_finrank K L₀ L, hm₂, hm₁, pow_add]⟩

/-- **Three-way characterization of finite purely wild extensions.** -/
theorem isPurelyWildValExt_tfae [Normal K Ω] (A : ValuationSubring K) [HenselianLocalRing A]
    (L : IntermediateField K Ω) [FiniteDimensional K L] :
    List.TFAE
      [IsPurelyWildValExt (comap_intermediateField (comap_algebraicExtension A) L),
       L ⊓ absRamificationField A Ω = ⊥,
       L.LinearDisjoint (absRamificationField A Ω)] := by
  tfae_have 1 → 2 := fun hpw ↦ by
    set F : IntermediateField K Ω := L ⊓ absRamificationField A Ω
    have : FiniteDimensional K F := FiniteDimensional.of_injective
      (IntermediateField.inclusion inf_le_left).toLinearMap
      (IntermediateField.inclusion inf_le_left).injective
    have hF_tame := (isTameValExt_iff_le_absRamificationField A F).mpr inf_le_right
    let _ : Algebra F L := (IntermediateField.inclusion inf_le_left).toAlgebra
    have _ : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hF_pw := ((isPurelyWildValExt_tower
      (comap_intermediateField (comap_algebraicExtension A) F) (by ext x; rfl) _).mp hpw).1
    obtain ⟨n, hn⟩ := hF_pw.1
    have he1 : extRamificationIndex (comap_intermediateField (comap_algebraicExtension A) F) = 1 :=
      (Nat.coprime_self _).1 (hn ▸ hF_tame.1.pow_left n)
    have hf1 : inertiaDegree (comap_intermediateField (comap_algebraicExtension A) F) = 1 := by
      let _ : Algebra (ResidueField A)
        (ResidueField ((A.algebraicExtension Ω).comap (algebraMap F Ω))) :=
        (residueFieldMap (comap_intermediateField (comap_algebraicExtension A) F)).toAlgebra
      have := hF_tame.isSeparable_residueField; have := hF_pw.isPurelyInseparable_residueField
      rw [inertiaDegree_def]
      exact finrank_eq_one_of_isSeparable_of_isPurelyInseparable _ _
    have hbot : (⊥ : IntermediateField K Ω).toSubmodule = F.toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq (show (⊥ : IntermediateField K Ω) ≤ F from bot_le) (by
        change Module.finrank K (⊥ : IntermediateField K Ω) = Module.finrank K F
        rw [IntermediateField.finrank_bot, hF_tame.finrank_eq_mul, he1, hf1, mul_one])
    ext x; exact (SetLike.ext_iff.mp hbot x).symm
  tfae_have 2 → 3 := fun hinf ↦
    have := isGalois_absRamificationField (Ω := Ω) A
    (linearDisjoint_of_isGalois_of_inf_eq_bot (by rwa [inf_comm])).symm
  tfae_have 3 → 2 := fun hld ↦ hld.inf_eq_bot
  tfae_have 2 → 1 := fun hinf ↦ by
    obtain ⟨m, hm⟩ := exists_finrank_eq_pow_of_inf_absRamificationField_eq_bot A L hinf
    have hAL := comap_intermediateField (comap_algebraicExtension A) L
    have he_dvd : extRamificationIndex hAL ∣ (ringExpChar (ResidueField A)) ^ m :=
      (dvd_mul_right _ _).trans (hm ▸ extRamificationIndex_mul_inertiaDegree_dvd_finrank hAL)
    refine ⟨?_, ?_, inferInstance⟩
    · rcases ringExpChar_cases (ResidueField A) with ⟨h1, _⟩ | ⟨hp, _⟩
      · rw [h1, one_pow, Nat.dvd_one] at he_dvd; exact ⟨0, by rw [he_dvd, pow_zero]⟩
      · obtain ⟨n, -, hn⟩ := (Nat.dvd_prime_pow hp).mp he_dvd; exact ⟨n, hn⟩
    · let _ : Algebra (ResidueField A)
        (ResidueField ((A.algebraicExtension Ω).comap (algebraMap L Ω))) :=
        (residueFieldMap hAL).toAlgebra
      have := finiteDimensional_residueField_of_comap_eq hAL
      rw [isPurelyInseparable_iff]; intro β; refine ⟨Algebra.IsIntegral.isIntegral β, fun hβ ↦ ?_⟩
      obtain ⟨θ, -, -, -, -, -, -, -, hE_unr, hE_deg⟩ :=
        exists_hensel_lift_of_isSeparable_residue hAL β hβ
      let EΩ : IntermediateField K Ω := IntermediateField.map L.val K⟮(θ : L)⟯
      have hEΩ_unr := (isUnramifiedValExt_iff_of_algEquiv (comap_intermediateField hAL K⟮(θ : L)⟯)
        (comap_intermediateField (comap_algebraicExtension A) EΩ)
        (IntermediateField.equivMap K⟮(θ : L)⟯ L.val) (by ext x; rfl)).mp hE_unr
      have : FiniteDimensional K EΩ :=
        (IntermediateField.equivMap K⟮(θ : L)⟯ L.val).toLinearEquiv.finiteDimensional
      have hEΩ_bot : EΩ = ⊥ := le_antisymm (hinf ▸ le_inf (by rintro x ⟨y, -, rfl⟩; exact y.2)
        (((isUnramifiedValExt_iff_le_absInertiaField A EΩ).mp hEΩ_unr).trans
          (absInertiaField_le_absRamificationField A))) bot_le
      have hdeg1 : (minpoly (ResidueField A) β).natDegree = 1 := by
        rw [← hE_deg, (IntermediateField.equivMap K⟮(θ : L)⟯ L.val).toLinearEquiv.finrank_eq]
        change Module.finrank K EΩ = 1; rw [hEΩ_bot, IntermediateField.finrank_bot]
      have hlin : minpoly (ResidueField A) β = X + C ((minpoly (ResidueField A) β).coeff 0) := by
        simpa [← hdeg1, (minpoly.monic (Algebra.IsIntegral.isIntegral β)).coeff_natDegree]
          using eq_X_add_C_of_natDegree_le_one hdeg1.le
      have hroot := minpoly.aeval (ResidueField A) β
      rw [hlin, map_add, aeval_X, aeval_C, add_eq_zero_iff_eq_neg, ← map_neg] at hroot
      exact ⟨-(minpoly (ResidueField A) β).coeff 0, hroot.symm⟩
  tfae_finish

/-- `L / K` is purely wild iff `L ⊓ absRamificationField A Ω = ⊥`. -/
theorem isPurelyWildValExt_iff_inf_absRamificationField_eq_bot [Normal K Ω]
    (A : ValuationSubring K) [HenselianLocalRing A] (L : IntermediateField K Ω)
    [FiniteDimensional K L] :
    IsPurelyWildValExt (comap_intermediateField (comap_algebraicExtension A) L) ↔
      L ⊓ absRamificationField A Ω = ⊥ :=
  (isPurelyWildValExt_tfae A L).out 1 2 (by simp) (by simp)

/-- `L / K` is purely wild iff `L` and `absRamificationField A Ω` are linearly disjoint over `K`. -/
theorem isPurelyWildValExt_iff_linearDisjoint_absRamificationField [Normal K Ω]
    (A : ValuationSubring K) [HenselianLocalRing A] (L : IntermediateField K Ω)
    [FiniteDimensional K L] :
    IsPurelyWildValExt (comap_intermediateField (comap_algebraicExtension A) L) ↔
      L.LinearDisjoint (absRamificationField A Ω) :=
  (isPurelyWildValExt_tfae A L).out 1 3 (by simp) (by simp)

/-- For any finite purely wild extension `L / K` of Henselian valued fields, `[L : K]` is a power
of `ringExpChar (ResidueField A)`. -/
theorem IsPurelyWildValExt.exists_finrank_eq_pow_ringExpChar {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] {A : ValuationSubring K} [HenselianLocalRing A]
    {B : ValuationSubring L} {hAB : B.comap (algebraMap K L) = A} (hpw : IsPurelyWildValExt hAB) :
    ∃ m : ℕ, Module.finrank K L = (ringExpChar (ResidueField A)) ^ m := by
  let Ω := AlgebraicClosure K; let φ : L →ₐ[K] Ω := IsAlgClosed.lift
  let L' : IntermediateField K Ω := φ.fieldRange; let e : L ≃ₐ[K] L' := AlgEquiv.ofInjectiveField φ
  have : FiniteDimensional K L' := e.toLinearEquiv.finiteDimensional
  have hB_eq : ((A.algebraicExtension Ω).comap (algebraMap L' Ω)).comap e.toRingHom = B :=
    eq_of_comap_eq A (by
      ext x; change φ (algebraMap K L x) ∈ A.algebraicExtension Ω ↔ x ∈ A
      rw [φ.commutes]; exact SetLike.ext_iff.mp (comap_algebraicExtension A) x) hAB
  obtain ⟨m, hm⟩ := exists_finrank_eq_pow_of_inf_absRamificationField_eq_bot A L'
    ((isPurelyWildValExt_iff_inf_absRamificationField_eq_bot A L').mp
      ((isPurelyWildValExt_iff_of_algEquiv hAB _ e hB_eq).mp hpw))
  exact ⟨m, e.toLinearEquiv.finrank_eq.trans hm⟩

private theorem mem_sepClosure_baseChange (L₂ : IntermediateField K Ω) {x : Ω}
    (hx : x ∈ separableClosure K Ω) : x ∈ separableClosure L₂ Ω :=
  (mem_separableClosure_iff (F := L₂) (E := Ω)).mpr
    (((mem_separableClosure_iff (F := K) (E := Ω)).mp hx).tower_top L₂)

private theorem restrictSepAut_mem (L₂ : IntermediateField K Ω)
    (τ : separableClosure L₂ Ω ≃ₐ[L₂] separableClosure L₂ Ω) (y : separableClosure K Ω) :
    (τ ⟨y.1, mem_sepClosure_baseChange L₂ y.2⟩ : Ω) ∈ separableClosure K Ω := by
  rw [mem_separableClosure_iff (F := K) (E := Ω)]
  let ι₂ : separableClosure L₂ Ω →ₐ[K] Ω := (separableClosure L₂ Ω).val.restrictScalars K
  have hmin : minpoly K (τ ⟨y.1, mem_sepClosure_baseChange L₂ y.2⟩ : Ω) = minpoly K y.1 :=
    (minpoly.algHom_eq ι₂ (separableClosure L₂ Ω).val.injective _).trans
      ((minpoly.algHom_eq (τ.restrictScalars K).toAlgHom τ.injective _).trans
        (minpoly.algHom_eq ι₂ (separableClosure L₂ Ω).val.injective _).symm)
  change (minpoly K _).Separable; rw [hmin]
  exact (mem_separableClosure_iff (F := K) (E := Ω)).mp y.2

private noncomputable def restrictSepAut (L₂ : IntermediateField K Ω)
    (σ : separableClosure L₂ Ω ≃ₐ[L₂] separableClosure L₂ Ω) :
    separableClosure K Ω ≃ₐ[K] separableClosure K Ω where
  toFun y := ⟨(σ ⟨y.1, mem_sepClosure_baseChange L₂ y.2⟩ : Ω), restrictSepAut_mem L₂ σ y⟩
  invFun y := ⟨(σ.symm ⟨y.1, mem_sepClosure_baseChange L₂ y.2⟩ : Ω), restrictSepAut_mem L₂ σ.symm y⟩
  left_inv y := Subtype.ext <|
    congrArg (fun z : separableClosure L₂ Ω ↦ (z : Ω))
      (σ.symm_apply_apply ⟨y.1, mem_sepClosure_baseChange L₂ y.2⟩)
  right_inv y := Subtype.ext <|
    congrArg (fun z : separableClosure L₂ Ω ↦ (z : Ω))
      (σ.apply_symm_apply ⟨y.1, mem_sepClosure_baseChange L₂ y.2⟩)
  map_mul' x y := Subtype.ext <| by
    change (σ (⟨x.1, mem_sepClosure_baseChange L₂ x.2⟩ *
      ⟨y.1, mem_sepClosure_baseChange L₂ y.2⟩) : Ω) = _
    rw [map_mul]; rfl
  map_add' x y := Subtype.ext <| by
    change (σ (⟨x.1, mem_sepClosure_baseChange L₂ x.2⟩ +
      ⟨y.1, mem_sepClosure_baseChange L₂ y.2⟩) : Ω) = _
    rw [map_add]; rfl
  commutes' r := Subtype.ext <|
    congrArg (fun z : separableClosure L₂ Ω ↦ (z : Ω)) ((σ.restrictScalars K).commutes r)

/-- **Base-change inclusion for `absInertiaField`**: `L₂ ⊔ K^i ≤ (L₂)^i`. -/
theorem sup_absInertiaField_le_absInertiaField_baseChange [Normal K Ω] (A : ValuationSubring K)
    [HenselianLocalRing A] (L₂ : IntermediateField K Ω) :
    let A₂ := (A.algebraicExtension Ω).comap (algebraMap L₂ Ω)
    let _ : HenselianLocalRing A₂ :=
      henselianLocalRing_of_comap_eq A (comap_intermediateField (comap_algebraicExtension A) L₂)
    L₂ ⊔ absInertiaField A Ω ≤ (absInertiaField A₂ Ω).restrictScalars K := by
  intro A₂ _
  have hA₂_ext : A₂.algebraicExtension Ω = A.algebraicExtension Ω :=
    ((eq_algebraicExtension_iff A₂).mpr rfl).symm
  have hval_lt : ∀ u w : Ω,
      (A₂.algebraicExtension Ω).valuation u < (A₂.algebraicExtension Ω).valuation w ↔
      (A.algebraicExtension Ω).valuation u < (A.algebraicExtension Ω).valuation w := fun _ _ ↦ by
    rw [hA₂_ext]
  let S := separableClosure K Ω; let S₂ := separableClosure L₂ Ω
  refine sup_le (fun x hx ↦ ⟨⟨x, S₂.algebraMap_mem ⟨x, hx⟩⟩,
    (inertiaField _ L₂).algebraMap_mem ⟨x, hx⟩, rfl⟩) ?_
  rintro x ⟨y, hy, rfl⟩; refine ⟨⟨y.1, mem_sepClosure_baseChange L₂ y.2⟩, fun σ ↦ ?_, rfl⟩
  have hτ : restrictSepAut L₂ σ.1 ∈
      inertiaGroup ((A.algebraicExtension Ω).comap (algebraMap S Ω)) K := by
    rw [mem_inertiaGroup_iff_valuation_lt_one
      (comap_intermediateField (comap_algebraicExtension A) S)]
    have hσ := (mem_inertiaGroup_iff_valuation_lt_one
      (comap_intermediateField (comap_algebraicExtension A₂) S₂)).mp σ.2
    intro z hz
    have hlt := hσ ⟨z.1, mem_sepClosure_baseChange L₂ z.2⟩ (by rw [mem_comap, hA₂_ext]; exact hz)
    rw [← map_one ((A₂.algebraicExtension Ω).comap (algebraMap S₂ Ω)).valuation] at hlt
    rw [← map_one ((A.algebraicExtension Ω).comap (algebraMap S Ω)).valuation]
    exact (valuation_algebraMap_lt_iff (B := A.algebraicExtension Ω)
      (A := (A.algebraicExtension Ω).comap (algebraMap S Ω)) rfl).mp ((hval_lt _ _).mp
        ((valuation_algebraMap_lt_iff (B := A₂.algebraicExtension Ω)
          (A := (A₂.algebraicExtension Ω).comap (algebraMap S₂ Ω)) rfl).mpr hlt))
  exact Subtype.ext (show (restrictSepAut L₂ σ.1 y : Ω) = y.1 from
    congrArg Subtype.val (hy ⟨_, hτ⟩))

/-- **Base-change theorem for the absolute ramification field**: `(L₂)^r = L₂ · K^r`. -/
theorem absRamificationField_baseChange_eq_sup [Normal K Ω] (A : ValuationSubring K)
    [HenselianLocalRing A] (L₂ : IntermediateField K Ω) :
    let A₂ := (A.algebraicExtension Ω).comap (algebraMap L₂ Ω)
    let _ : HenselianLocalRing A₂ :=
      henselianLocalRing_of_comap_eq A (comap_intermediateField (comap_algebraicExtension A) L₂)
    (absRamificationField A₂ Ω).restrictScalars K = L₂ ⊔ absRamificationField A Ω := by
  intro A₂ _
  have hA₂_ext : A₂.algebraicExtension Ω = A.algebraicExtension Ω :=
    ((eq_algebraicExtension_iff A₂).mpr rfl).symm
  have hval_lt : ∀ u w : Ω,
      (A₂.algebraicExtension Ω).valuation u < (A₂.algebraicExtension Ω).valuation w ↔
      (A.algebraicExtension Ω).valuation u < (A.algebraicExtension Ω).valuation w := fun _ _ ↦ by
    rw [hA₂_ext]
  let S := separableClosure K Ω; let S₂ := separableClosure L₂ Ω
  let BS := (A.algebraicExtension Ω).comap (algebraMap S Ω)
  have hBS : BS.comap (algebraMap K S) = A := comap_intermediateField (comap_algebraicExtension A) S
  have : Normal L₂ Ω := Normal.tower_top_of_normal K L₂ Ω
  apply le_antisymm
  · have hR_le_S₂ : L₂ ⊔ absRamificationField A Ω ≤ S₂.restrictScalars K :=
      sup_le (fun x hx ↦ S₂.algebraMap_mem ⟨x, hx⟩)
        ((absRamificationField_le_separableClosure A).trans fun _ ↦ mem_sepClosure_baseChange L₂)
    let R₂ : IntermediateField L₂ S₂ :=
      (IntermediateField.extendScalars (le_sup_left : L₂ ≤ L₂ ⊔ absRamificationField A Ω)).restrict
        fun x hx ↦ hR_le_S₂ hx
    have hfix_le : R₂.fixingSubgroup ≤
        ramificationGroup ((A₂.algebraicExtension Ω).comap (algebraMap S₂ Ω)) L₂ := by
      intro σ hσ
      rw [mem_ramificationGroup_iff_of_henselian
        (comap_intermediateField (comap_algebraicExtension A₂) S₂)]
      have hτ_ram : restrictSepAut L₂ σ ∈ ramificationGroup BS K := by
        rw [mem_ramificationGroup_iff_of_henselian hBS]; intro z hz
        let N := IntermediateField.normalClosure K K⟮z⟯ S
        have : IsGalois K N := IsGalois.normalClosure_of_isSeparable K K⟮z⟯ S
        have hτN : (restrictSepAut L₂ σ).restrictNormal N ∈
            (ramificationField (BS.comap (algebraMap N S)) K).fixingSubgroup := by
          rw [IntermediateField.mem_fixingSubgroup_iff]; intro w hw
          have hw_mem : (⟨w.1.1, mem_sepClosure_baseChange L₂ w.1.2⟩ : S₂) ∈ R₂ :=
            (IntermediateField.mem_restrict _ _).mpr
              (le_sup_right (a := L₂) (b := absRamificationField A Ω)
                ⟨w.1, map_fixedField_le N (fun _ ↦ restrictNormal_mem_ramificationGroup hBS N)
                  ⟨w, hw, rfl⟩, rfl⟩)
          have hw_fix := (IntermediateField.mem_fixingSubgroup_iff R₂ σ).mp hσ _ hw_mem
          exact N.val.injective ((AlgEquiv.restrictNormal_commutes _ N w).trans
            (Subtype.ext (show (σ ⟨w.1.1, mem_sepClosure_baseChange L₂ w.1.2⟩ : Ω) = w.1.1 from
              congrArg Subtype.val hw_fix)))
        rw [ramificationField_def, IntermediateField.fixingSubgroup_fixedField] at hτN
        have hzN : z ∈ N :=
          IntermediateField.le_normalClosure K⟮z⟯ (IntermediateField.mem_adjoin_simple_self K z)
        have h2 := (valuation_algebraMap_lt_iff (B := BS) (A := BS.comap (algebraMap N S)) rfl).mpr
          ((mem_ramificationGroup_iff_of_henselian (comap_intermediateField hBS N)).mp hτN ⟨z, hzN⟩
            fun h0 ↦ hz (congrArg Subtype.val h0))
        have hcomm : ((restrictSepAut L₂ σ).restrictNormal N ⟨z, hzN⟩ : S) =
            restrictSepAut L₂ σ z := AlgEquiv.restrictNormal_commutes _ N ⟨z, hzN⟩
        change BS.valuation (((restrictSepAut L₂ σ).restrictNormal N ⟨z, hzN⟩ : S) - z) < _ at h2
        rwa [hcomm] at h2
      intro x hx; set q := ringExpChar K
      have : ExpChar S q := expChar_of_injective_ringHom (algebraMap K S).injective q
      obtain ⟨n, y, hy⟩ := (isPurelyInseparable_iff_pow_mem S q).mp
        (separableClosure.isPurelyInseparable K Ω) (x : Ω)
      have hy_val : (y : Ω) = (x : Ω) ^ (q ^ n) := hy
      have hy_ne : y ≠ 0 := fun h0 ↦
        hx (Subtype.ext (eq_zero_of_pow_eq_zero (by rw [← hy_val, h0]; rfl)))
      have hτyΩ : (A.algebraicExtension Ω).valuation ((restrictSepAut L₂ σ y : Ω) - y.1) <
          (A.algebraicExtension Ω).valuation y.1 :=
        (valuation_algebraMap_lt_iff (B := A.algebraicExtension Ω) (A := BS) rfl).mpr
          ((mem_ramificationGroup_iff_of_henselian hBS).mp hτ_ram y hy_ne)
      have hsub_pow : ((σ x : Ω) - x.1) ^ (q ^ n) = (restrictSepAut L₂ σ y : Ω) - y.1 := by
        have hy_pow : (⟨y.1, mem_sepClosure_baseChange L₂ y.2⟩ : S₂) = x ^ (q ^ n) :=
          Subtype.ext (hy_val.trans (SubmonoidClass.coe_pow x (q ^ n)).symm)
        change ((σ x : Ω) - x.1) ^ (q ^ n) = (σ ⟨y.1, mem_sepClosure_baseChange L₂ y.2⟩ : Ω) - y.1
        rw [hy_pow, map_pow, SubmonoidClass.coe_pow, hy_val]
        rcases ringExpChar_cases K with ⟨hq1, _⟩ | ⟨hq_prime, _⟩
        · have hq1' : q = 1 := hq1; simp [hq1']
        · have : Fact (Nat.Prime q) := ⟨hq_prime⟩
          have : CharP Ω q := charP_of_injective_ringHom (algebraMap K Ω).injective q
          exact sub_pow_char_pow _ _ _
      have hlt_pow : ((A.algebraicExtension Ω).valuation ((σ x : Ω) - x.1)) ^ (q ^ n) <
          ((A.algebraicExtension Ω).valuation (x : Ω)) ^ (q ^ n) := by
        rw [← map_pow, ← map_pow, hsub_pow, ← hy_val]; exact hτyΩ
      rw [← valuation_algebraMap_lt_iff (B := A₂.algebraicExtension Ω)
        (A := (A₂.algebraicExtension Ω).comap (algebraMap S₂ Ω)) rfl, hval_lt]
      by_contra hge; exact not_lt_of_ge (pow_le_pow_left' (not_lt.mp hge) (q ^ n)) hlt_pow
    rintro x ⟨y, hy, rfl⟩
    exact (IntermediateField.mem_restrict _ _).mp (((IntermediateField.fixedField_le hfix_le).trans
      (InfiniteGalois.fixedField_fixingSubgroup R₂).le) hy)
  · refine sup_le (fun x hx ↦ ⟨⟨x, S₂.algebraMap_mem ⟨x, hx⟩⟩,
      (ramificationField _ L₂).algebraMap_mem ⟨x, hx⟩, rfl⟩) ?_
    rintro x ⟨y, hy, rfl⟩; refine ⟨⟨y.1, mem_sepClosure_baseChange L₂ y.2⟩, fun σ ↦ ?_, rfl⟩
    have hτ : restrictSepAut L₂ σ.1 ∈ ramificationGroup BS K := by
      rw [mem_ramificationGroup_iff_of_henselian hBS]
      have hσ := (mem_ramificationGroup_iff_of_henselian
        (comap_intermediateField (comap_algebraicExtension A₂) S₂)).mp σ.2
      intro z hz
      exact (valuation_algebraMap_lt_iff (B := A.algebraicExtension Ω) (A := BS) rfl).mp
        ((hval_lt _ _).mp ((valuation_algebraMap_lt_iff (B := A₂.algebraicExtension Ω)
          (A := (A₂.algebraicExtension Ω).comap (algebraMap S₂ Ω)) rfl).mpr
          (hσ ⟨z.1, mem_sepClosure_baseChange L₂ z.2⟩ fun h0 ↦
            hz (Subtype.ext (show (z : Ω) = 0 from
            congrArg Subtype.val h0)))))
    exact Subtype.ext (show (restrictSepAut L₂ σ.1 y : Ω) = y.1 from
      congrArg Subtype.val (hy ⟨_, hτ⟩))

/-- The compositum of two finite unramified extensions is unramified. -/
theorem isUnramifiedValExt_sup [Normal K Ω] (A : ValuationSubring K) [HenselianLocalRing A]
    (L₁ L₂ : IntermediateField K Ω) [FiniteDimensional K L₁] [FiniteDimensional K L₂]
    (h₁ : IsUnramifiedValExt (comap_intermediateField (comap_algebraicExtension A) L₁))
    (h₂ : IsUnramifiedValExt (comap_intermediateField (comap_algebraicExtension A) L₂)) :
    IsUnramifiedValExt (comap_intermediateField (comap_algebraicExtension A) (L₁ ⊔ L₂)) := by
  have := IntermediateField.finiteDimensional_sup L₁ L₂
  exact (isUnramifiedValExt_iff_le_absInertiaField A (L₁ ⊔ L₂)).mpr
    (sup_le ((isUnramifiedValExt_iff_le_absInertiaField A L₁).mp h₁)
      ((isUnramifiedValExt_iff_le_absInertiaField A L₂).mp h₂))

/-- The compositum of two finite tamely ramified extensions is tamely ramified. -/
theorem isTameValExt_sup [Normal K Ω] (A : ValuationSubring K) [HenselianLocalRing A]
    (L₁ L₂ : IntermediateField K Ω) [FiniteDimensional K L₁] [FiniteDimensional K L₂]
    (h₁ : IsTameValExt (comap_intermediateField (comap_algebraicExtension A) L₁))
    (h₂ : IsTameValExt (comap_intermediateField (comap_algebraicExtension A) L₂)) :
    IsTameValExt (comap_intermediateField (comap_algebraicExtension A) (L₁ ⊔ L₂)) := by
  have := IntermediateField.finiteDimensional_sup L₁ L₂
  exact (isTameValExt_iff_le_absRamificationField A (L₁ ⊔ L₂)).mpr
    (sup_le ((isTameValExt_iff_le_absRamificationField A L₁).mp h₁)
      ((isTameValExt_iff_le_absRamificationField A L₂).mp h₂))

private theorem comap_extendEquiv [Algebra.IsAlgebraic K Ω] (A : ValuationSubring K)
    [HenselianLocalRing A] {F E : IntermediateField K Ω} (hFE : F ≤ E) :
    let _ : Algebra F E := (IntermediateField.inclusion hFE).toAlgebra
    let A' := (A.algebraicExtension Ω).comap (algebraMap F Ω)
    let _ : HenselianLocalRing A' :=
      henselianLocalRing_of_comap_eq A (comap_intermediateField (comap_algebraicExtension A) F)
    ((A.algebraicExtension Ω).comap (algebraMap E Ω)).comap (extendEquiv hFE).toRingHom =
      (A'.algebraicExtension Ω).comap (algebraMap (IntermediateField.extendScalars hFE) Ω) := by
  intro _ A' _; ext x
  simp [mem_comap, ((eq_algebraicExtension_iff A').mpr rfl).symm]; rfl

/-- Base change of a finite unramified extension `L₁ / K` along any finite `L₂ / K` is
unramified. -/
theorem isUnramifiedValExt_sup_over_right [Normal K Ω] (A : ValuationSubring K)
    [HenselianLocalRing A] (L₁ L₂ : IntermediateField K Ω) [FiniteDimensional K L₁]
    [FiniteDimensional K L₂]
    (h₁ : IsUnramifiedValExt (comap_intermediateField (comap_algebraicExtension A) L₁)) :
    let _ : Algebra L₂ (L₁ ⊔ L₂ : IntermediateField K Ω) :=
      (IntermediateField.inclusion le_sup_right).toAlgebra
    IsUnramifiedValExt (B := (A.algebraicExtension Ω).comap
        (algebraMap (L₁ ⊔ L₂ : IntermediateField K Ω) Ω))
      (A := (A.algebraicExtension Ω).comap (algebraMap L₂ Ω)) (by ext x; rfl) := by
  intro _; let A₂ := (A.algebraicExtension Ω).comap (algebraMap L₂ Ω)
  have := henselianLocalRing_of_comap_eq A (comap_intermediateField (comap_algebraicExtension A) L₂)
  have := Normal.tower_top_of_normal K L₂ Ω; have := IntermediateField.finiteDimensional_sup L₁ L₂
  have _ : IsScalarTower K L₂ (L₁ ⊔ L₂ : IntermediateField K Ω) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := FiniteDimensional.right K L₂ (L₁ ⊔ L₂ : IntermediateField K Ω)
  let M : IntermediateField L₂ Ω := IntermediateField.extendScalars (le_sup_right : L₂ ≤ L₁ ⊔ L₂)
  have : FiniteDimensional L₂ M := (extendEquiv le_sup_right).symm.toLinearEquiv.finiteDimensional
  exact (isUnramifiedValExt_iff_of_algEquiv
    (comap_intermediateField (comap_algebraicExtension A₂) M)
    (by ext x; rfl) (extendEquiv le_sup_right) (comap_extendEquiv A le_sup_right)).mp
    ((isUnramifiedValExt_iff_le_absInertiaField A₂ M).mpr fun x hx ↦
      sup_absInertiaField_le_absInertiaField_baseChange A L₂
        ((sup_le (((isUnramifiedValExt_iff_le_absInertiaField A L₁).mp h₁).trans le_sup_right)
          le_sup_left : L₁ ⊔ L₂ ≤ L₂ ⊔ absInertiaField A Ω) hx))

/-- Base change of a finite tame extension `L₁ / K` along any finite `L₂ / K` is tame. -/
theorem isTameValExt_sup_over_right [Normal K Ω] (A : ValuationSubring K)
    [HenselianLocalRing A] (L₁ L₂ : IntermediateField K Ω) [FiniteDimensional K L₁]
    [FiniteDimensional K L₂]
    (h₁ : IsTameValExt (comap_intermediateField (comap_algebraicExtension A) L₁)) :
    let _ : Algebra L₂ (L₁ ⊔ L₂ : IntermediateField K Ω) :=
      (IntermediateField.inclusion le_sup_right).toAlgebra
    IsTameValExt (B := (A.algebraicExtension Ω).comap
        (algebraMap (L₁ ⊔ L₂ : IntermediateField K Ω) Ω))
      (A := (A.algebraicExtension Ω).comap (algebraMap L₂ Ω)) (by ext x; rfl) := by
  intro _; let A₂ := (A.algebraicExtension Ω).comap (algebraMap L₂ Ω)
  have := henselianLocalRing_of_comap_eq A (comap_intermediateField (comap_algebraicExtension A) L₂)
  have := Normal.tower_top_of_normal K L₂ Ω; have := IntermediateField.finiteDimensional_sup L₁ L₂
  have _ : IsScalarTower K L₂ (L₁ ⊔ L₂ : IntermediateField K Ω) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := FiniteDimensional.right K L₂ (L₁ ⊔ L₂ : IntermediateField K Ω)
  let M : IntermediateField L₂ Ω := IntermediateField.extendScalars (le_sup_right : L₂ ≤ L₁ ⊔ L₂)
  have : FiniteDimensional L₂ M := (extendEquiv le_sup_right).symm.toLinearEquiv.finiteDimensional
  exact (isTameValExt_iff_of_algEquiv (comap_intermediateField (comap_algebraicExtension A₂) M)
    (by ext x; rfl) (extendEquiv le_sup_right) (comap_extendEquiv A le_sup_right)).mp
    ((isTameValExt_iff_le_absRamificationField A₂ M).mpr fun x hx ↦ by
      change x ∈ (absRamificationField A₂ Ω).restrictScalars K
      rw [absRamificationField_baseChange_eq_sup A L₂]
      exact (sup_le (((isTameValExt_iff_le_absRamificationField A L₁).mp h₁).trans le_sup_right)
        le_sup_left : L₁ ⊔ L₂ ≤ L₂ ⊔ absRamificationField A Ω) hx)

/-- For any finite `L₂ : IntermediateField K Ω`, `L₂` is purely wild over
`L₂ ⊓ absRamificationField A Ω`. -/
theorem isPurelyWildValExt_over_inf_absRamificationField [Normal K Ω] (A : ValuationSubring K)
    [HenselianLocalRing A] (L₂ : IntermediateField K Ω) [FiniteDimensional K L₂] :
    let L₂' : IntermediateField K Ω := L₂ ⊓ absRamificationField A Ω
    let _ : Algebra L₂' L₂ := (IntermediateField.inclusion inf_le_left).toAlgebra
    IsPurelyWildValExt (B := (A.algebraicExtension Ω).comap (algebraMap L₂ Ω))
      (A := (A.algebraicExtension Ω).comap (algebraMap L₂' Ω)) (by ext x; rfl) := by
  intro L₂' _; let A₂' := (A.algebraicExtension Ω).comap (algebraMap L₂' Ω)
  have :=
    henselianLocalRing_of_comap_eq A (comap_intermediateField (comap_algebraicExtension A) L₂')
  have := Normal.tower_top_of_normal K L₂' Ω
  have _ : IsScalarTower K L₂' L₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := FiniteDimensional.right K L₂' L₂
  let M : IntermediateField L₂' Ω := IntermediateField.extendScalars (inf_le_left : L₂' ≤ L₂)
  have : FiniteDimensional L₂' M := (extendEquiv inf_le_left).symm.toLinearEquiv.finiteDimensional
  exact (isPurelyWildValExt_iff_of_algEquiv (comap_intermediateField
    (comap_algebraicExtension A₂') M) (by ext x; rfl) (extendEquiv inf_le_left)
    (comap_extendEquiv A inf_le_left)).mp
    ((isPurelyWildValExt_iff_inf_absRamificationField_eq_bot A₂' M).mpr <| by
      have hbase : (absRamificationField A₂' Ω).restrictScalars K = absRamificationField A Ω := by
        rw [absRamificationField_baseChange_eq_sup A L₂', sup_eq_right.mpr inf_le_right]
      ext x; simp only [IntermediateField.mem_inf, IntermediateField.mem_bot, Set.mem_range]
      exact ⟨fun ⟨hxL₂, hxKr⟩ ↦ ⟨⟨x, hxL₂, (SetLike.ext_iff.mp hbase x).mp hxKr⟩, rfl⟩,
        fun ⟨y, hy⟩ ↦ hy ▸ ⟨y.2.1, (SetLike.ext_iff.mp hbase y.1).mpr y.2.2⟩⟩)

end ClassificationAndBaseChange

end ValuationSubring
