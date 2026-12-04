module

public import PaperLib.FieldTheory.RatFunc.BirkhoffGrothendieck
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Conorm

import TauCeti.FieldTheory.FunctionField.AffineModel.IntegralClosure
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# Integral Lattice Pairs, Place Bridge, and Hess Reduced Bases

Integral projective lattice pairs $(\mathcal{O}_L, \mathcal{O}_{L,\infty})$ and subspace
restrictions on finite separable extensions $L / k(X)$, bridging `ProjectiveLatticePair`
(`BirkhoffGrothendieck`) with `TauCeti`'s function-field Riemann–Roch spaces (`riemannRochSpace`,
`Divisor.conorm`), together with Hess reduced bases and subspace scrollar invariants.

## Main declarations

- `RatFunc.integralLatticePair`, `RatFunc.subspaceIntegralLatticePair`,
  `RatFunc.isFullLattice_integralLatticePair`, `RatFunc.isFullLattice_subspaceIntegralLatticePair`:
  integral lattice pairs $(\mathcal{O}_L, \mathcal{O}_{L,\infty})$ and subspace restrictions.
- `RatFunc.globalSection_integralLatticePair_eq_riemannRochSpace`,
  `RatFunc.span_zpow_smul_basis_eq_neg_iff`: bridge to $L(m \cdot \mathrm{Con}(P_\infty))$ and
  equivalence of $\mathcal{O}_\infty$-bases and $k[X^{-1}]$-bases.
- `RatFunc.IsReducedBasis`, `RatFunc.subspaceScrollarTuple`, `RatFunc.subspaceScrollarInvariants`,
  `RatFunc.monotone_subspaceScrollarTuple`, `RatFunc.exists_isReducedBasis`,
  `RatFunc.IsReducedBasis.eq_subspaceScrollarTuple_of_monotone`,
  `RatFunc.IsReducedBasis.map_val_eq_subspaceScrollarInvariants`: Hess reduced bases and subspace
  scrollar invariants.
- `RatFunc.finrank_globalSection_subspaceIntegralLatticePair`,
  `RatFunc.finrank_globalSection_sub_prev_eq_card_le`,
  `RatFunc.IsReducedBasis.span_ratFunc_globalSection_eq`,
  `RatFunc.le_of_span_globalSection_eq_top`, `RatFunc.le_of_span_eq_of_mem_integralLatticePair`,
  `RatFunc.subspaceScrollarInvariants_iSup_of_proj`: filtration jumps, spanning upper bounds, and
  direct-sum additivity.
-/

@[expose] public section

namespace RatFunc

open scoped Polynomial
open TauCeti

section IntegralLatticePair

/-- The canonical integral projective lattice pair $(\mathcal{O}_L, \mathcal{O}_{L,\infty})$ on a
finite extension $L / k(X)$, formed by the integral closures of $k[X]$ and $\mathcal{O}_\infty$. -/
noncomputable def integralLatticePair (k L : Type*) [Field k] [DecidableEq (RatFunc k)]
    [Field L] [Algebra k[X] L] [Algebra (RatFunc k) L] : ProjectiveLatticePair k L where
  pos := (integralClosure k[X] L).toSubmodule
  neg :=
    { carrier := {x : L | IsIntegral (RatFunc.inftyValuation k).valuationSubring x}
      add_mem' := fun hx hy ↦ hx.add hy
      zero_mem' := isIntegral_zero
      smul_mem' := fun c x hx ↦ by
        change IsIntegral (RatFunc.inftyValuation k).valuationSubring ((c : RatFunc k) • x)
        rw [Algebra.smul_def]; exact (isIntegral_algebraMap (x := c)).mul hx }

/-- Definitional characterization of `integralLatticePair`. -/
lemma integralLatticePair_def (k L : Type*) [Field k] [DecidableEq (RatFunc k)]
    [Field L] [Algebra k[X] L] [Algebra (RatFunc k) L] :
    (integralLatticePair k L).pos = (integralClosure k[X] L).toSubmodule ∧
      ((integralLatticePair k L).neg : Set L) =
        {x : L | IsIntegral (RatFunc.inftyValuation k).valuationSubring x} := ⟨rfl, rfl⟩

/-- The finite-place submodule of `integralLatticePair k L` is `integralClosure k[X] L`. -/
@[simp, grind =]
lemma integralLatticePair_pos (k L : Type*) [Field k] [DecidableEq (RatFunc k)]
    [Field L] [Algebra k[X] L] [Algebra (RatFunc k) L] :
    (integralLatticePair k L).pos = (integralClosure k[X] L).toSubmodule := rfl

private lemma isIntegral_transport_equiv (R S L : Type*) [CommRing R] [CommRing S] [Ring L]
    [Algebra R L] [Algebra S L] (e : R ≃+* S)
    (he : ∀ r : R, algebraMap S L (e r) = algebraMap R L r) {x : L} :
    IsIntegral R x ↔ IsIntegral S x := by
  constructor <;> rintro ⟨P, hP, hPx⟩
  · refine ⟨P.map e.toRingHom, hP.map _, ?_⟩
    rw [Polynomial.eval₂_map]; simpa [RingHom.comp, he] using hPx
  · refine ⟨P.map e.symm.toRingHom, hP.map _, ?_⟩
    rw [Polynomial.eval₂_map]; simpa [RingHom.comp, ← he, e.apply_symm_apply] using hPx

private lemma valuationSubring_infty_eq_place_integers (k : Type*) [Field k]
    [DecidableEq (RatFunc k)] :
    (RatFunc.inftyValuation k).valuationSubring = (Place.infty k).integers := by
  ext f; rw [Place.mem_integers_iff, Valuation.mem_valuationSubring_iff, Place.valuation_infty]

variable {k L : Type*} [Field k] [DecidableEq (RatFunc k)] [Field L]
  [Algebra k[X] L] [Algebra (RatFunc k) L]

/-- Membership in `(integralLatticePair k L).pos` is integrality over $k[X]$. -/
@[grind =]
lemma mem_integralLatticePair_pos_iff (x : L) :
    x ∈ (integralLatticePair k L).pos ↔ IsIntegral k[X] x := Iff.rfl

/-- Membership in `(integralLatticePair k L).neg` is integrality over $\mathcal{O}_\infty$. -/
@[simp, grind =]
lemma mem_integralLatticePair_neg_iff (x : L) :
    x ∈ (integralLatticePair k L).neg ↔
      IsIntegral (RatFunc.inftyValuation k).valuationSubring x := Iff.rfl

private lemma mem_integralLatticePair_neg_iff_of_eq_aux (x : L) :
    ∀ (alg : Algebra (RatFunc.inftyValuation k).valuationSubring L),
      (∀ c : (RatFunc.inftyValuation k).valuationSubring,
        @algebraMap _ L _ _ alg c = algebraMap (RatFunc k) L (c : RatFunc k)) →
      (x ∈ (integralLatticePair k L).neg ↔
        @IsIntegral (RatFunc.inftyValuation k).valuationSubring L _ _ alg x) :=
  let a₀ : Algebra (RatFunc.inftyValuation k).valuationSubring L := inferInstance
  fun alg hmap ↦ @isIntegral_transport_equiv _ _ L _ _ _ a₀ alg (RingEquiv.refl _) hmap x

/-- Membership in `(integralLatticePair k L).neg` is integrality over $\mathcal{O}_\infty$, for any
compatible algebra structure on $L$ over $\mathcal{O}_\infty$. -/
lemma mem_integralLatticePair_neg_iff_of_eq
    [alg : Algebra (RatFunc.inftyValuation k).valuationSubring L]
    (hmap : ∀ c : (RatFunc.inftyValuation k).valuationSubring,
      algebraMap (RatFunc.inftyValuation k).valuationSubring L c =
        algebraMap (RatFunc k) L (c : RatFunc k)) (x : L) :
    x ∈ (integralLatticePair k L).neg ↔
      IsIntegral (RatFunc.inftyValuation k).valuationSubring x :=
  mem_integralLatticePair_neg_iff_of_eq_aux x alg hmap

variable [IsScalarTower k[X] (RatFunc k) L]

/-- Restricting `integralLatticePair k L` to a $k(X)$-subspace $V \subseteq L$. -/
noncomputable def subspaceIntegralLatticePair (V : Submodule (RatFunc k) L) :
    ProjectiveLatticePair k V where
  pos := (integralLatticePair k L).pos.comap (V.subtype.restrictScalars k[X])
  neg := (integralLatticePair k L).neg.comap
    (V.subtype.restrictScalars (RatFunc.inftyValuation k).valuationSubring)

/-- Definitional unfolding of `subspaceIntegralLatticePair`. -/
lemma subspaceIntegralLatticePair_def (V : Submodule (RatFunc k) L) :
    subspaceIntegralLatticePair V =
      ⟨(integralLatticePair k L).pos.comap (V.subtype.restrictScalars k[X]),
        (integralLatticePair k L).neg.comap
          (V.subtype.restrictScalars (RatFunc.inftyValuation k).valuationSubring)⟩ := rfl

/-- The finite-place submodule of `subspaceIntegralLatticePair V`. -/
@[simp, grind =]
lemma subspaceIntegralLatticePair_pos (V : Submodule (RatFunc k) L) :
    (subspaceIntegralLatticePair V).pos =
      (integralLatticePair k L).pos.comap (V.subtype.restrictScalars k[X]) := rfl

/-- The infinite-place submodule of `subspaceIntegralLatticePair V`. -/
@[simp, grind =]
lemma subspaceIntegralLatticePair_neg (V : Submodule (RatFunc k) L) :
    (subspaceIntegralLatticePair V).neg =
      (integralLatticePair k L).neg.comap
        (V.subtype.restrictScalars (RatFunc.inftyValuation k).valuationSubring) := rfl

/-- Membership in `(subspaceIntegralLatticePair V).pos`. -/
@[grind =]
lemma mem_subspaceIntegralLatticePair_pos_iff (V : Submodule (RatFunc k) L) (v : V) :
    v ∈ (subspaceIntegralLatticePair V).pos ↔ (v : L) ∈ (integralLatticePair k L).pos := Iff.rfl

/-- Membership in `(subspaceIntegralLatticePair V).neg`. -/
@[grind =]
lemma mem_subspaceIntegralLatticePair_neg_iff (V : Submodule (RatFunc k) L) (v : V) :
    v ∈ (subspaceIntegralLatticePair V).neg ↔ (v : L) ∈ (integralLatticePair k L).neg := Iff.rfl

/-- Restricting `integralLatticePair k L` to `⊤` agrees with transport along `topEquiv.symm`. -/
lemma subspaceIntegralLatticePair_top_eq_map :
    subspaceIntegralLatticePair (k := k) (L := L) (⊤ : Submodule (RatFunc k) L) =
      (integralLatticePair k L).map Submodule.topEquiv.symm :=
  ProjectiveLatticePair.ext
    (Submodule.ext fun _ ↦ by
      rw [mem_subspaceIntegralLatticePair_pos_iff, ProjectiveLatticePair.mem_map_pos_iff]; rfl)
    (Submodule.ext fun _ ↦ by
      rw [mem_subspaceIntegralLatticePair_neg_iff, ProjectiveLatticePair.mem_map_neg_iff]; rfl)

section PlaceIntegersLocal
attribute [local instance 10] Place.algebraIntegersExtension Place.isScalarTowerIntegersExtension

omit [IsScalarTower k[X] (RatFunc k) L] in
private lemma integralLatticePair_neg_fg [FiniteDimensional (RatFunc k) L]
    [Algebra.IsSeparable (RatFunc k) L] : (integralLatticePair k L).neg.FG := by
  let e : (RatFunc.inftyValuation k).valuationSubring ≃+* (Place.infty k).integers :=
    RingEquiv.subringCongr (congrArg ValuationSubring.toSubring
      (valuationSubring_infty_eq_place_integers k))
  have : Module.Finite (Place.infty k).integers (integralClosure (Place.infty k).integers L) :=
    Place.moduleFinite_integralClosure L (Place.infty k)
  let : Module (RatFunc.inftyValuation k).valuationSubring
      (integralClosure (Place.infty k).integers L) := Module.compHom _ e.toRingHom
  let f : (integralClosure (Place.infty k).integers L) →ₗ[
      (RatFunc.inftyValuation k).valuationSubring] L :=
    { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl
      map_smul' := fun c x ↦ by
        change ((e c • x : integralClosure (Place.infty k).integers L) : L) =
          (c : RatFunc k) • (x : L)
        rw [SetLike.val_smul, Algebra.smul_def,
          IsScalarTower.algebraMap_apply (Place.infty k).integers (RatFunc k) L, Algebra.smul_def]
        rfl }
  have hrange : LinearMap.range f = (integralLatticePair k L).neg := by
    ext x; simp only [LinearMap.mem_range, Subtype.exists, mem_integralLatticePair_neg_iff]
    have he (r) : algebraMap (Place.infty k).integers L (e r) =
        algebraMap (RatFunc.inftyValuation k).valuationSubring L r := by
      rw [IsScalarTower.algebraMap_apply (Place.infty k).integers (RatFunc k) L]; rfl
    exact ⟨fun ⟨_, ha, hax⟩ ↦ hax ▸ (isIntegral_transport_equiv _ _ L e he).mpr ha,
      fun hx ↦ ⟨x, (isIntegral_transport_equiv _ _ L e he).mp hx, rfl⟩⟩
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top :
    (⊤ : Submodule (Place.infty k).integers (integralClosure (Place.infty k).integers L)).FG)
  rw [← hrange, ← Submodule.map_top f, show (⊤ : Submodule
      (RatFunc.inftyValuation k).valuationSubring (integralClosure (Place.infty k).integers L)) =
      Submodule.span _ (S : Set _) from (eq_top_iff.mpr fun z _ ↦ Submodule.span_induction
        (fun _ hu ↦ Submodule.subset_span hu) (Submodule.zero_mem _)
        (fun _ _ _ _ hu hv ↦ Submodule.add_mem _ hu hv)
        (fun r _ _ hu ↦ Submodule.smul_mem _ (e.symm r) hu)
        (hS ▸ Submodule.mem_top : z ∈ _)).symm]
  exact (Submodule.fg_span S.finite_toSet).map f

end PlaceIntegersLocal

private lemma span_ratFunc_eq_top_of_integrals {F V R : Type*} [Field F] [AddCommGroup V]
    [Module (RatFunc F) V] [CommRing R] [IsDomain R] [Algebra R (RatFunc F)]
    [IsFractionRing R (RatFunc F)] [Module R V]
    (hsmul_eq : ∀ (r : R) (v : V), r • v = (algebraMap R (RatFunc F) r) • v)
    (M : Submodule R V) (hM : ∀ v : V, ∃ r ∈ nonZeroDivisors R, r • v ∈ M) :
    Submodule.span (RatFunc F) (M : Set V) = ⊤ := eq_top_iff.mpr fun v _ ↦ by
  obtain ⟨r, hr, hrv⟩ := hM v
  have hr0 : algebraMap R (RatFunc F) r ≠ 0 := fun h0 ↦
    nonZeroDivisors.ne_zero hr (IsFractionRing.injective R (RatFunc F) (h0.trans (map_zero _).symm))
  have hsmul := Submodule.smul_mem (Submodule.span (RatFunc F) (M : Set V))
    ((algebraMap R (RatFunc F) r)⁻¹) (Submodule.subset_span hrv)
  rwa [hsmul_eq, smul_smul, inv_mul_cancel₀ hr0, one_smul] at hsmul

private lemma fg_comap_of_injective_of_fg {R W E : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup W] [Module R W] [AddCommGroup E] [Module R E]
    (f : W →ₗ[R] E) (hf : Function.Injective f) (M : Submodule R E) (hM : M.FG) :
    (M.comap f).FG := by
  have : IsNoetherian R M := isNoetherian_of_fg_of_noetherian _ hM
  have : IsNoetherian R (M.comap f) := isNoetherian_of_injective
    ({ toFun := fun v ↦ ⟨f v.1, v.2⟩, map_add' := fun _ _ ↦ Subtype.ext (map_add f _ _),
       map_smul' := fun _ _ ↦ Subtype.ext (map_smul f _ _) } : M.comap f →ₗ[R] M)
    fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h))
  rw [← Submodule.fg_top]; exact IsNoetherian.noetherian ⊤

private lemma exists_nzd_smul_mem_pos [FiniteDimensional (RatFunc k) L] (x : L) :
    ∃ r ∈ nonZeroDivisors k[X], r • x ∈ (integralLatticePair k L).pos := by
  obtain ⟨⟨r, hr⟩, hx⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (nonZeroDivisors k[X]) x (Algebra.IsIntegral.isIntegral (R := RatFunc k) x)
  exact ⟨r, hr, hx⟩

omit [IsScalarTower k[X] (RatFunc k) L] in
private lemma exists_nzd_smul_mem_neg [FiniteDimensional (RatFunc k) L] (x : L) :
    ∃ r ∈ nonZeroDivisors (RatFunc.inftyValuation k).valuationSubring,
      r • x ∈ (integralLatticePair k L).neg := by
  have : IsFractionRing (RatFunc.inftyValuation k).valuationSubring (RatFunc k) := by
    rw [valuationSubring_infty_eq_place_integers]; infer_instance
  obtain ⟨⟨r, hr⟩, hx⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (nonZeroDivisors (RatFunc.inftyValuation k).valuationSubring) x
    (Algebra.IsIntegral.isIntegral (R := RatFunc k) x)
  exact ⟨r, hr, (mem_integralLatticePair_neg_iff (r • x)).mpr hx⟩

/-- For a finite separable extension $L / k(X)$, `integralLatticePair k L` is a full-rank
projective lattice pair in $L$. -/
theorem isFullLattice_integralLatticePair [FiniteDimensional (RatFunc k) L]
    [Algebra.IsSeparable (RatFunc k) L] : (integralLatticePair k L).IsFullLattice := by
  have : IsFractionRing (RatFunc.inftyValuation k).valuationSubring (RatFunc k) := by
    rw [valuationSubring_infty_eq_place_integers]; infer_instance
  have : Module.Finite k[X] (integralClosure k[X] L) :=
    IsIntegralClosure.finite k[X] (RatFunc k) L (integralClosure k[X] L)
  exact ⟨by rw [integralLatticePair_pos, ← Submodule.fg_top]; exact Module.Finite.fg_top,
    span_ratFunc_eq_top_of_integrals
      (fun r x ↦ (IsScalarTower.algebraMap_smul (RatFunc k) r x).symm) _ exists_nzd_smul_mem_pos,
    integralLatticePair_neg_fg,
    span_ratFunc_eq_top_of_integrals (fun _ _ ↦ rfl) _ exists_nzd_smul_mem_neg⟩

/-- For any $k(X)$-subspace $V \subseteq L$ of a finite separable extension $L / k(X)$,
`subspaceIntegralLatticePair V` is a full-rank projective lattice pair in $V$. -/
theorem isFullLattice_subspaceIntegralLatticePair [FiniteDimensional (RatFunc k) L]
    [Algebra.IsSeparable (RatFunc k) L] (V : Submodule (RatFunc k) L) :
    (subspaceIntegralLatticePair V).IsFullLattice := by
  have hfull := isFullLattice_integralLatticePair (k := k) (L := L)
  have : IsDiscreteValuationRing (RatFunc.inftyValuation k).valuationSubring := by
    rw [valuationSubring_infty_eq_place_integers]; infer_instance
  have : IsFractionRing (RatFunc.inftyValuation k).valuationSubring (RatFunc k) := by
    rw [valuationSubring_infty_eq_place_integers]; infer_instance
  exact ⟨fg_comap_of_injective_of_fg (V.subtype.restrictScalars k[X]) Subtype.val_injective _
      hfull.fg_pos,
    span_ratFunc_eq_top_of_integrals
      (fun r v ↦ (IsScalarTower.algebraMap_smul (RatFunc k) r v).symm) _
      (fun v ↦ exists_nzd_smul_mem_pos (v : L)),
    fg_comap_of_injective_of_fg
      (V.subtype.restrictScalars (RatFunc.inftyValuation k).valuationSubring) Subtype.val_injective
      _ hfull.fg_neg,
    span_ratFunc_eq_top_of_integrals (fun _ _ ↦ rfl) _ (fun v ↦ exists_nzd_smul_mem_neg (v : L))⟩

end IntegralLatticePair

section PlaceCharacterizationAndInftyBridge

private lemma isFunctionField_of_finiteDimensional (k L : Type*) [Field k] [Field L]
    [Algebra k L] [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L]
    [FiniteDimensional (RatFunc k) L] : IsFunctionField k L :=
  (IsFunctionField.ratFunc k).finite_extension

private lemma ratFunc_intDegree_X_zpow {k : Type*} [Field k] (m : ℤ) :
    ((RatFunc.X : RatFunc k) ^ m).intDegree = m := by
  have h := Place.ord_infty ((RatFunc.X : RatFunc k) ^ m)
  rw [Place.ord_zpow, Place.ord_infty, RatFunc.intDegree_X] at h; omega

private lemma ratFunc_mem_inftySubring_iff {k : Type*} [Field k] [DecidableEq (RatFunc k)]
    (f : RatFunc k) :
    f ∈ (RatFunc.inftyValuation k).valuationSubring ↔ f.intDegree ≤ 0 := by
  rw [Valuation.mem_valuationSubring_iff, RatFunc.inftyValuation_apply]
  rcases eq_or_ne f 0 with rfl | hf
  · simp [RatFunc.inftyValuationDef]
  · rw [RatFunc.inftyValuation_of_ne_zero k hf, ← WithZero.exp_zero, WithZero.exp_le_exp]

private lemma ratFunc_adjoin_invX_le_inftySubring {k : Type*} [Field k] [DecidableEq (RatFunc k)] :
    (Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹}).toSubring ≤
      (RatFunc.inftyValuation k).valuationSubring.toSubring := fun f hf ↦ by
  induction hf using Algebra.adjoin_induction with
  | mem _ hy =>
    obtain rfl := Set.mem_singleton_iff.mp hy; rw [← zpow_neg_one]
    exact RatFunc.X_zpow_mem_inftyValuationSubring_of_nonpos (F := k) (by norm_num)
  | algebraMap c =>
    exact (Valuation.mem_valuationSubring_iff _ _).mpr
      (Valuation.IsTrivialOn.valuation_algebraMap_le_one (RatFunc.inftyValuation k) c)
  | add _ _ _ _ ha hb => exact add_mem ha hb
  | mul _ _ _ _ ha hb => exact mul_mem ha hb

private lemma ratFunc_X_zpow_mul_polynomial_mem_adjoin_invX {k : Type*} [Field k] (p : k[X])
    {d : ℕ} (hp : p.natDegree ≤ d) :
    (RatFunc.X : RatFunc k) ^ (-(d : ℤ)) * algebraMap k[X] (RatFunc k) p ∈
      Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹} := by
  have hsum : algebraMap k[X] (RatFunc k) p = ∑ i ∈ Finset.range (d + 1),
      algebraMap k (RatFunc k) (p.coeff i) * (RatFunc.X : RatFunc k) ^ i := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp), map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [hsum, Finset.mul_sum]; refine Subalgebra.sum_mem _ fun i hi ↦ ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show (RatFunc.X : RatFunc k) ^ (-(d : ℤ)) *
      (algebraMap k (RatFunc k) (p.coeff i) * (RatFunc.X : RatFunc k) ^ i) =
      algebraMap k (RatFunc k) (p.coeff i) * ((RatFunc.X : RatFunc k)⁻¹) ^ (d - i) by
    rw [← zpow_natCast ((RatFunc.X : RatFunc k)⁻¹) (d - i), inv_zpow, ← zpow_neg, mul_left_comm,
      ← zpow_natCast (RatFunc.X : RatFunc k) i, ← zpow_add₀ (RatFunc.X_ne_zero (K := k))]
    congr 2; omega]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) _)

private lemma mem_adjoin_invX_of_mem_inftySubring_of_pow_X_mul_mem_polynomial {k : Type*} [Field k]
    [DecidableEq (RatFunc k)] {f : RatFunc k}
    (hf : f ∈ (RatFunc.inftyValuation k).valuationSubring)
    {M : ℕ} {p : k[X]} (hp : (RatFunc.X : RatFunc k) ^ M * f = algebraMap k[X] (RatFunc k) p) :
    f ∈ Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹} := by
  have hpdeg : p.natDegree ≤ M := by
    rcases eq_or_ne p 0 with rfl | hp0; · simp
    have hf0 : f ≠ 0 := fun h0 ↦ RatFunc.algebraMap_ne_zero hp0 (by rw [← hp, h0, mul_zero])
    have hdeg : ((RatFunc.X : RatFunc k) ^ M * f).intDegree ≤ M := by
      rw [RatFunc.intDegree_mul (pow_ne_zero M (RatFunc.X_ne_zero (K := k))) hf0,
        ← zpow_natCast, ratFunc_intDegree_X_zpow]
      have := (ratFunc_mem_inftySubring_iff f).mp hf; omega
    rwa [hp, RatFunc.intDegree_polynomial, Int.ofNat_le] at hdeg
  rw [show f = (RatFunc.X : RatFunc k) ^ (-(M : ℤ)) * algebraMap k[X] (RatFunc k) p by
    rw [← hp, ← mul_assoc, ← zpow_natCast (RatFunc.X : RatFunc k) M,
      ← zpow_add₀ (RatFunc.X_ne_zero (K := k)), neg_add_cancel, zpow_zero, one_mul]]
  exact ratFunc_X_zpow_mul_polynomial_mem_adjoin_invX p hpdeg

variable {k L : Type*} [Field k] [Field L] [Algebra k L] [Algebra (RatFunc k) L]
  [IsScalarTower k (RatFunc k) L] [FiniteDimensional (RatFunc k) L]

private lemma algebraMap_X_mem_integers_iff (P : Place k L) :
    algebraMap (RatFunc k) L (RatFunc.X : RatFunc k) ∈ P.integers ↔
      P.restrict k (RatFunc k) ≠ Place.infty k := by
  have : Algebra.IsIntegral (RatFunc k) L := Algebra.IsIntegral.of_finite (RatFunc k) L
  rw [← Place.mem_integers_restrict_iff k (RatFunc k) P, Place.mem_integers_iff_ord_nonneg]
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible (P.restrict k (RatFunc k)) with
    hinf | ⟨q, hq, hqeq⟩
  · rw [hinf, Place.ord_infty, RatFunc.intDegree_X]; simp
  · rw [hqeq, Place.ord_adicOfIrreducible_X]
    exact ⟨fun _ ↦ Place.adicOfIrreducible_ne_infty hq, fun _ ↦ by split_ifs <;> norm_num⟩

private lemma algebraMap_invX_mem_integers_iff (P : Place k L) :
    (algebraMap (RatFunc k) L (RatFunc.X : RatFunc k))⁻¹ ∈ P.integers ↔
      P.restrict k (RatFunc k) ≠ Place.adicOfIrreducible Polynomial.irreducible_X := by
  have : Algebra.IsIntegral (RatFunc k) L := Algebra.IsIntegral.of_finite (RatFunc k) L
  rw [← map_inv₀, ← Place.mem_integers_restrict_iff k (RatFunc k) P,
    Place.mem_integers_iff_ord_nonneg, Place.ord_inv, neg_nonneg]
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible (P.restrict k (RatFunc k)) with
    hinf | ⟨q, hq, hqeq⟩
  · rw [hinf, Place.ord_infty, RatFunc.intDegree_X]
    exact ⟨fun _ h ↦ Place.adicOfIrreducible_ne_infty _ h.symm, fun _ ↦ by norm_num⟩
  · rw [hqeq, Place.ord_adicOfIrreducible_X, ne_eq,
      Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq Polynomial.irreducible_X]
    split_ifs with h <;> simp [h]

private lemma mem_integralClosure_adjoin_invX_iff_forall_place
    [Algebra (Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹}) L]
    (hRL : ∀ z : Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹},
      algebraMap (Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹}) L z =
        algebraMap (RatFunc k) L (z : RatFunc k)) {x : L} :
    x ∈ integralClosure (Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹}) L ↔
      ∀ P : Place k L,
        P.restrict k (RatFunc k) ≠ Place.adicOfIrreducible Polynomial.irreducible_X →
        x ∈ P.integers := by
  let f := IsScalarTower.toAlgHom k (RatFunc k) L
  let e := ((Subalgebra.equivMapOfInjective (Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹}) f
      (algebraMap (RatFunc k) L).injective).trans
    (Subalgebra.equivOfEq _
      (Algebra.adjoin k {(algebraMap (RatFunc k) L (RatFunc.X : RatFunc k))⁻¹})
      (by rw [AlgHom.map_adjoin_singleton]; simp [f]))).toRingEquiv
  rw [mem_integralClosure_iff, isIntegral_transport_equiv _ _ L e (fun z ↦ (hRL z).symm),
    ← mem_integralClosure_iff,
    mem_integralClosure_adjoin_iff (isFunctionField_of_finiteDimensional k L)]
  exact forall_congr' fun P ↦ by rw [algebraMap_invX_mem_integers_iff]

variable [DecidableEq (RatFunc k)] [Algebra k[X] L]

private lemma mem_integralLatticePair_neg_iff_forall_place {x : L} :
    x ∈ (integralLatticePair k L).neg ↔
      ∀ P : Place k L, P.restrict k (RatFunc k) = Place.infty k → x ∈ P.integers := by
  have : Algebra.IsIntegral (RatFunc k) L := Algebra.IsIntegral.of_finite (RatFunc k) L
  let e : (RatFunc.inftyValuation k).valuationSubring ≃+* (Place.infty k).integers :=
    RingEquiv.subringCongr (congrArg ValuationSubring.toSubring
      (valuationSubring_infty_eq_place_integers k))
  rw [mem_integralLatticePair_neg_iff, isIntegral_transport_equiv _ _ L e (fun _ ↦ rfl)]
  exact Place.isIntegral_iff_forall_restrict_eq_mem_integers
    (isFunctionField_of_finiteDimensional k L) (Place.infty k)

variable [IsScalarTower k k[X] L] [IsScalarTower k[X] (RatFunc k) L]

private lemma mem_integralLatticePair_pos_iff_forall_place {x : L} :
    x ∈ (integralLatticePair k L).pos ↔
      ∀ P : Place k L, P.restrict k (RatFunc k) ≠ Place.infty k → x ∈ P.integers := by
  let φ := IsScalarTower.toAlgHom k k[X] L
  have hinj : Function.Injective φ := fun _ _ h ↦
    IsFractionRing.injective k[X] (RatFunc k) ((algebraMap (RatFunc k) L).injective (by
      simpa only [φ, IsScalarTower.coe_toAlgHom',
        IsScalarTower.algebraMap_apply k[X] (RatFunc k) L] using h))
  let e := ((AlgEquiv.ofInjective φ hinj).trans
    (Subalgebra.equivOfEq φ.range
      (Algebra.adjoin k {algebraMap (RatFunc k) L (RatFunc.X : RatFunc k)})
      (by rw [Algebra.adjoin_singleton_eq_range_aeval]; congr 1
          exact Polynomial.algHom_ext (by
            simp [φ, IsScalarTower.algebraMap_apply k[X] (RatFunc k) L])))).toRingEquiv
  rw [mem_integralLatticePair_pos_iff, isIntegral_transport_equiv _ _ L e (fun _ ↦ rfl),
    ← mem_integralClosure_iff,
    mem_integralClosure_adjoin_iff (isFunctionField_of_finiteDimensional k L)]
  exact forall_congr' fun P ↦ by rw [algebraMap_X_mem_integers_iff]

/-- **Global sections of `integralLatticePair k L` equal Riemann–Roch spaces** at multiples of
the conorm of $\infty$:
$H^0(\mathcal{O}_L, \mathcal{O}_{L,\infty}; m) = L(m \cdot \mathrm{Con}(P_\infty))$. -/
theorem globalSection_integralLatticePair_eq_riemannRochSpace (m : ℤ) :
    (integralLatticePair k L).globalSection m =
      TauCeti.riemannRochSpace
        (m • TauCeti.Divisor.conorm k L
          (AlgebraicGeometry.WeilDivisor.ofPoint (Place.infty k))) := by
  have : Algebra.IsIntegral (RatFunc k) L := Algebra.IsIntegral.of_finite (RatFunc k) L
  ext x
  rw [ProjectiveLatticePair.mem_globalSection_iff, mem_integralLatticePair_pos_iff_forall_place,
    mem_integralLatticePair_neg_iff_forall_place]
  rcases eq_or_ne x 0 with rfl | hx0; · simp [smul_zero, zero_mem]
  rw [mem_riemannRochSpace_iff_neg_le_ord hx0]
  have hord (P : Place k L) (hP : P.restrict k (RatFunc k) = Place.infty k) :
      P.ord (((RatFunc.X : RatFunc k) ^ (-m)) • x) =
        m * (Place.ramificationIdx (RatFunc k) P : ℤ) + P.ord x := by
    rw [Algebra.smul_def,
      P.ord_mul ((map_ne_zero _).mpr (zpow_ne_zero _ (RatFunc.X_ne_zero (K := k)))) hx0,
      map_zpow₀, P.ord_zpow, Place.ord_algebraMap_restrict k (RatFunc k) P, hP, Place.ord_infty,
      RatFunc.intDegree_X]; ring
  refine ⟨fun ⟨hfin, hinf⟩ P ↦ ?_, fun hP ↦ ⟨fun P hne ↦ ?_, fun P heq ↦ ?_⟩⟩
  · rw [AlgebraicGeometry.WeilDivisor.coeff_zsmul, Divisor.coeff_conorm]
    by_cases h : P.restrict k (RatFunc k) = Place.infty k
    · have hp := (P.mem_integers_iff_ord_nonneg).mp (hinf P h)
      rw [hord P h] at hp; rw [h, AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self]; linarith
    · rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne h, mul_zero, mul_zero, neg_zero]
      exact (P.mem_integers_iff_ord_nonneg).mp (hfin P h)
  · have h := hP P
    rw [AlgebraicGeometry.WeilDivisor.coeff_zsmul, Divisor.coeff_conorm,
      AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero, mul_zero, neg_zero] at h
    exact (P.mem_integers_iff_ord_nonneg).mpr h
  · have h := hP P
    rw [AlgebraicGeometry.WeilDivisor.coeff_zsmul, Divisor.coeff_conorm, heq,
      AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self, mul_one] at h
    rw [P.mem_integers_iff_ord_nonneg, hord P heq]; linarith

/-- **Infinite-place basis equivalence ($\mathcal{O}_{V,\infty}$ vs $\mathcal{O}_V^\infty$)**:
for a $k[X]$-basis $b$ of $\mathcal{O}_V$ and integer exponents $r_i$, $\{X^{-r_i} b_i\}$ is an
$\mathcal{O}_\infty$-basis of $\mathcal{O}_{V,\infty}$ iff it is a $k[X^{-1}]$-basis of
$\mathrm{integralClosure}(k[X^{-1}], L) \cap V$. -/
theorem span_zpow_smul_basis_eq_neg_iff
    [Algebra (Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹}) L]
    (hRL : ∀ z : Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹},
      algebraMap (Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹}) L z =
        algebraMap (RatFunc k) L (z : RatFunc k))
    (V : Submodule (RatFunc k) L) {ι : Type*} [Finite ι] (b : Module.Basis ι (RatFunc k) V)
    (hb : Submodule.span k[X] (Set.range b) = (subspaceIntegralLatticePair V).pos) (r : ι → ℤ) :
    Submodule.span (RatFunc.inftyValuation k).valuationSubring
        (Set.range fun i ↦ ((RatFunc.X : RatFunc k) ^ (-r i)) • b i) =
      (subspaceIntegralLatticePair V).neg ↔
    (Submodule.span (Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹})
        (Set.range fun i ↦ ((RatFunc.X : RatFunc k) ^ (-r i)) • b i) : Set V) =
      {v : V | (v : L) ∈ integralClosure (Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹}) L} := by
  have : Algebra.IsIntegral (RatFunc k) L := Algebra.IsIntegral.of_finite (RatFunc k) L
  cases nonempty_fintype ι
  let e : ι → V := fun i ↦ ((RatFunc.X : RatFunc k) ^ (-r i)) • b i
  have hO_of_R {x : L}
      (hx : x ∈ integralClosure (Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹}) L) :
      x ∈ (integralLatticePair k L).neg :=
    mem_integralLatticePair_neg_iff_forall_place.mpr fun P hP ↦
      (mem_integralClosure_adjoin_invX_iff_forall_place hRL).mp hx P
        (hP ▸ (Place.adicOfIrreducible_ne_infty _).symm)
  have hX_zpow_int {P : Place k L} (hP0 : P.restrict k (RatFunc k) ≠
      Place.adicOfIrreducible Polynomial.irreducible_X)
      (hPinf : P.restrict k (RatFunc k) ≠ Place.infty k) (m : ℤ) :
      algebraMap (RatFunc k) L ((RatFunc.X : RatFunc k) ^ m) ∈ P.integers := by
    rw [P.mem_integers_iff_ord_nonneg, map_zpow₀, P.ord_zpow,
      Place.ord_algebraMap_restrict k (RatFunc k) P, Place.ord_X_eq_zero_of_ne hP0 hPinf,
      mul_zero, mul_zero]
  constructor
  · intro hspan
    have he_mem (i) :
        (e i : L) ∈ integralClosure (Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹}) L := by
      rw [mem_integralClosure_adjoin_invX_iff_forall_place hRL]
      have hbi : b i ∈ (subspaceIntegralLatticePair V).pos :=
        hb ▸ (Submodule.subset_span ⟨i, rfl⟩ : b i ∈ Submodule.span k[X] (Set.range b))
      have hei : e i ∈ (subspaceIntegralLatticePair V).neg :=
        hspan ▸ (Submodule.subset_span ⟨i, rfl⟩ :
          e i ∈ Submodule.span (RatFunc.inftyValuation k).valuationSubring (Set.range e))
      intro P hP0; by_cases hPinf : P.restrict k (RatFunc k) = Place.infty k
      · exact mem_integralLatticePair_neg_iff_forall_place.mp hei P hPinf
      · rw [show (e i : L) = algebraMap (RatFunc k) L ((RatFunc.X : RatFunc k) ^ (-r i)) *
          (b i : L) by simp [e, Algebra.smul_def]]
        exact mul_mem (hX_zpow_int hP0 hPinf _)
          (mem_integralLatticePair_pos_iff_forall_place.mp hbi P hPinf)
    ext v; rw [SetLike.mem_coe, Set.mem_ofPred_eq]; refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · induction hv using Submodule.span_induction with
      | mem _ hu => obtain ⟨i, rfl⟩ := hu; exact he_mem i
      | zero => exact Subalgebra.zero_mem _
      | add _ _ _ _ ha hb => exact Subalgebra.add_mem _ ha hb
      | smul c x _ hx =>
        change ((c • x : V) : L) ∈ integralClosure _ L
        rw [show ((c • x : V) : L) = algebraMap _ L c * (x : L) by
          change (c : RatFunc k) • (x : L) = _; rw [Algebra.smul_def, hRL]]
        exact Subalgebra.mul_mem _ (isIntegral_algebraMap (x := c)) hx
    · have hv_neg : v ∈ Submodule.span (RatFunc.inftyValuation k).valuationSubring (Set.range e) :=
        hspan.symm ▸ hO_of_R hv
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hv_neg
      have hc_coord (i) : b.repr v i = (c i : RatFunc k) * (RatFunc.X : RatFunc k) ^ (-r i) := by
        rw [← hc, show ∑ j, c j • e j =
            ∑ j, ((c j : RatFunc k) * (RatFunc.X : RatFunc k) ^ (-r j)) • b j from
          Finset.sum_congr rfl fun j _ ↦ RatFunc.smul_inftyValuationSubring_smul (c j) _ _,
          b.repr_finset_sum_smul]
      let T := (Place.finite_setOf_restrict_eq (k' := k) (F' := L) k (RatFunc k)
        (Place.adicOfIrreducible Polynomial.irreducible_X)).toFinset
      let N : ℕ := ∑ P ∈ T, (-P.ord (v : L)).toNat
      have hXv_pos : (((RatFunc.X : RatFunc k) ^ N) • v) ∈ (subspaceIntegralLatticePair V).pos := by
        rw [mem_subspaceIntegralLatticePair_pos_iff, mem_integralLatticePair_pos_iff_forall_place]
        rcases eq_or_ne (v : L) 0 with hv0 | hv0; · intro P _; simp [Algebra.smul_def, hv0]
        intro P hPinf
        rw [P.mem_integers_iff_ord_nonneg, Submodule.coe_smul, Algebra.smul_def,
          P.ord_mul ((map_ne_zero _).mpr (pow_ne_zero N (RatFunc.X_ne_zero (K := k)))) hv0,
          map_pow, P.ord_pow]
        by_cases hP0 : P.restrict k (RatFunc k) = Place.adicOfIrreducible Polynomial.irreducible_X
        · have hordX : (1 : ℤ) ≤ P.ord (algebraMap (RatFunc k) L (RatFunc.X : RatFunc k)) := by
            rw [Place.ord_algebraMap_restrict k (RatFunc k) P, hP0,
              Place.ord_adicOfIrreducible_X_self, mul_one]
            exact_mod_cast Place.ramificationIdx_pos (RatFunc k) P
          have hNle : ((-P.ord (v : L)).toNat : ℤ) ≤ N := Nat.cast_le.mpr <|
            Finset.single_le_sum (f := fun Q : Place k L ↦ (-Q.ord (v : L)).toNat)
              (fun _ _ ↦ Nat.zero_le _) ((Set.Finite.mem_toFinset _).mpr hP0)
          have := Int.self_le_toNat (-P.ord (v : L)); nlinarith
        · have := (P.mem_integers_iff_ord_nonneg).mp
            ((mem_integralClosure_adjoin_invX_iff_forall_place hRL).mp hv P hP0)
          have := (P.mem_integers_iff_ord_nonneg).mp ((algebraMap_X_mem_integers_iff P).mpr hPinf)
          nlinarith
      have hXv_span : (((RatFunc.X : RatFunc k) ^ N) • v) ∈ Submodule.span k[X] (Set.range b) :=
        hb.symm ▸ hXv_pos
      obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hXv_span
      have hc_R (i) : (c i : RatFunc k) ∈ Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹} := by
        let M : ℕ := N + (-r i).toNat
        have hp_coord : b.repr (((RatFunc.X : RatFunc k) ^ N) • v) i =
            algebraMap k[X] (RatFunc k) (p i) := by
          rw [← hp, show ∑ j, p j • b j = ∑ j, (algebraMap k[X] (RatFunc k) (p j)) • b j from
            Finset.sum_congr rfl fun j _ ↦ (IsScalarTower.algebraMap_smul (RatFunc k) (p j) _).symm,
            b.repr_finset_sum_smul]
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hc_coord i] at hp_coord
        refine mem_adjoin_invX_of_mem_inftySubring_of_pow_X_mul_mem_polynomial (c i).2
          (M := M) (p := Polynomial.X ^ (M - N + r i).toNat * p i) ?_
        rw [map_mul, map_pow, show algebraMap k[X] (RatFunc k) Polynomial.X = RatFunc.X from rfl,
          ← hp_coord]
        calc (RatFunc.X : RatFunc k) ^ M * (c i : RatFunc k)
            = (RatFunc.X : RatFunc k) ^ ((M - N + r i).toNat : ℤ) *
                (RatFunc.X : RatFunc k) ^ (N : ℤ) * (RatFunc.X : RatFunc k) ^ (-r i) *
                (c i : RatFunc k) := by
                  rw [← zpow_add₀ (RatFunc.X_ne_zero (K := k)),
                    ← zpow_add₀ (RatFunc.X_ne_zero (K := k)), ← zpow_natCast]; congr 2; omega
          _ = _ := by rw [zpow_natCast, zpow_natCast]; ring
      exact (Submodule.mem_span_range_iff_exists_fun _).mpr
        ⟨fun i ↦ ⟨(c i : RatFunc k), hc_R i⟩, Subtype.ext (congrArg Subtype.val hc)⟩
  · intro hspan
    refine le_antisymm (Submodule.span_le.mpr ?_) fun v hv ↦ ?_
    · rintro _ ⟨i, rfl⟩
      have hei : e i ∈ (Submodule.span (Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹})
          (Set.range e) : Set V) := Submodule.subset_span ⟨i, rfl⟩
      rw [hspan] at hei; exact hO_of_R hei
    · let D : k[X] := ∏ i : ι, (b.repr v i).denom
      have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ RatFunc.denom_ne_zero _
      let s0 : RatFunc k := (RatFunc.X : RatFunc k) ^ (-(D.natDegree : ℤ)) *
        algebraMap k[X] (RatFunc k) D
      have hs_mem := ratFunc_X_zpow_mul_polynomial_mem_adjoin_invX D le_rfl
      have hs_deg0 : s0.intDegree = 0 := by
        rw [RatFunc.intDegree_mul (zpow_ne_zero _ (RatFunc.X_ne_zero (K := k)))
          (RatFunc.algebraMap_ne_zero hD0), ratFunc_intDegree_X_zpow,
          RatFunc.intDegree_polynomial]; omega
      have hs0 : s0 ≠ 0 := mul_ne_zero (zpow_ne_zero _ (RatFunc.X_ne_zero (K := k)))
        (RatFunc.algebraMap_ne_zero hD0)
      have hsv_pos : (algebraMap k[X] (RatFunc k) D) • v ∈ (subspaceIntegralLatticePair V).pos := by
        rw [← hb, Submodule.mem_span_range_iff_exists_fun]
        choose p hp using fun i ↦ show ∃ p : k[X], b.repr v i * algebraMap k[X] (RatFunc k) D =
            algebraMap k[X] (RatFunc k) p from by
          obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun j ↦ (b.repr v j).denom) (Finset.mem_univ i)
          refine ⟨(b.repr v i).num * q, ?_⟩
          have := RatFunc.algebraMap_ne_zero (K := k) (RatFunc.denom_ne_zero (b.repr v i))
          conv_lhs => lhs; rw [← RatFunc.num_div_denom (b.repr v i)]
          rw [show D = (b.repr v i).denom * q from hq, map_mul, map_mul]; field_simp
        refine ⟨p, ?_⟩; conv_rhs => rw [← b.sum_repr v, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [smul_smul, mul_comm (algebraMap k[X] (RatFunc k) D), hp i,
            IsScalarTower.algebraMap_smul]
      have hsv_int : ((s0 • v : V) : L) ∈
          integralClosure (Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹}) L := by
        rw [mem_integralClosure_adjoin_invX_iff_forall_place hRL]; intro P hP0
        by_cases hPinf : P.restrict k (RatFunc k) = Place.infty k
        · exact mem_integralLatticePair_neg_iff_forall_place.mp
            ((mem_subspaceIntegralLatticePair_neg_iff V _).mp (Submodule.smul_mem _
              (⟨s0, ratFunc_adjoin_invX_le_inftySubring hs_mem⟩ :
                (RatFunc.inftyValuation k).valuationSubring) hv)) P hPinf
        · rw [show ((s0 • v : V) : L) = algebraMap (RatFunc k) L
              ((RatFunc.X : RatFunc k) ^ (-(D.natDegree : ℤ))) *
              ((algebraMap k[X] (RatFunc k) D • v : V) : L) by
            rw [Submodule.coe_smul, Submodule.coe_smul, Algebra.smul_def, Algebra.smul_def,
              ← mul_assoc, ← map_mul]]
          exact mul_mem (hX_zpow_int hP0 hPinf _) (mem_integralLatticePair_pos_iff_forall_place.mp
            ((mem_subspaceIntegralLatticePair_pos_iff V _).mp hsv_pos) P hPinf)
      have hsv_span : (s0 • v) ∈
          Submodule.span (RatFunc.inftyValuation k).valuationSubring (Set.range e) :=
        Submodule.span_induction (fun _ hu ↦ Submodule.subset_span hu) (Submodule.zero_mem _)
          (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
          (fun (c : Algebra.adjoin k {(RatFunc.X : RatFunc k)⁻¹}) _ _ ha ↦ Submodule.smul_mem _
            (⟨c.1, ratFunc_adjoin_invX_le_inftySubring c.2⟩ :
              (RatFunc.inftyValuation k).valuationSubring) ha)
          (show (s0 • v) ∈ _ by rw [← SetLike.mem_coe, hspan]; exact hsv_int)
      let sinv : (RatFunc.inftyValuation k).valuationSubring := ⟨s0⁻¹, by
        rw [ratFunc_mem_inftySubring_iff, RatFunc.intDegree_inv, hs_deg0, neg_zero]⟩
      exact (show v = sinv • (s0 • v) by
        change v = s0⁻¹ • (s0 • v); rw [smul_smul, inv_mul_cancel₀ hs0, one_smul]) ▸
          Submodule.smul_mem _ sinv hsv_span

end PlaceCharacterizationAndInftyBridge

section HessReducedBasis

variable {k L : Type*} [Field k] [DecidableEq (RatFunc k)] [Field L]
  [Algebra k[X] L] [Algebra (RatFunc k) L] [IsScalarTower k[X] (RatFunc k) L]

/-- A $k(X)$-basis $b$ of $V \subseteq L$ with integer tuple $e$ is a *Hess reduced basis* of $V$
if $b$ spans $\mathcal{O}_V$ over $k[X]$ and $\{X^{-e_i} b_i\}$ spans $\mathcal{O}_{V,\infty}$
over $\mathcal{O}_\infty$, equivalently `subspaceIntegralLatticePair V = ofBasis b (-e)`. -/
def IsReducedBasis (V : Submodule (RatFunc k) L) {ι : Type*}
    (b : Module.Basis ι (RatFunc k) V) (e : ι → ℤ) : Prop :=
  subspaceIntegralLatticePair V = ProjectiveLatticePair.ofBasis (F := k) b (fun i ↦ -e i)

/-- Definitional unfolding of `IsReducedBasis`. -/
lemma isReducedBasis_def (V : Submodule (RatFunc k) L) {ι : Type*}
    (b : Module.Basis ι (RatFunc k) V) (e : ι → ℤ) :
    IsReducedBasis V b e ↔
      subspaceIntegralLatticePair V = ProjectiveLatticePair.ofBasis (F := k) b (fun i ↦ -e i) :=
  Iff.rfl

/-- Componentwise characterization of `IsReducedBasis`. -/
@[simp, grind =]
lemma isReducedBasis_iff (V : Submodule (RatFunc k) L) {ι : Type*}
    (b : Module.Basis ι (RatFunc k) V) (e : ι → ℤ) :
    IsReducedBasis V b e ↔
      Submodule.span k[X] (Set.range b) = (subspaceIntegralLatticePair V).pos ∧
      Submodule.span (RatFunc.inftyValuation k).valuationSubring
          (Set.range fun i ↦ ((RatFunc.X : RatFunc k) ^ (-e i)) • b i) =
        (subspaceIntegralLatticePair V).neg :=
  ⟨fun h ↦ ⟨(congrArg ProjectiveLatticePair.pos h).symm,
      (congrArg ProjectiveLatticePair.neg h).symm⟩,
    fun ⟨hp, hn⟩ ↦ ProjectiveLatticePair.ext hp.symm hn.symm⟩

/-- Reindexing a Hess reduced basis along an index equivalence yields a Hess reduced basis. -/
lemma IsReducedBasis.reindex {V : Submodule (RatFunc k) L} {ι κ : Type*}
    {b : Module.Basis ι (RatFunc k) V} {e : ι → ℤ} (h : IsReducedBasis V b e) (σ : ι ≃ κ) :
    IsReducedBasis V (b.reindex σ) (e ∘ σ.symm) := by
  rw [isReducedBasis_iff] at h ⊢
  refine ⟨?_, ?_⟩ <;> [convert h.1 using 2; convert h.2 using 2] <;>
  · ext x; simp only [Module.Basis.coe_reindex, Set.mem_range, Function.comp_apply]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨σ.symm j, hj⟩, fun ⟨i, hi⟩ ↦ ⟨σ i, by simpa using hi⟩⟩

variable [Algebra k L] [IsScalarTower k k[X] L] [IsScalarTower k (RatFunc k) L]

/-- The canonical nondecreasing tuple of scrollar invariants of $V \subseteq L$, defined as the
negated Birkhoff–Grothendieck slopes of `subspaceIntegralLatticePair V`. -/
noncomputable def subspaceScrollarTuple (V : Submodule (RatFunc k) L) :
    Fin (Module.finrank (RatFunc k) V) → ℤ :=
  fun i ↦ -(subspaceIntegralLatticePair V).slopes i

/-- Definitional unfolding of `subspaceScrollarTuple`. -/
lemma subspaceScrollarTuple_def (V : Submodule (RatFunc k) L) :
    subspaceScrollarTuple V = fun i ↦ -(subspaceIntegralLatticePair V).slopes i := rfl

/-- The multiset of scrollar invariants of a $k(X)$-subspace $V \subseteq L$. -/
noncomputable def subspaceScrollarInvariants (V : Submodule (RatFunc k) L) : Multiset ℤ :=
  Finset.univ.val.map (subspaceScrollarTuple V)

/-- Definitional unfolding of `subspaceScrollarInvariants`. -/
lemma subspaceScrollarInvariants_def (V : Submodule (RatFunc k) L) :
    subspaceScrollarInvariants V = Finset.univ.val.map (subspaceScrollarTuple V) := rfl

/-- The cardinality of `subspaceScrollarInvariants V` equals $\dim_{k(X)} V$. -/
@[simp, grind =]
lemma card_subspaceScrollarInvariants (V : Submodule (RatFunc k) L) :
    (subspaceScrollarInvariants V).card = Module.finrank (RatFunc k) V := by
  simp [subspaceScrollarInvariants_def]

/-- The sum of the scrollar invariants of $V$ is the negative of the lattice-pair degree. -/
lemma sum_subspaceScrollarInvariants (V : Submodule (RatFunc k) L) :
    (subspaceScrollarInvariants V).sum = -(subspaceIntegralLatticePair V).degree := by
  rw [subspaceScrollarInvariants_def, ProjectiveLatticePair.degree_def, ← Finset.sum_neg_distrib]
  rfl

/-- **Uniqueness of sorted scrollar invariants**: any nondecreasing scrollar tuple attached to a
Hess reduced basis of $V$ equals `subspaceScrollarTuple V`. -/
theorem IsReducedBasis.eq_subspaceScrollarTuple_of_monotone {V : Submodule (RatFunc k) L}
    {b : Module.Basis (Fin (Module.finrank (RatFunc k) V)) (RatFunc k) V}
    {e : Fin (Module.finrank (RatFunc k) V) → ℤ}
    (hb : IsReducedBasis V b e) (he : Monotone e) :
    e = subspaceScrollarTuple V := by
  have hsl : (subspaceIntegralLatticePair V).slopes = fun i ↦ -e i := by
    rw [(isReducedBasis_def V b e).mp hb]
    exact ProjectiveLatticePair.slopes_ofBasis_eq_of_antitone b (fun _ _ hij ↦ neg_le_neg (he hij))
  funext i; simp [subspaceScrollarTuple_def, hsl]

private lemma multiset_eq_of_sum_max_eq {s t : Multiset ℤ}
    (h : ∀ m : ℤ,
      (s.map fun e ↦ max (0 : ℤ) (m - e + 1)).sum =
        (t.map fun e ↦ max (0 : ℤ) (m - e + 1)).sum) : s = t := by
  have hdiff (u : Multiset ℤ) (m : ℤ) :
      (u.map fun e ↦ max (0 : ℤ) (m - e + 1)).sum -
        (u.map fun e ↦ max (0 : ℤ) ((m - 1) - e + 1)).sum = ((u.filter (· ≤ m)).card : ℤ) := by
    induction u using Multiset.induction_on with
    | empty => simp
    | cons a u ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
        Multiset.filter_cons]
      by_cases hle : a ≤ m <;> simp [hle] <;> omega
  have hle_eq (m : ℤ) : (s.filter (· ≤ m)).card = (t.filter (· ≤ m)).card := by
    have h1 := hdiff s m; rw [h m, h (m - 1)] at h1
    exact Nat.cast_injective (h1.symm.trans (hdiff t m))
  have hcount (u : Multiset ℤ) (m : ℤ) :
      (u.filter (· ≤ m)).card = u.count m + (u.filter (· ≤ m - 1)).card := by
    induction u using Multiset.induction_on with
    | empty => simp
    | cons a u ih =>
      rw [Multiset.filter_cons, Multiset.filter_cons, Multiset.count_cons]
      rcases lt_trichotomy a m with hlt | rfl | hgt
      · simp [hlt.ne', hlt.le, Int.le_sub_one_of_lt hlt, ih]; omega
      · simp [show ¬(a ≤ a - 1) by omega, ih]; omega
      · simp [hgt.ne, hgt.not_ge, show ¬(a ≤ m - 1) by omega, ih]
  refine Multiset.ext.mpr fun m ↦ ?_
  have := hcount s m; have := hcount t m; have := hle_eq m; have := hle_eq (m - 1); omega

variable [FiniteDimensional (RatFunc k) L] [Algebra.IsSeparable (RatFunc k) L]

/-- The canonical scrollar tuple of any $k(X)$-subspace $V \subseteq L$ is nondecreasing. -/
theorem monotone_subspaceScrollarTuple (V : Submodule (RatFunc k) L) :
    Monotone (subspaceScrollarTuple V) := fun _ _ hij ↦
  neg_le_neg ((isFullLattice_subspaceIntegralLatticePair V).antitone_slopes hij)

/-- **Existence of Hess reduced bases**: every $k(X)$-subspace $V \subseteq L$ of a finite
separable extension $L / k(X)$ admits a Hess reduced basis realizing `subspaceScrollarTuple V`. -/
theorem exists_isReducedBasis (V : Submodule (RatFunc k) L) :
    ∃ b : Module.Basis (Fin (Module.finrank (RatFunc k) V)) (RatFunc k) V,
      IsReducedBasis V b (subspaceScrollarTuple V) := by
  obtain ⟨b, hb⟩ := (isFullLattice_subspaceIntegralLatticePair V).exists_basis_ofBasis_slopes
  exact ⟨b, by simpa [IsReducedBasis, subspaceScrollarTuple_def] using hb⟩

/-- **Dimension formula for twisted global sections of a subspace**:
$\dim_k H^0(\mathcal{O}_V, \mathcal{O}_{V,\infty}; m) = \sum_i \max(0, m - e_i + 1)$. -/
theorem finrank_globalSection_subspaceIntegralLatticePair (V : Submodule (RatFunc k) L) (m : ℤ) :
    (Module.finrank k ((subspaceIntegralLatticePair V).globalSection m) : ℤ) =
      ∑ i : Fin (Module.finrank (RatFunc k) V),
        max (0 : ℤ) (m - subspaceScrollarTuple V i + 1) := by
  rw [(isFullLattice_subspaceIntegralLatticePair V).finrank_globalSection m]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [subspaceScrollarTuple_def, sub_eq_add_neg]

/-- Twisted-at-zero form of `finrank_globalSection_subspaceIntegralLatticePair`. -/
lemma finrank_globalSection_twist_subspaceIntegralLatticePair (V : Submodule (RatFunc k) L)
    (m : ℤ) :
    (Module.finrank k (((subspaceIntegralLatticePair V).twist m).globalSection 0) : ℤ) =
      ∑ i : Fin (Module.finrank (RatFunc k) V),
        max (0 : ℤ) (m - subspaceScrollarTuple V i + 1) := by
  rw [ProjectiveLatticePair.globalSection_twist, zero_add]
  exact finrank_globalSection_subspaceIntegralLatticePair V m

/-- **Uniqueness of the multiset of scrollar invariants**: for any finite index type $\iota$ and
any Hess reduced basis $(b, e)$ of $V$, $\{e_i\}_{i \in \iota}$ equals
`subspaceScrollarInvariants V`. -/
theorem IsReducedBasis.map_val_eq_subspaceScrollarInvariants {V : Submodule (RatFunc k) L}
    {ι : Type*} [Fintype ι] {b : Module.Basis ι (RatFunc k) V} {e : ι → ℤ}
    (hb : IsReducedBasis V b e) :
    Finset.univ.val.map e = subspaceScrollarInvariants V := by
  refine multiset_eq_of_sum_max_eq fun m ↦ ?_
  have h1 : ((Finset.univ.val.map e).map fun x ↦ max (0 : ℤ) (m - x + 1)).sum =
      (Module.finrank k ((subspaceIntegralLatticePair V).globalSection m) : ℤ) := by
    rw [(isReducedBasis_def V b e).mp hb, ProjectiveLatticePair.finrank_globalSection_ofBasis,
      Multiset.map_map]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [sub_eq_add_neg]
  rw [h1, finrank_globalSection_subspaceIntegralLatticePair, subspaceScrollarInvariants_def,
    Multiset.map_map]; rfl

omit [DecidableEq (RatFunc k)] [Algebra k[X] L] [IsScalarTower k[X] (RatFunc k) L]
  [IsScalarTower k k[X] L] in
private lemma degree_conorm_infty_eq_finrank :
    Divisor.degree (Divisor.conorm k L
      (AlgebraicGeometry.WeilDivisor.ofPoint (Place.infty k))) =
      (Module.finrank (RatFunc k) L : ℤ) := by
  have h := Divisor.finrank_mul_degree_conorm k L (IsFunctionField.ratFunc k)
    (AlgebraicGeometry.WeilDivisor.ofPoint (Place.infty k))
  rw [Module.finrank_self, Nat.cast_one, one_mul, Divisor.degree_ofPoint, Place.degree_infty,
    Nat.cast_one, mul_one] at h; exact h

/-- Every scrollar invariant of any $k(X)$-subspace $V \subseteq L$ is nonnegative. -/
theorem subspaceScrollarTuple_nonneg (V : Submodule (RatFunc k) L)
    (i : Fin (Module.finrank (RatFunc k) V)) : 0 ≤ subspaceScrollarTuple V i := by
  have hL : IsFunctionField k L := isFunctionField_of_finiteDimensional k L
  have hbotL : (integralLatticePair k L).globalSection (-1) = ⊥ := by
    rw [globalSection_integralLatticePair_eq_riemannRochSpace]
    refine (Divisor.dim_eq_zero_iff_riemannRochSpace_eq_bot hL _).mp
      (Divisor.dim_eq_zero_of_degree_neg hL ?_)
    rw [Divisor.degree_zsmul, degree_conorm_infty_eq_finrank]
    have : (0 : ℤ) < Module.finrank (RatFunc k) L := Nat.cast_pos.mpr Module.finrank_pos; linarith
  have hbotV : (subspaceIntegralLatticePair V).globalSection (-1) = ⊥ :=
    eq_bot_iff.mpr fun v hv ↦ Subtype.ext <| by
      have hvL : (v : L) ∈ (integralLatticePair k L).globalSection (-1) := hv
      rwa [hbotL, Submodule.mem_bot] at hvL
  have hsum := finrank_globalSection_subspaceIntegralLatticePair V (-1)
  rw [hbotV, finrank_bot, Nat.cast_zero] at hsum
  have := Finset.single_le_sum (f := fun j ↦ max (0 : ℤ) (-1 - subspaceScrollarTuple V j + 1))
    (fun _ _ ↦ le_max_left (0 : ℤ) _) (Finset.mem_univ i); omega

/-- Every element of `subspaceScrollarInvariants V` is nonnegative. -/
theorem zero_le_of_mem_subspaceScrollarInvariants {V : Submodule (RatFunc k) L} {e : ℤ}
    (he : e ∈ subspaceScrollarInvariants V) : 0 ≤ e := by
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp he; exact subspaceScrollarTuple_nonneg V i

/-- **Filtration-jump characterization of scrollar invariants**: the dimension increment at $m$
counts the scrollar invariants of $V$ that are at most $m$. -/
theorem finrank_globalSection_sub_prev_eq_card_le (V : Submodule (RatFunc k) L) (m : ℤ) :
    (Module.finrank k ((subspaceIntegralLatticePair V).globalSection m) : ℤ) -
      (Module.finrank k ((subspaceIntegralLatticePair V).globalSection (m - 1)) : ℤ) =
        ((subspaceScrollarInvariants V).filter (· ≤ m)).card := by
  rw [finrank_globalSection_subspaceIntegralLatticePair,
    finrank_globalSection_subspaceIntegralLatticePair, ← Finset.sum_sub_distrib,
    subspaceScrollarInvariants_def, Multiset.filter_map, Multiset.card_map]
  change _ = ((Finset.univ.filter fun i : Fin (Module.finrank (RatFunc k) V) ↦
      subspaceScrollarTuple V i ≤ m).card : ℤ)
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> omega

omit [FiniteDimensional (RatFunc k) L] [Algebra.IsSeparable (RatFunc k) L] in
/-- **$k(X)$-span of a twisted global section space**: for any Hess reduced basis $(b, e)$ of $V$,
the $k(X)$-span of $H^0(\mathcal{O}_V, \mathcal{O}_{V,\infty}; m)$ equals the $k(X)$-span of
$\{b_i \mid e_i \le m\}$. -/
theorem IsReducedBasis.span_ratFunc_globalSection_eq {V : Submodule (RatFunc k) L} {ι : Type*}
    [Finite ι] {b : Module.Basis ι (RatFunc k) V} {e : ι → ℤ}
    (hb : IsReducedBasis V b e) (m : ℤ) :
    Submodule.span (RatFunc k) (((subspaceIntegralLatticePair V).globalSection m) : Set V) =
      Submodule.span (RatFunc k) (b '' {i : ι | e i ≤ m}) := by
  cases nonempty_fintype ι
  refine le_antisymm (Submodule.span_le.mpr fun v hv ↦ ?_) (Submodule.span_le.mpr ?_)
  · have hv' : v ∈ (ProjectiveLatticePair.ofBasis (F := k) b (fun i ↦ -e i)).globalSection m :=
      (isReducedBasis_def V b e).mp hb ▸ hv
    let f := ProjectiveLatticePair.ofBasisGlobalSectionEquiv b (fun i ↦ -e i) m ⟨v, hv'⟩
    have hv_eq : v = ∑ i : ι, (algebraMap k[X] (RatFunc k) (f i : k[X])) • b i := by
      simpa only [ProjectiveLatticePair.coe_ofBasisGlobalSectionEquiv_symm_apply] using
        (congrArg Subtype.val ((ProjectiveLatticePair.ofBasisGlobalSectionEquiv b
          (fun i ↦ -e i) m).symm_apply_apply ⟨v, hv'⟩)).symm
    rw [SetLike.mem_coe, hv_eq]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : e i ≤ m
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · let p : k[X] := (f i : k[X])
      have hp0 : p = 0 := by
        have hdeg : p.degree < ↑((m + -e i + 1).toNat) := Polynomial.mem_degreeLT.mp (f i).2
        rw [show (m + -e i + 1).toNat = 0 by omega, Nat.cast_zero] at hdeg
        by_contra hne; exact not_le_of_gt hdeg (Polynomial.zero_le_degree_iff.mpr hne)
      change (algebraMap k[X] (RatFunc k) p) • b i ∈ _
      rw [hp0, map_zero, zero_smul]; exact Submodule.zero_mem _
  · rintro _ ⟨i, hi, rfl⟩; have hi' : e i ≤ m := hi
    refine Submodule.subset_span ?_
    rw [SetLike.mem_coe, (isReducedBasis_def V b e).mp hb,
      ProjectiveLatticePair.mem_globalSection_iff]
    refine ⟨Submodule.subset_span ⟨i, rfl⟩, (show ((RatFunc.X : RatFunc k) ^ (-m)) • b i =
      (⟨(RatFunc.X : RatFunc k) ^ (e i - m),
        RatFunc.X_zpow_mem_inftyValuationSubring_of_nonpos (by omega)⟩ :
        (RatFunc.inftyValuation k).valuationSubring) •
          (((RatFunc.X : RatFunc k) ^ (-e i)) • b i) by
      rw [RatFunc.smul_inftyValuationSubring_smul]; dsimp only
      rw [← zpow_add₀ (RatFunc.X_ne_zero (K := k))]; congr 2; omega) ▸
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩

/-- The $k(X)$-dimension of the $k(X)$-span of $H^0(\mathcal{O}_V, \mathcal{O}_{V,\infty}; m)$
equals the number of scrollar invariants of $V$ at most $m$. -/
theorem finrank_span_ratFunc_globalSection (V : Submodule (RatFunc k) L) (m : ℤ) :
    Module.finrank (RatFunc k)
        (Submodule.span (RatFunc k)
          (((subspaceIntegralLatticePair V).globalSection m) : Set V)) =
      ((subspaceScrollarInvariants V).filter (· ≤ m)).card := by
  obtain ⟨b, hb⟩ := exists_isReducedBasis V
  let S : Finset (Fin (Module.finrank (RatFunc k) V)) :=
    Finset.univ.filter fun i ↦ subspaceScrollarTuple V i ≤ m
  have hli : LinearIndependent (RatFunc k) (fun i : S ↦ b i.1) :=
    b.linearIndependent.comp (fun i : S ↦ i.1) Subtype.val_injective
  rw [hb.span_ratFunc_globalSection_eq m, show b '' {i | subspaceScrollarTuple V i ≤ m} =
      Set.range (fun i : S ↦ b i.1) by ext x; simp [S],
    finrank_span_eq_card hli, Fintype.card_coe, subspaceScrollarInvariants_def,
    Multiset.filter_map, Multiset.card_map]; rfl

/-- **Spanning upper-bound criterion for scrollar invariants**: if
$H^0(\mathcal{O}_V, \mathcal{O}_{V,\infty}; M)$ spans $V$ over $k(X)$, then every scrollar
invariant of $V$ is at most $M$. -/
theorem le_of_span_globalSection_eq_top {V : Submodule (RatFunc k) L} {M : ℤ}
    (hspan : Submodule.span (RatFunc k)
      (((subspaceIntegralLatticePair V).globalSection M) : Set V) = ⊤)
    {e : ℤ} (he : e ∈ subspaceScrollarInvariants V) : e ≤ M := by
  have hfr := finrank_span_ratFunc_globalSection V M; rw [hspan, finrank_top] at hfr
  have heq : (subspaceScrollarInvariants V).filter (· ≤ M) = subspaceScrollarInvariants V :=
    Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _)
      (by rw [← hfr, card_subspaceScrollarInvariants])
  rw [← heq, Multiset.mem_filter] at he; exact he.2

/-- **Explicit generator upper-bound criterion**: if a family $u_i \in \mathcal{O}_L \cap V$ spans
$V$ over $k(X)$ and satisfies $X^{-M} u_i \in \mathcal{O}_{L,\infty}$ for all $i$, then every
scrollar invariant of $V$ is at most $M$. -/
theorem le_of_span_eq_of_mem_integralLatticePair {V : Submodule (RatFunc k) L} {ι : Type*}
    {u : ι → L} (huV : ∀ i, u i ∈ V) (hspan : V ≤ Submodule.span (RatFunc k) (Set.range u))
    {M : ℤ} (hpos : ∀ i, u i ∈ (integralLatticePair k L).pos)
    (hneg : ∀ i, ((RatFunc.X : RatFunc k) ^ (-M)) • u i ∈ (integralLatticePair k L).neg)
    {e : ℤ} (he : e ∈ subspaceScrollarInvariants V) : e ≤ M := by
  refine le_of_span_globalSection_eq_top (eq_top_iff.mpr fun v _ ↦ ?_) he
  have hmap : Submodule.span (RatFunc k) (Set.range u) ≤
      (Submodule.span (RatFunc k)
        (((subspaceIntegralLatticePair V).globalSection M) : Set V)).map V.subtype := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    exact ⟨⟨u i, huV i⟩, Submodule.subset_span ⟨hpos i, hneg i⟩, rfl⟩
  obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.mp (hmap (hspan v.2)); exact Subtype.ext hwv ▸ hw

/-- Two decompositions whose twisted global sections have matching $k$-dimensions at every twist
have identical scrollar invariant multisets. -/
theorem subspaceScrollarInvariants_eq_sum_of_finrank_globalSection_eq {α : Type*} [Fintype α]
    (V : Submodule (RatFunc k) L) (W : α → Submodule (RatFunc k) L)
    (hdim : ∀ m : ℤ,
      Module.finrank k ((subspaceIntegralLatticePair V).globalSection m) =
        ∑ a : α, Module.finrank k ((subspaceIntegralLatticePair (W a)).globalSection m)) :
    subspaceScrollarInvariants V = ∑ a : α, subspaceScrollarInvariants (W a) := by
  refine multiset_eq_of_sum_max_eq fun m ↦ ?_
  have hsum (U : Submodule (RatFunc k) L) :
      ((subspaceScrollarInvariants U).map fun e ↦ max (0 : ℤ) (m - e + 1)).sum =
        (Module.finrank k ((subspaceIntegralLatticePair U).globalSection m) : ℤ) := by
    rw [finrank_globalSection_subspaceIntegralLatticePair, subspaceScrollarInvariants_def,
      Multiset.map_map]; rfl
  rw [hsum V, hdim m, Nat.cast_sum, show ((∑ a : α, subspaceScrollarInvariants (W a)).map
      fun e ↦ max (0 : ℤ) (m - e + 1)).sum = ∑ a : α,
      ((subspaceScrollarInvariants (W a)).map fun e ↦ max (0 : ℤ) (m - e + 1)).sum from by
    induction (Finset.univ : Finset α) using Finset.cons_induction with
    | empty => simp | cons _ _ _ ih => simp [ih]]
  exact Finset.sum_congr rfl fun a _ ↦ (hsum (W a)).symm

/-- **Additivity of scrollar invariants on lattice-compatible internal direct sums**: if
$W_a \subseteq V$ are independent with lattice-preserving $k(X)$-linear projections $\pi_a$ summing
to $\mathrm{id}_V$, then `subspaceScrollarInvariants V = ∑ a, subspaceScrollarInvariants (W a)`. -/
theorem subspaceScrollarInvariants_iSup_of_proj {α : Type*} [Fintype α]
    (V : Submodule (RatFunc k) L) (W : α → Submodule (RatFunc k) L)
    (hind : iSupIndep W) (hWle : ∀ a, W a ≤ V) (π : α → (V →ₗ[RatFunc k] V))
    (hπ_mem : ∀ a v, (π a v : L) ∈ W a) (hπ_sum : ∀ v, ∑ a, π a v = v)
    (hπ_pos : ∀ a v, v ∈ (subspaceIntegralLatticePair V).pos →
      π a v ∈ (subspaceIntegralLatticePair V).pos)
    (hπ_neg : ∀ a v, v ∈ (subspaceIntegralLatticePair V).neg →
      π a v ∈ (subspaceIntegralLatticePair V).neg) :
    subspaceScrollarInvariants V = ∑ a : α, subspaceScrollarInvariants (W a) := by
  classical
  refine subspaceScrollarInvariants_eq_sum_of_finrank_globalSection_eq V W fun m ↦ ?_
  have (a : α) : FiniteDimensional k ((subspaceIntegralLatticePair (W a)).globalSection m) :=
    (isFullLattice_subspaceIntegralLatticePair (W a)).finiteDimensional_globalSection m
  let toFun : (subspaceIntegralLatticePair V).globalSection m →ₗ[k]
      (∀ a : α, (subspaceIntegralLatticePair (W a)).globalSection m) :=
    { toFun := fun v a ↦ ⟨⟨(π a v.1 : L), hπ_mem a v.1⟩, ⟨hπ_pos a v.1 v.2.1, by
        change ((RatFunc.X : RatFunc k) ^ (-m)) • (π a v.1 : L) ∈ (integralLatticePair k L).neg
        rw [show ((RatFunc.X : RatFunc k) ^ (-m)) • (π a v.1 : L) =
          (π a (((RatFunc.X : RatFunc k) ^ (-m)) • v.1) : L) by rw [map_smul]; rfl]
        exact hπ_neg a _ v.2.2⟩⟩
      map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (Subtype.ext (by simp))
      map_smul' := fun c v ↦ funext fun a ↦ Subtype.ext (Subtype.ext (by
        change (π a (c • v.1) : L) = c • (π a v.1 : L); rw [(π a).map_smul_of_tower c v.1]; rfl)) }
  let invFun : (∀ a : α, (subspaceIntegralLatticePair (W a)).globalSection m) →ₗ[k]
      (subspaceIntegralLatticePair V).globalSection m :=
    { toFun := fun f ↦ ⟨∑ a : α, ⟨(f a : L), hWle a (f a).1.2⟩,
        ⟨Submodule.sum_mem _ fun a _ ↦ (f a).2.1, by
          rw [Finset.smul_sum]; exact Submodule.sum_mem _ fun a _ ↦ (f a).2.2⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (by simp [Finset.sum_add_distrib]))
      map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (by simp [Finset.smul_sum])) }
  have hleft : invFun.comp toFun = LinearMap.id := LinearMap.ext fun v ↦
    Subtype.ext (Subtype.ext (by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, invFun, toFun, LinearMap.coe_mk,
        AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum]
      simpa using congrArg Subtype.val (hπ_sum v.1)))
  have hright : toFun.comp invFun = LinearMap.id := LinearMap.ext fun f ↦ funext fun a ↦
    Subtype.ext (Subtype.ext (by
      let v : V := ∑ b : α, ⟨(f b : L), hWle b (f b).1.2⟩
      have hterm (b) : (π b v : L) - (f b : L) ∈ W b := (W b).sub_mem (hπ_mem b v) (f b).1.2
      have hs : (π a v : L) - (f a : L) +
          ∑ b ∈ Finset.univ.erase a, ((π b v : L) - (f b : L)) = 0 := by
        rw [Finset.add_sum_erase _ (fun b ↦ (π b v : L) - (f b : L)) (Finset.mem_univ a),
          Finset.sum_sub_distrib, ← AddSubmonoidClass.coe_finsetSum, hπ_sum v]
        simp [v]
      exact sub_eq_zero.mp ((Submodule.disjoint_def.mp (hind a)) _ (hterm a)
        (eq_neg_of_add_eq_zero_left hs ▸ Submodule.neg_mem _ (Submodule.sum_mem _ fun b hb ↦
          Submodule.mem_iSup_of_mem b
            (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hb) (hterm b)))))))
  rw [LinearEquiv.finrank_eq (LinearEquiv.ofLinearMap toFun invFun hright hleft),
    Module.finrank_pi_fintype]

end HessReducedBasis

end RatFunc
