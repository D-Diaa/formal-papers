module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.PadicInt
public import TauCeti.RingTheory.Valuation.ValuativeRel.RankLeOne

import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-!
# Specialization Geometry in Valuation and Adic Spectra

This module develops the vertical and horizontal specialization geometry of valuation spectra
`Spv A`, continuous valuation loci `cont A`, and adic spectra `spa Aplus` (`Spa(A, A⁺)`), building
on `TauCeti`'s valuation-spectrum, residue-field, coarsening, and analytic-point foundations:

1. **Field valuation-subring correspondence (`toValuationSubring`, `ofValuationSubring`,
   `equivValuationSubring`)**: over a field `K`, points of `Spv K` correspond bijectively to
   valuation subrings of `K`, exchanging specialization `v ⤳ w` anti-monotonically with subring
   inclusion and monotonically with maximal-ideal inclusion.
2. **Support monotonicity, residue-field embeddings, and vertical coarsening
   (`IsVerticalSpecializes`, `coarsen`, `toResidueFieldSpv`,
   `convexSubgroupEquivVerticalGenerizations`)**: on `Spv A`, specialization enlarges prime
   supports (`supp_le_of_specializes`), pullback along `A → κ(𝔭)` is a topological embedding onto
   the support fiber (`isEmbedding_comap_algebraMap_residueField`), and vertical coarsening
   `w.coarsen H` parametrizes vertical generizations `{v : Spv A // IsVerticalSpecializes v w}`
   (and field generizations via `convexSubgroupEquivGenerizations`) by order-convex subgroups of
   `(w.valuation.ValueGroup₀)ˣ`, proving that vertical generizations form a chain.
3. **Pure verticality of analytic generizations and unique rank-one generizations
   (`supp_eq_of_specializes_of_isAnalyticPoint`, `rankLeOneGenerization`)**: over a Huber ring `A`,
   continuous generizations of an analytic point `w` are analytic and purely vertical
   (`v.supp = w.supp`). When `Aplus ≤ Huber.powerBoundedSubring A`, every `w ∈ spaAnalytic Aplus`
   admits a unique rank-at-most-one generization `rankLeOneGenerization hAplus hw` in
   `spaAnalytic Aplus`, which is nontrivial and is the maximal generization of `w` in `cont A`.
4. **Sharpness and non-vacuity witnesses on `ℤ_[p]`**: on `Spa(ℤ_[p], ℤ_[p])`, the analytic
   `p`-adic generic point `η` specializes horizontally to the non-analytic closed trivial point
   `s = trivialSection ⊤` (`η.supp = ⊥ ≠ s.supp`), while `η.coarsen ⊤` exhibits a strict vertical
   generization of `η` in `Spv ℤ_[p]`.

## Main declarations

- `TauCeti.ValuationSpectrum.toValuationSubring`, `TauCeti.ValuationSpectrum.ofValuationSubring`,
  `TauCeti.ValuationSpectrum.equivValuationSubring`,
  `TauCeti.ValuationSpectrum.specializes_iff_toValuationSubring_le`,
  `TauCeti.ValuationSpectrum.specializes_iff_nonunits_le`,
  `TauCeti.ValuationSpectrum.specializes_iff_maximalIdeal_le`,
  `TauCeti.ValuationSpectrum.ofValuationSubring_specializes_iff`: field valuation-subring bijection
  and specialization dictionary on `Spv K`.
- `TauCeti.ValuationSpectrum.IsVerticalSpecializes`, `TauCeti.ValuationSpectrum.coarsen`,
  `TauCeti.ValuationSpectrum.supp_le_of_specializes`,
  `TauCeti.ValuationSpectrum.suppFun_specializes`,
  `TauCeti.ValuationSpectrum.isEmbedding_comap_algebraMap_residueField`,
  `TauCeti.ValuationSpectrum.range_comap_algebraMap_residueField`,
  `TauCeti.ValuationSpectrum.toResidueFieldSpv`: vertical specialization, coarsening, support
  monotonicity, and residue-field fiber embedding on `Spv A`.
- `TauCeti.ValuationSpectrum.coarsen_specializes_coarsen_iff`,
  `TauCeti.ValuationSpectrum.coarsen_injective`,
  `TauCeti.ValuationSpectrum.existsUnique_coarsen_eq_of_isVerticalSpecializes`,
  `TauCeti.ValuationSpectrum.convexSubgroupEquivVerticalGenerizations`,
  `TauCeti.ValuationSpectrum.convexSubgroupEquivGenerizations`,
  `TauCeti.ValuationSpectrum.specializes_or_specializes_of_isVerticalSpecializes`,
  `TauCeti.ValuationSpectrum.specializes_or_specializes_of_specializes`: convex-subgroup
  parametrization and chain property of vertical and field generizations.
- `TauCeti.ValuationSpectrum.IsAnalyticPoint.of_specializes`,
  `TauCeti.ValuationSpectrum.supp_eq_of_specializes_of_isAnalyticPoint`,
  `TauCeti.ValuationSpectrum.specializes_or_specializes_of_mem_cont_of_isAnalyticPoint`,
  `TauCeti.ValuationSpectrum.existsUnique_rankLeOne_specializes_of_mem_spaAnalytic`,
  `TauCeti.ValuationSpectrum.rankLeOneGenerization`,
  `TauCeti.ValuationSpectrum.padicInt_horizontal_specializes_sharpness`,
  `TauCeti.ValuationSpectrum.exists_padicInt_strict_isVerticalSpecializes`: pure verticality,
  unique rank-one generizations in `spaAnalytic Aplus`, and sharpness witnesses on `ℤ_[p]`.
-/

public section

namespace TauCeti.ValuationSpectrum

open TauCeti

/-! ### Valuation Subrings and Specialization over a Field -/

section FieldValuationSubring

variable {K : Type*} [Field K]

/-- The valuation subring `𝒪_v = {x ∈ K | v(x) ≤ 1}` of a field `K` associated to `v : Spv K`. -/
noncomputable def toValuationSubring (v : Spv K) : ValuationSubring K :=
  v.valuation.valuationSubring

/-- Definitional unfolding of `toValuationSubring`. -/
theorem toValuationSubring_def (v : Spv K) :
    v.toValuationSubring = v.valuation.valuationSubring := by rfl

/-- The point of `Spv K` determined by the canonical valuation of a valuation subring `V` of `K`. -/
noncomputable def ofValuationSubring (V : ValuationSubring K) : Spv K :=
  ofValuation V.valuation

/-- Definitional unfolding of `ofValuationSubring`. -/
theorem ofValuationSubring_def (V : ValuationSubring K) :
    ofValuationSubring V = ofValuation V.valuation := by rfl

@[simp, grind =]
theorem mem_toValuationSubring_iff (v : Spv K) (x : K) :
    x ∈ v.toValuationSubring ↔ v.toValuativeRel.vle x 1 := by
  rw [toValuationSubring_def, Valuation.mem_valuationSubring_iff, ← map_one v.valuation,
    valuation_le_iff]

@[simp, grind =]
theorem toValuationSubring_ofValuationSubring (V : ValuationSubring K) :
    (ofValuationSubring V).toValuationSubring = V :=
  SetLike.ext fun x ↦ by
    rw [mem_toValuationSubring_iff, ofValuationSubring_def, vle_ofValuation, map_one,
      ValuationSubring.valuation_le_one_iff]

@[simp, grind =]
theorem ofValuationSubring_toValuationSubring (v : Spv K) :
    ofValuationSubring v.toValuationSubring = v :=
  ofValuation_valuationSubring_valuation v

@[simp, grind =]
theorem toValuationSubring_comap {L : Type*} [Field L] (g : K →+* L) (w : Spv L) :
    (comap g w).toValuationSubring = w.toValuationSubring.comap g :=
  valuationSubring_valuation_comap g w

/-- Pullback of `ofValuationSubring W` along a field homomorphism `g : K →+* L` equals
`ofValuationSubring (W.comap g)`. -/
theorem comap_ofValuationSubring {L : Type*} [Field L] (g : K →+* L) (W : ValuationSubring L) :
    comap g (ofValuationSubring W) = ofValuationSubring (W.comap g) :=
  comap_ofValuation_valuation g W

variable (K) in
/-- The canonical bijection `Spv K ≃ ValuationSubring K` sending `v` to `v.toValuationSubring` and
`V` to `ofValuationSubring V`. -/
noncomputable def equivValuationSubring : Spv K ≃ ValuationSubring K where
  toFun := toValuationSubring
  invFun := ofValuationSubring
  left_inv := ofValuationSubring_toValuationSubring
  right_inv := toValuationSubring_ofValuationSubring

@[simp, grind =]
theorem equivValuationSubring_apply (v : Spv K) :
    equivValuationSubring K v = v.toValuationSubring := by rfl

@[simp, grind =]
theorem equivValuationSubring_symm_apply (V : ValuationSubring K) :
    (equivValuationSubring K).symm V = ofValuationSubring V := by rfl

@[simp, grind =]
theorem supp_eq_bot_of_field (v : Spv K) : v.supp = ⊥ :=
  Ideal.eq_bot_of_prime v.supp

/-- Over a field `K`, `v ⤳ w` in `Spv K` holds iff `w.toValuationSubring ≤ v.toValuationSubring`. -/
theorem specializes_iff_toValuationSubring_le {v w : Spv K} :
    v ⤳ w ↔ w.toValuationSubring ≤ v.toValuationSubring := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ specializes_of_forall_mem_basicOpen fun f s hw ↦ ?_⟩
  · rw [mem_toValuationSubring_iff] at hx ⊢
    exact vle_of_specializes h hx w.toValuativeRel.not_vle_one_zero
  · rw [mem_basicOpen_iff] at hw ⊢
    have hs0 : s ≠ 0 := fun hs ↦ hw.2 (hs ▸ w.toValuativeRel.vle_refl 0)
    have hfs_w : w.toValuativeRel.vle (f / s) 1 :=
      let _ := w.toValuativeRel; (ValuativeRel.div_vle_one_iff hs0).mpr hw.1
    have hfs_v : v.toValuativeRel.vle (f / s) 1 :=
      (mem_toValuationSubring_iff v (f / s)).mp
        (h ((mem_toValuationSubring_iff w (f / s)).mpr hfs_w))
    refine ⟨let _ := v.toValuativeRel; (ValuativeRel.div_vle_one_iff hs0).mp hfs_v, fun hs_v ↦ ?_⟩
    have h10 := v.toValuativeRel.mul_vle_mul_right hs_v s⁻¹
    rw [inv_mul_cancel₀ hs0, mul_zero] at h10
    exact v.toValuativeRel.not_vle_one_zero h10

/-- Over a field `K`, `v ⤳ w` in `Spv K` holds iff `v.toValuationSubring.nonunits` is contained in
`w.toValuationSubring.nonunits`. -/
theorem specializes_iff_nonunits_le {v w : Spv K} :
    v ⤳ w ↔ v.toValuationSubring.nonunits ≤ w.toValuationSubring.nonunits := by
  rw [specializes_iff_toValuationSubring_le, ValuationSubring.nonunits_le_nonunits]

/-- Over a field `K`, `v ⤳ w` in `Spv K` holds iff the maximal ideal `𝔪_v ⊆ K` of
`v.toValuationSubring` is contained in `𝔪_w ⊆ K` of `w.toValuationSubring`. -/
theorem specializes_iff_maximalIdeal_le {v w : Spv K} :
    v ⤳ w ↔
      ((↑) '' (IsLocalRing.maximalIdeal v.toValuationSubring : Set v.toValuationSubring) : Set K) ⊆
        ((↑) '' (IsLocalRing.maximalIdeal w.toValuationSubring :
          Set w.toValuationSubring) : Set K) := by
  rw [ValuationSubring.image_maximalIdeal, ValuationSubring.image_maximalIdeal,
    SetLike.coe_subset_coe, specializes_iff_nonunits_le]

/-- Specialization between points attached to valuation subrings reverses subring inclusion. -/
@[simp, grind =]
theorem ofValuationSubring_specializes_iff {V₁ V₂ : ValuationSubring K} :
    ofValuationSubring V₁ ⤳ ofValuationSubring V₂ ↔ V₂ ≤ V₁ := by
  rw [specializes_iff_toValuationSubring_le, toValuationSubring_ofValuationSubring,
    toValuationSubring_ofValuationSubring]

end FieldValuationSubring

/-! ### Support Monotonicity, Vertical Specializations, and Coarsening on `Spv A` -/

section VerticalAndResidueField

variable {A : Type*} [CommRing A]

/-- Specialization in `Spv A` maps to specialization in `Spec A` under `suppFun`. -/
theorem suppFun_specializes {v w : Spv A} (h : v ⤳ w) : suppFun v ⤳ suppFun w :=
  h.map continuous_suppFun

/-- Specialization in `Spv A` enlarges the prime support ideal: `v ⤳ w → supp v ≤ supp w`. -/
theorem supp_le_of_specializes {v w : Spv A} (h : v ⤳ w) : v.supp ≤ w.supp := by
  rw [← suppFun_asIdeal, ← suppFun_asIdeal]
  exact (PrimeSpectrum.le_iff_specializes (suppFun v) (suppFun w)).mpr (suppFun_specializes h)

/-- A specialization `v ⤳ w` in `Spv A` is *vertical* if `v.supp = w.supp`. -/
def IsVerticalSpecializes (v w : Spv A) : Prop :=
  v ⤳ w ∧ v.supp = w.supp

@[simp, grind =]
theorem isVerticalSpecializes_iff (v w : Spv A) :
    IsVerticalSpecializes v w ↔ v ⤳ w ∧ v.supp = w.supp := Iff.rfl

/-- Vertical specialization is reflexive. -/
@[refl]
theorem IsVerticalSpecializes.refl (v : Spv A) : IsVerticalSpecializes v v :=
  ⟨specializes_rfl, rfl⟩

/-- Implicit-argument reflexivity for `IsVerticalSpecializes`. -/
theorem IsVerticalSpecializes.rfl {v : Spv A} : IsVerticalSpecializes v v :=
  IsVerticalSpecializes.refl v

/-- Vertical specialization is transitive. -/
theorem IsVerticalSpecializes.trans {u v w : Spv A}
    (huv : IsVerticalSpecializes u v) (hvw : IsVerticalSpecializes v w) :
    IsVerticalSpecializes u w :=
  ⟨huv.1.trans hvw.1, huv.2.trans hvw.2⟩

/-- Vertical specialization is antisymmetric on `Spv A`. -/
theorem IsVerticalSpecializes.antisymm {v w : Spv A}
    (hvw : IsVerticalSpecializes v w) (hwv : IsVerticalSpecializes w v) : v = w :=
  (hvw.1.antisymm hwv.1).eq

/-- Over a field `K`, every specialization in `Spv K` is vertical. -/
@[grind =]
theorem isVerticalSpecializes_iff_specializes_of_field {K : Type*} [Field K] (v w : Spv K) :
    IsVerticalSpecializes v w ↔ v ⤳ w := by simp [isVerticalSpecializes_iff]

/-- The vertical coarsening `w / H` of `w : Spv A` by an order-convex subgroup `H` of
`(w.valuation.ValueGroup₀)ˣ`. -/
noncomputable def coarsen (w : Spv A)
    (H : ConvexSubgroup (w.valuation.ValueGroup₀)ˣ) : Spv A :=
  ofValuation (w.valuation.restrict.coarsenByUnits H)

/-- Definitional unfolding of `coarsen`. -/
theorem coarsen_def (w : Spv A) (H : ConvexSubgroup (w.valuation.ValueGroup₀)ˣ) :
    w.coarsen H = ofValuation (w.valuation.restrict.coarsenByUnits H) := by rfl

/-- Vertical coarsening preserves the prime support ideal. -/
@[simp, grind =]
theorem supp_coarsen (w : Spv A) (H : ConvexSubgroup (w.valuation.ValueGroup₀)ˣ) :
    (w.coarsen H).supp = w.supp := by
  rw [coarsen_def, supp_ofValuation, Valuation.coarsenByUnits_supp, w.supp_eq_valuation_supp]
  ext a; simp only [Valuation.mem_supp_iff, Valuation.restrict_eq_zero_iff]

/-- Every vertical coarsening `w.coarsen H` specializes to `w` in `Spv A`. -/
theorem coarsen_specializes (w : Spv A) (H : ConvexSubgroup (w.valuation.ValueGroup₀)ˣ) :
    w.coarsen H ⤳ w := by
  refine specializes_of_forall_mem_basicOpen fun f s hws ↦ ?_
  rw [mem_basicOpen_iff_valuation] at hws
  rw [coarsen_def, mem_basicOpen_iff, vle_ofValuation, vle_ofValuation, map_zero, le_zero_iff,
    Valuation.coarsenByUnits_apply, Valuation.coarsenByUnits_apply]
  refine ⟨coarsenMapOfValueGroup_monotone H (w.valuation.restrict_le_iff.mpr hws.1), ?_⟩
  rw [map_eq_zero, Valuation.restrict_eq_zero_iff]; exact hws.2

/-- Every vertical coarsening `w.coarsen H` is a vertical specialization of `w`. -/
theorem isVerticalSpecializes_coarsen (w : Spv A)
    (H : ConvexSubgroup (w.valuation.ValueGroup₀)ˣ) :
    IsVerticalSpecializes (w.coarsen H) w :=
  ⟨coarsen_specializes w H, supp_coarsen w H⟩

/-- Coarsening by the trivial convex subgroup `⊥` leaves `w` unchanged. -/
@[simp, grind =]
theorem coarsen_bot (w : Spv A) : w.coarsen ⊥ = w := by
  rw [coarsen_def]
  refine (ofValuation_eq_of_isEquiv ?_).trans (ofValuation_valuation w)
  refine Valuation.IsEquiv.trans (fun x y ↦ ?_) w.valuation.isEquiv_restrict.symm
  rw [Valuation.coarsenByUnits_apply, Valuation.coarsenByUnits_apply]
  rcases eq_or_ne (w.valuation.restrict x) 0 with hx0 | hx0
  · rw [hx0, map_zero]; exact ⟨fun _ ↦ zero_le, fun _ ↦ zero_le⟩
  rcases eq_or_ne (w.valuation.restrict y) 0 with hy0 | hy0
  · rw [hy0, map_zero, le_zero_iff, le_zero_iff, map_eq_zero]
  · rw [← Units.val_mk0 hx0, ← Units.val_mk0 hy0, coarsenMapOfValueGroup_apply_coe,
      coarsenMapOfValueGroup_apply_coe, WithZero.coe_le_coe, QuotientGroup.mk'_apply,
      QuotientGroup.mk'_apply, ConvexSubgroup.quotient_le_iff]
    simp only [ConvexSubgroup.bot_toSubgroup, Subgroup.mem_bot, inv_mul_le_iff_le_mul, mul_one,
      inv_mul_eq_one, ← Units.val_le_val, ← Units.val_inj, Units.val_mk0]
    exact ⟨fun h ↦ h.elim id fun heq ↦ heq.symm.le, Or.inl⟩

/-- Coarsening by `⊤` yields the trivial valuation `trivialSection (suppFun w)` on `supp w`. -/
@[simp, grind =]
theorem coarsen_top (w : Spv A) : w.coarsen ⊤ = trivialSection (suppFun w) := by
  refine ext' fun x y ↦ ?_
  rw [coarsen_def, vle_ofValuation, trivialSection_vle_iff, suppFun_asIdeal,
    w.supp_eq_valuation_supp, Valuation.mem_supp_iff, Valuation.mem_supp_iff,
    Valuation.coarsenByUnits_apply, Valuation.coarsenByUnits_apply]
  rcases eq_or_ne (w.valuation x) 0 with hx0 | hx0
  · simp [hx0, w.valuation.restrict_eq_zero_iff.mpr hx0]
  rcases eq_or_ne (w.valuation y) 0 with hy0 | hy0
  · rw [← Units.val_mk0 (w.valuation.restrict_eq_zero_iff.not.mpr hx0),
      coarsenMapOfValueGroup_apply_coe, w.valuation.restrict_eq_zero_iff.mpr hy0, map_zero]
    simp [hx0, hy0]
  · rw [← Units.val_mk0 (w.valuation.restrict_eq_zero_iff.not.mpr hx0),
      ← Units.val_mk0 (w.valuation.restrict_eq_zero_iff.not.mpr hy0),
      coarsenMapOfValueGroup_apply_coe, coarsenMapOfValueGroup_apply_coe, WithZero.coe_le_coe,
      QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, ConvexSubgroup.quotient_le_iff]
    simp [hy0]

/-- Pullback along `A → κ(𝔭)` is a topological embedding `Spv κ(𝔭) → Spv A` onto the support fiber
`{v | v.supp = 𝔭}` (see `range_comap_algebraMap_residueField`). -/
theorem isEmbedding_comap_algebraMap_residueField (p : Ideal A) [p.IsPrime] :
    Topology.IsEmbedding (comap (algebraMap A p.ResidueField)) := by
  rw [IsScalarTower.algebraMap_eq A (A ⧸ p), comap_comp]
  exact (isEmbedding_comap_quotientMk p).comp
    (localization_comap_isEmbedding (nonZeroDivisors (A ⧸ p)) p.ResidueField)

/-- The range of pullback along `A → κ(𝔭)` in `Spv A` is the support fiber
`{v : Spv A | v.supp = 𝔭}`. -/
theorem range_comap_algebraMap_residueField (p : Ideal A) [p.IsPrime] :
    Set.range (comap (algebraMap A p.ResidueField)) = {v : Spv A | v.supp = p} :=
  Set.ext (mem_range_comap_algebraMap_residueField_iff p)

/-- The canonical lift of `v : Spv A` to a point of `Spv (v.supp.ResidueField)`. -/
noncomputable def toResidueFieldSpv (v : Spv A) : Spv v.supp.ResidueField :=
  ofValuation (residueFieldValuation v)

/-- Definitional unfolding of `toResidueFieldSpv`. -/
theorem toResidueFieldSpv_def (v : Spv A) :
    v.toResidueFieldSpv = ofValuation (residueFieldValuation v) := by rfl

@[simp, grind =]
theorem comap_algebraMap_toResidueFieldSpv (v : Spv A) :
    comap (algebraMap A v.supp.ResidueField) v.toResidueFieldSpv = v :=
  comap_algebraMap_residueField_ofValuation v

/-- Transporting `w.toResidueFieldSpv` along the canonical isomorphism
`v.supp.ResidueField ≃+* w.supp.ResidueField` (for `v.supp = w.supp`) and pulling back along
`A → v.supp.ResidueField` recovers `w`. -/
theorem comap_residueFieldMap_toResidueFieldSpv {v w : Spv A} (h : v.supp = w.supp) :
    comap (algebraMap A v.supp.ResidueField)
      (comap (Ideal.ResidueField.map v.supp w.supp (RingHom.id A) h) w.toResidueFieldSpv) = w := by
  rw [comap_comap, show (Ideal.ResidueField.map v.supp w.supp (RingHom.id A) h).comp
      (algebraMap A v.supp.ResidueField) = algebraMap A w.supp.ResidueField from
    RingHom.ext fun a ↦ Ideal.ResidueField.map_algebraMap v.supp w.supp (RingHom.id A) h a,
    comap_algebraMap_toResidueFieldSpv]

/-- Points `v, w : Spv A` with `v.supp = w.supp` satisfy `v ⤳ w` iff their residue-field lifts
specialize in `Spv (v.supp.ResidueField)`. -/
theorem specializes_iff_toResidueFieldSpv_specializes {v w : Spv A} (h : v.supp = w.supp) :
    v ⤳ w ↔
      v.toResidueFieldSpv ⤳
        comap (Ideal.ResidueField.map v.supp w.supp (RingHom.id A) h) w.toResidueFieldSpv := by
  rw [← (isEmbedding_comap_algebraMap_residueField v.supp).specializes_iff,
    comap_algebraMap_toResidueFieldSpv, comap_residueFieldMap_toResidueFieldSpv h]

/-- Points `v, w : Spv A` with `v.supp = w.supp` satisfy `v ⤳ w` iff the valuation subring of `w`'s
residue-field lift is contained in that of `v`'s residue-field lift. -/
theorem specializes_iff_toValuationSubring_toResidueFieldSpv_le {v w : Spv A}
    (h : v.supp = w.supp) :
    v ⤳ w ↔
      (comap (Ideal.ResidueField.map v.supp w.supp (RingHom.id A) h)
        w.toResidueFieldSpv).toValuationSubring ≤ v.toResidueFieldSpv.toValuationSubring := by
  rw [specializes_iff_toResidueFieldSpv_specializes h, specializes_iff_toValuationSubring_le]

end VerticalAndResidueField

/-! ### Convex-Subgroup Bijection for Field and Vertical Generizations -/

section FieldConvexSubgroups

variable {K : Type*} [Field K]

private noncomputable def unitValHom (w : Spv K) : Kˣ →* (w.valuation.ValueGroup₀)ˣ :=
  Units.map w.valuation.restrict.toMonoidWithZeroHom.toMonoidHom

private theorem coe_unitValHom (w : Spv K) (u : Kˣ) :
    ((unitValHom w u : (w.valuation.ValueGroup₀)ˣ) : w.valuation.ValueGroup₀) =
      w.valuation.restrict (u : K) := rfl

private theorem unitValHom_le_one_iff (w : Spv K) (u : Kˣ) :
    unitValHom w u ≤ 1 ↔ w.valuation (u : K) ≤ 1 := by
  rw [← Units.val_le_val, coe_unitValHom, Units.val_one, Valuation.restrict_le_one_iff]

private theorem unitValHom_surjective (w : Spv K) : Function.Surjective (unitValHom w) := fun γ ↦ by
  obtain ⟨r, s, hr0, hs0, hrs⟩ := w.valuation.exists_div_eq_of_unit γ
  refine ⟨Units.mk0 r (fun h ↦ hr0.ne' (by simp [h])) /
    Units.mk0 s (fun h ↦ hs0.ne' (by simp [h])), Units.ext ?_⟩
  rw [coe_unitValHom, Units.val_div_eq_div_val, Units.val_mk0, Units.val_mk0, map_div₀, hrs]

private theorem mem_toValuationSubring_coarsen_unit_iff (w : Spv K)
    (H : ConvexSubgroup (w.valuation.ValueGroup₀)ˣ) (u : Kˣ) :
    (u : K) ∈ (w.coarsen H).toValuationSubring ↔
      w.valuation (u : K) ≤ 1 ∨ unitValHom w u ∈ H := by
  rw [mem_toValuationSubring_iff, coarsen_def, vle_ofValuation, map_one,
    Valuation.coarsenByUnits_apply, ← coe_unitValHom, coarsenMapOfValueGroup_apply_coe,
    ← WithZero.coe_one, WithZero.coe_le_coe, QuotientGroup.mk'_apply, ← QuotientGroup.mk_one,
    ConvexSubgroup.quotient_le_iff]
  simp only [inv_one, one_mul, ConvexSubgroup.mem_toSubgroup, ← Units.val_le_val, coe_unitValHom,
    Units.val_one, Valuation.restrict_le_one_iff]

private theorem coarsen_specializes_coarsen_iff_field (w : Spv K)
    (H₁ H₂ : ConvexSubgroup (w.valuation.ValueGroup₀)ˣ) :
    w.coarsen H₂ ⤳ w.coarsen H₁ ↔ H₁ ≤ H₂ := by
  rw [specializes_iff_toValuationSubring_le]
  refine ⟨fun h γ hγ ↦ ?_, fun h x hx ↦ ?_⟩
  · have one_lt_mem {δ : (w.valuation.ValueGroup₀)ˣ} (h1δ : 1 < δ) (hδ : δ ∈ H₁) : δ ∈ H₂ := by
      obtain ⟨u, rfl⟩ := unitValHom_surjective w δ
      exact ((mem_toValuationSubring_coarsen_unit_iff w H₂ u).mp
        (h ((mem_toValuationSubring_coarsen_unit_iff w H₁ u).mpr (Or.inr hδ)))).resolve_left
          ((unitValHom_le_one_iff w u).not.mp (not_le.mpr h1δ))
    rcases lt_trichotomy 1 γ with h1γ | rfl | hγ1
    · exact one_lt_mem h1γ hγ
    · exact one_mem H₂
    · exact inv_inv γ ▸ inv_mem (one_lt_mem (one_lt_inv'.mpr hγ1) (inv_mem hγ))
  · rcases eq_or_ne x 0 with rfl | hx0
    · exact zero_mem _
    · exact (mem_toValuationSubring_coarsen_unit_iff w H₂ (Units.mk0 x hx0)).mpr
        (((mem_toValuationSubring_coarsen_unit_iff w H₁ (Units.mk0 x hx0)).mp hx).imp id fun hm ↦
          h hm)

private noncomputable def generizationConvexSubgroupField {v w : Spv K} (h : v ⤳ w) :
    ConvexSubgroup (w.valuation.ValueGroup₀)ˣ where
  toSubgroup := v.toValuationSubring.unitGroup.map (unitValHom w)
  ordConnected' := by
    have hsub := specializes_iff_toValuationSubring_le.mp h
    have quot_mem_v {a b : Kˣ} (hab : unitValHom w a ≤ unitValHom w b) :
        ((a * b⁻¹ : Kˣ) : K) ∈ v.toValuationSubring :=
      hsub <| (mem_toValuationSubring_iff w _).mpr <| (valuation_le_iff w _ 1).mp <| by
        simpa only [map_one, ← unitValHom_le_one_iff, map_mul, map_inv, mul_inv_le_iff_le_mul,
          one_mul] using hab
    constructor
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ z ⟨hz₁, hz₂⟩
    obtain ⟨u, rfl⟩ := unitValHom_surjective w z
    refine ⟨u, ?_, rfl⟩
    change u₁ ∈ v.toValuationSubring.unitGroup at hu₁
    change u₂ ∈ v.toValuationSubring.unitGroup at hu₂
    change u ∈ v.toValuationSubring.unitGroup
    rw [ValuationSubring.mem_unitGroup_iff] at hu₁ hu₂ ⊢
    have hu_mem : (u : K) ∈ v.toValuationSubring := by
      simpa using mul_mem (quot_mem_v hz₂)
        ((v.toValuationSubring.valuation_le_one_iff _).mp hu₂.le)
    have hu₁_inv : ((u₁⁻¹ : Kˣ) : K) ∈ v.toValuationSubring := by
      rw [← v.toValuationSubring.valuation_le_one_iff, Units.val_inv_eq_inv_val, map_inv₀, hu₁,
        inv_one]
    have hle2 := (v.toValuationSubring.valuation_le_one_iff _).mpr
      (by simpa using mul_mem hu₁_inv (quot_mem_v hz₁) : ((u⁻¹ : Kˣ) : K) ∈ v.toValuationSubring)
    rw [Units.val_inv_eq_inv_val, map_inv₀, inv_le_one₀
      (zero_lt_iff.mpr (v.toValuationSubring.valuation.ne_zero_iff.mpr u.ne_zero))] at hle2
    exact le_antisymm ((v.toValuationSubring.valuation_le_one_iff _).mpr hu_mem) hle2

private theorem coarsen_generizationConvexSubgroupField {v w : Spv K} (h : v ⤳ w) :
    w.coarsen (generizationConvexSubgroupField h) = v := by
  have hsub := specializes_iff_toValuationSubring_le.mp h
  apply (equivValuationSubring K).injective
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rcases eq_or_ne x 0 with rfl | hx0
    · exact zero_mem _
    · set u : Kˣ := Units.mk0 x hx0
      rcases (mem_toValuationSubring_coarsen_unit_iff w _ u).mp hx with hle | ⟨u', hu', hu_eq⟩
      · exact hsub ((mem_toValuationSubring_iff w (u : K)).mpr
          ((valuation_le_iff w (u : K) 1).mp (by simpa using hle)))
      · have hquot : ((u * u'⁻¹ : Kˣ) : K) ∈ w.toValuationSubring := by
          rw [mem_toValuationSubring_iff, ← valuation_le_iff, map_one, ← unitValHom_le_one_iff,
            map_mul, map_inv, hu_eq, mul_inv_cancel]
        change u' ∈ v.toValuationSubring.unitGroup at hu'
        simpa [u] using mul_mem (hsub hquot) ((v.toValuationSubring.valuation_le_one_iff _).mp
          ((ValuationSubring.mem_unitGroup_iff v.toValuationSubring u').mp hu').le)
  · rcases eq_or_ne x 0 with rfl | hx0
    · exact zero_mem _
    · set u : Kˣ := Units.mk0 x hx0
      refine (mem_toValuationSubring_coarsen_unit_iff w _ u).mpr ?_
      by_cases hle : w.valuation (u : K) ≤ 1
      · exact Or.inl hle
      · right
        have hinv : ((u⁻¹ : Kˣ) : K) ∈ w.toValuationSubring := by
          rw [mem_toValuationSubring_iff, ← valuation_le_iff, map_one, Units.val_inv_eq_inv_val,
            map_inv₀, inv_le_one₀ (zero_lt_iff.mpr (w.valuation.ne_zero_iff.mpr u.ne_zero))]
          exact le_of_not_ge hle
        refine ⟨u, (ValuationSubring.mem_unitGroup_iff v.toValuationSubring u).mpr ?_, rfl⟩
        have h2 := (v.toValuationSubring.valuation_le_one_iff _).mpr (hsub hinv)
        rw [Units.val_inv_eq_inv_val, map_inv₀, inv_le_one₀
          (zero_lt_iff.mpr (v.toValuationSubring.valuation.ne_zero_iff.mpr u.ne_zero))] at h2
        exact le_antisymm ((v.toValuationSubring.valuation_le_one_iff _).mpr hx) h2

/-- Over a field `K`, convex subgroups of `(w.valuation.ValueGroup₀)ˣ` correspond bijectively to
generizations `{v : Spv K // v ⤳ w}` via vertical coarsening `H ↦ w.coarsen H`. -/
noncomputable def convexSubgroupEquivGenerizations (w : Spv K) :
    ConvexSubgroup (w.valuation.ValueGroup₀)ˣ ≃ {v : Spv K // v ⤳ w} where
  toFun H := ⟨w.coarsen H, coarsen_specializes w H⟩
  invFun v := generizationConvexSubgroupField v.2
  left_inv H := by
    dsimp only
    have heq := coarsen_generizationConvexSubgroupField (coarsen_specializes w H)
    exact le_antisymm
      ((coarsen_specializes_coarsen_iff_field w _ H).mp (specializes_of_eq heq.symm))
      ((coarsen_specializes_coarsen_iff_field w H _).mp (specializes_of_eq heq))
  right_inv v := Subtype.ext (coarsen_generizationConvexSubgroupField v.2)

@[simp, grind =]
theorem coe_convexSubgroupEquivGenerizations_apply (w : Spv K)
    (H : ConvexSubgroup (w.valuation.ValueGroup₀)ˣ) :
    ((convexSubgroupEquivGenerizations w H : {v : Spv K // v ⤳ w}) : Spv K) = w.coarsen H := by
  rfl

@[simp, grind =]
theorem coarsen_convexSubgroupEquivGenerizations_symm (w : Spv K)
    (v : {v : Spv K // v ⤳ w}) :
    w.coarsen ((convexSubgroupEquivGenerizations w).symm v) = v.1 :=
  congrArg Subtype.val ((convexSubgroupEquivGenerizations w).apply_symm_apply v)

/-- `convexSubgroupEquivGenerizations w` reverses specialization order: `H₁ ≤ H₂` holds iff
`w.coarsen H₂ ⤳ w.coarsen H₁`. -/
theorem convexSubgroupEquivGenerizations_le_iff (w : Spv K)
    (H₁ H₂ : ConvexSubgroup (w.valuation.ValueGroup₀)ˣ) :
    H₁ ≤ H₂ ↔
      (convexSubgroupEquivGenerizations w H₂).1 ⤳ (convexSubgroupEquivGenerizations w H₁).1 := by
  rw [coe_convexSubgroupEquivGenerizations_apply, coe_convexSubgroupEquivGenerizations_apply,
    coarsen_specializes_coarsen_iff_field]

/-- Over a field `K`, the generizations in `Spv K` of any point `w` form a chain under
specialization. -/
theorem specializes_or_specializes_of_specializes {v₁ v₂ w : Spv K}
    (hv₁ : v₁ ⤳ w) (hv₂ : v₂ ⤳ w) : v₁ ⤳ v₂ ∨ v₂ ⤳ v₁ := by
  set H₁ := (convexSubgroupEquivGenerizations w).symm ⟨v₁, hv₁⟩
  set H₂ := (convexSubgroupEquivGenerizations w).symm ⟨v₂, hv₂⟩
  have h1 : w.coarsen H₁ = v₁ := coarsen_convexSubgroupEquivGenerizations_symm w ⟨v₁, hv₁⟩
  have h2 : w.coarsen H₂ = v₂ := coarsen_convexSubgroupEquivGenerizations_symm w ⟨v₂, hv₂⟩
  rw [← h1, ← h2]
  exact (ConvexSubgroup.le_total H₁ H₂).imp
    ((coarsen_specializes_coarsen_iff_field w H₁ H₂).mpr)
    ((coarsen_specializes_coarsen_iff_field w H₂ H₁).mpr) |>.symm

end FieldConvexSubgroups

/-! ### Vertical Generization Bijection on `Spv A` for Arbitrary Commutative Rings -/

section RingVerticalCoarsen

variable {A : Type*} [CommRing A]

private noncomputable def convexSubgroupOrderIso {G₁ G₂ : Type*}
    [Group G₁] [PartialOrder G₁] [Group G₂] [PartialOrder G₂]
    (e : G₁ ≃*o G₂) : ConvexSubgroup G₁ ≃o ConvexSubgroup G₂ where
  toFun := ConvexSubgroup.comap e.symm
  invFun := ConvexSubgroup.comap e
  left_inv H := by ext x; simp
  right_inv K := by ext y; simp
  map_rel_iff' {H₁ H₂} := by
    dsimp only [Equiv.coe_fn_mk]
    refine ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
    · simpa using h (by simpa using hx : e x ∈ ConvexSubgroup.comap e.symm H₁)
    · rw [ConvexSubgroup.mem_comap] at hy ⊢; exact h hy

private theorem coarsenByUnits_comap_le_iff {R S : Type*} [Ring R] [Ring S]
    {Γ₁ Γ₂ : Type*} [LinearOrderedCommGroupWithZero Γ₁] [LinearOrderedCommGroupWithZero Γ₂]
    (v : Valuation R Γ₁) (w : Valuation S Γ₂)
    (φ : R →+* S) (e : Γ₁ ≃*o Γ₂) (he : ∀ r : R, e (v r) = w (φ r))
    (H : ConvexSubgroup Γ₁ˣ) (x y : R) :
    w.coarsenByUnits (convexSubgroupOrderIso e.unitsCongr H) (φ x) ≤
      w.coarsenByUnits (convexSubgroupOrderIso e.unitsCongr H) (φ y) ↔
      v.coarsenByUnits H x ≤ v.coarsenByUnits H y := by
  set eu := e.unitsCongr
  set H' := convexSubgroupOrderIso eu H
  rw [Valuation.coarsenByUnits_apply, Valuation.coarsenByUnits_apply,
    Valuation.coarsenByUnits_apply, Valuation.coarsenByUnits_apply, ← he x, ← he y]
  rcases eq_or_ne (v x) 0 with hx0 | hx0
  · rw [hx0, map_zero, map_zero, map_zero]; exact ⟨fun _ ↦ zero_le, fun _ ↦ zero_le⟩
  rcases eq_or_ne (v y) 0 with hy0 | hy0
  · rw [hy0, map_zero, map_zero, map_zero, le_zero_iff, le_zero_iff,
      map_eq_zero (coarsenMapOfValueGroup H'), map_eq_zero (coarsenMapOfValueGroup H),
      map_eq_zero e]
  · set ux := Units.mk0 (v x) hx0
    set uy := Units.mk0 (v y) hy0
    change coarsenMapOfValueGroup H' ((eu ux : Γ₂ˣ) : Γ₂) ≤
        coarsenMapOfValueGroup H' ((eu uy : Γ₂ˣ) : Γ₂) ↔
      coarsenMapOfValueGroup H (ux : Γ₁) ≤ coarsenMapOfValueGroup H (uy : Γ₁)
    rw [coarsenMapOfValueGroup_apply_coe, coarsenMapOfValueGroup_apply_coe,
      coarsenMapOfValueGroup_apply_coe, coarsenMapOfValueGroup_apply_coe,
      WithZero.coe_le_coe, WithZero.coe_le_coe,
      QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
      QuotientGroup.mk'_apply, ConvexSubgroup.quotient_le_iff, ConvexSubgroup.quotient_le_iff]
    have hmem : (eu uy)⁻¹ * eu ux ∈ H'.toSubgroup ↔ uy⁻¹ * ux ∈ H.toSubgroup := by
      change (eu uy)⁻¹ * eu ux ∈ ConvexSubgroup.comap eu.symm H ↔ uy⁻¹ * ux ∈ H
      rw [ConvexSubgroup.mem_comap, ← map_inv, ← map_mul, OrderMonoidIso.symm_apply_apply]
    have hle : (eu uy)⁻¹ * eu ux ≤ 1 ↔ uy⁻¹ * ux ≤ 1 := by
      rw [← map_inv, ← map_mul, ← map_one eu, map_le_map_iff]
    rw [hle, hmem]

private theorem valuation_comap_isEquiv (w : Spv A) :
    (w.toResidueFieldSpv.valuation.comap
      (algebraMap A w.supp.ResidueField)).IsEquiv w.valuation := fun x y ↦ by
  rw [Valuation.comap_apply, Valuation.comap_apply, valuation_le_iff, valuation_le_iff,
    ← comap_vle, comap_algebraMap_toResidueFieldSpv]

private theorem exists_fraction_eq_of_residueField (w : Spv A) (x : w.supp.ResidueField) :
    ∃ a b : A, algebraMap A w.supp.ResidueField b ≠ 0 ∧
      x = algebraMap A w.supp.ResidueField a / algebraMap A w.supp.ResidueField b := by
  obtain ⟨⟨q, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (A ⧸ w.supp)) x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (s : A ⧸ w.supp)
  have hmap (r : A) : algebraMap (A ⧸ w.supp) w.supp.ResidueField (Ideal.Quotient.mk w.supp r) =
      algebraMap A w.supp.ResidueField r :=
    (IsScalarTower.algebraMap_apply A (A ⧸ w.supp) w.supp.ResidueField r).symm
  have hb0 : algebraMap A w.supp.ResidueField b ≠ 0 := by
    rw [← hmap b, hb]; exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.prop
  refine ⟨a, b, hb0, ?_⟩
  change IsLocalization.mk' w.supp.ResidueField (Ideal.Quotient.mk w.supp a) s = _
  rw [eq_div_iff hb0, ← hmap b, ← hmap a, hb, IsLocalization.mk'_spec]

private theorem valueGroup_comap_toResidueFieldSpv_eq (w : Spv A) :
    MonoidWithZeroHom.valueGroup
      (w.toResidueFieldSpv.valuation.comap (algebraMap A w.supp.ResidueField)).toMonoidWithZeroHom =
      MonoidWithZeroHom.valueGroup w.toResidueFieldSpv.valuation.toMonoidWithZeroHom := by
  set φ := algebraMap A w.supp.ResidueField
  set vK := w.toResidueFieldSpv.valuation
  refine le_antisymm (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · rw [MonoidWithZeroHom.mem_valueGroup_iff_of_comm] at hu ⊢
    obtain ⟨a, ha, b, hab⟩ := hu; exact ⟨φ a, ha, φ b, hab⟩
  · rw [MonoidWithZeroHom.mem_valueGroup_iff_of_comm] at hu ⊢
    obtain ⟨x, hx, y, hxy⟩ := hu
    change vK x ≠ 0 at hx; change vK x * u = vK y at hxy
    obtain ⟨ax, bx, hbx0, rfl⟩ := exists_fraction_eq_of_residueField w x
    obtain ⟨ay, by_, hby0, rfl⟩ := exists_fraction_eq_of_residueField w y
    have hbx_ne : vK (φ bx) ≠ 0 := vK.ne_zero_iff.mpr hbx0
    have hby_ne : vK (φ by_) ≠ 0 := vK.ne_zero_iff.mpr hby0
    have hax_ne : vK (φ ax) ≠ 0 := (div_ne_zero_iff.mp (by rwa [map_div₀] at hx)).1
    refine ⟨ax * by_, ?_, ay * bx, ?_⟩
    · change vK (φ (ax * by_)) ≠ 0; rw [map_mul, map_mul]; exact mul_ne_zero hax_ne hby_ne
    · change vK (φ (ax * by_)) * u = vK (φ (ay * bx))
      rw [map_div₀, map_div₀, div_mul_eq_mul_div, div_eq_div_iff hbx_ne hby_ne] at hxy
      rw [map_mul, map_mul, map_mul, map_mul]
      calc vK (φ ax) * vK (φ by_) * ↑u = vK (φ ax) * ↑u * vK (φ by_) := by ac_rfl
        _ = vK (φ ay) * vK (φ bx) := hxy

private noncomputable def subgroupEquivOfEq {G : Type*} [Group G] [PartialOrder G]
    {S₁ S₂ : Subgroup G} (h : S₁ = S₂) : S₁ ≃*o S₂ :=
  { toFun := fun x ↦ ⟨x.1, h ▸ x.2⟩, invFun := fun y ↦ ⟨y.1, h.symm ▸ y.2⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_mul' := fun _ _ ↦ rfl, map_le_map_iff' := Iff.rfl }

private noncomputable def residueFieldValueGroup₀Iso (w : Spv A) :
    w.valuation.ValueGroup₀ ≃*o w.toResidueFieldSpv.valuation.ValueGroup₀ :=
  (valuation_comap_isEquiv w).symm.orderMonoidIso₀.trans
    (OrderMonoidIso.withZero (subgroupEquivOfEq (valueGroup_comap_toResidueFieldSpv_eq w)))

private theorem residueFieldValueGroup₀Iso_restrict (w : Spv A) (a : A) :
    residueFieldValueGroup₀Iso w (w.valuation.restrict a) =
      w.toResidueFieldSpv.valuation.restrict (algebraMap A w.supp.ResidueField a) := by
  change OrderMonoidIso.withZero (subgroupEquivOfEq (valueGroup_comap_toResidueFieldSpv_eq w))
    ((valuation_comap_isEquiv w).symm.orderMonoidIso₀ (w.valuation.restrict a)) = _
  rw [(valuation_comap_isEquiv w).symm.orderMonoidIso₀_spec a]
  apply MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective
  have hemb (x : (w.toResidueFieldSpv.valuation.comap
      (algebraMap A w.supp.ResidueField)).ValueGroup₀) :
      MonoidWithZeroHom.ValueGroup₀.embedding
        (OrderMonoidIso.withZero (subgroupEquivOfEq (valueGroup_comap_toResidueFieldSpv_eq w)) x) =
        MonoidWithZeroHom.ValueGroup₀.embedding x := by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [map_zero, map_zero, map_zero]
    · obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx; rfl
  rw [hemb, Valuation.embedding_restrict, Valuation.embedding_restrict, Valuation.comap_apply]

private theorem comap_coarsenByUnits_isEquiv {R S : Type*} [Ring R] [Ring S]
    {Γ₁ Γ₂ : Type*} [LinearOrderedCommGroupWithZero Γ₁] [LinearOrderedCommGroupWithZero Γ₂]
    (v : Valuation R Γ₁) (w : Valuation S Γ₂)
    (φ : R →+* S) (e : Γ₁ ≃*o Γ₂) (he : ∀ r : R, e (v r) = w (φ r))
    (H : ConvexSubgroup Γ₁ˣ) :
    ((w.coarsenByUnits (convexSubgroupOrderIso e.unitsCongr H)).comap φ).IsEquiv
      (v.coarsenByUnits H) := fun x y ↦ by
  rw [Valuation.comap_apply, Valuation.comap_apply]
  exact coarsenByUnits_comap_le_iff v w φ e he H x y

private noncomputable def residueFieldConvexSubgroupIso (w : Spv A) :
    ConvexSubgroup (w.valuation.ValueGroup₀)ˣ ≃o
      ConvexSubgroup (w.toResidueFieldSpv.valuation.ValueGroup₀)ˣ :=
  convexSubgroupOrderIso (residueFieldValueGroup₀Iso w).unitsCongr

private theorem comap_algebraMap_coarsen_toResidueFieldSpv (w : Spv A)
    (H : ConvexSubgroup (w.valuation.ValueGroup₀)ˣ) :
    comap (algebraMap A w.supp.ResidueField)
      (w.toResidueFieldSpv.coarsen (residueFieldConvexSubgroupIso w H)) = w.coarsen H := by
  rw [coarsen_def w H, coarsen_def w.toResidueFieldSpv _, comap_ofValuation]
  exact ofValuation_eq_of_isEquiv
    (comap_coarsenByUnits_isEquiv w.valuation.restrict w.toResidueFieldSpv.valuation.restrict
      (algebraMap A w.supp.ResidueField) (residueFieldValueGroup₀Iso w)
      (residueFieldValueGroup₀Iso_restrict w) H)

/-- Vertical coarsening reverses specialization order on `Spv A`: `w.coarsen H₂ ⤳ w.coarsen H₁`
holds iff `H₁ ≤ H₂`. -/
@[simp, grind =]
theorem coarsen_specializes_coarsen_iff (w : Spv A)
    (H₁ H₂ : ConvexSubgroup (w.valuation.ValueGroup₀)ˣ) :
    w.coarsen H₂ ⤳ w.coarsen H₁ ↔ H₁ ≤ H₂ := by
  rw [← comap_algebraMap_coarsen_toResidueFieldSpv w H₂,
    ← comap_algebraMap_coarsen_toResidueFieldSpv w H₁,
    (isEmbedding_comap_algebraMap_residueField w.supp).specializes_iff,
    coarsen_specializes_coarsen_iff_field]
  exact map_le_map_iff (residueFieldConvexSubgroupIso w)

/-- Vertical coarsening `H ↦ w.coarsen H` is injective on convex subgroups of
`(w.valuation.ValueGroup₀)ˣ`. -/
theorem coarsen_injective (w : Spv A) : Function.Injective w.coarsen := fun H₁ H₂ h ↦
  le_antisymm ((coarsen_specializes_coarsen_iff w H₁ H₂).mp (specializes_of_eq h.symm))
    ((coarsen_specializes_coarsen_iff w H₂ H₁).mp (specializes_of_eq h))

@[simp, grind =]
theorem coarsen_inj (w : Spv A) {H₁ H₂ : ConvexSubgroup (w.valuation.ValueGroup₀)ˣ} :
    w.coarsen H₁ = w.coarsen H₂ ↔ H₁ = H₂ := (coarsen_injective w).eq_iff

private noncomputable def verticalGenerizationConvexSubgroup {v w : Spv A}
    (h : IsVerticalSpecializes v w) : ConvexSubgroup (w.valuation.ValueGroup₀)ˣ :=
  let vK : Spv w.supp.ResidueField :=
    comap (Ideal.ResidueField.map w.supp v.supp (RingHom.id A) h.2.symm) v.toResidueFieldSpv
  have hvK_spec : vK ⤳ w.toResidueFieldSpv := by
    rw [← (isEmbedding_comap_algebraMap_residueField w.supp).specializes_iff,
      comap_residueFieldMap_toResidueFieldSpv h.2.symm, comap_algebraMap_toResidueFieldSpv]
    exact h.1
  (residueFieldConvexSubgroupIso w).symm
    ((convexSubgroupEquivGenerizations w.toResidueFieldSpv).symm ⟨vK, hvK_spec⟩)

private theorem coarsen_verticalGenerizationConvexSubgroup {v w : Spv A}
    (h : IsVerticalSpecializes v w) :
    w.coarsen (verticalGenerizationConvexSubgroup h) = v := by
  rw [← comap_algebraMap_coarsen_toResidueFieldSpv]
  dsimp only [verticalGenerizationConvexSubgroup]
  rw [OrderIso.apply_symm_apply, coarsen_convexSubgroupEquivGenerizations_symm]
  exact comap_residueFieldMap_toResidueFieldSpv h.2.symm

/-- Every vertical generization `v` of `w` in `Spv A` arises as `w.coarsen H` for a unique convex
subgroup `H` of `(w.valuation.ValueGroup₀)ˣ`. -/
theorem existsUnique_coarsen_eq_of_isVerticalSpecializes {v w : Spv A}
    (h : IsVerticalSpecializes v w) :
    ∃! H : ConvexSubgroup (w.valuation.ValueGroup₀)ˣ, w.coarsen H = v :=
  ⟨verticalGenerizationConvexSubgroup h, coarsen_verticalGenerizationConvexSubgroup h,
    fun _ hH ↦ coarsen_injective w (hH.trans (coarsen_verticalGenerizationConvexSubgroup h).symm)⟩

/-- On any commutative ring `A`, vertical coarsening `H ↦ w.coarsen H` establishes a bijection
between convex subgroups of `(w.valuation.ValueGroup₀)ˣ` and vertical generizations
`{v : Spv A // IsVerticalSpecializes v w}` of `w`. -/
noncomputable def convexSubgroupEquivVerticalGenerizations (w : Spv A) :
    ConvexSubgroup (w.valuation.ValueGroup₀)ˣ ≃ {v : Spv A // IsVerticalSpecializes v w} where
  toFun H := ⟨w.coarsen H, isVerticalSpecializes_coarsen w H⟩
  invFun v := verticalGenerizationConvexSubgroup v.2
  left_inv H := coarsen_injective w
    (coarsen_verticalGenerizationConvexSubgroup (isVerticalSpecializes_coarsen w H))
  right_inv v := Subtype.ext (coarsen_verticalGenerizationConvexSubgroup v.2)

@[simp, grind =]
theorem coe_convexSubgroupEquivVerticalGenerizations_apply (w : Spv A)
    (H : ConvexSubgroup (w.valuation.ValueGroup₀)ˣ) :
    ((convexSubgroupEquivVerticalGenerizations w H :
      {v : Spv A // IsVerticalSpecializes v w}) : Spv A) = w.coarsen H := by rfl

@[simp, grind =]
theorem coarsen_convexSubgroupEquivVerticalGenerizations_symm (w : Spv A)
    (v : {v : Spv A // IsVerticalSpecializes v w}) :
    w.coarsen ((convexSubgroupEquivVerticalGenerizations w).symm v) = v.1 :=
  congrArg Subtype.val ((convexSubgroupEquivVerticalGenerizations w).apply_symm_apply v)

/-- `convexSubgroupEquivVerticalGenerizations w` exchanges convex-subgroup inclusion `H₁ ≤ H₂` with
reverse specialization `w.coarsen H₂ ⤳ w.coarsen H₁`. -/
theorem convexSubgroupEquivVerticalGenerizations_le_iff (w : Spv A)
    (H₁ H₂ : ConvexSubgroup (w.valuation.ValueGroup₀)ˣ) :
    H₁ ≤ H₂ ↔
      (convexSubgroupEquivVerticalGenerizations w H₂).1 ⤳
        (convexSubgroupEquivVerticalGenerizations w H₁).1 := by
  rw [coe_convexSubgroupEquivVerticalGenerizations_apply,
    coe_convexSubgroupEquivVerticalGenerizations_apply, coarsen_specializes_coarsen_iff]

/-- The vertical generizations of any point `w : Spv A` are totally ordered by specialization. -/
theorem specializes_or_specializes_of_isVerticalSpecializes {v₁ v₂ w : Spv A}
    (hv₁ : IsVerticalSpecializes v₁ w) (hv₂ : IsVerticalSpecializes v₂ w) :
    v₁ ⤳ v₂ ∨ v₂ ⤳ v₁ := by
  set H₁ := (convexSubgroupEquivVerticalGenerizations w).symm ⟨v₁, hv₁⟩
  set H₂ := (convexSubgroupEquivVerticalGenerizations w).symm ⟨v₂, hv₂⟩
  have h1 : w.coarsen H₁ = v₁ := coarsen_convexSubgroupEquivVerticalGenerizations_symm w ⟨v₁, hv₁⟩
  have h2 : w.coarsen H₂ = v₂ := coarsen_convexSubgroupEquivVerticalGenerizations_symm w ⟨v₂, hv₂⟩
  rw [← h1, ← h2]
  exact (ConvexSubgroup.le_total H₁ H₂).imp
    ((coarsen_specializes_coarsen_iff w H₁ H₂).mpr)
    ((coarsen_specializes_coarsen_iff w H₂ H₁).mpr) |>.symm

private theorem coarsenByUnits_embedding_surjective (w : Spv A)
    (H : ConvexSubgroup (w.valuation.ValueGroup₀)ˣ) :
    Function.Surjective
      (MonoidWithZeroHom.ValueGroup₀.embedding
        (f := (w.valuation.restrict.coarsenByUnits H).toMonoidWithZeroHom)) := fun z ↦ by
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨0, map_zero _⟩
  · obtain ⟨q, rfl⟩ := WithZero.ne_zero_iff_exists.mp hz
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk'_surjective H.toSubgroup q
    obtain ⟨r, s, _, _, hrs⟩ := w.valuation.exists_div_eq_of_unit γ
    refine ⟨(w.valuation.restrict.coarsenByUnits H).restrict r /
      (w.valuation.restrict.coarsenByUnits H).restrict s, ?_⟩
    rw [map_div₀, Valuation.embedding_restrict, Valuation.embedding_restrict,
      Valuation.coarsenByUnits_apply, Valuation.coarsenByUnits_apply, ← map_div₀, hrs,
      coarsenMapOfValueGroup_apply_coe]

private noncomputable def coarsenValueGroupWithZeroOrderIso (w : Spv A)
    (H : ConvexSubgroup (w.valuation.ValueGroup₀)ˣ) :
    @ValuativeRel.ValueGroupWithZero A _ (w.coarsen H).toValuativeRel ≃*o
      WithZero ((w.valuation.ValueGroup₀)ˣ ⧸ H.toSubgroup) :=
  let _ : ValuativeRel A := (w.coarsen H).toValuativeRel
  let vc := w.valuation.restrict.coarsenByUnits H
  have _ : vc.Compatible := ⟨fun x y ↦ by
    change (w.coarsen H).toValuativeRel.vle x y ↔ vc x ≤ vc y
    rw [coarsen_def, vle_ofValuation]⟩
  (ValuativeRel.ValueGroupWithZero.orderMonoidIso vc).trans
    { MulEquiv.ofBijective _ ⟨MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective,
        coarsenByUnits_embedding_surjective w H⟩ with
      map_le_map_iff' := MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.le_iff_le }

/-- `w.coarsen H` has rank at most one iff `(w.valuation.ValueGroup₀)ˣ ⧸ H.toSubgroup` is
archimedean. -/
theorem isRankLeOne_coarsen_iff (w : Spv A)
    (H : ConvexSubgroup (w.valuation.ValueGroup₀)ˣ) :
    @ValuativeRel.IsRankLeOne A _ (w.coarsen H).toValuativeRel ↔
      MulArchimedean ((w.valuation.ValueGroup₀)ˣ ⧸ H.toSubgroup) := by
  let _ : ValuativeRel A := (w.coarsen H).toValuativeRel
  let vc := w.valuation.restrict.coarsenByUnits H
  have _ : vc.Compatible := ⟨fun x y ↦ by
    change (w.coarsen H).toValuativeRel.vle x y ↔ vc x ≤ vc y
    rw [coarsen_def, vle_ofValuation]⟩
  refine ⟨fun hrank ↦ ⟨fun x {y} hy ↦ ?_⟩, fun harch ↦ ?_⟩
  · rw [ValuativeRel.isRankLeOne_iff_mulArchimedean] at hrank
    let e := coarsenValueGroupWithZeroOrderIso w H
    have hy' : (1 : ValuativeRel.ValueGroupWithZero A) < e.symm (y : WithZero _) := by
      rw [← map_one e.symm, map_lt_map_iff]; exact WithZero.coe_lt_coe.mpr hy
    obtain ⟨n, hn⟩ := MulArchimedean.arch (e.symm (x : WithZero _)) hy'
    rw [← map_le_map_iff e, map_pow, OrderMonoidIso.apply_symm_apply,
      OrderMonoidIso.apply_symm_apply, ← WithZero.coe_pow, WithZero.coe_le_coe] at hn
    exact ⟨n, hn⟩
  · let _ : MulArchimedean ((w.valuation.ValueGroup₀)ˣ ⧸ H.toSubgroup) := harch
    exact ValuativeRel.IsRankLeOne.of_compatible_mulArchimedean vc

/-- `w.coarsen H` is nontrivial iff `(w.valuation.ValueGroup₀)ˣ ⧸ H.toSubgroup` is nontrivial. -/
theorem isNontrivial_coarsen_iff (w : Spv A)
    (H : ConvexSubgroup (w.valuation.ValueGroup₀)ˣ) :
    @ValuativeRel.IsNontrivial A _ (w.coarsen H).toValuativeRel ↔
      Nontrivial ((w.valuation.ValueGroup₀)ˣ ⧸ H.toSubgroup) := by
  let _ : ValuativeRel A := (w.coarsen H).toValuativeRel
  rw [ValuativeRel.isNontrivial_iff_nontrivial_units]
  exact ((Units.mapEquiv (coarsenValueGroupWithZeroOrderIso w H).toMulEquiv).trans
    OrderMonoidIso.unitsWithZero.toMulEquiv).toEquiv.nontrivial_congr

end RingVerticalCoarsen

/-! ### Analytic Generizations and Unique Rank-One Generization in `Spa(A, A⁺)` -/

section TopologicalAnalytic

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

/-- Any generization `v ⤳ w` in `Spv A` of an analytic point `w` of a topological ring `A` is
again an analytic point. -/
theorem IsAnalyticPoint.of_specializes {v w : Spv A} (h : v ⤳ w) (hw : IsAnalyticPoint w) :
    IsAnalyticPoint v :=
  (isAnalyticPoint_def v).mpr fun hv_open ↦
    (isAnalyticPoint_def w).mp hw
      (AddSubgroup.isOpen_mono (H₁ := v.supp.toAddSubgroup) (H₂ := w.supp.toAddSubgroup)
        (supp_le_of_specializes h) hv_open)

end TopologicalAnalytic

section HuberAnalyticGenerizations

open TauCeti.Huber

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]

/-- Over a Huber ring `A`, every continuous generization `v` (`v.IsContinuous`, equivalently
`v ∈ cont A`) of an analytic point `w` has the same prime support (`v.supp = w.supp`). -/
theorem supp_eq_of_specializes_of_isAnalyticPoint {v w : Spv A}
    (hv : v.IsContinuous) (hw : IsAnalyticPoint w) (hvw : v ⤳ w) :
    v.supp = w.supp := by
  refine le_antisymm (supp_le_of_specializes hvw) fun a haw ↦ ?_
  by_contra hav
  obtain ⟨b, hb_nilp, hb_not_w⟩ :=
    (isAnalyticPoint_iff_exists_isTopologicallyNilpotent_notMem_supp w).mp hw
  have hva_pos : 0 < v.valuation a :=
    zero_lt_iff.mpr fun h0 ↦ hav (v.supp_eq_valuation_supp ▸ (v.valuation.mem_supp_iff a).mpr h0)
  obtain ⟨n, hn⟩ := Valuation.cofinalValue_iff.mp
    (((isContinuous_def v).mp hv).cofinalValue_of_isTopologicallyNilpotent hb_nilp)
    (v.valuation.restrict a) ((v.valuation.restrict_pos_iff a).mpr hva_pos)
  rw [← map_pow, Valuation.restrict_lt_iff, valuation_lt_iff] at hn
  have hwb_ne0 : ¬ w.toValuativeRel.vle (b ^ n) 0 := fun hmem ↦
    hb_not_w ((inferInstance : w.supp.IsPrime).mem_of_pow_mem n ((mem_supp_iff w _).mpr hmem))
  have hw_lt := (valuation_lt_iff w (b ^ n) a).mpr (vlt_of_specializes hvw hn (Or.inl hwb_ne0))
  rw [(w.valuation.mem_supp_iff a).mp (w.supp_eq_valuation_supp ▸ haw)] at hw_lt
  exact not_lt_zero hw_lt

/-- Every continuous generization `v ∈ cont A` of an analytic point `w` over a Huber ring `A` is
purely vertical (`IsVerticalSpecializes v w`). -/
theorem isVerticalSpecializes_of_mem_cont_of_isAnalyticPoint {v w : Spv A}
    (hv : v ∈ cont A) (hw : IsAnalyticPoint w) (hvw : v ⤳ w) :
    IsVerticalSpecializes v w :=
  ⟨hvw, supp_eq_of_specializes_of_isAnalyticPoint ((mem_cont_iff v).mp hv) hw hvw⟩

/-- Over a Huber ring `A`, the continuous generizations `v₁, v₂ ∈ cont A` of any analytic point `w`
form a chain under specialization. -/
theorem specializes_or_specializes_of_mem_cont_of_isAnalyticPoint {v₁ v₂ w : Spv A}
    (hv₁ : v₁ ∈ cont A) (hv₂ : v₂ ∈ cont A) (hw : IsAnalyticPoint w)
    (h₁ : v₁ ⤳ w) (h₂ : v₂ ⤳ w) :
    v₁ ⤳ v₂ ∨ v₂ ⤳ v₁ :=
  specializes_or_specializes_of_isVerticalSpecializes
    (isVerticalSpecializes_of_mem_cont_of_isAnalyticPoint hv₁ hw h₁)
    (isVerticalSpecializes_of_mem_cont_of_isAnalyticPoint hv₂ hw h₂)

private theorem le_of_mulArchimedean_quotient_of_ne_top {Γ : Type*}
    [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]
    {H₀ H : ConvexSubgroup Γ} (harch : MulArchimedean (Γ ⧸ H₀.toSubgroup))
    (hH_ne_top : H ≠ ⊤) : H ≤ H₀ := by
  let _ : MulArchimedean (Γ ⧸ H₀.toSubgroup) := harch
  by_contra hnot_le
  have hlt : H₀ < H := lt_of_not_ge hnot_le
  obtain ⟨y, hyH, hyH₀, hy1⟩ :=
    Subgroup.not_le_iff_exists_one_lt.mp (ConvexSubgroup.toSubgroup_lt.mpr hlt).not_ge
  obtain ⟨x, -, hxH, hx1⟩ := Subgroup.not_le_iff_exists_one_lt.mp
    (ConvexSubgroup.toSubgroup_le.not.mpr (top_le_iff.not.mpr hH_ne_top))
  have hqy1 : (1 : Γ ⧸ H₀.toSubgroup) < QuotientGroup.mk y := by
    have hlt_inv :=
      H₀.quotientMk_lt_one_of_notMem (inv_le_one'.mpr hy1.le) (inv_mem_iff.not.mpr hyH₀)
    rwa [QuotientGroup.mk'_apply, QuotientGroup.mk_inv, inv_lt_one'] at hlt_inv
  obtain ⟨n, hn⟩ := MulArchimedean.arch (QuotientGroup.mk x : Γ ⧸ H₀.toSubgroup) hqy1
  rw [← QuotientGroup.mk_pow, ConvexSubgroup.quotient_le_iff] at hn
  refine hxH ?_
  rcases hn with hle | hmem_H₀
  · exact H.mem_of_one_le_le (pow_mem hyH n) hx1.le (by simpa using inv_mul_le_iff_le_mul.mp hle)
  · simpa only [mul_inv_cancel_left] using mul_mem (pow_mem hyH n) (hlt.le hmem_H₀)

private theorem coarsen_max_of_archimedean {w : Spv A} (hw_ana : IsAnalyticPoint w)
    {H₀ : ConvexSubgroup (w.valuation.ValueGroup₀)ˣ}
    (hH₀_arch : MulArchimedean ((w.valuation.ValueGroup₀)ˣ ⧸ H₀.toSubgroup))
    {v : Spv A} (hv_cont : v ∈ cont A) (hvw : v ⤳ w) :
    w.coarsen H₀ ⤳ v := by
  obtain ⟨H, rfl, -⟩ := existsUnique_coarsen_eq_of_isVerticalSpecializes
    (isVerticalSpecializes_of_mem_cont_of_isAnalyticPoint hv_cont hw_ana hvw)
  have hH_ne_top : H ≠ ⊤ := fun htop ↦ by
    rw [htop, coarsen_top, mem_cont_iff, isContinuous_trivialSection_iff,
      suppFun_asIdeal] at hv_cont
    exact (isAnalyticPoint_def w).mp hw_ana hv_cont
  exact (coarsen_specializes_coarsen_iff w H H₀).mpr
    (le_of_mulArchimedean_quotient_of_ne_top hH₀_arch hH_ne_top)

/-- For any subring `Aplus ≤ powerBoundedSubring A` of a Huber ring `A` and any analytic point
`w ∈ spaAnalytic Aplus`, there exists a unique `u : Spv A` such that `u ∈ spa Aplus`, `u` has rank
at most one (`IsRankLeOne`), and `u ⤳ w`. -/
theorem existsUnique_rankLeOne_specializes_of_mem_spaAnalytic
    {Aplus : Subring A} (hAplus : Aplus ≤ powerBoundedSubring A)
    {w : Spv A} (hw : w ∈ spaAnalytic Aplus) :
    ∃! u : Spv A, u ∈ spa Aplus ∧ @ValuativeRel.IsRankLeOne A _ u.toValuativeRel ∧ u ⤳ w := by
  obtain ⟨hw_spa, hw_ana⟩ := (mem_spaAnalytic_iff Aplus w).mp hw
  obtain ⟨H₀, hH₀_nt, hH₀_arch, hu_ana, -⟩ :=
    hw_ana.exists_coarsenByUnits_mem_spaAnalytic Aplus hAplus ((mem_spa_iff Aplus w).mp hw_spa).1
  rw [← coarsen_def] at hu_ana
  refine ⟨w.coarsen H₀, ⟨spaAnalytic_subset_spa Aplus hu_ana,
    (isRankLeOne_coarsen_iff w H₀).mpr hH₀_arch, coarsen_specializes w H₀⟩, ?_⟩
  rintro v ⟨hv_spa, hv_rk, hvw⟩
  have hv_cont : v ∈ cont A := (mem_cont_iff v).mpr ((mem_spa_iff Aplus v).mp hv_spa).1
  have hu_to_v : w.coarsen H₀ ⤳ v := coarsen_max_of_archimedean hw_ana hH₀_arch hv_cont hvw
  obtain ⟨H, rfl, -⟩ := existsUnique_coarsen_eq_of_isVerticalSpecializes
    (isVerticalSpecializes_of_mem_cont_of_isAnalyticPoint hv_cont hw_ana hvw)
  have hH₀_ne_top : H₀ ≠ ⊤ := fun htop ↦
    QuotientGroup.nontrivial_iff.mp hH₀_nt (htop ▸ ConvexSubgroup.top_toSubgroup)
  have hv_to_u : w.coarsen H ⤳ w.coarsen H₀ :=
    (coarsen_specializes_coarsen_iff w H₀ H).mpr
      (le_of_mulArchimedean_quotient_of_ne_top ((isRankLeOne_coarsen_iff w H).mp hv_rk) hH₀_ne_top)
  exact (hv_to_u.antisymm hu_to_v).eq

/-- The unique rank-at-most-one (and rank-one) generization `w̃` in `spaAnalytic Aplus` of an
analytic point `w ∈ spaAnalytic Aplus` over a Huber ring `A` with
`Aplus ≤ powerBoundedSubring A`. -/
noncomputable def rankLeOneGenerization {Aplus : Subring A}
    (hAplus : Aplus ≤ powerBoundedSubring A) {w : Spv A} (hw : w ∈ spaAnalytic Aplus) : Spv A :=
  (existsUnique_rankLeOne_specializes_of_mem_spaAnalytic hAplus hw).choose

private theorem rankLeOneGenerization_spec_aux {Aplus : Subring A}
    (hAplus : Aplus ≤ powerBoundedSubring A) {w : Spv A} (hw : w ∈ spaAnalytic Aplus) :
    rankLeOneGenerization hAplus hw ∈ spa Aplus ∧
      @ValuativeRel.IsRankLeOne A _ (rankLeOneGenerization hAplus hw).toValuativeRel ∧
      rankLeOneGenerization hAplus hw ⤳ w :=
  (existsUnique_rankLeOne_specializes_of_mem_spaAnalytic hAplus hw).choose_spec.1

/-- `rankLeOneGenerization hAplus hw` lies in `spa Aplus`. -/
theorem rankLeOneGenerization_mem_spa {Aplus : Subring A}
    (hAplus : Aplus ≤ powerBoundedSubring A) {w : Spv A} (hw : w ∈ spaAnalytic Aplus) :
    rankLeOneGenerization hAplus hw ∈ spa Aplus :=
  (rankLeOneGenerization_spec_aux hAplus hw).1

/-- `rankLeOneGenerization hAplus hw` has rank at most one (`ValuativeRel.IsRankLeOne`). -/
theorem isRankLeOne_rankLeOneGenerization {Aplus : Subring A}
    (hAplus : Aplus ≤ powerBoundedSubring A) {w : Spv A} (hw : w ∈ spaAnalytic Aplus) :
    @ValuativeRel.IsRankLeOne A _ (rankLeOneGenerization hAplus hw).toValuativeRel :=
  (rankLeOneGenerization_spec_aux hAplus hw).2.1

/-- `rankLeOneGenerization hAplus hw` specializes to `w`. -/
theorem rankLeOneGenerization_specializes {Aplus : Subring A}
    (hAplus : Aplus ≤ powerBoundedSubring A) {w : Spv A} (hw : w ∈ spaAnalytic Aplus) :
    rankLeOneGenerization hAplus hw ⤳ w :=
  (rankLeOneGenerization_spec_aux hAplus hw).2.2

/-- `rankLeOneGenerization hAplus hw` lies in the analytic locus `spaAnalytic Aplus`. -/
theorem rankLeOneGenerization_mem_spaAnalytic {Aplus : Subring A}
    (hAplus : Aplus ≤ powerBoundedSubring A) {w : Spv A} (hw : w ∈ spaAnalytic Aplus) :
    rankLeOneGenerization hAplus hw ∈ spaAnalytic Aplus :=
  (mem_spaAnalytic_iff Aplus _).mpr ⟨rankLeOneGenerization_mem_spa hAplus hw,
    IsAnalyticPoint.of_specializes (rankLeOneGenerization_specializes hAplus hw)
      ((mem_spaAnalytic_iff Aplus w).mp hw).2⟩

/-- `rankLeOneGenerization hAplus hw` has the same prime support ideal as `w`. -/
@[simp, grind =]
theorem supp_rankLeOneGenerization {Aplus : Subring A}
    (hAplus : Aplus ≤ powerBoundedSubring A) {w : Spv A} (hw : w ∈ spaAnalytic Aplus) :
    (rankLeOneGenerization hAplus hw).supp = w.supp :=
  supp_eq_of_specializes_of_isAnalyticPoint
    ((mem_spa_iff Aplus _).mp (rankLeOneGenerization_mem_spa hAplus hw)).1
    ((mem_spaAnalytic_iff Aplus w).mp hw).2
    (rankLeOneGenerization_specializes hAplus hw)

/-- Uniqueness characterization of `rankLeOneGenerization`: any `u ∈ spa Aplus` of rank at most one
specializing to `w` equals `rankLeOneGenerization hAplus hw`. -/
theorem eq_rankLeOneGenerization_of_isRankLeOne {Aplus : Subring A}
    (hAplus : Aplus ≤ powerBoundedSubring A) {w u : Spv A} (hw : w ∈ spaAnalytic Aplus)
    (hu_spa : u ∈ spa Aplus) (hu_rk : @ValuativeRel.IsRankLeOne A _ u.toValuativeRel)
    (huw : u ⤳ w) :
    u = rankLeOneGenerization hAplus hw :=
  (existsUnique_rankLeOne_specializes_of_mem_spaAnalytic hAplus hw).choose_spec.2 u
    ⟨hu_spa, hu_rk, huw⟩

private theorem exists_coarsen_eq_rankLeOneGenerization {Aplus : Subring A}
    (hAplus : Aplus ≤ powerBoundedSubring A) {w : Spv A} (hw : w ∈ spaAnalytic Aplus) :
    ∃ H₀ : ConvexSubgroup (w.valuation.ValueGroup₀)ˣ,
      Nontrivial ((w.valuation.ValueGroup₀)ˣ ⧸ H₀.toSubgroup) ∧
        MulArchimedean ((w.valuation.ValueGroup₀)ˣ ⧸ H₀.toSubgroup) ∧
        w.coarsen H₀ = rankLeOneGenerization hAplus hw := by
  obtain ⟨hw_spa, hw_ana⟩ := (mem_spaAnalytic_iff Aplus w).mp hw
  obtain ⟨H₀, hH₀_nt, hH₀_arch, hu_ana, -⟩ :=
    hw_ana.exists_coarsenByUnits_mem_spaAnalytic Aplus hAplus ((mem_spa_iff Aplus w).mp hw_spa).1
  rw [← coarsen_def] at hu_ana
  exact ⟨H₀, hH₀_nt, hH₀_arch, eq_rankLeOneGenerization_of_isRankLeOne hAplus hw
    (spaAnalytic_subset_spa Aplus hu_ana) ((isRankLeOne_coarsen_iff w H₀).mpr hH₀_arch)
    (coarsen_specializes w H₀)⟩

/-- `rankLeOneGenerization hAplus hw` is nontrivial (`ValuativeRel.IsNontrivial`), hence of rank
exactly one. -/
theorem isNontrivial_rankLeOneGenerization {Aplus : Subring A}
    (hAplus : Aplus ≤ powerBoundedSubring A) {w : Spv A} (hw : w ∈ spaAnalytic Aplus) :
    @ValuativeRel.IsNontrivial A _ (rankLeOneGenerization hAplus hw).toValuativeRel := by
  obtain ⟨H₀, hH₀_nt, -, heq⟩ := exists_coarsen_eq_rankLeOneGenerization hAplus hw
  rwa [← heq, isNontrivial_coarsen_iff]

/-- `rankLeOneGenerization hAplus hw` is the maximal generization of `w` in `cont A` (and hence in
`spa Aplus`): it specializes to every continuous generization `v ∈ cont A` of `w`. -/
theorem rankLeOneGenerization_specializes_of_mem_cont {Aplus : Subring A}
    (hAplus : Aplus ≤ powerBoundedSubring A) {w v : Spv A} (hw : w ∈ spaAnalytic Aplus)
    (hv : v ∈ cont A) (hvw : v ⤳ w) :
    rankLeOneGenerization hAplus hw ⤳ v := by
  obtain ⟨H₀, -, hH₀_arch, heq⟩ := exists_coarsen_eq_rankLeOneGenerization hAplus hw
  rw [← heq]
  exact coarsen_max_of_archimedean ((mem_spaAnalytic_iff Aplus w).mp hw).2 hH₀_arch hv hvw

/-- Every rank-at-most-one point `w ∈ spaAnalytic Aplus` is its own rank-one generization. -/
@[simp, grind =]
theorem rankLeOneGenerization_eq_self_of_isRankLeOne {Aplus : Subring A}
    (hAplus : Aplus ≤ powerBoundedSubring A) {w : Spv A} (hw : w ∈ spaAnalytic Aplus)
    (hw_rk : @ValuativeRel.IsRankLeOne A _ w.toValuativeRel) :
    rankLeOneGenerization hAplus hw = w :=
  (eq_rankLeOneGenerization_of_isRankLeOne hAplus hw (spaAnalytic_subset_spa Aplus hw)
    hw_rk specializes_rfl).symm

/-- Rank-one generization is invariant along specializations in `spaAnalytic Aplus`. -/
theorem rankLeOneGenerization_eq_of_specializes {Aplus : Subring A}
    (hAplus : Aplus ≤ powerBoundedSubring A) {v w : Spv A}
    (hv : v ∈ spaAnalytic Aplus) (hw : w ∈ spaAnalytic Aplus) (hvw : v ⤳ w) :
    rankLeOneGenerization hAplus hv = rankLeOneGenerization hAplus hw :=
  eq_rankLeOneGenerization_of_isRankLeOne hAplus hw
    (rankLeOneGenerization_mem_spa hAplus hv)
    (isRankLeOne_rankLeOneGenerization hAplus hv)
    ((rankLeOneGenerization_specializes hAplus hv).trans hvw)

end HuberAnalyticGenerizations

/-! ### Sharpness and Non-Vacuity Witnesses on `ℤ_[p]` -/

section PadicIntWitnesses

variable (p : ℕ) [Fact p.Prime]

/-- Sharpness witness for `supp_eq_of_specializes_of_isAnalyticPoint`: on the non-Tate Huber ring
`ℤ_[p]` with `A⁺ = ⊤`, the `p`-adic generic point `η ∈ spaAnalytic ⊤` specializes horizontally to
the non-analytic closed trivial valuation `s = trivialSection ⊤ ∈ spa ⊤ \ spaAnalytic ⊤` with
`η.supp = ⊥ ≠ s.supp`, so `¬ IsVerticalSpecializes η s`. -/
theorem padicInt_horizontal_specializes_sharpness :
    let η : Spv ℤ_[p] :=
      ofValuation (_root_.IsDiscreteValuationRing.maximalIdeal ℤ_[p]).intValuation
    let s : Spv ℤ_[p] := trivialSection (⊤ : PrimeSpectrum ℤ_[p])
    η ∈ spaAnalytic (⊤ : Subring ℤ_[p]) ∧
      s ∈ spa (⊤ : Subring ℤ_[p]) \ spaAnalytic (⊤ : Subring ℤ_[p]) ∧
      η ⤳ s ∧ η.supp = ⊥ ∧ s.supp = IsLocalRing.maximalIdeal ℤ_[p] ∧
      η.supp ≠ s.supp ∧ ¬ IsVerticalSpecializes η s := by
  dsimp only
  set η : Spv ℤ_[p] :=
    ofValuation (_root_.IsDiscreteValuationRing.maximalIdeal ℤ_[p]).intValuation
  set s : Spv ℤ_[p] := trivialSection (⊤ : PrimeSpectrum ℤ_[p])
  have hη_ana : η ∈ spaAnalytic (⊤ : Subring ℤ_[p]) := by
    rw [spaAnalytic_padicInt, Set.mem_singleton_iff]
  have hs_spa : s ∈ spa (⊤ : Subring ℤ_[p]) := by rw [spa_padicInt]; exact Or.inr rfl
  have hs_not_ana : s ∉ spaAnalytic (⊤ : Subring ℤ_[p]) := by
    rw [spaAnalytic_padicInt, Set.mem_singleton_iff]
    exact TauCeti.IsDiscreteValuationRing.ofValuation_intValuation_ne_trivialSection_top.symm
  have hη_supp : η.supp = ⊥ := by
    rw [supp_ofValuation, IsDedekindDomain.HeightOneSpectrum.supp_intValuation]
  have hs_supp : s.supp = IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [← suppFun_asIdeal, suppFun_trivialSection]; rfl
  have hsupp_ne : η.supp ≠ s.supp := by
    rw [hη_supp, hs_supp]; exact Ne.symm (_root_.IsDiscreteValuationRing.not_a_field ℤ_[p])
  exact ⟨hη_ana, ⟨hs_spa, hs_not_ana⟩,
    TauCeti.IsDiscreteValuationRing.ofValuation_intValuation_specializes_trivialSection_top,
    hη_supp, hs_supp, hsupp_ne, fun h ↦ hsupp_ne h.2⟩

/-- Positive non-vacuity witness for strict vertical specialization: on `Spv ℤ_[p]`, coarsening the
`p`-adic valuation `η` by `⊤` yields the generic trivial valuation `η.coarsen ⊤ ≠ η` satisfying
`IsVerticalSpecializes (η.coarsen ⊤) η`. -/
theorem exists_padicInt_strict_isVerticalSpecializes :
    ∃ v w : Spv ℤ_[p], IsVerticalSpecializes v w ∧ v ≠ w := by
  set η : Spv ℤ_[p] :=
    ofValuation (_root_.IsDiscreteValuationRing.maximalIdeal ℤ_[p]).intValuation
  refine ⟨η.coarsen ⊤, η, isVerticalSpecializes_coarsen η ⊤, fun heq ↦ ?_⟩
  have hη_supp : η.supp = ⊥ := by
    rw [supp_ofValuation, IsDedekindDomain.HeightOneSpectrum.supp_intValuation]
  have h1p : (η.coarsen ⊤).toValuativeRel.vle 1 (p : ℤ_[p]) := by
    rw [coarsen_top, trivialSection_vle_iff, suppFun_asIdeal, hη_supp, Ideal.mem_bot]
    exact Or.inr (NeZero.ne (p : ℤ_[p]))
  rw [heq, vle_ofValuation, map_one] at h1p
  have hp_mem : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [_root_.PadicInt.maximalIdeal_eq_span_p]; exact Ideal.subset_span rfl
  have hp_dvd : ¬ ((p : ℤ_[p]) ∣ 1) :=
    fun hdvd ↦ (IsLocalRing.mem_maximalIdeal _).mp hp_mem (isUnit_of_dvd_one hdvd)
  exact hp_dvd ((TauCeti.IsDiscreteValuationRing.intValuation_le_intValuation_iff_dvd
    (1 : ℤ_[p]) (p : ℤ_[p])).mp (by simpa only [map_one] using h1p))

end PadicIntWitnesses

end TauCeti.ValuationSpectrum
