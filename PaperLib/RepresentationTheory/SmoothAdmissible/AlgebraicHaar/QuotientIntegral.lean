module

public import PaperLib.RepresentationTheory.SmoothAdmissible.AlgebraicHaar.Frobenius
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Algebraic Quotient Integration in Stages, Exactness, and Hecke-Resolution Isomorphism

This module develops algebraic quotient integration (including integration in stages along nested
closed subgroups), proves that compact smooth induction preserves injective, surjective, and exact
sequences of smooth representations on a locally compact nonarchimedean group, constructs the
canonical `H`-equivariant isomorphism `c-Ind_K^H (C_c^∞(K, A)) ≃ C_c^∞(H, A)`, and provides
domain-authentic positive and negative witnesses on `Equiv.Perm (Fin 3)`.

## Main declarations

* `Representation.algQuotIntegral`, `Representation.algQuotIntegral_apply_section`: canonical
  algebraic quotient integral `c-Ind_K^H (W ⊗ δ_K η|_K) → W ⊗ δ_H η` and its evaluation on
  elementary sections.
* `Representation.algQuotIntegralStage`, `Representation.algQuotIntegral_stages`: integration in
  stages along nested closed subgroups `K₁ ≤ K₂ ≤ H`.
* `Representation.IntertwiningMap.compactSmoothIndMap_injective`,
  `Representation.IntertwiningMap.compactSmoothIndMap_surjective`,
  `Representation.IntertwiningMap.compactSmoothIndMap_exact`: exactness of `compactSmoothInd K`.
* `Representation.rightRegularCc`, `Representation.isSmooth_rightRegularCc`,
  `Representation.compactSmoothIndRightRegularCcEquiv`: right-regular compactly supported locally
  constant function representation `C_c^∞(H, A)` and canonical `H`-equivariant isomorphism
  `c-Ind_K^H (C_c^∞(K, A)) ≃ C_c^∞(H, A)`.
* `permFin3_algebraicHaar_witness_rat`, `not_isProOrderInvertible_permFin3_zmod2`: positive and
  negative witnesses on `Equiv.Perm (Fin 3)` over `ℚ` and `ZMod 2`.
-/

public section

open scoped Pointwise Topology

namespace Representation

open OpenSubgroup

/-! ### Algebraic quotient integration and integration in stages -/

section QuotientIntegral

variable {R A H : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [Group H] [TopologicalSpace H] [NonarchimedeanGroup H]

private theorem unit_inv_mul_val' (u : Rˣ) : ((u⁻¹ : Rˣ) : R) * (u : R) = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

omit [NonarchimedeanGroup H] in
private theorem isSmooth_charTwist_trivial_of_isOpen {G W : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup W] [Module A W] (χ : G →* Rˣ) (hχ : IsOpen (χ.ker : Set G)) :
    (charTwist ((Units.map (algebraMap R A : R →* A)).comp χ) (trivial A G W)).IsSmooth :=
  isSmooth_iff.mpr fun _ ↦ ⟨⟨χ.ker, hχ⟩, fun _ hg ↦ by
    simp only [charTwist_apply_apply, MonoidHom.comp_apply, trivial_apply,
      MonoidHom.mem_ker.mp hg, map_one, Units.val_one, one_smul]⟩

omit [Algebra R A] [NonarchimedeanGroup H] in
private theorem isOpen_ker_mul_char {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {χ₁ χ₂ : G →* Rˣ} (h₁ : IsOpen (χ₁.ker : Set G))
    (h₂ : IsOpen (χ₂.ker : Set G)) : IsOpen ((χ₁ * χ₂).ker : Set G) :=
  (χ₁ * χ₂).ker.isOpen_of_openSubgroup (U := ⟨χ₁.ker, h₁⟩ ⊓ ⟨χ₂.ker, h₂⟩) fun _ ⟨hx₁, hx₂⟩ ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.mul_apply, MonoidHom.mem_ker.mp hx₁,
      MonoidHom.mem_ker.mp hx₂, mul_one]

/-- The canonical algebraic quotient integral
`∫_{K \ H} : c-Ind_K^H (W ⊗ δ_K η|_K) → W ⊗ δ_H η`, constructed via closed-subgroup Frobenius
reciprocity. -/
noncomputable def algQuotIntegral (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    {K : Subgroup H} (hK : IsClosed (K : Set H)) {η : H →* Rˣ} (hη : IsOpen (η.ker : Set H))
    (W : Type*) [AddCommGroup W] [Module A W] :
    IntertwiningMap
      (compactSmoothInd K (charTwist ((Units.map (algebraMap R A : R →* A)).comp
        (algModularChar (U₀.comap K.subtype continuous_subtype_val) (hU₀.comap_closed hK) *
          η.comp K.subtype)) (trivial A K W)))
      (charTwist ((Units.map (algebraMap R A : R →* A)).comp (algModularChar U₀ hU₀ * η))
        (trivial A H W)) :=
  (compactSmoothIndClosedFrobeniusEquivMod U₀ hU₀ hK hη W
    (isSmooth_charTwist_trivial_of_isOpen _ (isOpen_ker_mul_char
      (isOpen_ker_algModularChar _ (hU₀.comap_closed hK))
      (show IsOpen ((η.comp K.subtype).ker : Set K) from hη.preimage continuous_subtype_val)))).symm
    (IntertwiningMap.id _)

/-- Evaluation of `algQuotIntegral` on an elementary section `F_{w, U}`. -/
theorem algQuotIntegral_apply_section (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    {K : Subgroup H} (hK : IsClosed (K : Set H)) {η : H →* Rˣ} (hη : IsOpen (η.ker : Set H))
    (W : Type*) [AddCommGroup W] [Module A W] (w : W) (U : OpenSubgroup H)
    (hU : U.IsProOrderInvertible R) (hUη : ∀ u ∈ U, η u = 1)
    (hw : ∀ k : K, (k : H) ∈ U →
      charTwist ((Units.map (algebraMap R A : R →* A)).comp
        (algModularChar (U₀.comap K.subtype continuous_subtype_val) (hU₀.comap_closed hK) *
          η.comp K.subtype)) (trivial A K W) k w = w) :
    algQuotIntegral U₀ hU₀ hK hη W (compactSmoothIndSection K _ w U hU.isCompact hw) =
      algebraMap R A
        ((algHaarVol U₀ hU₀ U hU.isCompact) *
          (((algHaarVol_isUnit_of_isProOrderInvertible
            (U₀.comap K.subtype continuous_subtype_val) (hU₀.comap_closed hK)
            (U.comap K.subtype continuous_subtype_val) (hU.comap_closed hK)).unit⁻¹ : Rˣ) : R)) •
        w :=
  compactSmoothIndClosedFrobeniusEquivMod_symm_apply_section U₀ hU₀ hK hη W _
    (IntertwiningMap.id _) w U hU hUη hw

omit [CommRing R] [CommRing A] [Algebra R A] [NonarchimedeanGroup H] in
private theorem isCompact_comap_closed {K : Subgroup H} (hK : IsClosed (K : Set H))
    {U : OpenSubgroup H} (hU : IsCompact (U : Set H)) :
    IsCompact ((U.comap K.subtype continuous_subtype_val : OpenSubgroup K) : Set K) := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  have himg :
      Subtype.val '' ((U.comap K.subtype continuous_subtype_val : OpenSubgroup K) : Set K) =
        (K : Set H) ∩ (U : Set H) := by
    ext x; exact ⟨fun ⟨⟨_, h1⟩, h2, h⟩ ↦ h ▸ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨x, h1⟩, h2, rfl⟩⟩
  exact himg ▸ hU.inter_left hK

omit [CommRing A] [Algebra R A] in
private theorem algHaarVol_comap_subgroupOf (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    {K₁ K₂ : Subgroup H} (hK₁ : IsClosed (K₁ : Set H)) (hK₂ : IsClosed (K₂ : Set H))
    (hK₁₂ : K₁ ≤ K₂) (U : OpenSubgroup H) (hU : IsCompact (U : Set H)) :
    algHaarVol ((U₀.comap K₂.subtype continuous_subtype_val).comap (K₁.subgroupOf K₂).subtype
        continuous_subtype_val)
      ((hU₀.comap_closed hK₂).comap_closed (hK₁.preimage continuous_subtype_val))
      ((U.comap K₂.subtype continuous_subtype_val).comap (K₁.subgroupOf K₂).subtype
        continuous_subtype_val)
      (isCompact_comap_closed (hK₁.preimage continuous_subtype_val)
        (isCompact_comap_closed hK₂ hU)) =
    algHaarVol (U₀.comap K₁.subtype continuous_subtype_val) (hU₀.comap_closed hK₁)
      (U.comap K₁.subtype continuous_subtype_val) (isCompact_comap_closed hK₁ hU) := by
  set U₀₁ := U₀.comap K₁.subtype continuous_subtype_val
  set U₁ := U.comap K₁.subtype continuous_subtype_val
  set U₀₁₂ := (U₀.comap K₂.subtype continuous_subtype_val).comap (K₁.subgroupOf K₂).subtype
    continuous_subtype_val
  set U₁₂ := (U.comap K₂.subtype continuous_subtype_val).comap (K₁.subgroupOf K₂).subtype
    continuous_subtype_val
  rw [algHaarVol_def, algHaarVol_def]
  let e₀ : U₀₁₂.toSubgroup ≃* U₀₁.toSubgroup :=
    { toFun := fun x ↦ ⟨⟨x.1.1.1, x.1.2⟩, x.2⟩
      invFun := fun y ↦ ⟨⟨⟨y.1.1, hK₁₂ y.1.2⟩, y.1.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  let eU : U₁₂.toSubgroup ≃* U₁.toSubgroup :=
    { toFun := fun x ↦ ⟨⟨x.1.1.1, x.1.2⟩, x.2⟩
      invFun := fun y ↦ ⟨⟨⟨y.1.1, hK₁₂ y.1.2⟩, y.1.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  have hmap₀ : ((U₀₁₂ ⊓ U₁₂).toSubgroup.subgroupOf U₀₁₂.toSubgroup).map
      (e₀ : U₀₁₂.toSubgroup →* _) =
      (U₀₁ ⊓ U₁).toSubgroup.subgroupOf U₀₁.toSubgroup := by
    ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨e₀.symm y, hy, e₀.apply_symm_apply y⟩⟩
  have hmapU : ((U₀₁₂ ⊓ U₁₂).toSubgroup.subgroupOf U₁₂.toSubgroup).map (eU : U₁₂.toSubgroup →* _) =
      (U₀₁ ⊓ U₁).toSubgroup.subgroupOf U₁.toSubgroup := by
    ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨eU.symm y, hy, eU.apply_symm_apply y⟩⟩
  have hidx₀ : ((U₀₁₂ ⊓ U₁₂).toSubgroup.subgroupOf U₀₁₂.toSubgroup).index =
      ((U₀₁ ⊓ U₁).toSubgroup.subgroupOf U₀₁.toSubgroup).index := by
    rw [← hmap₀, Subgroup.index_map_equiv]
  have hidxU : ((U₀₁₂ ⊓ U₁₂).toSubgroup.subgroupOf U₁₂.toSubgroup).index =
      ((U₀₁ ⊓ U₁).toSubgroup.subgroupOf U₁.toSubgroup).index := by
    rw [← hmapU, Subgroup.index_map_equiv]
  have hunit : ((((hU₀.comap_closed hK₂).comap_closed
      (hK₁.preimage continuous_subtype_val)).isUnit_index (U₀₁₂ ⊓ U₁₂) inf_le_left).unit⁻¹ : Rˣ) =
      (((hU₀.comap_closed hK₁).isUnit_index (U₀₁ ⊓ U₁) inf_le_left).unit⁻¹ : Rˣ) :=
    inv_inj.mpr (Units.ext (by
      rw [(((hU₀.comap_closed hK₂).comap_closed
          (hK₁.preimage continuous_subtype_val)).isUnit_index (U₀₁₂ ⊓ U₁₂) inf_le_left).unit_spec,
        ((hU₀.comap_closed hK₁).isUnit_index (U₀₁ ⊓ U₁) inf_le_left).unit_spec, hidx₀]))
  rw [hidxU, hunit]

omit [CommRing A] [Algebra R A] in
private theorem algModularChar_comap_subgroupOf (U₀ : OpenSubgroup H)
    (hU₀ : U₀.IsProOrderInvertible R) {K₁ K₂ : Subgroup H} (hK₁ : IsClosed (K₁ : Set H))
    (hK₂ : IsClosed (K₂ : Set H)) (hK₁₂ : K₁ ≤ K₂) (x : K₁.subgroupOf K₂) :
    algModularChar ((U₀.comap K₂.subtype continuous_subtype_val).comap (K₁.subgroupOf K₂).subtype
        continuous_subtype_val)
      ((hU₀.comap_closed hK₂).comap_closed (hK₁.preimage continuous_subtype_val)) x =
    algModularChar (U₀.comap K₁.subtype continuous_subtype_val) (hU₀.comap_closed hK₁)
      ⟨x.1.1, x.2⟩ := by
  apply Units.ext; rw [algModularChar_apply, algModularChar_apply]
  have hEq₁ : ((U₀.comap K₂.subtype continuous_subtype_val).comap (K₁.subgroupOf K₂).subtype
      continuous_subtype_val).comap (MulAut.conj x⁻¹ : _ →* _)
      (IsTopologicalGroup.continuous_conj x⁻¹) =
    ((U₀.comap (MulAut.conj (x.1.1)⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj _)).comap
      K₂.subtype continuous_subtype_val).comap (K₁.subgroupOf K₂).subtype
      continuous_subtype_val := by
    ext y; exact (mem_comap_conj_inv _ x y).trans (mem_comap_conj_inv U₀ x.1.1 y.1.1).symm
  have hEq₂ : (U₀.comap K₁.subtype continuous_subtype_val).comap
      (MulAut.conj (⟨x.1.1, x.2⟩ : K₁)⁻¹ : K₁ →* K₁) (IsTopologicalGroup.continuous_conj _) =
    (U₀.comap (MulAut.conj (x.1.1)⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj _)).comap
      K₁.subtype continuous_subtype_val := by
    ext y; exact (mem_comap_conj_inv _ (⟨x.1.1, x.2⟩ : K₁) y).trans
      (mem_comap_conj_inv U₀ x.1.1 y.1).symm
  simpa only [hEq₁, hEq₂] using algHaarVol_comap_subgroupOf U₀ hU₀ hK₁ hK₂ hK₁₂ _
    (hU₀.conj (x.1.1)⁻¹).isCompact

private noncomputable def algQuotIntegralSlice (U₀ : OpenSubgroup H)
    (hU₀ : U₀.IsProOrderInvertible R) {K₁ K₂ : Subgroup H} (hK₁ : IsClosed (K₁ : Set H))
    (hK₂ : IsClosed (K₂ : Set H)) (hK₁₂ : K₁ ≤ K₂) {η : H →* Rˣ}
    (W : Type*) [AddCommGroup W] [Module A W]
    (F : compactSmoothIndSubmodule K₁ (charTwist ((Units.map (algebraMap R A : R →* A)).comp
      (algModularChar (U₀.comap K₁.subtype continuous_subtype_val) (hU₀.comap_closed hK₁) *
        η.comp K₁.subtype)) (trivial A K₁ W))) (h : H) :
    compactSmoothIndSubmodule (K₁.subgroupOf K₂)
      (charTwist ((Units.map (algebraMap R A : R →* A)).comp
        (algModularChar ((U₀.comap K₂.subtype continuous_subtype_val).comap
          (K₁.subgroupOf K₂).subtype continuous_subtype_val)
          ((hU₀.comap_closed hK₂).comap_closed (hK₁.preimage continuous_subtype_val)) *
          (η.comp K₂.subtype).comp (K₁.subgroupOf K₂).subtype))
        (trivial A (K₁.subgroupOf K₂) W)) :=
  ⟨fun k₂ ↦ (F : H → W) ((k₂ : H) * h), by
    obtain ⟨⟨hL, U, hR⟩, C, hC, hsupp⟩ := mem_compactSmoothIndSubmodule_iff.mp F.2
    refine ⟨⟨fun k₁ k₂ ↦ ?_,
      (U.comap (MulAut.conj h⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj h⁻¹)).comap
        K₂.subtype continuous_subtype_val, fun u hu k₂ ↦ ?_⟩,
      Subtype.val ⁻¹' ((fun c ↦ c * h⁻¹) '' C), ?_, fun k₂ hk₂ ↦ ?_⟩
    · change (F : H → W) (((k₁.1 : H) * (k₂ : H)) * h) = _
      rw [mul_assoc, hL ⟨k₁.1.1, k₁.2⟩ ((k₂ : H) * h)]
      simp only [charTwist_apply_apply, MonoidHom.comp_apply, MonoidHom.mul_apply,
        Subgroup.coe_subtype, trivial_apply]
      rw [algModularChar_comap_subgroupOf U₀ hU₀ hK₁ hK₂ hK₁₂ k₁]
    · change (F : H → W) (((k₂ : H) * (u : H)) * h) = (F : H → W) ((k₂ : H) * h)
      rw [show (k₂ : H) * (u : H) * h = ((k₂ : H) * h) * (h⁻¹ * (u : H) * h) by group]
      exact hR _ ((mem_comap_conj_inv U h (u : H)).mp hu) ((k₂ : H) * h)
    · rw [Topology.IsInducing.subtypeVal.isCompact_iff]
      have himg : Subtype.val '' (Subtype.val ⁻¹' ((fun c ↦ c * h⁻¹) '' C) : Set K₂) =
          (K₂ : Set H) ∩ ((fun c ↦ c * h⁻¹) '' C) := by
        ext x; exact ⟨fun ⟨⟨_, h1⟩, h2, h⟩ ↦ h ▸ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨x, h1⟩, h2, rfl⟩⟩
      exact himg ▸ (hC.image (continuous_mul_const h⁻¹)).inter_left hK₂
    · rcases Set.mem_mul.mp (hsupp hk₂) with ⟨k₁, hk₁K₁, c, hcC, heq⟩
      have hcK₂ : c * h⁻¹ ∈ K₂ := by
        have h1 : c * h⁻¹ = k₁⁻¹ * (k₂ : H) := by
          have := congrArg (k₁⁻¹ * · * h⁻¹) heq; simpa [mul_assoc] using this
        rw [h1]; exact K₂.mul_mem (K₂.inv_mem (hK₁₂ hk₁K₁)) k₂.2
      refine Set.mem_mul.mpr ⟨⟨k₁, hK₁₂ hk₁K₁⟩, hk₁K₁, ⟨c * h⁻¹, hcK₂⟩, ⟨c, hcC, rfl⟩,
        Subtype.ext ?_⟩
      have := congrArg (· * h⁻¹) heq; simpa [mul_assoc] using this⟩

/-- Integration in stages map: for nested closed subgroups `K₁ ≤ K₂ ≤ H`, integrating along
`K₁ \ K₂` produces a `compactSmoothIndSubmodule K₂` section. -/
noncomputable def algQuotIntegralStage (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    {K₁ K₂ : Subgroup H} (hK₁ : IsClosed (K₁ : Set H)) (hK₂ : IsClosed (K₂ : Set H))
    (hK₁₂ : K₁ ≤ K₂) {η : H →* Rˣ} (hη : IsOpen (η.ker : Set H))
    (W : Type*) [AddCommGroup W] [Module A W] :
    IntertwiningMap
      (compactSmoothInd K₁ (charTwist ((Units.map (algebraMap R A : R →* A)).comp
        (algModularChar (U₀.comap K₁.subtype continuous_subtype_val) (hU₀.comap_closed hK₁) *
          η.comp K₁.subtype)) (trivial A K₁ W)))
      (compactSmoothInd K₂ (charTwist ((Units.map (algebraMap R A : R →* A)).comp
        (algModularChar (U₀.comap K₂.subtype continuous_subtype_val) (hU₀.comap_closed hK₂) *
          η.comp K₂.subtype)) (trivial A K₂ W))) :=
  let U₀K₂ := U₀.comap K₂.subtype continuous_subtype_val
  let hU₀K₂ := hU₀.comap_closed hK₂
  let hK₁₂_closed : IsClosed ((K₁.subgroupOf K₂ : Subgroup K₂) : Set K₂) :=
    hK₁.preimage continuous_subtype_val
  let hηK₂ : IsOpen ((η.comp K₂.subtype).ker : Set K₂) := hη.preimage continuous_subtype_val
  let I₁₂ := algQuotIntegral (A := A) U₀K₂ hU₀K₂ hK₁₂_closed hηK₂ W
  let slice := algQuotIntegralSlice (A := A) U₀ hU₀ hK₁ hK₂ hK₁₂ (η := η) W
  { toLinearMap :=
      { toFun := fun F ↦ ⟨fun h ↦ I₁₂ (slice F h), by
          obtain ⟨⟨_, U, hR⟩, C, hC, hsupp⟩ := mem_compactSmoothIndSubmodule_iff.mp F.2
          refine ⟨⟨fun k₂₀ h ↦ ?_, U, fun u hu h ↦ ?_⟩, C, hC, fun h hh ↦ ?_⟩
          · have htr : slice F ((k₂₀ : H) * h) =
                compactSmoothInd (K₁.subgroupOf K₂) _ k₂₀ (slice F h) :=
              Subtype.ext (funext fun k₂ ↦ by
                change (F : H → W) ((k₂ : H) * ((k₂₀ : H) * h)) =
                  (F : H → W) (((k₂ : H) * (k₂₀ : H)) * h); rw [mul_assoc])
            change I₁₂ (slice F ((k₂₀ : H) * h)) = _
            rw [htr, IntertwiningMap.isIntertwining _ _ I₁₂]
          · have heq : slice F (h * u) = slice F h := Subtype.ext (funext fun k₂ ↦ by
              change (F : H → W) ((k₂ : H) * (h * u)) = (F : H → W) ((k₂ : H) * h)
              rw [← mul_assoc, hR u hu])
            change I₁₂ (slice F (h * u)) = I₁₂ (slice F h); rw [heq]
          · by_contra hnot; apply hh
            have hzero : slice F h = 0 := Subtype.ext (funext fun k₂ ↦ by
              change (F : H → W) ((k₂ : H) * h) = 0; by_contra hne
              rcases Set.mem_mul.mp (hsupp hne) with ⟨k₁, hk₁, c, hcC, heq⟩
              exact hnot (Set.mem_mul.mpr ⟨(k₂ : H)⁻¹ * k₁,
                K₂.mul_mem (K₂.inv_mem k₂.2) (hK₁₂ hk₁), c, hcC, by
                  have := congrArg ((k₂ : H)⁻¹ * ·) heq; simpa [mul_assoc] using this⟩))
            change I₁₂ (slice F h) = 0; rw [hzero, map_zero]⟩
        map_add' := fun F₁ F₂ ↦ Subtype.ext (funext fun h ↦ by
          have : slice (F₁ + F₂) h = slice F₁ h + slice F₂ h := Subtype.ext (funext fun _ ↦ rfl)
          change I₁₂ (slice (F₁ + F₂) h) = I₁₂ (slice F₁ h) + I₁₂ (slice F₂ h)
          rw [this, map_add])
        map_smul' := fun a F ↦ Subtype.ext (funext fun h ↦ by
          have : slice (a • F) h = a • slice F h := Subtype.ext (funext fun _ ↦ rfl)
          change I₁₂ (slice (a • F) h) = a • I₁₂ (slice F h); rw [this, map_smul]) }
    isIntertwining' := fun x ↦ LinearMap.ext fun F ↦ Subtype.ext (funext fun h ↦ by
      have h1 : slice (compactSmoothInd K₁ _ x F) h = slice F (h * x) :=
        Subtype.ext (funext fun k₂ ↦ by
          change (F : H → W) ((k₂ : H) * h * x) = (F : H → W) ((k₂ : H) * (h * x)); rw [mul_assoc])
      change I₁₂ (slice (compactSmoothInd K₁ _ x F) h) = I₁₂ (slice F (h * x)); rw [h1]) }

/-- Integration in stages for `algQuotIntegral` along nested closed subgroups `K₁ ≤ K₂ ≤ H`:
`∫_{K₂ \ H} (∫_{K₁ \ K₂} F) = ∫_{K₁ \ H} F`. -/
theorem algQuotIntegral_stages (U₀ : OpenSubgroup H) (hU₀ : U₀.IsProOrderInvertible R)
    {K₁ K₂ : Subgroup H} (hK₁ : IsClosed (K₁ : Set H)) (hK₂ : IsClosed (K₂ : Set H))
    (hK₁₂ : K₁ ≤ K₂) {η : H →* Rˣ} (hη : IsOpen (η.ker : Set H))
    (W : Type*) [AddCommGroup W] [Module A W]
    (F : compactSmoothIndSubmodule K₁ (charTwist ((Units.map (algebraMap R A : R →* A)).comp
      (algModularChar (U₀.comap K₁.subtype continuous_subtype_val) (hU₀.comap_closed hK₁) *
        η.comp K₁.subtype)) (trivial A K₁ W))) :
    algQuotIntegral U₀ hU₀ hK₂ hη W (algQuotIntegralStage U₀ hU₀ hK₁ hK₂ hK₁₂ hη W F) =
      algQuotIntegral U₀ hU₀ hK₁ hη W F := by
  have hτ₁ := isSmooth_charTwist_trivial_of_isOpen (R := R) (A := A) (W := W)
    (algModularChar (U₀.comap K₁.subtype continuous_subtype_val) (hU₀.comap_closed hK₁) *
      η.comp K₁.subtype)
    (isOpen_ker_mul_char (isOpen_ker_algModularChar _ (hU₀.comap_closed hK₁))
      (show IsOpen ((η.comp K₁.subtype).ker : Set K₁) from hη.preimage continuous_subtype_val))
  suffices hEq : (algQuotIntegral U₀ hU₀ hK₂ hη W).comp
      (algQuotIntegralStage U₀ hU₀ hK₁ hK₂ hK₁₂ hη W) = algQuotIntegral U₀ hU₀ hK₁ hη W from
    DFunLike.congr_fun hEq F
  apply (compactSmoothIndClosedFrobeniusEquivMod U₀ hU₀ hK₁ hη W hτ₁).injective
  refine IntertwiningMap.ext (LinearMap.ext fun w ↦ ?_)
  set U : OpenSubgroup H := U₀ ⊓ ⟨η.ker, hη⟩
  have hU : U.IsProOrderInvertible R := hU₀.mono inf_le_left
  have hUη : ∀ u ∈ U, η u = 1 := fun _ hu ↦ hu.2
  have hw₁ : ∀ k : K₁, (k : H) ∈ U →
      charTwist ((Units.map (algebraMap R A : R →* A)).comp
        (algModularChar (U₀.comap K₁.subtype continuous_subtype_val) (hU₀.comap_closed hK₁) *
          η.comp K₁.subtype)) (trivial A K₁ W) k w = w := fun k hk ↦ by
    simp only [charTwist_apply_apply, MonoidHom.comp_apply, MonoidHom.mul_apply,
      Subgroup.coe_subtype, trivial_apply,
      algModularChar_apply_of_mem _ (hU₀.comap_closed hK₁) (hU.comap_closed hK₁) hk, hUη _ hk,
      mul_one, map_one, Units.val_one, one_smul]
  have hw₂ : ∀ k : K₂, (k : H) ∈ U →
      charTwist ((Units.map (algebraMap R A : R →* A)).comp
        (algModularChar (U₀.comap K₂.subtype continuous_subtype_val) (hU₀.comap_closed hK₂) *
          η.comp K₂.subtype)) (trivial A K₂ W) k w = w := fun k hk ↦ by
    simp only [charTwist_apply_apply, MonoidHom.comp_apply, MonoidHom.mul_apply,
      Subgroup.coe_subtype, trivial_apply,
      algModularChar_apply_of_mem _ (hU₀.comap_closed hK₂) (hU.comap_closed hK₂) hk, hUη _ hk,
      mul_one, map_one, Units.val_one, one_smul]
  change compactSmoothIndClosedFrobeniusEquivMod U₀ hU₀ hK₁ hη W hτ₁ _ w =
    compactSmoothIndClosedFrobeniusEquivMod U₀ hU₀ hK₁ hη W hτ₁ _ w
  rw [compactSmoothIndClosedFrobeniusEquivMod_apply U₀ hU₀ hK₁ hη W hτ₁ _ w U hU hUη hw₁,
    compactSmoothIndClosedFrobeniusEquivMod_apply U₀ hU₀ hK₁ hη W hτ₁ _ w U hU hUη hw₁]
  congr 1
  rw [IntertwiningMap.comp_apply, algQuotIntegral_apply_section U₀ hU₀ hK₁ hη W w U hU hUη hw₁]
  set U₀K₁ := U₀.comap K₁.subtype continuous_subtype_val
  set U₀K₂ := U₀.comap K₂.subtype continuous_subtype_val
  set UK₁ := U.comap K₁.subtype continuous_subtype_val
  set UK₂ := U.comap K₂.subtype continuous_subtype_val
  let uK₁ : Rˣ :=
    (algHaarVol_isUnit_of_isProOrderInvertible U₀K₁ (hU₀.comap_closed hK₁) UK₁
      (hU.comap_closed hK₁)).unit
  let uK₂ : Rˣ :=
    (algHaarVol_isUnit_of_isProOrderInvertible U₀K₂ (hU₀.comap_closed hK₂) UK₂
      (hU.comap_closed hK₂)).unit
  set c₁₂ : R := (uK₂ : R) * ((uK₁⁻¹ : Rˣ) : R)
  let hK₁₂_closed : IsClosed ((K₁.subgroupOf K₂ : Subgroup K₂) : Set K₂) :=
    hK₁.preimage continuous_subtype_val
  let hηK₂ : IsOpen ((η.comp K₂.subtype).ker : Set K₂) := hη.preimage continuous_subtype_val
  let τ₁₂ := charTwist ((Units.map (algebraMap R A : R →* A)).comp
    (algModularChar (U₀K₂.comap (K₁.subgroupOf K₂).subtype continuous_subtype_val)
      ((hU₀.comap_closed hK₂).comap_closed hK₁₂_closed) *
      (η.comp K₂.subtype).comp (K₁.subgroupOf K₂).subtype)) (trivial A (K₁.subgroupOf K₂) W)
  set F₁ := compactSmoothIndSection K₁ _ w U hU.isCompact hw₁
  have hstage : algQuotIntegralStage U₀ hU₀ hK₁ hK₂ hK₁₂ hη W F₁ =
    compactSmoothIndSection K₂ _ (algebraMap R A c₁₂ • w) U hU.isCompact
      (fun k hk ↦ by rw [map_smul, hw₂ k hk]) := by
    apply Subtype.ext; funext g
    by_cases hmem : g ∈ (K₂ : Set H) * (U : Set H)
    · rcases Set.mem_mul.mp hmem with ⟨k₂, hk₂, u, huU, rfl⟩
      rw [show k₂ * u = ((⟨k₂, hk₂⟩ : K₂) : H) * u from rfl,
        coe_compactSmoothIndSection_apply_mul _ _ _ U hU.isCompact _ ⟨k₂, hk₂⟩ huU]
      have hsec_eq : algQuotIntegralSlice (A := A) U₀ hU₀ hK₁ hK₂ hK₁₂ (η := η) W F₁ (k₂ * u) =
        compactSmoothInd (K₁.subgroupOf K₂) τ₁₂ ⟨k₂, hk₂⟩
          (compactSmoothIndSection (K₁.subgroupOf K₂) τ₁₂ w UK₂ (hU.comap_closed hK₂).isCompact
            (fun k₁ hk₁ ↦ by
              have hk₁' : (⟨k₁.1.1, k₁.2⟩ : K₁) ∈ U.comap K₁.subtype continuous_subtype_val := hk₁
              dsimp only [τ₁₂, U₀K₂]
              simp only [charTwist_apply_apply, MonoidHom.comp_apply, MonoidHom.mul_apply,
                Subgroup.coe_subtype, trivial_apply,
                algModularChar_comap_subgroupOf U₀ hU₀ hK₁ hK₂ hK₁₂ k₁,
                algModularChar_apply_of_mem _ (hU₀.comap_closed hK₁) (hU.comap_closed hK₁) hk₁',
                hUη k₁.1.1 hk₁, mul_one, map_one, Units.val_one, one_smul])) := by
        apply Subtype.ext; funext x; simp only [coe_compactSmoothInd_apply]
        change (compactSmoothIndSection K₁ _ w U hU.isCompact hw₁ : H → W)
          ((x : H) * (k₂ * u)) = _
        by_cases hx : x * ⟨k₂, hk₂⟩ ∈ ((K₁.subgroupOf K₂ : Subgroup K₂) : Set K₂) * (UK₂ : Set K₂)
        · rcases Set.mem_mul.mp hx with ⟨a, haK₁, b, hbU, hab⟩
          have hab' : (a : H) * (b : H) = (x : H) * k₂ := congrArg Subtype.val hab
          have hmul_eq : (x : H) * (k₂ * u) = ((⟨a.1, haK₁⟩ : K₁) : H) * ((b : H) * u) := by
            calc (x : H) * (k₂ * u) = ((x : H) * k₂) * u := (mul_assoc _ _ _).symm
              _ = (a : H) * ((b : H) * u) := by rw [← hab', mul_assoc]
          rw [hmul_eq, coe_compactSmoothIndSection_apply_mul K₁ _ w U hU.isCompact hw₁
              ⟨a.1, haK₁⟩ (u := (b : H) * u) (U.mul_mem hbU huU),
            show x * ⟨k₂, hk₂⟩ = ((⟨a, haK₁⟩ : K₁.subgroupOf K₂) : K₂) * b from hab.symm,
            coe_compactSmoothIndSection_apply_mul (K₁.subgroupOf K₂) τ₁₂ w UK₂
              (hU.comap_closed hK₂).isCompact _ ⟨a, haK₁⟩ hbU]
          dsimp only [τ₁₂, U₀K₂]
          simp only [charTwist_apply_apply, MonoidHom.comp_apply, MonoidHom.mul_apply,
            Subgroup.coe_subtype, trivial_apply,
            algModularChar_comap_subgroupOf U₀ hU₀ hK₁ hK₂ hK₁₂ ⟨a, haK₁⟩]
        · have hx' : (x : H) * (k₂ * u) ∉ (K₁ : Set H) * (U : Set H) := fun h ↦ hx (by
            rcases Set.mem_mul.mp h with ⟨a, haK₁, b, hbU, hab⟩
            have hbK₂ : b * u⁻¹ ∈ K₂ := by
              have h1 : b * u⁻¹ = a⁻¹ * ((x : H) * k₂) := by
                have := congrArg (a⁻¹ * · * u⁻¹) hab; simpa [mul_assoc] using this
              rw [h1]; exact K₂.mul_mem (K₂.inv_mem (hK₁₂ haK₁)) (K₂.mul_mem x.2 hk₂)
            refine Set.mem_mul.mpr ⟨⟨a, hK₁₂ haK₁⟩, haK₁, ⟨b * u⁻¹, hbK₂⟩,
              U.mul_mem hbU (U.inv_mem huU), Subtype.ext ?_⟩
            have := congrArg (· * u⁻¹) hab; simpa [mul_assoc] using this)
          rw [coe_compactSmoothIndSection_apply_of_notMem _ _ _ _ _ _ hx',
            coe_compactSmoothIndSection_apply_of_notMem _ _ _ _ _ _ hx]
      change algQuotIntegral U₀K₂ (hU₀.comap_closed hK₂) hK₁₂_closed hηK₂ W
          (algQuotIntegralSlice (A := A) U₀ hU₀ hK₁ hK₂ hK₁₂ (η := η) W F₁ (k₂ * u)) = _
      rw [hsec_eq, IntertwiningMap.isIntertwining _ _ (algQuotIntegral _ _ _ _ W),
        algQuotIntegral_apply_section U₀K₂ (hU₀.comap_closed hK₂) hK₁₂_closed hηK₂ W w UK₂
          (hU.comap_closed hK₂) (fun x hx ↦ hUη x.1 hx) _]
      congr 1; congr 1
      have hunit_eq :
          (((algHaarVol_isUnit_of_isProOrderInvertible
            (U₀K₂.comap (K₁.subgroupOf K₂).subtype continuous_subtype_val)
            ((hU₀.comap_closed hK₂).comap_closed hK₁₂_closed)
            (UK₂.comap (K₁.subgroupOf K₂).subtype continuous_subtype_val)
            ((hU.comap_closed hK₂).comap_closed hK₁₂_closed)).unit⁻¹ :
            Rˣ) : R) = ((uK₁⁻¹ : Rˣ) : R) :=
        congrArg Units.val (inv_inj.mpr (Units.ext (by
          rw [(algHaarVol_isUnit_of_isProOrderInvertible
            (U₀K₂.comap (K₁.subgroupOf K₂).subtype continuous_subtype_val)
            ((hU₀.comap_closed hK₂).comap_closed hK₁₂_closed)
            (UK₂.comap (K₁.subgroupOf K₂).subtype continuous_subtype_val)
            ((hU.comap_closed hK₂).comap_closed hK₁₂_closed)).unit_spec,
            (algHaarVol_isUnit_of_isProOrderInvertible U₀K₁ (hU₀.comap_closed hK₁) UK₁
              (hU.comap_closed hK₁)).unit_spec]
          exact algHaarVol_comap_subgroupOf U₀ hU₀ hK₁ hK₂ hK₁₂ U hU.isCompact)))
      dsimp only [c₁₂, uK₂]
      rw [(algHaarVol_isUnit_of_isProOrderInvertible U₀K₂ (hU₀.comap_closed hK₂) UK₂
        (hU.comap_closed hK₂)).unit_spec, hunit_eq]
    · rw [coe_compactSmoothIndSection_apply_of_notMem _ _ _ _ _ _ hmem]
      change algQuotIntegral U₀K₂ (hU₀.comap_closed hK₂) hK₁₂_closed hηK₂ W
          (algQuotIntegralSlice (A := A) U₀ hU₀ hK₁ hK₂ hK₁₂ (η := η) W F₁ g) = 0
      have hzero : algQuotIntegralSlice (A := A) U₀ hU₀ hK₁ hK₂ hK₁₂ (η := η) W F₁ g = 0 :=
        Subtype.ext (funext fun x ↦ coe_compactSmoothIndSection_apply_of_notMem K₁ _ w U
          hU.isCompact hw₁ fun hm ↦ hmem (by
            rcases Set.mem_mul.mp hm with ⟨k₁, hk₁, u, huU, heq⟩
            exact Set.mem_mul.mpr ⟨(x : H)⁻¹ * k₁, K₂.mul_mem (K₂.inv_mem x.2) (hK₁₂ hk₁), u, huU,
              by have := congrArg ((x : H)⁻¹ * ·) heq; simpa [mul_assoc] using this⟩))
      rw [hzero, map_zero]
  rw [hstage, algQuotIntegral_apply_section U₀ hU₀ hK₂ hη W _ U hU hUη _, smul_smul, ← map_mul]
  congr 2
  have hc₂ := unit_inv_mul_val' uK₂
  dsimp only [c₁₂, uK₁, uK₂] at hc₂ ⊢
  linear_combination (algHaarVol U₀ hU₀ U hU.isCompact) *
    (((algHaarVol_isUnit_of_isProOrderInvertible U₀K₁ (hU₀.comap_closed hK₁) UK₁
      (hU.comap_closed hK₁)).unit⁻¹ : Rˣ) : R) * hc₂

end QuotientIntegral

/-! ### Exactness of compact smooth induction and right-regular compactly supported functions -/

section Exactness

variable {A H V₁ V₂ V₃ : Type*} [CommRing A] [Group H] [TopologicalSpace H]
  [AddCommGroup V₁] [Module A V₁] [AddCommGroup V₂] [Module A V₂]
  [AddCommGroup V₃] [Module A V₃]

/-- `IntertwiningMap.compactSmoothIndMap` preserves injective `K`-equivariant linear maps. -/
theorem IntertwiningMap.compactSmoothIndMap_injective [IsTopologicalGroup H] {K : Subgroup H}
    {τ₁ : Representation A K V₁} {τ₂ : Representation A K V₂}
    {f : IntertwiningMap τ₁ τ₂} (hf : Function.Injective f) :
    Function.Injective (f.compactSmoothIndMap :
      compactSmoothIndSubmodule K τ₁ → compactSmoothIndSubmodule K τ₂) :=
  fun _ _ h ↦ Subtype.ext (funext fun g ↦ hf (congrArg (fun Ψ : compactSmoothIndSubmodule K τ₂ ↦
    (Ψ : H → V₂) g) h))

/-- `IntertwiningMap.compactSmoothIndMap` preserves surjective `K`-equivariant linear maps between
smooth representations when `H` is locally compact and nonarchimedean. -/
theorem IntertwiningMap.compactSmoothIndMap_surjective [NonarchimedeanGroup H]
    [LocallyCompactSpace H] {K : Subgroup H}
    {τ₁ : Representation A K V₁} {τ₂ : Representation A K V₂} (hτ₁ : τ₁.IsSmooth)
    {g : IntertwiningMap τ₁ τ₂} (hg : Function.Surjective g) :
    Function.Surjective (g.compactSmoothIndMap :
      compactSmoothIndSubmodule K τ₁ → compactSmoothIndSubmodule K τ₂) := by
  have hsec : ∀ (w : V₂) (V : OpenSubgroup H) (hV : IsCompact (V : Set H))
      (hw : ∀ k : K, (k : H) ∈ V → τ₂ k w = w),
      ∃ Φ : compactSmoothIndSubmodule K τ₁,
        g.compactSmoothIndMap Φ = compactSmoothIndSection K τ₂ w V hV hw := by
    intro w V hV hw
    obtain ⟨v, rfl⟩ := hg w
    obtain ⟨WK, hWK⟩ := isSmooth_iff.mp hτ₁ v
    obtain ⟨Ω, hΩ_open, hΩ_eq⟩ := isOpen_induced_iff.mp WK.isOpen
    obtain ⟨W₁, hW₁Ω⟩ := NonarchimedeanGroup.is_nonarchimedean Ω
      (hΩ_open.mem_nhds (show (1 : K) ∈ Subtype.val ⁻¹' Ω from hΩ_eq.symm ▸ WK.one_mem))
    set M : Subgroup V.toSubgroup := ((W₁ ⊓ V).toSubgroup.subgroupOf V.toSubgroup).normalCore
    have hMopen : IsOpen (M : Set V.toSubgroup) :=
      isOpen_normalCore_of_isOpen_subgroup hV _ ((W₁ ⊓ V).isOpen.preimage continuous_subtype_val)
    let N : OpenSubgroup H := ⟨M.map V.toSubgroup.subtype, V.isOpen.isOpenMap_subtype_val _ hMopen⟩
    have hNM : N.toSubgroup.subgroupOf V.toSubgroup = M := by
      ext y; exact ⟨fun ⟨z, hz, hzy⟩ ↦ Subtype.ext hzy ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩
    have hNV : N ≤ V := fun x ⟨y, _, hyx⟩ ↦ hyx ▸ y.2
    have hNW₁ : N ≤ W₁ := fun x ⟨y, hy, hyx⟩ ↦ by
      have hy' : (y : H) ∈ W₁ ⊓ V :=
        Subgroup.normalCore_le ((W₁ ⊓ V).toSubgroup.subgroupOf V.toSubgroup) hy
      exact hyx ▸ hy'.1
    have hNnorm : (N.toSubgroup.subgroupOf V.toSubgroup).Normal :=
      hNM ▸ Subgroup.normalCore_normal _
    have hNcomp : IsCompact (N : Set H) := hV.of_isClosed_subset N.isClosed hNV
    have hvN : ∀ k : K, (k : H) ∈ N → τ₁ k v = v := fun k hk ↦
      hWK k ((SetLike.mem_coe (p := WK)).mp (hΩ_eq ▸ hW₁Ω (hNW₁ hk)))
    let L := K.subgroupOf V.toSubgroup ⊔ N.toSubgroup.subgroupOf V.toSubgroup
    have : Finite (Quotient (QuotientGroup.rightRel L)) := finite_rightRel_sup K hV
    refine ⟨∑ᶠ q : Quotient (QuotientGroup.rightRel L),
      compactSmoothInd K τ₁ ((Quotient.out q : V.toSubgroup) : H)⁻¹
        (compactSmoothIndSection K τ₁ v N hNcomp hvN), ?_⟩
    have hmap : g.compactSmoothIndMap (∑ᶠ q : Quotient (QuotientGroup.rightRel L),
        compactSmoothInd K τ₁ ((Quotient.out q : V.toSubgroup) : H)⁻¹
          (compactSmoothIndSection K τ₁ v N hNcomp hvN)) =
      ∑ᶠ q : Quotient (QuotientGroup.rightRel L),
        g.compactSmoothIndMap (compactSmoothInd K τ₁ ((Quotient.out q : V.toSubgroup) : H)⁻¹
          (compactSmoothIndSection K τ₁ v N hNcomp hvN)) :=
      g.compactSmoothIndMap.toLinearMap.toAddMonoidHom.map_finsum (Set.toFinite _)
    rw [hmap, compactSmoothIndSection_refinement K τ₂ (g v) hV hNV hNnorm hw
      (s := Quotient.out) Quotient.out_eq]
    refine finsum_congr fun q ↦ ?_
    rw [IntertwiningMap.isIntertwining _ _ g.compactSmoothIndMap]
    congr 1; apply Subtype.ext; funext x
    by_cases hx : x ∈ (K : Set H) * (N : Set H)
    · rcases Set.mem_mul.mp hx with ⟨k, hkK, u, huN, rfl⟩
      rw [IntertwiningMap.coe_compactSmoothIndMap_apply,
        show k * u = ((⟨k, hkK⟩ : K) : H) * u from rfl,
        coe_compactSmoothIndSection_apply_mul K τ₁ v N hNcomp hvN ⟨k, hkK⟩ huN,
        coe_compactSmoothIndSection_apply_mul K τ₂ (g v) N hNcomp _ ⟨k, hkK⟩ huN,
        IntertwiningMap.isIntertwining _ _ g]
    · rw [IntertwiningMap.coe_compactSmoothIndMap_apply,
        coe_compactSmoothIndSection_apply_of_notMem _ _ _ _ _ _ hx,
        coe_compactSmoothIndSection_apply_of_notMem _ _ _ _ _ _ hx, map_zero]
  intro Ψ
  obtain ⟨⟨_, U', hRU'⟩, _⟩ := mem_compactSmoothIndSubmodule_iff.mp Ψ.2
  obtain ⟨U, hUc, hUU'⟩ := exists_compact_openSubgroup_subset (U'.isOpen.mem_nhds U'.one_mem)
  have hRU : ∀ u ∈ U, ∀ x : H, (Ψ : H → V₂) (x * u) = (Ψ : H → V₂) x :=
    fun u hu x ↦ hRU' u (hUU' hu) x
  have hfix : ∀ (q : Quotient (doubleCosetSetoid K U)) (k : K),
      (k : H) ∈ U.comap (MulAut.conj (Quotient.out q)⁻¹ : H →* H)
        (IsTopologicalGroup.continuous_conj (Quotient.out q)⁻¹) →
      τ₂ k ((Ψ : H → V₂) (Quotient.out q)) = (Ψ : H → V₂) (Quotient.out q) := fun q k hk ↦ by
    have hu : (Quotient.out q)⁻¹ * (k : H) * (Quotient.out q) ∈ U :=
      (OpenSubgroup.mem_comap_conj_inv U _ _).mp hk
    rw [← compactSmoothIndSubmodule_apply_mul_left Ψ k (Quotient.out q),
      show (k : H) * Quotient.out q = Quotient.out q * ((Quotient.out q)⁻¹ * (k : H) *
        Quotient.out q) by group, hRU _ hu]
  classical
  let liftQ : Quotient (doubleCosetSetoid K U) → compactSmoothIndSubmodule K τ₁ := fun q ↦
    if hq : (Ψ : H → V₂) (Quotient.out q) = 0 then 0
    else (hsec ((Ψ : H → V₂) (Quotient.out q))
      (U.comap (MulAut.conj (Quotient.out q)⁻¹ : H →* H)
        (IsTopologicalGroup.continuous_conj (Quotient.out q)⁻¹))
      (OpenSubgroup.isCompact_comap_conj hUc (Quotient.out q)⁻¹) (hfix q)).choose
  have hsupp_lift : Function.HasFiniteSupport (fun q ↦
      compactSmoothInd K τ₁ (Quotient.out q)⁻¹ (liftQ q)) := by
    refine (finite_image_doubleCoset_support K U Ψ).subset fun q hq ↦
      ⟨Quotient.out q, fun hz ↦ hq ?_, Quotient.out_eq q⟩
    dsimp only [liftQ]; rw [dite_eq_left hz, map_zero]
  refine ⟨∑ᶠ q, compactSmoothInd K τ₁ (Quotient.out q)⁻¹ (liftQ q), ?_⟩
  have hmap : g.compactSmoothIndMap (∑ᶠ q, compactSmoothInd K τ₁ (Quotient.out q)⁻¹ (liftQ q)) =
      ∑ᶠ q, g.compactSmoothIndMap (compactSmoothInd K τ₁ (Quotient.out q)⁻¹ (liftQ q)) :=
    g.compactSmoothIndMap.toLinearMap.toAddMonoidHom.map_finsum hsupp_lift
  rw [hmap,
    compactSmoothInd_eq_finsum_doubleCoset K U hUc Ψ hRU (s := Quotient.out) Quotient.out_eq]
  refine finsum_congr fun q ↦ ?_
  rw [IntertwiningMap.isIntertwining _ _ g.compactSmoothIndMap]
  congr 1
  by_cases hz : (Ψ : H → V₂) (Quotient.out q) = 0
  · dsimp only [liftQ]; rw [dite_eq_left hz, map_zero]
    apply Subtype.ext; funext x; simp only [Submodule.coe_zero, Pi.zero_apply]
    by_cases hm : x ∈ (K : Set H) *
        ((U.comap (MulAut.conj (Quotient.out q)⁻¹ : H →* H)
          (IsTopologicalGroup.continuous_conj (Quotient.out q)⁻¹) : OpenSubgroup H) : Set H)
    · rcases Set.mem_mul.mp hm with ⟨k, hkK, u, hu, rfl⟩
      have hu' : u ∈ U.comap (MulAut.conj (Quotient.out q)⁻¹ : H →* H)
          (IsTopologicalGroup.continuous_conj (Quotient.out q)⁻¹) := hu
      rw [show k * u = ((⟨k, hkK⟩ : K) : H) * u from rfl,
        coe_compactSmoothIndSection_apply_mul _ _ _ _ _ _ _ hu', hz, map_zero]
    · exact (coe_compactSmoothIndSection_apply_of_notMem _ _ _ _ _ _ hm).symm
  · dsimp only [liftQ]; rw [dite_eq_right hz]
    exact (hsec _ _ _ (hfix q)).choose_spec

/-- `IntertwiningMap.compactSmoothIndMap` preserves exactness of smooth `K`-representations on a
locally compact nonarchimedean group (`Algebraic_LIP_arxiv.tex:801`). -/
theorem IntertwiningMap.compactSmoothIndMap_exact [NonarchimedeanGroup H] [LocallyCompactSpace H]
    {K : Subgroup H} {τ₁ : Representation A K V₁} {τ₂ : Representation A K V₂}
    {τ₃ : Representation A K V₃} (hτ₁ : τ₁.IsSmooth)
    {f : IntertwiningMap τ₁ τ₂} {g : IntertwiningMap τ₂ τ₃} (hfg : Function.Exact f g) :
    Function.Exact (f.compactSmoothIndMap :
        compactSmoothIndSubmodule K τ₁ → compactSmoothIndSubmodule K τ₂)
      (g.compactSmoothIndMap :
        compactSmoothIndSubmodule K τ₂ → compactSmoothIndSubmodule K τ₃) := by
  intro Ψ
  refine ⟨fun hΨ ↦ ?_, ?_⟩
  · have hmem : ∀ x : H, (Ψ : H → V₂) x ∈ f.range.toSubmodule := fun x ↦
      (hfg ((Ψ : H → V₂) x)).mp
        (congrArg (fun Ξ : compactSmoothIndSubmodule K τ₃ ↦ (Ξ : H → V₃) x) hΨ)
    let f' : IntertwiningMap τ₁ f.range.toRepresentation :=
      f.codRestrict f.range fun v ↦ ⟨v, rfl⟩
    have hf'_surj : Function.Surjective f' := fun ⟨_, v, hv⟩ ↦
      ⟨v, Subtype.ext ((IntertwiningMap.codRestrict_apply_coe f f.range _ v).trans hv)⟩
    let ι : IntertwiningMap f.range.toRepresentation τ₂ :=
      { toLinearMap := f.range.toSubmodule.subtype
        isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl }
    obtain ⟨⟨hL, U, hR⟩, C, hC, hsupp⟩ := mem_compactSmoothIndSubmodule_iff.mp Ψ.2
    let Ψ' : compactSmoothIndSubmodule K f.range.toRepresentation :=
      ⟨fun x ↦ ⟨(Ψ : H → V₂) x, hmem x⟩, ⟨fun k x ↦ Subtype.ext (hL k x), U,
        fun u hu x ↦ Subtype.ext (hR u hu x)⟩, C, hC,
        fun x hx ↦ hsupp fun hz ↦ hx (Subtype.ext hz)⟩
    obtain ⟨Φ, hΦ⟩ := IntertwiningMap.compactSmoothIndMap_surjective (K := K) hτ₁ hf'_surj Ψ'
    refine ⟨Φ, ?_⟩
    have hcomp : ι.comp f' = f := IntertwiningMap.ext (LinearMap.ext fun v ↦
      IntertwiningMap.codRestrict_apply_coe f f.range _ v)
    rw [← hcomp, IntertwiningMap.compactSmoothIndMap_comp, IntertwiningMap.comp_apply, hΦ]
    rfl
  · rintro ⟨Φ, rfl⟩
    exact Subtype.ext (funext fun x ↦ hfg.apply_apply_eq_zero ((Φ : H → V₁) x))

end Exactness

section RightRegularCc

/-- The right-regular representation `C_c^∞(H, A)` of compactly supported locally constant
`A`-valued functions on `H`, realized canonically as `compactSmoothInd ⊥ (trivial A ⊥ A)`. -/
@[expose] def rightRegularCc (H : Type*) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (A : Type*) [CommRing A] :
    Representation A H
      (compactSmoothIndSubmodule (⊥ : Subgroup H) (trivial A (⊥ : Subgroup H) A)) :=
  compactSmoothInd (⊥ : Subgroup H) (trivial A (⊥ : Subgroup H) A)

/-- Unfolding definition of `Representation.rightRegularCc`. -/
theorem rightRegularCc_def (H : Type*) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (A : Type*) [CommRing A] :
    rightRegularCc H A = compactSmoothInd (⊥ : Subgroup H) (trivial A (⊥ : Subgroup H) A) := rfl

/-- `rightRegularCc H A` is a smooth `H`-representation. -/
theorem isSmooth_rightRegularCc (H : Type*) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (A : Type*) [CommRing A] : (rightRegularCc H A).IsSmooth :=
  isSmooth_compactSmoothInd _ _

section RightRegularCcEquiv

variable {A H : Type*} [CommRing A] [Group H] [TopologicalSpace H] [NonarchimedeanGroup H]
  [LocallyCompactSpace H]

private noncomputable def rightRegularCcFwd {K : Subgroup H}
    (F : compactSmoothIndSubmodule K (rightRegularCc K A)) :
    compactSmoothIndSubmodule (⊥ : Subgroup H) (trivial A (⊥ : Subgroup H) A) :=
  let CcK := compactSmoothIndSubmodule (⊥ : Subgroup K) (trivial A (⊥ : Subgroup K) A)
  ⟨fun h ↦ ((F : H → CcK) h : K → A) 1, by
    obtain ⟨⟨hL, U', hR'⟩, C, hC, hsupp⟩ := mem_compactSmoothIndSubmodule_iff.mp F.2
    obtain ⟨U, hUc, hUU'⟩ := exists_compact_openSubgroup_subset (U'.isOpen.mem_nhds U'.one_mem)
    have hR : ∀ u ∈ U, ∀ h : H, (F : H → CcK) (h * u) = (F : H → CcK) h :=
      fun u hu h ↦ hR' u (hUU' hu) h
    obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun c : H ↦ (fun u : H ↦ c * u) '' (U : Set H))
      (fun c ↦ isOpenMap_mul_left c (U : Set H) U.isOpen)
      (fun c _ ↦ Set.mem_iUnion.mpr ⟨c, 1, U.one_mem, mul_one c⟩)
    let D : H → Set K := fun c ↦
      Classical.choose (mem_compactSmoothIndSubmodule_iff.mp ((F : H → CcK) c).2).2
    have hDc : ∀ c, IsCompact (D c) := fun c ↦
      (Classical.choose_spec (mem_compactSmoothIndSubmodule_iff.mp ((F : H → CcK) c).2).2).1
    have hDsupp : ∀ c, Function.support (((F : H → CcK) c : K → A)) ⊆
        ((⊥ : Subgroup K) : Set K) * D c := fun c ↦
      (Classical.choose_spec (mem_compactSmoothIndSubmodule_iff.mp ((F : H → CcK) c).2).2).2
    let E : Set H := ⋃ c ∈ s, ((Subtype.val '' D c) * ({c} : Set H)) * (U : Set H)
    have hEc : IsCompact E := s.isCompact_biUnion fun c _ ↦
      (((hDc c).image continuous_subtype_val).mul (isCompact_singleton (x := c))).mul hUc
    refine ⟨⟨fun b h ↦ ?_, U, fun u hu h ↦ by simp only [hR u hu h]⟩, E, hEc, fun h hh ↦ ?_⟩
    · have hb : (b : H) = 1 := Subgroup.mem_bot.mp b.2
      simp only [hb, one_mul, trivial_apply]
    · have hh' : ((F : H → CcK) h : K → A) 1 ≠ 0 := hh
      have hFh : (F : H → CcK) h ≠ 0 := fun hz ↦ hh' (by rw [hz]; rfl)
      rcases Set.mem_mul.mp (hsupp hFh) with ⟨k, hkK, c, hcC, rfl⟩
      rcases Set.mem_iUnion₂.mp (hs hcC) with ⟨b, hbs, u, huU, rfl⟩
      have hval : ((F : H → CcK) (k * (b * u)) : K → A) 1 =
          ((F : H → CcK) b : K → A) ⟨k, hkK⟩ := by
        rw [show k * (b * u) = (((⟨k, hkK⟩ : K) : H) * b) * u by group, hR u huU, hL ⟨k, hkK⟩ b]
        change (compactSmoothInd (⊥ : Subgroup K) (trivial A (⊥ : Subgroup K) A) ⟨k, hkK⟩
          ((F : H → CcK) b) : K → A) 1 = _
        rw [coe_compactSmoothInd_apply, one_mul]
      have hk_supp : (⟨k, hkK⟩ : K) ∈ Function.support (((F : H → CcK) b : K → A)) := by
        change ((F : H → CcK) b : K → A) ⟨k, hkK⟩ ≠ 0
        rw [← hval]; exact hh'
      have hkD : (⟨k, hkK⟩ : K) ∈ D b := by
        rcases Set.mem_mul.mp (hDsupp b hk_supp) with ⟨z, hz, d, hd, hzd⟩
        have hz1 : z = 1 := Subgroup.mem_bot.mp hz
        rw [hz1, one_mul] at hzd; exact hzd.symm ▸ hd
      refine Set.mem_mul.mpr ⟨1, Subgroup.mem_bot.mpr rfl, k * (b * u), ?_, one_mul _⟩
      exact Set.mem_iUnion₂.mpr ⟨b, hbs, Set.mem_mul.mpr ⟨k * b,
        Set.mem_mul.mpr ⟨k, ⟨⟨k, hkK⟩, hkD, rfl⟩, b, rfl, rfl⟩, u, huU, mul_assoc k b u⟩⟩⟩

omit [LocallyCompactSpace H] in
private def rightRegularCcBwd {K : Subgroup H} (hK : IsClosed (K : Set H))
    (φ : compactSmoothIndSubmodule (⊥ : Subgroup H) (trivial A (⊥ : Subgroup H) A)) :
    compactSmoothIndSubmodule K (rightRegularCc K A) :=
  ⟨fun h ↦ ⟨fun k ↦ (φ : H → A) ((k : H) * h), by
    obtain ⟨⟨_, U, hR⟩, C, hC, hsupp⟩ := mem_compactSmoothIndSubmodule_iff.mp φ.2
    refine ⟨⟨fun b k ↦ ?_,
      (U.comap (MulAut.conj h⁻¹ : H →* H) (IsTopologicalGroup.continuous_conj h⁻¹)).comap
        K.subtype continuous_subtype_val, fun u hu k ↦ ?_⟩,
      Subtype.val ⁻¹' ((fun c ↦ c * h⁻¹) '' C), ?_, fun k hk ↦ ?_⟩
    · have hb : (b : K) = 1 := Subgroup.mem_bot.mp b.2
      simp only [hb, one_mul, trivial_apply]
    · change (φ : H → A) (((k : H) * (u : H)) * h) = (φ : H → A) ((k : H) * h)
      rw [show ((k : H) * (u : H)) * h = ((k : H) * h) * (h⁻¹ * (u : H) * h) by group]
      exact hR _ ((OpenSubgroup.mem_comap_conj_inv U h (u : H)).mp hu) _
    · rw [Topology.IsInducing.subtypeVal.isCompact_iff]
      have himg : Subtype.val '' (Subtype.val ⁻¹' ((fun c ↦ c * h⁻¹) '' C) : Set K) =
          (K : Set H) ∩ ((fun c ↦ c * h⁻¹) '' C) := by
        ext x; exact ⟨fun ⟨⟨_, h1⟩, h2, h⟩ ↦ h ▸ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨x, h1⟩, h2, rfl⟩⟩
      exact himg ▸ (hC.image (continuous_mul_const h⁻¹)).inter_left hK
    · rcases Set.mem_mul.mp (hsupp hk) with ⟨b, hb, c, hcC, heq⟩
      have hb1 : b = 1 := Subgroup.mem_bot.mp hb
      rw [hb1, one_mul] at heq
      have hcK : c * h⁻¹ ∈ K := by
        have : c * h⁻¹ = (k : H) := by rw [heq, mul_inv_cancel_right]
        exact this ▸ k.2
      exact Set.mem_mul.mpr ⟨1, Subgroup.mem_bot.mpr rfl, ⟨c * h⁻¹, hcK⟩, ⟨c, hcC, rfl⟩,
        Subtype.ext (by simp [heq])⟩⟩, by
    obtain ⟨⟨_, U, hR⟩, C, hC, hsupp⟩ := mem_compactSmoothIndSubmodule_iff.mp φ.2
    refine ⟨⟨fun k₀ h ↦ Subtype.ext (funext fun k ↦ ?_), U,
      fun u hu h ↦ Subtype.ext (funext fun k ↦ ?_)⟩, C, hC, fun h hh ↦ ?_⟩
    · change (φ : H → A) ((k : H) * ((k₀ : H) * h)) = (φ : H → A) (((k : H) * (k₀ : H)) * h)
      rw [mul_assoc]
    · change (φ : H → A) ((k : H) * (h * u)) = (φ : H → A) ((k : H) * h)
      rw [← mul_assoc, hR u hu]
    · by_contra hnot; apply hh; apply Subtype.ext; funext k
      change (φ : H → A) ((k : H) * h) = 0; by_contra hne
      rcases Set.mem_mul.mp (hsupp hne) with ⟨b, hb, c, hcC, heq⟩
      have hb1 : b = 1 := Subgroup.mem_bot.mp hb
      rw [hb1, one_mul] at heq
      exact hnot (Set.mem_mul.mpr ⟨(k : H)⁻¹, K.inv_mem k.2, c, hcC, by
        have := congrArg ((k : H)⁻¹ * ·) heq; simpa [mul_assoc] using this⟩)⟩

/-- Canonical `H`-equivariant isomorphism `c-Ind_K^H (C_c^∞(K, A)) ≃ C_c^∞(H, A)` for any closed
subgroup `K ≤ H` of a locally compact nonarchimedean group `H`, sending `F` to `h ↦ F(h)(1)` with
inverse `φ ↦ (h ↦ (k ↦ φ(k * h)))`. -/
noncomputable def compactSmoothIndRightRegularCcEquiv {K : Subgroup H} (hK : IsClosed (K : Set H)) :
    (compactSmoothInd K (rightRegularCc K A)).Equiv (rightRegularCc H A) :=
  let CcK := compactSmoothIndSubmodule (⊥ : Subgroup K) (trivial A (⊥ : Subgroup K) A)
  Equiv.mk
    { toFun := rightRegularCcFwd
      map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      invFun := rightRegularCcBwd hK
      left_inv := fun F ↦ Subtype.ext (funext fun h ↦ Subtype.ext (funext fun k ↦ by
        change ((F : H → CcK) ((k : H) * h) : K → A) 1 = ((F : H → CcK) h : K → A) k
        rw [compactSmoothIndSubmodule_apply_mul_left F k h]
        change (compactSmoothInd (⊥ : Subgroup K) (trivial A (⊥ : Subgroup K) A) k
          ((F : H → CcK) h) : K → A) 1 = _
        rw [coe_compactSmoothInd_apply, one_mul]))
      right_inv := fun φ ↦ Subtype.ext (funext fun h ↦ by
        have h1 : (rightRegularCcFwd (rightRegularCcBwd hK φ) : H → A) h =
            (φ : H → A) (((1 : K) : H) * h) := rfl
        rw [h1, Subgroup.coe_one, one_mul]) }
    (fun _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (funext fun _ ↦ rfl))

/-- Forward evaluation of `compactSmoothIndRightRegularCcEquiv` at `h : H`. -/
@[simp, grind =]
theorem coe_compactSmoothIndRightRegularCcEquiv_apply {K : Subgroup H} (hK : IsClosed (K : Set H))
    (F : compactSmoothIndSubmodule K (rightRegularCc K A)) (h : H) :
    (compactSmoothIndRightRegularCcEquiv (A := A) hK F : H → A) h =
      ((F : H → compactSmoothIndSubmodule (⊥ : Subgroup K) (trivial A (⊥ : Subgroup K) A)) h :
        K → A) 1 := by
  change (rightRegularCcFwd F : H → A) h = _
  rfl

/-- Inverse evaluation of `compactSmoothIndRightRegularCcEquiv` at `h : H` and `k : K`. -/
@[simp, grind =]
theorem coe_compactSmoothIndRightRegularCcEquiv_symm_apply {K : Subgroup H}
    (hK : IsClosed (K : Set H))
    (φ : compactSmoothIndSubmodule (⊥ : Subgroup H) (trivial A (⊥ : Subgroup H) A))
    (h : H) (k : K) :
    ((((compactSmoothIndRightRegularCcEquiv (A := A) hK).symm φ :
      compactSmoothIndSubmodule K (rightRegularCc K A)) :
        H → compactSmoothIndSubmodule (⊥ : Subgroup K) (trivial A (⊥ : Subgroup K) A)) h :
        K → A) k =
      (φ : H → A) ((k : H) * h) := by
  change (((rightRegularCcBwd hK φ : compactSmoothIndSubmodule K (rightRegularCc K A)) :
    H → compactSmoothIndSubmodule (⊥ : Subgroup K) (trivial A (⊥ : Subgroup K) A)) h : K → A) k = _
  rfl

end RightRegularCcEquiv

end RightRegularCc

end Representation

/-! ### Domain-authentic non-vacuity witnesses on `Equiv.Perm (Fin 3)` -/

section PermFin3Witnesses

/-- Positive witness on `S₃ = Equiv.Perm (Fin 3)` (equipped with the discrete topology) over `ℚ`:
`(⊤ : OpenSubgroup S₃)` has `ℚ`-invertible pro-order, `vol(⊥) = 1 / 6`, `S₃` is algebraically
unimodular, and closed-subgroup Frobenius reciprocity on `A₃ ≤ S₃` (`sign.ker`) produces a nonzero
intertwiner. -/
theorem permFin3_algebraicHaar_witness_rat :
    let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    have : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
    have : IsTopologicalGroup (Equiv.Perm (Fin 3)) := ⟨⟩
    have : NonarchimedeanGroup (Equiv.Perm (Fin 3)) :=
      { is_nonarchimedean := fun _ hU ↦ ⟨⟨⊥, isOpen_discrete _⟩,
          fun _ hx ↦ (Subgroup.mem_bot.mp hx) ▸ mem_of_mem_nhds hU⟩ }
    ∃ hU₀ : (⊤ : OpenSubgroup (Equiv.Perm (Fin 3))).IsProOrderInvertible ℚ,
      OpenSubgroup.algHaarVol ⊤ hU₀ ⟨⊥, isOpen_discrete _⟩ (Set.toFinite _).isCompact =
          (1 / 6 : ℚ) ∧
      OpenSubgroup.IsAlgUnimodular ⊤ hU₀ ∧
      ∃ Λ : Representation.IntertwiningMap
        (Representation.compactSmoothInd Equiv.Perm.sign.ker
          (Representation.trivial ℚ Equiv.Perm.sign.ker ℚ))
        (Representation.charTwist
          ((Units.map (algebraMap ℚ ℚ : ℚ →* ℚ)).comp (1 : Equiv.Perm (Fin 3) →* ℚˣ))
          (Representation.trivial ℚ (Equiv.Perm (Fin 3)) ℚ)), Λ ≠ 0 := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  have : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  have : IsTopologicalGroup (Equiv.Perm (Fin 3)) := ⟨⟩
  have : NonarchimedeanGroup (Equiv.Perm (Fin 3)) :=
    { is_nonarchimedean := fun _ hU ↦ ⟨⟨⊥, isOpen_discrete _⟩,
        fun _ hx ↦ (Subgroup.mem_bot.mp hx) ▸ mem_of_mem_nhds hU⟩ }
  have hU₀ : (⊤ : OpenSubgroup (Equiv.Perm (Fin 3))).IsProOrderInvertible ℚ :=
    OpenSubgroup.isProOrderInvertible_of_charZero ℚ ⊤ (Set.toFinite _).isCompact
  refine ⟨hU₀, ?_, ?_⟩
  · set Ubot : OpenSubgroup (Equiv.Perm (Fin 3)) := ⟨⊥, isOpen_discrete _⟩
    have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
    have hidx :
        (Ubot.toSubgroup.subgroupOf (⊤ : OpenSubgroup (Equiv.Perm (Fin 3))).toSubgroup).index =
          6 := by simpa [Ubot, Subgroup.index_bot] using hcard
    have hmul := OpenSubgroup.algHaarVol_eq_index_mul ⊤ hU₀ hU₀.isCompact
      (Set.toFinite (Ubot : Set (Equiv.Perm (Fin 3)))).isCompact (le_top : Ubot ≤ ⊤)
    rw [OpenSubgroup.algHaarVol_self, hidx, Nat.cast_ofNat] at hmul
    exact mul_left_cancel₀ (by norm_num : (6 : ℚ) ≠ 0) (by linarith)
  · have hunim : OpenSubgroup.IsAlgUnimodular ⊤ hU₀ :=
      OpenSubgroup.isAlgUnimodular_of_discreteTopology ⊤ hU₀
    set K : Subgroup (Equiv.Perm (Fin 3)) := Equiv.Perm.sign.ker
    have hK : IsClosed (K : Set (Equiv.Perm (Fin 3))) := isClosed_discrete _
    set U₀K : OpenSubgroup K :=
      (⊤ : OpenSubgroup (Equiv.Perm (Fin 3))).comap K.subtype continuous_subtype_val
    have hunimK : OpenSubgroup.algModularChar U₀K (hU₀.comap_closed hK) = 1 :=
      (OpenSubgroup.isAlgUnimodular_iff _ _).mp
        (OpenSubgroup.isAlgUnimodular_of_discreteTopology U₀K (hU₀.comap_closed hK))
    let ℓ : Representation.IntertwiningMap (Representation.trivial ℚ K ℚ)
        (Representation.charTwist
          ((Units.map (algebraMap ℚ ℚ : ℚ →* ℚ)).comp
            (OpenSubgroup.algModularChar U₀K (hU₀.comap_closed hK) *
              (1 : Equiv.Perm (Fin 3) →* ℚˣ).comp K.subtype))
          (Representation.trivial ℚ K ℚ)) :=
      { toLinearMap := LinearMap.id
        isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ by
          rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
            Representation.charTwist_apply_apply, MonoidHom.comp_apply, MonoidHom.mul_apply,
            hunimK, MonoidHom.one_apply, MonoidHom.comp_apply, MonoidHom.one_apply, mul_one,
            map_one, Units.val_one, one_smul]; rfl }
    have hℓ_ne : ℓ ≠ 0 := fun h ↦ one_ne_zero (congrArg (fun f ↦ f (1 : ℚ)) h)
    refine ⟨hunim, (Representation.compactSmoothIndClosedFrobeniusEquiv ⊤ hU₀ hunim hK
      (isOpen_discrete _) ℚ Representation.isSmooth_trivial).symm ℓ, fun h0 ↦ hℓ_ne ?_⟩
    exact (Representation.compactSmoothIndClosedFrobeniusEquiv ⊤ hU₀ hunim hK
      (isOpen_discrete _) ℚ Representation.isSmooth_trivial).symm.injective
      (h0.trans (map_zero _).symm)

/-- Negative witness on `S₃ = Equiv.Perm (Fin 3)` (discrete topology) over `ZMod 2`:
`2 ∣ [S₃ : ⊥] = 6` is not a unit in `ZMod 2`, so `⊤` is not pro-order invertible over `ZMod 2`. -/
theorem not_isProOrderInvertible_permFin3_zmod2 :
    let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    ¬ (⊤ : OpenSubgroup (Equiv.Perm (Fin 3))).IsProOrderInvertible (ZMod 2) := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  dsimp only
  intro h
  have : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  set Ubot : OpenSubgroup (Equiv.Perm (Fin 3)) := ⟨⊥, isOpen_discrete _⟩
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  have hidx : (Ubot.toSubgroup.subgroupOf
      (⊤ : OpenSubgroup (Equiv.Perm (Fin 3))).toSubgroup).index = 6 := by
    simpa [Ubot, Subgroup.index_bot] using hcard
  have hu : IsUnit ((2 : ℕ) : ZMod 2) :=
    (OpenSubgroup.isProOrderInvertible_iff.mp h).2 Ubot le_top 2 (by rw [hidx]; decide)
  rw [ZMod.natCast_self] at hu
  exact not_isUnit_zero hu

end PermFin3Witnesses
