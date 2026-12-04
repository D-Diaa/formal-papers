module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.SemiInvariant
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Spherical Weight Lattices and Luna--Vust Valuation Covectors

This module develops the function-field multiplicity-one criterion, spherical weight exact sequence,
and Luna--Vust covectors, together with explicit examples on `ℚ(t)`:

1. **Rational multiplicity-one criterion, weight exact sequence, and Luna--Vust covectors**: proves
   the three-way equivalence `MulAction.isSphericalField_tfae` between `L^B = K`, scalar
   proportionality in every weight space `L_χ^{(B)}`, and `FiniteDimensional` with `finrank ≤ 1`;
   constructs `MulAction.semiInvariantWeightHom : L^{(B), ×} →* (B →* Kˣ)` with image `Λ_B(L)`,
   kernel `Kˣ` when spherical, and canonical isomorphism
   `MulAction.semiInvariantUnitsQuotientMulEquiv : L^{(B), ×} ⧸ Kˣ ≃* Λ_B(L)`; and descends every
   `Kˣ`-trivial additive homomorphism `v : Additive Lˣ →+ Γ` (in particular, any `Kˣ`-trivial
   valuation on `L`) uniquely and additively to its Luna--Vust covector
   `MulAction.lunaVustCovector hL v hv : Additive Λ_B(L) →+ Γ`.
2. **Scaling and trivial actions on `ℚ(t)`**: constructs the scaling `ℚˣ`-action
   `(a • f)(t) = f(a⁻¹ t)` on `RatFunc ℚ`, proves `RatFunc.isSphericalField_ratFunc_rat`, gives
   an explicit choice-free isomorphism
   `RatFunc.sphericalWeightSubgroupRatFuncEquiv : Λ_{ℚˣ}(ℚ(t)) ≃* Multiplicative ℤ`, and proves
   `RatFunc.not_isSphericalField_ratFunc_rat_trivial` under the trivial `ℚˣ`-action.

## Main declarations

- `MulAction.isSphericalField_tfae`, `MulAction.semiInvariantUnitWeight`,
  `MulAction.semiInvariantWeightHom`, `MulAction.range_semiInvariantWeightHom`,
  `MulAction.ker_semiInvariantWeightHom_of_isSphericalField`,
  `MulAction.semiInvariantUnitsQuotientMulEquiv`
- `MulAction.lunaVustMultHom`, `MulAction.lunaVustCovector`,
  `MulAction.existsUnique_lunaVustCovector`, `MulAction.lunaVustCovector_spec`,
  `MulAction.lunaVustCovector_unique`, `MulAction.lunaVustCovector_add`
- `RatFunc.polyScalingAlgEquiv`, `RatFunc.scalingMulSemiringAction`,
  `RatFunc.isSphericalField_ratFunc_rat`, `RatFunc.ratFuncScalingWeightChar`,
  `RatFunc.sphericalWeightSubgroupRatFuncEquiv`, `RatFunc.not_isSphericalField_ratFunc_rat_trivial`
-/

@[expose] public section

namespace MulAction

/-! ### 1. Rational multiplicity-one criterion, weight exact sequence, and Luna--Vust covectors -/

section LunaVust

variable {K B L : Type*} [Field K] [Field L] [Algebra K L] [Group B]
  [MulSemiringAction B L] [SMulCommClass B K L]

/-- Rational multiplicity-one criterion for a field extension `L / K` with `B`-action by
`K`-algebra automorphisms: the following three conditions are equivalent:
1. `L` is `B`-spherical over `K` (`IsSphericalField K B L`, i.e. `L^B = K`);
2. for every character `χ : B →* Kˣ` and all `f, g ∈ L_χ^{(B)}` with `g ≠ 0`, `f = c • g` for some
   `c : K`;
3. for every character `χ : B →* Kˣ`, `L_χ^{(B)}` is finite-dimensional over `K` with
   `Module.finrank K L_χ^{(B)} ≤ 1`. -/
theorem isSphericalField_tfae :
    [IsSphericalField K B L,
     ∀ (χ : B →* Kˣ) (f g : L),
       f ∈ semiInvariantSubmodule K χ → g ∈ semiInvariantSubmodule K χ → g ≠ 0 →
         ∃ c : K, f = c • g,
     ∀ χ : B →* Kˣ,
       FiniteDimensional K (semiInvariantSubmodule K (M := L) χ) ∧
         Module.finrank K (semiInvariantSubmodule K (M := L) χ) ≤ 1].TFAE := by
  tfae_have 1 → 2 := by
    intro hL χ f g hf hg hg0
    have hfixed : ∀ b : B, b • (f * g⁻¹) = f * g⁻¹ := by
      intro b
      have hc0 : algebraMap K L (χ b : K) ≠ 0 :=
        (map_ne_zero (algebraMap K L)).mpr (Units.ne_zero (χ b))
      calc
        b • (f * g⁻¹) = (algebraMap K L (χ b : K) * f) * (algebraMap K L (χ b : K) * g)⁻¹ := by
          rw [smul_mul', smul_inv'', hf b, hg b, Algebra.smul_def, Algebra.smul_def]
        _ = (algebraMap K L (χ b : K) * (algebraMap K L (χ b : K))⁻¹) * (f * g⁻¹) := by
          rw [mul_inv]; ring
        _ = f * g⁻¹ := by rw [mul_inv_cancel₀ hc0, one_mul]
    obtain ⟨c, hc⟩ := isSphericalField_iff.mp hL (f * g⁻¹) hfixed
    refine ⟨c, ?_⟩
    rw [Algebra.smul_def, hc, mul_assoc, inv_mul_cancel₀ hg0, mul_one]
  tfae_have 2 → 3 := by
    intro hratio χ
    by_cases hbot : semiInvariantSubmodule K (B := B) (M := L) χ = ⊥
    · rw [hbot]
      exact ⟨inferInstance, by simp⟩
    · obtain ⟨g, hg, hg0⟩ := (Submodule.ne_bot_iff _).mp hbot
      have hspan : semiInvariantSubmodule K (B := B) (M := L) χ = K ∙ g := by
        apply le_antisymm
        · intro f hf
          obtain ⟨c, rfl⟩ := hratio χ f g hf hg hg0
          exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
        · rw [Submodule.span_singleton_le_iff_mem]
          exact hg
      rw [hspan]
      exact ⟨FiniteDimensional.span_of_finite K (Set.finite_singleton g),
        (finrank_span_singleton hg0).le⟩
  tfae_have 3 → 1 := by
    intro hfin
    obtain ⟨hfd, hrk⟩ := hfin 1
    let ι : K →ₗ[K] semiInvariantSubmodule K (B := B) (M := L) 1 :=
      { toFun := fun c ↦ ⟨algebraMap K L c, algebraMap_mem_semiInvariantSubmodule_one c⟩
        map_add' := fun x y ↦ Subtype.ext (map_add _ x y)
        map_smul' := fun c x ↦ Subtype.ext (by simp [Algebra.smul_def]) }
    have hι_inj : Function.Injective ι := fun x y hxy ↦
      RingHom.injective (algebraMap K L) (congrArg Subtype.val hxy)
    have hrange_top : LinearMap.range ι = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      apply le_antisymm (Submodule.finrank_le _)
      rw [LinearMap.finrank_range_of_inj hι_inj, Module.finrank_self]
      exact hrk
    rw [isSphericalField_iff]
    intro x hx
    have hx_mem : x ∈ semiInvariantSubmodule K (B := B) (M := L) 1 :=
      mem_semiInvariantSubmodule_one_iff.mpr hx
    have htop : (⟨x, hx_mem⟩ : semiInvariantSubmodule K 1) ∈ LinearMap.range ι := by
      rw [hrange_top]
      trivial
    obtain ⟨c, hc⟩ := LinearMap.mem_range.mp htop
    exact ⟨c, congrArg Subtype.val hc⟩
  tfae_finish

/-- If `L / K` is `B`-spherical, any two elements `f, g ∈ L_χ^{(B)}` with `g ≠ 0` differ by a
scalar in `K`. -/
theorem IsSphericalField.exists_eq_smul_of_mem_semiInvariantSubmodule
    (hL : IsSphericalField K B L) {χ : B →* Kˣ} {f g : L}
    (hf : f ∈ semiInvariantSubmodule K χ) (hg : g ∈ semiInvariantSubmodule K χ) (hg0 : g ≠ 0) :
    ∃ c : K, f = c • g := by
  have h12 : IsSphericalField K B L ↔
      ∀ (χ : B →* Kˣ) (f g : L),
        f ∈ semiInvariantSubmodule K χ → g ∈ semiInvariantSubmodule K χ → g ≠ 0 →
          ∃ c : K, f = c • g :=
    (@isSphericalField_tfae K B L _ _ _ _ _ _).out 1 2
  exact h12.mp hL χ f g hf hg hg0

/-- `L / K` is `B`-spherical if and only if every `B`-semi-invariant weight subspace `L_χ^{(B)}`
is finite-dimensional over `K` of dimension at most `1`. -/
theorem isSphericalField_iff_forall_finrank_le_one :
    IsSphericalField K B L ↔
      ∀ χ : B →* Kˣ,
        FiniteDimensional K (semiInvariantSubmodule K (M := L) χ) ∧
          Module.finrank K (semiInvariantSubmodule K (M := L) χ) ≤ 1 :=
  (@isSphericalField_tfae K B L _ _ _ _ _ _).out 1 3

/-- Any nonzero element `x ≠ 0` of `L` can be `B`-semi-invariant of at most one character weight
`χ : B →* Kˣ`. -/
theorem eq_of_mem_semiInvariantSubmodule_of_ne_zero {χ₁ χ₂ : B →* Kˣ} {x : L} (hx : x ≠ 0)
    (h₁ : x ∈ semiInvariantSubmodule K (B := B) χ₁)
    (h₂ : x ∈ semiInvariantSubmodule K (B := B) χ₂) :
    χ₁ = χ₂ := by
  ext b
  have hb : algebraMap K L (χ₁ b : K) * x = algebraMap K L (χ₂ b : K) * x := by
    rw [← Algebra.smul_def, ← Algebra.smul_def, ← h₁ b, ← h₂ b]
  exact RingHom.injective (algebraMap K L) (mul_right_cancel₀ hx hb)

/-- Every `B`-semi-invariant unit `u ∈ semiInvariantUnits K B L` possesses a unique character
weight `χ : B →* Kˣ` such that `b • (u : L) = (χ b : K) • (u : L)` for all `b : B`. -/
theorem existsUnique_weight_of_mem_semiInvariantUnits (u : semiInvariantUnits K B L) :
    ∃! χ : B →* Kˣ, ∀ b : B, b • ((u : Lˣ) : L) = (χ b : K) • ((u : Lˣ) : L) := by
  obtain ⟨χ, hχ⟩ := u.2
  exact ⟨χ, hχ, fun χ' hχ' ↦
    (eq_of_mem_semiInvariantSubmodule_of_ne_zero (u : Lˣ).ne_zero hχ hχ').symm⟩

/-- The unique character weight `B →* Kˣ` of a `B`-semi-invariant unit
`u : semiInvariantUnits K B L`. -/
noncomputable def semiInvariantUnitWeight (u : semiInvariantUnits K B L) : B →* Kˣ :=
  Classical.choose u.2

/-- Characterization of `semiInvariantUnitWeight u`: for every `b : B`, acting by `b` scales
`((u : Lˣ) : L)` by `semiInvariantUnitWeight u b`. -/
theorem semiInvariantUnitWeight_spec (u : semiInvariantUnits K B L) (b : B) :
    b • ((u : Lˣ) : L) = (semiInvariantUnitWeight u b : K) • ((u : Lˣ) : L) :=
  Classical.choose_spec u.2 b

/-- `semiInvariantUnitWeight u = χ` if and only if
`b • ((u : Lˣ) : L) = (χ b : K) • ((u : Lˣ) : L)` for all `b : B`. -/
theorem semiInvariantUnitWeight_eq_iff {u : semiInvariantUnits K B L} {χ : B →* Kˣ} :
    semiInvariantUnitWeight u = χ ↔
      ∀ b : B, b • ((u : Lˣ) : L) = (χ b : K) • ((u : Lˣ) : L) := by
  refine ⟨fun h ↦ h ▸ semiInvariantUnitWeight_spec u, fun h ↦ ?_⟩
  exact eq_of_mem_semiInvariantSubmodule_of_ne_zero (u : Lˣ).ne_zero
    (semiInvariantUnitWeight_spec u) h

/-- The bundled group homomorphism `wt : L^{(B), ×} →* (B →* Kˣ)` sending each `B`-semi-invariant
unit to its unique character weight. -/
noncomputable def semiInvariantWeightHom : semiInvariantUnits K B L →* B →* Kˣ where
  toFun := semiInvariantUnitWeight
  map_one' := semiInvariantUnitWeight_eq_iff.mpr fun b ↦ by simp
  map_mul' u₁ u₂ := semiInvariantUnitWeight_eq_iff.mpr <|
    mul_mem_semiInvariantSubmodule (semiInvariantUnitWeight_spec u₁)
      (semiInvariantUnitWeight_spec u₂)

/-- Definitional unfolding of `semiInvariantWeightHom`: on a semi-invariant unit `u`, it agrees
with `semiInvariantUnitWeight u`. -/
theorem semiInvariantWeightHom_def (u : semiInvariantUnits K B L) :
    semiInvariantWeightHom u = semiInvariantUnitWeight u :=
  rfl

/-- Every `b : B` acts on a semi-invariant unit `u : semiInvariantUnits K B L` by scalar
multiplication by `semiInvariantWeightHom u b`. -/
@[simp, grind =]
theorem smul_coe_semiInvariantUnits (u : semiInvariantUnits K B L) (b : B) :
    b • ((u : Lˣ) : L) = (semiInvariantWeightHom u b : K) • ((u : Lˣ) : L) :=
  semiInvariantUnitWeight_spec u b

/-- `semiInvariantWeightHom u = χ` if and only if
`b • ((u : Lˣ) : L) = (χ b : K) • ((u : Lˣ) : L)` for all `b : B`. -/
theorem semiInvariantWeightHom_eq_iff {u : semiInvariantUnits K B L} {χ : B →* Kˣ} :
    semiInvariantWeightHom u = χ ↔
      ∀ b : B, b • ((u : Lˣ) : L) = (χ b : K) • ((u : Lˣ) : L) :=
  semiInvariantUnitWeight_eq_iff

/-- For every `u : semiInvariantUnits K B L`, its weight `semiInvariantWeightHom u` belongs to
`sphericalWeightSubgroup K B L`. -/
theorem semiInvariantWeightHom_mem_sphericalWeightSubgroup (u : semiInvariantUnits K B L) :
    semiInvariantWeightHom u ∈ sphericalWeightSubgroup K B L :=
  (Submodule.ne_bot_iff _).mpr ⟨(u : Lˣ), smul_coe_semiInvariantUnits u, (u : Lˣ).ne_zero⟩

/-- The image of `semiInvariantWeightHom : L^{(B), ×} →* (B →* Kˣ)` is precisely
`sphericalWeightSubgroup K B L`. -/
@[simp]
theorem range_semiInvariantWeightHom :
    (semiInvariantWeightHom (K := K) (B := B) (L := L)).range = sphericalWeightSubgroup K B L := by
  ext χ
  refine ⟨?_, fun hχ ↦ ?_⟩
  · rintro ⟨u, rfl⟩
    exact semiInvariantWeightHom_mem_sphericalWeightSubgroup u
  · obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).mp hχ
    let u : semiInvariantUnits K B L := ⟨Units.mk0 f hf0, χ, hf⟩
    exact ⟨u, semiInvariantWeightHom_eq_iff.mpr hf⟩

/-- Every nonzero base-field scalar `Units.map (algebraMap K L) c` lies in
`semiInvariantUnits K B L`. -/
theorem unitsMap_algebraMap_mem_semiInvariantUnits (c : Kˣ) :
    Units.map (algebraMap K L : K →* L) c ∈ semiInvariantUnits K B L :=
  ⟨1, fun b ↦ by simp [smul_algebraMap]⟩

/-- When `L / K` is `B`-spherical, the kernel of `semiInvariantWeightHom` is precisely the subgroup
of base-field units `Kˣ` inside `semiInvariantUnits K B L`. -/
theorem ker_semiInvariantWeightHom_of_isSphericalField (hL : IsSphericalField K B L) :
    (semiInvariantWeightHom (K := K) (B := B) (L := L)).ker =
      (Units.map (algebraMap K L : K →* L)).range.subgroupOf (semiInvariantUnits K B L) := by
  ext u
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, MonoidHom.mem_range,
    semiInvariantWeightHom_eq_iff]
  refine ⟨fun hu ↦ ?_, ?_⟩
  · have hfix : ∀ b : B, b • ((u : Lˣ) : L) = ((u : Lˣ) : L) := fun b ↦ by simpa using hu b
    obtain ⟨c, hc⟩ := isSphericalField_iff.mp hL (u : Lˣ) hfix
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact (u : Lˣ).ne_zero (by simpa using hc.symm)
    exact ⟨Units.mk0 c hc0, Units.ext hc⟩
  · rintro ⟨c, hc⟩ b
    have hval : ((u : Lˣ) : L) = algebraMap K L c := congrArg Units.val hc.symm
    simp [hval, smul_algebraMap]

/-- Canonical multiplicative isomorphism `L^{(B), ×} ⧸ Kˣ ≃* Λ_B(L)` for a `B`-spherical field
extension `L / K`. -/
noncomputable def semiInvariantUnitsQuotientMulEquiv (hL : IsSphericalField K B L) :
    (semiInvariantUnits K B L ⧸
      (Units.map (algebraMap K L : K →* L)).range.subgroupOf (semiInvariantUnits K B L)) ≃*
    sphericalWeightSubgroup K B L :=
  (QuotientGroup.quotientMulEquivOfEq
    (ker_semiInvariantWeightHom_of_isSphericalField hL).symm).trans
    ((QuotientGroup.quotientKerEquivRange semiInvariantWeightHom).trans
      (MulEquiv.subgroupCongr range_semiInvariantWeightHom))

/-- On a coset `QuotientGroup.mk u`, `semiInvariantUnitsQuotientMulEquiv hL` returns the character
weight `semiInvariantWeightHom u` viewed in `sphericalWeightSubgroup K B L`. -/
@[simp]
theorem semiInvariantUnitsQuotientMulEquiv_mk (hL : IsSphericalField K B L)
    (u : semiInvariantUnits K B L) :
    semiInvariantUnitsQuotientMulEquiv hL (QuotientGroup.mk u) =
      ⟨semiInvariantWeightHom u, semiInvariantWeightHom_mem_sphericalWeightSubgroup u⟩ :=
  rfl

/-- The inverse `(semiInvariantUnitsQuotientMulEquiv hL).symm` maps the character weight
`semiInvariantWeightHom u` back to the coset `QuotientGroup.mk u`. -/
@[simp]
theorem semiInvariantUnitsQuotientMulEquiv_symm_weightHom (hL : IsSphericalField K B L)
    (u : semiInvariantUnits K B L) :
    (semiInvariantUnitsQuotientMulEquiv hL).symm
      ⟨semiInvariantWeightHom u, semiInvariantWeightHom_mem_sphericalWeightSubgroup u⟩ =
      QuotientGroup.mk u :=
  (semiInvariantUnitsQuotientMulEquiv hL).symm_apply_apply (QuotientGroup.mk u)

section Covector

variable {Γ : Type*} [AddCommGroup Γ]

/-- Multiplicative lift of a `Kˣ`-trivial additive homomorphism `v : Additive Lˣ →+ Γ`
(in particular, a `Kˣ`-trivial valuation) along `semiInvariantUnitsQuotientMulEquiv`. -/
noncomputable def lunaVustMultHom (hL : IsSphericalField K B L) (v : Additive Lˣ →+ Γ)
    (hv : ∀ c : Kˣ, v (Additive.ofMul (Units.map (algebraMap K L : K →* L) c)) = 0) :
    sphericalWeightSubgroup K B L →* Multiplicative Γ :=
  (QuotientGroup.lift
    ((Units.map (algebraMap K L : K →* L)).range.subgroupOf (semiInvariantUnits K B L))
    { toFun := fun u ↦ Multiplicative.ofAdd (v (Additive.ofMul (u : Lˣ)))
      map_one' := by simp
      map_mul' := fun u₁ u₂ ↦ by simp only [Subgroup.coe_mul, ofMul_mul, map_add, ofAdd_add] }
    (by
      rintro u ⟨c, hc⟩
      rw [MonoidHom.mem_ker]
      change Multiplicative.ofAdd (v (Additive.ofMul (u : Lˣ))) = 1
      have hval : (u : Lˣ) = Units.map (algebraMap K L : K →* L) c := hc.symm
      rw [hval, hv c, ofAdd_zero])).comp
    (semiInvariantUnitsQuotientMulEquiv hL).symm.toMonoidHom

/-- The Luna--Vust covector `ρ(v) : Additive Λ_B(L) →+ Γ` attached to any additive homomorphism
`v : Additive Lˣ →+ Γ` vanishing on `Kˣ` (in particular, any `Kˣ`-trivial valuation on `L`)
over a `B`-spherical field `L / K`. -/
noncomputable def lunaVustCovector (hL : IsSphericalField K B L) (v : Additive Lˣ →+ Γ)
    (hv : ∀ c : Kˣ, v (Additive.ofMul (Units.map (algebraMap K L : K →* L) c)) = 0) :
    Additive (sphericalWeightSubgroup K B L) →+ Γ where
  toFun x := Multiplicative.toAdd (lunaVustMultHom hL v hv (Additive.toMul x))
  map_zero' := by simp
  map_add' x y := by simp [toMul_add, map_mul, toAdd_mul]

/-- Definitional unfolding of `lunaVustCovector hL v hv` in terms of `lunaVustMultHom`. -/
theorem lunaVustCovector_def (hL : IsSphericalField K B L) (v : Additive Lˣ →+ Γ)
    (hv : ∀ c : Kˣ, v (Additive.ofMul (Units.map (algebraMap K L : K →* L) c)) = 0)
    (x : Additive (sphericalWeightSubgroup K B L)) :
    lunaVustCovector hL v hv x =
      Multiplicative.toAdd (lunaVustMultHom hL v hv (Additive.toMul x)) := rfl

/-- Evaluating `lunaVustCovector hL v hv` at the character weight `semiInvariantWeightHom u` of a
semi-invariant unit `u : semiInvariantUnits K B L` recovers `v (Additive.ofMul (u : Lˣ))`. -/
@[simp, grind =]
theorem lunaVustCovector_spec (hL : IsSphericalField K B L) (v : Additive Lˣ →+ Γ)
    (hv : ∀ c : Kˣ, v (Additive.ofMul (Units.map (algebraMap K L : K →* L) c)) = 0)
    (u : semiInvariantUnits K B L) :
    lunaVustCovector hL v hv
      (Additive.ofMul ⟨semiInvariantWeightHom u,
        semiInvariantWeightHom_mem_sphericalWeightSubgroup u⟩) =
      v (Additive.ofMul (u : Lˣ)) := by
  rw [lunaVustCovector_def, toMul_ofMul, lunaVustMultHom, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, semiInvariantUnitsQuotientMulEquiv_symm_weightHom,
    QuotientGroup.lift_mk]
  rfl

/-- Uniqueness of the Luna--Vust covector: any additive homomorphism
`ρ : Additive Λ_B(L) →+ Γ` satisfying `ρ (wt u) = v u` for all `u ∈ L^{(B), ×}` equals
`lunaVustCovector hL v hv`. -/
theorem lunaVustCovector_unique (hL : IsSphericalField K B L) (v : Additive Lˣ →+ Γ)
    (hv : ∀ c : Kˣ, v (Additive.ofMul (Units.map (algebraMap K L : K →* L) c)) = 0)
    {ρ : Additive (sphericalWeightSubgroup K B L) →+ Γ}
    (hρ : ∀ u : semiInvariantUnits K B L,
      ρ (Additive.ofMul ⟨semiInvariantWeightHom u,
        semiInvariantWeightHom_mem_sphericalWeightSubgroup u⟩) =
        v (Additive.ofMul (u : Lˣ))) :
    ρ = lunaVustCovector hL v hv := by
  refine AddMonoidHom.ext fun x ↦ ?_
  let w : sphericalWeightSubgroup K B L := Additive.toMul x
  have hmem : w.1 ∈ (semiInvariantWeightHom (K := K) (B := B) (L := L)).range := by
    rw [range_semiInvariantWeightHom]; exact w.2
  obtain ⟨u, hu⟩ := hmem
  have hw : w = ⟨semiInvariantWeightHom u, semiInvariantWeightHom_mem_sphericalWeightSubgroup u⟩ :=
    Subtype.ext hu.symm
  have hx : x = Additive.ofMul ⟨semiInvariantWeightHom u,
      semiInvariantWeightHom_mem_sphericalWeightSubgroup u⟩ := by
    rw [← hw]; exact (ofMul_toMul x).symm
  rw [hx, hρ u, lunaVustCovector_spec]

/-- Unique existence of the Luna--Vust covector `ρ : Additive Λ_B(L) →+ Γ` associated to
a `Kˣ`-trivial additive homomorphism `v : Additive Lˣ →+ Γ`. -/
theorem existsUnique_lunaVustCovector (hL : IsSphericalField K B L) (v : Additive Lˣ →+ Γ)
    (hv : ∀ c : Kˣ, v (Additive.ofMul (Units.map (algebraMap K L : K →* L) c)) = 0) :
    ∃! ρ : Additive (sphericalWeightSubgroup K B L) →+ Γ,
      ∀ u : semiInvariantUnits K B L,
        ρ (Additive.ofMul ⟨semiInvariantWeightHom u,
          semiInvariantWeightHom_mem_sphericalWeightSubgroup u⟩) =
          v (Additive.ofMul (u : Lˣ)) :=
  ⟨lunaVustCovector hL v hv, lunaVustCovector_spec hL v hv,
    fun _ hρ ↦ lunaVustCovector_unique hL v hv hρ⟩

/-- The Luna--Vust covector attached to the zero homomorphism `0 : Additive Lˣ →+ Γ` is `0`. -/
@[simp]
theorem lunaVustCovector_zero (hL : IsSphericalField K B L) :
    lunaVustCovector hL (0 : Additive Lˣ →+ Γ) (fun _ ↦ rfl) = 0 :=
  (lunaVustCovector_unique hL 0 (fun _ ↦ rfl) fun _ ↦ rfl).symm

/-- Additivity of the Luna--Vust covector assignment `v ↦ ρ(v)`. -/
theorem lunaVustCovector_add (hL : IsSphericalField K B L) (v₁ v₂ : Additive Lˣ →+ Γ)
    (hv₁ : ∀ c : Kˣ, v₁ (Additive.ofMul (Units.map (algebraMap K L : K →* L) c)) = 0)
    (hv₂ : ∀ c : Kˣ, v₂ (Additive.ofMul (Units.map (algebraMap K L : K →* L) c)) = 0)
    (hv₁₂ : ∀ c : Kˣ, (v₁ + v₂) (Additive.ofMul (Units.map (algebraMap K L : K →* L) c)) = 0 :=
      fun c ↦ by rw [AddMonoidHom.add_apply, hv₁ c, hv₂ c, add_zero]) :
    lunaVustCovector hL (v₁ + v₂) hv₁₂ =
      lunaVustCovector hL v₁ hv₁ + lunaVustCovector hL v₂ hv₂ :=
  (lunaVustCovector_unique hL (v₁ + v₂) hv₁₂ fun u ↦ by
    simp [lunaVustCovector_spec]).symm

/-- Negation compatibility of the Luna--Vust covector assignment `v ↦ ρ(v)`. -/
theorem lunaVustCovector_neg (hL : IsSphericalField K B L) (v : Additive Lˣ →+ Γ)
    (hv : ∀ c : Kˣ, v (Additive.ofMul (Units.map (algebraMap K L : K →* L) c)) = 0)
    (hvn : ∀ c : Kˣ, (-v) (Additive.ofMul (Units.map (algebraMap K L : K →* L) c)) = 0 :=
      fun c ↦ by rw [AddMonoidHom.neg_apply, hv c, neg_zero]) :
    lunaVustCovector hL (-v) hvn = -lunaVustCovector hL v hv :=
  (lunaVustCovector_unique hL (-v) hvn fun u ↦ by
    simp [lunaVustCovector_spec]).symm

end Covector

end LunaVust

end MulAction

/-! ### 2. Scaling and trivial `ℚˣ`-actions on `RatFunc ℚ` -/

namespace RatFunc

section ScalingAction

open scoped Polynomial

/-- For `a : Kˣ`, the `K`-algebra automorphism of `K[X]` sending `X ↦ a⁻¹ • X`. -/
noncomputable def polyScalingAlgEquiv {K : Type*} [Field K] (a : Kˣ) :
    K[X] ≃ₐ[K] K[X] :=
  AlgEquiv.ofAlgHom
    (Polynomial.aeval (((a⁻¹ : Kˣ) : K) • (Polynomial.X : K[X])))
    (Polynomial.aeval (((a : Kˣ) : K) • (Polynomial.X : K[X])))
    (Polynomial.algHom_ext <| by simp [smul_smul])
    (Polynomial.algHom_ext <| by simp [smul_smul])

/-- `polyScalingAlgEquiv a` scales the indeterminate `Polynomial.X` by `((a⁻¹ : Kˣ) : K)`. -/
@[simp]
theorem polyScalingAlgEquiv_X {K : Type*} [Field K] (a : Kˣ) :
    polyScalingAlgEquiv a Polynomial.X = ((a⁻¹ : Kˣ) : K) • Polynomial.X := by
  simp [polyScalingAlgEquiv]

/-- The `i`-th coefficient of `polyScalingAlgEquiv a p` equals
`((a⁻¹ : Kˣ) : K) ^ i * p.coeff i`. -/
theorem coeff_polyScalingAlgEquiv {K : Type*} [Field K] (a : Kˣ) (p : K[X]) (i : ℕ) :
    (polyScalingAlgEquiv a p).coeff i = ((a⁻¹ : Kˣ) : K) ^ i * p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq, mul_add]
  | monomial n c =>
    have hmon :
        polyScalingAlgEquiv a (Polynomial.monomial n c) =
          Polynomial.monomial n (((a⁻¹ : Kˣ) : K) ^ n * c) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, polyScalingAlgEquiv_X,
        show polyScalingAlgEquiv a (Polynomial.C c) = Polynomial.C c from
          (polyScalingAlgEquiv a).commutes c,
        Algebra.smul_def, mul_pow, ← Polynomial.C_eq_algebraMap, ← Polynomial.C_pow,
        ← Polynomial.C_mul_X_pow_eq_monomial]
      calc
        Polynomial.C c * (Polynomial.C (((a⁻¹ : Kˣ) : K) ^ n) * Polynomial.X ^ n)
            = (Polynomial.C (((a⁻¹ : Kˣ) : K) ^ n) * Polynomial.C c) * Polynomial.X ^ n := by ring
        _ = Polynomial.C (((a⁻¹ : Kˣ) : K) ^ n * c) * Polynomial.X ^ n := by rw [Polynomial.C_mul]
    rw [hmon, Polynomial.coeff_monomial, Polynomial.coeff_monomial,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; rfl
    · simp

/-- Scaling a polynomial `p : K[X]` by `a : Kˣ` preserves its `natDegree`. -/
@[simp]
theorem natDegree_polyScalingAlgEquiv {K : Type*} [Field K] (a : Kˣ) (p : K[X]) :
    (polyScalingAlgEquiv a p).natDegree = p.natDegree := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_polyScalingAlgEquiv, Polynomial.coeff_eq_zero_of_natDegree_lt hn, mul_zero]
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    have h0 : (polyScalingAlgEquiv a p).coeff n = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt hn
    rw [coeff_polyScalingAlgEquiv] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero n (Units.ne_zero a⁻¹))

/-- For `a : Kˣ`, the `K`-algebra automorphism of `RatFunc K` sending `f(X) ↦ f(a⁻¹ X)`. -/
noncomputable abbrev scalingAlgEquiv {K : Type*} [Field K] (a : Kˣ) :
    RatFunc K ≃ₐ[K] RatFunc K :=
  IsFractionRing.algEquivOfAlgEquiv (polyScalingAlgEquiv a)

/-- The bundled group homomorphism `Kˣ →* (RatFunc K ≃ₐ[K] RatFunc K)` implementing the
contravariant scaling action `f(X) ↦ f(a⁻¹ X)`. -/
noncomputable def scalingAlgAutHom (K : Type*) [Field K] :
    Kˣ →* (RatFunc K ≃ₐ[K] RatFunc K) where
  toFun := scalingAlgEquiv
  map_one' := by
    ext x
    induction x using RatFunc.induction_on with | f p q hq =>
    simp [scalingAlgEquiv, polyScalingAlgEquiv, IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  map_mul' a b := by
    ext x
    induction x using RatFunc.induction_on with | f p q hq =>
    have hp :
        polyScalingAlgEquiv (a * b) =
          (polyScalingAlgEquiv b).trans (polyScalingAlgEquiv a) := by
      apply AlgEquiv.coe_toAlgHom_injective
      ext
      simp [polyScalingAlgEquiv, mul_smul, mul_left_comm]
    simp [scalingAlgEquiv, AlgEquiv.mul_apply, hp,
      IsFractionRing.algEquivOfAlgEquiv_algebraMap]

/-- Opt-in `MulSemiringAction` of `Kˣ` on `RatFunc K` by scaling `(a • f)(X) = f(a⁻¹ X)`. -/
noncomputable abbrev scalingMulSemiringAction (K : Type*) [Field K] :
    MulSemiringAction Kˣ (RatFunc K) :=
  MulSemiringAction.compHom (RatFunc K) (scalingAlgAutHom K)

/-- Opt-in `DistribMulAction` accompanying `RatFunc.scalingMulSemiringAction`. -/
noncomputable abbrev scalingDistribMulAction (K : Type*) [Field K] :
    DistribMulAction Kˣ (RatFunc K) :=
  (scalingMulSemiringAction K).toDistribMulAction

/-- Opt-in `MulAction` accompanying `RatFunc.scalingMulSemiringAction`. -/
noncomputable abbrev scalingMulAction (K : Type*) [Field K] :
    MulAction Kˣ (RatFunc K) :=
  (scalingDistribMulAction K).toMulAction

/-- Opt-in `SMul` accompanying `RatFunc.scalingMulSemiringAction`. -/
noncomputable abbrev scalingSMul (K : Type*) [Field K] :
    SMul Kˣ (RatFunc K) :=
  (scalingMulAction K).toSMul

section ScalingLemmas

attribute [local instance 2000]
  scalingSMul scalingMulAction scalingDistribMulAction scalingMulSemiringAction

/-- Under the scaling `Kˣ`-action, `Kˣ` commutes with `K`-scalar multiplication on `RatFunc K`. -/
local instance (priority := 2000) scalingSMulCommClass (K : Type*) [Field K] :
    SMulCommClass Kˣ K (RatFunc K) where
  smul_comm a c f := map_smul (scalingAlgAutHom K a) c f

private lemma ratFunc_algebraMap_rat_eq (c : ℚ) :
    algebraMap ℚ (RatFunc ℚ) c = RatFunc.C c := by
  have halg : (DivisionRing.toRatAlgebra : Algebra ℚ (RatFunc ℚ)) =
      RatFunc.instAlgebraOfPolynomial ℚ ℚ := Subsingleton.elim _ _
  exact congrArg (fun inst : Algebra ℚ (RatFunc ℚ) ↦ @algebraMap ℚ (RatFunc ℚ) _ _ inst c) halg

/-- On the image of `algebraMap K[X] (RatFunc K)`, the scaling `Kˣ`-action agrees with
`polyScalingAlgEquiv`. -/
theorem scaling_smul_algebraMap {K : Type*} [Field K] (a : Kˣ) (p : K[X]) :
    a • algebraMap K[X] (RatFunc K) p =
      algebraMap K[X] (RatFunc K) (polyScalingAlgEquiv a p) :=
  IsFractionRing.algEquivOfAlgEquiv_algebraMap (polyScalingAlgEquiv a) p

/-- The scaling `Kˣ`-action fixes every constant rational function `RatFunc.C c`. -/
@[simp]
theorem scaling_smul_C {K : Type*} [Field K] (a : Kˣ) (c : K) :
    a • RatFunc.C c = RatFunc.C c := by
  rw [← RatFunc.algebraMap_eq_C]
  exact smul_algebraMap a c

private lemma rat_mod_smul_eq (c : ℚ) (f : RatFunc ℚ) :
    @HSMul.hSMul ℚ (RatFunc ℚ) (RatFunc ℚ)
      (@instHSMul ℚ (RatFunc ℚ) (inferInstance : Module ℚ (RatFunc ℚ)).toSMul) c f =
      RatFunc.C c * f := by
  have h1 : @HSMul.hSMul ℚ (RatFunc ℚ) (RatFunc ℚ)
      (@instHSMul ℚ (RatFunc ℚ) (inferInstance : Module ℚ (RatFunc ℚ)).toSMul) c f =
      (@algebraMap ℚ (RatFunc ℚ) _ _ DivisionRing.toRatAlgebra) c * f :=
    @Algebra.smul_def ℚ (RatFunc ℚ) _ _ DivisionRing.toRatAlgebra c f
  exact h1.trans (congrArg (· * f) (ratFunc_algebraMap_rat_eq c))

/-- Under the scaling `ℚˣ`-action, `ℚˣ` commutes with `Module ℚ (RatFunc ℚ)` scalar action. -/
theorem scalingSMulCommClassRatMod :
    @SMulCommClass ℚˣ ℚ (RatFunc ℚ) (scalingSMul ℚ)
      (inferInstance : Module ℚ (RatFunc ℚ)).toSMul :=
  @SMulCommClass.mk ℚˣ ℚ (RatFunc ℚ) (scalingSMul ℚ)
    (inferInstance : Module ℚ (RatFunc ℚ)).toSMul fun a c f ↦ by
      rw [rat_mod_smul_eq c f, rat_mod_smul_eq c (a • f), smul_mul', scaling_smul_C]

attribute [local instance 2000] scalingSMulCommClassRatMod

/-- The scaling action of `a : Kˣ` sends the indeterminate `RatFunc.X` to
`((a⁻¹ : Kˣ) : K) • RatFunc.X`. -/
@[simp]
theorem scaling_smul_X {K : Type*} [Field K] (a : Kˣ) :
    a • (RatFunc.X : RatFunc K) = ((a⁻¹ : Kˣ) : K) • (RatFunc.X : RatFunc K) := by
  rw [← RatFunc.algebraMap_X, scaling_smul_algebraMap, polyScalingAlgEquiv_X,
    Algebra.smul_def, map_mul, ← Polynomial.C_eq_algebraMap, RatFunc.algebraMap_C,
    RatFunc.algebraMap_X, Algebra.smul_def, RatFunc.algebraMap_eq_C]

/-- Scaling action of `a : Kˣ` on a Laurent monomial `RatFunc.C c * RatFunc.X ^ n` (`n : ℤ`). -/
theorem scaling_smul_C_mul_X_zpow {K : Type*} [Field K] (a : Kˣ) (c : K) (n : ℤ) :
    a • (RatFunc.C c * (RatFunc.X : RatFunc K) ^ n) =
      (((a⁻¹ ^ n : Kˣ) : K)) • (RatFunc.C c * (RatFunc.X : RatFunc K) ^ n) := by
  have hzpow : a • ((RatFunc.X : RatFunc K) ^ n) = (a • (RatFunc.X : RatFunc K)) ^ n :=
    map_zpow₀ (MulSemiringAction.toRingHom Kˣ (RatFunc K) a) (RatFunc.X : RatFunc K) n
  rw [smul_mul', scaling_smul_C, hzpow, scaling_smul_X, Algebra.smul_def, Algebra.smul_def,
    RatFunc.algebraMap_eq_C, mul_zpow, ← map_zpow₀ RatFunc.C, Units.val_zpow_eq_zpow_val]
  ring

private lemma eq_C_mul_X_pow_of_polyScaling_two {s : ℚ[X]} {μ : ℚ}
    (hs_eq : polyScalingAlgEquiv (Units.mk0 (2 : ℚ) (by norm_num)) s = Polynomial.C μ * s) :
    s = Polynomial.C s.leadingCoeff * Polynomial.X ^ s.natDegree := by
  by_cases hs0 : s = 0
  · simp [hs0]
  have hcoeff : ∀ i : ℕ, (2⁻¹ : ℚ) ^ i * s.coeff i = μ * s.coeff i := by
    intro i
    have hi := congrArg (fun p : ℚ[X] ↦ p.coeff i) hs_eq
    rwa [coeff_polyScalingAlgEquiv, Polynomial.coeff_C_mul] at hi
  have hlead : s.coeff s.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hs0
  have hμ : μ = (2⁻¹ : ℚ) ^ s.natDegree :=
    (mul_right_cancel₀ hlead (hcoeff s.natDegree)).symm
  ext i
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hi
  · subst hi
    rw [mul_one, Polynomial.coeff_natDegree]
  · have hpow_ne : (2⁻¹ : ℚ) ^ i ≠ (2⁻¹ : ℚ) ^ s.natDegree := fun hpow ↦
      hi (pow_right_injective₀ (by norm_num : (0 : ℚ) < 2⁻¹) (by norm_num : (2⁻¹ : ℚ) ≠ 1) hpow)
    have hzero : ((2⁻¹ : ℚ) ^ i - (2⁻¹ : ℚ) ^ s.natDegree) * s.coeff i = 0 := by
      rw [sub_mul, hcoeff i, hμ, sub_self]
    simp [(mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hpow_ne)]

/-- Every nonzero `ℚˣ`-semi-invariant rational function in `RatFunc ℚ` under the scaling
`ℚˣ`-action is a nonzero scalar multiple of an integer power `RatFunc.X ^ n`. -/
private lemma exists_eq_C_mul_X_zpow_of_mem_semiInvariantSubmodule {χ : ℚˣ →* ℚˣ}
    {f : RatFunc ℚ} (hf : f ∈ MulAction.semiInvariantSubmodule ℚ (B := ℚˣ) χ) (hf0 : f ≠ 0) :
    ∃ (c : ℚ) (n : ℤ), c ≠ 0 ∧ f = RatFunc.C c * (RatFunc.X : RatFunc ℚ) ^ n := by
  let a₂ : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  set p := f.num
  set q := f.denom
  have hp0 : p ≠ 0 := RatFunc.num_ne_zero hf0
  have hq0 : q ≠ 0 := RatFunc.denom_ne_zero f
  have hq_monic : q.Monic := RatFunc.monic_denom f
  have hcop : IsCoprime p q := RatFunc.isCoprime_num_denom f
  have hqa0 : polyScalingAlgEquiv a₂ q ≠ 0 :=
    (map_ne_zero_iff (polyScalingAlgEquiv a₂) (polyScalingAlgEquiv a₂).injective).mpr hq0
  have hfrac :
      algebraMap ℚ[X] (RatFunc ℚ) (polyScalingAlgEquiv a₂ p) /
          algebraMap ℚ[X] (RatFunc ℚ) (polyScalingAlgEquiv a₂ q) =
        algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C (χ a₂ : ℚ) * p) /
          algebraMap ℚ[X] (RatFunc ℚ) q := by
    have hact := hf a₂
    have hdiv : f = algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q :=
      (RatFunc.num_div_denom f).symm
    rw [hdiv] at hact
    have hdiv_act : a₂ • (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q) =
        a₂ • algebraMap ℚ[X] (RatFunc ℚ) p / a₂ • algebraMap ℚ[X] (RatFunc ℚ) q :=
      map_div₀ (MulSemiringAction.toRingHom ℚˣ (RatFunc ℚ) a₂) _ _
    have hC : algebraMap ℚ (RatFunc ℚ) (χ a₂ : ℚ) = RatFunc.C (χ a₂ : ℚ) :=
      ratFunc_algebraMap_rat_eq (χ a₂ : ℚ)
    rw [hdiv_act, scaling_smul_algebraMap, scaling_smul_algebraMap, Algebra.smul_def,
      hC, ← RatFunc.algebraMap_C, ← mul_div_assoc, ← map_mul] at hact
    exact hact
  have hpoly :
      polyScalingAlgEquiv a₂ p * q = Polynomial.C (χ a₂ : ℚ) * p * polyScalingAlgEquiv a₂ q := by
    rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hqa0) (RatFunc.algebraMap_ne_zero hq0),
      ← map_mul, ← map_mul] at hfrac
    exact RatFunc.algebraMap_injective ℚ hfrac
  have hq_dvd : q ∣ polyScalingAlgEquiv a₂ q := by
    refine hcop.symm.dvd_of_dvd_mul_left ?_
    refine ⟨Polynomial.C (((χ a₂)⁻¹ : ℚˣ) : ℚ) * polyScalingAlgEquiv a₂ p, ?_⟩
    calc
      p * polyScalingAlgEquiv a₂ q
          = Polynomial.C (((χ a₂)⁻¹ : ℚˣ) : ℚ) *
              (Polynomial.C (χ a₂ : ℚ) * p * polyScalingAlgEquiv a₂ q) := by
            rw [← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← Units.val_mul, inv_mul_cancel,
              Units.val_one, Polynomial.C_1, one_mul]
      _ = Polynomial.C (((χ a₂)⁻¹ : ℚˣ) : ℚ) * (polyScalingAlgEquiv a₂ p * q) := by rw [hpoly]
      _ = q * (Polynomial.C (((χ a₂)⁻¹ : ℚˣ) : ℚ) * polyScalingAlgEquiv a₂ p) := by ring
  obtain ⟨r, hr⟩ := hq_dvd
  have hr0 : r ≠ 0 := right_ne_zero_of_mul (hr ▸ hqa0)
  have hr_deg : r.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hr
    rw [natDegree_polyScalingAlgEquiv, Polynomial.natDegree_mul hq0 hr0] at hdeg
    omega
  have hr_C : r = Polynomial.C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hr_deg
  have hq_scale : polyScalingAlgEquiv a₂ q = Polynomial.C (r.coeff 0) * q := by
    calc
      polyScalingAlgEquiv a₂ q = q * r := hr
      _ = q * Polynomial.C (r.coeff 0) := congrArg (q * ·) hr_C
      _ = Polynomial.C (r.coeff 0) * q := mul_comm _ _
  have hp_scale : polyScalingAlgEquiv a₂ p = Polynomial.C ((χ a₂ : ℚ) * r.coeff 0) * p := by
    apply mul_right_cancel₀ hq0
    calc
      polyScalingAlgEquiv a₂ p * q
          = Polynomial.C (χ a₂ : ℚ) * p * (Polynomial.C (r.coeff 0) * q) := by
            rw [hpoly, hq_scale]
      _ = Polynomial.C ((χ a₂ : ℚ) * r.coeff 0) * p * q := by
            rw [Polynomial.C_mul]
            ring
  have hp_mon := eq_C_mul_X_pow_of_polyScaling_two hp_scale
  have hq_mon := eq_C_mul_X_pow_of_polyScaling_two hq_scale
  rw [hq_monic.leadingCoeff, Polynomial.C_1, one_mul] at hq_mon
  refine ⟨p.leadingCoeff, (p.natDegree : ℤ) - q.natDegree,
    Polynomial.leadingCoeff_ne_zero.mpr hp0, ?_⟩
  calc
    f = algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q :=
        (RatFunc.num_div_denom f).symm
    _ = (RatFunc.C p.leadingCoeff * (RatFunc.X : RatFunc ℚ) ^ p.natDegree) /
          (RatFunc.X : RatFunc ℚ) ^ q.natDegree := by
        conv_lhs => rw [hp_mon, hq_mon]
        rw [map_mul, map_pow, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    _ = RatFunc.C p.leadingCoeff * (RatFunc.X : RatFunc ℚ) ^ ((p.natDegree : ℤ) - q.natDegree) := by
        rw [mul_div_assoc, zpow_sub₀ RatFunc.X_ne_zero, zpow_natCast, zpow_natCast]

/-- For `n : ℤ`, the multiplicative character `ℚˣ →* ℚˣ` sending `a ↦ a⁻¹ ^ n` (`a ↦ a ^ (-n)`). -/
def ratFuncScalingWeightChar (n : ℤ) : ℚˣ →* ℚˣ where
  toFun a := a⁻¹ ^ n
  map_one' := by simp
  map_mul' a b := by rw [mul_inv, mul_zpow]

/-- Evaluation formula for `ratFuncScalingWeightChar n` at `a : ℚˣ`:
`ratFuncScalingWeightChar n a = a⁻¹ ^ n`. -/
@[simp]
theorem ratFuncScalingWeightChar_apply (n : ℤ) (a : ℚˣ) :
    ratFuncScalingWeightChar n a = a⁻¹ ^ n :=
  rfl

/-- At `n = 1`, `ratFuncScalingWeightChar 1` evaluates at `a : ℚˣ` to `a⁻¹`. -/
theorem ratFuncScalingWeightChar_one_apply (a : ℚˣ) :
    ratFuncScalingWeightChar 1 a = a⁻¹ := by
  simp

private lemma rat_two_zpow_log (n : ℤ) :
    (Nat.log 2 ((2 : ℚ) ^ (-n)).den : ℤ) - (Nat.log 2 ((2 : ℚ) ^ (-n)).num.natAbs : ℤ) = n := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · have hk : (2 : ℚ) ^ (-(k : ℤ)) = (((2 ^ k : ℕ) : ℚ))⁻¹ := by simp [zpow_neg]
    have hsign : ((2 ^ k : ℕ) : ℤ).sign = 1 := Int.sign_eq_one_of_pos (by positivity)
    rw [hk, Rat.inv_natCast_num, Rat.inv_natCast_den, hsign]
    simp [Nat.log_pow (by omega : 1 < 2)]
  · simp [Nat.log_pow (by omega : 1 < 2)]

private lemma c_mul_X_zpow_mem_semiInvariantSubmodule_rat (c : ℚ) (n : ℤ) :
    RatFunc.C c * (RatFunc.X : RatFunc ℚ) ^ n ∈
      MulAction.semiInvariantSubmodule ℚ (B := ℚˣ) (ratFuncScalingWeightChar n) := by
  rw [MulAction.mem_semiInvariantSubmodule_iff]
  intro a
  rw [rat_mod_smul_eq, scaling_smul_C_mul_X_zpow, RatFunc.smul_eq_C_mul,
    ratFuncScalingWeightChar_apply]

/-- Signed base-`2` dyadic valuation exponent `(Nat.log 2 q.den : ℤ) - (Nat.log 2 q.num.natAbs : ℤ)`
extracting `n : ℤ` from `q = 2 ^ (-n) : ℚ`. -/
def ratTwoLogDiff (q : ℚ) : ℤ :=
  (Nat.log 2 q.den : ℤ) - (Nat.log 2 q.num.natAbs : ℤ)

/-- Definitional unfolding of `ratTwoLogDiff q` as
`(Nat.log 2 q.den : ℤ) - (Nat.log 2 q.num.natAbs : ℤ)`. -/
theorem ratTwoLogDiff_def (q : ℚ) :
    ratTwoLogDiff q = (Nat.log 2 q.den : ℤ) - (Nat.log 2 q.num.natAbs : ℤ) := rfl

private lemma ratTwoLogDiff_weightChar (n : ℤ) :
    ratTwoLogDiff ((ratFuncScalingWeightChar n (Units.mk0 (2 : ℚ) (by norm_num)) : ℚˣ) : ℚ) =
      n := by
  have hq : ((ratFuncScalingWeightChar n (Units.mk0 (2 : ℚ) (by norm_num)) : ℚˣ) : ℚ) =
      (2 : ℚ) ^ (-n) := by
    simp [Units.val_zpow_eq_zpow_val, zpow_neg]
  rw [hq]
  exact rat_two_zpow_log n

/-- Under the scaling action `(a • f)(t) = f(a⁻¹ t)` of `ℚˣ`, the rational function field
`RatFunc ℚ` is `ℚˣ`-spherical over `ℚ` (`ℚ(t)^{ℚˣ} = ℚ`). -/
theorem isSphericalField_ratFunc_rat :
    MulAction.IsSphericalField ℚ ℚˣ (RatFunc ℚ) := by
  rw [MulAction.isSphericalField_iff]
  intro f hf
  by_cases hf0 : f = 0
  · exact ⟨0, by simp [hf0]⟩
  have hf_mem : f ∈ MulAction.semiInvariantSubmodule ℚ (B := ℚˣ) 1 :=
    MulAction.mem_semiInvariantSubmodule_one_iff.mpr hf
  obtain ⟨c, n, hc0, rfl⟩ := exists_eq_C_mul_X_zpow_of_mem_semiInvariantSubmodule hf_mem hf0
  have hprod_ne : RatFunc.C c * (RatFunc.X : RatFunc ℚ) ^ n ≠ 0 :=
    mul_ne_zero ((map_ne_zero RatFunc.C).mpr hc0) (zpow_ne_zero n RatFunc.X_ne_zero)
  have hchar : ratFuncScalingWeightChar n = 1 :=
    MulAction.eq_of_mem_semiInvariantSubmodule_of_ne_zero hprod_ne
      (c_mul_X_zpow_mem_semiInvariantSubmodule_rat c n) hf_mem
  have hn0 : n = 0 := by
    have hlog := ratTwoLogDiff_weightChar n
    rw [hchar] at hlog
    simpa [ratTwoLogDiff] using hlog.symm
  refine ⟨c, ?_⟩
  rw [hn0, zpow_zero, mul_one, ← ratFunc_algebraMap_rat_eq c]

/-- For every `n : ℤ`, `ratFuncScalingWeightChar n` belongs to
`MulAction.sphericalWeightSubgroup ℚ ℚˣ (RatFunc ℚ)`, witnessed by `(RatFunc.X : RatFunc ℚ) ^ n`. -/
theorem ratFuncScalingWeightChar_mem_sphericalWeightSubgroup (n : ℤ) :
    ratFuncScalingWeightChar n ∈ MulAction.sphericalWeightSubgroup ℚ ℚˣ (RatFunc ℚ) := by
  rw [MulAction.mem_sphericalWeightSubgroup_iff, Submodule.ne_bot_iff _]
  refine ⟨(RatFunc.X : RatFunc ℚ) ^ n, ?_, zpow_ne_zero n RatFunc.X_ne_zero⟩
  simpa using c_mul_X_zpow_mem_semiInvariantSubmodule_rat 1 n

/-- Explicit, choice-free group isomorphism
`MulAction.sphericalWeightSubgroup ℚ ℚˣ (RatFunc ℚ) ≃* Multiplicative ℤ` identifying `Λ_{ℚˣ}(ℚ(t))`
with `ℤ`, sending the character `a ↦ a⁻¹ ^ n` to `Multiplicative.ofAdd n` (and in particular
`a ↦ a⁻¹` to `Multiplicative.ofAdd 1`). -/
def sphericalWeightSubgroupRatFuncEquiv :
    MulAction.sphericalWeightSubgroup ℚ ℚˣ (RatFunc ℚ) ≃* Multiplicative ℤ where
  toFun χ := Multiplicative.ofAdd (ratTwoLogDiff (χ.1 (Units.mk0 (2 : ℚ) (by norm_num)) : ℚ))
  invFun m :=
    ⟨ratFuncScalingWeightChar (Multiplicative.toAdd m),
      ratFuncScalingWeightChar_mem_sphericalWeightSubgroup (Multiplicative.toAdd m)⟩
  left_inv χ := by
    obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).mp χ.2
    obtain ⟨c, n, _, rfl⟩ := exists_eq_C_mul_X_zpow_of_mem_semiInvariantSubmodule hf hf0
    have hχ : χ.1 = ratFuncScalingWeightChar n :=
      MulAction.eq_of_mem_semiInvariantSubmodule_of_ne_zero hf0 hf
        (c_mul_X_zpow_mem_semiInvariantSubmodule_rat c n)
    apply Subtype.ext
    change ratFuncScalingWeightChar
      (ratTwoLogDiff ((χ.1 (Units.mk0 (2 : ℚ) (by norm_num)) : ℚˣ) : ℚ)) = χ.1
    rw [hχ, ratTwoLogDiff_weightChar]
  right_inv m := by
    change Multiplicative.ofAdd (ratTwoLogDiff
      ((ratFuncScalingWeightChar (Multiplicative.toAdd m)
        (Units.mk0 (2 : ℚ) (by norm_num)) : ℚˣ) : ℚ)) = m
    rw [ratTwoLogDiff_weightChar, ofAdd_toAdd]
  map_mul' χ₁ χ₂ := by
    obtain ⟨f₁, hf₁, hf₁0⟩ := (Submodule.ne_bot_iff _).mp χ₁.2
    obtain ⟨c₁, n₁, _, rfl⟩ := exists_eq_C_mul_X_zpow_of_mem_semiInvariantSubmodule hf₁ hf₁0
    have hχ₁ : χ₁.1 = ratFuncScalingWeightChar n₁ :=
      MulAction.eq_of_mem_semiInvariantSubmodule_of_ne_zero hf₁0 hf₁
        (c_mul_X_zpow_mem_semiInvariantSubmodule_rat c₁ n₁)
    obtain ⟨f₂, hf₂, hf₂0⟩ := (Submodule.ne_bot_iff _).mp χ₂.2
    obtain ⟨c₂, n₂, _, rfl⟩ := exists_eq_C_mul_X_zpow_of_mem_semiInvariantSubmodule hf₂ hf₂0
    have hχ₂ : χ₂.1 = ratFuncScalingWeightChar n₂ :=
      MulAction.eq_of_mem_semiInvariantSubmodule_of_ne_zero hf₂0 hf₂
        (c_mul_X_zpow_mem_semiInvariantSubmodule_rat c₂ n₂)
    have h12 : (χ₁ * χ₂).1 = ratFuncScalingWeightChar (n₁ + n₂) := by
      ext a
      rw [Subgroup.coe_mul, MonoidHom.mul_apply, hχ₁, hχ₂, ratFuncScalingWeightChar_apply,
        ratFuncScalingWeightChar_apply, ratFuncScalingWeightChar_apply, zpow_add]
    change Multiplicative.ofAdd (ratTwoLogDiff
      (((χ₁ * χ₂).1 (Units.mk0 (2 : ℚ) (by norm_num)) : ℚˣ) : ℚ)) = _
    rw [h12, hχ₁, hχ₂, ratTwoLogDiff_weightChar, ratTwoLogDiff_weightChar,
      ratTwoLogDiff_weightChar, ofAdd_add]

/-- The inverse of `sphericalWeightSubgroupRatFuncEquiv` maps `Multiplicative.ofAdd n` to the
character `ratFuncScalingWeightChar n`. -/
@[simp]
theorem sphericalWeightSubgroupRatFuncEquiv_symm_apply (n : ℤ) :
    (sphericalWeightSubgroupRatFuncEquiv.symm (Multiplicative.ofAdd n) : ℚˣ →* ℚˣ) =
      ratFuncScalingWeightChar n :=
  rfl

/-- `sphericalWeightSubgroupRatFuncEquiv` maps `ratFuncScalingWeightChar n` (viewed in
`MulAction.sphericalWeightSubgroup ℚ ℚˣ (RatFunc ℚ)`) to `Multiplicative.ofAdd n`. -/
@[simp]
theorem sphericalWeightSubgroupRatFuncEquiv_apply_weightChar (n : ℤ) :
    sphericalWeightSubgroupRatFuncEquiv
      ⟨ratFuncScalingWeightChar n, ratFuncScalingWeightChar_mem_sphericalWeightSubgroup n⟩ =
      Multiplicative.ofAdd n :=
  sphericalWeightSubgroupRatFuncEquiv.apply_symm_apply (Multiplicative.ofAdd n)

/-- The inverse of `sphericalWeightSubgroupRatFuncEquiv` maps the generator
`Multiplicative.ofAdd 1` to the inversion character `a ↦ a⁻¹` on `ℚˣ`. -/
theorem sphericalWeightSubgroupRatFuncEquiv_symm_one_apply (a : ℚˣ) :
    (sphericalWeightSubgroupRatFuncEquiv.symm (Multiplicative.ofAdd 1) : ℚˣ →* ℚˣ) a = a⁻¹ := by
  simp

end ScalingLemmas

end ScalingAction

section TrivialAction

/-- Opt-in trivial `MulSemiringAction` of `G` on `R` (`g • r = r`). -/
abbrev trivialMulSemiringAction (G R : Type*) [Monoid G] [Semiring R] :
    MulSemiringAction G R :=
  MulSemiringAction.compHom R (1 : G →* R →+* R)

/-- Opt-in trivial `DistribMulAction` accompanying `RatFunc.trivialMulSemiringAction`. -/
abbrev trivialDistribMulAction (G R : Type*) [Monoid G] [Semiring R] :
    DistribMulAction G R :=
  (trivialMulSemiringAction G R).toDistribMulAction

/-- Opt-in trivial `MulAction` accompanying `RatFunc.trivialMulSemiringAction`. -/
abbrev trivialMulAction (G R : Type*) [Monoid G] [Semiring R] :
    MulAction G R :=
  (trivialDistribMulAction G R).toMulAction

/-- Opt-in trivial `SMul` accompanying `RatFunc.trivialMulSemiringAction`. -/
abbrev trivialSMul (G R : Type*) [Monoid G] [Semiring R] :
    SMul G R :=
  (trivialMulAction G R).toSMul

attribute [local instance 2000]
  trivialSMul trivialMulAction trivialDistribMulAction trivialMulSemiringAction

/-- Under the trivial `G`-action, `G` commutes with any scalar action on `R`. -/
local instance (priority := 2000) trivialSMulCommClass (G K R : Type*) [Monoid G] [Semiring R]
    [SMul K R] : SMulCommClass G K R where
  smul_comm _ _ _ := rfl

/-- Under the trivial `ℚˣ`-action, `RatFunc ℚ` is NOT `ℚˣ`-spherical over `ℚ`, because the
transcendental indeterminate `RatFunc.X` is `ℚˣ`-fixed yet does not lie in `ℚ`. -/
theorem not_isSphericalField_ratFunc_rat_trivial :
    ¬ MulAction.IsSphericalField ℚ ℚˣ (RatFunc ℚ) := by
  rw [MulAction.isSphericalField_iff]
  push Not
  refine ⟨RatFunc.X, fun _ ↦ rfl, ?_⟩
  rintro ⟨c, hc⟩
  have halg : (DivisionRing.toRatAlgebra : Algebra ℚ (RatFunc ℚ)) =
      RatFunc.instAlgebraOfPolynomial ℚ ℚ := Subsingleton.elim _ _
  have hc' : RatFunc.C c = RatFunc.X := by
    rw [halg] at hc
    exact (DFunLike.congr_fun (@RatFunc.algebraMap_eq_C ℚ _ _) c).symm.trans hc
  have hdeg := congrArg (fun p ↦ p.num.natDegree) hc'
  rw [RatFunc.num_C, RatFunc.num_X] at hdeg
  simp at hdeg

end TrivialAction

end RatFunc
