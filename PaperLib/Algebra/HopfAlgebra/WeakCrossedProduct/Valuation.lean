module

public import PaperLib.Algebra.HopfAlgebra.WeakCrossedProduct.Order
public import PaperLib.Algebra.HopfAlgebra.WeakCrossedProduct.Subadditive

/-!
# Coboundary Cohomology, Discrete Valuation Cocycles, and Uniformizer Factorizations

Let `G` be a group acting by ring automorphisms on a commutative ring `L` or a discrete valuation
ring `S` with fraction field `L`. This module develops the coboundary and valuation theory of
normalized weak `2`-cocycles and weak crossed-product algebras:

1. **Unit coboundaries, weak second cohomology, and coboundary invariance**: for `a : G → Lˣ` with
   `a 1 = 1`, `PaperLib.Algebra.WeakTwoCocycle.unitCoboundary a ha` has values
   `a(σ) * (σ • a(τ)) * a(σ * τ)⁻¹`. Normalized unit coboundaries form `unitCoboundarySubmonoid G L`
   and `unitCoboundarySubgroup G L`, inducing `CohomologyMonoid G L` (`isUnit_mkCohomology_iff`) and
   `PaperLib.Algebra.WeakCrossedProduct.coboundaryAlgEquiv`.
2. **Integral coboundaries and subadditive classification over a DVR**: over a domain `S`,
   `integralCoboundarySubmonoid G S` consists of nowhere-zero cocycles `b` satisfying
   `b(σ, τ) * a(σ * τ) = a(σ) * (σ • a(τ))` for `a : G → S \ {0}` (`a 1 = 1`). Over a DVR `S` with
   uniformizer `π` (`Irreducible π`), each `r : PaperLib.Group.SubadditiveMap G` defines
   `uniformizerCoboundary π hπ r`. When `G` is finite, every integral coboundary factors uniquely
   as a unit coboundary times `b_r` (`existsUnique_unitCoboundary_mul_uniformizerCoboundary`),
   giving a canonical uniformizer-free isomorphism `integralCoboundaryQuotientMulEquiv` between
   `IntegralCoboundaryQuotient G S` and `Multiplicative (PaperLib.Group.SubadditiveMap G)`.
3. **Normalized DVR `ℤ`-valuation, valuation subadditive maps, and bounded-defect cofactors**:
   `PaperLib.IsDiscreteValuationRing.dvrVal S : Lˣ → ℤ` extends `IsDiscreteValuationRing.addVal S`
   and satisfies `dvrVal_toFun_add_inv_eq`. Every nowhere-zero `f : WeakTwoCocycle G S` induces
   `f.valuationSubadditiveMap hf : PaperLib.Group.SubadditiveMap G`, integral cofactor
   `f.valuationCofactor π hπ hf` (`f * h₀ = b_{r_f}`), and fraction-field ceiling-half cofactor
   `f.ceilHalfCofactor hGL π hπ hf` (`f * h₁ = b_{(r_f)_/}`) with diagonal valuations in `{0, 1}`.

## Main definitions

* `PaperLib.Algebra.WeakTwoCocycle.unitCoboundary`,
  `PaperLib.Algebra.WeakTwoCocycle.unitCoboundarySubmonoid`,
  `PaperLib.Algebra.WeakTwoCocycle.unitCoboundarySubgroup`,
  `PaperLib.Algebra.WeakTwoCocycle.CohomologyMonoid`,
  `PaperLib.Algebra.WeakTwoCocycle.mkCohomology`: normalized unit coboundaries and weak second
  cohomology monoid.
* `PaperLib.Algebra.WeakCrossedProduct.coboundaryAlgEquiv`: coboundary `K`-algebra equivalence.
* `PaperLib.Algebra.WeakTwoCocycle.nonzeroSubmonoid`,
  `PaperLib.Algebra.WeakTwoCocycle.integralCoboundarySubmonoid`,
  `PaperLib.Algebra.WeakTwoCocycle.uniformizerActionUnit`,
  `PaperLib.Algebra.WeakTwoCocycle.defectPow`,
  `PaperLib.Algebra.WeakTwoCocycle.uniformizerCoboundary`,
  `PaperLib.Algebra.WeakTwoCocycle.IntegralCoboundaryQuotient`,
  `PaperLib.Algebra.WeakTwoCocycle.mkIntegralCoboundaryQuotient`,
  `PaperLib.Algebra.WeakTwoCocycle.integralCoboundaryQuotientMulEquiv`: integral coboundaries,
  uniformizer coboundaries, and the canonical quotient isomorphism.
* `PaperLib.IsDiscreteValuationRing.dvrVal`: normalized discrete `ℤ`-valuation on `Lˣ`.
* `PaperLib.Algebra.WeakTwoCocycle.valuationSubadditiveMap`,
  `PaperLib.Algebra.WeakTwoCocycle.unitPart`,
  `PaperLib.Algebra.WeakTwoCocycle.valuationCofactor`,
  `PaperLib.Algebra.WeakTwoCocycle.ceilHalfCofactor`: diagonal valuation subadditive map and
  integral / ceiling-half cofactors.

## Main results

* `PaperLib.Algebra.WeakTwoCocycle.isUnit_mkCohomology_iff`,
  `PaperLib.Algebra.WeakCrossedProduct.nonempty_algEquiv_of_mkCohomology_eq`: units in weak second
  cohomology and coboundary invariance of weak crossed products.
* `PaperLib.Algebra.WeakTwoCocycle.existsUnique_unitCoboundary_mul_uniformizerCoboundary`,
  `PaperLib.Algebra.WeakTwoCocycle.unitInertialSubgroup_uniformizerCoboundary`,
  `PaperLib.Algebra.WeakTwoCocycle.integralCoboundaryQuotientMulEquiv_mk_uniformizerCoboundary`:
  unique factorization and uniformizer-free classification of DVR integral coboundaries.
* `PaperLib.Algebra.WeakTwoCocycle.dvrVal_toFun_add_inv_eq`,
  `mul_valuationCofactor`, `exists_isUnitValued_mul_eq_uniformizerCoboundary_and_dvrVal_le_one`:
  five-term valuation identity and bounded-defect cofactors.

## References

* Darrell E. Haile, *On crossed product algebras arising from weak cocycles*, Journal of Algebra
  (1982), `doi:10.1016/0021-8693(82)90020-5`.
* Theodora Theohari-Apostolidi, Afroditi Tompoulidou, *On local weak crossed product orders*,
  Colloquium Mathematicum (2014), `doi:10.4064/cm135-1-4`.
* Christopher Wilson, *Constructing the hereditary crossed product order containing a given weak
  crossed product order*, Journal of Algebra and Its Applications (2016),
  `doi:10.1142/s0219498816501139`.
* Irving Reiner, *Maximal Orders*, Oxford University Press (2003),
  `doi:10.1093/oso/9780198526735.001.0001`.
* Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press (1994),
  `doi:10.1017/cbo9781139644136`.
-/

public section

universe u v w

namespace PaperLib.Algebra

open TauCeti

/-! ### 1. Unit coboundaries, weak second cohomology, and coboundary algebra equivalence -/

namespace WeakTwoCocycle

section UnitValuedUnits
variable {G : Type w} {L : Type v} [Monoid G] [CommRing L] [MulSemiringAction G L]

/-- Pointwise projection of `f.IsNonzero` at `(σ, τ)`. -/
theorem IsNonzero.apply {f : WeakTwoCocycle G L} (hf : f.IsNonzero) (σ τ : G) :
    f.toFun σ τ ≠ 0 := f.isNonzero_iff.mp hf σ τ

/-- Pointwise projection of `f.IsUnitValued` at `(σ, τ)`. -/
theorem IsUnitValued.apply {f : WeakTwoCocycle G L} (hf : f.IsUnitValued) (σ τ : G) :
    IsUnit (f.toFun σ τ) := f.isUnitValued_iff.mp hf σ τ

private noncomputable def invOfIsUnitValued (f : WeakTwoCocycle G L) (hf : f.IsUnitValued) :
    WeakTwoCocycle G L where
  toFun σ τ := (↑((hf.apply σ τ).unit)⁻¹ : L)
  map_one_left' _ := by simp
  map_one_right' _ := by simp
  cocycle' σ τ ρ := by
    apply ((hf.apply σ τ).mul (hf.apply (σ * τ) ρ)).mul_left_cancel
    have h1 : f.toFun σ τ * f.toFun (σ * τ) ρ *
        ((↑((hf.apply σ τ).unit)⁻¹ : L) * (↑((hf.apply (σ * τ) ρ).unit)⁻¹ : L)) = 1 := by
      linear_combination (f.toFun (σ * τ) ρ * (↑((hf.apply (σ * τ) ρ).unit)⁻¹ : L)) *
        (hf.apply σ τ).mul_val_inv + (hf.apply (σ * τ) ρ).mul_val_inv
    have h2 : f.toFun σ τ * f.toFun (σ * τ) ρ *
        (σ • (↑((hf.apply τ ρ).unit)⁻¹ : L) * (↑((hf.apply σ (τ * ρ)).unit)⁻¹ : L)) = 1 := by
      have hτ : (σ • f.toFun τ ρ) * (σ • (↑((hf.apply τ ρ).unit)⁻¹ : L)) = 1 := by
        rw [← smul_mul', (hf.apply τ ρ).mul_val_inv, smul_one]
      rw [f.cocycle σ τ ρ]
      linear_combination (f.toFun σ (τ * ρ) * (↑((hf.apply σ (τ * ρ)).unit)⁻¹ : L)) * hτ +
        (hf.apply σ (τ * ρ)).mul_val_inv
    exact h1.trans h2.symm

/-- A weak `2`-cocycle is a unit in `WeakTwoCocycle G L` if and only if it is unit-valued. -/
theorem isUnit_iff_isUnitValued (f : WeakTwoCocycle G L) : IsUnit f ↔ f.IsUnitValued := by
  refine ⟨fun ⟨u, hu⟩ ↦ f.isUnitValued_iff.mpr fun σ τ ↦ ?_, fun hf ↦ ?_⟩
  · have h1 : (u.val * u.inv).toFun σ τ = 1 := by rw [u.val_inv]; rfl
    exact hu ▸ IsUnit.of_mul_eq_one _ h1
  · exact ⟨⟨f, invOfIsUnitValued f hf, WeakTwoCocycle.ext (funext₂ fun σ τ ↦
      (hf.apply σ τ).mul_val_inv), WeakTwoCocycle.ext (funext₂ fun σ τ ↦
      (hf.apply σ τ).val_inv_mul)⟩, rfl⟩
end UnitValuedUnits

section UnitCoboundary
variable {G : Type w} {L : Type v} [Group G] [CommRing L] [MulSemiringAction G L]

/-- The normalized **unit `2`-coboundary** `b_a : WeakTwoCocycle G L` attached to `a : G → Lˣ`
(`a 1 = 1`), with `b_a(σ, τ) = a(σ) * (σ • a(τ)) * a(σ * τ)⁻¹`. -/
def unitCoboundary (a : G → Lˣ) (ha : a 1 = 1) : WeakTwoCocycle G L where
  toFun σ τ := (a σ : L) * (σ • (a τ : L)) * (↑(a (σ * τ))⁻¹ : L)
  map_one_left' _ := by simp [ha]
  map_one_right' _ := by simp [ha]
  cocycle' σ τ ρ := by
    have hτ : (σ • (↑(a (τ * ρ))⁻¹ : L)) * (σ • (a (τ * ρ) : L)) = 1 := by
      rw [← smul_mul', Units.inv_mul, smul_one]
    have hστ : (↑(a (σ * τ))⁻¹ : L) * (a (σ * τ) : L) = 1 := Units.inv_mul (a (σ * τ))
    rw [smul_mul', smul_mul', mul_smul, mul_assoc σ τ ρ]
    linear_combination
      (a σ : L) * (σ • (a τ : L)) * (σ • (τ • (a ρ : L))) * (↑(a (σ * (τ * ρ)))⁻¹ : L) * hστ -
        (a σ : L) * (σ • (a τ : L)) * (σ • (τ • (a ρ : L))) * (↑(a (σ * (τ * ρ)))⁻¹ : L) * hτ

theorem unitCoboundary_def (a : G → Lˣ) (ha : a 1 = 1) :
    (unitCoboundary a ha).toFun =
      fun σ τ ↦ (a σ : L) * (σ • (a τ : L)) * (↑(a (σ * τ))⁻¹ : L) := (rfl)

@[simp, grind =] theorem unitCoboundary_toFun (a : G → Lˣ) (ha : a 1 = 1) (σ τ : G) :
    (unitCoboundary a ha).toFun σ τ = (a σ : L) * (σ • (a τ : L)) * (↑(a (σ * τ))⁻¹ : L) := (rfl)

/-- Every unit coboundary is unit-valued. -/
@[simp] theorem isUnitValued_unitCoboundary (a : G → Lˣ) (ha : a 1 = 1) :
    (unitCoboundary a ha).IsUnitValued :=
  (isUnitValued_iff _).mpr fun σ τ ↦
    ((a σ).isUnit.mul ((a τ).isUnit.map (MulSemiringAction.toRingHom G L σ))).mul
      (a (σ * τ))⁻¹.isUnit

@[simp] theorem unitCoboundary_one (ha : (1 : G → Lˣ) 1 = 1) :
    unitCoboundary (1 : G → Lˣ) ha = 1 := by ext; simp

@[simp] theorem unitCoboundary_mul (a₁ a₂ : G → Lˣ) (ha₁ : a₁ 1 = 1) (ha₂ : a₂ 1 = 1)
    (ha₁₂ : (a₁ * a₂) 1 = 1) :
    unitCoboundary (a₁ * a₂) ha₁₂ = unitCoboundary a₁ ha₁ * unitCoboundary a₂ ha₂ := by
  ext σ τ; simp only [unitCoboundary_toFun, Pi.mul_apply, Units.val_mul, smul_mul', mul_inv_rev,
    toFun_mul]; ring

/-- Multiplicative inversion law `b_a * b_{a⁻¹} = 1` for unit coboundaries. -/
theorem unitCoboundary_inv (a : G → Lˣ) (ha : a 1 = 1) (ha' : a⁻¹ 1 = 1) :
    unitCoboundary a ha * unitCoboundary a⁻¹ ha' = 1 := by
  ext σ τ; simp only [toFun_mul, toFun_one, unitCoboundary_toFun, Pi.inv_apply, inv_inv]
  have h1 : (a σ : L) * (↑(a σ)⁻¹ : L) = 1 := Units.mul_inv (a σ)
  have h2 : (σ • (a τ : L)) * (σ • (↑(a τ)⁻¹ : L)) = 1 := by
    rw [← smul_mul', Units.mul_inv, smul_one]
  have h3 : (↑(a (σ * τ))⁻¹ : L) * (a (σ * τ) : L) = 1 := Units.inv_mul (a (σ * τ))
  linear_combination ((σ • (a τ : L)) * (σ • (↑(a τ)⁻¹ : L)) * ((↑(a (σ * τ))⁻¹ : L) *
    (a (σ * τ) : L))) * h1 + ((↑(a (σ * τ))⁻¹ : L) * (a (σ * τ) : L)) * h2 + h3

variable (G L) in
/-- The submonoid `B²(G, Lˣ) ⊆ Z²_w(G, L)` of normalized unit `2`-coboundaries. -/
def unitCoboundarySubmonoid : Submonoid (WeakTwoCocycle G L) where
  carrier := {b | ∃ (a : G → Lˣ) (ha : a 1 = 1), b = unitCoboundary a ha}
  one_mem' := ⟨1, rfl, (unitCoboundary_one rfl).symm⟩
  mul_mem' := by
    rintro _ _ ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, rfl⟩
    exact ⟨a₁ * a₂, by simp [ha₁, ha₂], (unitCoboundary_mul a₁ a₂ ha₁ ha₂ _).symm⟩

theorem unitCoboundarySubmonoid_def : (unitCoboundarySubmonoid G L : Set (WeakTwoCocycle G L)) =
    {b | ∃ (a : G → Lˣ) (ha : a 1 = 1), b = unitCoboundary a ha} := (rfl)

@[grind =] theorem mem_unitCoboundarySubmonoid_iff {b : WeakTwoCocycle G L} :
    b ∈ unitCoboundarySubmonoid G L ↔
      ∃ (a : G → Lˣ) (ha : a 1 = 1), b = unitCoboundary a ha := Iff.rfl

/-- Every normalized unit coboundary belongs to `unitCoboundarySubmonoid G L`. -/
@[simp] theorem unitCoboundary_mem_unitCoboundarySubmonoid (a : G → Lˣ) (ha : a 1 = 1) :
    unitCoboundary a ha ∈ unitCoboundarySubmonoid G L := ⟨a, ha, rfl⟩

/-- Every cocycle in `unitCoboundarySubmonoid G L` is unit-valued. -/
theorem isUnitValued_of_mem_unitCoboundarySubmonoid {b : WeakTwoCocycle G L}
    (hb : b ∈ unitCoboundarySubmonoid G L) : b.IsUnitValued := by
  obtain ⟨a, ha, rfl⟩ := hb; exact isUnitValued_unitCoboundary a ha

/-- `b ∈ unitCoboundarySubmonoid G L` iff `b(σ, τ) = a(σ) * (σ • a(τ)) * a(σ * τ)⁻¹` for some
(unnormalized) `a : G → Lˣ`, since evaluating at `(1, 1)` forces `a 1 = 1`. -/
theorem mem_unitCoboundarySubmonoid_iff_exists {b : WeakTwoCocycle G L} :
    b ∈ unitCoboundarySubmonoid G L ↔
      ∃ a : G → Lˣ, ∀ σ τ : G,
        b.toFun σ τ = (a σ : L) * (σ • (a τ : L)) * (↑(a (σ * τ))⁻¹ : L) := by
  refine ⟨fun ⟨a, _, hb⟩ ↦ ⟨a, fun σ τ ↦ hb ▸ rfl⟩, fun ⟨a, hb⟩ ↦ ?_⟩
  have ha : a 1 = 1 := Units.ext <| by
    have h11 := hb 1 1
    rw [b.toFun_one_left, one_smul, mul_one, mul_assoc, Units.mul_inv, mul_one] at h11
    exact h11.symm
  exact ⟨a, ha, WeakTwoCocycle.ext (funext₂ hb)⟩

variable (G L) in
/-- The subgroup `B²(G, Lˣ) ≤ (WeakTwoCocycle G L)ˣ` of normalized unit `2`-coboundaries. -/
def unitCoboundarySubgroup : Subgroup (WeakTwoCocycle G L)ˣ where
  carrier := {u : (WeakTwoCocycle G L)ˣ | (u : WeakTwoCocycle G L) ∈ unitCoboundarySubmonoid G L}
  one_mem' := (unitCoboundarySubmonoid G L).one_mem
  mul_mem' hu₁ hu₂ := (unitCoboundarySubmonoid G L).mul_mem hu₁ hu₂
  inv_mem' {u} hu := by
    obtain ⟨a, ha, hau⟩ := hu
    have ha' : a⁻¹ 1 = 1 := by simp [ha]
    refine ⟨a⁻¹, ha', ?_⟩
    calc (↑u⁻¹ : WeakTwoCocycle G L)
        = ((↑u⁻¹ : WeakTwoCocycle G L) * (u : WeakTwoCocycle G L)) * unitCoboundary a⁻¹ ha' := by
          rw [hau, mul_assoc, unitCoboundary_inv, mul_one]
      _ = unitCoboundary a⁻¹ ha' := by rw [Units.inv_mul, one_mul]

theorem unitCoboundarySubgroup_def : (unitCoboundarySubgroup G L : Set (WeakTwoCocycle G L)ˣ) =
    {u : (WeakTwoCocycle G L)ˣ | (u : WeakTwoCocycle G L) ∈ unitCoboundarySubmonoid G L} := (rfl)

@[simp, grind =] theorem mem_unitCoboundarySubgroup_iff {u : (WeakTwoCocycle G L)ˣ} :
    u ∈ unitCoboundarySubgroup G L ↔ (u : WeakTwoCocycle G L) ∈ unitCoboundarySubmonoid G L :=
  Iff.rfl

/-- Multiplying a weak `2`-cocycle by a unit coboundary preserves its unit inertial subgroup. -/
theorem unitInertialSubgroup_mul_of_mem_unitCoboundarySubmonoid {c : WeakTwoCocycle G L}
    (hc : c ∈ unitCoboundarySubmonoid G L) (f : WeakTwoCocycle G L) :
    (c * f).unitInertialSubgroup = f.unitInertialSubgroup := by
  rw [unitInertialSubgroup_mul,
    (unitInertialSubgroup_eq_top_iff c).mpr (isUnitValued_of_mem_unitCoboundarySubmonoid hc),
    top_inf_eq]

/-- Over a domain `L`, multiplying by a unit coboundary preserves `inertialSubgroup`. -/
theorem inertialSubgroup_mul_of_mem_unitCoboundarySubmonoid [IsDomain L] {c : WeakTwoCocycle G L}
    (hc : c ∈ unitCoboundarySubmonoid G L) (f : WeakTwoCocycle G L) :
    (c * f).inertialSubgroup = f.inertialSubgroup := by
  have hc0 := (isUnitValued_of_mem_unitCoboundarySubmonoid hc).isNonzero
  ext σ; simp [hc0.apply σ σ⁻¹]

variable (G L) in
/-- Multiplicative congruence on `WeakTwoCocycle G L` modulo `unitCoboundarySubgroup G L`. -/
def cohomologyCon : Con (WeakTwoCocycle G L) where
  r f₁ f₂ := ∃ u : unitCoboundarySubgroup G L, (u.1 : WeakTwoCocycle G L) * f₁ = f₂
  iseqv :=
    { refl := fun f ↦ ⟨1, one_mul f⟩
      symm := fun {_ _} ⟨u, hu⟩ ↦ ⟨u⁻¹, by
        rw [← hu, ← mul_assoc]; change (↑(u⁻¹.1 * u.1) : WeakTwoCocycle G L) * _ = _; simp⟩
      trans := fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ ⟨u₂ * u₁, by
        change ((u₂.1 : WeakTwoCocycle G L) * (u₁.1 : WeakTwoCocycle G L)) * _ = _
        rw [mul_assoc, hu₁, hu₂]⟩ }
  mul' := fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ ⟨u₁ * u₂, by
    change ((u₁.1 : WeakTwoCocycle G L) * (u₂.1 : WeakTwoCocycle G L)) * _ = _
    rw [mul_mul_mul_comm, hu₁, hu₂]⟩

variable (G L) in
/-- The **weak second cohomology monoid** `M²(G, L) = Z²_w(G, L) / B²(G, Lˣ)`. -/
structure CohomologyMonoid where
  /-- Construct a cohomology class from the underlying congruence quotient. -/
  ofQuot ::
  /-- The underlying element of `(cohomologyCon G L).Quotient`. -/
  toQuot : (cohomologyCon G L).Quotient

/-- Commutative monoid structure on `CohomologyMonoid G L` induced by pointwise multiplication. -/
instance : CommMonoid (CohomologyMonoid G L) :=
  Equiv.commMonoid ⟨CohomologyMonoid.toQuot, CohomologyMonoid.ofQuot, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The quotient monoid homomorphism `Z²_w(G, L) →* M²(G, L)`. -/
def mkCohomology : WeakTwoCocycle G L →* CohomologyMonoid G L :=
  ⟨⟨fun f ↦ ⟨(cohomologyCon G L).mk' f⟩, rfl⟩, fun _ _ ↦ rfl⟩

/-- `mkCohomology` is surjective. -/
theorem mkCohomology_surjective : Function.Surjective (mkCohomology (G := G) (L := L)) :=
  fun ⟨q⟩ ↦ let ⟨f, hf⟩ := Con.mk'_surjective q; ⟨f, congrArg CohomologyMonoid.ofQuot hf⟩

/-- Equality of cohomology classes in `CohomologyMonoid G L`. -/
theorem mkCohomology_eq_iff {f₁ f₂ : WeakTwoCocycle G L} :
    mkCohomology f₁ = mkCohomology f₂ ↔
      ∃ u : unitCoboundarySubgroup G L, (u.1 : WeakTwoCocycle G L) * f₁ = f₂ :=
  ⟨fun h ↦ (Con.eq (c := cohomologyCon G L)).mp (congrArg CohomologyMonoid.toQuot h),
    fun h ↦ congrArg CohomologyMonoid.ofQuot ((Con.eq (c := cohomologyCon G L)).mpr h)⟩

/-- Submonoid form of `mkCohomology_eq_iff`. -/
theorem mkCohomology_eq_iff_mem_unitCoboundarySubmonoid {f₁ f₂ : WeakTwoCocycle G L} :
    mkCohomology f₁ = mkCohomology f₂ ↔ ∃ c ∈ unitCoboundarySubmonoid G L, c * f₁ = f₂ := by
  rw [mkCohomology_eq_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨(u.1 : WeakTwoCocycle G L), u.2, hu⟩, fun ⟨c, hc, hcf⟩ ↦ ?_⟩
  obtain ⟨u, rfl⟩ :=
    (isUnit_iff_isUnitValued c).mpr (isUnitValued_of_mem_unitCoboundarySubmonoid hc)
  exact ⟨⟨u, hc⟩, hcf⟩

/-- `mkCohomology f` is a unit in `CohomologyMonoid G L` iff `f` is unit-valued. -/
@[simp] theorem isUnit_mkCohomology_iff (f : WeakTwoCocycle G L) :
    IsUnit (mkCohomology f) ↔ f.IsUnitValued := by
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun hf ↦ ((isUnit_iff_isUnitValued f).mpr hf).map mkCohomology⟩
  obtain ⟨g, hg⟩ := mkCohomology_surjective (↑v⁻¹ : CohomologyMonoid G L)
  have h1 : mkCohomology 1 = mkCohomology (f * g) := by
    rw [map_one, map_mul, ← hv, hg, Units.mul_inv]
  obtain ⟨u, hu⟩ := mkCohomology_eq_iff.mp h1; rw [mul_one] at hu
  exact (isUnit_iff_isUnitValued f).mp (isUnit_of_mul_isUnit_left (hu ▸ u.1.isUnit))
end UnitCoboundary
end WeakTwoCocycle

namespace WeakCrossedProduct
section CoboundaryAlgEquiv
variable (K : Type u) {L : Type v} {G : Type w}
  [CommSemiring K] [CommRing L] [Algebra K L] [Group G]
  [MulSemiringAction G L] [SMulCommClass G K L]

private noncomputable def toCoboundaryAlgHom (a : G → Lˣ) (ha : a 1 = 1)
    (f : WeakTwoCocycle G L) :
    WeakCrossedProduct K L G (WeakTwoCocycle.unitCoboundary a ha * f) →ₐ[K]
      WeakCrossedProduct K L G f :=
  lift (inc K f) (fun σ ↦ (a σ : L) • basis K f σ)
    (fun σ x ↦ by
      rw [smul_mul_assoc, basis_mul_inc, ← smul_def, smul_smul, mul_comm (a σ : L),
        ← smul_smul, smul_def])
    (fun σ τ ↦ by
      rw [smul_basis_mul_smul_basis, ← smul_def, smul_smul, WeakTwoCocycle.toFun_mul,
        WeakTwoCocycle.unitCoboundary_toFun]; congr 1
      linear_combination -(a σ : L) * (σ • (a τ : L)) * f.toFun σ τ * Units.inv_mul (a (σ * τ)))
    (by rw [ha, Units.val_one, one_smul, basis_one])

private noncomputable def fromCoboundaryAlgHom (a : G → Lˣ) (ha : a 1 = 1)
    (f : WeakTwoCocycle G L) :
    WeakCrossedProduct K L G f →ₐ[K]
      WeakCrossedProduct K L G (WeakTwoCocycle.unitCoboundary a ha * f) :=
  lift (inc K (WeakTwoCocycle.unitCoboundary a ha * f))
    (fun σ ↦ (↑(a σ)⁻¹ : L) • basis K (WeakTwoCocycle.unitCoboundary a ha * f) σ)
    (fun σ x ↦ by
      rw [smul_mul_assoc, basis_mul_inc, ← smul_def, smul_smul, mul_comm (↑(a σ)⁻¹ : L),
        ← smul_smul, smul_def])
    (fun σ τ ↦ by
      rw [smul_basis_mul_smul_basis, ← smul_def, smul_smul, WeakTwoCocycle.toFun_mul,
        WeakTwoCocycle.unitCoboundary_toFun]; congr 1
      have h2 : (σ • (↑(a τ)⁻¹ : L)) * (σ • (a τ : L)) = 1 := by
        rw [← smul_mul', Units.inv_mul, smul_one]
      linear_combination ((σ • (↑(a τ)⁻¹ : L)) * (σ • (a τ : L)) *
        (f.toFun σ τ * (↑(a (σ * τ))⁻¹ : L))) * Units.inv_mul (a σ) +
        (f.toFun σ τ * (↑(a (σ * τ))⁻¹ : L)) * h2)
    (by simp [ha])

/-- **Coboundary invariance of weak crossed products:** `K`-algebra isomorphism
`WeakCrossedProduct K L G (unitCoboundary a ha * f) ≃ₐ[K] WeakCrossedProduct K L G f` fixing `L`
and sending `u'_σ ↦ a(σ) • u_σ`. -/
noncomputable def coboundaryAlgEquiv (a : G → Lˣ) (ha : a 1 = 1) (f : WeakTwoCocycle G L) :
    WeakCrossedProduct K L G (WeakTwoCocycle.unitCoboundary a ha * f) ≃ₐ[K]
      WeakCrossedProduct K L G f :=
  AlgEquiv.ofAlgHom (toCoboundaryAlgHom K a ha f) (fromCoboundaryAlgHom K a ha f)
    (algHom_ext (fun _ ↦ by simp [toCoboundaryAlgHom, fromCoboundaryAlgHom]) fun σ ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, fromCoboundaryAlgHom, lift_basis]
      rw [smul_def, map_mul, toCoboundaryAlgHom, lift_inc, lift_basis, ← smul_def, smul_smul,
        Units.inv_mul, one_smul])
    (algHom_ext (fun _ ↦ by simp [toCoboundaryAlgHom, fromCoboundaryAlgHom]) fun σ ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, toCoboundaryAlgHom, lift_basis]
      rw [smul_def, map_mul, fromCoboundaryAlgHom, lift_inc, lift_basis, ← smul_def, smul_smul,
        Units.mul_inv, one_smul])

@[simp] theorem coboundaryAlgEquiv_basis (a : G → Lˣ) (ha : a 1 = 1) (f : WeakTwoCocycle G L)
    (σ : G) : coboundaryAlgEquiv K a ha f (basis K (WeakTwoCocycle.unitCoboundary a ha * f) σ) =
      (a σ : L) • basis K f σ := by
  change toCoboundaryAlgHom K a ha f _ = _; rw [toCoboundaryAlgHom, lift_basis]

@[simp] theorem coboundaryAlgEquiv_inc (a : G → Lˣ) (ha : a 1 = 1) (f : WeakTwoCocycle G L)
    (x : L) : coboundaryAlgEquiv K a ha f (inc K (WeakTwoCocycle.unitCoboundary a ha * f) x) =
      inc K f x := by
  change toCoboundaryAlgHom K a ha f _ = _; rw [toCoboundaryAlgHom, lift_inc]

@[simp] theorem coboundaryAlgEquiv_smul (a : G → Lˣ) (ha : a 1 = 1) (f : WeakTwoCocycle G L)
    (x : L) (z : WeakCrossedProduct K L G (WeakTwoCocycle.unitCoboundary a ha * f)) :
    coboundaryAlgEquiv K a ha f (x • z) = x • coboundaryAlgEquiv K a ha f z := by
  rw [smul_def, map_mul, coboundaryAlgEquiv_inc, ← smul_def]

@[simp] theorem coboundaryAlgEquiv_symm_basis (a : G → Lˣ) (ha : a 1 = 1) (f : WeakTwoCocycle G L)
    (σ : G) : (coboundaryAlgEquiv K a ha f).symm (basis K f σ) =
      (↑(a σ)⁻¹ : L) • basis K (WeakTwoCocycle.unitCoboundary a ha * f) σ := by
  change fromCoboundaryAlgHom K a ha f _ = _; rw [fromCoboundaryAlgHom, lift_basis]

@[simp] theorem coboundaryAlgEquiv_symm_inc (a : G → Lˣ) (ha : a 1 = 1) (f : WeakTwoCocycle G L)
    (x : L) : (coboundaryAlgEquiv K a ha f).symm (inc K f x) =
      inc K (WeakTwoCocycle.unitCoboundary a ha * f) x := by
  change fromCoboundaryAlgHom K a ha f _ = _; rw [fromCoboundaryAlgHom, lift_inc]

@[simp] theorem coboundaryAlgEquiv_symm_smul (a : G → Lˣ) (ha : a 1 = 1) (f : WeakTwoCocycle G L)
    (x : L) (z : WeakCrossedProduct K L G f) :
    (coboundaryAlgEquiv K a ha f).symm (x • z) = x • (coboundaryAlgEquiv K a ha f).symm z := by
  rw [smul_def, map_mul, coboundaryAlgEquiv_symm_inc, ← smul_def]

/-- Cohomologous weak `2`-cocycles define isomorphic `K`-algebras. -/
theorem nonempty_algEquiv_of_mkCohomology_eq {f₁ f₂ : WeakTwoCocycle G L}
    (h : WeakTwoCocycle.mkCohomology f₁ = WeakTwoCocycle.mkCohomology f₂) :
    Nonempty (WeakCrossedProduct K L G f₁ ≃ₐ[K] WeakCrossedProduct K L G f₂) := by
  obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ :=
    WeakTwoCocycle.mkCohomology_eq_iff_mem_unitCoboundarySubmonoid.mp h
  exact ⟨(coboundaryAlgEquiv K a ha f₁).symm⟩
end CoboundaryAlgEquiv
end WeakCrossedProduct

/-! ### 2. Integral coboundary monoid, uniformizer coboundaries, and subadditive quotient -/

namespace WeakTwoCocycle
section IntegralCoboundary
variable (G : Type w) (S : Type v) [Group G] [CommRing S] [IsDomain S] [MulSemiringAction G S]

/-- The submonoid `Z²(G, S \ {0}) ⊆ Z²_w(G, S)` of nowhere-zero normalized weak `2`-cocycles. -/
def nonzeroSubmonoid : Submonoid (WeakTwoCocycle G S) :=
  ⟨⟨{f | f.IsNonzero}, (·.mul ·)⟩, isNonzero_one⟩

theorem nonzeroSubmonoid_def :
    (nonzeroSubmonoid G S : Set (WeakTwoCocycle G S)) = {f | f.IsNonzero} := (rfl)

variable {G S} in
@[simp, grind =] theorem mem_nonzeroSubmonoid_iff {f : WeakTwoCocycle G S} :
    f ∈ nonzeroSubmonoid G S ↔ f.IsNonzero := Iff.rfl

/-- The **integral coboundary submonoid** `B²(G, S \ {0}) ⊆ Z²_w(G, S)` of nowhere-zero cocycles `b`
satisfying `b(σ, τ) * a(σ * τ) = a(σ) * (σ • a(τ))` for some `a : G → S \ {0}` with `a 1 = 1`. -/
def integralCoboundarySubmonoid : Submonoid (WeakTwoCocycle G S) where
  carrier := {b | b.IsNonzero ∧ ∃ a : G → S, a 1 = 1 ∧ (∀ σ, a σ ≠ 0) ∧
    ∀ σ τ, b.toFun σ τ * a (σ * τ) = a σ * (σ • a τ)}
  one_mem' := ⟨isNonzero_one, fun _ ↦ 1, rfl, fun _ ↦ one_ne_zero, fun _ _ ↦ by simp⟩
  mul_mem' := by
    rintro b₁ b₂ ⟨hb₁, a₁, ha₁_1, ha₁_0, hab₁⟩ ⟨hb₂, a₂, ha₂_1, ha₂_0, hab₂⟩
    refine ⟨hb₁.mul hb₂, fun σ ↦ a₁ σ * a₂ σ, by dsimp only; rw [ha₁_1, ha₂_1, mul_one],
      fun σ ↦ mul_ne_zero (ha₁_0 σ) (ha₂_0 σ), fun σ τ ↦ ?_⟩
    rw [toFun_mul, smul_mul']
    linear_combination (b₂.toFun σ τ * a₂ (σ * τ)) * hab₁ σ τ + (a₁ σ * (σ • a₁ τ)) * hab₂ σ τ

theorem integralCoboundarySubmonoid_def :
    (integralCoboundarySubmonoid G S : Set (WeakTwoCocycle G S)) =
      {b | b.IsNonzero ∧ ∃ a : G → S, a 1 = 1 ∧ (∀ σ, a σ ≠ 0) ∧
        ∀ σ τ, b.toFun σ τ * a (σ * τ) = a σ * (σ • a τ)} := (rfl)

variable {G S}

@[grind =] theorem mem_integralCoboundarySubmonoid_iff {b : WeakTwoCocycle G S} :
    b ∈ integralCoboundarySubmonoid G S ↔ b.IsNonzero ∧ ∃ a : G → S, a 1 = 1 ∧ (∀ σ, a σ ≠ 0) ∧
      ∀ σ τ, b.toFun σ τ * a (σ * τ) = a σ * (σ • a τ) := Iff.rfl

/-- Every normalized unit coboundary over `S` belongs to `integralCoboundarySubmonoid G S`. -/
theorem unitCoboundarySubmonoid_le_integralCoboundarySubmonoid :
    unitCoboundarySubmonoid G S ≤ integralCoboundarySubmonoid G S := by
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨(isUnitValued_unitCoboundary a ha).isNonzero, fun σ ↦ (a σ : S),
    by simp [ha], fun σ ↦ (a σ).ne_zero, fun σ τ ↦ ?_⟩
  rw [unitCoboundary_toFun, mul_assoc (_ * _), Units.inv_mul, mul_one]

/-- Every integral coboundary over `S` is nowhere-zero. -/
theorem integralCoboundarySubmonoid_le_nonzeroSubmonoid :
    integralCoboundarySubmonoid G S ≤ nonzeroSubmonoid G S := fun _ hb ↦ hb.1

private lemma cocycle_of_coboundary_eq {b : G → G → S} {a : G → S} (ha : ∀ g, a g ≠ 0)
    (hb : ∀ σ τ, b σ τ * a (σ * τ) = a σ * (σ • a τ)) (σ τ ρ : G) :
    b σ τ * b (σ * τ) ρ = σ • b τ ρ * b σ (τ * ρ) := by
  apply mul_right_cancel₀ (ha (σ * τ * ρ))
  calc b σ τ * b (σ * τ) ρ * a (σ * τ * ρ)
      = (b σ τ * a (σ * τ)) * ((σ * τ) • a ρ) := by rw [mul_assoc, hb (σ * τ) ρ, ← mul_assoc]
    _ = a σ * (σ • (a τ * (τ • a ρ))) := by rw [hb σ τ, mul_assoc, mul_smul, ← smul_mul']
    _ = (σ • b τ ρ) * (a σ * (σ • a (τ * ρ))) := by rw [← hb τ ρ, smul_mul', mul_left_comm]
    _ = σ • b τ ρ * b σ (τ * ρ) * a (σ * τ * ρ) := by
        rw [← hb σ (τ * ρ), ← mul_assoc (σ • b τ ρ), mul_assoc σ τ ρ]

variable (G S) in
/-- Congruence relation on `integralCoboundarySubmonoid G S` modulo `unitCoboundarySubgroup G S`. -/
def integralCoboundaryCon : Con (integralCoboundarySubmonoid G S) where
  r b₁ b₂ := ∃ u : unitCoboundarySubgroup G S, (u.1 : WeakTwoCocycle G S) * b₁.1 = b₂.1
  iseqv :=
    { refl := fun b ↦ ⟨1, one_mul b.1⟩
      symm := fun {_ _} ⟨u, hu⟩ ↦ ⟨u⁻¹, by
        rw [← hu, ← mul_assoc]; change (↑(u⁻¹.1 * u.1) : WeakTwoCocycle G S) * _ = _; simp⟩
      trans := fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ ⟨u₂ * u₁, by
        change ((u₂.1 : WeakTwoCocycle G S) * (u₁.1 : WeakTwoCocycle G S)) * _ = _
        rw [mul_assoc, hu₁, hu₂]⟩ }
  mul' := fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ ⟨u₁ * u₂, by
    change ((u₁.1 : WeakTwoCocycle G S) * (u₂.1 : WeakTwoCocycle G S)) * (_ * _) = _ * _
    rw [mul_mul_mul_comm, hu₁, hu₂]⟩

variable (G S) in
/-- The quotient commutative monoid `B²(G, S \ {0}) / B²(G, Sˣ)` of integral coboundaries modulo
unit coboundaries. -/
structure IntegralCoboundaryQuotient where
  /-- Construct an element from the underlying congruence quotient. -/
  ofQuot ::
  /-- The underlying element of `(integralCoboundaryCon G S).Quotient`. -/
  toQuot : (integralCoboundaryCon G S).Quotient

/-- Commutative monoid structure on `IntegralCoboundaryQuotient G S`. -/
instance : CommMonoid (IntegralCoboundaryQuotient G S) :=
  Equiv.commMonoid
    ⟨IntegralCoboundaryQuotient.toQuot, IntegralCoboundaryQuotient.ofQuot, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma toQuot_mul (x y : IntegralCoboundaryQuotient G S) :
    (x * y).toQuot = x.toQuot * y.toQuot := rfl

/-- The canonical quotient monoid homomorphism
`integralCoboundarySubmonoid G S →* IntegralCoboundaryQuotient G S`. -/
def mkIntegralCoboundaryQuotient :
    integralCoboundarySubmonoid G S →* IntegralCoboundaryQuotient G S :=
  ⟨⟨fun b ↦ ⟨(integralCoboundaryCon G S).mk' b⟩, rfl⟩, fun _ _ ↦ rfl⟩

private lemma toQuot_mkIntegralCoboundaryQuotient (b : integralCoboundarySubmonoid G S) :
    (mkIntegralCoboundaryQuotient b).toQuot = (integralCoboundaryCon G S).mk' b := rfl

/-- Surjectivity of `mkIntegralCoboundaryQuotient`. -/
theorem mkIntegralCoboundaryQuotient_surjective :
    Function.Surjective (mkIntegralCoboundaryQuotient (G := G) (S := S)) :=
  fun ⟨q⟩ ↦ let ⟨b, hb⟩ := Con.mk'_surjective q; ⟨b, congrArg IntegralCoboundaryQuotient.ofQuot hb⟩

/-- Equality in `IntegralCoboundaryQuotient G S`. -/
theorem mkIntegralCoboundaryQuotient_eq_iff {b₁ b₂ : integralCoboundarySubmonoid G S} :
    mkIntegralCoboundaryQuotient b₁ = mkIntegralCoboundaryQuotient b₂ ↔
      ∃ u : unitCoboundarySubgroup G S, (u.1 : WeakTwoCocycle G S) * b₁.1 = b₂.1 :=
  ⟨fun h ↦ (Con.eq (c := integralCoboundaryCon G S)).mp
      (congrArg IntegralCoboundaryQuotient.toQuot h),
    fun h ↦ congrArg IntegralCoboundaryQuotient.ofQuot
      ((Con.eq (c := integralCoboundaryCon G S)).mpr h)⟩
end IntegralCoboundary

section IntegralCoboundaryFractionRing
variable {G : Type w} {S : Type v} {L : Type*}
  [Group G] [CommRing S] [IsDomain S] [MulSemiringAction G S]
  [Field L] [Algebra S L] [IsFractionRing S L] [MulSemiringAction G L]

/-- Over a fraction field `L` of `S` with compatible `G`-action `hGL`, `b` lies in
`integralCoboundarySubmonoid G S` iff `b` is nowhere-zero and equals
`a(σ) * (σ • a(τ)) * a(σ * τ)⁻¹` in `L` for some `a : G → S \ {0}` with `a 1 = 1`. -/
theorem mem_integralCoboundarySubmonoid_iff_fractionRing
    (hGL : ∀ (σ : G) (s : S), algebraMap S L (σ • s) = σ • algebraMap S L s)
    {b : WeakTwoCocycle G S} :
    b ∈ integralCoboundarySubmonoid G S ↔
      b.IsNonzero ∧ ∃ a : G → S, a 1 = 1 ∧ (∀ σ, a σ ≠ 0) ∧
        ∀ σ τ, algebraMap S L (b.toFun σ τ) =
          algebraMap S L (a σ) * (σ • algebraMap S L (a τ)) * (algebraMap S L (a (σ * τ)))⁻¹ := by
  rw [mem_integralCoboundarySubmonoid_iff]
  refine and_congr_right fun _ ↦ exists_congr fun a ↦ and_congr_right fun _ ↦
    and_congr_right fun ha0 ↦ forall₂_congr fun σ τ ↦ ?_
  have haL : algebraMap S L (a (σ * τ)) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (ha0 _))
  rw [eq_mul_inv_iff_mul_eq₀ haL, ← hGL, ← map_mul, ← map_mul,
    (IsFractionRing.injective S L).eq_iff]

/-- Every integral coboundary over `S` pulls back to a unit coboundary over `L`. -/
theorem comap_mem_unitCoboundarySubmonoid
    (hGL : ∀ (σ : G) (s : S), algebraMap S L (σ • s) = σ • algebraMap S L s)
    {b : WeakTwoCocycle G S} (hb : b ∈ integralCoboundarySubmonoid G S) :
    b.comap (MonoidHom.id G) (algebraMap S L) hGL ∈ unitCoboundarySubmonoid G L := by
  obtain ⟨_, a, ha1, ha0, hab⟩ := (mem_integralCoboundarySubmonoid_iff_fractionRing hGL).mp hb
  let aL : G → Lˣ := fun σ ↦ Units.mk0 (algebraMap S L (a σ))
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (ha0 σ)))
  exact ⟨aL, Units.ext (by simp [aL, ha1]), WeakTwoCocycle.ext (funext₂ fun σ τ ↦ by
    simp [aL, hab σ τ])⟩
end IntegralCoboundaryFractionRing

section DefectPow
variable {G : Type w} {S : Type v} [MulOneClass G] [Monoid S]
/-- The uniformizer-power defect map `ε_r(σ, τ) = π ^ r.defect σ τ`. -/
def defectPow (π : S) (r : Group.SubadditiveMap G) (σ τ : G) : S := π ^ r.defect σ τ

theorem defectPow_def (π : S) (r : Group.SubadditiveMap G) :
    defectPow π r = fun σ τ ↦ π ^ r.defect σ τ := (rfl)

@[simp, grind =] theorem defectPow_apply (π : S) (r : Group.SubadditiveMap G) (σ τ : G) :
    defectPow π r σ τ = π ^ r.defect σ τ := (rfl)
end DefectPow

section IrreducibleSmul
variable {G : Type w} {S : Type v} [Group G] [CommRing S] [MulSemiringAction G S]
private lemma irreducible_smul_of_irreducible {π : S} (hπ : Irreducible π) (σ : G) :
    Irreducible (σ • π) := by
  refine ⟨fun hu ↦ hπ.not_isUnit ?_, fun a b hab ↦ ?_⟩
  · simpa only [MulSemiringAction.toRingHom_apply, inv_smul_smul] using
      hu.map (MulSemiringAction.toRingHom G S σ⁻¹)
  · rcases hπ.isUnit_or_isUnit (by rw [← smul_mul', ← hab, inv_smul_smul] :
      π = (σ⁻¹ • a) * (σ⁻¹ • b)) with ha | hb
    · exact Or.inl (by simpa using ha.map (MulSemiringAction.toRingHom G S σ))
    · exact Or.inr (by simpa using hb.map (MulSemiringAction.toRingHom G S σ))
end IrreducibleSmul

section UniformizerCoboundary
variable {G : Type w} {S : Type v}
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Group G] [MulSemiringAction G S]

/-- The unique unit `u(σ) : Sˣ` satisfying `u(σ) * π = σ • π` for an irreducible `π : S`. -/
noncomputable def uniformizerActionUnit (π : S) (hπ : Irreducible π) (σ : G) : Sˣ :=
  (IsDiscreteValuationRing.associated_of_irreducible S hπ
    (irreducible_smul_of_irreducible hπ σ)).choose

@[simp] theorem val_uniformizerActionUnit_mul (π : S) (hπ : Irreducible π) (σ : G) :
    (uniformizerActionUnit π hπ σ : S) * π = σ • π := by
  rw [mul_comm]; exact (IsDiscreteValuationRing.associated_of_irreducible S hπ
    (irreducible_smul_of_irreducible hπ σ)).choose_spec

/-- Uniqueness of `uniformizerActionUnit`. -/
theorem eq_uniformizerActionUnit_of_mul_eq {π : S} (hπ : Irreducible π) {σ : G} {u : Sˣ}
    (hu : (u : S) * π = σ • π) : u = uniformizerActionUnit π hπ σ :=
  Units.ext <| mul_right_cancel₀ hπ.ne_zero (hu.trans (val_uniformizerActionUnit_mul π hπ σ).symm)

@[simp] theorem uniformizerActionUnit_one (π : S) (hπ : Irreducible π) :
    uniformizerActionUnit π hπ (1 : G) = 1 :=
  (eq_uniformizerActionUnit_of_mul_eq hπ (by simp)).symm

/-- Crossed `1`-cocycle law `(u(σ * τ) : S) = (u(σ) : S) * (σ • (u(τ) : S))`. -/
theorem val_uniformizerActionUnit_mul_apply (π : S) (hπ : Irreducible π) (σ τ : G) :
    (uniformizerActionUnit π hπ (σ * τ) : S) =
      (uniformizerActionUnit π hπ σ : S) * (σ • (uniformizerActionUnit π hπ τ : S)) := by
  apply mul_right_cancel₀ hπ.ne_zero
  rw [val_uniformizerActionUnit_mul, mul_smul, ← val_uniformizerActionUnit_mul π hπ τ, smul_mul',
    ← val_uniformizerActionUnit_mul π hπ σ]; ring

/-- `G`-invariance of `IsDiscreteValuationRing.addVal S`. -/
theorem addVal_smul (σ : G) (x : S) :
    IsDiscreteValuationRing.addVal S (σ • x) = IsDiscreteValuationRing.addVal S x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible S
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hπ
  let u' : Sˣ := Units.map (MulSemiringAction.toRingHom G S σ : S →* S) u *
    (uniformizerActionUnit π hπ σ) ^ n
  have hsmul : σ • ((u : S) * π ^ n) = (u' : S) * π ^ n := by
    rw [smul_mul', smul_pow', ← val_uniformizerActionUnit_mul π hπ σ, mul_pow]; simp [u', mul_assoc]
  rw [hsmul, IsDiscreteValuationRing.addVal_def' u' hπ n,
    IsDiscreteValuationRing.addVal_def' u hπ n]

private lemma uniformizerCoboundary_mul_pow_eq (π : S) (hπ : Irreducible π)
    (r : Group.SubadditiveMap G) (σ τ : G) :
    ((uniformizerActionUnit π hπ σ : S) ^ r.toFun τ * π ^ r.defect σ τ) *
      π ^ r.toFun (σ * τ) = π ^ r.toFun σ * (σ • (π ^ r.toFun τ)) := by
  rw [smul_pow', ← val_uniformizerActionUnit_mul π hπ σ, mul_pow, mul_assoc, ← pow_add,
    r.defect_add_toFun_mul, pow_add]; ring

/-- The **uniformizer coboundary** `b_r : WeakTwoCocycle G S` attached to `π` (`Irreducible π`) and
`r : Group.SubadditiveMap G`, with `b_r(σ, τ) = u(σ)^{r(τ)} * π^{r.defect σ τ}`. -/
noncomputable def uniformizerCoboundary (π : S) (hπ : Irreducible π)
    (r : Group.SubadditiveMap G) : WeakTwoCocycle G S where
  toFun σ τ := (uniformizerActionUnit π hπ σ : S) ^ r.toFun τ * π ^ r.defect σ τ
  map_one_left' _ := by simp
  map_one_right' _ := by simp
  cocycle' := cocycle_of_coboundary_eq (fun g ↦ pow_ne_zero (r.toFun g) hπ.ne_zero)
    (uniformizerCoboundary_mul_pow_eq π hπ r)

theorem uniformizerCoboundary_def (π : S) (hπ : Irreducible π) (r : Group.SubadditiveMap G) :
    (uniformizerCoboundary π hπ r).toFun =
      fun σ τ ↦ (uniformizerActionUnit π hπ σ : S) ^ r.toFun τ * π ^ r.defect σ τ := (rfl)

@[simp, grind =] theorem uniformizerCoboundary_toFun (π : S) (hπ : Irreducible π)
    (r : Group.SubadditiveMap G) (σ τ : G) : (uniformizerCoboundary π hπ r).toFun σ τ =
      (uniformizerActionUnit π hπ σ : S) ^ r.toFun τ * π ^ r.defect σ τ := (rfl)

/-- Decomposition of `uniformizerCoboundary` via `defectPow`. -/
theorem uniformizerCoboundary_eq_mul_defectPow (π : S) (hπ : Irreducible π)
    (r : Group.SubadditiveMap G) (σ τ : G) : (uniformizerCoboundary π hπ r).toFun σ τ =
      (uniformizerActionUnit π hπ σ : S) ^ r.toFun τ * defectPow π r σ τ := (rfl)

/-- Every uniformizer coboundary `b_r` is nowhere-zero. -/
@[simp] theorem isNonzero_uniformizerCoboundary (π : S) (hπ : Irreducible π)
    (r : Group.SubadditiveMap G) : (uniformizerCoboundary π hπ r).IsNonzero :=
  (isNonzero_iff _).mpr fun σ _ ↦
    mul_ne_zero (pow_ne_zero _ (uniformizerActionUnit π hπ σ).ne_zero) (pow_ne_zero _ hπ.ne_zero)

/-- Every uniformizer coboundary belongs to `integralCoboundarySubmonoid G S`. -/
theorem uniformizerCoboundary_mem_integralCoboundarySubmonoid (π : S) (hπ : Irreducible π)
    (r : Group.SubadditiveMap G) :
    uniformizerCoboundary π hπ r ∈ integralCoboundarySubmonoid G S :=
  ⟨isNonzero_uniformizerCoboundary π hπ r, fun σ ↦ π ^ r.toFun σ, by simp,
    fun _ ↦ pow_ne_zero _ hπ.ne_zero, uniformizerCoboundary_mul_pow_eq π hπ r⟩

@[simp] theorem uniformizerCoboundary_zero (π : S) (hπ : Irreducible π) :
    uniformizerCoboundary π hπ (0 : Group.SubadditiveMap G) = 1 := by ext; simp

@[simp] theorem uniformizerCoboundary_add (π : S) (hπ : Irreducible π)
    (r₁ r₂ : Group.SubadditiveMap G) : uniformizerCoboundary π hπ (r₁ + r₂) =
      uniformizerCoboundary π hπ r₁ * uniformizerCoboundary π hπ r₂ := by
  ext σ τ; simp only [uniformizerCoboundary_toFun, Group.SubadditiveMap.toFun_add,
    Group.SubadditiveMap.defect_add, toFun_mul, pow_add]; ring

/-- `IsDiscreteValuationRing.addVal S` of `b_r(σ, τ)` equals `r.defect σ τ`. -/
theorem addVal_uniformizerCoboundary (π : S) (hπ : Irreducible π) (r : Group.SubadditiveMap G)
    (σ τ : G) : IsDiscreteValuationRing.addVal S ((uniformizerCoboundary π hπ r).toFun σ τ) =
      r.defect σ τ := by
  rw [uniformizerCoboundary_toFun, ← Units.val_pow_eq_pow_val]
  exact IsDiscreteValuationRing.addVal_def' ((uniformizerActionUnit π hπ σ) ^ r.toFun τ) hπ _

/-- Over a finite group `G`, `(b_r).unitInertialSubgroup = r.inertialSubgroup`. -/
@[simp] theorem unitInertialSubgroup_uniformizerCoboundary [Finite G] (π : S) (hπ : Irreducible π)
    (r : Group.SubadditiveMap G) :
    (uniformizerCoboundary π hπ r).unitInertialSubgroup = r.inertialSubgroup := by
  ext σ; rw [mem_unitInertialSubgroup_iff, ← IsDiscreteValuationRing.addVal_eq_zero_iff,
    addVal_uniformizerCoboundary, Nat.cast_eq_zero, r.defect_eq_zero_iff, mul_inv_cancel,
    r.toFun_one, Group.SubadditiveMap.mem_inertialSubgroup_iff]
  refine ⟨fun h ↦ (Nat.add_eq_zero_iff.mp h.symm).1, fun h ↦ ?_⟩
  have :=
    r.mem_inertialSubgroup_iff.mp (r.inertialSubgroup.inv_mem (r.mem_inertialSubgroup_iff.mpr h))
  omega

/-- Reduction of `uniformizerCoboundary π hπ r` modulo `IsLocalRing.maximalIdeal S`. -/
theorem mk_maximalIdeal_uniformizerCoboundary (π : S) (hπ : Irreducible π)
    (r : Group.SubadditiveMap G) (σ τ : G) :
    Ideal.Quotient.mk (IsLocalRing.maximalIdeal S) ((uniformizerCoboundary π hπ r).toFun σ τ) =
      if r.toFun (σ * τ) = r.toFun σ + r.toFun τ then
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal S)
          ((uniformizerActionUnit π hπ σ : S) ^ r.toFun τ)
      else 0 := by
  split_ifs with h
  · rw [uniformizerCoboundary_toFun, (r.defect_eq_zero_iff σ τ).mpr h, pow_zero, mul_one]
  · rw [Ideal.Quotient.eq_zero_iff_mem, hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (mt (r.defect_eq_zero_iff σ τ).mp h)
    rw [uniformizerCoboundary_toFun, hk, pow_succ]
    exact ⟨(uniformizerActionUnit π hπ σ : S) ^ r.toFun τ * π ^ k, by ring⟩

/-- Exact-subadditivity case of `mk_maximalIdeal_uniformizerCoboundary`. -/
theorem mk_maximalIdeal_uniformizerCoboundary_of_eq (π : S) (hπ : Irreducible π)
    (r : Group.SubadditiveMap G) {σ τ : G} (h : r.toFun (σ * τ) = r.toFun σ + r.toFun τ) :
    Ideal.Quotient.mk (IsLocalRing.maximalIdeal S) ((uniformizerCoboundary π hπ r).toFun σ τ) =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal S)
        ((uniformizerActionUnit π hπ σ : S) ^ r.toFun τ) := by
  rw [mk_maximalIdeal_uniformizerCoboundary]; simp [h]

/-- Strict-defect case of `mk_maximalIdeal_uniformizerCoboundary`. -/
theorem mk_maximalIdeal_uniformizerCoboundary_of_lt (π : S) (hπ : Irreducible π)
    (r : Group.SubadditiveMap G) {σ τ : G} (h : r.toFun (σ * τ) < r.toFun σ + r.toFun τ) :
    Ideal.Quotient.mk (IsLocalRing.maximalIdeal S) ((uniformizerCoboundary π hπ r).toFun σ τ) =
      0 := by rw [mk_maximalIdeal_uniformizerCoboundary]; simp [h.ne]

/-- **Unique factorization of integral coboundaries over a DVR.** Over a finite group `G`, every
`b ∈ integralCoboundarySubmonoid G S` admits a unique factorization `b = c * b_r` with
`c ∈ unitCoboundarySubmonoid G S` and `r : Group.SubadditiveMap G`. -/
theorem existsUnique_unitCoboundary_mul_uniformizerCoboundary [Finite G]
    {b : WeakTwoCocycle G S} (hb : b ∈ integralCoboundarySubmonoid G S)
    (π : S) (hπ : Irreducible π) :
    ∃! p : WeakTwoCocycle G S × Group.SubadditiveMap G,
      p.1 ∈ unitCoboundarySubmonoid G S ∧ b = p.1 * uniformizerCoboundary π hπ p.2 := by
  obtain ⟨hb0, a, ha1, ha0, hab⟩ := hb
  have hdecomp : ∀ σ : G, ∃ u : Sˣ,
      a σ = (u : S) * π ^ (IsDiscreteValuationRing.addVal S (a σ)).toNat := fun σ ↦ by
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (ha0 σ) hπ
    have hn : (IsDiscreteValuationRing.addVal S (a σ)).toNat = n := by
      rw [IsDiscreteValuationRing.addVal_def (a σ) u hπ n hu, ENat.toNat_natCast]
    exact ⟨u, hn ▸ hu⟩
  let w : G → Sˣ := fun σ ↦ (hdecomp σ).choose
  have hw : ∀ σ : G, a σ = (w σ : S) * π ^ (IsDiscreteValuationRing.addVal S (a σ)).toNat :=
    fun σ ↦ (hdecomp σ).choose_spec
  have hadd_eq : ∀ σ τ : G,
      (IsDiscreteValuationRing.addVal S (b.toFun σ τ)).toNat +
        (IsDiscreteValuationRing.addVal S (a (σ * τ))).toNat =
      (IsDiscreteValuationRing.addVal S (a σ)).toNat +
        (IsDiscreteValuationRing.addVal S (a τ)).toNat := fun σ τ ↦ by
    have hv := congrArg (IsDiscreteValuationRing.addVal S) (hab σ τ)
    rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_mul, addVal_smul,
      ← ENat.natCast_toNat (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr (hb0.apply σ τ)),
      ← ENat.natCast_toNat (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr (ha0 (σ * τ))),
      ← ENat.natCast_toNat (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr (ha0 σ)),
      ← ENat.natCast_toNat (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr (ha0 τ))] at hv
    exact Nat.cast_injective hv
  let r : Group.SubadditiveMap G :=
    ⟨fun σ ↦ (IsDiscreteValuationRing.addVal S (a σ)).toNat, by simp [ha1],
      fun σ τ ↦ by have := hadd_eq σ τ; omega⟩
  have hr_apply (g : G) : r.toFun g = (IsDiscreteValuationRing.addVal S (a g)).toNat := rfl
  have hw1 : w 1 = 1 := Units.ext <| by
    have h1 := hw 1
    rw [ha1, IsDiscreteValuationRing.addVal_one, ENat.toNat_zero, pow_zero, mul_one] at h1
    exact h1.symm
  have hbfact : b = unitCoboundary w hw1 * uniformizerCoboundary π hπ r := by
    ext σ τ
    apply mul_right_cancel₀
      (mul_ne_zero (w (σ * τ)).ne_zero (pow_ne_zero (r.toFun (σ * τ)) hπ.ne_zero))
    have hlhs : b.toFun σ τ * ((w (σ * τ) : S) * π ^ r.toFun (σ * τ)) =
        (w σ : S) * π ^ r.toFun σ * (σ • ((w τ : S) * π ^ r.toFun τ)) := by
      rw [hr_apply, hr_apply, hr_apply, ← hw, ← hw, ← hw]; exact hab σ τ
    rw [hlhs, smul_mul', smul_pow', ← val_uniformizerActionUnit_mul π hπ σ, mul_pow,
      toFun_mul, unitCoboundary_toFun, uniformizerCoboundary_toFun]
    calc (w σ : S) * π ^ r.toFun σ *
          ((σ • (w τ : S)) * ((uniformizerActionUnit π hπ σ : S) ^ r.toFun τ * π ^ r.toFun τ))
        = (w σ : S) * (σ • (w τ : S)) * (uniformizerActionUnit π hπ σ : S) ^ r.toFun τ *
            (π ^ r.defect σ τ * π ^ r.toFun (σ * τ)) := by
          rw [← pow_add (a := π) (r.defect σ τ), r.defect_add_toFun_mul, pow_add]; ring
      _ = (w σ : S) * (σ • (w τ : S)) * (↑(w (σ * τ))⁻¹ : S) *
            ((uniformizerActionUnit π hπ σ : S) ^ r.toFun τ * π ^ r.defect σ τ) *
            ((w (σ * τ) : S) * π ^ r.toFun (σ * τ)) := by
          linear_combination -(w σ : S) * (σ • (w τ : S)) *
            (uniformizerActionUnit π hπ σ : S) ^ r.toFun τ * π ^ r.defect σ τ *
            π ^ r.toFun (σ * τ) * Units.inv_mul (w (σ * τ))
  refine ⟨(unitCoboundary w hw1, r), ⟨unitCoboundary_mem_unitCoboundarySubmonoid w hw1, hbfact⟩, ?_⟩
  rintro ⟨c', r'⟩ ⟨hc', hb'⟩
  have hr_eq : r' = r := Group.SubadditiveMap.eq_of_defect_eq fun σ τ ↦ by
    have hv1 : IsDiscreteValuationRing.addVal S (b.toFun σ τ) = r'.defect σ τ := by
      rw [hb', toFun_mul, IsDiscreteValuationRing.addVal_mul,
        IsDiscreteValuationRing.addVal_eq_zero_iff.mpr
          ((isUnitValued_of_mem_unitCoboundarySubmonoid hc').apply σ τ),
        zero_add, addVal_uniformizerCoboundary]
    have hv2 : IsDiscreteValuationRing.addVal S (b.toFun σ τ) = r.defect σ τ := by
      rw [hbfact, toFun_mul, IsDiscreteValuationRing.addVal_mul,
        IsDiscreteValuationRing.addVal_eq_zero_iff.mpr
          ((isUnitValued_unitCoboundary w hw1).apply σ τ),
        zero_add, addVal_uniformizerCoboundary]
    exact Nat.cast_injective (hv1.symm.trans hv2)
  subst hr_eq
  refine Prod.ext (WeakTwoCocycle.ext (funext₂ fun σ τ ↦ ?_)) rfl
  apply mul_right_cancel₀ ((isNonzero_uniformizerCoboundary π hπ r).apply σ τ)
  change (c' * uniformizerCoboundary π hπ r).toFun σ τ =
    (unitCoboundary w hw1 * uniformizerCoboundary π hπ r).toFun σ τ
  rw [← hb', ← hbfact]

/-- In `b = c * uniformizerCoboundary π hπ r` with `c ∈ unitCoboundarySubmonoid G S`,
`r.inertialSubgroup = b.unitInertialSubgroup`. -/
theorem inertialSubgroup_of_eq_unitCoboundary_mul_uniformizerCoboundary [Finite G]
    {b c : WeakTwoCocycle G S} {r : Group.SubadditiveMap G} (π : S) (hπ : Irreducible π)
    (hc : c ∈ unitCoboundarySubmonoid G S) (hb : b = c * uniformizerCoboundary π hπ r) :
    r.inertialSubgroup = b.unitInertialSubgroup := by
  rw [hb, unitInertialSubgroup_mul_of_mem_unitCoboundarySubmonoid hc,
    unitInertialSubgroup_uniformizerCoboundary]

private noncomputable def integralCoboundaryToSubadditive [Finite G]
    (b : integralCoboundarySubmonoid G S) : Group.SubadditiveMap G :=
  (existsUnique_unitCoboundary_mul_uniformizerCoboundary b.2
    (IsDiscreteValuationRing.exists_irreducible S).choose
    (IsDiscreteValuationRing.exists_irreducible S).choose_spec).choose.2

private lemma addVal_eq_integralCoboundaryToSubadditive_defect [Finite G]
    (b : integralCoboundarySubmonoid G S) (σ τ : G) :
    IsDiscreteValuationRing.addVal S (b.1.toFun σ τ) =
      (integralCoboundaryToSubadditive b).defect σ τ := by
  let π₀ := (IsDiscreteValuationRing.exists_irreducible S).choose
  let hπ₀ := (IsDiscreteValuationRing.exists_irreducible S).choose_spec
  have hspec := (existsUnique_unitCoboundary_mul_uniformizerCoboundary b.2 π₀ hπ₀).choose_spec.1
  conv_lhs => rw [hspec.2]
  rw [toFun_mul, IsDiscreteValuationRing.addVal_mul,
    IsDiscreteValuationRing.addVal_eq_zero_iff.mpr
      ((isUnitValued_of_mem_unitCoboundarySubmonoid hspec.1).apply σ τ),
    zero_add, addVal_uniformizerCoboundary]; rfl

private lemma integralCoboundaryToSubadditive_mk_uniformizerCoboundary [Finite G]
    (π : S) (hπ : Irreducible π) (r : Group.SubadditiveMap G) :
    integralCoboundaryToSubadditive
      ⟨uniformizerCoboundary π hπ r,
        uniformizerCoboundary_mem_integralCoboundarySubmonoid π hπ r⟩ = r :=
  Group.SubadditiveMap.eq_of_defect_eq fun σ τ ↦ Nat.cast_injective <| by
    rw [← addVal_eq_integralCoboundaryToSubadditive_defect, addVal_uniformizerCoboundary]

private noncomputable def integralCoboundaryToSubadditiveHom [Finite G] :
    integralCoboundarySubmonoid G S →* Multiplicative (Group.SubadditiveMap G) where
  toFun b := Multiplicative.ofAdd (integralCoboundaryToSubadditive b)
  map_one' := by
    rw [ofAdd_eq_one]; refine Group.SubadditiveMap.eq_of_defect_eq fun σ τ ↦ ?_
    have hv := addVal_eq_integralCoboundaryToSubadditive_defect
      (1 : integralCoboundarySubmonoid G S) σ τ
    change IsDiscreteValuationRing.addVal S ((1 : WeakTwoCocycle G S).toFun σ τ) = _ at hv
    rw [toFun_one, IsDiscreteValuationRing.addVal_one] at hv
    rw [Group.SubadditiveMap.defect_zero]; exact Nat.cast_injective hv.symm
  map_mul' b₁ b₂ := by
    rw [← ofAdd_add]; congr 1; refine Group.SubadditiveMap.eq_of_defect_eq fun σ τ ↦ ?_
    have hv := addVal_eq_integralCoboundaryToSubadditive_defect (b₁ * b₂) σ τ
    change IsDiscreteValuationRing.addVal S ((b₁.1 * b₂.1).toFun σ τ) = _ at hv
    rw [toFun_mul, IsDiscreteValuationRing.addVal_mul,
      addVal_eq_integralCoboundaryToSubadditive_defect b₁,
      addVal_eq_integralCoboundaryToSubadditive_defect b₂, ← Nat.cast_add,
      ← Group.SubadditiveMap.defect_add] at hv
    exact Nat.cast_injective hv.symm

private lemma integralCoboundaryCon_iff_eq [Finite G] {b₁ b₂ : integralCoboundarySubmonoid G S} :
    integralCoboundaryCon G S b₁ b₂ ↔
      integralCoboundaryToSubadditiveHom b₁ = integralCoboundaryToSubadditiveHom b₂ := by
  change (∃ u : unitCoboundarySubgroup G S, (u.1 : WeakTwoCocycle G S) * b₁.1 = b₂.1) ↔ _
  simp only [integralCoboundaryToSubadditiveHom, MonoidHom.coe_mk, OneHom.coe_mk,
    Multiplicative.ofAdd.injective.eq_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ Group.SubadditiveMap.eq_of_defect_eq fun σ τ ↦ ?_, fun hr ↦ ?_⟩
  · have hv : IsDiscreteValuationRing.addVal S (b₂.1.toFun σ τ) =
        IsDiscreteValuationRing.addVal S (b₁.1.toFun σ τ) := by
      rw [← hu, toFun_mul, IsDiscreteValuationRing.addVal_mul,
        IsDiscreteValuationRing.addVal_eq_zero_iff.mpr
          ((isUnitValued_of_mem_unitCoboundarySubmonoid u.2).apply σ τ), zero_add]
    rw [addVal_eq_integralCoboundaryToSubadditive_defect,
      addVal_eq_integralCoboundaryToSubadditive_defect] at hv
    exact Nat.cast_injective hv.symm
  · let π₀ := (IsDiscreteValuationRing.exists_irreducible S).choose
    let hπ₀ := (IsDiscreteValuationRing.exists_irreducible S).choose_spec
    have hs₁ := (existsUnique_unitCoboundary_mul_uniformizerCoboundary b₁.2 π₀ hπ₀).choose_spec.1
    have hs₂ := (existsUnique_unitCoboundary_mul_uniformizerCoboundary b₂.2 π₀ hπ₀).choose_spec.1
    obtain ⟨u₁, hu₁⟩ :=
      (isUnit_iff_isUnitValued _).mpr (isUnitValued_of_mem_unitCoboundarySubmonoid hs₁.1)
    obtain ⟨u₂, hu₂⟩ :=
      (isUnit_iff_isUnitValued _).mpr (isUnitValued_of_mem_unitCoboundarySubmonoid hs₂.1)
    have hm₁ : u₁ ∈ unitCoboundarySubgroup G S := by
      rw [mem_unitCoboundarySubgroup_iff, hu₁]; exact hs₁.1
    have hm₂ : u₂ ∈ unitCoboundarySubgroup G S := by
      rw [mem_unitCoboundarySubgroup_iff, hu₂]; exact hs₂.1
    refine ⟨⟨u₂, hm₂⟩ * ⟨u₁, hm₁⟩⁻¹, ?_⟩
    change ((u₂ : WeakTwoCocycle G S) * (↑u₁⁻¹ : WeakTwoCocycle G S)) * b₁.1 = b₂.1
    have h1 : b₁.1 = (u₁ : WeakTwoCocycle G S) *
        uniformizerCoboundary π₀ hπ₀ (integralCoboundaryToSubadditive b₁) := hu₁ ▸ hs₁.2
    have h2 : b₂.1 = (u₂ : WeakTwoCocycle G S) *
        uniformizerCoboundary π₀ hπ₀ (integralCoboundaryToSubadditive b₁) := hr ▸ hu₂ ▸ hs₂.2
    rw [h1, h2, mul_assoc (u₂ : WeakTwoCocycle G S), ← mul_assoc (↑u₁⁻¹ : WeakTwoCocycle G S),
      Units.inv_mul, one_mul]

/-- **Canonical monoid isomorphism**
`B²(G, S \ {0}) / B²(G, Sˣ) ≃* Multiplicative (SubadditiveMap G)`, independent of `π`. -/
noncomputable def integralCoboundaryQuotientMulEquiv [Finite G] :
    IntegralCoboundaryQuotient G S ≃* Multiplicative (Group.SubadditiveMap G) :=
  let π₀ := (IsDiscreteValuationRing.exists_irreducible S).choose
  let hπ₀ := (IsDiscreteValuationRing.exists_irreducible S).choose_spec
  have hle : integralCoboundaryCon G S ≤ Con.ker integralCoboundaryToSubadditiveHom :=
    fun _ _ h ↦ integralCoboundaryCon_iff_eq.mp h
  { toFun := fun q ↦ (integralCoboundaryCon G S).lift integralCoboundaryToSubadditiveHom hle
      q.toQuot
    invFun := fun m ↦ mkIntegralCoboundaryQuotient
      ⟨uniformizerCoboundary (G := G) π₀ hπ₀ m.toAdd,
        uniformizerCoboundary_mem_integralCoboundarySubmonoid π₀ hπ₀ m.toAdd⟩
    left_inv := fun q ↦ by
      obtain ⟨b, rfl⟩ := mkIntegralCoboundaryQuotient_surjective q
      dsimp only; rw [toQuot_mkIntegralCoboundaryQuotient, Con.lift_mk' hle]
      exact mkIntegralCoboundaryQuotient_eq_iff.mpr <| integralCoboundaryCon_iff_eq.mpr <|
        congrArg Multiplicative.ofAdd
          (integralCoboundaryToSubadditive_mk_uniformizerCoboundary π₀ hπ₀ _)
    right_inv := fun m ↦ by
      dsimp only; rw [toQuot_mkIntegralCoboundaryQuotient, Con.lift_mk' hle]
      exact congrArg Multiplicative.ofAdd
        (integralCoboundaryToSubadditive_mk_uniformizerCoboundary π₀ hπ₀ m.toAdd)
    map_mul' := fun x y ↦ by rw [toQuot_mul, map_mul] }

/-- For every uniformizer `π` (`Irreducible π`), `integralCoboundaryQuotientMulEquiv` sends the
class of `uniformizerCoboundary π hπ r` to `Multiplicative.ofAdd r`. -/
@[simp] theorem integralCoboundaryQuotientMulEquiv_mk_uniformizerCoboundary [Finite G]
    (π : S) (hπ : Irreducible π) (r : Group.SubadditiveMap G) :
    integralCoboundaryQuotientMulEquiv
      (mkIntegralCoboundaryQuotient
        ⟨uniformizerCoboundary π hπ r,
          uniformizerCoboundary_mem_integralCoboundarySubmonoid π hπ r⟩) =
      Multiplicative.ofAdd r := by
  have hle : integralCoboundaryCon G S ≤ Con.ker integralCoboundaryToSubadditiveHom :=
    fun _ _ h ↦ integralCoboundaryCon_iff_eq.mp h
  change (integralCoboundaryCon G S).lift integralCoboundaryToSubadditiveHom hle
    (mkIntegralCoboundaryQuotient _).toQuot = _
  rw [toQuot_mkIntegralCoboundaryQuotient, Con.lift_mk' hle]
  exact congrArg Multiplicative.ofAdd
    (integralCoboundaryToSubadditive_mk_uniformizerCoboundary π hπ r)

/-- Inverse evaluation of `integralCoboundaryQuotientMulEquiv` for any uniformizer `π`. -/
theorem integralCoboundaryQuotientMulEquiv_symm_ofAdd [Finite G]
    (π : S) (hπ : Irreducible π) (r : Group.SubadditiveMap G) :
    integralCoboundaryQuotientMulEquiv.symm (Multiplicative.ofAdd r) =
      mkIntegralCoboundaryQuotient
        ⟨uniformizerCoboundary π hπ r,
          uniformizerCoboundary_mem_integralCoboundarySubmonoid π hπ r⟩ :=
  integralCoboundaryQuotientMulEquiv.injective <| by simp
end UniformizerCoboundary
end WeakTwoCocycle
end PaperLib.Algebra

/-! ### 3. Normalized DVR `ℤ`-valuation `PaperLib.IsDiscreteValuationRing.dvrVal` -/

namespace PaperLib.IsDiscreteValuationRing
section DvrVal
open _root_.IsDiscreteValuationRing
variable (S : Type*) {L : Type*} [CommRing S] [IsDomain S] [_root_.IsDiscreteValuationRing S]
  [Field L] [Algebra S L] [IsFractionRing S L]

/-- The normalized discrete `ℤ`-valuation `v_S : Lˣ → ℤ` on the unit group of a fraction field `L`
of a discrete valuation ring `S`, sending uniformizers to `1` and units of `S` to `0`. -/
noncomputable def dvrVal (x : Lˣ) : ℤ :=
  let d := IsFractionRing.div_surjective (A := S) (x : L)
  ((addVal S d.choose).toNat : ℤ) - ((addVal S (d.choose_spec.choose : S)).toNat : ℤ)

theorem dvrVal_def (x : Lˣ) : dvrVal S x =
    let d := IsFractionRing.div_surjective (A := S) (x : L)
    ((addVal S d.choose).toNat : ℤ) - ((addVal S (d.choose_spec.choose : S)).toNat : ℤ) := (rfl)

private lemma toNat_addVal_mul {a b : S} (ha : a ≠ 0) (hb : b ≠ 0) :
    (addVal S (a * b)).toNat = (addVal S a).toNat + (addVal S b).toNat := by
  rw [addVal_mul, ENat.toNat_add (addVal_eq_top_iff.not.mpr ha) (addVal_eq_top_iff.not.mpr hb)]

private lemma exists_mul_algebraMap_eq (x : Lˣ) :
    ∃ a b : S, a ≠ 0 ∧ b ≠ 0 ∧ (x : L) * algebraMap S L b = algebraMap S L a := by
  obtain ⟨a, b, hbm, hx⟩ := IsFractionRing.div_surjective (A := S) (x : L)
  have hbL : algebraMap S L b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hbm
  have hx' : (x : L) * algebraMap S L b = algebraMap S L a := ((div_eq_iff hbL).mp hx).symm
  exact ⟨a, b, fun h0 ↦ mul_ne_zero x.ne_zero hbL (by rw [hx', h0, map_zero]),
    nonZeroDivisors.ne_zero hbm, hx'⟩

/-- Fractional characterization of `dvrVal`: if `(x : L) * algebraMap S L b = algebraMap S L a` for
nonzero `a, b : S`, then `dvrVal S x = (addVal S a).toNat - (addVal S b).toNat`. -/
theorem dvrVal_eq_of_mul_eq {x : Lˣ} {a b : S} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : (x : L) * algebraMap S L b = algebraMap S L a) :
    dvrVal S x = ((addVal S a).toNat : ℤ) - ((addVal S b).toNat : ℤ) := by
  let d := IsFractionRing.div_surjective (A := S) (x : L)
  set a₀ : S := d.choose; set b₀ : S := d.choose_spec.choose
  have hb₀ : b₀ ≠ 0 := nonZeroDivisors.ne_zero d.choose_spec.choose_spec.1
  have hb₀L : algebraMap S L b₀ ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.choose_spec.choose_spec.1
  have ha₀_eq : algebraMap S L a₀ = (x : L) * algebraMap S L b₀ :=
    (div_eq_iff hb₀L).mp d.choose_spec.choose_spec.2
  have ha₀ : a₀ ≠ 0 := fun h0 ↦ mul_ne_zero x.ne_zero hb₀L (by rw [← ha₀_eq, h0, map_zero])
  have cross : a₀ * b = a * b₀ := IsFractionRing.injective S L <| by
    rw [map_mul, map_mul, ha₀_eq, ← h]; ring
  have hv := congrArg (fun s ↦ (addVal S s).toNat) cross
  rw [toNat_addVal_mul S ha₀ hb, toNat_addVal_mul S ha hb₀] at hv
  rw [dvrVal_def]; change ((addVal S a₀).toNat : ℤ) - ((addVal S b₀).toNat : ℤ) = _; omega

@[simp, grind =] theorem dvrVal_one : dvrVal S (1 : Lˣ) = 0 := by
  rw [dvrVal_eq_of_mul_eq S one_ne_zero one_ne_zero (by simp)]; simp

@[simp, grind =] theorem dvrVal_mul (x y : Lˣ) : dvrVal S (x * y) = dvrVal S x + dvrVal S y := by
  obtain ⟨a₁, b₁, ha₁, hb₁, hx'⟩ := exists_mul_algebraMap_eq S x
  obtain ⟨a₂, b₂, ha₂, hb₂, hy'⟩ := exists_mul_algebraMap_eq S y
  have hxy : ((x * y : Lˣ) : L) * algebraMap S L (b₁ * b₂) = algebraMap S L (a₁ * a₂) := by
    rw [Units.val_mul, map_mul, map_mul]
    linear_combination (y : L) * algebraMap S L b₂ * hx' + algebraMap S L a₁ * hy'
  rw [dvrVal_eq_of_mul_eq S (mul_ne_zero ha₁ ha₂) (mul_ne_zero hb₁ hb₂) hxy,
    dvrVal_eq_of_mul_eq S ha₁ hb₁ hx', dvrVal_eq_of_mul_eq S ha₂ hb₂ hy',
    toNat_addVal_mul S ha₁ ha₂, toNat_addVal_mul S hb₁ hb₂]; omega

@[simp, grind =] theorem dvrVal_inv (x : Lˣ) : dvrVal S x⁻¹ = -dvrVal S x := by
  have h : dvrVal S x + dvrVal S x⁻¹ = 0 := by rw [← dvrVal_mul, mul_inv_cancel, dvrVal_one]
  omega

@[simp, grind =] theorem dvrVal_div (x y : Lˣ) : dvrVal S (x / y) = dvrVal S x - dvrVal S y := by
  rw [div_eq_mul_inv, dvrVal_mul, dvrVal_inv, sub_eq_add_neg]

@[simp, grind =] theorem dvrVal_pow (x : Lˣ) (n : ℕ) : dvrVal S (x ^ n) = n * dvrVal S x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, dvrVal_mul, ih]; push_cast; ring

@[simp, grind =] theorem dvrVal_zpow (x : Lˣ) (z : ℤ) : dvrVal S (x ^ z) = z * dvrVal S x := by
  cases z with
  | ofNat n => simp [dvrVal_pow]
  | negSucc n => rw [zpow_negSucc, dvrVal_inv, dvrVal_pow, Int.negSucc_eq]; push_cast; ring

/-- On nonzero elements `s : S`, `dvrVal S` agrees with `(addVal S s).toNat`. -/
theorem dvrVal_algebraMap_eq_addVal {s : S} (hs : s ≠ 0) (hsL : algebraMap S L s ≠ 0) :
    dvrVal S (Units.mk0 (algebraMap S L s) hsL) = ((addVal S s).toNat : ℤ) := by
  rw [dvrVal_eq_of_mul_eq S hs one_ne_zero (by simp)]; simp

@[simp] theorem dvrVal_uniformizer {π : S} (hπ : Irreducible π) (hπL : algebraMap S L π ≠ 0) :
    dvrVal S (Units.mk0 (algebraMap S L π) hπL) = 1 := by
  rw [dvrVal_algebraMap_eq_addVal S hπ.ne_zero hπL, addVal_uniformizer hπ]; rfl

@[simp] theorem dvrVal_unitsMap (u : Sˣ) :
    dvrVal S (Units.map (algebraMap S L : S →* L) u) = 0 := by
  have huL : algebraMap S L (u : S) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero u.ne_zero)
  have heq : Units.map (algebraMap S L : S →* L) u = Units.mk0 (algebraMap S L (u : S)) huL :=
    Units.ext rfl
  rw [heq, dvrVal_algebraMap_eq_addVal S u.ne_zero huL, addVal_eq_zero_of_unit u]; rfl

/-- `G`-invariance of `dvrVal S` when `algebraMap S L` is `G`-equivariant. -/
theorem dvrVal_smul {G : Type*} [Group G] [MulSemiringAction G S] [MulSemiringAction G L]
    (hGL : ∀ (σ : G) (s : S), algebraMap S L (σ • s) = σ • algebraMap S L s)
    (σ : G) (x : Lˣ) :
    dvrVal S (Units.map (MulSemiringAction.toRingHom G L σ : L →* L) x) = dvrVal S x := by
  obtain ⟨a, b, ha, hb, hx'⟩ := exists_mul_algebraMap_eq S x
  have hσa : σ • a ≠ 0 := fun h0 ↦ ha (by rw [← inv_smul_smul σ a, h0, smul_zero])
  have hσb : σ • b ≠ 0 := fun h0 ↦ hb (by rw [← inv_smul_smul σ b, h0, smul_zero])
  have hsmul : ((Units.map (MulSemiringAction.toRingHom G L σ : L →* L) x : Lˣ) : L) *
      algebraMap S L (σ • b) = algebraMap S L (σ • a) := by
    change (σ • (x : L)) * algebraMap S L (σ • b) = algebraMap S L (σ • a)
    rw [hGL, hGL, ← smul_mul', hx']
  rw [dvrVal_eq_of_mul_eq S hσa hσb hsmul, dvrVal_eq_of_mul_eq S ha hb hx',
    Algebra.WeakTwoCocycle.addVal_smul σ a, Algebra.WeakTwoCocycle.addVal_smul σ b]

/-- Equality form of `dvrVal_smul` for `x, y : Lˣ` with `(y : L) = σ • (x : L)`. -/
theorem dvrVal_of_val_eq_smul {G : Type*} [Group G] [MulSemiringAction G S] [MulSemiringAction G L]
    (hGL : ∀ (σ : G) (s : S), algebraMap S L (σ • s) = σ • algebraMap S L s)
    (σ : G) {x y : Lˣ} (hy : (y : L) = σ • (x : L)) : dvrVal S y = dvrVal S x := by
  have hy' : y = Units.map (MulSemiringAction.toRingHom G L σ : L →* L) x := Units.ext hy
  rw [hy', dvrVal_smul S hGL]
end DvrVal
end PaperLib.IsDiscreteValuationRing

/-! ### 4. Valuation cocycles in `SubadditiveMap G` and bounded-defect cofactors -/

namespace PaperLib.Algebra

open TauCeti
namespace WeakTwoCocycle
section ValuationIdentity
variable (S : Type v) {G : Type w} {L : Type*}
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [Field L] [Algebra S L] [IsFractionRing S L]
  [Group G] [MulSemiringAction G S] [MulSemiringAction G L]

/-- **Discrete valuation identity for unit-valued `2`-cocycles.** -/
theorem dvrVal_toFun_add_inv_eq
    (hGL : ∀ (σ : G) (s : S), algebraMap S L (σ • s) = σ • algebraMap S L s)
    {f₀ : WeakTwoCocycle G L} (hf₀ : f₀.IsUnitValued) (σ τ : G) :
    IsDiscreteValuationRing.dvrVal S (hf₀.apply σ τ).unit +
      IsDiscreteValuationRing.dvrVal S (hf₀.apply τ⁻¹ σ⁻¹).unit =
    IsDiscreteValuationRing.dvrVal S (hf₀.apply σ σ⁻¹).unit +
      IsDiscreteValuationRing.dvrVal S (hf₀.apply τ τ⁻¹).unit -
      IsDiscreteValuationRing.dvrVal S (hf₀.apply (σ * τ) (τ⁻¹ * σ⁻¹)).unit := by
  have hc1 : (hf₀.apply σ τ).unit * (hf₀.apply (σ * τ) (τ⁻¹ * σ⁻¹)).unit =
      Units.map (MulSemiringAction.toRingHom G L σ : L →* L) (hf₀.apply τ (τ⁻¹ * σ⁻¹)).unit *
        (hf₀.apply σ σ⁻¹).unit := Units.ext <| by
    simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass,
      MulSemiringAction.toRingHom_apply, IsUnit.unit_spec]
    have h := f₀.cocycle σ τ (τ⁻¹ * σ⁻¹); rwa [← mul_assoc τ τ⁻¹ σ⁻¹, mul_inv_cancel, one_mul] at h
  have hc2 : (hf₀.apply τ τ⁻¹).unit =
      Units.map (MulSemiringAction.toRingHom G L τ : L →* L) (hf₀.apply τ⁻¹ σ⁻¹).unit *
        (hf₀.apply τ (τ⁻¹ * σ⁻¹)).unit := Units.ext <| by
    simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass,
      MulSemiringAction.toRingHom_apply, IsUnit.unit_spec]
    have h := f₀.cocycle τ τ⁻¹ σ⁻¹; rwa [mul_inv_cancel, f₀.toFun_one_left, mul_one] at h
  have hv1 := congrArg (IsDiscreteValuationRing.dvrVal S) hc1
  have hv2 := congrArg (IsDiscreteValuationRing.dvrVal S) hc2
  rw [IsDiscreteValuationRing.dvrVal_mul, IsDiscreteValuationRing.dvrVal_mul,
    IsDiscreteValuationRing.dvrVal_smul S hGL] at hv1
  rw [IsDiscreteValuationRing.dvrVal_mul, IsDiscreteValuationRing.dvrVal_smul S hGL] at hv2
  omega
end ValuationIdentity

section ValuationSubadditiveAndCofactor
variable {G : Type w} {S : Type v}
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Group G] [MulSemiringAction G S]

private lemma toNat_addVal_cocycle_rel (f : WeakTwoCocycle G S) (hf : f.IsNonzero) (σ τ : G) :
    (IsDiscreteValuationRing.addVal S (f.toFun σ τ)).toNat +
      (IsDiscreteValuationRing.addVal S (f.toFun τ⁻¹ σ⁻¹)).toNat +
      (IsDiscreteValuationRing.addVal S (f.toFun (σ * τ) (σ * τ)⁻¹)).toNat =
    (IsDiscreteValuationRing.addVal S (f.toFun σ σ⁻¹)).toNat +
      (IsDiscreteValuationRing.addVal S (f.toFun τ τ⁻¹)).toNat := by
  have hne : ∀ x y : G, IsDiscreteValuationRing.addVal S (f.toFun x y) ≠ ⊤ :=
    fun x y ↦ IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr (hf.apply x y)
  have hc1 := congrArg (fun s ↦ (IsDiscreteValuationRing.addVal S s).toNat)
    (f.cocycle σ τ (τ⁻¹ * σ⁻¹))
  rw [← mul_assoc τ τ⁻¹ σ⁻¹, mul_inv_cancel, one_mul, IsDiscreteValuationRing.addVal_mul,
    IsDiscreteValuationRing.addVal_mul, addVal_smul, ENat.toNat_add (hne _ _) (hne _ _),
    ENat.toNat_add (hne _ _) (hne _ _)] at hc1
  have hc2 := congrArg (fun s ↦ (IsDiscreteValuationRing.addVal S s).toNat) (f.cocycle τ τ⁻¹ σ⁻¹)
  rw [mul_inv_cancel, f.toFun_one_left, mul_one, IsDiscreteValuationRing.addVal_mul,
    addVal_smul, ENat.toNat_add (hne _ _) (hne _ _)] at hc2
  rw [mul_inv_rev]; omega

/-- The **diagonal valuation subadditive map** `r_f : Group.SubadditiveMap G` attached to a
nowhere-zero `f : WeakTwoCocycle G S`, given by `r_f(σ) = (addVal S (f(σ, σ⁻¹))).toNat`. -/
noncomputable def valuationSubadditiveMap (f : WeakTwoCocycle G S) (hf : f.IsNonzero) :
    Group.SubadditiveMap G where
  toFun σ := (IsDiscreteValuationRing.addVal S (f.toFun σ σ⁻¹)).toNat
  map_one' := by simp
  map_mul_le' σ τ := by have := toNat_addVal_cocycle_rel f hf σ τ; omega

theorem valuationSubadditiveMap_def (f : WeakTwoCocycle G S) (hf : f.IsNonzero) :
    (f.valuationSubadditiveMap hf).toFun =
      fun σ ↦ (IsDiscreteValuationRing.addVal S (f.toFun σ σ⁻¹)).toNat := (rfl)

@[simp, grind =] theorem valuationSubadditiveMap_toFun (f : WeakTwoCocycle G S) (hf : f.IsNonzero)
    (σ : G) : (f.valuationSubadditiveMap hf).toFun σ =
      (IsDiscreteValuationRing.addVal S (f.toFun σ σ⁻¹)).toNat := (rfl)

/-- Coercing `(f.valuationSubadditiveMap hf).toFun σ` to `ℕ∞` recovers `addVal S (f(σ, σ⁻¹))`. -/
theorem cast_valuationSubadditiveMap_toFun (f : WeakTwoCocycle G S) (hf : f.IsNonzero) (σ : G) :
    ((f.valuationSubadditiveMap hf).toFun σ : ℕ∞) =
      IsDiscreteValuationRing.addVal S (f.toFun σ σ⁻¹) :=
  ENat.natCast_toNat (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr (hf.apply σ σ⁻¹))

/-- Inversion symmetry `r_f(σ⁻¹) = r_f(σ)` of `valuationSubadditiveMap`. -/
theorem valuationSubadditiveMap_inv (f : WeakTwoCocycle G S) (hf : f.IsNonzero) (σ : G) :
    (f.valuationSubadditiveMap hf).toFun σ⁻¹ = (f.valuationSubadditiveMap hf).toFun σ := by
  simp only [valuationSubadditiveMap_toFun, inv_inv]; rw [f.toFun_inv_self_eq σ, addVal_smul]

/-- Defect identity `r_f.defect σ τ = v(f(σ, τ)) + v(f(τ⁻¹, σ⁻¹))`. -/
theorem valuationSubadditiveMap_defect_eq (f : WeakTwoCocycle G S) (hf : f.IsNonzero) (σ τ : G) :
    (f.valuationSubadditiveMap hf).defect σ τ =
      (IsDiscreteValuationRing.addVal S (f.toFun σ τ)).toNat +
        (IsDiscreteValuationRing.addVal S (f.toFun τ⁻¹ σ⁻¹)).toNat := by
  have := toNat_addVal_cocycle_rel f hf σ τ
  rw [Group.SubadditiveMap.defect_def, valuationSubadditiveMap_toFun,
    valuationSubadditiveMap_toFun, valuationSubadditiveMap_toFun]; omega

/-- Over a finite group `G`, `(f.valuationSubadditiveMap hf).inertialSubgroup` equals
`f.unitInertialSubgroup`. -/
@[simp] theorem inertialSubgroup_valuationSubadditiveMap [Finite G] (f : WeakTwoCocycle G S)
    (hf : f.IsNonzero) :
    (f.valuationSubadditiveMap hf).inertialSubgroup = f.unitInertialSubgroup := by
  ext σ; rw [Group.SubadditiveMap.mem_inertialSubgroup_iff, mem_unitInertialSubgroup_iff,
    ← IsDiscreteValuationRing.addVal_eq_zero_iff, ← f.cast_valuationSubadditiveMap_toFun hf σ,
    Nat.cast_eq_zero]

/-- The unique unit part `c_f(σ, τ) : Sˣ` in `f(σ, τ) = c_f(σ, τ) * π ^ (addVal S (f(σ, τ))).toNat`.
-/
noncomputable def unitPart (π : S) (hπ : Irreducible π) (f : WeakTwoCocycle G S)
    (hf : f.IsNonzero) (σ τ : G) : Sˣ :=
  (IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (hf.apply σ τ) hπ).choose_spec.choose

@[simp] theorem val_unitPart_mul_pow (π : S) (hπ : Irreducible π) (f : WeakTwoCocycle G S)
    (hf : f.IsNonzero) (σ τ : G) :
    (f.unitPart π hπ hf σ τ : S) * π ^ (IsDiscreteValuationRing.addVal S (f.toFun σ τ)).toNat =
      f.toFun σ τ := by
  let ex := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (hf.apply σ τ) hπ
  have hu : f.toFun σ τ = (ex.choose_spec.choose : S) * π ^ ex.choose :=
    ex.choose_spec.choose_spec
  have hn : (IsDiscreteValuationRing.addVal S (f.toFun σ τ)).toNat = ex.choose := by
    rw [IsDiscreteValuationRing.addVal_def _ ex.choose_spec.choose hπ ex.choose hu,
      ENat.toNat_natCast]
  rw [hn]; exact hu.symm

/-- Uniqueness of `unitPart`. -/
theorem eq_unitPart_of_mul_pow_eq {π : S} (hπ : Irreducible π) (f : WeakTwoCocycle G S)
    (hf : f.IsNonzero) {σ τ : G} {u : Sˣ}
    (hu : (u : S) * π ^ (IsDiscreteValuationRing.addVal S (f.toFun σ τ)).toNat = f.toFun σ τ) :
    u = f.unitPart π hπ hf σ τ :=
  IsDiscreteValuationRing.unit_mul_pow_congr_unit hπ u (f.unitPart π hπ hf σ τ) _ _
    (hu.trans (val_unitPart_mul_pow π hπ f hf σ τ).symm)

private lemma mul_valuationCofactor_aux (π : S) (hπ : Irreducible π) (f : WeakTwoCocycle G S)
    (hf : f.IsNonzero) (σ τ : G) :
    f.toFun σ τ * ((↑(f.unitPart π hπ hf σ τ * f.unitPart π hπ hf τ⁻¹ σ⁻¹)⁻¹ : S) *
        (uniformizerActionUnit π hπ σ : S) ^ (f.valuationSubadditiveMap hf).toFun τ *
        f.toFun τ⁻¹ σ⁻¹) =
      (uniformizerCoboundary π hπ (f.valuationSubadditiveMap hf)).toFun σ τ := by
  conv_lhs => rw [← val_unitPart_mul_pow π hπ f hf σ τ, ← val_unitPart_mul_pow π hπ f hf τ⁻¹ σ⁻¹]
  have hinv : ((f.unitPart π hπ hf σ τ * f.unitPart π hπ hf τ⁻¹ σ⁻¹ : Sˣ) : S) *
      (↑(f.unitPart π hπ hf σ τ * f.unitPart π hπ hf τ⁻¹ σ⁻¹)⁻¹ : S) = 1 := Units.mul_inv _
  rw [Units.val_mul] at hinv
  rw [uniformizerCoboundary_toFun, f.valuationSubadditiveMap_defect_eq hf σ τ, pow_add]
  linear_combination (uniformizerActionUnit π hπ σ : S) ^ (f.valuationSubadditiveMap hf).toFun τ *
    π ^ (IsDiscreteValuationRing.addVal S (f.toFun σ τ)).toNat *
    π ^ (IsDiscreteValuationRing.addVal S (f.toFun τ⁻¹ σ⁻¹)).toNat * hinv

private lemma cocycle_of_mul_eq_cocycle {M : Type*} [CommRing M] [IsDomain M]
    [MulSemiringAction G M] {f b : WeakTwoCocycle G M} (hf : f.IsNonzero) {h : G → G → M}
    (hfb : ∀ σ τ, f.toFun σ τ * h σ τ = b.toFun σ τ) :
    (∀ τ, h 1 τ = 1) ∧ (∀ σ, h σ 1 = 1) ∧
      ∀ σ τ ρ, h σ τ * h (σ * τ) ρ = σ • h τ ρ * h σ (τ * ρ) := by
  refine ⟨fun τ ↦ by have h1 := hfb 1 τ; rwa [f.toFun_one_left, b.toFun_one_left, one_mul] at h1,
    fun σ ↦ by have h1 := hfb σ 1; rwa [f.toFun_one_right, b.toFun_one_right, one_mul] at h1,
    fun σ τ ρ ↦ mul_left_cancel₀ (mul_ne_zero (hf.apply σ τ) (hf.apply (σ * τ) ρ)) ?_⟩
  calc f.toFun σ τ * f.toFun (σ * τ) ρ * (h σ τ * h (σ * τ) ρ)
      = b.toFun σ τ * b.toFun (σ * τ) ρ := by rw [← hfb, ← hfb]; ring
    _ = (σ • (f.toFun τ ρ * h τ ρ)) * (f.toFun σ (τ * ρ) * h σ (τ * ρ)) := by
        rw [b.cocycle σ τ ρ, hfb, hfb]
    _ = f.toFun σ τ * f.toFun (σ * τ) ρ * (σ • h τ ρ * h σ (τ * ρ)) := by
        rw [smul_mul']
        linear_combination (σ • h τ ρ * h σ (τ * ρ)) * (f.cocycle σ τ ρ).symm

/-- The integral **valuation cofactor** `h₀ : WeakTwoCocycle G S` satisfying
`f * h₀ = uniformizerCoboundary π hπ (f.valuationSubadditiveMap hf)`. -/
noncomputable def valuationCofactor (π : S) (hπ : Irreducible π) (f : WeakTwoCocycle G S)
    (hf : f.IsNonzero) : WeakTwoCocycle G S where
  toFun σ τ :=
    (↑(f.unitPart π hπ hf σ τ * f.unitPart π hπ hf τ⁻¹ σ⁻¹)⁻¹ : S) *
      (uniformizerActionUnit π hπ σ : S) ^ (f.valuationSubadditiveMap hf).toFun τ * f.toFun τ⁻¹ σ⁻¹
  map_one_left' := (cocycle_of_mul_eq_cocycle hf (mul_valuationCofactor_aux π hπ f hf)).1
  map_one_right' := (cocycle_of_mul_eq_cocycle hf (mul_valuationCofactor_aux π hπ f hf)).2.1
  cocycle' := (cocycle_of_mul_eq_cocycle hf (mul_valuationCofactor_aux π hπ f hf)).2.2

theorem valuationCofactor_def (π : S) (hπ : Irreducible π) (f : WeakTwoCocycle G S)
    (hf : f.IsNonzero) : (f.valuationCofactor π hπ hf).toFun = fun σ τ ↦
      (↑(f.unitPart π hπ hf σ τ * f.unitPart π hπ hf τ⁻¹ σ⁻¹)⁻¹ : S) *
        (uniformizerActionUnit π hπ σ : S) ^ (f.valuationSubadditiveMap hf).toFun τ *
        f.toFun τ⁻¹ σ⁻¹ := (rfl)

@[simp, grind =] theorem valuationCofactor_toFun (π : S) (hπ : Irreducible π)
    (f : WeakTwoCocycle G S) (hf : f.IsNonzero) (σ τ : G) :
    (f.valuationCofactor π hπ hf).toFun σ τ =
      (↑(f.unitPart π hπ hf σ τ * f.unitPart π hπ hf τ⁻¹ σ⁻¹)⁻¹ : S) *
        (uniformizerActionUnit π hπ σ : S) ^ (f.valuationSubadditiveMap hf).toFun τ *
        f.toFun τ⁻¹ σ⁻¹ := (rfl)

/-- Cofactor identity `f * f.valuationCofactor π hπ hf = b_{r_f}`. -/
@[simp] theorem mul_valuationCofactor (π : S) (hπ : Irreducible π) (f : WeakTwoCocycle G S)
    (hf : f.IsNonzero) :
    f * f.valuationCofactor π hπ hf =
      uniformizerCoboundary π hπ (f.valuationSubadditiveMap hf) :=
  WeakTwoCocycle.ext (funext₂ (mul_valuationCofactor_aux π hπ f hf))

/-- `f.valuationCofactor π hπ hf` is nowhere-zero. -/
theorem isNonzero_valuationCofactor (π : S) (hπ : Irreducible π) (f : WeakTwoCocycle G S)
    (hf : f.IsNonzero) : (f.valuationCofactor π hπ hf).IsNonzero :=
  (isNonzero_iff _).mpr fun σ τ ↦ right_ne_zero_of_mul <| by
    change (f * f.valuationCofactor π hπ hf).toFun σ τ ≠ 0
    rw [mul_valuationCofactor]
    exact (isNonzero_uniformizerCoboundary π hπ (f.valuationSubadditiveMap hf)).apply σ τ
end ValuationSubadditiveAndCofactor

section CeilHalfCofactor
variable {G : Type w} {S : Type v} {L : Type*}
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [Field L] [Algebra S L] [IsFractionRing S L]
  [Group G] [MulSemiringAction G S] [MulSemiringAction G L]

private lemma comap_mul_ceilHalfCofactor_aux
    (hGL : ∀ (σ : G) (s : S), algebraMap S L (σ • s) = σ • algebraMap S L s)
    (π : S) (hπ : Irreducible π) (f : WeakTwoCocycle G S) (hf : f.IsNonzero) (σ τ : G) :
    (f.comap (MonoidHom.id G) (algebraMap S L) hGL).toFun σ τ *
      ((algebraMap S L (f.toFun σ τ))⁻¹ *
        algebraMap S L
          ((uniformizerCoboundary π hπ (f.valuationSubadditiveMap hf).ceilHalf).toFun σ τ)) =
      ((uniformizerCoboundary π hπ (f.valuationSubadditiveMap hf).ceilHalf).comap
        (MonoidHom.id G) (algebraMap S L) hGL).toFun σ τ := by
  have hfL : algebraMap S L (f.toFun σ τ) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (hf.apply σ τ))
  simp [mul_inv_cancel_left₀ hfL]

/-- The fraction-field **ceiling-half cofactor** `h₁ = f⁻¹ * b_{(r_f)_/} : WeakTwoCocycle G L`. -/
noncomputable def ceilHalfCofactor
    (hGL : ∀ (σ : G) (s : S), algebraMap S L (σ • s) = σ • algebraMap S L s)
    (π : S) (hπ : Irreducible π) (f : WeakTwoCocycle G S) (hf : f.IsNonzero) :
    WeakTwoCocycle G L :=
  have hfL := comap_isNonzero (MonoidHom.id G) (algebraMap S L) hGL (IsFractionRing.injective S L)
    hf
  have hcoc := cocycle_of_mul_eq_cocycle hfL (comap_mul_ceilHalfCofactor_aux hGL π hπ f hf)
  ⟨fun σ τ ↦ (algebraMap S L (f.toFun σ τ))⁻¹ *
      algebraMap S L
        ((uniformizerCoboundary π hπ (f.valuationSubadditiveMap hf).ceilHalf).toFun σ τ),
    hcoc.1, hcoc.2.1, hcoc.2.2⟩

theorem ceilHalfCofactor_def
    (hGL : ∀ (σ : G) (s : S), algebraMap S L (σ • s) = σ • algebraMap S L s)
    (π : S) (hπ : Irreducible π) (f : WeakTwoCocycle G S) (hf : f.IsNonzero) :
    (f.ceilHalfCofactor hGL π hπ hf).toFun = fun σ τ ↦
      (algebraMap S L (f.toFun σ τ))⁻¹ *
        algebraMap S L
          ((uniformizerCoboundary π hπ (f.valuationSubadditiveMap hf).ceilHalf).toFun σ τ) := (rfl)

@[simp, grind =] theorem ceilHalfCofactor_toFun
    (hGL : ∀ (σ : G) (s : S), algebraMap S L (σ • s) = σ • algebraMap S L s)
    (π : S) (hπ : Irreducible π) (f : WeakTwoCocycle G S) (hf : f.IsNonzero) (σ τ : G) :
    (f.ceilHalfCofactor hGL π hπ hf).toFun σ τ =
      (algebraMap S L (f.toFun σ τ))⁻¹ *
        algebraMap S L
          ((uniformizerCoboundary π hπ (f.valuationSubadditiveMap hf).ceilHalf).toFun σ τ) := (rfl)

/-- `ceilHalfCofactor` is unit-valued over `L`. -/
theorem isUnitValued_ceilHalfCofactor
    (hGL : ∀ (σ : G) (s : S), algebraMap S L (σ • s) = σ • algebraMap S L s)
    (π : S) (hπ : Irreducible π) (f : WeakTwoCocycle G S) (hf : f.IsNonzero) :
    (f.ceilHalfCofactor hGL π hπ hf).IsUnitValued :=
  (isUnitValued_iff _).mpr fun σ τ ↦ by
    have hfL : algebraMap S L (f.toFun σ τ) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero (hf.apply σ τ))
    have hbL : algebraMap S L
        ((uniformizerCoboundary π hπ (f.valuationSubadditiveMap hf).ceilHalf).toFun σ τ) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero
        ((isNonzero_uniformizerCoboundary π hπ (f.valuationSubadditiveMap hf).ceilHalf).apply σ τ))
    exact IsUnit.mk0 _ (mul_ne_zero (inv_ne_zero hfL) hbL)

/-- Product identity `f_L * h₁ = (b_{(r_f)_/})_L` in `WeakTwoCocycle G L`. -/
@[simp] theorem comap_mul_ceilHalfCofactor
    (hGL : ∀ (σ : G) (s : S), algebraMap S L (σ • s) = σ • algebraMap S L s)
    (π : S) (hπ : Irreducible π) (f : WeakTwoCocycle G S) (hf : f.IsNonzero) :
    f.comap (MonoidHom.id G) (algebraMap S L) hGL * f.ceilHalfCofactor hGL π hπ hf =
      (uniformizerCoboundary π hπ (f.valuationSubadditiveMap hf).ceilHalf).comap
        (MonoidHom.id G) (algebraMap S L) hGL :=
  WeakTwoCocycle.ext (funext₂ (comap_mul_ceilHalfCofactor_aux hGL π hπ f hf))

/-- Exact diagonal valuation formula `v_S(h₁(σ, σ⁻¹)) = 2 * (r_f)_/(σ) - r_f(σ)`. -/
theorem dvrVal_ceilHalfCofactor_eq
    (hGL : ∀ (σ : G) (s : S), algebraMap S L (σ • s) = σ • algebraMap S L s)
    (π : S) (hπ : Irreducible π) (f : WeakTwoCocycle G S) (hf : f.IsNonzero) (σ : G) :
    IsDiscreteValuationRing.dvrVal S
      ((isUnitValued_ceilHalfCofactor hGL π hπ f hf).apply σ σ⁻¹).unit =
      2 * ((f.valuationSubadditiveMap hf).ceilHalf.toFun σ : ℤ) -
        ((f.valuationSubadditiveMap hf).toFun σ : ℤ) := by
  set hh₁ := isUnitValued_ceilHalfCofactor hGL π hπ f hf
  have hfL : algebraMap S L (f.toFun σ σ⁻¹) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (hf.apply σ σ⁻¹))
  let b := uniformizerCoboundary π hπ (f.valuationSubadditiveMap hf).ceilHalf
  have hb0 : b.toFun σ σ⁻¹ ≠ 0 :=
    (isNonzero_uniformizerCoboundary π hπ (f.valuationSubadditiveMap hf).ceilHalf).apply σ σ⁻¹
  have hbL : algebraMap S L (b.toFun σ σ⁻¹) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hb0)
  have hu_eq : Units.mk0 (algebraMap S L (f.toFun σ σ⁻¹)) hfL * (hh₁.apply σ σ⁻¹).unit =
      Units.mk0 (algebraMap S L (b.toFun σ σ⁻¹)) hbL := Units.ext <| by
    simp only [Units.val_mul, Units.val_mk0, IsUnit.unit_spec]
    have hm := congrArg (fun c ↦ c.toFun σ σ⁻¹) (comap_mul_ceilHalfCofactor hGL π hπ f hf)
    simpa only [toFun_mul, comap_toFun, MonoidHom.id_apply] using hm
  have hv := congrArg (IsDiscreteValuationRing.dvrVal S) hu_eq
  rw [IsDiscreteValuationRing.dvrVal_mul,
    IsDiscreteValuationRing.dvrVal_algebraMap_eq_addVal S (hf.apply σ σ⁻¹) hfL,
    IsDiscreteValuationRing.dvrVal_algebraMap_eq_addVal S hb0 hbL,
    addVal_uniformizerCoboundary, ENat.toNat_natCast] at hv
  have hdef : (f.valuationSubadditiveMap hf).ceilHalf.defect σ σ⁻¹ =
      2 * (f.valuationSubadditiveMap hf).ceilHalf.toFun σ := by
    rw [Group.SubadditiveMap.defect_def, mul_inv_cancel, Group.SubadditiveMap.toFun_one,
      Nat.sub_zero, Group.SubadditiveMap.ceilHalf_toFun, Group.SubadditiveMap.ceilHalf_toFun,
      f.valuationSubadditiveMap_inv hf σ, two_mul]
  rw [hdef, Nat.cast_mul, Nat.cast_ofNat, ← f.valuationSubadditiveMap_toFun hf σ] at hv
  omega

/-- Diagonal valuation bounds `0 ≤ v_S(h₁(σ, σ⁻¹)) ≤ 1` for `ceilHalfCofactor`. -/
theorem dvrVal_ceilHalfCofactor_bounds
    (hGL : ∀ (σ : G) (s : S), algebraMap S L (σ • s) = σ • algebraMap S L s)
    (π : S) (hπ : Irreducible π) (f : WeakTwoCocycle G S) (hf : f.IsNonzero) (σ : G) :
    0 ≤ IsDiscreteValuationRing.dvrVal S
        ((isUnitValued_ceilHalfCofactor hGL π hπ f hf).apply σ σ⁻¹).unit ∧
      IsDiscreteValuationRing.dvrVal S
        ((isUnitValued_ceilHalfCofactor hGL π hπ f hf).apply σ σ⁻¹).unit ≤ 1 := by
  rw [dvrVal_ceilHalfCofactor_eq]
  have := (f.valuationSubadditiveMap hf).le_two_mul_ceilHalf σ
  have := (f.valuationSubadditiveMap hf).two_mul_ceilHalf_sub_le_one σ
  omega

/-- **Existence of bounded-defect ceiling-half cofactor.** For every nowhere-zero
`f : WeakTwoCocycle G S` over a DVR `S` with uniformizer `π` and fraction field `L`, there exists a
unit-valued `h₁ : WeakTwoCocycle G L` with `f_L * h₁ = (b_{(r_f)_/})_L` and
`0 ≤ dvrVal S (hh₁.apply σ σ⁻¹).unit ≤ 1` for all `σ : G`. -/
theorem exists_isUnitValued_mul_eq_uniformizerCoboundary_and_dvrVal_le_one
    (hGL : ∀ (σ : G) (s : S), algebraMap S L (σ • s) = σ • algebraMap S L s)
    (π : S) (hπ : Irreducible π) (f : WeakTwoCocycle G S) (hf : f.IsNonzero) :
    ∃ (h₁ : WeakTwoCocycle G L) (hh₁ : h₁.IsUnitValued),
      f.comap (MonoidHom.id G) (algebraMap S L) hGL * h₁ =
        (uniformizerCoboundary π hπ (f.valuationSubadditiveMap hf).ceilHalf).comap
          (MonoidHom.id G) (algebraMap S L) hGL ∧
      ∀ σ : G,
        0 ≤ IsDiscreteValuationRing.dvrVal S (hh₁.apply σ σ⁻¹).unit ∧
          IsDiscreteValuationRing.dvrVal S (hh₁.apply σ σ⁻¹).unit ≤ 1 :=
  ⟨f.ceilHalfCofactor hGL π hπ hf, isUnitValued_ceilHalfCofactor hGL π hπ f hf,
    comap_mul_ceilHalfCofactor hGL π hπ f hf, dvrVal_ceilHalfCofactor_bounds hGL π hπ f hf⟩
end CeilHalfCofactor
end WeakTwoCocycle
end PaperLib.Algebra
