module

public import PaperLib.RingTheory.Valuation.AlgebraicExtension
public import PaperLib.RingTheory.Valuation.FundamentalInequality
public import Mathlib.FieldTheory.Relrank
public import TauCeti.RingTheory.Valuation.ValuationSubring

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Ambient Residue Subfield Lattice and Divisible-Hull Division

This module develops basic arithmetic infrastructure for divisible-hull valuations alongside the
functorial residue subfield lattice inside an ambient valued field:

- `WithTop.divNat`: natural division by `n : ℕ` on `WithTop Γ` (`⊤.divNat n = ⊤`,
  `(γ : WithTop Γ).divNat n = DivisibleBy.div γ n`), with cancellation, order-equivalence,
  additivity, and subtraction laws.
- `AddValuation.toDivisibleHull`: canonical embedding of `v : AddValuation R (WithTop Γ)` into
  `WithTop (DivisibleHull Γ)`, preserving inequalities, pullbacks, supports, and valuation
  subrings.
- Ambient residue subfield lattice (`ValuationSubring.residueEmbed`,
  `ValuationSubring.residueSubfield`, `ValuationSubring.residueFieldEquivResidueSubfield`,
  `ValuationSubring.residueIntermediateField`, `ValuationSubring.residue_relfinrank_le`, and
  `AddValuation` companions): functorial inclusions of residue fields `κ(B ∩ φ⁻¹(B)) ↪ κ(B)` inside
  the single ambient residue field `IsLocalRing.ResidueField B`, relative finrank bound
  `[Ev : Fv] ≤ [E : F]`, and monotonicity of value groups on intermediate fields.

## Main declarations

- `WithTop.divNat`, `WithTop.divNat_def`, `WithTop.divNat_top`, `WithTop.divNat_coe`,
  `WithTop.nsmul_divNat`, `WithTop.divNat_nsmul`, `WithTop.divNat_le_iff`, `WithTop.le_divNat_iff`,
  `WithTop.divNat_lt_iff`, `WithTop.lt_divNat_iff`, `WithTop.divNat_eq_iff`, `WithTop.divNat_add`,
  `WithTop.divNat_sub`, `WithTop.divNat_divNat`: divisible-hull division on `WithTop Γ`.
- `AddValuation.toDivisibleHull`, `AddValuation.toDivisibleHull_def`,
  `AddValuation.toDivisibleHull_apply`, `AddValuation.toDivisibleHull_le_iff`,
  `AddValuation.toDivisibleHull_lt_iff`, `AddValuation.toDivisibleHull_eq_iff`,
  `AddValuation.toDivisibleHull_comap`, `AddValuation.supp_toDivisibleHull`,
  `AddValuation.valuationSubring_toDivisibleHull`: divisible-hull embedding of additive valuations.
- `ValuationSubring.residueEmbed`, `ValuationSubring.residueSubfield`,
  `ValuationSubring.residueFieldEquivResidueSubfield`, `ValuationSubring.residueIntermediateField`,
  `ValuationSubring.residue_relfinrank_le`: ambient residue subfield lattice and relative degree
  bound.
- `AddValuation.residueEmbed`, `AddValuation.residueSubfield`,
  `AddValuation.residueIntermediateField`, `AddValuation.valueGroup_intermediateField_mono`:
  additive valuation residue subfield lattice and value-group monotonicity.
-/

@[expose] public section

open IsLocalRing

/-! ### 1. Divisible-Hull Division on `WithTop` and Embedding of Additive Valuations -/

namespace WithTop

section DivNatBasic

variable {Γ : Type*} [AddMonoid Γ] [DivisibleBy Γ ℕ]

/-- Division by a natural number `n` on `WithTop Γ`, mapping `⊤` to `⊤` and `(γ : WithTop Γ)` to
`(DivisibleBy.div γ n : WithTop Γ)`. -/
noncomputable def divNat (x : WithTop Γ) (n : ℕ) : WithTop Γ :=
  WithTop.map (fun γ ↦ DivisibleBy.div γ n) x

theorem divNat_def (x : WithTop Γ) (n : ℕ) :
    x.divNat n = WithTop.map (fun γ ↦ DivisibleBy.div γ n) x := by rfl

@[simp, grind =]
theorem divNat_top (n : ℕ) : (⊤ : WithTop Γ).divNat n = ⊤ := rfl

@[simp, grind =]
theorem divNat_coe (γ : Γ) (n : ℕ) :
    (γ : WithTop Γ).divNat n = ((DivisibleBy.div γ n : Γ) : WithTop Γ) := rfl

end DivNatBasic

section DivNatTop

variable {Γ : Type*} [AddMonoid Γ]

private theorem nsmul_top_of_ne_zero {n : ℕ} (hn : n ≠ 0) : n • (⊤ : WithTop Γ) = ⊤ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [succ_nsmul, WithTop.add_top]

end DivNatTop

section DivNatMonoid

variable {Γ : Type*} [AddMonoid Γ] [DivisibleBy Γ ℕ]

theorem nsmul_divNat {n : ℕ} (hn : n ≠ 0) (x : WithTop Γ) : n • x.divNat n = x := by
  cases x with
  | top => rw [divNat_top, nsmul_top_of_ne_zero hn]
  | coe γ => rw [divNat_coe, ← WithTop.coe_nsmul, DivisibleBy.div_cancel _ hn]

theorem divNat_one (x : WithTop Γ) : x.divNat 1 = x := by
  simpa using nsmul_divNat one_ne_zero x

end DivNatMonoid

section DivNatOrderedNoDiv

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

private theorem nsmul_le_nsmul_iff_of_ne_zero {n : ℕ} (hn : n ≠ 0) {x y : WithTop Γ} :
    n • x ≤ n • y ↔ x ≤ y := by
  cases x with
  | top =>
    cases y with
    | top => simp [nsmul_top_of_ne_zero hn]
    | coe β => simp [nsmul_top_of_ne_zero hn, ← WithTop.coe_nsmul]
  | coe α =>
    cases y with
    | top => simp [nsmul_top_of_ne_zero hn, ← WithTop.coe_nsmul]
    | coe β =>
      rw [← WithTop.coe_nsmul, ← WithTop.coe_nsmul, WithTop.coe_le_coe, WithTop.coe_le_coe,
        nsmul_le_nsmul_iff_right hn]

private theorem nsmul_lt_nsmul_iff_of_ne_zero {n : ℕ} (hn : n ≠ 0) {x y : WithTop Γ} :
    n • x < n • y ↔ x < y := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, nsmul_le_nsmul_iff_of_ne_zero hn,
    nsmul_le_nsmul_iff_of_ne_zero hn]

end DivNatOrderedNoDiv

section DivNatOrdered

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [DivisibleBy Γ ℕ]

private theorem div_zero_left {n : ℕ} (hn : n ≠ 0) : DivisibleBy.div (0 : Γ) n = 0 := by
  apply nsmul_right_injective hn
  change n • DivisibleBy.div (0 : Γ) n = n • (0 : Γ)
  rw [DivisibleBy.div_cancel _ hn, nsmul_zero]

private theorem div_nsmul_eq {n : ℕ} (hn : n ≠ 0) (γ : Γ) : DivisibleBy.div (n • γ) n = γ :=
  nsmul_right_injective hn (DivisibleBy.div_cancel (n • γ) hn)

theorem divNat_zero_left {n : ℕ} (hn : n ≠ 0) : (0 : WithTop Γ).divNat n = 0 := by
  change ((0 : Γ) : WithTop Γ).divNat n = ((0 : Γ) : WithTop Γ)
  rw [divNat_coe, div_zero_left hn]

theorem divNat_nsmul {n : ℕ} (hn : n ≠ 0) (x : WithTop Γ) : (n • x).divNat n = x := by
  cases x with
  | top => rw [nsmul_top_of_ne_zero hn, divNat_top]
  | coe γ => rw [← WithTop.coe_nsmul, divNat_coe, div_nsmul_eq hn]

theorem divNat_le_iff {n : ℕ} (hn : n ≠ 0) {x y : WithTop Γ} : x.divNat n ≤ y ↔ x ≤ n • y := by
  rw [← nsmul_le_nsmul_iff_of_ne_zero hn, nsmul_divNat hn]

theorem le_divNat_iff {n : ℕ} (hn : n ≠ 0) {x y : WithTop Γ} : x ≤ y.divNat n ↔ n • x ≤ y := by
  rw [← nsmul_le_nsmul_iff_of_ne_zero hn, nsmul_divNat hn]

theorem divNat_lt_iff {n : ℕ} (hn : n ≠ 0) {x y : WithTop Γ} : x.divNat n < y ↔ x < n • y := by
  rw [← nsmul_lt_nsmul_iff_of_ne_zero hn, nsmul_divNat hn]

theorem lt_divNat_iff {n : ℕ} (hn : n ≠ 0) {x y : WithTop Γ} : x < y.divNat n ↔ n • x < y := by
  rw [← nsmul_lt_nsmul_iff_of_ne_zero hn, nsmul_divNat hn]

theorem divNat_eq_iff {n : ℕ} (hn : n ≠ 0) {x y : WithTop Γ} : x.divNat n = y ↔ x = n • y := by
  rw [le_antisymm_iff, le_antisymm_iff, divNat_le_iff hn, le_divNat_iff hn]

theorem divNat_add {n : ℕ} (hn : n ≠ 0) (x y : WithTop Γ) :
    (x + y).divNat n = x.divNat n + y.divNat n := by
  apply (divNat_eq_iff hn).mpr
  rw [nsmul_add, nsmul_divNat hn, nsmul_divNat hn]

theorem divNat_sub {n : ℕ} (hn : n ≠ 0) {x y : WithTop Γ} (hy : y ≠ ⊤) :
    (x - y).divNat n = x.divNat n - y.divNat n := by
  cases y with
  | top => exact absurd rfl hy
  | coe β =>
    cases x with
    | top => simp [divNat_top]
    | coe α =>
      change ((α - β : Γ) : WithTop Γ).divNat n =
        ((DivisibleBy.div α n - DivisibleBy.div β n : Γ) : WithTop Γ)
      rw [divNat_coe, WithTop.coe_inj]
      apply nsmul_right_injective hn
      change n • DivisibleBy.div (α - β) n = n • (DivisibleBy.div α n - DivisibleBy.div β n)
      rw [DivisibleBy.div_cancel _ hn, smul_sub, DivisibleBy.div_cancel _ hn,
        DivisibleBy.div_cancel _ hn]

theorem divNat_divNat {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (x : WithTop Γ) :
    (x.divNat m).divNat n = x.divNat (m * n) := by
  rw [divNat_eq_iff hn, divNat_eq_iff hm, ← mul_smul, nsmul_divNat (mul_ne_zero hm hn)]

end DivNatOrdered

end WithTop

namespace AddValuation

section ToDivisibleHull

variable {R Γ : Type*} [Ring R] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

private theorem divisibleHull_coe_strictMono : StrictMono ((↑) : Γ → DivisibleHull Γ) :=
  (DivisibleHull.coeOrderAddMonoidHom Γ).monotone'.strictMono_of_injective
    DivisibleHull.coe_injective

/-- Canonical embedding of an additive valuation `v : AddValuation R (WithTop Γ)` into
`WithTop (DivisibleHull Γ)`. -/
noncomputable def toDivisibleHull (v : AddValuation R (WithTop Γ)) :
    AddValuation R (WithTop (DivisibleHull Γ)) :=
  v.map (DivisibleHull.coeOrderAddMonoidHom Γ).withTopMap (OrderAddMonoidHom.withTopMap_top _)

theorem toDivisibleHull_def (v : AddValuation R (WithTop Γ)) :
    v.toDivisibleHull =
      v.map (DivisibleHull.coeOrderAddMonoidHom Γ).withTopMap
        (OrderAddMonoidHom.withTopMap_top _) := by rfl

@[simp, grind =]
theorem toDivisibleHull_apply (v : AddValuation R (WithTop Γ)) (x : R) :
    v.toDivisibleHull x = WithTop.map ((↑) : Γ → DivisibleHull Γ) (v x) :=
  OrderAddMonoidHom.withTopMap_apply _ _

theorem toDivisibleHull_le_iff (v : AddValuation R (WithTop Γ)) (x y : R) :
    v.toDivisibleHull x ≤ v.toDivisibleHull y ↔ v x ≤ v y := by
  rw [toDivisibleHull_apply, toDivisibleHull_apply]
  cases vx : v x with
  | top => cases vy : v y <;> simp
  | coe α =>
    cases vy : v y with
    | top => simp
    | coe β =>
      simp only [WithTop.map_coe, WithTop.coe_le_coe]
      exact (divisibleHull_coe_strictMono (Γ := Γ)).le_iff_le

theorem toDivisibleHull_lt_iff (v : AddValuation R (WithTop Γ)) (x y : R) :
    v.toDivisibleHull x < v.toDivisibleHull y ↔ v x < v y := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, toDivisibleHull_le_iff, toDivisibleHull_le_iff]

theorem toDivisibleHull_eq_iff (v : AddValuation R (WithTop Γ)) (x y : R) :
    v.toDivisibleHull x = v.toDivisibleHull y ↔ v x = v y := by
  rw [le_antisymm_iff, le_antisymm_iff, toDivisibleHull_le_iff, toDivisibleHull_le_iff]

@[simp]
theorem toDivisibleHull_comap {S : Type*} [Ring S] (φ : S →+* R)
    (v : AddValuation R (WithTop Γ)) :
    (v.comap φ).toDivisibleHull = v.toDivisibleHull.comap φ := by
  ext s; simp [comap_apply, toDivisibleHull_apply]

theorem supp_toDivisibleHull {C : Type*} [CommRing C] (v : AddValuation C (WithTop Γ)) :
    v.toDivisibleHull.supp = v.supp := by
  ext x; simp [mem_supp_iff, toDivisibleHull_apply]

@[simp]
theorem valuationSubring_toDivisibleHull {K : Type*} [Field K]
    (v : AddValuation K (WithTop Γ)) :
    v.toDivisibleHull.valuationSubring = v.valuationSubring := by
  ext x
  rw [mem_valuationSubring_iff, mem_valuationSubring_iff, toDivisibleHull_apply]
  cases hx : v x with
  | top => simp
  | coe γ =>
    simp only [WithTop.map_coe, ← WithTop.coe_zero, WithTop.coe_le_coe]
    have h0 : (0 : DivisibleHull Γ) = ((0 : Γ) : DivisibleHull Γ) :=
      (_root_.map_zero (DivisibleHull.coeOrderAddMonoidHom Γ)).symm
    rw [h0]
    exact (divisibleHull_coe_strictMono (Γ := Γ)).le_iff_le

end ToDivisibleHull

end AddValuation

/-! ### 2. Ambient Residue Subfield Lattice -/

namespace ValuationSubring

section ResidueSubfieldLattice

variable {Ω : Type*} [Field Ω]

/-- Canonical injective residue field embedding `κ(B ∩ φ⁻¹(B)) →+* κ(B)` induced by any ring
homomorphism `φ : F →+* Ω` from a field `F`. -/
noncomputable def residueEmbed (B : ValuationSubring Ω) {F : Type*} [Field F] (φ : F →+* Ω) :
    IsLocalRing.ResidueField (B.comap φ) →+* IsLocalRing.ResidueField B :=
  have : IsLocalHom (φ.restrict (B.comap φ) B fun _ hx ↦ mem_comap.mp hx) :=
    ValuationSubring.isLocalHom_restrict B φ rfl
  IsLocalRing.ResidueField.map (φ.restrict (B.comap φ) B fun _ hx ↦ mem_comap.mp hx)

theorem residueEmbed_def (B : ValuationSubring Ω) {F : Type*} [Field F] (φ : F →+* Ω) :
    B.residueEmbed φ =
      have : IsLocalHom (φ.restrict (B.comap φ) B fun _ hx ↦ mem_comap.mp hx) :=
        ValuationSubring.isLocalHom_restrict B φ rfl
      IsLocalRing.ResidueField.map (φ.restrict (B.comap φ) B fun _ hx ↦ mem_comap.mp hx) := by
  rfl

@[simp, grind =]
theorem residueEmbed_residue (B : ValuationSubring Ω) {F : Type*} [Field F] (φ : F →+* Ω)
    (x : B.comap φ) :
    B.residueEmbed φ (IsLocalRing.residue (B.comap φ) x) =
      IsLocalRing.residue B ⟨φ x.1, mem_comap.mp x.2⟩ := by
  have : IsLocalHom (φ.restrict (B.comap φ) B fun _ hx ↦ mem_comap.mp hx) :=
    ValuationSubring.isLocalHom_restrict B φ rfl
  exact IsLocalRing.ResidueField.map_residue _ x

theorem residueEmbed_injective (B : ValuationSubring Ω) {F : Type*} [Field F] (φ : F →+* Ω) :
    Function.Injective (B.residueEmbed φ) :=
  RingHom.injective (B.residueEmbed φ)

theorem residueEmbed_id_apply (B : ValuationSubring Ω) (x : B.comap (RingHom.id Ω)) :
    B.residueEmbed (RingHom.id Ω) (IsLocalRing.residue (B.comap (RingHom.id Ω)) x) =
      IsLocalRing.residue B ⟨x.1, mem_comap.mp x.2⟩ := by
  rw [residueEmbed_residue]; rfl

theorem residueEmbed_comp (B : ValuationSubring Ω) {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (φ : F₁ →+* F₂) (ψ : F₂ →+* Ω) :
    (B.residueEmbed ψ).comp ((B.comap ψ).residueEmbed φ) = B.residueEmbed (ψ.comp φ) := by
  ext r
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
  simp only [RingHom.comp_apply, residueEmbed_residue]
  rfl

/-- Image subfield of `κ(B ∩ φ⁻¹(B))` inside the ambient residue field `κ(B)`. -/
noncomputable def residueSubfield (B : ValuationSubring Ω) {F : Type*} [Field F] (φ : F →+* Ω) :
    Subfield (IsLocalRing.ResidueField B) :=
  (B.residueEmbed φ).fieldRange

theorem residueSubfield_def (B : ValuationSubring Ω) {F : Type*} [Field F] (φ : F →+* Ω) :
    B.residueSubfield φ = (B.residueEmbed φ).fieldRange := by rfl

@[simp, grind =]
theorem mem_residueSubfield_iff (B : ValuationSubring Ω) {F : Type*} [Field F] (φ : F →+* Ω)
    {r : IsLocalRing.ResidueField B} :
    r ∈ B.residueSubfield φ ↔ ∃ (x : F) (hx : φ x ∈ B), IsLocalRing.residue B ⟨φ x, hx⟩ = r := by
  change r ∈ Set.range (B.residueEmbed φ) ↔ _
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective a
    exact ⟨x, mem_comap.mp hx, (B.residueEmbed_residue φ ⟨x, hx⟩).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨IsLocalRing.residue (B.comap φ) ⟨x, mem_comap.mpr hx⟩,
      B.residueEmbed_residue φ ⟨x, mem_comap.mpr hx⟩⟩

theorem residue_mem_residueSubfield (B : ValuationSubring Ω) {F : Type*} [Field F] (φ : F →+* Ω)
    {x : F} (hx : φ x ∈ B) :
    IsLocalRing.residue B ⟨φ x, hx⟩ ∈ B.residueSubfield φ :=
  (B.mem_residueSubfield_iff φ).mpr ⟨x, hx, rfl⟩

@[simp]
theorem residueSubfield_id (B : ValuationSubring Ω) :
    B.residueSubfield (RingHom.id Ω) = ⊤ := by
  ext r
  simp only [Subfield.mem_top, iff_true, mem_residueSubfield_iff, RingHom.id_apply]
  obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective r
  exact ⟨x, hx, rfl⟩

theorem residueSubfield_comp_le (B : ValuationSubring Ω) {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (φ : F₁ →+* F₂) (ψ : F₂ →+* Ω) :
    B.residueSubfield (ψ.comp φ) ≤ B.residueSubfield ψ := by
  intro r hr
  obtain ⟨x, hx, rfl⟩ := (B.mem_residueSubfield_iff (ψ.comp φ)).mp hr
  exact (B.mem_residueSubfield_iff ψ).mpr ⟨φ x, hx, rfl⟩

theorem residueSubfield_mono_of_le (B : ValuationSubring Ω) {k : Type*} [Field k] [Algebra k Ω]
    {E₁ E₂ : IntermediateField k Ω} (h : E₁ ≤ E₂) :
    B.residueSubfield E₁.val.toRingHom ≤ B.residueSubfield E₂.val.toRingHom := by
  intro r hr
  obtain ⟨x, hx, rfl⟩ := (B.mem_residueSubfield_iff E₁.val.toRingHom).mp hr
  exact (B.mem_residueSubfield_iff E₂.val.toRingHom).mpr ⟨⟨x.1, h x.2⟩, hx, rfl⟩

theorem algebraMap_residueSubfield_le (B : ValuationSubring Ω) {k : Type*} [Field k] [Algebra k Ω]
    (E : IntermediateField k Ω) :
    B.residueSubfield (algebraMap k Ω) ≤ B.residueSubfield E.val.toRingHom := by
  have hcomp : algebraMap k Ω = E.val.toRingHom.comp (algebraMap k E) := rfl
  rw [hcomp]
  exact B.residueSubfield_comp_le (algebraMap k E) E.val.toRingHom

/-- Canonical ring isomorphism identifying `IsLocalRing.ResidueField (B.comap φ)` with the
subfield `B.residueSubfield φ` inside `IsLocalRing.ResidueField B`. -/
noncomputable def residueFieldEquivResidueSubfield (B : ValuationSubring Ω) {F : Type*} [Field F]
    (φ : F →+* Ω) :
    IsLocalRing.ResidueField (B.comap φ) ≃+* B.residueSubfield φ :=
  RingEquiv.ofBijective ((B.residueEmbed φ).codRestrict (B.residueSubfield φ)
    fun r ↦ ⟨r, rfl⟩)
    ⟨fun _ _ h ↦ B.residueEmbed_injective φ (congrArg Subtype.val h),
      fun ⟨_, ⟨a, ha⟩⟩ ↦ ⟨a, Subtype.ext ha⟩⟩

@[simp, grind =]
theorem coe_residueFieldEquivResidueSubfield_apply (B : ValuationSubring Ω) {F : Type*} [Field F]
    (φ : F →+* Ω) (r : IsLocalRing.ResidueField (B.comap φ)) :
    (B.residueFieldEquivResidueSubfield φ r : IsLocalRing.ResidueField B) = B.residueEmbed φ r :=
  rfl

/-- For an intermediate field `E : IntermediateField k Ω`, its residue field realized inside `κ(B)`
as an intermediate field over `kv = B.residueSubfield (algebraMap k Ω)`. -/
noncomputable def residueIntermediateField (B : ValuationSubring Ω) {k : Type*} [Field k]
    [Algebra k Ω] (E : IntermediateField k Ω) :
    IntermediateField ↥(B.residueSubfield (algebraMap k Ω)) (IsLocalRing.ResidueField B) :=
  (B.residueSubfield E.val.toRingHom).toIntermediateField
    fun c ↦ B.algebraMap_residueSubfield_le E c.2

@[simp, grind =]
theorem residueIntermediateField_toSubfield (B : ValuationSubring Ω) {k : Type*} [Field k]
    [Algebra k Ω] (E : IntermediateField k Ω) :
    (B.residueIntermediateField E).toSubfield = B.residueSubfield E.val.toRingHom := rfl

@[simp, grind =]
theorem mem_residueIntermediateField_iff (B : ValuationSubring Ω) {k : Type*} [Field k]
    [Algebra k Ω] (E : IntermediateField k Ω) {r : IsLocalRing.ResidueField B} :
    r ∈ B.residueIntermediateField E ↔
      ∃ (x : E) (hx : (x : Ω) ∈ B), IsLocalRing.residue B ⟨x.1, hx⟩ = r :=
  B.mem_residueSubfield_iff E.val.toRingHom

theorem residueIntermediateField_mono (B : ValuationSubring Ω) {k : Type*} [Field k] [Algebra k Ω]
    {E₁ E₂ : IntermediateField k Ω} (h : E₁ ≤ E₂) :
    B.residueIntermediateField E₁ ≤ B.residueIntermediateField E₂ :=
  B.residueSubfield_mono_of_le h

theorem residueIntermediateField_bot (B : ValuationSubring Ω) {k : Type*} [Field k] [Algebra k Ω] :
    B.residueIntermediateField (⊥ : IntermediateField k Ω) = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro r hr
  obtain ⟨⟨x, hx⟩, hxB, rfl⟩ := (B.mem_residueIntermediateField_iff ⊥).mp hr
  obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hx
  exact IntermediateField.mem_bot.mpr
    ⟨⟨IsLocalRing.residue B ⟨algebraMap k Ω c, hxB⟩,
      B.residue_mem_residueSubfield (algebraMap k Ω) hxB⟩, rfl⟩

theorem residueIntermediateField_top (B : ValuationSubring Ω) {k : Type*} [Field k] [Algebra k Ω] :
    B.residueIntermediateField (⊤ : IntermediateField k Ω) = ⊤ := by
  refine le_antisymm _root_.le_top ?_
  intro r _
  obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective r
  exact (B.mem_residueIntermediateField_iff ⊤).mpr ⟨⟨x, trivial⟩, hx, rfl⟩

theorem sup_residueIntermediateField_le (B : ValuationSubring Ω) {k : Type*} [Field k] [Algebra k Ω]
    (E₁ E₂ : IntermediateField k Ω) :
    B.residueIntermediateField E₁ ⊔ B.residueIntermediateField E₂ ≤
      B.residueIntermediateField (E₁ ⊔ E₂) :=
  sup_le (B.residueIntermediateField_mono le_sup_left)
    (B.residueIntermediateField_mono le_sup_right)

theorem residue_relfinrank_le (B : ValuationSubring Ω) {k : Type*} [Field k] [Algebra k Ω]
    {E₁ E₂ : IntermediateField k Ω} (h : E₁ ≤ E₂)
    [FiniteDimensional ↥E₁ ↥(IntermediateField.extendScalars h)] :
    IntermediateField.relfinrank (B.residueIntermediateField E₁)
        (B.residueIntermediateField E₂) ≤
      Module.finrank ↥E₁ ↥(IntermediateField.extendScalars h) := by
  let ι : E₁ →+* E₂ := (IntermediateField.inclusion h).toRingHom
  let _ : Algebra E₁ E₂ := ι.toAlgebra
  let B₂ : ValuationSubring E₂ := B.comap E₂.val.toRingHom
  let B₁ : ValuationSubring E₁ := B₂.comap (algebraMap E₁ E₂)
  have hB₁ : B₁ = B.comap E₁.val.toRingHom := by
    ext x
    change (E₂.val (ι x) ∈ B) ↔ E₁.val x ∈ B
    rfl
  have hfin_ext : FiniteDimensional E₁ E₂ := ‹_›
  have hle_deg : B₂.residueDegreeOver E₁ ≤ Module.finrank E₁ E₂ := by
    rw [← B₁.residueDegree_eq_residueDegreeOver (L := E₂) (B := B₂)]
    have hmul := B₁.ramificationIndex_mul_residueDegree_le_finrank B₂
    have hpos := B₁.ramificationIndex_pos (B := B₂)
    exact (Nat.le_mul_of_pos_left _ hpos).trans hmul
  let eB₁ : B₁ ≃+* B.comap E₁.val.toRingHom :=
    { toFun := fun x ↦ ⟨x.1, by rw [← hB₁]; exact x.2⟩
      invFun := fun x ↦ ⟨x.1, by rw [hB₁]; exact x.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl }
  let e_base : IsLocalRing.ResidueField B₁ ≃+* ↥(B.residueIntermediateField E₁) :=
    (IsLocalRing.ResidueField.mapEquiv eB₁).trans
      (B.residueFieldEquivResidueSubfield E₁.val.toRingHom)
  let e_top : IsLocalRing.ResidueField B₂ ≃+*
      ↥(IntermediateField.extendScalars (B.residueIntermediateField_mono h)) :=
    (B.residueFieldEquivResidueSubfield E₂.val.toRingHom).trans
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl
        map_mul' := fun _ _ ↦ Subtype.ext rfl
        map_add' := fun _ _ ↦ Subtype.ext rfl }
  have hcomm : (algebraMap ↥(B.residueIntermediateField E₁)
      ↥(IntermediateField.extendScalars (B.residueIntermediateField_mono h))).comp
        e_base.toRingHom =
      e_top.toRingHom.comp (algebraMap (IsLocalRing.ResidueField B₁)
        (IsLocalRing.ResidueField B₂)) := by
    apply RingHom.ext
    intro r
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
    apply Subtype.ext
    change (B.residueEmbed E₁.val.toRingHom (IsLocalRing.residue (B.comap E₁.val.toRingHom)
        ⟨a.1, by rw [← hB₁]; exact a.2⟩)) =
      B.residueEmbed E₂.val.toRingHom
        (IsLocalRing.residue B₂ (algebraMap B₁ B₂ a))
    rw [residueEmbed_residue, residueEmbed_residue]
    rfl
  have hfin_eq :
      Module.finrank (IsLocalRing.ResidueField B₁) (IsLocalRing.ResidueField B₂) =
      Module.finrank ↥(B.residueIntermediateField E₁)
        ↥(IntermediateField.extendScalars (B.residueIntermediateField_mono h)) :=
    Algebra.finrank_eq_of_equiv_equiv e_base e_top hcomm
  rw [IntermediateField.relfinrank_eq_finrank_of_le (B.residueIntermediateField_mono h),
    ← hfin_eq, ← ValuationSubring.residueDegreeOver_def]
  exact hle_deg

end ResidueSubfieldLattice

end ValuationSubring

namespace AddValuation

section ResidueSubfieldLattice

variable {Ω Γ : Type*} [Field Ω] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Ambient residue embedding induced by `w : AddValuation Ω (WithTop Γ)` along `φ : F →+* Ω`. -/
noncomputable def residueEmbed (w : AddValuation Ω (WithTop Γ)) {F : Type*} [Field F]
    (φ : F →+* Ω) :
    IsLocalRing.ResidueField (w.comap φ).valuationSubring →+* w.ResidueField :=
  have heq : w.valuationSubring.comap φ = (w.comap φ).valuationSubring :=
    (valuationSubring_comap φ w).symm
  let e : (w.comap φ).valuationSubring ≃+* w.valuationSubring.comap φ :=
    { toFun := fun x ↦ ⟨x.1, by rw [heq]; exact x.2⟩
      invFun := fun x ↦ ⟨x.1, by rw [← heq]; exact x.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl }
  (w.valuationSubring.residueEmbed φ).comp (IsLocalRing.ResidueField.mapEquiv e).toRingHom

/-- Image subfield of `κ(w ∘ φ)` inside `w.ResidueField`. -/
noncomputable def residueSubfield (w : AddValuation Ω (WithTop Γ)) {F : Type*} [Field F]
    (φ : F →+* Ω) : Subfield w.ResidueField :=
  w.valuationSubring.residueSubfield φ

@[simp, grind =]
theorem residueSubfield_eq (w : AddValuation Ω (WithTop Γ)) {F : Type*} [Field F] (φ : F →+* Ω) :
    w.residueSubfield φ = w.valuationSubring.residueSubfield φ := rfl

/-- Residue field of an intermediate field `E : IntermediateField k Ω` realized inside
`w.ResidueField` as an intermediate field over `w.residueSubfield (algebraMap k Ω)`. -/
noncomputable def residueIntermediateField (w : AddValuation Ω (WithTop Γ)) {k : Type*} [Field k]
    [Algebra k Ω] (E : IntermediateField k Ω) :
    IntermediateField ↥(w.residueSubfield (algebraMap k Ω)) w.ResidueField :=
  w.valuationSubring.residueIntermediateField E

@[simp, grind =]
theorem residueIntermediateField_eq (w : AddValuation Ω (WithTop Γ)) {k : Type*} [Field k]
    [Algebra k Ω] (E : IntermediateField k Ω) :
    w.residueIntermediateField E = w.valuationSubring.residueIntermediateField E := rfl

theorem valueGroup_intermediateField_mono (w : AddValuation Ω (WithTop Γ)) {k : Type*} [Field k]
    [Algebra k Ω] {E₁ E₂ : IntermediateField k Ω} (h : E₁ ≤ E₂) :
    (w.comap E₁.val.toRingHom).valueGroup ≤ (w.comap E₂.val.toRingHom).valueGroup := by
  have hcomap : w.comap E₁.val.toRingHom =
      (w.comap E₂.val.toRingHom).comap (IntermediateField.inclusion h).toRingHom := rfl
  rw [hcomap]
  exact valueGroup_comap_le _ _

end ResidueSubfieldLattice

end AddValuation
