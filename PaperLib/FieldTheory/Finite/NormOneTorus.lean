module

public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Cyclic Norm-One Tori and Pell Conic Groups over Finite Fields

This module develops the multiplicative group structure of the norm-one torus associated to a
quadratic finite-field involution (`PaperLib.FieldTheory.Finite.QuadraticInvolution`) and its
concrete realization as the Pell conic group and $2 \times 2$ matrix group over a pure-quadratic
algebra `QuadraticAlgebra K v 0` ($a^2 - v b^2 = 1$):

1. **General quadratic involution norm-one torus (`normOneSubgroup`)**:
   for a finite field `E` equipped with a quadratic involution `σ : E →+* E` and fixed subfield
   `K := σ.eqLocusField (RingHom.id E)` of cardinality `q := Nat.card K`,
   `FiniteField.IsQuadraticInvolution.normOneSubgroup σ` is the kernel of
   `Units.map (σ.relNorm ...).toMonoidHom : Eˣ →* Kˣ`. We establish its exact cardinality `q + 1`,
   cyclicity, isomorphism with `Multiplicative (ZMod (q + 1))`, and the
   **primitive-generator norm theorem**: if `g : Eˣ` generates `Eˣ`, then its relative norm
   generates `Kˣ` of order `q - 1` while `g ^ (q - 1)` lies in and generates `normOneSubgroup σ`
   of order `q + 1`, inducing an explicit `MulEquiv` to `Multiplicative (ZMod (q + 1))`.
2. **Pell conic and $2 \times 2$ matrix representation over commutative rings**:
   over an arbitrary commutative ring `R` and parameter `v : R`, `QuadraticAlgebra.PellConic R v`
   is the subtype `{p : R × R // p.1 ^ 2 - v * p.2 ^ 2 = 1}` equipped with the hyperbolic group
   product `(a, b) * (c, d) = (a * c + v * b * d, a * d + b * c)` and inverse `(a, b)⁻¹ = (a, -b)`.
   The $2 \times 2$ algebra representation `QuadraticAlgebra.pellMatrixHom v` sends
   `⟨a, b⟩ ↦ pellMatrix v a b` (`Matrix.of` with entries `a, v * b; b, a`), restricting to an
   injective group homomorphism `pellGLHom v : (QuadraticAlgebra R v 0)ˣ →* GL (Fin 2) R` whose
   determinant equals `QuadraticAlgebra.norm`, and inducing `MulEquiv`s among `PellConic R v`,
   `unitary (QuadraticAlgebra R v 0)`, and the matrix subgroup `pellMatrixSubgroup R v`.
3. **Pure-quadratic finite fields `QuadraticAlgebra K v 0` and Pell cyclicity**:
   over a finite field `K` of odd characteristic (`[Invertible (2 : K)]`) and non-square `v : K`
   (`[Fact (¬ IsSquare v)]`), conjugation `starRingEnd (QuadraticAlgebra K v 0)` (and `starRingAut`)
   is a `FiniteField.IsQuadraticInvolution` whose fixed subfield is ring-isomorphic to `K`,
   satisfying `star x = x ^ Nat.card K` and matching `QuadraticAlgebra.norm` with `relNorm`.
   Specializing the general theory identifies `PellConic K v`, `unitary (QuadraticAlgebra K v 0)`,
   `normOneSubgroup`, `pellMatrixSubgroup K v`, and `Multiplicative (ZMod (Nat.card K + 1))`
   via explicit `MulEquiv`s, together with primitive-generator norm transport.
4. **Concrete positive and negative/sharpness witnesses**:
   verifies `ZMod 3` with `v = -1` (`|Pell| = 4`, generator `(0, 1)`), `ZMod 5` with `v = 3`
   (`|Pell| = 6`, generator `(-2, 1)`), and the sharpness witness `ZMod 5` with `v = 1` (a square),
   where `|Pell| = 4 ≠ 6` and `QuadraticAlgebra (ZMod 5) 1 0` has nonzero zero divisors.

## Main declarations

* `FiniteField.IsQuadraticInvolution.normOneSubgroup`,
  `FiniteField.IsQuadraticInvolution.natCard_normOneSubgroup`,
  `FiniteField.IsQuadraticInvolution.isCyclic_normOneSubgroup`,
  `FiniteField.IsQuadraticInvolution.nonempty_mulEquiv_zmod_normOneSubgroup`:
  norm-one torus subgroup, cardinality `q + 1`, cyclicity, and isomorphism with
  `Multiplicative (ZMod (q + 1))`.
* `FiniteField.IsQuadraticInvolution.unitsMap_relNorm_zpowers_eq_top`,
  `FiniteField.IsQuadraticInvolution.orderOf_pow_natCard_sub_one`,
  `FiniteField.IsQuadraticInvolution.zpowers_pow_natCard_sub_one_eq_normOneSubgroup`,
  `FiniteField.IsQuadraticInvolution.normOneMulEquivZModOfGenerator`,
  `FiniteField.IsQuadraticInvolution.exists_primitive_normOneSubgroup_generator`:
  primitive-generator norm theorem, explicit `MulEquiv`, and generator existence.
* `QuadraticAlgebra.PellConic`, `QuadraticAlgebra.pellMatrix`, `QuadraticAlgebra.pellMatrixHom`,
  `QuadraticAlgebra.pellGLHom`, `QuadraticAlgebra.pellGL`,
  `QuadraticAlgebra.pellMatrixSubgroup`: Pell conic group, $2 \times 2$ matrix representation,
  injective `GL₂` embedding with determinant `QuadraticAlgebra.norm`, and matrix subgroup.
* `QuadraticAlgebra.pellConicUnitaryMulEquiv`, `QuadraticAlgebra.pellConicMatrixMulEquiv`,
  `QuadraticAlgebra.unitaryMatrixMulEquiv`,
  `QuadraticAlgebra.normOneSubgroupUnitaryMulEquiv`,
  `QuadraticAlgebra.pellConicNormOneMulEquiv`,
  `QuadraticAlgebra.normOneSubgroupMatrixMulEquiv`: bundled `MulEquiv`s among all four models.
* `QuadraticAlgebra.instIsQuadraticInvolutionStarRingEnd`,
  `QuadraticAlgebra.eqLocusFieldStarRingEquiv`, `QuadraticAlgebra.star_eq_pow_natCard`,
  `QuadraticAlgebra.natCard_pellConic`, `QuadraticAlgebra.isCyclic_pellConic`,
  `QuadraticAlgebra.nonempty_mulEquiv_zmod_pellConic`,
  `QuadraticAlgebra.exists_primitive_pellConic_generator`: quadratic involution structure,
  Frobenius conjugation, cyclicity of the Pell conic, and primitive-generator transport.
-/

@[expose] public section

/-! ### 1. General Quadratic Involution Norm-One Torus -/

namespace FiniteField.IsQuadraticInvolution

section NormOneTorus

variable {E : Type*} [Field E] [Finite E]

/-- The norm-one torus `ker(u ↦ u * σ u) ≤ Eˣ` associated to a quadratic involution `σ` of a
finite field `E`. -/
def normOneSubgroup (σ : E →+* E) [hσ : IsQuadraticInvolution σ] : Subgroup Eˣ :=
  (Units.map (σ.relNorm hσ.involutive).toMonoidHom).ker

/-- Definitional characterization of `FiniteField.IsQuadraticInvolution.normOneSubgroup`. -/
theorem normOneSubgroup_def (σ : E →+* E) [hσ : IsQuadraticInvolution σ] :
    normOneSubgroup σ = (Units.map (σ.relNorm hσ.involutive).toMonoidHom).ker :=
  rfl

/-- Membership in `normOneSubgroup σ` holds iff `σ.relNorm hσ.involutive (u : E) = 1`. -/
@[simp, grind =]
theorem mem_normOneSubgroup_iff {σ : E →+* E} [hσ : IsQuadraticInvolution σ] {u : Eˣ} :
    u ∈ normOneSubgroup σ ↔ σ.relNorm hσ.involutive (u : E) = 1 := by
  simp [normOneSubgroup_def, Units.ext_iff]

/-- Membership in `normOneSubgroup σ` expressed directly as `(u : E) * σ (u : E) = 1`. -/
theorem mem_normOneSubgroup_iff_mul_eq_one {σ : E →+* E} [hσ : IsQuadraticInvolution σ]
    {u : Eˣ} :
    u ∈ normOneSubgroup σ ↔ (u : E) * σ (u : E) = 1 := by
  rw [mem_normOneSubgroup_iff, ← Subtype.coe_inj, RingHom.coe_relNorm_apply, OneMemClass.coe_one]

/-- Membership in `normOneSubgroup σ` holds iff `u ^ (q + 1) = 1` in `Eˣ`, where
`q = Nat.card (σ.eqLocusField (RingHom.id E))`. -/
theorem mem_normOneSubgroup_iff_pow_succ_eq_one {σ : E →+* E} [hσ : IsQuadraticInvolution σ]
    {u : Eˣ} :
    u ∈ normOneSubgroup σ ↔
      u ^ (Nat.card (σ.eqLocusField (RingHom.id E)) + 1) = 1 := by
  rw [mem_normOneSubgroup_iff_mul_eq_one, apply_eq_pow_natCard_eqLocusField (σ := σ),
    ← pow_succ', Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]

/-- Membership in `normOneSubgroup σ` expressed via the field-theoretic norm `Algebra.norm`. -/
theorem mem_normOneSubgroup_iff_algebraNorm {σ : E →+* E} [hσ : IsQuadraticInvolution σ]
    {u : Eˣ} :
    u ∈ normOneSubgroup σ ↔
      Algebra.norm (σ.eqLocusField (RingHom.id E)) (u : E) = 1 := by
  rw [mem_normOneSubgroup_iff, RingHom.relNorm_eq_algebraNorm hσ.involutive hσ.ne_id]

/-- The relative norm unit map `Units.map (σ.relNorm hσ.involutive).toMonoidHom` is surjective onto
`(σ.eqLocusField (RingHom.id E))ˣ`. -/
theorem unitsMap_relNorm_surjective (σ : E →+* E) [hσ : IsQuadraticInvolution σ] :
    Function.Surjective (Units.map (σ.relNorm hσ.involutive).toMonoidHom) := by
  intro c
  obtain ⟨x, hx⟩ := relNorm_surjective (σ := σ) (c : σ.eqLocusField (RingHom.id E))
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact c.ne_zero hx.symm
  refine ⟨Units.mk0 x hx0, Units.ext ?_⟩
  simpa [Units.ext_iff] using hx

/-- The norm-one torus `normOneSubgroup σ` has exact cardinality `q + 1`, where
`q = Nat.card (σ.eqLocusField (RingHom.id E))`. -/
theorem natCard_normOneSubgroup (σ : E →+* E) [hσ : IsQuadraticInvolution σ] :
    Nat.card (normOneSubgroup σ) = Nat.card (σ.eqLocusField (RingHom.id E)) + 1 := by
  have heq : normOneSubgroup σ ≃ {x : E // σ.relNorm hσ.involutive x = 1} :=
    { toFun := fun u ↦ ⟨(u : Eˣ), mem_normOneSubgroup_iff.mp u.2⟩
      invFun := fun x ↦
        have hx0 : x.1 ≠ 0 := by
          rintro h0
          have h01 : (0 : σ.eqLocusField (RingHom.id E)) = 1 := by
            simpa only [h0, map_zero] using x.2
          exact zero_ne_one h01
        ⟨Units.mk0 x.1 hx0, mem_normOneSubgroup_iff.mpr x.2⟩
      left_inv := fun _ ↦ Subtype.ext (Units.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [Nat.card_congr heq, natCard_relNorm_fiber_of_ne_zero (σ := σ) one_ne_zero]

/-- The norm-one torus `normOneSubgroup σ` is a cyclic group. -/
theorem isCyclic_normOneSubgroup (σ : E →+* E) [IsQuadraticInvolution σ] :
    IsCyclic (normOneSubgroup σ) :=
  inferInstance

/-- The norm-one torus `normOneSubgroup σ` is isomorphic as a group to
`Multiplicative (ZMod (q + 1))`, where `q = Nat.card (σ.eqLocusField (RingHom.id E))`. -/
theorem nonempty_mulEquiv_zmod_normOneSubgroup (σ : E →+* E) [IsQuadraticInvolution σ] :
    Nonempty (normOneSubgroup σ ≃*
      Multiplicative (ZMod (Nat.card (σ.eqLocusField (RingHom.id E)) + 1))) := by
  have he : Multiplicative (ZMod (Nat.card (normOneSubgroup σ))) ≃* normOneSubgroup σ :=
    zmodCyclicMulEquiv (isCyclic_normOneSubgroup σ)
  rw [natCard_normOneSubgroup σ] at he
  exact ⟨he.symm⟩

/-- For any unit `g : Eˣ`, raising `g` to the power `q - 1` (where
`q = Nat.card (σ.eqLocusField (RingHom.id E))`) yields an element of `normOneSubgroup σ`. -/
theorem pow_natCard_sub_one_mem_normOneSubgroup (σ : E →+* E) [hσ : IsQuadraticInvolution σ]
    (g : Eˣ) :
    g ^ (Nat.card (σ.eqLocusField (RingHom.id E)) - 1) ∈ normOneSubgroup σ := by
  rw [mem_normOneSubgroup_iff, Units.val_pow_eq_pow_val]
  exact (relNorm_eq_one_iff (σ := σ) _).mpr ⟨g, rfl⟩

/-- **Primitive-generator norm theorem (part 1)**: if `g : Eˣ` generates `Eˣ`, then its relative
norm `Units.map (σ.relNorm hσ.involutive).toMonoidHom g` generates the unit group of the fixed
subfield `σ.eqLocusField (RingHom.id E)`. -/
theorem unitsMap_relNorm_zpowers_eq_top {σ : E →+* E} [hσ : IsQuadraticInvolution σ]
    {g : Eˣ} (hg : Subgroup.zpowers g = ⊤) :
    Subgroup.zpowers (Units.map (σ.relNorm hσ.involutive).toMonoidHom g) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro y
  obtain ⟨x, rfl⟩ := unitsMap_relNorm_surjective σ y
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg.symm ▸ Subgroup.mem_top x)
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, (map_zpow _ g k).symm⟩

/-- **Primitive-generator norm theorem (part 2)**: if `g : Eˣ` generates `Eˣ`, then its relative
norm has order `q - 1`, where `q = Nat.card (σ.eqLocusField (RingHom.id E))`. -/
theorem orderOf_unitsMap_relNorm_eq {σ : E →+* E} [hσ : IsQuadraticInvolution σ]
    {g : Eˣ} (hg : Subgroup.zpowers g = ⊤) :
    orderOf (Units.map (σ.relNorm hσ.involutive).toMonoidHom g) =
      Nat.card (σ.eqLocusField (RingHom.id E)) - 1 := by
  rw [orderOf_eq_card_of_zpowers_eq_top (unitsMap_relNorm_zpowers_eq_top hg), Nat.card_units]

/-- **Primitive-generator norm theorem (part 3)**: if `g : Eˣ` generates `Eˣ`, then `g ^ (q - 1)`
has multiplicative order `q + 1`, where `q = Nat.card (σ.eqLocusField (RingHom.id E))`. -/
theorem orderOf_pow_natCard_sub_one {σ : E →+* E} [hσ : IsQuadraticInvolution σ]
    {g : Eˣ} (hg : Subgroup.zpowers g = ⊤) :
    orderOf (g ^ (Nat.card (σ.eqLocusField (RingHom.id E)) - 1)) =
      Nat.card (σ.eqLocusField (RingHom.id E)) + 1 := by
  set q := Nat.card (σ.eqLocusField (RingHom.id E))
  have hq : 1 < q := one_lt_natCard_eqLocusField (σ := σ)
  have hord : orderOf g = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_zpowers_eq_top hg, Nat.card_units,
      natCard_eq_natCard_eqLocusField_sq (σ := σ)]
  have hfac : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
    ring
  rw [orderOf_pow g, hord, hfac,
    Nat.gcd_eq_right (dvd_mul_left (q - 1) (q + 1)), Nat.mul_div_cancel _ (by omega)]

/-- **Primitive-generator norm theorem (part 4)**: if `g : Eˣ` generates `Eˣ`, then `g ^ (q - 1)`
generates `normOneSubgroup σ` as a subgroup of `Eˣ`. -/
theorem zpowers_pow_natCard_sub_one_eq_normOneSubgroup {σ : E →+* E}
    [hσ : IsQuadraticInvolution σ] {g : Eˣ} (hg : Subgroup.zpowers g = ⊤) :
    Subgroup.zpowers (g ^ (Nat.card (σ.eqLocusField (RingHom.id E)) - 1)) =
      normOneSubgroup σ := by
  refine Subgroup.eq_of_le_of_card_ge
    (Subgroup.zpowers_le.mpr (pow_natCard_sub_one_mem_normOneSubgroup σ g)) ?_
  rw [Nat.card_zpowers, orderOf_pow_natCard_sub_one hg, natCard_normOneSubgroup σ]

/-- **Primitive-generator norm theorem (part 5)**: if `g : Eˣ` generates `Eˣ`, then `g ^ (q - 1)`
viewed inside `normOneSubgroup σ` generates `normOneSubgroup σ`. -/
theorem zpowers_normOneGenerator_eq_top {σ : E →+* E} [hσ : IsQuadraticInvolution σ]
    {g : Eˣ} (hg : Subgroup.zpowers g = ⊤) :
    Subgroup.zpowers (⟨g ^ (Nat.card (σ.eqLocusField (RingHom.id E)) - 1),
      pow_natCard_sub_one_mem_normOneSubgroup σ g⟩ : normOneSubgroup σ) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro x
  have hx : (x : Eˣ) ∈ Subgroup.zpowers
      (g ^ (Nat.card (σ.eqLocusField (RingHom.id E)) - 1)) := by
    rw [zpowers_pow_natCard_sub_one_eq_normOneSubgroup hg]
    exact x.2
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext hk⟩

/-- Explicit group isomorphism `normOneSubgroup σ ≃* Multiplicative (ZMod (q + 1))` determined by
any primitive generator `g` of `Eˣ`, sending `g ^ (q - 1)` to `Multiplicative.ofAdd 1`. -/
noncomputable def normOneMulEquivZModOfGenerator (σ : E →+* E) [hσ : IsQuadraticInvolution σ]
    {g : Eˣ} (hg : Subgroup.zpowers g = ⊤) :
    normOneSubgroup σ ≃*
      Multiplicative (ZMod (Nat.card (σ.eqLocusField (RingHom.id E)) + 1)) :=
  (zmodMulEquivOfGenerator (G := normOneSubgroup σ)
    (g := ⟨g ^ (Nat.card (σ.eqLocusField (RingHom.id E)) - 1),
      pow_natCard_sub_one_mem_normOneSubgroup σ g⟩)
    (fun x ↦ (zpowers_normOneGenerator_eq_top (σ := σ) hg).symm ▸ Subgroup.mem_top x)
    (natCard_normOneSubgroup σ)).symm

/-- Definitional unfolding of `normOneMulEquivZModOfGenerator`. -/
theorem normOneMulEquivZModOfGenerator_def (σ : E →+* E) [hσ : IsQuadraticInvolution σ]
    {g : Eˣ} (hg : Subgroup.zpowers g = ⊤) :
    normOneMulEquivZModOfGenerator σ hg =
      (zmodMulEquivOfGenerator (G := normOneSubgroup σ)
        (g := ⟨g ^ (Nat.card (σ.eqLocusField (RingHom.id E)) - 1),
          pow_natCard_sub_one_mem_normOneSubgroup σ g⟩)
        (fun x ↦ (zpowers_normOneGenerator_eq_top (σ := σ) hg).symm ▸ Subgroup.mem_top x)
        (natCard_normOneSubgroup σ)).symm :=
  rfl

/-- Applying `normOneMulEquivZModOfGenerator` to `(g ^ (q - 1)) ^ i` yields
`Multiplicative.ofAdd (i : ZMod (q + 1))`. -/
theorem normOneMulEquivZModOfGenerator_apply_zpow (σ : E →+* E) [hσ : IsQuadraticInvolution σ]
    {g : Eˣ} (hg : Subgroup.zpowers g = ⊤) (i : ℤ) :
    normOneMulEquivZModOfGenerator σ hg
        ((⟨g ^ (Nat.card (σ.eqLocusField (RingHom.id E)) - 1),
          pow_natCard_sub_one_mem_normOneSubgroup σ g⟩ : normOneSubgroup σ) ^ i) =
      Multiplicative.ofAdd
        (i : ZMod (Nat.card (σ.eqLocusField (RingHom.id E)) + 1)) := by
  rw [normOneMulEquivZModOfGenerator_def]
  exact zmodMulEquivOfGenerator_symm_apply_zpow
    (G := normOneSubgroup σ)
    (g := ⟨g ^ (Nat.card (σ.eqLocusField (RingHom.id E)) - 1),
      pow_natCard_sub_one_mem_normOneSubgroup σ g⟩)
    (fun x ↦ (zpowers_normOneGenerator_eq_top (σ := σ) hg).symm ▸ Subgroup.mem_top x)
    (natCard_normOneSubgroup σ) i

/-- Applying `(normOneMulEquivZModOfGenerator σ hg).symm` to `Multiplicative.ofAdd (i : ℤ)` yields
the `i`-th power of `g ^ (q - 1)`. -/
@[simp, grind =]
theorem normOneMulEquivZModOfGenerator_symm_apply_ofAdd (σ : E →+* E)
    [hσ : IsQuadraticInvolution σ] {g : Eˣ} (hg : Subgroup.zpowers g = ⊤) (i : ℤ) :
    ((normOneMulEquivZModOfGenerator σ hg).symm (Multiplicative.ofAdd i) : normOneSubgroup σ) =
      (⟨g ^ (Nat.card (σ.eqLocusField (RingHom.id E)) - 1),
        pow_natCard_sub_one_mem_normOneSubgroup σ g⟩ : normOneSubgroup σ) ^ i := by
  rw [normOneMulEquivZModOfGenerator_def, MulEquiv.symm_symm]
  exact zmodMulEquivOfGenerator_apply_ofAdd_intCast
    (G := normOneSubgroup σ)
    (g := ⟨g ^ (Nat.card (σ.eqLocusField (RingHom.id E)) - 1),
      pow_natCard_sub_one_mem_normOneSubgroup σ g⟩)
    (fun x ↦ (zpowers_normOneGenerator_eq_top (σ := σ) hg).symm ▸ Subgroup.mem_top x)
    (natCard_normOneSubgroup σ) i

/-- Order-hypothesized version of `normOneMulEquivZModOfGenerator` starting from
`orderOf g = Nat.card E - 1`. -/
noncomputable def normOneMulEquivZModOfOrderOf (σ : E →+* E) [hσ : IsQuadraticInvolution σ]
    {g : Eˣ} (hord : orderOf g = Nat.card E - 1) :
    normOneSubgroup σ ≃*
      Multiplicative (ZMod (Nat.card (σ.eqLocusField (RingHom.id E)) + 1)) :=
  normOneMulEquivZModOfGenerator σ <|
    (Subgroup.card_eq_iff_eq_top (Subgroup.zpowers g)).mp <| by
      rw [Nat.card_zpowers, hord, Nat.card_units]

/-- Existence of a primitive generator `g : Eˣ` of `Eˣ` whose `(q - 1)`-st power generates
`normOneSubgroup σ` of exact order `q + 1` (and whose relative norm generates `Kˣ` of order
`q - 1`). -/
theorem exists_primitive_normOneSubgroup_generator (σ : E →+* E)
    [hσ : IsQuadraticInvolution σ] :
    ∃ g : Eˣ, Subgroup.zpowers g = ⊤ ∧
      orderOf (Units.map (σ.relNorm hσ.involutive).toMonoidHom g) =
        Nat.card (σ.eqLocusField (RingHom.id E)) - 1 ∧
      Subgroup.zpowers (g ^ (Nat.card (σ.eqLocusField (RingHom.id E)) - 1)) =
        normOneSubgroup σ ∧
      orderOf (g ^ (Nat.card (σ.eqLocusField (RingHom.id E)) - 1)) =
        Nat.card (σ.eqLocusField (RingHom.id E)) + 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hg_top : Subgroup.zpowers g = ⊤ := (Subgroup.eq_top_iff' _).mpr hg
  exact ⟨g, hg_top, orderOf_unitsMap_relNorm_eq hg_top,
    zpowers_pow_natCard_sub_one_eq_normOneSubgroup hg_top,
    orderOf_pow_natCard_sub_one hg_top⟩

end NormOneTorus

end FiniteField.IsQuadraticInvolution

/-! ### 2. Pell Conic Group and $2 \times 2$ Matrix Representation over Commutative Rings -/

namespace QuadraticAlgebra

section PellConicDef

/-- The Pell conic `{p : R × R // p.1 ^ 2 - v * p.2 ^ 2 = 1}` over a commutative ring `R`,
endowed with the hyperbolic group product `(a, b) * (c, d) = (a * c + v * b * d, a * d + b * c)`
and inverse `(a, b)⁻¹ = (a, -b)`. -/
def PellConic (R : Type*) [CommRing R] (v : R) : Type _ :=
  {p : R × R // p.1 ^ 2 - v * p.2 ^ 2 = 1}

namespace PellConic

/-- Construct a point on `PellConic R v` from coordinates `(a, b)` with
`a ^ 2 - v * b ^ 2 = 1`. -/
def mk {R : Type*} [CommRing R] {v : R} (a b : R) (h : a ^ 2 - v * b ^ 2 = 1) :
    PellConic R v :=
  ⟨(a, b), h⟩

/-- Underlying coordinate pair in `R × R` of a point on `PellConic R v`. -/
def val {R : Type*} [CommRing R] {v : R} (p : PellConic R v) : R × R :=
  p.1

/-- First coordinate of a point on `PellConic R v`. -/
def fst {R : Type*} [CommRing R] {v : R} (p : PellConic R v) : R :=
  p.1.1

/-- Second coordinate of a point on `PellConic R v`. -/
def snd {R : Type*} [CommRing R] {v : R} (p : PellConic R v) : R :=
  p.1.2

/-- The defining Pell equation `p.fst ^ 2 - v * p.snd ^ 2 = 1`. -/
theorem eq_one {R : Type*} [CommRing R] {v : R} (p : PellConic R v) :
    p.fst ^ 2 - v * p.snd ^ 2 = 1 :=
  p.2

/-- First coordinate of `PellConic.mk a b h` is `a`. -/
@[simp, grind =]
theorem fst_mk {R : Type*} [CommRing R] {v : R} (a b : R) (h : a ^ 2 - v * b ^ 2 = 1) :
    (mk a b h).fst = a :=
  rfl

/-- Second coordinate of `PellConic.mk a b h` is `b`. -/
@[simp, grind =]
theorem snd_mk {R : Type*} [CommRing R] {v : R} (a b : R) (h : a ^ 2 - v * b ^ 2 = 1) :
    (mk a b h).snd = b :=
  rfl

/-- Underlying pair of `PellConic.mk a b h` is `(a, b)`. -/
@[simp, grind =]
theorem val_mk {R : Type*} [CommRing R] {v : R} (a b : R) (h : a ^ 2 - v * b ^ 2 = 1) :
    (mk a b h).val = (a, b) :=
  rfl

/-- Extensionality for `PellConic R v` in terms of `fst` and `snd`. -/
@[ext]
theorem ext {R : Type*} [CommRing R] {v : R} {p q : PellConic R v}
    (hfst : p.fst = q.fst) (hsnd : p.snd = q.snd) : p = q :=
  Subtype.ext (Prod.ext hfst hsnd)

/-- Canonical equivalence between `PellConic R v` and `{p : R × R // p.1 ^ 2 - v * p.2 ^ 2 = 1}`. -/
def equivSubtype (R : Type*) [CommRing R] (v : R) :
    PellConic R v ≃ {p : R × R // p.1 ^ 2 - v * p.2 ^ 2 = 1} :=
  Equiv.refl _

/-- Decidable equality on `PellConic R v` inherited from `R`. -/
instance instDecidableEq {R : Type*} [CommRing R] [DecidableEq R] (v : R) :
    DecidableEq (PellConic R v) :=
  inferInstanceAs (DecidableEq {p : R × R // p.1 ^ 2 - v * p.2 ^ 2 = 1})

/-- Finiteness of `PellConic R v` when `R` is finite. -/
instance instFinite {R : Type*} [CommRing R] [Finite R] (v : R) :
    Finite (PellConic R v) :=
  inferInstanceAs (Finite {p : R × R // p.1 ^ 2 - v * p.2 ^ 2 = 1})

/-- Computable `Fintype` instance on `PellConic R v` when `R` has `Fintype` and `DecidableEq`. -/
instance instFintype {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] (v : R) :
    Fintype (PellConic R v) :=
  Subtype.fintype (fun p : R × R ↦ p.1 ^ 2 - v * p.2 ^ 2 = 1)

/-- Commutative group structure on `PellConic R v` given by the hyperbolic multiplication
`(a, b) * (c, d) = (a * c + v * b * d, a * d + b * c)`. -/
instance instCommGroup (R : Type*) [CommRing R] (v : R) :
    CommGroup (PellConic R v) where
  mul p q := mk (p.fst * q.fst + v * p.snd * q.snd) (p.fst * q.snd + p.snd * q.fst) (by
    have hp := p.eq_one
    have hq := q.eq_one
    calc (p.fst * q.fst + v * p.snd * q.snd) ^ 2 - v * (p.fst * q.snd + p.snd * q.fst) ^ 2
        = (p.fst ^ 2 - v * p.snd ^ 2) * (q.fst ^ 2 - v * q.snd ^ 2) := by ring
      _ = 1 * 1 := by rw [hp, hq]
      _ = 1 := one_mul 1)
  one := mk 1 0 (by simp)
  inv p := mk p.fst (-p.snd) (by simpa [neg_sq] using p.eq_one)
  mul_assoc p q r := by
    apply ext
    · change (p.fst * q.fst + v * p.snd * q.snd) * r.fst +
          v * (p.fst * q.snd + p.snd * q.fst) * r.snd =
        p.fst * (q.fst * r.fst + v * q.snd * r.snd) +
          v * p.snd * (q.fst * r.snd + q.snd * r.fst)
      ring
    · change (p.fst * q.fst + v * p.snd * q.snd) * r.snd +
          (p.fst * q.snd + p.snd * q.fst) * r.fst =
        p.fst * (q.fst * r.snd + q.snd * r.fst) +
          p.snd * (q.fst * r.fst + v * q.snd * r.snd)
      ring
  one_mul p := by
    apply ext
    · change 1 * p.fst + v * 0 * p.snd = p.fst; ring
    · change 1 * p.snd + 0 * p.fst = p.snd; ring
  mul_one p := by
    apply ext
    · change p.fst * 1 + v * p.snd * 0 = p.fst; ring
    · change p.fst * 0 + p.snd * 1 = p.snd; ring
  inv_mul_cancel p := by
    apply ext
    · change p.fst * p.fst + v * (-p.snd) * p.snd = 1
      linear_combination p.eq_one
    · change p.fst * p.snd + (-p.snd) * p.fst = 0
      ring
  mul_comm p q := by
    apply ext
    · change p.fst * q.fst + v * p.snd * q.snd = q.fst * p.fst + v * q.snd * p.snd; ring
    · change p.fst * q.snd + p.snd * q.fst = q.fst * p.snd + q.snd * p.fst; ring

/-- First coordinate of `(1 : PellConic R v)` is `1`. -/
@[simp, grind =]
theorem fst_one {R : Type*} [CommRing R] {v : R} : (1 : PellConic R v).fst = 1 :=
  rfl

/-- Second coordinate of `(1 : PellConic R v)` is `0`. -/
@[simp, grind =]
theorem snd_one {R : Type*} [CommRing R] {v : R} : (1 : PellConic R v).snd = 0 :=
  rfl

/-- First coordinate of `p * q` in `PellConic R v`. -/
@[simp, grind =]
theorem fst_mul {R : Type*} [CommRing R] {v : R} (p q : PellConic R v) :
    (p * q).fst = p.fst * q.fst + v * p.snd * q.snd :=
  rfl

/-- Second coordinate of `p * q` in `PellConic R v`. -/
@[simp, grind =]
theorem snd_mul {R : Type*} [CommRing R] {v : R} (p q : PellConic R v) :
    (p * q).snd = p.fst * q.snd + p.snd * q.fst :=
  rfl

/-- First coordinate of `p⁻¹` in `PellConic R v`. -/
@[simp, grind =]
theorem fst_inv {R : Type*} [CommRing R] {v : R} (p : PellConic R v) :
    p⁻¹.fst = p.fst :=
  rfl

/-- Second coordinate of `p⁻¹` in `PellConic R v`. -/
@[simp, grind =]
theorem snd_inv {R : Type*} [CommRing R] {v : R} (p : PellConic R v) :
    p⁻¹.snd = -p.snd :=
  rfl

end PellConic

end PellConicDef

section MatrixRep

variable {R : Type*} [CommRing R]

/-- In a pure quadratic algebra `QuadraticAlgebra R v 0`, the norm of `z` equals
`z.re ^ 2 - v * z.im ^ 2`. -/
theorem norm_pure_apply {v : R} (z : QuadraticAlgebra R v 0) :
    QuadraticAlgebra.norm z = z.re ^ 2 - v * z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

/-- The $2 \times 2$ matrix `[[a, v * b], [b, a]]` representing `a + b * ω` in
`QuadraticAlgebra R v 0` on the basis `(1, ω)`. -/
def pellMatrix (v a b : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then a else v * b) else (if j = 0 then b else a)

/-- Definitional formula for `QuadraticAlgebra.pellMatrix`. -/
theorem pellMatrix_def (v a b : R) :
    pellMatrix v a b = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then a else v * b) else (if j = 0 then b else a) :=
  rfl

/-- Top-left entry of `pellMatrix v a b` is `a`. -/
@[simp, grind =]
theorem pellMatrix_zero_zero (v a b : R) : pellMatrix v a b 0 0 = a := rfl

/-- Top-right entry of `pellMatrix v a b` is `v * b`. -/
@[simp, grind =]
theorem pellMatrix_zero_one (v a b : R) : pellMatrix v a b 0 1 = v * b := rfl

/-- Bottom-left entry of `pellMatrix v a b` is `b`. -/
@[simp, grind =]
theorem pellMatrix_one_zero (v a b : R) : pellMatrix v a b 1 0 = b := rfl

/-- Bottom-right entry of `pellMatrix v a b` is `a`. -/
@[simp, grind =]
theorem pellMatrix_one_one (v a b : R) : pellMatrix v a b 1 1 = a := rfl

/-- `pellMatrix v 1 0` is the $2 \times 2$ identity matrix. -/
@[simp]
theorem pellMatrix_one_zero_eq_one (v : R) : pellMatrix v 1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `pellMatrix v 0 0` is the $2 \times 2$ zero matrix. -/
@[simp]
theorem pellMatrix_zero_zero_eq_zero (v : R) : pellMatrix v 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Multiplication of two Pell matrices follows the hyperbolic product law. -/
theorem pellMatrix_mul (v a b c d : R) :
    pellMatrix v a b * pellMatrix v c d =
      pellMatrix v (a * c + v * b * d) (a * d + b * c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The determinant of `pellMatrix v a b` equals `a ^ 2 - v * b ^ 2`. -/
@[simp, grind =]
theorem det_pellMatrix (v a b : R) : (pellMatrix v a b).det = a ^ 2 - v * b ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [pellMatrix_zero_zero, pellMatrix_one_one, pellMatrix_zero_one, pellMatrix_one_zero]
  ring

/-- Equality of Pell matrices is equivalent to equality of their coordinate pairs. -/
theorem pellMatrix_inj {v a₁ b₁ a₂ b₂ : R} :
    pellMatrix v a₁ b₁ = pellMatrix v a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, ?_⟩
  · simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 0) h
  · simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 1 0) h
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The $2 \times 2$ matrix representation `QuadraticAlgebra R v 0 →ₐ[R] Matrix (Fin 2) (Fin 2) R`
sending `⟨a, b⟩ ↦ pellMatrix v a b`. -/
def pellMatrixHom (v : R) : QuadraticAlgebra R v 0 →ₐ[R] Matrix (Fin 2) (Fin 2) R where
  toFun z := pellMatrix v z.re z.im
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' z w := by
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · simp [mul_add]
    · rfl
    · rfl
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Algebra.algebraMap_eq_smul_one]

/-- Definitional characterization of `QuadraticAlgebra.pellMatrixHom`. -/
theorem pellMatrixHom_def (v : R) (z : QuadraticAlgebra R v 0) :
    pellMatrixHom v z = pellMatrix v z.re z.im :=
  rfl

/-- Evaluation of `pellMatrixHom v` on `z : QuadraticAlgebra R v 0` yields
`pellMatrix v z.re z.im`. -/
@[simp, grind =]
theorem pellMatrixHom_apply (v : R) (z : QuadraticAlgebra R v 0) :
    pellMatrixHom v z = pellMatrix v z.re z.im :=
  rfl

/-- The $2 \times 2$ matrix representation `pellMatrixHom v` is injective over any commutative
ring `R`. -/
theorem pellMatrixHom_injective (v : R) : Function.Injective (pellMatrixHom v) := by
  intro z w h
  have hre : z.re = w.re := by
    simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 0) h
  have him : z.im = w.im := by
    simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 1 0) h
  exact QuadraticAlgebra.ext hre him

/-- The determinant of `pellMatrixHom v z` equals `QuadraticAlgebra.norm z`. -/
theorem det_pellMatrixHom (v : R) (z : QuadraticAlgebra R v 0) :
    (pellMatrixHom v z).det = QuadraticAlgebra.norm z := by
  rw [pellMatrixHom_apply, det_pellMatrix, norm_pure_apply]

/-- Restriction of `pellMatrixHom v` to units, as an injective group homomorphism
`(QuadraticAlgebra R v 0)ˣ →* GL (Fin 2) R`. -/
def pellGLHom (v : R) : (QuadraticAlgebra R v 0)ˣ →* GL (Fin 2) R :=
  Units.map (pellMatrixHom v).toMonoidHom

/-- Definitional unfolding of `QuadraticAlgebra.pellGLHom`. -/
theorem pellGLHom_def (v : R) :
    pellGLHom v = Units.map (pellMatrixHom v).toMonoidHom :=
  rfl

/-- Underlying matrix of `pellGLHom v u` is `pellMatrix v (u : QuadraticAlgebra R v 0).re ...`. -/
@[simp, grind =]
theorem coe_pellGLHom_apply (v : R) (u : (QuadraticAlgebra R v 0)ˣ) :
    (pellGLHom v u : Matrix (Fin 2) (Fin 2) R) =
      pellMatrix v (u : QuadraticAlgebra R v 0).re (u : QuadraticAlgebra R v 0).im :=
  rfl

/-- `pellGLHom v : (QuadraticAlgebra R v 0)ˣ →* GL (Fin 2) R` is injective. -/
theorem pellGLHom_injective (v : R) : Function.Injective (pellGLHom v) :=
  Units.map_injective (pellMatrixHom_injective v)

/-- The determinant of `pellGLHom v u` in `R` equals `QuadraticAlgebra.norm (u : ...)`. -/
theorem det_pellGLHom (v : R) (u : (QuadraticAlgebra R v 0)ˣ) :
    (Matrix.GeneralLinearGroup.det (pellGLHom v u) : R) =
      QuadraticAlgebra.norm (u : QuadraticAlgebra R v 0) :=
  det_pellMatrixHom v u

/-- Explicit unit in `GL (Fin 2) R` formed by `pellMatrix v a b` whenever `a ^ 2 - v * b ^ 2 = 1`,
with inverse `pellMatrix v a (-b)`. -/
def pellGL (v a b : R) (h : a ^ 2 - v * b ^ 2 = 1) : GL (Fin 2) R where
  val := pellMatrix v a b
  inv := pellMatrix v a (-b)
  val_inv := by
    rw [pellMatrix_mul]
    have h0 : a * (-b) + b * a = 0 := by ring
    have h1 : a * a + v * b * (-b) = 1 := by linear_combination h
    rw [h0, h1, pellMatrix_one_zero_eq_one]
  inv_val := by
    rw [pellMatrix_mul]
    have h0 : a * b + (-b) * a = 0 := by ring
    have h1 : a * a + v * (-b) * b = 1 := by linear_combination h
    rw [h0, h1, pellMatrix_one_zero_eq_one]

/-- Underlying matrix of `pellGL v a b h` is `pellMatrix v a b`. -/
@[simp, grind =]
theorem coe_pellGL (v a b : R) (h : a ^ 2 - v * b ^ 2 = 1) :
    (pellGL v a b h : Matrix (Fin 2) (Fin 2) R) = pellMatrix v a b :=
  rfl

/-- Underlying matrix of `((pellGL v a b h)⁻¹ : GL (Fin 2) R)` is `pellMatrix v a (-b)`. -/
@[simp, grind =]
theorem coe_inv_pellGL (v a b : R) (h : a ^ 2 - v * b ^ 2 = 1) :
    (((pellGL v a b h)⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = pellMatrix v a (-b) :=
  rfl

/-- Every `pellGL v a b h` has determinant `1` in `Rˣ`. -/
@[simp, grind =]
theorem det_pellGL (v a b : R) (h : a ^ 2 - v * b ^ 2 = 1) :
    Matrix.GeneralLinearGroup.det (pellGL v a b h) = 1 := by
  ext
  change (pellMatrix v a b).det = 1
  rw [det_pellMatrix, h]

end MatrixRep

section PellMatrixGroup

/-- The $2 \times 2$ Pell matrix subgroup
`{M : GL (Fin 2) R | ∃ a b, a ^ 2 - v * b ^ 2 = 1 ∧ (M : Matrix ...) = pellMatrix v a b}`
inside `GL (Fin 2) R`. -/
def pellMatrixSubgroup (R : Type*) [CommRing R] (v : R) : Subgroup (GL (Fin 2) R) where
  carrier := {M : GL (Fin 2) R |
    ∃ a b : R, a ^ 2 - v * b ^ 2 = 1 ∧ (M : Matrix (Fin 2) (Fin 2) R) = pellMatrix v a b}
  one_mem' := ⟨1, 0, by simp, (pellMatrix_one_zero_eq_one v).symm⟩
  mul_mem' := by
    rintro M₁ M₂ ⟨a₁, b₁, h₁, hM₁⟩ ⟨a₂, b₂, h₂, hM₂⟩
    refine ⟨a₁ * a₂ + v * b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_, ?_⟩
    · calc (a₁ * a₂ + v * b₁ * b₂) ^ 2 - v * (a₁ * b₂ + b₁ * a₂) ^ 2
          = (a₁ ^ 2 - v * b₁ ^ 2) * (a₂ ^ 2 - v * b₂ ^ 2) := by ring
        _ = 1 * 1 := by rw [h₁, h₂]
        _ = 1 := one_mul 1
    · rw [Matrix.GeneralLinearGroup.coe_mul, hM₁, hM₂, pellMatrix_mul]
  inv_mem' := by
    rintro M ⟨a, b, h, hM⟩
    refine ⟨a, -b, by simpa [neg_sq] using h, ?_⟩
    have hM' : M = pellGL v a b h := Units.ext hM
    rw [hM', coe_inv_pellGL]

/-- Definitional carrier formula for `QuadraticAlgebra.pellMatrixSubgroup`. -/
theorem pellMatrixSubgroup_def (R : Type*) [CommRing R] (v : R) :
    (pellMatrixSubgroup R v : Set (GL (Fin 2) R)) = {M : GL (Fin 2) R |
      ∃ a b : R, a ^ 2 - v * b ^ 2 = 1 ∧ (M : Matrix (Fin 2) (Fin 2) R) = pellMatrix v a b} :=
  rfl

/-- Membership in `pellMatrixSubgroup R v`. -/
@[simp, grind =]
theorem mem_pellMatrixSubgroup_iff {R : Type*} [CommRing R] {v : R} {M : GL (Fin 2) R} :
    M ∈ pellMatrixSubgroup R v ↔
      ∃ a b : R, a ^ 2 - v * b ^ 2 = 1 ∧ (M : Matrix (Fin 2) (Fin 2) R) = pellMatrix v a b :=
  Iff.rfl

/-- Every `pellGL v a b h` belongs to `pellMatrixSubgroup R v`. -/
theorem pellGL_mem_pellMatrixSubgroup {R : Type*} [CommRing R] {v a b : R}
    (h : a ^ 2 - v * b ^ 2 = 1) :
    pellGL v a b h ∈ pellMatrixSubgroup R v :=
  ⟨a, b, h, rfl⟩

/-- `pellGLHom v u` lies in `pellMatrixSubgroup R v` iff `QuadraticAlgebra.norm (u : ...) = 1`. -/
theorem pellGLHom_mem_pellMatrixSubgroup_iff {R : Type*} [CommRing R] {v : R}
    (u : (QuadraticAlgebra R v 0)ˣ) :
    pellGLHom v u ∈ pellMatrixSubgroup R v ↔
      QuadraticAlgebra.norm (u : QuadraticAlgebra R v 0) = 1 := by
  refine ⟨?_, fun hnorm ↦ ⟨(u : QuadraticAlgebra R v 0).re, (u : QuadraticAlgebra R v 0).im,
    by simpa only [norm_pure_apply] using hnorm, rfl⟩⟩
  rintro ⟨a, b, hab, hM⟩
  rw [coe_pellGLHom_apply, pellMatrix_inj] at hM
  rw [norm_pure_apply, hM.1, hM.2, hab]

/-- Every matrix in `pellMatrixSubgroup R v` has determinant `1`. -/
theorem det_eq_one_of_mem_pellMatrixSubgroup {R : Type*} [CommRing R] {v : R} {M : GL (Fin 2) R}
    (hM : M ∈ pellMatrixSubgroup R v) :
    Matrix.GeneralLinearGroup.det M = 1 := by
  rcases hM with ⟨a, b, hab, hMat⟩
  ext
  change (M : Matrix (Fin 2) (Fin 2) R).det = 1
  rw [hMat, det_pellMatrix, hab]

/-- Canonical group isomorphism between `PellConic R v` and `unitary (QuadraticAlgebra R v 0)`. -/
def pellConicUnitaryMulEquiv (R : Type*) [CommRing R] (v : R) :
    PellConic R v ≃* unitary (QuadraticAlgebra R v 0) where
  toFun p := ⟨⟨p.fst, p.snd⟩,
    QuadraticAlgebra.norm_eq_one_iff_mem_unitary.mp (by simpa [norm_pure_apply] using p.eq_one)⟩
  invFun z := PellConic.mk (z : QuadraticAlgebra R v 0).re (z : QuadraticAlgebra R v 0).im (by
    simpa [norm_pure_apply] using QuadraticAlgebra.norm_eq_one_iff_mem_unitary.mpr z.2)
  left_inv p := by
    apply PellConic.ext <;> rfl
  right_inv z := by
    ext <;> rfl
  map_mul' p q := by
    ext <;> simp

/-- Underlying `QuadraticAlgebra R v 0` element of `pellConicUnitaryMulEquiv R v p`. -/
@[simp, grind =]
theorem coe_pellConicUnitaryMulEquiv_apply {R : Type*} [CommRing R] {v : R} (p : PellConic R v) :
    (pellConicUnitaryMulEquiv R v p : QuadraticAlgebra R v 0) = ⟨p.fst, p.snd⟩ :=
  rfl

/-- First coordinate of `(pellConicUnitaryMulEquiv R v).symm z`. -/
@[simp, grind =]
theorem fst_pellConicUnitaryMulEquiv_symm_apply {R : Type*} [CommRing R] {v : R}
    (z : unitary (QuadraticAlgebra R v 0)) :
    ((pellConicUnitaryMulEquiv R v).symm z).fst = (z : QuadraticAlgebra R v 0).re :=
  rfl

/-- Second coordinate of `(pellConicUnitaryMulEquiv R v).symm z`. -/
@[simp, grind =]
theorem snd_pellConicUnitaryMulEquiv_symm_apply {R : Type*} [CommRing R] {v : R}
    (z : unitary (QuadraticAlgebra R v 0)) :
    ((pellConicUnitaryMulEquiv R v).symm z).snd = (z : QuadraticAlgebra R v 0).im :=
  rfl

/-- Canonical group isomorphism between `PellConic R v` and `pellMatrixSubgroup R v`. -/
def pellConicMatrixMulEquiv (R : Type*) [CommRing R] (v : R) :
    PellConic R v ≃* pellMatrixSubgroup R v where
  toFun p := ⟨pellGL v p.fst p.snd p.eq_one, pellGL_mem_pellMatrixSubgroup p.eq_one⟩
  invFun M := PellConic.mk ((M.1 : Matrix (Fin 2) (Fin 2) R) 0 0)
    ((M.1 : Matrix (Fin 2) (Fin 2) R) 1 0) (by
      rcases M.2 with ⟨a, b, hab, hM⟩
      rw [hM, pellMatrix_zero_zero, pellMatrix_one_zero]
      exact hab)
  left_inv p := by
    apply PellConic.ext <;> rfl
  right_inv M := by
    apply Subtype.ext
    apply Units.ext
    rcases M.2 with ⟨a, b, hab, hM⟩
    change pellMatrix v ((M.1 : Matrix (Fin 2) (Fin 2) R) 0 0)
      ((M.1 : Matrix (Fin 2) (Fin 2) R) 1 0) = (M.1 : Matrix (Fin 2) (Fin 2) R)
    rw [hM, pellMatrix_zero_zero, pellMatrix_one_zero]
  map_mul' p q := by
    apply Subtype.ext
    apply Units.ext
    change pellMatrix v (p.fst * q.fst + v * p.snd * q.snd) (p.fst * q.snd + p.snd * q.fst) =
      pellMatrix v p.fst p.snd * pellMatrix v q.fst q.snd
    exact (pellMatrix_mul v p.fst p.snd q.fst q.snd).symm

/-- Underlying matrix of `pellConicMatrixMulEquiv R v p`. -/
@[simp, grind =]
theorem coe_pellConicMatrixMulEquiv_apply {R : Type*} [CommRing R] {v : R} (p : PellConic R v) :
    ((pellConicMatrixMulEquiv R v p : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      pellMatrix v p.fst p.snd :=
  rfl

/-- First coordinate of `(pellConicMatrixMulEquiv R v).symm M`. -/
@[simp, grind =]
theorem fst_pellConicMatrixMulEquiv_symm_apply {R : Type*} [CommRing R] {v : R}
    (M : pellMatrixSubgroup R v) :
    ((pellConicMatrixMulEquiv R v).symm M).fst = (M.1 : Matrix (Fin 2) (Fin 2) R) 0 0 :=
  rfl

/-- Second coordinate of `(pellConicMatrixMulEquiv R v).symm M`. -/
@[simp, grind =]
theorem snd_pellConicMatrixMulEquiv_symm_apply {R : Type*} [CommRing R] {v : R}
    (M : pellMatrixSubgroup R v) :
    ((pellConicMatrixMulEquiv R v).symm M).snd = (M.1 : Matrix (Fin 2) (Fin 2) R) 1 0 :=
  rfl

/-- Canonical group isomorphism between `unitary (QuadraticAlgebra R v 0)` and
`pellMatrixSubgroup R v`. -/
def unitaryMatrixMulEquiv (R : Type*) [CommRing R] (v : R) :
    unitary (QuadraticAlgebra R v 0) ≃* pellMatrixSubgroup R v :=
  (pellConicUnitaryMulEquiv R v).symm.trans (pellConicMatrixMulEquiv R v)

/-- Underlying matrix of `unitaryMatrixMulEquiv R v z`. -/
@[simp, grind =]
theorem coe_unitaryMatrixMulEquiv_apply {R : Type*} [CommRing R] {v : R}
    (z : unitary (QuadraticAlgebra R v 0)) :
    ((unitaryMatrixMulEquiv R v z : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      pellMatrix v (z : QuadraticAlgebra R v 0).re (z : QuadraticAlgebra R v 0).im :=
  rfl

/-- Underlying quadratic algebra element of `(unitaryMatrixMulEquiv R v).symm M`. -/
@[simp, grind =]
theorem coe_unitaryMatrixMulEquiv_symm_apply {R : Type*} [CommRing R] {v : R}
    (M : pellMatrixSubgroup R v) :
    ((unitaryMatrixMulEquiv R v).symm M : QuadraticAlgebra R v 0) =
      ⟨(M.1 : Matrix (Fin 2) (Fin 2) R) 0 0, (M.1 : Matrix (Fin 2) (Fin 2) R) 1 0⟩ :=
  rfl

end PellMatrixGroup

/-! ### 3. Quadratic Involution on `QuadraticAlgebra K v 0` and Pell Conic Cyclicity -/

section FiniteFieldPell

/-- Local finiteness of `QuadraticAlgebra R a b` over any finite type `R`. -/
local instance instFiniteQuadraticAlgebraNormOneTorus {R : Type*} [Finite R] (a b : R) :
    Finite (QuadraticAlgebra R a b) :=
  Finite.of_equiv (R × R) (QuadraticAlgebra.equivProd a b).symm

private lemma two_ne_zero_of_invertible {K : Type*} [Field K] [Invertible (2 : K)] :
    (2 : K) ≠ 0 := by
  intro h
  have hmul : ⅟(2 : K) * (2 : K) = 1 := invOf_mul_self (2 : K)
  have h0 : ⅟(2 : K) * (2 : K) = 0 := by
    rw [← mul_zero (⅟(2 : K))]
    exact congrArg (⅟(2 : K) * ·) h
  exact one_ne_zero (hmul.symm.trans h0)

section StarInvolution

/-- Conjugation `starRingEnd (QuadraticAlgebra K v 0)` (`⟨a, b⟩ ↦ ⟨a, -b⟩`) is a
`FiniteField.IsQuadraticInvolution` whenever `K` is a finite field of odd characteristic and `v`
is not a square in `K`. -/
instance instIsQuadraticInvolutionStarRingEnd {K : Type*} [Field K] [Finite K]
    [Invertible (2 : K)] {v : K} [Fact (¬ IsSquare v)] :
    FiniteField.IsQuadraticInvolution (starRingEnd (QuadraticAlgebra K v 0)) where
  involutive := star_star
  ne_id := by
    intro heq
    have hω := DFunLike.congr_fun heq (ω : QuadraticAlgebra K v 0)
    have him := congrArg QuadraticAlgebra.im hω
    have hneg : (-1 : K) = 1 := by simpa [starRingEnd_apply] using him
    have h2 : (2 : K) = 0 := by linear_combination -hneg
    exact two_ne_zero_of_invertible h2

/-- Conjugation `(starRingAut : QuadraticAlgebra K v 0 →+* QuadraticAlgebra K v 0)` is a
`FiniteField.IsQuadraticInvolution` whenever `K` is a finite field of odd characteristic and `v`
is not a square in `K`. -/
instance instIsQuadraticInvolutionStarRingAut {K : Type*} [Field K] [Finite K]
    [Invertible (2 : K)] {v : K} [Fact (¬ IsSquare v)] :
    FiniteField.IsQuadraticInvolution
      ((starRingAut : RingAut (QuadraticAlgebra K v 0)) :
        QuadraticAlgebra K v 0 →+* QuadraticAlgebra K v 0) :=
  instIsQuadraticInvolutionStarRingEnd

/-- `QuadraticAlgebra.starAlgEquiv` coerced to a ring endomorphism is a
`FiniteField.IsQuadraticInvolution`. -/
instance instIsQuadraticInvolutionStarAlgEquiv {K : Type*} [Field K] [Finite K]
    [Invertible (2 : K)] {v : K} [Fact (¬ IsSquare v)] :
    FiniteField.IsQuadraticInvolution
      ((QuadraticAlgebra.starAlgEquiv (R := K) (a := v) (b := 0) :
        QuadraticAlgebra K v 0 ≃ₐ[K] QuadraticAlgebra K v 0) :
        QuadraticAlgebra K v 0 →+* QuadraticAlgebra K v 0) :=
  instIsQuadraticInvolutionStarRingEnd

/-- An element of `QuadraticAlgebra K v 0` is fixed by `starRingEnd` if and only if its imaginary
part vanishes. -/
theorem mem_eqLocusField_starRingEnd_iff {K : Type*} [Field K] [Invertible (2 : K)] {v : K}
    [Fact (¬ IsSquare v)] (x : QuadraticAlgebra K v 0) :
    x ∈ (starRingEnd (QuadraticAlgebra K v 0)).eqLocusField
      (RingHom.id (QuadraticAlgebra K v 0)) ↔ x.im = 0 := by
  rw [RingHom.mem_eqLocusField, starRingEnd_apply, RingHom.id_apply, QuadraticAlgebra.ext_iff,
    re_star, zero_mul, add_zero, im_star, eq_self_iff_true, true_and]
  constructor
  · intro h
    have h2 : (2 : K) * x.im = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero_of_invertible
  · intro h
    simp [h]

/-- Canonical ring isomorphism between the fixed subfield of `starRingEnd (QuadraticAlgebra K v 0)`
and the base field `K`. -/
def eqLocusFieldStarRingEquiv (K : Type*) [Field K] [Invertible (2 : K)] (v : K)
    [Fact (¬ IsSquare v)] :
    (starRingEnd (QuadraticAlgebra K v 0)).eqLocusField (RingHom.id (QuadraticAlgebra K v 0)) ≃+*
      K where
  toFun x := (x : QuadraticAlgebra K v 0).re
  invFun a := ⟨algebraMap K (QuadraticAlgebra K v 0) a,
    (mem_eqLocusField_starRingEnd_iff _).mpr (algebraMap_im a)⟩
  left_inv x := by
    apply Subtype.ext
    ext
    · rfl
    · exact ((mem_eqLocusField_starRingEnd_iff x.1).mp x.2).symm
  right_inv a := rfl
  map_mul' x y := by
    have hx : (x : QuadraticAlgebra K v 0).im = 0 :=
      (mem_eqLocusField_starRingEnd_iff x.1).mp x.2
    have hy : (y : QuadraticAlgebra K v 0).im = 0 :=
      (mem_eqLocusField_starRingEnd_iff y.1).mp y.2
    change (x.1 * y.1).re = x.1.re * y.1.re
    simp [hx, hy]
  map_add' x y := rfl

/-- Applying `eqLocusFieldStarRingEquiv K v` extracts the real coordinate. -/
@[simp, grind =]
theorem eqLocusFieldStarRingEquiv_apply {K : Type*} [Field K] [Invertible (2 : K)] {v : K}
    [Fact (¬ IsSquare v)]
    (x : (starRingEnd (QuadraticAlgebra K v 0)).eqLocusField
      (RingHom.id (QuadraticAlgebra K v 0))) :
    eqLocusFieldStarRingEquiv K v x = (x : QuadraticAlgebra K v 0).re :=
  rfl

/-- Coercing `(eqLocusFieldStarRingEquiv K v).symm a` to `QuadraticAlgebra K v 0` yields
`algebraMap K _ a`. -/
@[simp, grind =]
theorem coe_eqLocusFieldStarRingEquiv_symm_apply {K : Type*} [Field K] [Invertible (2 : K)]
    {v : K} [Fact (¬ IsSquare v)] (a : K) :
    (((eqLocusFieldStarRingEquiv K v).symm a :
      (starRingEnd (QuadraticAlgebra K v 0)).eqLocusField
        (RingHom.id (QuadraticAlgebra K v 0))) : QuadraticAlgebra K v 0) =
      algebraMap K (QuadraticAlgebra K v 0) a :=
  rfl

/-- Cardinality of the fixed subfield of `starRingEnd (QuadraticAlgebra K v 0)` equals
`Nat.card K`. -/
theorem natCard_eqLocusField_starRingEnd {K : Type*} [Field K] [Invertible (2 : K)] {v : K}
    [Fact (¬ IsSquare v)] :
    Nat.card ((starRingEnd (QuadraticAlgebra K v 0)).eqLocusField
      (RingHom.id (QuadraticAlgebra K v 0))) = Nat.card K :=
  Nat.card_congr (eqLocusFieldStarRingEquiv K v).toEquiv

/-- In `QuadraticAlgebra K v 0`, quadratic conjugation coincides with the `|K|`-power Frobenius map:
`star x = x ^ Nat.card K`. -/
theorem star_eq_pow_natCard {K : Type*} [Field K] [Finite K] [Invertible (2 : K)] {v : K}
    [Fact (¬ IsSquare v)] (x : QuadraticAlgebra K v 0) :
    star x = x ^ Nat.card K := by
  have h := FiniteField.IsQuadraticInvolution.apply_eq_pow_natCard_eqLocusField
    (σ := starRingEnd (QuadraticAlgebra K v 0)) x
  rw [starRingEnd_apply, natCard_eqLocusField_starRingEnd] at h
  exact h

/-- Coordinate form of Frobenius conjugation: `⟨a, -b⟩ = ⟨a, b⟩ ^ Nat.card K` in
`QuadraticAlgebra K v 0`. -/
theorem mk_neg_eq_pow_natCard {K : Type*} [Field K] [Finite K] [Invertible (2 : K)] {v : K}
    [Fact (¬ IsSquare v)] (a b : K) :
    (⟨a, -b⟩ : QuadraticAlgebra K v 0) = (⟨a, b⟩ : QuadraticAlgebra K v 0) ^ Nat.card K := by
  simpa only [star_mk, zero_mul, add_zero] using
    star_eq_pow_natCard (⟨a, b⟩ : QuadraticAlgebra K v 0)

/-- Under `eqLocusFieldStarRingEquiv`, the involution relative norm `relNorm` coincides with
`QuadraticAlgebra.norm`. -/
theorem eqLocusFieldStarRingEquiv_relNorm {K : Type*} [Field K] [Finite K] [Invertible (2 : K)]
    {v : K} [Fact (¬ IsSquare v)] (x : QuadraticAlgebra K v 0) :
    eqLocusFieldStarRingEquiv K v
        ((starRingEnd (QuadraticAlgebra K v 0)).relNorm
          FiniteField.IsQuadraticInvolution.involutive x) =
      QuadraticAlgebra.norm x := by
  rw [eqLocusFieldStarRingEquiv_apply, RingHom.coe_relNorm_apply, starRingEnd_apply,
    ← algebraMap_norm_eq_mul_star, algebraMap_re]

/-- Coerced to `QuadraticAlgebra K v 0`, `relNorm` of `starRingEnd` equals
`algebraMap K _ (QuadraticAlgebra.norm x)`. -/
theorem coe_relNorm_starRingEnd_apply {K : Type*} [Field K] [Finite K] [Invertible (2 : K)]
    {v : K} [Fact (¬ IsSquare v)] (x : QuadraticAlgebra K v 0) :
    (((starRingEnd (QuadraticAlgebra K v 0)).relNorm
        FiniteField.IsQuadraticInvolution.involutive x :
      (starRingEnd (QuadraticAlgebra K v 0)).eqLocusField
        (RingHom.id (QuadraticAlgebra K v 0))) : QuadraticAlgebra K v 0) =
      algebraMap K (QuadraticAlgebra K v 0) (QuadraticAlgebra.norm x) := by
  rw [RingHom.coe_relNorm_apply, starRingEnd_apply, algebraMap_norm_eq_mul_star]

end StarInvolution

section PellIsomorphisms

/-- A unit `u : (QuadraticAlgebra K v 0)ˣ` belongs to `normOneSubgroup (starRingEnd _)` if and
only if `QuadraticAlgebra.norm (u : QuadraticAlgebra K v 0) = 1`. -/
theorem mem_normOneSubgroup_starRingEnd_iff {K : Type*} [Field K] [Finite K]
    [Invertible (2 : K)] {v : K} [Fact (¬ IsSquare v)] {u : (QuadraticAlgebra K v 0)ˣ} :
    u ∈ FiniteField.IsQuadraticInvolution.normOneSubgroup
      (starRingEnd (QuadraticAlgebra K v 0)) ↔
      QuadraticAlgebra.norm (u : QuadraticAlgebra K v 0) = 1 := by
  rw [FiniteField.IsQuadraticInvolution.mem_normOneSubgroup_iff_mul_eq_one,
    starRingEnd_apply, ← algebraMap_norm_eq_mul_star, ← map_one (algebraMap K _),
    algebraMap_inj]

/-- Canonical group isomorphism between the involution norm-one subgroup of
`(QuadraticAlgebra K v 0)ˣ` and `unitary (QuadraticAlgebra K v 0)`. -/
def normOneSubgroupUnitaryMulEquiv (K : Type*) [Field K] [Finite K] [Invertible (2 : K)]
    (v : K) [Fact (¬ IsSquare v)] :
    FiniteField.IsQuadraticInvolution.normOneSubgroup (starRingEnd (QuadraticAlgebra K v 0)) ≃*
      unitary (QuadraticAlgebra K v 0) where
  toFun u := ⟨(u : (QuadraticAlgebra K v 0)ˣ),
    QuadraticAlgebra.norm_eq_one_iff_mem_unitary.mp
      (mem_normOneSubgroup_starRingEnd_iff.mp u.2)⟩
  invFun z := ⟨Unitary.toUnits z, mem_normOneSubgroup_starRingEnd_iff.mpr
    (QuadraticAlgebra.norm_eq_one_iff_mem_unitary.mpr z.2)⟩
  left_inv _ := Subtype.ext (Units.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- Underlying element of `normOneSubgroupUnitaryMulEquiv K v u`. -/
@[simp, grind =]
theorem coe_normOneSubgroupUnitaryMulEquiv_apply {K : Type*} [Field K] [Finite K]
    [Invertible (2 : K)] {v : K} [Fact (¬ IsSquare v)]
    (u : FiniteField.IsQuadraticInvolution.normOneSubgroup
      (starRingEnd (QuadraticAlgebra K v 0))) :
    (normOneSubgroupUnitaryMulEquiv K v u : QuadraticAlgebra K v 0) =
      ((u : (QuadraticAlgebra K v 0)ˣ) : QuadraticAlgebra K v 0) :=
  rfl

/-- Underlying unit of `(normOneSubgroupUnitaryMulEquiv K v).symm z`. -/
@[simp, grind =]
theorem coe_normOneSubgroupUnitaryMulEquiv_symm_apply {K : Type*} [Field K] [Finite K]
    [Invertible (2 : K)] {v : K} [Fact (¬ IsSquare v)]
    (z : unitary (QuadraticAlgebra K v 0)) :
    (((normOneSubgroupUnitaryMulEquiv K v).symm z :
      (QuadraticAlgebra K v 0)ˣ) : QuadraticAlgebra K v 0) = (z : QuadraticAlgebra K v 0) :=
  rfl

/-- Canonical group isomorphism between `PellConic K v` and
`FiniteField.IsQuadraticInvolution.normOneSubgroup (starRingEnd (QuadraticAlgebra K v 0))`. -/
def pellConicNormOneMulEquiv (K : Type*) [Field K] [Finite K] [Invertible (2 : K)]
    (v : K) [Fact (¬ IsSquare v)] :
    PellConic K v ≃*
      FiniteField.IsQuadraticInvolution.normOneSubgroup (starRingEnd (QuadraticAlgebra K v 0)) :=
  (pellConicUnitaryMulEquiv K v).trans (normOneSubgroupUnitaryMulEquiv K v).symm

/-- Underlying `QuadraticAlgebra K v 0` element of `pellConicNormOneMulEquiv K v p`. -/
@[simp, grind =]
theorem coe_pellConicNormOneMulEquiv_apply {K : Type*} [Field K] [Finite K]
    [Invertible (2 : K)] {v : K} [Fact (¬ IsSquare v)] (p : PellConic K v) :
    (((pellConicNormOneMulEquiv K v p : (QuadraticAlgebra K v 0)ˣ) : QuadraticAlgebra K v 0)) =
      ⟨p.fst, p.snd⟩ :=
  rfl

/-- First coordinate of `(pellConicNormOneMulEquiv K v).symm u`. -/
@[simp, grind =]
theorem fst_pellConicNormOneMulEquiv_symm_apply {K : Type*} [Field K] [Finite K]
    [Invertible (2 : K)] {v : K} [Fact (¬ IsSquare v)]
    (u : FiniteField.IsQuadraticInvolution.normOneSubgroup
      (starRingEnd (QuadraticAlgebra K v 0))) :
    ((pellConicNormOneMulEquiv K v).symm u).fst =
      ((u : (QuadraticAlgebra K v 0)ˣ) : QuadraticAlgebra K v 0).re :=
  rfl

/-- Second coordinate of `(pellConicNormOneMulEquiv K v).symm u`. -/
@[simp, grind =]
theorem snd_pellConicNormOneMulEquiv_symm_apply {K : Type*} [Field K] [Finite K]
    [Invertible (2 : K)] {v : K} [Fact (¬ IsSquare v)]
    (u : FiniteField.IsQuadraticInvolution.normOneSubgroup
      (starRingEnd (QuadraticAlgebra K v 0))) :
    ((pellConicNormOneMulEquiv K v).symm u).snd =
      ((u : (QuadraticAlgebra K v 0)ˣ) : QuadraticAlgebra K v 0).im :=
  rfl

/-- Canonical group isomorphism between
`FiniteField.IsQuadraticInvolution.normOneSubgroup (starRingEnd (QuadraticAlgebra K v 0))` and
`pellMatrixSubgroup K v`. -/
def normOneSubgroupMatrixMulEquiv (K : Type*) [Field K] [Finite K] [Invertible (2 : K)]
    (v : K) [Fact (¬ IsSquare v)] :
    FiniteField.IsQuadraticInvolution.normOneSubgroup (starRingEnd (QuadraticAlgebra K v 0)) ≃*
      pellMatrixSubgroup K v :=
  (normOneSubgroupUnitaryMulEquiv K v).trans (unitaryMatrixMulEquiv K v)

/-- Underlying matrix of `normOneSubgroupMatrixMulEquiv K v u`. -/
@[simp, grind =]
theorem coe_normOneSubgroupMatrixMulEquiv_apply {K : Type*} [Field K] [Finite K]
    [Invertible (2 : K)] {v : K} [Fact (¬ IsSquare v)]
    (u : FiniteField.IsQuadraticInvolution.normOneSubgroup
      (starRingEnd (QuadraticAlgebra K v 0))) :
    ((normOneSubgroupMatrixMulEquiv K v u : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      pellMatrix v ((u : (QuadraticAlgebra K v 0)ˣ) : QuadraticAlgebra K v 0).re
        ((u : (QuadraticAlgebra K v 0)ˣ) : QuadraticAlgebra K v 0).im :=
  rfl

/-- Underlying quadratic algebra element of `(normOneSubgroupMatrixMulEquiv K v).symm M`. -/
@[simp, grind =]
theorem coe_normOneSubgroupMatrixMulEquiv_symm_apply {K : Type*} [Field K] [Finite K]
    [Invertible (2 : K)] {v : K} [Fact (¬ IsSquare v)] (M : pellMatrixSubgroup K v) :
    (((normOneSubgroupMatrixMulEquiv K v).symm M : (QuadraticAlgebra K v 0)ˣ) :
      QuadraticAlgebra K v 0) =
      ⟨(M.1 : Matrix (Fin 2) (Fin 2) K) 0 0, (M.1 : Matrix (Fin 2) (Fin 2) K) 1 0⟩ :=
  rfl

variable {K : Type*} [Field K] [Finite K] [Invertible (2 : K)] {v : K} [Fact (¬ IsSquare v)]

/-- Cardinality of `normOneSubgroup (starRingEnd (QuadraticAlgebra K v 0))` equals
`Nat.card K + 1`. -/
theorem natCard_normOneSubgroup_quadratic :
    Nat.card (FiniteField.IsQuadraticInvolution.normOneSubgroup
      (starRingEnd (QuadraticAlgebra K v 0))) = Nat.card K + 1 := by
  rw [FiniteField.IsQuadraticInvolution.natCard_normOneSubgroup,
    natCard_eqLocusField_starRingEnd]

/-- Cardinality of `unitary (QuadraticAlgebra K v 0)` equals `Nat.card K + 1`. -/
theorem natCard_unitary_quadratic :
    Nat.card (unitary (QuadraticAlgebra K v 0)) = Nat.card K + 1 := by
  rw [← Nat.card_congr (normOneSubgroupUnitaryMulEquiv K v).toEquiv,
    natCard_normOneSubgroup_quadratic]

/-- Cardinality of the Pell conic `PellConic K v` equals `Nat.card K + 1`. -/
theorem natCard_pellConic :
    Nat.card (PellConic K v) = Nat.card K + 1 := by
  rw [Nat.card_congr (pellConicNormOneMulEquiv K v).toEquiv, natCard_normOneSubgroup_quadratic]

/-- Cardinality of `pellMatrixSubgroup K v` equals `Nat.card K + 1`. -/
theorem natCard_pellMatrixSubgroup :
    Nat.card (pellMatrixSubgroup K v) = Nat.card K + 1 := by
  rw [← Nat.card_congr (pellConicMatrixMulEquiv K v).toEquiv, natCard_pellConic]

/-- `unitary (QuadraticAlgebra K v 0)` is cyclic. -/
theorem isCyclic_unitary_quadratic : IsCyclic (unitary (QuadraticAlgebra K v 0)) :=
  (normOneSubgroupUnitaryMulEquiv K v).isCyclic.mp
    (FiniteField.IsQuadraticInvolution.isCyclic_normOneSubgroup
      (starRingEnd (QuadraticAlgebra K v 0)))

/-- `PellConic K v` is cyclic. -/
theorem isCyclic_pellConic : IsCyclic (PellConic K v) :=
  (pellConicNormOneMulEquiv K v).symm.isCyclic.mp
    (FiniteField.IsQuadraticInvolution.isCyclic_normOneSubgroup
      (starRingEnd (QuadraticAlgebra K v 0)))

/-- `pellMatrixSubgroup K v` is cyclic. -/
theorem isCyclic_pellMatrixSubgroup : IsCyclic (pellMatrixSubgroup K v) :=
  (pellConicMatrixMulEquiv K v).isCyclic.mp isCyclic_pellConic

/-- `PellConic K v` is isomorphic to `Multiplicative (ZMod (Nat.card K + 1))`. -/
theorem nonempty_mulEquiv_zmod_pellConic :
    Nonempty (PellConic K v ≃* Multiplicative (ZMod (Nat.card K + 1))) := by
  obtain ⟨e⟩ := FiniteField.IsQuadraticInvolution.nonempty_mulEquiv_zmod_normOneSubgroup
    (starRingEnd (QuadraticAlgebra K v 0))
  rw [natCard_eqLocusField_starRingEnd] at e
  exact ⟨(pellConicNormOneMulEquiv K v).trans e⟩

/-- `unitary (QuadraticAlgebra K v 0)` is isomorphic to `Multiplicative (ZMod (Nat.card K + 1))`. -/
theorem nonempty_mulEquiv_zmod_unitary :
    Nonempty (unitary (QuadraticAlgebra K v 0) ≃* Multiplicative (ZMod (Nat.card K + 1))) := by
  obtain ⟨e⟩ := nonempty_mulEquiv_zmod_pellConic (K := K) (v := v)
  exact ⟨(pellConicUnitaryMulEquiv K v).symm.trans e⟩

/-- `pellMatrixSubgroup K v` is isomorphic to `Multiplicative (ZMod (Nat.card K + 1))`. -/
theorem nonempty_mulEquiv_zmod_pellMatrixSubgroup :
    Nonempty (pellMatrixSubgroup K v ≃* Multiplicative (ZMod (Nat.card K + 1))) := by
  obtain ⟨e⟩ := nonempty_mulEquiv_zmod_pellConic (K := K) (v := v)
  exact ⟨(pellConicMatrixMulEquiv K v).symm.trans e⟩

/-- **Primitive-generator norm theorem for `QuadraticAlgebra K v 0`**: if `g` generates
`(QuadraticAlgebra K v 0)ˣ`, then `Units.mk0 (QuadraticAlgebra.norm (g : ...)) _` generates
`Kˣ` of order `Nat.card K - 1`, and `g ^ (Nat.card K - 1)` generates `normOneSubgroup` of order
`Nat.card K + 1`. -/
theorem norm_zpowers_eq_top_of_zpowers_eq_top {g : (QuadraticAlgebra K v 0)ˣ}
    (hg : Subgroup.zpowers g = ⊤) :
    let hn0 : QuadraticAlgebra.norm (g : QuadraticAlgebra K v 0) ≠ 0 := by
      rw [ne_eq, norm_eq_zero_iff_eq_zero]
      exact g.ne_zero
    Subgroup.zpowers (Units.mk0 (QuadraticAlgebra.norm (g : QuadraticAlgebra K v 0)) hn0) = ⊤ ∧
      orderOf (Units.mk0 (QuadraticAlgebra.norm (g : QuadraticAlgebra K v 0)) hn0) =
        Nat.card K - 1 ∧
      orderOf (g ^ (Nat.card K - 1)) = Nat.card K + 1 := by
  intro hn0
  set σ := starRingEnd (QuadraticAlgebra K v 0)
  have hz := FiniteField.IsQuadraticInvolution.unitsMap_relNorm_zpowers_eq_top (σ := σ) hg
  have hord_u := FiniteField.IsQuadraticInvolution.orderOf_unitsMap_relNorm_eq (σ := σ) hg
  have hord_pow := FiniteField.IsQuadraticInvolution.orderOf_pow_natCard_sub_one (σ := σ) hg
  rw [natCard_eqLocusField_starRingEnd] at hord_u hord_pow
  set u := Units.map (σ.relNorm FiniteField.IsQuadraticInvolution.involutive).toMonoidHom g
  let eUnits : (σ.eqLocusField (RingHom.id (QuadraticAlgebra K v 0)))ˣ ≃* Kˣ :=
    Units.mapEquiv (eqLocusFieldStarRingEquiv K v).toMulEquiv
  have heu : eUnits u = Units.mk0 (QuadraticAlgebra.norm (g : QuadraticAlgebra K v 0)) hn0 := by
    apply Units.ext
    change eqLocusFieldStarRingEquiv K v
        (σ.relNorm FiniteField.IsQuadraticInvolution.involutive (g : QuadraticAlgebra K v 0)) =
      QuadraticAlgebra.norm (g : QuadraticAlgebra K v 0)
    exact eqLocusFieldStarRingEquiv_relNorm (g : QuadraticAlgebra K v 0)
  rw [← heu]
  refine ⟨?_, ?_, hord_pow⟩
  · have hmap := congrArg (Subgroup.map eUnits.toMonoidHom) hz
    simpa [eUnits.toMonoidHom.map_zpowers, eUnits.surjective] using hmap
  · rw [MulEquiv.orderOf_eq, hord_u]

/-- Raising any unit `g : (QuadraticAlgebra K v 0)ˣ` to `Nat.card K - 1` produces an element
of `normOneSubgroup (starRingEnd (QuadraticAlgebra K v 0))`. -/
theorem pow_natCard_sub_one_mem_normOneSubgroup_quadratic
    (g : (QuadraticAlgebra K v 0)ˣ) :
    g ^ (Nat.card K - 1) ∈
      FiniteField.IsQuadraticInvolution.normOneSubgroup
        (starRingEnd (QuadraticAlgebra K v 0)) := by
  rw [← natCard_eqLocusField_starRingEnd (K := K) (v := v)]
  exact FiniteField.IsQuadraticInvolution.pow_natCard_sub_one_mem_normOneSubgroup _ g

/-- If `g` generates `(QuadraticAlgebra K v 0)ˣ`, then the Pell conic element corresponding to
`g ^ (Nat.card K - 1)` generates `PellConic K v`. -/
theorem mem_zpowers_pellConic_of_zpowers_eq_top {g : (QuadraticAlgebra K v 0)ˣ}
    (hg : Subgroup.zpowers g = ⊤) (p : PellConic K v) :
    p ∈ Subgroup.zpowers ((pellConicNormOneMulEquiv K v).symm
      ⟨g ^ (Nat.card K - 1), pow_natCard_sub_one_mem_normOneSubgroup_quadratic g⟩) := by
  set σ := starRingEnd (QuadraticAlgebra K v 0)
  have hgen := FiniteField.IsQuadraticInvolution.zpowers_normOneGenerator_eq_top (σ := σ) hg
  have heq :
      (⟨g ^ (Nat.card K - 1), pow_natCard_sub_one_mem_normOneSubgroup_quadratic g⟩ :
        FiniteField.IsQuadraticInvolution.normOneSubgroup σ) =
        ⟨g ^ (Nat.card (σ.eqLocusField (RingHom.id (QuadraticAlgebra K v 0))) - 1),
          FiniteField.IsQuadraticInvolution.pow_natCard_sub_one_mem_normOneSubgroup σ g⟩ :=
    Subtype.ext (congrArg (g ^ ·) (congrArg (· - 1) natCard_eqLocusField_starRingEnd.symm))
  rw [heq]
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
    (hgen.symm ▸ Subgroup.mem_top (pellConicNormOneMulEquiv K v p))
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, by rw [← map_zpow, hk, MulEquiv.symm_apply_apply]⟩

/-- Explicit `MulEquiv` `PellConic K v ≃* Multiplicative (ZMod (Nat.card K + 1))` induced by any
primitive generator `g : (QuadraticAlgebra K v 0)ˣ`. -/
noncomputable def pellConicMulEquivZModOfGenerator {g : (QuadraticAlgebra K v 0)ˣ}
    (hg : Subgroup.zpowers g = ⊤) :
    PellConic K v ≃* Multiplicative (ZMod (Nat.card K + 1)) :=
  (zmodMulEquivOfGenerator (G := PellConic K v)
    (g := (pellConicNormOneMulEquiv K v).symm
      ⟨g ^ (Nat.card K - 1), pow_natCard_sub_one_mem_normOneSubgroup_quadratic g⟩)
    (mem_zpowers_pellConic_of_zpowers_eq_top hg) natCard_pellConic).symm

/-- Definitional unfolding of `QuadraticAlgebra.pellConicMulEquivZModOfGenerator`. -/
theorem pellConicMulEquivZModOfGenerator_def {g : (QuadraticAlgebra K v 0)ˣ}
    (hg : Subgroup.zpowers g = ⊤) :
    pellConicMulEquivZModOfGenerator hg =
      (zmodMulEquivOfGenerator (G := PellConic K v)
        (g := (pellConicNormOneMulEquiv K v).symm
          ⟨g ^ (Nat.card K - 1), pow_natCard_sub_one_mem_normOneSubgroup_quadratic g⟩)
        (mem_zpowers_pellConic_of_zpowers_eq_top hg) natCard_pellConic).symm :=
  rfl

/-- Applying `pellConicMulEquivZModOfGenerator hg` to the `i`-th power of the Pell generator
associated to `g ^ (Nat.card K - 1)` yields `Multiplicative.ofAdd (i : ZMod (Nat.card K + 1))`. -/
@[simp, grind =]
theorem pellConicMulEquivZModOfGenerator_apply_zpow {g : (QuadraticAlgebra K v 0)ˣ}
    (hg : Subgroup.zpowers g = ⊤) (i : ℤ) :
    pellConicMulEquivZModOfGenerator hg
        (((pellConicNormOneMulEquiv K v).symm
          ⟨g ^ (Nat.card K - 1),
            pow_natCard_sub_one_mem_normOneSubgroup_quadratic g⟩) ^ i) =
      Multiplicative.ofAdd (i : ZMod (Nat.card K + 1)) := by
  rw [pellConicMulEquivZModOfGenerator_def]
  exact zmodMulEquivOfGenerator_symm_apply_zpow
    (G := PellConic K v)
    (g := (pellConicNormOneMulEquiv K v).symm
      ⟨g ^ (Nat.card K - 1), pow_natCard_sub_one_mem_normOneSubgroup_quadratic g⟩)
    (mem_zpowers_pellConic_of_zpowers_eq_top hg) natCard_pellConic i

/-- Applying `(pellConicMulEquivZModOfGenerator hg).symm` to `Multiplicative.ofAdd (i : ℤ)` yields
the `i`-th power of the Pell generator associated to `g ^ (Nat.card K - 1)`. -/
@[simp, grind =]
theorem pellConicMulEquivZModOfGenerator_symm_apply_ofAdd {g : (QuadraticAlgebra K v 0)ˣ}
    (hg : Subgroup.zpowers g = ⊤) (i : ℤ) :
    (pellConicMulEquivZModOfGenerator hg).symm (Multiplicative.ofAdd i) =
      ((pellConicNormOneMulEquiv K v).symm
        ⟨g ^ (Nat.card K - 1),
          pow_natCard_sub_one_mem_normOneSubgroup_quadratic g⟩) ^ i := by
  rw [pellConicMulEquivZModOfGenerator_def, MulEquiv.symm_symm]
  exact zmodMulEquivOfGenerator_apply_ofAdd_intCast
    (G := PellConic K v)
    (g := (pellConicNormOneMulEquiv K v).symm
      ⟨g ^ (Nat.card K - 1), pow_natCard_sub_one_mem_normOneSubgroup_quadratic g⟩)
    (mem_zpowers_pellConic_of_zpowers_eq_top hg) natCard_pellConic i

/-- Existence of a primitive generator of `PellConic K v` of order `Nat.card K + 1`. -/
theorem exists_primitive_pellConic_generator :
    ∃ p : PellConic K v, Subgroup.zpowers p = ⊤ ∧ orderOf p = Nat.card K + 1 := by
  have _ : IsCyclic (PellConic K v) := isCyclic_pellConic
  obtain ⟨p, hp⟩ := IsCyclic.exists_generator (α := PellConic K v)
  have htop : Subgroup.zpowers p = ⊤ := (Subgroup.eq_top_iff' _).mpr hp
  exact ⟨p, htop, (orderOf_eq_card_of_zpowers_eq_top htop).trans natCard_pellConic⟩

/-- Existence of a primitive generator of `pellMatrixSubgroup K v` of order `Nat.card K + 1`. -/
theorem exists_primitive_pellMatrixSubgroup_generator :
    ∃ M : pellMatrixSubgroup K v, Subgroup.zpowers M = ⊤ ∧ orderOf M = Nat.card K + 1 := by
  have _ : IsCyclic (pellMatrixSubgroup K v) := isCyclic_pellMatrixSubgroup
  obtain ⟨M, hM⟩ := IsCyclic.exists_generator (α := pellMatrixSubgroup K v)
  have htop : Subgroup.zpowers M = ⊤ := (Subgroup.eq_top_iff' _).mpr hM
  exact ⟨M, htop, (orderOf_eq_card_of_zpowers_eq_top htop).trans natCard_pellMatrixSubgroup⟩

end PellIsomorphisms

end FiniteFieldPell

/-! ### 4. Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- In `ZMod 3`, `-1` is not a square. -/
theorem not_isSquare_neg_one_zmod_three : ¬ IsSquare (-1 : ZMod 3) := by
  rintro ⟨x, hx⟩
  fin_cases x <;> revert hx <;> decide

/-- Positive witness (`ZMod 3`, `v = -1`): `PellConic (ZMod 3) (-1)` has cardinality `4`. -/
theorem natCard_pellConic_zmod_three_neg_one :
    Nat.card (PellConic (ZMod 3) (-1)) = 4 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fact (¬ IsSquare (-1 : ZMod 3)) := ⟨not_isSquare_neg_one_zmod_three⟩
  let _ : Invertible (2 : ZMod 3) := invertibleOfNonzero (by decide : (2 : ZMod 3) ≠ 0)
  rw [natCard_pellConic (K := ZMod 3) (v := -1), Nat.card_zmod]

/-- The point `(0, 1)` lies on the Pell conic `a ^ 2 + b ^ 2 = 1` over `ZMod 3` and generates
the cyclic group `PellConic (ZMod 3) (-1)` of order `4`. -/
theorem orderOf_pellConic_zmod_three_gen :
    let g : PellConic (ZMod 3) (-1) := PellConic.mk 0 1 (by decide)
    IsCyclic (PellConic (ZMod 3) (-1)) ∧ orderOf g = 4 ∧ Subgroup.zpowers g = ⊤ := by
  intro g
  have hg4 : g ^ 4 = 1 := by
    apply PellConic.ext <;> decide
  have hord : orderOf g = 4 := by
    rw [orderOf_eq_iff (by omega)]
    refine ⟨hg4, fun m hm0 hm4 ↦ ?_⟩
    interval_cases m <;> intro h <;> have hfst := congrArg PellConic.fst h <;>
      have hsnd := congrArg PellConic.snd h <;> revert hfst hsnd <;> decide
  have htop : Subgroup.zpowers g = ⊤ :=
    (Subgroup.card_eq_iff_eq_top (Subgroup.zpowers g)).mp <| by
      rw [Nat.card_zpowers, hord, natCard_pellConic_zmod_three_neg_one]
  exact ⟨isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, htop⟩, hord, htop⟩

/-- In `ZMod 5`, `3` (`= -2`) is not a square. -/
theorem not_isSquare_three_zmod_five : ¬ IsSquare (3 : ZMod 5) := by
  rintro ⟨x, hx⟩
  fin_cases x <;> revert hx <;> decide

/-- Positive witness (`ZMod 5`, `v = 3 = -2`): `PellConic (ZMod 5) 3` has cardinality `6`. -/
theorem natCard_pellConic_zmod_five_three :
    Nat.card (PellConic (ZMod 5) 3) = 6 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fact (¬ IsSquare (3 : ZMod 5)) := ⟨not_isSquare_three_zmod_five⟩
  let _ : Invertible (2 : ZMod 5) := invertibleOfNonzero (by decide : (2 : ZMod 5) ≠ 0)
  rw [natCard_pellConic (K := ZMod 5) (v := 3), Nat.card_zmod]

/-- The point `(-2, 1)` lies on the Pell conic `a ^ 2 - 3 * b ^ 2 = 1` over `ZMod 5` and
generates the cyclic group `PellConic (ZMod 5) 3` of order `6`. -/
theorem orderOf_pellConic_zmod_five_gen :
    let g : PellConic (ZMod 5) 3 := PellConic.mk (-2) 1 (by decide)
    IsCyclic (PellConic (ZMod 5) 3) ∧ orderOf g = 6 ∧ Subgroup.zpowers g = ⊤ := by
  intro g
  have hg6 : g ^ 6 = 1 := by
    apply PellConic.ext <;> decide
  have hord : orderOf g = 6 := by
    rw [orderOf_eq_iff (by omega)]
    refine ⟨hg6, fun m hm0 hm6 ↦ ?_⟩
    interval_cases m <;> intro h <;> have hfst := congrArg PellConic.fst h <;>
      have hsnd := congrArg PellConic.snd h <;> revert hfst hsnd <;> decide
  have htop : Subgroup.zpowers g = ⊤ :=
    (Subgroup.card_eq_iff_eq_top (Subgroup.zpowers g)).mp <| by
      rw [Nat.card_zpowers, hord, natCard_pellConic_zmod_five_three]
  exact ⟨isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, htop⟩, hord, htop⟩

/-- Sharpness witness (`ZMod 5`, `v = 1`): `1` is a square in `ZMod 5`, and `PellConic (ZMod 5) 1`
has `4` solutions rather than `Nat.card (ZMod 5) + 1 = 6`. -/
theorem natCard_pellConic_zmod_five_one :
    IsSquare (1 : ZMod 5) ∧
      Nat.card (PellConic (ZMod 5) 1) = 4 ∧
      Nat.card (PellConic (ZMod 5) 1) ≠ Nat.card (ZMod 5) + 1 := by
  have hcard : Nat.card (PellConic (ZMod 5) 1) = 4 := by
    rw [Nat.card_eq_fintype_card]
    decide
  refine ⟨IsSquare.one, hcard, ?_⟩
  rw [hcard, Nat.card_zmod]
  omega

/-- Sharpness witness (`ZMod 5`, `v = 1`): when `v = 1` is a square in `ZMod 5`,
`QuadraticAlgebra (ZMod 5) 1 0` has nonzero zero divisors and is not an integral domain. -/
theorem exists_mul_eq_zero_quadraticAlgebra_zmod_five_one :
    (∃ x y : QuadraticAlgebra (ZMod 5) 1 0, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0) ∧
      ¬ IsDomain (QuadraticAlgebra (ZMod 5) 1 0) := by
  have hzd : ∃ x y : QuadraticAlgebra (ZMod 5) 1 0, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0 := by
    refine ⟨⟨1, 1⟩, ⟨1, -1⟩, ?_, ?_, ?_⟩ <;> decide
  refine ⟨hzd, fun hdom ↦ ?_⟩
  rcases hzd with ⟨x, y, hx, hy, hxy⟩
  exact (mul_eq_zero.mp hxy).elim hx hy

end Witnesses

end QuadraticAlgebra
