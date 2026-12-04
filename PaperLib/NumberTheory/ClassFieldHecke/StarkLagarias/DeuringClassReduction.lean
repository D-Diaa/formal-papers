module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TauCeti.Algebra.Group.Conj
public import TauCeti.FieldTheory.Galois.FixedField
public import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality
public import TauCeti.NumberTheory.Chebotarev.FixedField.FiberCount
public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
public import TauCeti.NumberTheory.NumberField.Discriminant.Relative
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
public import TauCeti.NumberTheory.NumberField.ResidueDegree
public import TauCeti.RingTheory.DedekindDomain.Discriminant.Separable
public import TauCeti.RingTheory.DedekindDomain.RamificationLocus
public import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Deuring's Cyclic Fixed-Field Reduction and Frobenius Fiber Multiplicity

Formalizes Deuring's cyclic reduction (M. Deuring 1935; J. C. Lagarias and A. M. Odlyzko 1977,
*Algebraic Number Fields*, Durham Symposium, Academic Press, §3 Lemma 3.1 and §4) from finite
Galois extensions `L / K` to cyclic abelian extensions `L / L^⟨g⟩`
(`\label{sec:lo-deuring-reduction}`):

* `\label{def:lo-deuring-fiber-mult}`, `\label{lem:lo-deuring-orbit-stabilizer}`,
  `\label{thm:lo-deuring-coset-fiber}`: `loDeuringFiberMult`, `loDeuringCosetFiber`,
  `loDeuring_mem_cosetFiber_mk`, `loDeuring_fiberMult_one`, `loDeuring_zpowers_le_centralizer`,
  `loDeuring_card_zpowers_dvd_centralizer`, `loDeuring_card_centralizer_eq_stabilizer`,
  `loDeuring_conjClass_ncard_mul_centralizer`, `loDeuring_fiberMult_pos`,
  `loDeuring_fiberMult_mul_card_zpowers`, `loDeuring_index_zpowers_eq`,
  `loDeuring_index_div_conjClass_eq_fiberMult`, `loDeuring_conjClass_density_eq`,
  `loDeuring_conjClass_density_div_fiberMult`, `loDeuring_conjClass_density_ratio_eq`,
  `loDeuring_cosetFiber_eq_empty_of_notMem`, `loDeuring_cosetFiber_ncard_eq`,
  `loDeuring_cosetFiber_self_ncard`.
* `\label{def:lo-deuring-subset-char-weight}`, `\label{thm:lo-deuring-abelian-orthogonality}`,
  `\label{cor:lo-deuring-galois-orthogonality}`: `loDeuringSubsetCharWeight`,
  `loDeuring_norm_char_apply`, `loDeuring_norm_char_inv_apply`,
  `loDeuring_subsetCharWeight_one`, `loDeuring_subsetCharWeight_singleton`,
  `loDeuring_card_dual_eq`, `loDeuring_sum_char_orthogonality`, `loDeuring_char_indicator_eq`,
  `loDeuring_subsetCharWeight_div_card_one`, `loDeuring_norm_subsetCharWeight_le`,
  `loDeuring_subset_indicator_eq`, `loDeuring_galois_char_indicator_eq`,
  `loDeuring_galois_artin_indicator_of_unramified`.
* `\label{prop:lo-deuring-fixed-field-invariants}`, `\label{thm:lo-deuring-frobenius-pushforward}`:
  `loDeuring_isAbelianGalois_fixedField`, `loDeuring_isCyclic_galois_fixedField`,
  `loDeuring_finrank_fixedField_eq`, `loDeuring_finrank_fixedField_eq_orderOf`,
  `loDeuring_finrank_base_fixedField_mul`, `loDeuring_natAbs_discr_tower`,
  `loDeuring_discr_pow_dvd_discr_tower`, `loDeuring_discr_fixedField_le`,
  `loDeuring_frobenius_pushforward`, `loDeuring_frobenius_pushforward_of_gt_discr`,
  `loDeuring_fixedField_prime_fiber_ncard`.
* `\label{def:lo-deuring-prime-finsets}`, `\label{thm:lo-deuring-weighted-transfer}`,
  `\label{thm:lo-deuring-ramified-higher-deg-bounds}`: `loDeuringPrimesUpTo`,
  `loDeuring_mem_primesUpTo`, `loDeuringDegOneFrobFinset`, `loDeuring_mem_degOneFrobFinset`,
  `loDeuringHigherDegFinset`, `loDeuring_mem_higherDegFinset`,
  `loDeuring_unramified_weighted_transfer_eq`,
  `loDeuring_weighted_transfer_eq_of_support_gt_discr`, `loDeuring_weighted_transfer_lower_le`,
  `loDeuring_weighted_transfer_upper_le`, `loDeuring_prod_absNorm_ramifiedPrimes_dvd_discr`,
  `loDeuring_sum_log_ramifiedPrimes_le`, `loDeuring_sum_log_ramifiedPrimes_le_two_mul`,
  `loDeuring_card_ramifiedPrimes_le`, `loDeuring_log_transfer_error_le`,
  `loDeuring_card_higherDegFinset_le`, `loDeuring_sum_log_higherDegFinset_le`.
* `\label{prop:lo-deuring-s3-witness}`, `\label{prop:lo-deuring-sharpness-counterexamples}`,
  `\label{prop:lo-deuring-number-field-witnesses}`: `loDeuringS3Swap`, `loDeuringS3Cycle`,
  `loDeuring_s3Swap_invariants`, `loDeuring_s3Cycle_invariants`, `loDeuring_s3One_invariants`,
  `loDeuring_s3_density_partition`, `loDeuringKleinGen`, `loDeuring_sharpness_s3_one`,
  `loDeuring_sharpness_klein_nonunit`, `loDeuring_sharpness_s3_char_orthogonality_fails`,
  `loDeuring_rat_trivial_witness`, `loDeuring_cyclotomic4_witness`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IntermediateField NumberField Set
open scoped NumberField Pointwise commutatorElement

namespace NumberField.StarkLagarias

/-! ### 1. Orbit-Stabilizer Ratios and Conjugation Coset Fibers on Finite Groups -/

section FiniteGroupDeuring

/-- Deuring fiber multiplicity `m_G(g) = |Z_G(g)| / |⟨g⟩|` (`\label{def:lo-deuring-fiber-mult}`). -/
def loDeuringFiberMult {G : Type*} [Group G] [Fintype G] (g : G) : ℕ :=
  Nat.card (Subgroup.centralizer {g}) / Fintype.card (Subgroup.zpowers g)

/-- Left-coset fiber `{x⟨g⟩ ∈ G ⧸ ⟨g⟩ | x⁻¹ * γ * x = g}` (`\label{def:lo-deuring-fiber-mult}`). -/
def loDeuringCosetFiber {G : Type*} [Group G] (g γ : G) : Set (G ⧸ Subgroup.zpowers g) :=
  {c : G ⧸ Subgroup.zpowers g | ∃ x : G, (QuotientGroup.mk x : G ⧸ Subgroup.zpowers g) = c ∧
    x⁻¹ * γ * x = g}

/-- Inclusion `⟨g⟩ ≤ Z_G(g)` (`\label{lem:lo-deuring-orbit-stabilizer}`). -/
theorem loDeuring_zpowers_le_centralizer {G : Type*} [Group G] (g : G) :
    Subgroup.zpowers g ≤ Subgroup.centralizer {g} :=
  Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)

/-- Coset-representative characterization of `loDeuringCosetFiber`
(`\label{def:lo-deuring-fiber-mult}`). -/
@[scoped simp]
theorem loDeuring_mem_cosetFiber_mk {G : Type*} [Group G] (g γ x : G) :
    (QuotientGroup.mk x : G ⧸ Subgroup.zpowers g) ∈ loDeuringCosetFiber g γ ↔
      x⁻¹ * γ * x = g := by
  refine ⟨?_, fun hx ↦ ⟨x, rfl, hx⟩⟩
  rintro ⟨y, hy, hy_eq⟩
  have hmem := loDeuring_zpowers_le_centralizer g (QuotientGroup.eq.mp hy)
  rw [Subgroup.mem_centralizer_singleton_iff] at hmem
  calc
    x⁻¹ * γ * x = (y⁻¹ * x)⁻¹ * (y⁻¹ * γ * y) * (y⁻¹ * x) := by group
    _ = (y⁻¹ * x)⁻¹ * (g * (y⁻¹ * x)) := by rw [hy_eq, mul_assoc]
    _ = (y⁻¹ * x)⁻¹ * (y⁻¹ * x * g) := by rw [← hmem]
    _ = g := inv_mul_cancel_left (y⁻¹ * x) g

/-- At `1 : G`, `loDeuringFiberMult 1 = |G|` (`\label{def:lo-deuring-fiber-mult}`). -/
@[simp]
theorem loDeuring_fiberMult_one {G : Type*} [Group G] [Fintype G] :
    loDeuringFiberMult (1 : G) = Fintype.card G := by
  unfold loDeuringFiberMult
  have hcent : Subgroup.centralizer {(1 : G)} = ⊤ := by
    ext x
    simp [Subgroup.mem_centralizer_singleton_iff]
  rw [hcent, Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_zpowers, orderOf_one,
    Nat.div_one]

/-- Lagrange divisibility `|⟨g⟩| ∣ |Z_G(g)|` (`\label{lem:lo-deuring-orbit-stabilizer}`). -/
theorem loDeuring_card_zpowers_dvd_centralizer {G : Type*} [Group G]
    (g : G) [Fintype (Subgroup.zpowers g)] :
    Fintype.card (Subgroup.zpowers g) ∣ Nat.card (Subgroup.centralizer {g}) := by
  rw [← Nat.card_eq_fintype_card]
  exact Subgroup.card_dvd_of_le (loDeuring_zpowers_le_centralizer g)

/-- Cardinality agreement of `Subgroup.centralizer {g}` with `MulAction.stabilizer (ConjAct G) g`
(`\label{lem:lo-deuring-orbit-stabilizer}`). -/
theorem loDeuring_card_centralizer_eq_stabilizer {G : Type*} [Group G] (g : G) :
    Nat.card (Subgroup.centralizer {g}) = Nat.card (MulAction.stabilizer (ConjAct G) g) := by
  refine Nat.card_congr (Equiv.ofBijective (fun x ↦ ⟨ConjAct.toConjAct x.1, ?_⟩) ⟨?_, ?_⟩)
  · rw [MulAction.mem_stabilizer_iff, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct]
    have hx := x.2
    rw [Subgroup.mem_centralizer_singleton_iff] at hx
    rw [hx, mul_inv_cancel_right]
  · intro x₁ x₂ h
    dsimp only at h
    have hval : ConjAct.toConjAct x₁.1 = ConjAct.toConjAct x₂.1 :=
      congrArg (Subtype.val : MulAction.stabilizer (ConjAct G) g → ConjAct G) h
    exact Subtype.ext (ConjAct.toConjAct.injective hval)
  · intro y
    set a : G := ConjAct.ofConjAct y.1
    refine ⟨⟨a, ?_⟩, Subtype.ext (ConjAct.toConjAct_ofConjAct y.1)⟩
    have hy : a * g * a⁻¹ = g := y.2
    rw [Subgroup.mem_centralizer_singleton_iff]
    calc
      a * g = (a * g * a⁻¹) * a := by group
      _ = g * a := by rw [hy]

/-- Orbit-stabilizer product formula `|[g]| * |Z_G(g)| = |G|`
(`\label{lem:lo-deuring-orbit-stabilizer}`). -/
theorem loDeuring_conjClass_ncard_mul_centralizer {G : Type*} [Group G] [Fintype G] (g : G) :
    (ConjClasses.mk g).carrier.ncard * Nat.card (Subgroup.centralizer {g}) = Fintype.card G := by
  rw [ConjClasses.ncard_carrier_mk, Subgroup.index_mul_card, Nat.card_eq_fintype_card]

/-- Exact product `m_G(g) * |⟨g⟩| = |Z_G(g)|` (`\label{lem:lo-deuring-orbit-stabilizer}`). -/
theorem loDeuring_fiberMult_mul_card_zpowers {G : Type*} [Group G] [Fintype G] (g : G) :
    loDeuringFiberMult g * Fintype.card (Subgroup.zpowers g) =
      Nat.card (Subgroup.centralizer {g}) :=
  Nat.div_mul_cancel (loDeuring_card_zpowers_dvd_centralizer g)

/-- Positivity `0 < m_G(g)` (`\label{lem:lo-deuring-orbit-stabilizer}`). -/
theorem loDeuring_fiberMult_pos {G : Type*} [Group G] [Fintype G] (g : G) :
    0 < loDeuringFiberMult g := by
  have hpos : 0 < Nat.card (Subgroup.centralizer {g}) := Nat.card_pos
  rw [← loDeuring_fiberMult_mul_card_zpowers g] at hpos
  exact Nat.pos_of_mul_pos_right hpos

/-- Index factorization `[G : ⟨g⟩] = |[g]| * m_G(g)` (`\label{lem:lo-deuring-orbit-stabilizer}`). -/
theorem loDeuring_index_zpowers_eq {G : Type*} [Group G] [Fintype G] (g : G) :
    (Subgroup.zpowers g).index = (ConjClasses.mk g).carrier.ncard * loDeuringFiberMult g := by
  apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := Subgroup.zpowers g))
  calc
    (Subgroup.zpowers g).index * Fintype.card (Subgroup.zpowers g) = Fintype.card G := by
      rw [← Nat.card_eq_fintype_card (α := Subgroup.zpowers g), Subgroup.index_mul_card,
        Nat.card_eq_fintype_card]
    _ = ((ConjClasses.mk g).carrier.ncard * loDeuringFiberMult g) *
          Fintype.card (Subgroup.zpowers g) := by
      rw [← loDeuring_conjClass_ncard_mul_centralizer g, ← loDeuring_fiberMult_mul_card_zpowers]
      ring

/-- Exact quotient `[G : ⟨g⟩] / |[g]| = m_G(g)` (`\label{lem:lo-deuring-orbit-stabilizer}`). -/
theorem loDeuring_index_div_conjClass_eq_fiberMult {G : Type*} [Group G] [Fintype G] (g : G) :
    (Subgroup.zpowers g).index / (ConjClasses.mk g).carrier.ncard = loDeuringFiberMult g := by
  have hG : 0 < Fintype.card G := Fintype.card_pos
  rw [← loDeuring_conjClass_ncard_mul_centralizer g] at hG
  rw [loDeuring_index_zpowers_eq, Nat.mul_div_right _ (Nat.pos_of_mul_pos_right hG)]

/-- Real conjugacy-class density `|C| / |G| = 1 / |Z_G(g)|`
(`\label{lem:lo-deuring-orbit-stabilizer}`). -/
theorem loDeuring_conjClass_density_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (g : G) :
    ((ConjClasses.mk g).carrier.toFinset.card : ℝ) / (Fintype.card G : ℝ) =
      1 / (Nat.card (Subgroup.centralizer {g}) : ℝ) := by
  rw [← Set.ncard_coe_finset, Set.coe_toFinset, ← loDeuring_conjClass_ncard_mul_centralizer g]
  push_cast
  have hZ_ne : (Nat.card (Subgroup.centralizer {g}) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hG_ne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmul : ((ConjClasses.mk g).carrier.ncard : ℝ) *
      (Nat.card (Subgroup.centralizer {g}) : ℝ) = (Fintype.card G : ℝ) := by
    exact_mod_cast loDeuring_conjClass_ncard_mul_centralizer g
  have hC_ne : ((ConjClasses.mk g).carrier.ncard : ℝ) ≠ 0 :=
    left_ne_zero_of_mul (hmul.symm ▸ hG_ne)
  field_simp [hZ_ne, hC_ne]

/-- Deuring's real density reduction `|C| / |G| = (1 / |⟨g⟩|) / m_G(g)`
(`\label{lem:lo-deuring-orbit-stabilizer}`). -/
theorem loDeuring_conjClass_density_div_fiberMult {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (g : G) :
    ((ConjClasses.mk g).carrier.toFinset.card : ℝ) / (Fintype.card G : ℝ) =
      (1 / (Fintype.card (Subgroup.zpowers g) : ℝ)) / (loDeuringFiberMult g : ℝ) := by
  rw [loDeuring_conjClass_density_eq, ← loDeuring_fiberMult_mul_card_zpowers g]
  push_cast
  have hH_ne : (Fintype.card (Subgroup.zpowers g) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm_ne : (loDeuringFiberMult g : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (loDeuring_fiberMult_pos g).ne'
  field_simp [hH_ne, hm_ne]

/-- Expanded ratio `|C| / |G| = (1 / |H|) * (|H| / |Z_G(g)|)`
(`\label{lem:lo-deuring-orbit-stabilizer}`). -/
theorem loDeuring_conjClass_density_ratio_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (g : G) :
    ((ConjClasses.mk g).carrier.toFinset.card : ℝ) / (Fintype.card G : ℝ) =
      (1 / (Fintype.card (Subgroup.zpowers g) : ℝ)) *
        ((Fintype.card (Subgroup.zpowers g) : ℝ) /
          (Nat.card (Subgroup.centralizer {g}) : ℝ)) := by
  rw [loDeuring_conjClass_density_eq]
  have hH_ne : (Fintype.card (Subgroup.zpowers g) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hZ_ne : (Nat.card (Subgroup.centralizer {g}) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  field_simp [hH_ne, hZ_ne]

/-- Outside `[g]`, `loDeuringCosetFiber g γ` is empty (`\label{thm:lo-deuring-coset-fiber}`). -/
theorem loDeuring_cosetFiber_eq_empty_of_notMem {G : Type*} [Group G] {g γ : G}
    (hγ : γ ∉ (ConjClasses.mk g).carrier) :
    loDeuringCosetFiber g γ = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun c ⟨x, _, hx⟩ ↦ hγ ?_
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  exact ⟨x⁻¹, by simpa [inv_inv] using hx⟩

/-- Exact coset-fiber cardinality `|loDeuringCosetFiber g γ| = m_G(g)` for `γ ∈ [g]`
(`\label{thm:lo-deuring-coset-fiber}`). -/
theorem loDeuring_cosetFiber_ncard_eq {G : Type*} [Group G] [Fintype G]
    {g γ : G} (hγ : γ ∈ (ConjClasses.mk g).carrier) :
    (loDeuringCosetFiber g γ).ncard = loDeuringFiberMult g := by
  obtain ⟨x₀, hx₀⟩ := isConj_iff.mp
    (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hγ)).symm
  set T : Set G := {x : G | x⁻¹ * γ * x = g}
  have hT_mem : ∀ x : G, x ∈ T ↔ x₀⁻¹ * x ∈ Subgroup.centralizer {g} := fun x ↦ by
    change x⁻¹ * γ * x = g ↔ x₀⁻¹ * x ∈ Subgroup.centralizer {g}
    rw [← hx₀, Subgroup.mem_centralizer_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · calc
        x₀⁻¹ * x * g = x₀⁻¹ * x * (x⁻¹ * (x₀ * g * x₀⁻¹) * x) :=
          congrArg ((x₀⁻¹ * x) * ·) h.symm
        _ = g * (x₀⁻¹ * x) := by group
    · calc
        x⁻¹ * (x₀ * g * x₀⁻¹) * x = (x₀⁻¹ * x)⁻¹ * (g * (x₀⁻¹ * x)) := by group
        _ = (x₀⁻¹ * x)⁻¹ * (x₀⁻¹ * x * g) := by rw [← h]
        _ = g := inv_mul_cancel_left (x₀⁻¹ * x) g
  let eTZ : Subgroup.centralizer {g} ≃ T :=
    { toFun := fun z ↦ ⟨x₀ * z.1, (hT_mem (x₀ * z.1)).mpr (by simp [z.2])⟩
      invFun := fun x ↦ ⟨x₀⁻¹ * x.1, (hT_mem x.1).mp x.2⟩
      left_inv := fun z ↦ Subtype.ext (inv_mul_cancel_left x₀ z.1)
      right_inv := fun x ↦ Subtype.ext (mul_inv_cancel_left x₀ x.1) }
  have hcard_T : Nat.card T = Nat.card (Subgroup.centralizer {g}) := (Nat.card_congr eTZ).symm
  let proj : T → loDeuringCosetFiber g γ := fun x ↦
    ⟨QuotientGroup.mk x.1, (loDeuring_mem_cosetFiber_mk g γ x.1).mpr x.2⟩
  have hfib : ∀ c : loDeuringCosetFiber g γ,
      Nat.card {x : T // proj x = c} = Fintype.card (Subgroup.zpowers g) := fun c ↦ by
    obtain ⟨x₁, hx₁_c, _⟩ := c.2
    let eH : Subgroup.zpowers g ≃ {x : T // proj x = c} :=
      { toFun := fun h ↦
          have hmem : (QuotientGroup.mk (x₁ * h.1) : G ⧸ Subgroup.zpowers g) = c.1 := by
            rw [← hx₁_c, QuotientGroup.eq]
            simp [h.2]
          ⟨⟨x₁ * h.1, (loDeuring_mem_cosetFiber_mk g γ (x₁ * h.1)).mp (hmem ▸ c.2)⟩,
            Subtype.ext hmem⟩
        invFun := fun y ↦
          ⟨x₁⁻¹ * y.1.1, QuotientGroup.eq.mp ((congrArg Subtype.val y.2).trans hx₁_c.symm).symm⟩
        left_inv := fun h ↦ Subtype.ext (inv_mul_cancel_left x₁ h.1)
        right_inv := fun y ↦ Subtype.ext (Subtype.ext (mul_inv_cancel_left x₁ y.1.1)) }
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_congr eH).symm
  have _ : Finite (loDeuringCosetFiber g γ) := Set.toFinite _
  have _ : Fintype (loDeuringCosetFiber g γ) := Fintype.ofFinite _
  have hmul : (loDeuringCosetFiber g γ).ncard * Fintype.card (Subgroup.zpowers g) =
      Nat.card (Subgroup.centralizer {g}) := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rw [← hcard_T, ← Nat.card_congr (Equiv.sigmaFiberEquiv proj), Nat.card_sigma]
    rw [Finset.sum_congr rfl fun c _ ↦ hfib c, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := Subgroup.zpowers g))
  rw [hmul, loDeuring_fiberMult_mul_card_zpowers]

/-- Specialization `|loDeuringCosetFiber g g| = |Z_G(g)| / |⟨g⟩|`
(`\label{thm:lo-deuring-coset-fiber}`). -/
theorem loDeuring_cosetFiber_self_ncard {G : Type*} [Group G] [Fintype G] (g : G) :
    (loDeuringCosetFiber g g).ncard =
      Nat.card (Subgroup.centralizer {g}) / Fintype.card (Subgroup.zpowers g) :=
  loDeuring_cosetFiber_ncard_eq (ConjClasses.mem_carrier_iff_mk_eq.mpr rfl)

end FiniteGroupDeuring

/-! ### 2. Finite Abelian Dual Character Orthogonality on `A →* ℂˣ` and `Gal(L / E) →* ℂˣ` -/

section AbelianCharacterOrthogonality

/-- Complex norm `‖χ g‖ = 1` on any finite group (`\label{def:lo-deuring-subset-char-weight}`). -/
@[scoped simp]
theorem loDeuring_norm_char_apply {G : Type*} [Group G] [Finite G] (χ : G →* ℂˣ) (g : G) :
    ‖(χ g : ℂ)‖ = 1 := by
  have hpos : 0 < orderOf g := (isOfFinOrder_of_finite g).orderOf_pos
  have h1 : (χ g : ℂ) ^ orderOf g = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpos.ne').mp (by rw [← norm_pow, h1, norm_one])

/-- Complex norm `‖(χ g)⁻¹‖ = 1` on any finite group
(`\label{def:lo-deuring-subset-char-weight}`). -/
theorem loDeuring_norm_char_inv_apply {G : Type*} [Group G] [Finite G] (χ : G →* ℂˣ) (g : G) :
    ‖(((χ g)⁻¹ : ℂˣ) : ℂ)‖ = 1 := by
  rw [← map_inv]
  exact loDeuring_norm_char_apply χ g⁻¹

/-- Subset character weight `w_S(χ) = ∑ σ ∈ S, (χ σ)⁻¹`
(`\label{def:lo-deuring-subset-char-weight}`). -/
def loDeuringSubsetCharWeight {A : Type*} [Group A] (S : Finset A) (χ : A →* ℂˣ) : ℂ :=
  ∑ σ ∈ S, (((χ σ)⁻¹ : ℂˣ) : ℂ)

/-- Evaluation `w_S(1) = S.card` (`\label{def:lo-deuring-subset-char-weight}`). -/
@[simp]
theorem loDeuring_subsetCharWeight_one {A : Type*} [Group A] (S : Finset A) :
    loDeuringSubsetCharWeight S 1 = (S.card : ℂ) := by
  simp [loDeuringSubsetCharWeight]

/-- Singleton evaluation `w_{σ}(χ) = (χ σ)⁻¹` (`\label{def:lo-deuring-subset-char-weight}`). -/
@[simp]
theorem loDeuring_subsetCharWeight_singleton {A : Type*} [Group A] (σ : A) (χ : A →* ℂˣ) :
    loDeuringSubsetCharWeight {σ} χ = (((χ σ)⁻¹ : ℂˣ) : ℂ) := by
  simp [loDeuringSubsetCharWeight]

/-- Dual group cardinality `|Hom(A, ℂˣ)| = |A|` (`\label{thm:lo-deuring-abelian-orthogonality}`). -/
theorem loDeuring_card_dual_eq (A : Type*) [CommGroup A] [Fintype A] :
    Fintype.card (A →* ℂˣ) = Fintype.card A := by
  have _ : NeZero ((Monoid.exponent A : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card (α := A)]
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A ℂ

/-- Column character orthogonality on `A →* ℂˣ` (`\label{thm:lo-deuring-abelian-orthogonality}`). -/
theorem loDeuring_sum_char_orthogonality {A : Type*} [CommGroup A] [Fintype A] [DecidableEq A]
    (σ τ : A) :
    ∑ χ : A →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) * ((χ τ : ℂˣ) : ℂ) =
      if τ = σ then (Fintype.card A : ℂ) else 0 := by
  have _ : NeZero ((Monoid.exponent A : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  rw [CommGroup.sum_inv_mul_monoidHom_apply_eq_ite, Nat.card_eq_fintype_card]

/-- Normalized character point-indicator identity on `A →* ℂˣ`
(`\label{thm:lo-deuring-abelian-orthogonality}`). -/
theorem loDeuring_char_indicator_eq {A : Type*} [CommGroup A] [Fintype A] [DecidableEq A]
    (σ τ : A) :
    (1 / (Fintype.card A : ℂ)) *
        ∑ χ : A →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) * ((χ τ : ℂˣ) : ℂ) =
      if τ = σ then 1 else 0 := by
  have hcard : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [loDeuring_sum_char_orthogonality]
  split_ifs
  · exact one_div_mul_cancel hcard
  · exact mul_zero _

/-- Trivial-character density `(1 / |A|) * w_S(1) = |S| / |A|`
(`\label{thm:lo-deuring-abelian-orthogonality}`). -/
theorem loDeuring_subsetCharWeight_div_card_one {A : Type*} [CommGroup A] [Fintype A]
    (S : Finset A) :
    (1 / (Fintype.card A : ℂ)) * loDeuringSubsetCharWeight S 1 =
      (S.card : ℂ) / (Fintype.card A : ℂ) := by
  rw [loDeuring_subsetCharWeight_one, one_div_mul_eq_div]

/-- Uniform bound `‖w_S(χ)‖ ≤ |S|` (`\label{thm:lo-deuring-abelian-orthogonality}`). -/
theorem loDeuring_norm_subsetCharWeight_le {A : Type*} [Group A] [Finite A]
    (S : Finset A) (χ : A →* ℂˣ) :
    ‖loDeuringSubsetCharWeight S χ‖ ≤ (S.card : ℝ) := by
  unfold loDeuringSubsetCharWeight
  refine (norm_sum_le S _).trans ?_
  rw [Finset.sum_congr rfl fun σ _ ↦ loDeuring_norm_char_inv_apply χ σ]
  simp

/-- Subset indicator identity `(1 / |A|) * ∑ χ, w_S(χ) * χ(τ) = 1_{τ ∈ S}`
(`\label{thm:lo-deuring-abelian-orthogonality}`). -/
theorem loDeuring_subset_indicator_eq {A : Type*} [CommGroup A] [Fintype A] [DecidableEq A]
    (S : Finset A) (τ : A) :
    (1 / (Fintype.card A : ℂ)) *
        ∑ χ : A →* ℂˣ, loDeuringSubsetCharWeight S χ * ((χ τ : ℂˣ) : ℂ) =
      if τ ∈ S then 1 else 0 := by
  have hswap : (∑ χ : A →* ℂˣ, loDeuringSubsetCharWeight S χ * ((χ τ : ℂˣ) : ℂ)) =
      ∑ σ ∈ S, ∑ χ : A →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) * ((χ τ : ℂˣ) : ℂ) := by
    unfold loDeuringSubsetCharWeight
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  simp_rw [loDeuring_char_indicator_eq]
  exact Finset.sum_ite_eq S τ (fun _ ↦ (1 : ℂ))

open scoped IsMulCommutative in
/-- Galois character point-indicator on `Gal(L / E) →* ℂˣ`
(`\label{cor:lo-deuring-galois-orthogonality}`). -/
theorem loDeuring_galois_char_indicator_eq {E L : Type*}
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    [DecidableEq (L ≃ₐ[E] L)] (σ τ : L ≃ₐ[E] L) :
    (1 / (Nat.card (L ≃ₐ[E] L) : ℂ)) *
        ∑ χ : (L ≃ₐ[E] L) →* ℂˣ, (((χ σ)⁻¹ : ℂˣ) : ℂ) * ((χ τ : ℂˣ) : ℂ) =
      if τ = σ then 1 else 0 := by
  have _ : NeZero ((Monoid.exponent (L ≃ₐ[E] L) : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  have hcard : (Nat.card (L ≃ₐ[E] L) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [CommGroup.sum_inv_mul_monoidHom_apply_eq_ite]
  split_ifs
  · exact one_div_mul_cancel hcard
  · exact mul_zero _

open scoped IsMulCommutative in
/-- Artin-symbol Frobenius indicator via `Gal(L / E) →* ℂˣ` at an unramified prime `𝔓`
(`\label{cor:lo-deuring-galois-orthogonality}`). -/
theorem loDeuring_galois_artin_indicator_of_unramified {E L : Type*}
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (σ : L ≃ₐ[E] L) (𝔓 : HeightOneSpectrum (𝓞 E)) [𝔓.asIdeal.IsMaximal]
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔓.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 E) Q)
    [Decidable (𝔓 ∈ NumberField.Chebotarev.frobeniusPrimeSet E L (ConjClasses.mk σ))] :
    (1 / (Nat.card (L ≃ₐ[E] L) : ℂ)) *
        ∑ χ : (L ≃ₐ[E] L) →* ℂˣ,
          (((χ σ)⁻¹ : ℂˣ) : ℂ) *
            ((χ (NumberField.artinSymbol (L := L) 𝔓.asIdeal hur).out : ℂˣ) : ℂ) =
      if 𝔓 ∈ NumberField.Chebotarev.frobeniusPrimeSet E L (ConjClasses.mk σ) then 1 else 0 := by
  let _ : DecidableEq (L ≃ₐ[E] L) := Classical.decEq _
  rw [loDeuring_galois_char_indicator_eq]
  have hout_iff : (NumberField.artinSymbol (L := L) 𝔓.asIdeal hur).out = σ ↔
      𝔓 ∈ NumberField.Chebotarev.frobeniusPrimeSet E L (ConjClasses.mk σ) := by
    rw [NumberField.Chebotarev.mem_frobeniusPrimeSet_iff_artinSymbol_eq hur]
    have hout : ConjClasses.mk (NumberField.artinSymbol (L := L) 𝔓.asIdeal hur).out =
        NumberField.artinSymbol (L := L) 𝔓.asIdeal hur :=
      Quotient.out_eq _
    refine ⟨fun h ↦ h ▸ hout.symm, fun h ↦ ?_⟩
    have hmk : ConjClasses.mk (NumberField.artinSymbol (L := L) 𝔓.asIdeal hur).out =
        ConjClasses.mk σ := hout.trans h
    obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hmk)
    calc
      (NumberField.artinSymbol (L := L) 𝔓.asIdeal hur).out
          = c⁻¹ * (c * (NumberField.artinSymbol (L := L) 𝔓.asIdeal hur).out * c⁻¹) * c := by group
      _ = c⁻¹ * (c * σ) := by rw [hc, mul_assoc, mul_comm σ c]
      _ = σ := inv_mul_cancel_left c σ
  by_cases hmem : 𝔓 ∈ NumberField.Chebotarev.frobeniusPrimeSet E L (ConjClasses.mk σ)
  · simp [hout_iff.mpr hmem, hmem]
  · simp [mt hout_iff.mp hmem, hmem]

end AbelianCharacterOrthogonality

/-! ### 3. Deuring's Cyclic Fixed Field, Discriminant Dominance, and Frobenius Pushforward -/

section FixedFieldPushforward

/-- Abelian Galois structure on `L / L^⟨g⟩` (`\label{prop:lo-deuring-fixed-field-invariants}`). -/
theorem loDeuring_isAbelianGalois_fixedField {K L : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (g : L ≃ₐ[K] L) :
    IsAbelianGalois ↥(IntermediateField.fixedField (Subgroup.zpowers g)) L := by
  let E := IntermediateField.fixedField (Subgroup.zpowers g)
  have _ : IsGalois E L := IsGalois.tower_top_of_isGalois K E L
  have _ : IsMulCommutative (L ≃ₐ[E] L) := ⟨⟨AlgEquiv.fixedField_zpowers_mul_comm g⟩⟩
  exact {}

/-- Cyclicity of `Gal(L / L^⟨g⟩)` (`\label{prop:lo-deuring-fixed-field-invariants}`). -/
theorem loDeuring_isCyclic_galois_fixedField {K L : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (g : L ≃ₐ[K] L) :
    IsCyclic (L ≃ₐ[↥(IntermediateField.fixedField (Subgroup.zpowers g))] L) :=
  isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_, g.zpowers_toFixedFieldAlgEquiv_eq_top⟩

/-- Degree `[L : L^⟨g⟩] = |⟨g⟩|` (`\label{prop:lo-deuring-fixed-field-invariants}`). -/
theorem loDeuring_finrank_fixedField_eq {K L : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (g : L ≃ₐ[K] L) [Fintype (Subgroup.zpowers g)] :
    Module.finrank ↥(IntermediateField.fixedField (Subgroup.zpowers g)) L =
      Fintype.card (Subgroup.zpowers g) := by
  rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_eq_fintype_card]

/-- Degree `[L : L^⟨g⟩] = orderOf g` (`\label{prop:lo-deuring-fixed-field-invariants}`). -/
theorem loDeuring_finrank_fixedField_eq_orderOf {K L : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (g : L ≃ₐ[K] L) :
    Module.finrank ↥(IntermediateField.fixedField (Subgroup.zpowers g)) L = orderOf g := by
  rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers]

/-- Tower degree `[L^⟨g⟩ : K] * orderOf g = [L : K]`
(`\label{prop:lo-deuring-fixed-field-invariants}`). -/
theorem loDeuring_finrank_base_fixedField_mul {K L : Type*}
    [Field K] [Field L] [Algebra K L] (g : L ≃ₐ[K] L) :
    Module.finrank K ↥(IntermediateField.fixedField (Subgroup.zpowers g)) * orderOf g =
      Module.finrank K L :=
  IntermediateField.finrank_fixedField_zpowers_mul_orderOf g

attribute [local instance] FractionRing.liftAlgebra in
/-- Discriminant tower `|d_L| = |d_F|^{[L : F]} * N(relDiscr (𝓞 F) (𝓞 L))`
(`\label{prop:lo-deuring-fixed-field-invariants}`). -/
theorem loDeuring_natAbs_discr_tower {F L : Type*}
    [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] :
    (NumberField.discr L).natAbs =
      (NumberField.discr F).natAbs ^ Module.finrank F L *
        Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 L)) := by
  have htower := TauCeti.relDiscr_tower (A := ℤ) (B := 𝓞 F) (C := 𝓞 L)
  rw [TauCeti.NumberField.relDiscr_int_ringOfIntegers L,
    TauCeti.NumberField.relDiscr_int_ringOfIntegers F,
    ← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L, Ideal.relNorm_int] at htower
  simpa only [map_mul, map_pow, Ideal.absNorm_span_singleton, Algebra.norm_self,
    MonoidHom.id_apply, Int.natAbs_natCast] using congrArg Ideal.absNorm htower

/-- Discriminant power divisibility `|d_F|^{[L : F]} ∣ |d_L|`
(`\label{prop:lo-deuring-fixed-field-invariants}`). -/
theorem loDeuring_discr_pow_dvd_discr_tower {F L : Type*}
    [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] :
    (NumberField.discr F).natAbs ^ Module.finrank F L ∣ (NumberField.discr L).natAbs :=
  ⟨Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 L)), loDeuring_natAbs_discr_tower⟩

/-- Discriminant dominance `|d_{L^⟨g⟩}| ≤ |d_L|`
(`\label{prop:lo-deuring-fixed-field-invariants}`). -/
theorem loDeuring_discr_fixedField_le {K L : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (g : L ≃ₐ[K] L) :
    (NumberField.discr ↥(IntermediateField.fixedField (Subgroup.zpowers g))).natAbs ≤
      (NumberField.discr L).natAbs := by
  let E := IntermediateField.fixedField (Subgroup.zpowers g)
  have hL_pos : 0 < (NumberField.discr L).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)
  have hpow_le := Nat.le_of_dvd hL_pos (loDeuring_discr_pow_dvd_discr_tower (F := ↥E) (L := L))
  exact (Nat.le_self_pow (Module.finrank_pos (R := ↥E) (M := L)).ne' _).trans hpow_le

private theorem inertiaDeg_eq_one_of_prime_absNorm {K F : Type*}
    [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    {𝔓 : HeightOneSpectrum (𝓞 F)} (hprime : Nat.Prime (Ideal.absNorm 𝔓.asIdeal)) :
    𝔓.asIdeal.inertiaDeg (𝓞 K) = 1 := by
  by_contra hne
  have hpos : 0 < 𝔓.asIdeal.inertiaDeg (𝓞 K) := Ideal.inertiaDeg_pos (R := 𝓞 K) (q := 𝔓.asIdeal)
  have hgt1 : 1 < 𝔓.asIdeal.inertiaDeg (𝓞 K) := by omega
  have hhi := TauCeti.mem_higherDegreePrimes_of_one_lt_inertiaDeg (K := K) hgt1
  exact (TauCeti.mem_higherDegreePrimes_iff_not_prime_absNorm.mp hhi) hprime

private theorem two_le_absNorm_prime {F : Type*} [Field F] [NumberField F]
    (𝔭 : HeightOneSpectrum (𝓞 F)) : 2 ≤ Ideal.absNorm 𝔭.asIdeal := by
  have hpN : TauCeti.rationalPrimeBelow 𝔭 ≤ Ideal.absNorm 𝔭.asIdeal := by
    simpa using TauCeti.rationalPrimeBelow_pow_le_absNorm (𝔭 := 𝔭) (n := 1)
      (Ideal.inertiaDeg_pos _ _)
  exact (TauCeti.prime_rationalPrimeBelow 𝔭).two_le.trans hpN

private theorem isUnramifiedAt_of_prime_absNorm_gt_discr
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {𝔭 : HeightOneSpectrum (𝓞 K)} (hp : Nat.Prime (Ideal.absNorm 𝔭.asIdeal))
    (hgt : (NumberField.discr L).natAbs < Ideal.absNorm 𝔭.asIdeal)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal] :
    Algebra.IsUnramifiedAt (𝓞 K) Q := by
  have hnot_hi : 𝔭 ∉ TauCeti.higherDegreePrimes K :=
    mt TauCeti.mem_higherDegreePrimes_iff_not_prime_absNorm.mp (not_not.mpr hp)
  have hf1 : Ideal.inertiaDeg 𝔭.asIdeal ℤ = 1 := by
    have hpos := Ideal.inertiaDeg_pos 𝔭.asIdeal ℤ
    rw [TauCeti.mem_higherDegreePrimes] at hnot_hi
    omega
  have hndvd : ¬ ((TauCeti.rationalPrimeBelow 𝔭 : ℤ) ∣ NumberField.discr L) := by
    intro hdvd
    have hpos : 0 < (NumberField.discr L).natAbs :=
      Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)
    have hle := Nat.le_of_dvd hpos (Int.natCast_dvd.mp hdvd)
    have hq_eq : TauCeti.rationalPrimeBelow 𝔭 = Ideal.absNorm 𝔭.asIdeal := by
      rw [TauCeti.absNorm_eq_rationalPrimeBelow_pow, hf1, pow_one]
    omega
  have hur_in : Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(TauCeti.rationalPrimeBelow 𝔭 : ℤ)}) :=
    (NumberField.not_dvd_discr_iff_isUnramifiedIn L (𝓞 L)
      (Nat.prime_iff_prime_int.mp (TauCeti.prime_rationalPrimeBelow 𝔭))).mp hndvd
  have hQ_under : Q.under ℤ = Ideal.span {(TauCeti.rationalPrimeBelow 𝔭 : ℤ)} := by
    rw [← TauCeti.under_eq_span_rationalPrimeBelow 𝔭, ← Ideal.under_under (B := 𝓞 K) Q,
      Ideal.LiesOver.over (p := 𝔭.asIdeal) (P := Q)]
  have _ : Q.LiesOver (Ideal.span {(TauCeti.rationalPrimeBelow 𝔭 : ℤ)}) := ⟨hQ_under.symm⟩
  have _ : Algebra.IsUnramifiedAt ℤ Q :=
    TauCeti.RamificationInertia.isUnramifiedAt_of_isUnramifiedIn (S := 𝓞 L) hur_in Q
  exact Algebra.IsUnramifiedAt.of_restrictScalars ℤ Q

/-- Deuring's Frobenius pushforward for degree-1 primes of `L^⟨g⟩`
(`\label{thm:lo-deuring-frobenius-pushforward}`). -/
theorem loDeuring_frobenius_pushforward {K L : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (g : L ≃ₐ[K] L)
    {𝔓 : HeightOneSpectrum (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers g)))}
    (hprime : Nat.Prime (Ideal.absNorm 𝔓.asIdeal))
    (h𝔓 : 𝔓 ∈ NumberField.Chebotarev.frobeniusPrimeSet
      ↥(IntermediateField.fixedField (Subgroup.zpowers g)) L
      (ConjClasses.mk g.toFixedFieldAlgEquiv))
    (hunram : 𝔓.under (𝓞 K) ∉ NumberField.Chebotarev.ramifiedPrimes K L) :
    𝔓.asIdeal.inertiaDeg (𝓞 K) = 1 ∧
      Ideal.absNorm (𝔓.under (𝓞 K)).asIdeal = Ideal.absNorm 𝔓.asIdeal ∧
      Nat.Prime (Ideal.absNorm (𝔓.under (𝓞 K)).asIdeal) ∧
      𝔓.under (𝓞 K) ∈ NumberField.Chebotarev.frobeniusPrimeSet K L (ConjClasses.mk g) := by
  have hdeg1 : 𝔓.asIdeal.inertiaDeg (𝓞 K) = 1 := inertiaDeg_eq_one_of_prime_absNorm hprime
  have hnorm : Ideal.absNorm (𝔓.under (𝓞 K)).asIdeal = Ideal.absNorm 𝔓.asIdeal :=
    (HeightOneSpectrum.absNorm_eq_absNorm_under_of_inertiaDeg_eq_one hdeg1).symm
  exact ⟨hdeg1, hnorm, hnorm.symm ▸ hprime,
    (NumberField.Chebotarev.inertiaDeg_eq_one_iff_under_mem_frobeniusPrimeSet g h𝔓 hunram).mp
      hdeg1⟩

/-- Unconditional Frobenius pushforward when `|d_L| < N(𝔓)`
(`\label{thm:lo-deuring-frobenius-pushforward}`). -/
theorem loDeuring_frobenius_pushforward_of_gt_discr {K L : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (g : L ≃ₐ[K] L)
    {𝔓 : HeightOneSpectrum (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers g)))}
    (hprime : Nat.Prime (Ideal.absNorm 𝔓.asIdeal))
    (hgt : (NumberField.discr L).natAbs < Ideal.absNorm 𝔓.asIdeal)
    (h𝔓 : 𝔓 ∈ NumberField.Chebotarev.frobeniusPrimeSet
      ↥(IntermediateField.fixedField (Subgroup.zpowers g)) L
      (ConjClasses.mk g.toFixedFieldAlgEquiv)) :
    𝔓.asIdeal.inertiaDeg (𝓞 K) = 1 ∧
      Ideal.absNorm (𝔓.under (𝓞 K)).asIdeal = Ideal.absNorm 𝔓.asIdeal ∧
      Nat.Prime (Ideal.absNorm (𝔓.under (𝓞 K)).asIdeal) ∧
      𝔓.under (𝓞 K) ∈ NumberField.Chebotarev.frobeniusPrimeSet K L (ConjClasses.mk g) := by
  have hnorm := HeightOneSpectrum.absNorm_eq_absNorm_under_of_inertiaDeg_eq_one
    (inertiaDeg_eq_one_of_prime_absNorm (K := K) hprime)
  have hunram : 𝔓.under (𝓞 K) ∉ NumberField.Chebotarev.ramifiedPrimes K L := by
    rw [NumberField.Chebotarev.mem_ramifiedPrimes_iff, not_not]
    exact fun Q _ _ ↦ isUnramifiedAt_of_prime_absNorm_gt_discr (hnorm ▸ hprime) (hnorm ▸ hgt) Q
  exact loDeuring_frobenius_pushforward g hprime h𝔓 hunram

/-- Exact Dedekind prime-fiber cardinality `m_G(g) = |Z_G(g)| / |⟨g⟩|` above a degree-1 prime
`𝔭 ∈ frobeniusPrimeSet K L (ConjClasses.mk g)` (`\label{thm:lo-deuring-frobenius-pushforward}`). -/
theorem loDeuring_fixedField_prime_fiber_ncard {K L : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [Fintype (L ≃ₐ[K] L)] (g : L ≃ₐ[K] L) {𝔭 : HeightOneSpectrum (𝓞 K)}
    (h𝔭 : 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet K L (ConjClasses.mk g))
    (hprime : Nat.Prime (Ideal.absNorm 𝔭.asIdeal)) :
    {𝔓 : HeightOneSpectrum (𝓞 ↥(IntermediateField.fixedField (Subgroup.zpowers g))) |
      𝔓.under (𝓞 K) = 𝔭 ∧
        Nat.Prime (Ideal.absNorm 𝔓.asIdeal) ∧
        𝔓 ∈ NumberField.Chebotarev.frobeniusPrimeSet
          ↥(IntermediateField.fixedField (Subgroup.zpowers g)) L
          (ConjClasses.mk g.toFixedFieldAlgEquiv)}.ncard =
      loDeuringFiberMult g := by
  let E := IntermediateField.fixedField (Subgroup.zpowers g)
  have hram := NumberField.Chebotarev.frobeniusPrimeSet_subset_compl_ramifiedPrimes
    (ConjClasses.mk g) h𝔭
  have heq_set :
      {𝔓 : HeightOneSpectrum (𝓞 ↥E) |
        𝔓.under (𝓞 K) = 𝔭 ∧ Nat.Prime (Ideal.absNorm 𝔓.asIdeal) ∧
          𝔓 ∈ NumberField.Chebotarev.frobeniusPrimeSet ↥E L
            (ConjClasses.mk g.toFixedFieldAlgEquiv)} =
      {𝔓 : HeightOneSpectrum (𝓞 ↥E) |
        𝔓.under (𝓞 K) = 𝔭 ∧
          𝔓 ∈ NumberField.Chebotarev.frobeniusPrimeSet ↥E L
            (ConjClasses.mk g.toFixedFieldAlgEquiv)} := by
    ext 𝔓
    refine ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, ?_, h3⟩⟩
    have hdeg1 := (NumberField.Chebotarev.inertiaDeg_eq_one_iff_under_mem_frobeniusPrimeSet g h3
      (h1 ▸ hram)).mpr (h1 ▸ h𝔭)
    rw [HeightOneSpectrum.absNorm_eq_absNorm_under_of_inertiaDeg_eq_one hdeg1, h1]
    exact hprime
  rw [heq_set, ← Nat.card_coe_set_eq]
  change Nat.card {P : HeightOneSpectrum (𝓞 ↥(fixedField (Subgroup.zpowers g))) //
    P.under (𝓞 K) = 𝔭 ∧
      P ∈ NumberField.Chebotarev.frobeniusPrimeSet ↥(fixedField (Subgroup.zpowers g)) L
        (ConjClasses.mk g.toFixedFieldAlgEquiv)} = loDeuringFiberMult g
  rw [NumberField.Chebotarev.fixedField_frobenius_fiber_card (ConjClasses.mk g) g
    ConjClasses.mem_carrier_mk 𝔭 h𝔭]
  rw [ConjClasses.card_div_card_carrier_mul_orderOf_eq_card_centralizer_div_orderOf
    (ConjClasses.mk g) g ConjClasses.mem_carrier_mk Subgroup.index_ne_zero_of_finite]
  unfold loDeuringFiberMult
  rw [Fintype.card_zpowers]

end FixedFieldPushforward

/-! ### 4. Quantitative Weighted Prime Transfer and Exceptional Prime Bounds -/

section WeightedPrimeTransfer

/-- Norm-bounded prime finset `𝒫(F; x)` (`\label{def:lo-deuring-prime-finsets}`). -/
def loDeuringPrimesUpTo (F : Type*) [Field F] [NumberField F] (x : ℝ) :
    Finset (HeightOneSpectrum (𝓞 F)) :=
  (TauCeti.primesDividing F ((Nat.factorial (Nat.floor x) : ℕ) : ℤ)
    (Int.natCast_ne_zero.mpr (Nat.factorial_pos (Nat.floor x)).ne')).filter
    (fun 𝔭 ↦ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ x)

/-- Membership in `loDeuringPrimesUpTo` for all `x : ℝ`
(`\label{def:lo-deuring-prime-finsets}`). -/
@[scoped simp]
theorem loDeuring_mem_primesUpTo {F : Type*} [Field F] [NumberField F] {x : ℝ}
    {𝔭 : HeightOneSpectrum (𝓞 F)} :
    𝔭 ∈ loDeuringPrimesUpTo F x ↔ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ x := by
  unfold loDeuringPrimesUpTo
  rw [Finset.mem_filter, TauCeti.mem_primesDividing]
  refine ⟨fun h ↦ h.2, fun hx ↦ ⟨?_, hx⟩⟩
  have hp_le_N : TauCeti.rationalPrimeBelow 𝔭 ≤ Ideal.absNorm 𝔭.asIdeal := by
    simpa using TauCeti.rationalPrimeBelow_pow_le_absNorm (𝔭 := 𝔭) (n := 1)
      (Ideal.inertiaDeg_pos _ _)
  have hx_nn : 0 ≤ x := by
    have h2 : (2 : ℝ) ≤ (Ideal.absNorm 𝔭.asIdeal : ℝ) := by exact_mod_cast two_le_absNorm_prime 𝔭
    linarith
  have hdvd := Nat.dvd_factorial (TauCeti.prime_rationalPrimeBelow 𝔭).pos
    (hp_le_N.trans ((Nat.le_floor_iff hx_nn).mpr hx))
  exact Int.natCast_dvd_natCast.mpr hdvd

/-- Degree-1 Frobenius prime finset `𝒫₁(L / K, C; x)` (`\label{def:lo-deuring-prime-finsets}`). -/
def loDeuringDegOneFrobFinset (K L : Type*)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (C : ConjClasses (L ≃ₐ[K] L)) (x : ℝ) : Finset (HeightOneSpectrum (𝓞 K)) :=
  (loDeuringPrimesUpTo K x).filter fun 𝔭 ↦
    @decide (Nat.Prime (Ideal.absNorm 𝔭.asIdeal) ∧
      𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet K L C) (Classical.propDecidable _)

/-- Membership in `loDeuringDegOneFrobFinset` (`\label{def:lo-deuring-prime-finsets}`). -/
@[scoped simp]
theorem loDeuring_mem_degOneFrobFinset {K L : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {C : ConjClasses (L ≃ₐ[K] L)} {x : ℝ} {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ loDeuringDegOneFrobFinset K L C x ↔
      (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ x ∧
        Nat.Prime (Ideal.absNorm 𝔭.asIdeal) ∧
        𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet K L C := by
  unfold loDeuringDegOneFrobFinset
  simp [decide_eq_true_eq]

/-- Higher-residue-degree prime finset `𝒫_{≥2}(F; x)` (`\label{def:lo-deuring-prime-finsets}`). -/
def loDeuringHigherDegFinset (F : Type*) [Field F] [NumberField F] (x : ℝ) :
    Finset (HeightOneSpectrum (𝓞 F)) :=
  (loDeuringPrimesUpTo F x).filter (fun 𝔭 ↦ ¬ Nat.Prime (Ideal.absNorm 𝔭.asIdeal))

/-- Membership in `loDeuringHigherDegFinset` (`\label{def:lo-deuring-prime-finsets}`). -/
@[scoped simp]
theorem loDeuring_mem_higherDegFinset {F : Type*} [Field F] [NumberField F] {x : ℝ}
    {𝔭 : HeightOneSpectrum (𝓞 F)} :
    𝔭 ∈ loDeuringHigherDegFinset F x ↔
      (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ x ∧ ¬ Nat.Prime (Ideal.absNorm 𝔭.asIdeal) := by
  unfold loDeuringHigherDegFinset
  simp

/-- Exact unramified weighted Deuring prime-sum transfer
(`\label{thm:lo-deuring-weighted-transfer}`). -/
theorem loDeuring_unramified_weighted_transfer_eq {K L : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [Fintype (L ≃ₐ[K] L)] (g : L ≃ₐ[K] L) (x : ℝ) (w : ℕ → ℝ) :
    let E := IntermediateField.fixedField (Subgroup.zpowers g)
    ∑ 𝔓 ∈ (loDeuringDegOneFrobFinset (↥E) L (ConjClasses.mk g.toFixedFieldAlgEquiv) x).filter
        (fun 𝔓 ↦ @decide (𝔓.under (𝓞 K) ∉ NumberField.Chebotarev.ramifiedPrimes K L)
          (Classical.propDecidable _)),
      w (Ideal.absNorm 𝔓.asIdeal) =
    (loDeuringFiberMult g : ℝ) *
      ∑ 𝔭 ∈ loDeuringDegOneFrobFinset K L (ConjClasses.mk g) x,
        w (Ideal.absNorm 𝔭.asIdeal) := by
  classical
  intro E
  set S_E := (loDeuringDegOneFrobFinset (↥E) L (ConjClasses.mk g.toFixedFieldAlgEquiv) x).filter
    (fun 𝔓 ↦ @decide (𝔓.under (𝓞 K) ∉ NumberField.Chebotarev.ramifiedPrimes K L)
      (Classical.propDecidable _))
  set S_K := loDeuringDegOneFrobFinset K L (ConjClasses.mk g) x
  have hmaps : ∀ 𝔓 ∈ S_E, 𝔓.under (𝓞 K) ∈ S_K := fun 𝔓 h𝔓 ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h𝔓
    have hunram : 𝔓.under (𝓞 K) ∉ NumberField.Chebotarev.ramifiedPrimes K L := by
      simpa [decide_eq_true_eq] using h2
    obtain ⟨hx, hprime, hfrob⟩ := loDeuring_mem_degOneFrobFinset.mp h1
    obtain ⟨_, hnorm, hp_prime, hp_frob⟩ := loDeuring_frobenius_pushforward g hprime hfrob hunram
    exact loDeuring_mem_degOneFrobFinset.mpr ⟨hnorm.symm ▸ hx, hp_prime, hp_frob⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun 𝔭 h𝔭 ↦ ?_
  obtain ⟨hx_p, hp_prime, hp_frob⟩ := loDeuring_mem_degOneFrobFinset.mp h𝔭
  have hp_unram := NumberField.Chebotarev.frobeniusPrimeSet_subset_compl_ramifiedPrimes
    (ConjClasses.mk g) hp_frob
  have hnorm_fib : ∀ 𝔓 ∈ S_E.filter (fun 𝔓 ↦ 𝔓.under (𝓞 K) = 𝔭),
      w (Ideal.absNorm 𝔓.asIdeal) = w (Ideal.absNorm 𝔭.asIdeal) := fun 𝔓 h𝔓 ↦ by
    obtain ⟨h𝔓_SE, h𝔓_under⟩ := Finset.mem_filter.mp h𝔓
    have hP_prime := (loDeuring_mem_degOneFrobFinset.mp (Finset.mem_filter.mp h𝔓_SE).1).2.1
    rw [HeightOneSpectrum.absNorm_eq_absNorm_under_of_inertiaDeg_eq_one
      (inertiaDeg_eq_one_of_prime_absNorm (K := K) hP_prime), h𝔓_under]
  rw [Finset.sum_congr rfl hnorm_fib, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard_eq : (S_E.filter (fun 𝔓 ↦ 𝔓.under (𝓞 K) = 𝔭)).card = loDeuringFiberMult g := by
    rw [← Set.ncard_coe_finset, ← loDeuring_fixedField_prime_fiber_ncard g hp_frob hp_prime]
    congr 1
    ext 𝔓
    simp only [Finset.mem_coe, Finset.mem_filter, S_E, loDeuring_mem_degOneFrobFinset,
      decide_eq_true_eq]
    refine ⟨fun ⟨⟨⟨_, hp1, hp2⟩, _⟩, hu⟩ ↦ ⟨hu, hp1, hp2⟩, fun ⟨hu, hp1, hp2⟩ ↦ ?_⟩
    have hunram' : 𝔓.under (𝓞 K) ∉ NumberField.Chebotarev.ramifiedPrimes K L := hu ▸ hp_unram
    obtain ⟨_, hnorm, _, _⟩ := loDeuring_frobenius_pushforward g hp1 hp2 hunram'
    exact ⟨⟨⟨by rwa [← hnorm, hu], hp1, hp2⟩, hunram'⟩, hu⟩
  exact_mod_cast hcard_eq

/-- Zero-defect weighted Deuring transfer when `w` vanishes up to `|d_L|`
(`\label{thm:lo-deuring-weighted-transfer}`). -/
theorem loDeuring_weighted_transfer_eq_of_support_gt_discr {K L : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [Fintype (L ≃ₐ[K] L)] (g : L ≃ₐ[K] L) (x : ℝ) (w : ℕ → ℝ)
    (hsupp : ∀ n : ℕ, n ≤ (NumberField.discr L).natAbs → w n = 0) :
    let E := IntermediateField.fixedField (Subgroup.zpowers g)
    ∑ 𝔓 ∈ loDeuringDegOneFrobFinset (↥E) L (ConjClasses.mk g.toFixedFieldAlgEquiv) x,
      w (Ideal.absNorm 𝔓.asIdeal) =
    (loDeuringFiberMult g : ℝ) *
      ∑ 𝔭 ∈ loDeuringDegOneFrobFinset K L (ConjClasses.mk g) x,
        w (Ideal.absNorm 𝔭.asIdeal) := by
  intro E
  rw [← loDeuring_unramified_weighted_transfer_eq g x w]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun 𝔓 h𝔓 hnot ↦ ?_
  by_cases hle : Ideal.absNorm 𝔓.asIdeal ≤ (NumberField.discr L).natAbs
  · exact hsupp _ hle
  · obtain ⟨_, hprime, hfrob⟩ := loDeuring_mem_degOneFrobFinset.mp h𝔓
    obtain ⟨_, _, _, hp_frob⟩ :=
      loDeuring_frobenius_pushforward_of_gt_discr g hprime (not_le.mp hle) hfrob
    have hunram := NumberField.Chebotarev.frobeniusPrimeSet_subset_compl_ramifiedPrimes
      (ConjClasses.mk g) hp_frob
    exact False.elim (hnot (Finset.mem_filter.mpr ⟨h𝔓, by simpa [decide_eq_true_eq] using hunram⟩))

/-- Lower non-negative weighted Deuring transfer bound
(`\label{thm:lo-deuring-weighted-transfer}`). -/
theorem loDeuring_weighted_transfer_lower_le {K L : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [Fintype (L ≃ₐ[K] L)] (g : L ≃ₐ[K] L) (x : ℝ) {w : ℕ → ℝ} (hw : ∀ n : ℕ, 0 ≤ w n) :
    let E := IntermediateField.fixedField (Subgroup.zpowers g)
    (loDeuringFiberMult g : ℝ) *
        ∑ 𝔭 ∈ loDeuringDegOneFrobFinset K L (ConjClasses.mk g) x,
          w (Ideal.absNorm 𝔭.asIdeal) ≤
      ∑ 𝔓 ∈ loDeuringDegOneFrobFinset (↥E) L (ConjClasses.mk g.toFixedFieldAlgEquiv) x,
        w (Ideal.absNorm 𝔓.asIdeal) := by
  intro E
  rw [← loDeuring_unramified_weighted_transfer_eq g x w]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ hw _

/-- Exact decomposition separating unramified transfer and ramified-contraction defect
(`\label{thm:lo-deuring-weighted-transfer}`). -/
theorem loDeuring_weighted_transfer_upper_le {K L : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [Fintype (L ≃ₐ[K] L)] (g : L ≃ₐ[K] L) (x : ℝ) (w : ℕ → ℝ) :
    let E := IntermediateField.fixedField (Subgroup.zpowers g)
    ∑ 𝔓 ∈ loDeuringDegOneFrobFinset (↥E) L (ConjClasses.mk g.toFixedFieldAlgEquiv) x,
      w (Ideal.absNorm 𝔓.asIdeal) =
    (loDeuringFiberMult g : ℝ) *
      (∑ 𝔭 ∈ loDeuringDegOneFrobFinset K L (ConjClasses.mk g) x,
        w (Ideal.absNorm 𝔭.asIdeal)) +
    ∑ 𝔓 ∈ (loDeuringDegOneFrobFinset (↥E) L (ConjClasses.mk g.toFixedFieldAlgEquiv) x).filter
        (fun 𝔓 ↦ @decide (𝔓.under (𝓞 K) ∈ NumberField.Chebotarev.ramifiedPrimes K L)
          (Classical.propDecidable _)),
      w (Ideal.absNorm 𝔓.asIdeal) := by
  intro E
  set S := loDeuringDegOneFrobFinset (↥E) L (ConjClasses.mk g.toFixedFieldAlgEquiv) x
  let p : HeightOneSpectrum (𝓞 ↥E) → Bool := fun 𝔓 ↦
    @decide (𝔓.under (𝓞 K) ∉ NumberField.Chebotarev.ramifiedPrimes K L)
      (Classical.propDecidable _)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun 𝔓 ↦ p 𝔓 = true)
    (fun 𝔓 ↦ w (Ideal.absNorm 𝔓.asIdeal)), loDeuring_unramified_weighted_transfer_eq g x w]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext 𝔓
  simp [p, decide_eq_true_eq]

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra in
/-- Product of norms of ramified primes divides `|d_L|`
(`\label{thm:lo-deuring-ramified-higher-deg-bounds}`). -/
theorem loDeuring_prod_absNorm_ramifiedPrimes_dvd_discr {K L : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] :
    (∏ 𝔭 ∈ NumberField.Chebotarev.ramifiedPrimes K L, Ideal.absNorm 𝔭.asIdeal) ∣
      (NumberField.discr L).natAbs := by
  have hdvd_each : ∀ 𝔭 ∈ NumberField.Chebotarev.ramifiedPrimes K L,
      𝔭.asIdeal ∣ TauCeti.relDiscr (𝓞 K) (𝓞 L) := fun 𝔭 h𝔭 ↦ by
    rw [NumberField.Chebotarev.mem_ramifiedPrimes_iff] at h𝔭
    push Not at h𝔭
    obtain ⟨Q, hQp, hQlo, hQnu⟩ := h𝔭
    have hQ_diff : Q ∣ differentIdeal (𝓞 K) (𝓞 L) :=
      dvd_differentIdeal_iff.mpr (show (⟨Q, hQp⟩ : PrimeSpectrum (𝓞 L)) ∈
        (Algebra.unramifiedLocus (𝓞 K) (𝓞 L))ᶜ from hQnu)
    have hp_dvd : 𝔭.asIdeal ∣ Ideal.relNorm (𝓞 K) Q :=
      Ideal.dvd_iff_le.mpr (hQlo.over ▸ Ideal.relNorm_le_comap (R := 𝓞 K) Q)
    rw [TauCeti.relDiscr_def]
    exact hp_dvd.trans (map_dvd (Ideal.relNorm (𝓞 K)) hQ_diff)
  have hcop : ∀ 𝔭₁ ∈ NumberField.Chebotarev.ramifiedPrimes K L,
      ∀ 𝔭₂ ∈ NumberField.Chebotarev.ramifiedPrimes K L, 𝔭₁ ≠ 𝔭₂ →
      IsCoprime 𝔭₁.asIdeal 𝔭₂.asIdeal := fun 𝔭₁ _ 𝔭₂ _ hne ↦ by
    refine Ideal.isCoprime_iff_sup_eq.mpr ?_
    refine (Ideal.isMaximal_def.mp 𝔭₁.isMaximal).2 (𝔭₁.asIdeal ⊔ 𝔭₂.asIdeal) ?_
    refine lt_of_le_of_ne le_sup_left fun heq ↦ hne (HeightOneSpectrum.ext ?_)
    have hle2 : 𝔭₂.asIdeal ≤ 𝔭₁.asIdeal := le_sup_right.trans heq.symm.le
    by_contra hne_id
    exact 𝔭₁.isPrime.ne_top
      ((Ideal.isMaximal_def.mp 𝔭₂.isMaximal).2 𝔭₁.asIdeal (lt_of_le_of_ne hle2 (Ne.symm hne_id)))
  have hprod_norm : (∏ 𝔭 ∈ NumberField.Chebotarev.ramifiedPrimes K L, Ideal.absNorm 𝔭.asIdeal) ∣
      Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 L)) := by
    rw [← map_prod]
    exact map_dvd Ideal.absNorm (Finset.prod_dvd_of_coprime hcop hdvd_each)
  exact hprod_norm.trans ⟨(NumberField.discr K).natAbs ^ Module.finrank K L,
    (loDeuring_natAbs_discr_tower (F := K) (L := L)).trans (Nat.mul_comm _ _)⟩

/-- Sharp bound `∑_{𝔭 ram} log N(𝔭) ≤ log |d_L|`
(`\label{thm:lo-deuring-ramified-higher-deg-bounds}`). -/
theorem loDeuring_sum_log_ramifiedPrimes_le {K L : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] :
    ∑ 𝔭 ∈ NumberField.Chebotarev.ramifiedPrimes K L,
      Real.log (Ideal.absNorm 𝔭.asIdeal) ≤
    Real.log ((NumberField.discr L).natAbs : ℝ) := by
  have hL_pos : 0 < (NumberField.discr L).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)
  have hprod_le := Nat.le_of_dvd hL_pos (loDeuring_prod_absNorm_ramifiedPrimes_dvd_discr (K := K))
  have hpos_each : ∀ 𝔭 ∈ NumberField.Chebotarev.ramifiedPrimes K L,
      (Ideal.absNorm 𝔭.asIdeal : ℝ) ≠ 0 := fun 𝔭 _ ↦ by
    have h2 := two_le_absNorm_prime 𝔭
    exact Nat.cast_ne_zero.mpr (by omega)
  have hprod_pos : (0 : ℝ) <
      ∏ 𝔭 ∈ NumberField.Chebotarev.ramifiedPrimes K L, (Ideal.absNorm 𝔭.asIdeal : ℝ) :=
    Finset.prod_pos fun 𝔭 h𝔭 ↦ lt_of_le_of_ne (Nat.cast_nonneg _) (hpos_each 𝔭 h𝔭).symm
  rw [← Real.log_prod hpos_each]
  refine Real.log_le_log hprod_pos ?_
  rw [← Nat.cast_prod]
  exact_mod_cast hprod_le

/-- Companion `2 * log |d_L|` bound on `∑_{𝔭 ram} log N(𝔭)`
(`\label{thm:lo-deuring-ramified-higher-deg-bounds}`). -/
theorem loDeuring_sum_log_ramifiedPrimes_le_two_mul {K L : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] :
    ∑ 𝔭 ∈ NumberField.Chebotarev.ramifiedPrimes K L,
      Real.log (Ideal.absNorm 𝔭.asIdeal) ≤
    2 * Real.log ((NumberField.discr L).natAbs : ℝ) := by
  have h1 := loDeuring_sum_log_ramifiedPrimes_le (K := K) (L := L)
  have hnn : 0 ≤ Real.log ((NumberField.discr L).natAbs : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)))
  linarith

/-- Cardinality bound `|ramifiedPrimes K L| ≤ 2 * log |d_L|`
(`\label{thm:lo-deuring-ramified-higher-deg-bounds}`). -/
theorem loDeuring_card_ramifiedPrimes_le {K L : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] :
    ((NumberField.Chebotarev.ramifiedPrimes K L).card : ℝ) ≤
      2 * Real.log ((NumberField.discr L).natAbs : ℝ) := by
  have hsum := loDeuring_sum_log_ramifiedPrimes_le (K := K) (L := L)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hexp_neg : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
      rw [Real.exp_neg] at h
      linarith
    have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
      calc
        (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ)
            ≤ (Real.exp (1 / 2 : ℝ))⁻¹ * Real.exp (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hexp_neg hpos.le
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    rw [← Real.log_exp (1 / 2 : ℝ)]
    exact Real.log_le_log hpos (by linarith)
  have hterm : ∀ 𝔭 ∈ NumberField.Chebotarev.ramifiedPrimes K L,
      (1 / 2 : ℝ) ≤ Real.log (Ideal.absNorm 𝔭.asIdeal) := fun 𝔭 _ ↦
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast two_le_absNorm_prime 𝔭))
  have hcard_half : ((NumberField.Chebotarev.ramifiedPrimes K L).card : ℝ) * (1 / 2 : ℝ) ≤
      ∑ 𝔭 ∈ NumberField.Chebotarev.ramifiedPrimes K L, Real.log (Ideal.absNorm 𝔭.asIdeal) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hterm
  linarith

/-- Log-weighted Deuring transfer error bound in `[0, [E : K] * log |d_L|]`
(`\label{thm:lo-deuring-ramified-higher-deg-bounds}`). -/
theorem loDeuring_log_transfer_error_le {K L : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [Fintype (L ≃ₐ[K] L)] (g : L ≃ₐ[K] L) (x : ℝ) :
    let E := IntermediateField.fixedField (Subgroup.zpowers g)
    let diff : ℝ :=
      (∑ 𝔓 ∈ loDeuringDegOneFrobFinset (↥E) L (ConjClasses.mk g.toFixedFieldAlgEquiv) x,
        Real.log (Ideal.absNorm 𝔓.asIdeal)) -
      (loDeuringFiberMult g : ℝ) *
        (∑ 𝔭 ∈ loDeuringDegOneFrobFinset K L (ConjClasses.mk g) x,
          Real.log (Ideal.absNorm 𝔭.asIdeal))
    0 ≤ diff ∧ diff ≤ (Module.finrank K ↥E : ℝ) * Real.log ((NumberField.discr L).natAbs : ℝ) := by
  classical
  intro E diff
  have hw_decomp := loDeuring_weighted_transfer_upper_le g x (fun n ↦ Real.log (n : ℝ))
  set R_E := (loDeuringDegOneFrobFinset (↥E) L (ConjClasses.mk g.toFixedFieldAlgEquiv) x).filter
    (fun 𝔓 ↦ @decide (𝔓.under (𝓞 K) ∈ NumberField.Chebotarev.ramifiedPrimes K L)
      (Classical.propDecidable _))
  have hdiff_eq : diff = ∑ 𝔓 ∈ R_E, Real.log (Ideal.absNorm 𝔓.asIdeal) := by
    dsimp only [diff] at hw_decomp ⊢
    linarith
  rw [hdiff_eq]
  have hnonneg : ∀ 𝔓 ∈ R_E, 0 ≤ Real.log (Ideal.absNorm 𝔓.asIdeal) := fun 𝔓 _ ↦ by
    have h2 := two_le_absNorm_prime 𝔓
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ Ideal.absNorm 𝔓.asIdeal by omega))
  refine ⟨Finset.sum_nonneg hnonneg, ?_⟩
  have hmaps : ∀ 𝔓 ∈ R_E, 𝔓.under (𝓞 K) ∈ NumberField.Chebotarev.ramifiedPrimes K L :=
    fun 𝔓 h𝔓 ↦ by simpa [R_E, decide_eq_true_eq] using (Finset.mem_filter.mp h𝔓).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib_le : ∀ 𝔭 ∈ NumberField.Chebotarev.ramifiedPrimes K L,
      ∑ 𝔓 ∈ R_E.filter (fun 𝔓 ↦ 𝔓.under (𝓞 K) = 𝔭), Real.log (Ideal.absNorm 𝔓.asIdeal) ≤
        (Module.finrank K ↥E : ℝ) * Real.log (Ideal.absNorm 𝔭.asIdeal) := fun 𝔭 _ ↦ by
    have hnorm_eq : ∀ 𝔓 ∈ R_E.filter (fun 𝔓 ↦ 𝔓.under (𝓞 K) = 𝔭),
        Real.log (Ideal.absNorm 𝔓.asIdeal) = Real.log (Ideal.absNorm 𝔭.asIdeal) := fun 𝔓 h𝔓 ↦ by
      obtain ⟨h𝔓_RE, hunder⟩ := Finset.mem_filter.mp h𝔓
      have hprime := (loDeuring_mem_degOneFrobFinset.mp (Finset.mem_filter.mp h𝔓_RE).1).2.1
      rw [HeightOneSpectrum.absNorm_eq_absNorm_under_of_inertiaDeg_eq_one
        (inertiaDeg_eq_one_of_prime_absNorm (K := K) hprime), hunder]
    rw [Finset.sum_congr rfl hnorm_eq, Finset.sum_const, nsmul_eq_mul]
    have h2 := two_le_absNorm_prime 𝔭
    have hlog_nn : 0 ≤ Real.log (Ideal.absNorm 𝔭.asIdeal) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ Ideal.absNorm 𝔭.asIdeal by omega))
    refine mul_le_mul_of_nonneg_right ?_ hlog_nn
    have henc : ((R_E.filter (fun 𝔓 ↦ 𝔓.under (𝓞 K) = 𝔭) :
        Set (HeightOneSpectrum (𝓞 ↥E)))).encard ≤ (Module.finrank K ↥E : ℕ∞) :=
      (Set.encard_le_encard fun _ h ↦ (Finset.mem_filter.mp h).2).trans
        (HeightOneSpectrum.encard_setOf_under_eq_le_finrank 𝔭)
    rw [Set.encard_coe_eq_coe_finsetCard, ENat.natCast_le_natCast] at henc
    exact_mod_cast henc
  calc
    ∑ 𝔭 ∈ NumberField.Chebotarev.ramifiedPrimes K L,
        ∑ 𝔓 ∈ R_E.filter (fun 𝔓 ↦ 𝔓.under (𝓞 K) = 𝔭), Real.log (Ideal.absNorm 𝔓.asIdeal)
        ≤ (Module.finrank K ↥E : ℝ) *
            ∑ 𝔭 ∈ NumberField.Chebotarev.ramifiedPrimes K L,
              Real.log (Ideal.absNorm 𝔭.asIdeal) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum hfib_le
    _ ≤ (Module.finrank K ↥E : ℝ) * Real.log ((NumberField.discr L).natAbs : ℝ) :=
          mul_le_mul_of_nonneg_left (loDeuring_sum_log_ramifiedPrimes_le (K := K) (L := L))
            (Nat.cast_nonneg _)

/-- Higher-degree prime count `|𝒫_{≥2}(K; x)| ≤ [K : ℚ] * √x`
(`\label{thm:lo-deuring-ramified-higher-deg-bounds}`). -/
theorem loDeuring_card_higherDegFinset_le (K : Type*) [Field K] [NumberField K] (x : ℝ) :
    ((loDeuringHigherDegFinset K x).card : ℝ) ≤ (Module.finrank ℚ K : ℝ) * Real.sqrt x := by
  rcases Finset.eq_empty_or_nonempty (loDeuringHigherDegFinset K x) with hemp | _
  · rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hmaps : ∀ 𝔭 ∈ loDeuringHigherDegFinset K x,
        TauCeti.rationalPrimeBelow 𝔭 ∈ Finset.Icc 2 (Nat.floor (Real.sqrt x)) := fun 𝔭 h𝔭 ↦ by
      obtain ⟨hx_le, hnot_p⟩ := loDeuring_mem_higherDegFinset.mp h𝔭
      have hdeg2 : 2 ≤ Ideal.inertiaDeg 𝔭.asIdeal ℤ :=
        TauCeti.mem_higherDegreePrimes.mp
          (TauCeti.mem_higherDegreePrimes_iff_not_prime_absNorm.mpr hnot_p)
      have hp2_le := TauCeti.rationalPrimeBelow_pow_le_absNorm hdeg2
      have hp2_x : ((TauCeti.rationalPrimeBelow 𝔭 : ℝ) ^ 2) ≤ x := by
        have hcast : ((TauCeti.rationalPrimeBelow 𝔭 : ℝ) ^ 2) ≤
            (Ideal.absNorm 𝔭.asIdeal : ℝ) := by exact_mod_cast hp2_le
        exact hcast.trans hx_le
      have hp_sqrt : (TauCeti.rationalPrimeBelow 𝔭 : ℝ) ≤ Real.sqrt x := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg (TauCeti.rationalPrimeBelow 𝔭))]
        exact Real.sqrt_le_sqrt hp2_x
      exact Finset.mem_Icc.mpr ⟨(TauCeti.prime_rationalPrimeBelow 𝔭).two_le,
        (Nat.le_floor_iff (Real.sqrt_nonneg x)).mpr hp_sqrt⟩
    have hle_nat : (loDeuringHigherDegFinset K x).card ≤
        (Finset.Icc 2 (Nat.floor (Real.sqrt x))).card * Module.finrank ℚ K := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun m _ ↦
        TauCeti.card_filter_rationalPrimeBelow_le_finrank (loDeuringHigherDegFinset K x) m
    have hIcc : (Finset.Icc 2 (Nat.floor (Real.sqrt x))).card ≤ Nat.floor (Real.sqrt x) := by
      rw [Nat.card_Icc]
      omega
    calc
      ((loDeuringHigherDegFinset K x).card : ℝ)
          ≤ ((Finset.Icc 2 (Nat.floor (Real.sqrt x))).card : ℝ) * (Module.finrank ℚ K : ℝ) := by
            exact_mod_cast hle_nat
      _ ≤ (Nat.floor (Real.sqrt x) : ℝ) * (Module.finrank ℚ K : ℝ) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hIcc) (Nat.cast_nonneg _)
      _ ≤ Real.sqrt x * (Module.finrank ℚ K : ℝ) :=
            mul_le_mul_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg x)) (Nat.cast_nonneg _)
      _ = (Module.finrank ℚ K : ℝ) * Real.sqrt x := mul_comm _ _

/-- Higher-degree prime log-sum `∑_{𝔭 ∈ 𝒫_{≥2}(K; x)} log N(𝔭) ≤ [K : ℚ] * √x * log x`
for `1 ≤ x` (`\label{thm:lo-deuring-ramified-higher-deg-bounds}`). -/
theorem loDeuring_sum_log_higherDegFinset_le (K : Type*) [Field K] [NumberField K] {x : ℝ}
    (hx : 1 ≤ x) :
    ∑ 𝔭 ∈ loDeuringHigherDegFinset K x, Real.log (Ideal.absNorm 𝔭.asIdeal) ≤
      (Module.finrank ℚ K : ℝ) * Real.sqrt x * Real.log x := by
  have hterm : ∀ 𝔭 ∈ loDeuringHigherDegFinset K x,
      Real.log (Ideal.absNorm 𝔭.asIdeal) ≤ Real.log x := fun 𝔭 h𝔭 ↦ by
    have h2 := two_le_absNorm_prime 𝔭
    exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (loDeuring_mem_higherDegFinset.mp h𝔭).1
  calc
    ∑ 𝔭 ∈ loDeuringHigherDegFinset K x, Real.log (Ideal.absNorm 𝔭.asIdeal)
        ≤ ((loDeuringHigherDegFinset K x).card : ℝ) * Real.log x := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum hterm
    _ ≤ ((Module.finrank ℚ K : ℝ) * Real.sqrt x) * Real.log x :=
          mul_le_mul_of_nonneg_right (loDeuring_card_higherDegFinset_le K x) (Real.log_nonneg hx)
    _ = (Module.finrank ℚ K : ℝ) * Real.sqrt x * Real.log x := by ring

end WeightedPrimeTransfer

/-! ### 5. Concrete Non-Abelian, Klein-Four, and Number-Field Witnesses & Sharpness -/

section ConcreteWitnessesAndSharpness

/-- Transposition `(0 1)` in `S₃ = Equiv.Perm (Fin 3)` (`\label{prop:lo-deuring-s3-witness}`). -/
def loDeuringS3Swap : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- Three-cycle `(0 1) * (1 2)` in `S₃ = Equiv.Perm (Fin 3)`
(`\label{prop:lo-deuring-s3-witness}`). -/
def loDeuringS3Cycle : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- Nontrivial order-2 element `(1, 0)` of `V₄ = Multiplicative (ZMod 2 × ZMod 2)`
(`\label{prop:lo-deuring-sharpness-counterexamples}`). -/
def loDeuringKleinGen : Multiplicative (ZMod 2 × ZMod 2) :=
  Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))

private theorem card_perm_fin3 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide

private theorem orderOf_s3Swap : orderOf loDeuringS3Swap = 2 :=
  orderOf_eq_prime (by decide : loDeuringS3Swap ^ 2 = 1) (by decide : loDeuringS3Swap ≠ 1)

private theorem orderOf_s3Cycle : orderOf loDeuringS3Cycle = 3 :=
  orderOf_eq_prime (by decide : loDeuringS3Cycle ^ 3 = 1) (by decide : loDeuringS3Cycle ≠ 1)

private theorem ncard_conjClass_perm3 (g : Equiv.Perm (Fin 3)) :
    (ConjClasses.mk g).carrier.ncard =
      ({x ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))) |
        ∃ c : Equiv.Perm (Fin 3), c * x * c⁻¹ = g}).card := by
  rw [ConjClasses.ncard_carrier_mk_eq_card_filter]
  congr 1
  ext x
  simp [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]

private theorem s3_invariants_of_ncard_orderOf {g : Equiv.Perm (Fin 3)} {c h z m : ℕ} {d : ℝ}
    (hc : (ConjClasses.mk g).carrier.ncard = c) (hz : Fintype.card (Subgroup.zpowers g) = h)
    (hcz : c * z = 6) (hdiv : z / h = m) (hd : (1 : ℝ) / (z : ℝ) = d) :
    (ConjClasses.mk g).carrier.ncard = c ∧
      Fintype.card (Subgroup.zpowers g) = h ∧
      Nat.card (Subgroup.centralizer {g}) = z ∧
      loDeuringFiberMult g = m ∧
      (loDeuringCosetFiber g g).ncard = m ∧
      ((ConjClasses.mk g).carrier.toFinset.card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) = d := by
  have hmul := loDeuring_conjClass_ncard_mul_centralizer g
  rw [hc, card_perm_fin3, ← hcz] at hmul
  have hc_pos : 0 < c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    rw [hc0, zero_mul] at hcz
    omega
  have hZ : Nat.card (Subgroup.centralizer {g}) = z := Nat.eq_of_mul_eq_mul_left hc_pos hmul
  have hm : loDeuringFiberMult g = m := by
    unfold loDeuringFiberMult
    rw [hZ, hz, hdiv]
  have hf : (loDeuringCosetFiber g g).ncard = m := by
    rw [loDeuring_cosetFiber_ncard_eq ConjClasses.mem_carrier_mk, hm]
  refine ⟨hc, hz, hZ, hm, hf, ?_⟩
  rw [loDeuring_conjClass_density_eq, hZ, hd]

/-- Concrete `S₃` transposition witness (`\label{prop:lo-deuring-s3-witness}`). -/
theorem loDeuring_s3Swap_invariants :
    (ConjClasses.mk loDeuringS3Swap).carrier.ncard = 3 ∧
      Fintype.card (Subgroup.zpowers loDeuringS3Swap) = 2 ∧
      Nat.card (Subgroup.centralizer {loDeuringS3Swap}) = 2 ∧
      loDeuringFiberMult loDeuringS3Swap = 1 ∧
      (loDeuringCosetFiber loDeuringS3Swap loDeuringS3Swap).ncard = 1 ∧
      ((ConjClasses.mk loDeuringS3Swap).carrier.toFinset.card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) = 1 / 2 :=
  s3_invariants_of_ncard_orderOf (by
    rw [ncard_conjClass_perm3]
    decide) (by rw [Fintype.card_zpowers, orderOf_s3Swap]) rfl rfl (by norm_num)

/-- Concrete `S₃` 3-cycle witness (`\label{prop:lo-deuring-s3-witness}`). -/
theorem loDeuring_s3Cycle_invariants :
    (ConjClasses.mk loDeuringS3Cycle).carrier.ncard = 2 ∧
      Fintype.card (Subgroup.zpowers loDeuringS3Cycle) = 3 ∧
      Nat.card (Subgroup.centralizer {loDeuringS3Cycle}) = 3 ∧
      loDeuringFiberMult loDeuringS3Cycle = 1 ∧
      (loDeuringCosetFiber loDeuringS3Cycle loDeuringS3Cycle).ncard = 1 ∧
      ((ConjClasses.mk loDeuringS3Cycle).carrier.toFinset.card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) = 1 / 3 :=
  s3_invariants_of_ncard_orderOf (by
    rw [ncard_conjClass_perm3]
    decide) (by rw [Fintype.card_zpowers, orderOf_s3Cycle]) rfl rfl (by norm_num)

/-- Concrete `S₃` identity witness (`\label{prop:lo-deuring-s3-witness}`). -/
theorem loDeuring_s3One_invariants :
    (ConjClasses.mk (1 : Equiv.Perm (Fin 3))).carrier.ncard = 1 ∧
      Fintype.card (Subgroup.zpowers (1 : Equiv.Perm (Fin 3))) = 1 ∧
      Nat.card (Subgroup.centralizer {(1 : Equiv.Perm (Fin 3))}) = 6 ∧
      loDeuringFiberMult (1 : Equiv.Perm (Fin 3)) = 6 ∧
      (loDeuringCosetFiber (1 : Equiv.Perm (Fin 3)) 1).ncard = 6 ∧
      ((ConjClasses.mk (1 : Equiv.Perm (Fin 3))).carrier.toFinset.card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) = 1 / 6 :=
  s3_invariants_of_ncard_orderOf (ConjClasses.ncard_carrier_mk_of_mem_center (Submonoid.one_mem _))
    (by rw [Fintype.card_zpowers, orderOf_one]) rfl rfl (by norm_num)

/-- Class-density partition `1 / 2 + 1 / 3 + 1 / 6 = 1` on `S₃`
(`\label{prop:lo-deuring-s3-witness}`). -/
theorem loDeuring_s3_density_partition :
    ConjClasses.mk loDeuringS3Swap ≠ ConjClasses.mk loDeuringS3Cycle ∧
      ConjClasses.mk loDeuringS3Swap ≠ ConjClasses.mk (1 : Equiv.Perm (Fin 3)) ∧
      ConjClasses.mk loDeuringS3Cycle ≠ ConjClasses.mk (1 : Equiv.Perm (Fin 3)) ∧
      ((ConjClasses.mk loDeuringS3Swap).carrier.toFinset.card : ℝ) /
          (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) +
        ((ConjClasses.mk loDeuringS3Cycle).carrier.toFinset.card : ℝ) /
          (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) +
        ((ConjClasses.mk (1 : Equiv.Perm (Fin 3))).carrier.toFinset.card : ℝ) /
          (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) = 1 := by
  have hne12 : ConjClasses.mk loDeuringS3Swap ≠ ConjClasses.mk loDeuringS3Cycle := by
    refine ConjClasses.mk_ne_mk_of_orderOf_ne ?_
    rw [orderOf_s3Swap, orderOf_s3Cycle]
    decide
  have hne10 : ConjClasses.mk loDeuringS3Swap ≠ ConjClasses.mk (1 : Equiv.Perm (Fin 3)) := by
    refine ConjClasses.mk_ne_mk_of_orderOf_ne ?_
    rw [orderOf_s3Swap, orderOf_one]
    decide
  have hne20 : ConjClasses.mk loDeuringS3Cycle ≠ ConjClasses.mk (1 : Equiv.Perm (Fin 3)) := by
    refine ConjClasses.mk_ne_mk_of_orderOf_ne ?_
    rw [orderOf_s3Cycle, orderOf_one]
    decide
  rw [loDeuring_s3Swap_invariants.2.2.2.2.2, loDeuring_s3Cycle_invariants.2.2.2.2.2,
    loDeuring_s3One_invariants.2.2.2.2.2]
  exact ⟨hne12, hne10, hne20, by norm_num⟩

/-- Factor-`6` sharpness at `1 ∈ S₃` (`\label{prop:lo-deuring-sharpness-counterexamples}`). -/
theorem loDeuring_sharpness_s3_one :
    loDeuringFiberMult (1 : Equiv.Perm (Fin 3)) ≠ 1 ∧
      (1 / (Fintype.card (Subgroup.zpowers (1 : Equiv.Perm (Fin 3))) : ℝ)) =
        6 * (((ConjClasses.mk (1 : Equiv.Perm (Fin 3))).carrier.toFinset.card : ℝ) /
          (Fintype.card (Equiv.Perm (Fin 3)) : ℝ)) := by
  obtain ⟨_, hz, _, hm, _, hd⟩ := loDeuring_s3One_invariants
  rw [hm, hz, hd]
  exact ⟨by decide, by norm_num⟩

/-- Factor-`2` sharpness at nontrivial `g ∈ V₄` and `loDeuringSubsetCharWeight` witness
(`\label{prop:lo-deuring-sharpness-counterexamples}`). -/
theorem loDeuring_sharpness_klein_nonunit :
    loDeuringKleinGen ≠ 1 ∧
      Fintype.card (Subgroup.zpowers loDeuringKleinGen) = 2 ∧
      loDeuringFiberMult loDeuringKleinGen = 2 ∧
      (loDeuringCosetFiber loDeuringKleinGen loDeuringKleinGen).ncard = 2 ∧
      (1 / (Fintype.card (Subgroup.zpowers loDeuringKleinGen) : ℝ)) =
        2 * (((ConjClasses.mk loDeuringKleinGen).carrier.toFinset.card : ℝ) /
          (Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) : ℝ)) ∧
      loDeuringSubsetCharWeight
        (Finset.univ : Finset (Multiplicative (ZMod 2 × ZMod 2))) 1 = 4 := by
  have hne : loDeuringKleinGen ≠ 1 := by decide
  have hord : orderOf loDeuringKleinGen = 2 := by
    refine orderOf_eq_prime ?_ hne
    change Multiplicative.ofAdd ((1 : ZMod 2) + 1, (0 : ZMod 2) + 0) = 1
    decide
  have hz : Fintype.card (Subgroup.zpowers loDeuringKleinGen) = 2 := by
    rw [Fintype.card_zpowers, hord]
  have hcardV : Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by decide
  have hcent_top : Subgroup.centralizer {loDeuringKleinGen} = ⊤ := by
    ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ Subgroup.mem_centralizer_singleton_iff.mpr (mul_comm x
      loDeuringKleinGen)⟩
  have hZ : Nat.card (Subgroup.centralizer {loDeuringKleinGen}) = 4 := by
    rw [hcent_top, Subgroup.card_top, Nat.card_eq_fintype_card, hcardV]
  have hm : loDeuringFiberMult loDeuringKleinGen = 2 := by
    unfold loDeuringFiberMult
    rw [hZ, hz]
  have hf : (loDeuringCosetFiber loDeuringKleinGen loDeuringKleinGen).ncard = 2 := by
    rw [loDeuring_cosetFiber_ncard_eq ConjClasses.mem_carrier_mk, hm]
  have hd : ((ConjClasses.mk loDeuringKleinGen).carrier.toFinset.card : ℝ) /
      (Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) : ℝ) = 1 / 4 := by
    rw [loDeuring_conjClass_density_eq, hZ]
    norm_num
  have hsub : loDeuringSubsetCharWeight
      (Finset.univ : Finset (Multiplicative (ZMod 2 × ZMod 2))) 1 = 4 := by
    rw [loDeuring_subsetCharWeight_one, Finset.card_univ, hcardV]
    norm_num
  rw [hz, hd]
  exact ⟨hne, rfl, hm, hf, by norm_num, hsub⟩

/-- Failure of 1-dimensional character orthogonality directly on `S₃`
(`\label{prop:lo-deuring-sharpness-counterexamples}`). -/
theorem loDeuring_sharpness_s3_char_orthogonality_fails :
    loDeuringS3Cycle ≠ 1 ∧
      ∑ χ : Equiv.Perm (Fin 3) →* ℂˣ,
        (((χ 1)⁻¹ : ℂˣ) : ℂ) * ((χ loDeuringS3Cycle : ℂˣ) : ℂ) ≠ 0 := by
  have hcomm_mem : loDeuringS3Cycle ∈ commutator (Equiv.Perm (Fin 3)) := by
    have heq : ⁅(Equiv.swap 1 2 : Equiv.Perm (Fin 3)), Equiv.swap 0 1⁆ = loDeuringS3Cycle := by
      decide
    rw [← heq]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  refine ⟨by decide, ?_⟩
  simp only [map_one, inv_one, Units.val_one, one_mul]
  rw [TauCeti.sum_monoidHom_apply_eq_card_of_mem_commutator hcomm_mem]
  exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'

/-- Arithmetic witness on `ℚ / ℚ` (`\label{prop:lo-deuring-number-field-witnesses}`). -/
theorem loDeuring_rat_trivial_witness (x : ℝ) :
    (NumberField.discr ℚ).natAbs = 1 ∧
      NumberField.Chebotarev.ramifiedPrimes ℚ ℚ = ∅ ∧
      loDeuringHigherDegFinset ℚ x = ∅ ∧
      (loDeuringDegOneFrobFinset ℚ ℚ
        (ConjClasses.mk (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ)) 2).Nonempty := by
  have hd : (NumberField.discr ℚ).natAbs = 1 := by
    rw [NumberField.discr_rat]
    decide
  have hram : NumberField.Chebotarev.ramifiedPrimes ℚ ℚ = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun 𝔭 h𝔭 ↦ ?_
    exact NumberField.Chebotarev.frobeniusPrimeSet_subset_compl_ramifiedPrimes _
      (NumberField.Chebotarev.mem_frobeniusPrimeSet_self 𝔭
        (ConjClasses.mk (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ))) h𝔭
  have hhi : loDeuringHigherDegFinset ℚ x = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun 𝔭 h𝔭 ↦ ?_
    have hdvd := HeightOneSpectrum.absNorm_dvd_rationalPrimeBelow_pow_finrank 𝔭
    rw [Module.finrank_self, pow_one] at hdvd
    have h2 := two_le_absNorm_prime 𝔭
    have hp_eq : Ideal.absNorm 𝔭.asIdeal = TauCeti.rationalPrimeBelow 𝔭 :=
      (((TauCeti.prime_rationalPrimeBelow 𝔭).dvd_iff_eq (by omega)).mp hdvd).symm
    exact (loDeuring_mem_higherDegFinset.mp h𝔭).2
      (hp_eq ▸ TauCeti.prime_rationalPrimeBelow 𝔭)
  obtain ⟨v₂, hv₂⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_two
  refine ⟨hd, hram, hhi, ⟨v₂, ?_⟩⟩
  rw [loDeuring_mem_degOneFrobFinset, hv₂]
  exact ⟨by norm_num, Nat.prime_two, NumberField.Chebotarev.mem_frobeniusPrimeSet_self v₂ _⟩

private theorem exists_cyclotomic4_prime_with_norm (p : ℕ) [hp : Fact (Nat.Prime p)]
    (hndvd : ¬ p ∣ 4) :
    ∃ 𝔓 : HeightOneSpectrum (𝓞 (CyclotomicField 4 ℚ)),
      Ideal.absNorm 𝔓.asIdeal = p ^ orderOf (p : ZMod 4) := by
  have _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have hp_ne : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Int.natCast_ne_zero.mpr hp.out.ne_zero
  have _ : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.out.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp.out)
  obtain ⟨⟨P, hP_prime, hP_over⟩⟩ :=
    (Ideal.span {(p : ℤ)} : Ideal ℤ).nonempty_primesOver (S := 𝓞 (CyclotomicField 4 ℚ))
  let 𝔓 : HeightOneSpectrum (𝓞 (CyclotomicField 4 ℚ)) :=
    ⟨P, hP_prime, Ideal.ne_bot_of_liesOver_of_ne_bot hp_ne P⟩
  refine ⟨𝔓, ?_⟩
  rw [TauCeti.absNorm_eq_rationalPrimeBelow_pow, TauCeti.rationalPrimeBelow_def,
    show 𝔓.asIdeal = P from rfl, hP_over.over.symm, Ideal.absNorm_span_singleton,
    Algebra.norm_self, MonoidHom.id_apply, Int.natAbs_natCast,
    IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p (CyclotomicField 4 ℚ) P hndvd]

/-- Arithmetic witness on `CyclotomicField 4 ℚ / ℚ`
(`\label{prop:lo-deuring-number-field-witnesses}`). -/
theorem loDeuring_cyclotomic4_witness :
    Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 ∧
      IsAbelianGalois ℚ (CyclotomicField 4 ℚ) ∧
      (loDeuringPrimesUpTo (CyclotomicField 4 ℚ) 5).Nonempty ∧
      (loDeuringDegOneFrobFinset (CyclotomicField 4 ℚ) (CyclotomicField 4 ℚ)
        (ConjClasses.mk (AlgEquiv.refl : CyclotomicField 4 ℚ ≃ₐ[CyclotomicField 4 ℚ]
          CyclotomicField 4 ℚ)) 5).Nonempty ∧
      (loDeuringHigherDegFinset (CyclotomicField 4 ℚ) 9).Nonempty := by
  have _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have hfin : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
    rw [IsCyclotomicExtension.Rat.finrank 4 (CyclotomicField 4 ℚ)]
    decide
  have _ : IsGalois ℚ (CyclotomicField 4 ℚ) :=
    IsCyclotomicExtension.isGalois {4} ℚ (CyclotomicField 4 ℚ)
  have _ : IsMulCommutative (CyclotomicField 4 ℚ ≃ₐ[ℚ] CyclotomicField 4 ℚ) :=
    ⟨⟨fun a b ↦ (IsCyclotomicExtension.Rat.galEquivZMod 4 (CyclotomicField 4 ℚ)).injective (by
      rw [map_mul, map_mul, mul_comm])⟩⟩
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨𝔓₃, hnorm3⟩ := exists_cyclotomic4_prime_with_norm 3 (by decide : ¬ 3 ∣ 4)
  have hord3 : orderOf ((3 : ℕ) : ZMod 4) = 2 :=
    orderOf_eq_prime (by decide : ((3 : ℕ) : ZMod 4) ^ 2 = 1)
      (by decide : ((3 : ℕ) : ZMod 4) ≠ 1)
  rw [hord3] at hnorm3
  have h𝔓₃_hi : 𝔓₃ ∈ loDeuringHigherDegFinset (CyclotomicField 4 ℚ) 9 := by
    rw [loDeuring_mem_higherDegFinset, hnorm3]
    exact ⟨by norm_num, by decide⟩
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨𝔓₅, hnorm5⟩ := exists_cyclotomic4_prime_with_norm 5 (by decide : ¬ 5 ∣ 4)
  have h51 : ((5 : ℕ) : ZMod 4) = 1 := by decide
  rw [h51, orderOf_one, pow_one] at hnorm5
  have h𝔓₅_up : 𝔓₅ ∈ loDeuringPrimesUpTo (CyclotomicField 4 ℚ) 5 := by
    rw [loDeuring_mem_primesUpTo, hnorm5]
    norm_num
  have h𝔓₅_frob : 𝔓₅ ∈ loDeuringDegOneFrobFinset (CyclotomicField 4 ℚ) (CyclotomicField 4 ℚ)
      (ConjClasses.mk (AlgEquiv.refl : CyclotomicField 4 ℚ ≃ₐ[CyclotomicField 4 ℚ]
        CyclotomicField 4 ℚ)) 5 := by
    rw [loDeuring_mem_degOneFrobFinset, hnorm5]
    exact ⟨by norm_num, by decide, NumberField.Chebotarev.mem_frobeniusPrimeSet_self 𝔓₅ _⟩
  exact ⟨hfin, {}, ⟨𝔓₅, h𝔓₅_up⟩, ⟨𝔓₅, h𝔓₅_frob⟩, ⟨𝔓₃, h𝔓₃_hi⟩⟩

end ConcreteWitnessesAndSharpness

end NumberField.StarkLagarias

end
