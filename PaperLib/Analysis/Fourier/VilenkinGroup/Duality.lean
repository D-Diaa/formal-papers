module

public import PaperLib.Analysis.Fourier.VilenkinGroup.Haar
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Topology.Algebra.PontryaginDual

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.MeasureTheory.Group.Integral

/-!
# Pontryagin Self-Duality, Rademacher Characters, and Character Integrals

This module develops Pontryagin duality and harmonic-analytic character orthogonality on the
locally compact Vilenkin group `PaperLib.VilenkinGroup p` (for `1 < p`):

* `PaperLib.VilenkinGroup.basisElem`: coordinate basis elements `e_k` (`k : ℤ`) with `1` at index
  `k` and `0` elsewhere.
* `PaperLib.VilenkinGroup.pairingExponent`, `PaperLib.VilenkinGroup.pairingCircle`,
  `PaperLib.VilenkinGroup.pairing`: canonical symmetric, biadditive, shift self-adjoint, locally
  constant pairing `⟨ξ, x⟩ = exp (2πi/p * ∑ᶠ j, ξ_coord (1 - j) * x_coord j)`.
* `PaperLib.VilenkinGroup.toPontryaginDual`, `PaperLib.VilenkinGroup.dualEquiv`: topological
  additive group isomorphism
  `VilenkinGroup p ≃ₜ+ Additive (PontryaginDual (Multiplicative (VilenkinGroup p)))` identifying
  the annihilator of `openSubgroup p l` with `openSubgroup p (-l)`.
* `PaperLib.VilenkinGroup.rademacher`: canonical Rademacher elements `r_n = basisElem p (-n)`.
* `PaperLib.VilenkinGroup.setIntegral_vadd_openSubgroup_pairing` and dual variants: exact Haar
  integrals of characters and conjugate characters over cosets and filtration subgroups.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal Pointwise

namespace PaperLib.VilenkinGroup

section Basis

/-- Canonical coordinate basis element of `VilenkinGroup p` equal to `1` at coordinate `k : ℤ`
and `0` elsewhere. -/
@[expose] def basisElem (p : ℕ) (k : ℤ) : VilenkinGroup p where
  coord j := if j = k then 1 else 0
  eventually_zero := ⟨k, fun j hj ↦ by simp [hj.ne]⟩

@[simp, grind =]
theorem basisElem_coord (p : ℕ) (k j : ℤ) :
    (basisElem p k).coord j = if j = k then 1 else 0 := rfl

/-- Membership characterization for `basisElem p k` in `openSubgroup p l`. -/
theorem basisElem_mem_openSubgroup_iff (p : ℕ) [Fact (1 < p)] (k l : ℤ) :
    basisElem p k ∈ openSubgroup p l ↔ l < k := by
  have hp : 1 < p := Fact.out
  have _ : NeZero p := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hp)⟩
  have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
  simp only [mem_openSubgroup_iff, basisElem_coord]
  constructor
  · intro h
    by_contra hle
    have hk : k ≤ l := not_lt.mp hle
    have := h k hk
    simp [h10] at this
  · intro h j hj
    have hne : j ≠ k := by omega
    simp [hne]

/-- Membership characterization for `basisElem p k` in `discreteSubgroup p`. -/
theorem basisElem_mem_discreteSubgroup_iff (p : ℕ) [Fact (1 < p)] (k : ℤ) :
    basisElem p k ∈ discreteSubgroup p ↔ k ≤ 0 := by
  have hp : 1 < p := Fact.out
  have _ : NeZero p := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hp)⟩
  have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
  simp only [mem_discreteSubgroup_iff, basisElem_coord]
  constructor
  · intro h
    by_contra hgt
    have hk : 0 < k := not_le.mp hgt
    have := h k hk
    simp [h10] at this
  · intro h j hj
    have hne : j ≠ k := by omega
    simp [hne]

@[simp]
theorem shiftAut_basisElem (p : ℕ) (k : ℤ) :
    shiftAut p (basisElem p k) = basisElem p (k - 1) := by
  ext j
  simp only [shiftAut_coord, basisElem_coord]
  by_cases h : j + 1 = k
  · have h' : j = k - 1 := by omega
    simp [h']
  · have h' : j ≠ k - 1 := by omega
    simp [h, h']

@[simp]
theorem shiftZPow_basisElem (p : ℕ) (n k : ℤ) :
    shiftZPow p n (basisElem p k) = basisElem p (k - n) := by
  ext j
  simp only [shiftZPow_coord, basisElem_coord]
  by_cases h : j + n = k
  · have h' : j = k - n := by omega
    simp [h']
  · have h' : j ≠ k - n := by omega
    simp [h, h']

/-- Identification of `basisElem p (-(m : ℤ))` with `discreteOfNat p (p ^ m)`. -/
theorem basisElem_eq_discreteOfNat (p : ℕ) [Fact (1 < p)] (m : ℕ) :
    (⟨basisElem p (-(m : ℤ)),
      (basisElem_mem_discreteSubgroup_iff p (-(m : ℤ))).mpr (by omega)⟩ :
      discreteSubgroup p) = discreteOfNat p (p ^ m) := by
  have hp : 1 < p := Fact.out
  have hp0 : 0 < p := lt_trans Nat.zero_lt_one hp
  have _ : NeZero p := ⟨Nat.ne_of_gt hp0⟩
  ext j
  change (basisElem p (-(m : ℤ))).coord j = (discreteOfNat p (p ^ m)).1.coord j
  by_cases hj : j ≤ 0
  · rw [basisElem_coord, discreteOfNat_coord_nonpos p (p ^ m) hj]
    rcases lt_trichotomy (-j).toNat m with hlt | heq | hgt
    · have hne : j ≠ -(m : ℤ) := by omega
      simp only [hne, ↓reduceIte]
      have hpow : p ^ m = p ^ (-j).toNat * p ^ (m - (-j).toNat) := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      have hdiv : p ^ m / p ^ (-j).toNat = p ^ (m - (-j).toNat) := by
        rw [hpow, Nat.mul_div_right _ (pow_pos hp0 _)]
      have hm_sub : 1 ≤ m - (-j).toNat := by omega
      have hpow_fac : p ^ (m - (-j).toNat) = p * p ^ (m - (-j).toNat - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hm_sub]
      rw [hdiv, hpow_fac, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    · have hj_eq : j = -(m : ℤ) := by omega
      simp only [hj_eq, ↓reduceIte]
      rw [show (-(-(m : ℤ))).toNat = m by omega, Nat.div_self (pow_pos hp0 m), Nat.cast_one]
    · have hne : j ≠ -(m : ℤ) := by omega
      simp only [hne, ↓reduceIte]
      have hpow_lt : p ^ m < p ^ (-j).toNat := Nat.pow_lt_pow_right hp hgt
      rw [Nat.div_eq_of_lt hpow_lt, Nat.cast_zero]
  · have hjpos : 0 < j := not_le.mp hj
    have hne : j ≠ -(m : ℤ) := by omega
    rw [basisElem_coord, discreteOfNat_coord_pos p (p ^ m) hjpos, ite_eq_right_iff]
    exact fun h ↦ absurd h hne

end Basis

section Pairing

private lemma pairing_finiteSupport (p : ℕ) (ξ x : VilenkinGroup p) :
    (Function.support fun j : ℤ ↦ ξ.coord (1 - j) * x.coord j).Finite := by
  obtain ⟨kξ, hkξ⟩ := ξ.eventually_zero
  obtain ⟨kx, hkx⟩ := x.eventually_zero
  refine (Finset.Icc kx (1 - kξ)).finite_toSet.subset fun j hj ↦ ?_
  rw [Finset.mem_coe, Finset.mem_Icc]
  by_contra hnot
  apply hj
  rcases lt_or_ge j kx with h1 | h1
  · simp [hkx j h1]
  · have h2 : 1 - j < kξ := by omega
    simp [hkξ (1 - j) h2]

/-- Canonical `ZMod p`-valued duality pairing exponent
`∑ᶠ j : ℤ, ξ.coord (1 - j) * x.coord j`. -/
@[expose] noncomputable def pairingExponent (p : ℕ) (ξ x : VilenkinGroup p) : ZMod p :=
  ∑ᶠ j : ℤ, ξ.coord (1 - j) * x.coord j

/-- Definitional equation for `VilenkinGroup.pairingExponent`. -/
theorem pairingExponent_def (p : ℕ) (ξ x : VilenkinGroup p) :
    pairingExponent p ξ x = ∑ᶠ j : ℤ, ξ.coord (1 - j) * x.coord j := rfl

/-- Symmetry of the duality pairing exponent: `pairingExponent p ξ x = pairingExponent p x ξ`. -/
theorem pairingExponent_comm (p : ℕ) (ξ x : VilenkinGroup p) :
    pairingExponent p ξ x = pairingExponent p x ξ := by
  rw [pairingExponent_def, pairingExponent_def, ← finsum_comp_equiv (Equiv.subLeft (1 : ℤ))]
  refine finsum_congr fun j ↦ ?_
  simp [Equiv.subLeft_apply, mul_comm]

@[simp]
theorem pairingExponent_zero_left (p : ℕ) (x : VilenkinGroup p) :
    pairingExponent p 0 x = 0 := by
  simp [pairingExponent_def]

@[simp]
theorem pairingExponent_zero_right (p : ℕ) (ξ : VilenkinGroup p) :
    pairingExponent p ξ 0 = 0 := by
  rw [pairingExponent_comm, pairingExponent_zero_left]

/-- Left additivity of `pairingExponent`. -/
theorem pairingExponent_add_left (p : ℕ) (ξ₁ ξ₂ x : VilenkinGroup p) :
    pairingExponent p (ξ₁ + ξ₂) x = pairingExponent p ξ₁ x + pairingExponent p ξ₂ x := by
  simp only [pairingExponent_def, add_coord, add_mul]
  exact finsum_add_distrib (pairing_finiteSupport p ξ₁ x) (pairing_finiteSupport p ξ₂ x)

/-- Right additivity of `pairingExponent`. -/
theorem pairingExponent_add_right (p : ℕ) (ξ x₁ x₂ : VilenkinGroup p) :
    pairingExponent p ξ (x₁ + x₂) = pairingExponent p ξ x₁ + pairingExponent p ξ x₂ := by
  rw [pairingExponent_comm, pairingExponent_add_left, pairingExponent_comm p x₁ ξ,
    pairingExponent_comm p x₂ ξ]

private noncomputable def pairingAddHomRight (p : ℕ) (ξ : VilenkinGroup p) :
    VilenkinGroup p →+ ZMod p where
  toFun := pairingExponent p ξ
  map_zero' := pairingExponent_zero_right p ξ
  map_add' := pairingExponent_add_right p ξ

@[simp]
theorem pairingExponent_neg_right (p : ℕ) (ξ x : VilenkinGroup p) :
    pairingExponent p ξ (-x) = -pairingExponent p ξ x :=
  (pairingAddHomRight p ξ).map_neg x

@[simp]
theorem pairingExponent_neg_left (p : ℕ) (ξ x : VilenkinGroup p) :
    pairingExponent p (-ξ) x = -pairingExponent p ξ x := by
  rw [pairingExponent_comm, pairingExponent_neg_right, pairingExponent_comm]

theorem pairingExponent_nsmul_right (p : ℕ) (ξ : VilenkinGroup p) (n : ℕ)
    (x : VilenkinGroup p) :
    pairingExponent p ξ (n • x) = n • pairingExponent p ξ x :=
  (pairingAddHomRight p ξ).map_nsmul n x

theorem pairingExponent_nsmul_left (p : ℕ) (n : ℕ) (ξ x : VilenkinGroup p) :
    pairingExponent p (n • ξ) x = n • pairingExponent p ξ x := by
  rw [pairingExponent_comm, pairingExponent_nsmul_right, pairingExponent_comm]

/-- Shift self-adjointness of `pairingExponent`:
`pairingExponent p (shiftZPow p n ξ) x = pairingExponent p ξ (shiftZPow p n x)`. -/
theorem pairingExponent_shiftZPow_left (p : ℕ) (n : ℤ) (ξ x : VilenkinGroup p) :
    pairingExponent p (shiftZPow p n ξ) x = pairingExponent p ξ (shiftZPow p n x) := by
  rw [pairingExponent_def, pairingExponent_def, ← finsum_comp_equiv (Equiv.addRight n)]
  refine finsum_congr fun j ↦ ?_
  simp only [Equiv.coe_addRight, shiftZPow_coord]
  congr 2
  abel

@[simp]
theorem pairingExponent_basisElem_left (p : ℕ) (k : ℤ) (x : VilenkinGroup p) :
    pairingExponent p (basisElem p k) x = x.coord (1 - k) := by
  rw [pairingExponent_def]
  rw [finsum_eq_single _ (1 - k)]
  · simp
  · intro j hj
    have hne : 1 - j ≠ k := by omega
    simp [hne]

@[simp]
theorem pairingExponent_basisElem_right (p : ℕ) (ξ : VilenkinGroup p) (k : ℤ) :
    pairingExponent p ξ (basisElem p k) = ξ.coord (1 - k) := by
  rw [pairingExponent_comm, pairingExponent_basisElem_left]

private lemma pairingExponent_eq_zero_of_mem_openSubgroup (p : ℕ) (l : ℤ)
    {ξ x : VilenkinGroup p} (hξ : ξ ∈ openSubgroup p (-l)) (hx : x ∈ openSubgroup p l) :
    pairingExponent p ξ x = 0 := by
  rw [pairingExponent_def]
  refine finsum_eq_zero_of_forall_eq_zero fun j ↦ ?_
  by_cases hj : j ≤ l
  · rw [hx j hj, mul_zero]
  · have h1j : 1 - j ≤ -l := by omega
    rw [hξ (1 - j) h1j, zero_mul]

/-- Annihilator characterization at the exponent level:
`(∀ x ∈ openSubgroup p l, pairingExponent p ξ x = 0) ↔ ξ ∈ openSubgroup p (-l)`. -/
theorem pairingExponent_eq_zero_iff_mem_openSubgroup (p : ℕ) [Fact (1 < p)] (l : ℤ)
    (ξ : VilenkinGroup p) :
    (∀ x ∈ openSubgroup p l, pairingExponent p ξ x = 0) ↔ ξ ∈ openSubgroup p (-l) := by
  constructor
  · intro h i hi
    have hmem : basisElem p (1 - i) ∈ openSubgroup p l :=
      (basisElem_mem_openSubgroup_iff p (1 - i) l).mpr (by omega)
    have h0 := h (basisElem p (1 - i)) hmem
    rw [pairingExponent_basisElem_right, sub_sub_cancel] at h0
    exact h0
  · intro hξ x hx
    exact pairingExponent_eq_zero_of_mem_openSubgroup p l hξ hx

/-- Circle-valued canonical duality pairing `⟨ξ, x⟩_T = ZMod.toCircle (pairingExponent p ξ x)`. -/
@[expose] noncomputable def pairingCircle (p : ℕ) [NeZero p] (ξ x : VilenkinGroup p) : Circle :=
  ZMod.toCircle (pairingExponent p ξ x)

/-- Definitional equation for `VilenkinGroup.pairingCircle`. -/
theorem pairingCircle_def (p : ℕ) [NeZero p] (ξ x : VilenkinGroup p) :
    pairingCircle p ξ x = ZMod.toCircle (pairingExponent p ξ x) := rfl

/-- Complex-valued canonical duality pairing `⟨ξ, x⟩ : ℂ`. -/
@[expose] noncomputable def pairing (p : ℕ) [NeZero p] (ξ x : VilenkinGroup p) : ℂ :=
  (pairingCircle p ξ x : ℂ)

/-- Definitional equation for `VilenkinGroup.pairing`. -/
theorem pairing_def (p : ℕ) [NeZero p] (ξ x : VilenkinGroup p) :
    pairing p ξ x = (ZMod.toCircle (pairingExponent p ξ x) : ℂ) := rfl

theorem pairing_eq_coe_pairingCircle (p : ℕ) [NeZero p] (ξ x : VilenkinGroup p) :
    pairing p ξ x = (pairingCircle p ξ x : ℂ) := rfl

section PairingProp

variable (p : ℕ) [NeZero p]

theorem pairing_comm (ξ x : VilenkinGroup p) : pairing p ξ x = pairing p x ξ := by
  rw [pairing_def, pairingExponent_comm, pairing_def]

@[simp]
theorem pairing_zero_left (x : VilenkinGroup p) : pairing p 0 x = 1 := by
  simp [pairing_def]

@[simp]
theorem pairing_zero_right (ξ : VilenkinGroup p) : pairing p ξ 0 = 1 := by
  simp [pairing_def]

theorem pairing_add_left (ξ₁ ξ₂ x : VilenkinGroup p) :
    pairing p (ξ₁ + ξ₂) x = pairing p ξ₁ x * pairing p ξ₂ x := by
  simp [pairing_def, pairingExponent_add_left, AddChar.map_add_eq_mul, Circle.coe_mul]

theorem pairing_add_right (ξ x₁ x₂ : VilenkinGroup p) :
    pairing p ξ (x₁ + x₂) = pairing p ξ x₁ * pairing p ξ x₂ := by
  simp [pairing_def, pairingExponent_add_right, AddChar.map_add_eq_mul, Circle.coe_mul]

theorem pairing_neg_left (ξ x : VilenkinGroup p) :
    pairing p (-ξ) x = (pairing p ξ x)⁻¹ := by
  simp [pairing_def, pairingExponent_neg_left, AddChar.map_neg_eq_inv, Circle.coe_inv]

theorem pairing_neg_right (ξ x : VilenkinGroup p) :
    pairing p ξ (-x) = (pairing p ξ x)⁻¹ := by
  simp [pairing_def, pairingExponent_neg_right, AddChar.map_neg_eq_inv, Circle.coe_inv]

@[simp]
theorem norm_pairing (ξ x : VilenkinGroup p) : ‖pairing p ξ x‖ = 1 :=
  Circle.norm_coe (pairingCircle p ξ x)

theorem starRingEnd_pairing (ξ x : VilenkinGroup p) :
    starRingEnd ℂ (pairing p ξ x) = pairing p (-ξ) x := by
  rw [pairing_neg_left, pairing_eq_coe_pairingCircle, ← Circle.coe_inv, Circle.coe_inv_eq_conj]

theorem pairing_shiftAut_left (ξ x : VilenkinGroup p) :
    pairing p (shiftAut p ξ) x = pairing p ξ (shiftAut p x) := by
  simp only [pairing_def]
  congr 2
  exact pairingExponent_shiftZPow_left p 1 ξ x

theorem pairing_shiftZPow_left (n : ℤ) (ξ x : VilenkinGroup p) :
    pairing p (shiftZPow p n ξ) x = pairing p ξ (shiftZPow p n x) := by
  simp only [pairing_def]
  congr 2
  exact pairingExponent_shiftZPow_left p n ξ x

theorem pairing_basisElem_left (k : ℤ) (x : VilenkinGroup p) :
    pairing p (basisElem p k) x = (ZMod.toCircle (x.coord (1 - k)) : ℂ) := by
  simp [pairing_def]

theorem pairing_basisElem_right (ξ : VilenkinGroup p) (k : ℤ) :
    pairing p ξ (basisElem p k) = (ZMod.toCircle (ξ.coord (1 - k)) : ℂ) := by
  simp [pairing_def]

theorem pairing_eq_one_iff_mem_openSubgroup [Fact (1 < p)] (l : ℤ) (ξ : VilenkinGroup p) :
    (∀ x ∈ openSubgroup p l, pairing p ξ x = 1) ↔ ξ ∈ openSubgroup p (-l) := by
  rw [← pairingExponent_eq_zero_iff_mem_openSubgroup p l ξ]
  refine forall₂_congr fun x _ ↦ ⟨fun h ↦ ZMod.injective_toCircle ?_, fun h ↦ ?_⟩
  · rw [AddChar.map_zero_eq_one]
    ext1
    change (pairing p ξ x : ℂ) = ((1 : Circle) : ℂ)
    rw [h, Circle.coe_one]
  · rw [pairing_def, h, AddChar.map_zero_eq_one, Circle.coe_one]

theorem pairing_eq_const_on_vadd_openSubgroup (l : ℤ) {ξ x₀ x : VilenkinGroup p}
    (hξ : ξ ∈ openSubgroup p (-l))
    (hx : x ∈ x₀ +ᵥ (openSubgroup p l : Set (VilenkinGroup p))) :
    pairing p ξ x = pairing p ξ x₀ := by
  obtain ⟨u, hu, rfl⟩ := hx
  have h0 : pairingExponent p ξ u = 0 := pairingExponent_eq_zero_of_mem_openSubgroup p l hξ hu
  simp [pairing_def, pairingExponent_add_right, h0]

theorem pairing_eq_const_on_vadd_openSubgroup_left (l : ℤ) {x ξ₀ ξ : VilenkinGroup p}
    (hx : x ∈ openSubgroup p (-l))
    (hξ : ξ ∈ ξ₀ +ᵥ (openSubgroup p l : Set (VilenkinGroup p))) :
    pairing p ξ x = pairing p ξ₀ x := by
  rw [pairing_comm, pairing_eq_const_on_vadd_openSubgroup p l hx hξ, pairing_comm]

omit [NeZero p] in
private lemma locallyConstant_pairingExponent (ξ₀ x₀ : VilenkinGroup p) :
    ∃ M : ℤ,
      ∀ ξ ∈ ξ₀ +ᵥ (openSubgroup p M : Set (VilenkinGroup p)),
      ∀ x ∈ x₀ +ᵥ (openSubgroup p M : Set (VilenkinGroup p)),
        pairingExponent p ξ x = pairingExponent p ξ₀ x₀ := by
  obtain ⟨kξ, hkξ⟩ := ξ₀.eventually_zero
  obtain ⟨kx, hkx⟩ := x₀.eventually_zero
  refine ⟨max (max (1 - kξ) (1 - kx)) 0, fun ξ hξ x hx ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := hξ
  obtain ⟨v, hv, rfl⟩ := hx
  have hξ₀_mem : ξ₀ ∈ openSubgroup p (-(1 - kξ)) := fun i hi ↦ hkξ i (by omega)
  have hx₀_mem : x₀ ∈ openSubgroup p (-(1 - kx)) := fun j hj ↦ hkx j (by omega)
  have hv_mem : v ∈ openSubgroup p (1 - kξ) :=
    openSubgroup_antitone p (le_trans (le_max_left _ _) (le_max_left _ _)) hv
  have hu_mem : u ∈ openSubgroup p (1 - kx) :=
    openSubgroup_antitone p (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have hu0 : u ∈ openSubgroup p 0 := openSubgroup_antitone p (le_max_right _ _) hu
  have hv0 : v ∈ openSubgroup p 0 := openSubgroup_antitone p (le_max_right _ _) hv
  dsimp only
  rw [vadd_eq_add, vadd_eq_add, pairingExponent_add_left, pairingExponent_add_right,
    pairingExponent_add_right,
    pairingExponent_eq_zero_of_mem_openSubgroup p (1 - kξ) hξ₀_mem hv_mem,
    pairingExponent_comm p u x₀,
    pairingExponent_eq_zero_of_mem_openSubgroup p (1 - kx) hx₀_mem hu_mem,
    pairingExponent_eq_zero_of_mem_openSubgroup p 0 hu0 hv0,
    add_zero, add_zero, add_zero]

/-- Joint continuity of the circle-valued pairing `Function.uncurry (pairingCircle p)`. -/
theorem continuous_uncurry_pairingCircle :
    Continuous (Function.uncurry (pairingCircle p)) := by
  refine continuous_iff_continuousAt.mpr fun ⟨ξ₀, x₀⟩ ↦ ?_
  obtain ⟨M, hM⟩ := locallyConstant_pairingExponent p ξ₀ x₀
  have hopen : IsOpen ((ξ₀ +ᵥ (openSubgroup p M : Set (VilenkinGroup p))) ×ˢ
      (x₀ +ᵥ (openSubgroup p M : Set (VilenkinGroup p)))) :=
    ((openSubgroup p M).isOpen.vadd ξ₀).prod ((openSubgroup p M).isOpen.vadd x₀)
  have hmem : (ξ₀, x₀) ∈ (ξ₀ +ᵥ (openSubgroup p M : Set (VilenkinGroup p))) ×ˢ
      (x₀ +ᵥ (openSubgroup p M : Set (VilenkinGroup p))) :=
    ⟨⟨0, zero_mem _, by simp⟩, ⟨0, zero_mem _, by simp⟩⟩
  refine ContinuousAt.congr (f := fun _ ↦ pairingCircle p ξ₀ x₀) continuousAt_const ?_
  filter_upwards [hopen.mem_nhds hmem] with ⟨ξ, x⟩ ⟨hξ, hx⟩
  simp only [Function.uncurry_apply_pair, pairingCircle_def, hM ξ hξ x hx]

/-- Joint continuity of `Function.uncurry (pairing p)`. -/
theorem continuous_uncurry_pairing :
    Continuous (Function.uncurry (pairing p)) :=
  continuous_subtype_val.comp (continuous_uncurry_pairingCircle p)

theorem continuous_pairing_right (ξ : VilenkinGroup p) : Continuous (pairing p ξ) := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  obtain ⟨k, hk⟩ := ξ.eventually_zero
  have hξ : ξ ∈ openSubgroup p (-(1 - k)) := fun i hi ↦ hk i (by omega)
  have hopen : IsOpen (x₀ +ᵥ (openSubgroup p (1 - k) : Set (VilenkinGroup p))) :=
    (openSubgroup p (1 - k)).isOpen.vadd x₀
  have hmem : x₀ ∈ x₀ +ᵥ (openSubgroup p (1 - k) : Set (VilenkinGroup p)) :=
    ⟨0, zero_mem _, by simp⟩
  refine ContinuousAt.congr (f := fun _ ↦ pairing p ξ x₀) continuousAt_const ?_
  filter_upwards [hopen.mem_nhds hmem] with x hx
  exact (pairing_eq_const_on_vadd_openSubgroup p (1 - k) hξ hx).symm

theorem continuous_pairing_left (x : VilenkinGroup p) :
    Continuous (fun ξ ↦ pairing p ξ x) := by
  simpa [pairing_comm] using continuous_pairing_right p x

end PairingProp

end Pairing

section Rademacher

/-- The `n`-th Rademacher element `r_n = basisElem p (-n)` of `VilenkinGroup p`. -/
@[expose] def rademacher (p : ℕ) (n : ℤ) : VilenkinGroup p :=
  basisElem p (-n)

/-- Definitional equation for `VilenkinGroup.rademacher`. -/
theorem rademacher_def (p : ℕ) (n : ℤ) : rademacher p n = basisElem p (-n) := rfl

theorem rademacher_mem_openSubgroup_succ (p : ℕ) [Fact (1 < p)] (n : ℤ) :
    rademacher p n ∈ openSubgroup p (-(n + 1)) :=
  (basisElem_mem_openSubgroup_iff p (-n) (-(n + 1))).mpr (by omega)

theorem rademacher_notMem_openSubgroup (p : ℕ) [Fact (1 < p)] (n : ℤ) :
    rademacher p n ∉ openSubgroup p (-n) := by
  rw [rademacher_def, basisElem_mem_openSubgroup_iff]
  omega

@[simp]
theorem shiftAut_rademacher (p : ℕ) (n : ℤ) :
    shiftAut p (rademacher p n) = rademacher p (n + 1) := by
  simp only [rademacher_def, shiftAut_basisElem]
  congr 1
  omega

@[simp]
theorem shiftZPow_rademacher (p : ℕ) (m n : ℤ) :
    shiftZPow p m (rademacher p n) = rademacher p (n + m) := by
  simp only [rademacher_def, shiftZPow_basisElem]
  congr 1
  omega

theorem pairing_rademacher_basisElem (p : ℕ) [NeZero p] (n k : ℤ) :
    pairing p (rademacher p n) (basisElem p (k + 1)) =
      if n = k then Complex.exp (2 * Real.pi * Complex.I / p) else 1 := by
  rw [rademacher_def, pairing_basisElem_left, sub_neg_eq_add, add_comm 1 n, basisElem_coord]
  split_ifs with h1 h2 h2
  · rw [show (1 : ZMod p) = ((1 : ℤ) : ZMod p) by simp, ZMod.toCircle_intCast]
    simp
  · omega
  · omega
  · simp

theorem pairing_rademacher_apply (p : ℕ) [NeZero p] (n : ℤ) (x : VilenkinGroup p) :
    pairing p (rademacher p n) x =
      Complex.exp (2 * Real.pi * Complex.I * ((x.coord (n + 1)).val : ℂ) / p) := by
  rw [rademacher_def, pairing_basisElem_left, sub_neg_eq_add, add_comm 1 n, ZMod.toCircle_apply]

end Rademacher

section Pontryagin

/-- Canonical continuous group homomorphism sending `ξ : VilenkinGroup p` to the character
`x ↦ pairingCircle p ξ x` in `PontryaginDual (Multiplicative (VilenkinGroup p))`. -/
noncomputable def toPontryaginDual (p : ℕ) [NeZero p] (ξ : VilenkinGroup p) :
    PontryaginDual (Multiplicative (VilenkinGroup p)) where
  toFun x := pairingCircle p ξ x.toAdd
  map_one' := by simp [pairingCircle_def]
  map_mul' x y := by
    simp only [toAdd_mul, pairingCircle_def, pairingExponent_add_right, AddChar.map_add_eq_mul]
  continuous_toFun := by
    have heq : (fun x : Multiplicative (VilenkinGroup p) ↦ pairingCircle p ξ x.toAdd) =
        (fun y : VilenkinGroup p ↦ pairingCircle p ξ y) ∘ Multiplicative.toAdd := rfl
    rw [heq]
    exact ((continuous_uncurry_pairingCircle p).comp
      (continuous_const.prodMk continuous_id)).comp continuous_id

private lemma toPontryaginDual_apply_aux (p : ℕ) [NeZero p] (ξ : VilenkinGroup p)
    (x : Multiplicative (VilenkinGroup p)) :
    toPontryaginDual p ξ x = pairingCircle p ξ x.toAdd := rfl

@[simp]
theorem toPontryaginDual_apply (p : ℕ) [NeZero p] (ξ : VilenkinGroup p)
    (x : Multiplicative (VilenkinGroup p)) :
    toPontryaginDual p ξ x = pairingCircle p ξ x.toAdd :=
  toPontryaginDual_apply_aux p ξ x

private lemma toPontryaginDual_zero (p : ℕ) [NeZero p] : toPontryaginDual p 0 = 1 := by
  ext x : 1
  simp [pairingCircle_def]

private lemma toPontryaginDual_add (p : ℕ) [NeZero p] (ξ₁ ξ₂ : VilenkinGroup p) :
    toPontryaginDual p (ξ₁ + ξ₂) = toPontryaginDual p ξ₁ * toPontryaginDual p ξ₂ := by
  refine PontryaginDual.ext fun x ↦ ?_
  change pairingCircle p (ξ₁ + ξ₂) x.toAdd =
    pairingCircle p ξ₁ x.toAdd * pairingCircle p ξ₂ x.toAdd
  simp [pairingCircle_def, pairingExponent_add_left, AddChar.map_add_eq_mul]

private lemma toPontryaginDual_inj (p : ℕ) [Fact (1 < p)] :
    Function.Injective (toPontryaginDual p) := by
  have hp : 1 < p := Fact.out
  have _ : NeZero p := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hp)⟩
  intro ξ₁ ξ₂ h
  ext k
  have hk := congrArg (fun χ ↦ χ (Multiplicative.ofAdd (basisElem p (1 - k)))) h
  simp only [toPontryaginDual_apply_aux, toAdd_ofAdd, pairingCircle_def,
    pairingExponent_basisElem_right, sub_sub_cancel] at hk
  exact ZMod.injective_toCircle hk

private lemma eq_one_on_openSubgroup_of_mem_centeredArc (p : ℕ)
    (χ : PontryaginDual (Multiplicative (VilenkinGroup p))) (L : ℤ)
    (hL : ∀ y ∈ openSubgroup p L, χ (Multiplicative.ofAdd y) ∈ Circle.centeredArc (Real.pi / 2))
    {y : VilenkinGroup p} (hy : y ∈ openSubgroup p L) :
    χ (Multiplicative.ofAdd y) = 1 := by
  refine Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun n _ ↦ ?_
  have hny : (n : ℕ) • y ∈ openSubgroup p L := (openSubgroup p L).nsmul_mem hy n
  have hpow : (χ (Multiplicative.ofAdd y)) ^ n = χ (Multiplicative.ofAdd (n • y)) := by
    rw [← map_pow, ← ofAdd_nsmul]
  rw [hpow]
  exact hL (n • y) hny

private lemma toPontryaginDual_surj (p : ℕ) [Fact (1 < p)] :
    Function.Surjective (toPontryaginDual p) := by
  have hp : 1 < p := Fact.out
  have _ : NeZero p := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hp)⟩
  intro χ
  have h1 : χ 1 ∈ Circle.centeredArc (Real.pi / 2) := by
    rw [map_one, Circle.mem_centeredArc (by linarith [Real.pi_pos])]
    simp [Real.pi_pos]
  have hpre : (fun y : VilenkinGroup p ↦ χ (Multiplicative.ofAdd y)) ⁻¹'
      Circle.centeredArc (Real.pi / 2) ∈ 𝓝 (0 : VilenkinGroup p) :=
    (χ.continuous.comp continuous_id).continuousAt.preimage_mem_nhds
      ((Circle.isOpen_centeredArc _).mem_nhds h1)
  obtain ⟨L, -, hL⟩ := (nhds_zero_hasBasis_openSubgroup p).mem_iff.mp hpre
  have hvanish : ∀ y ∈ openSubgroup p L, χ (Multiplicative.ofAdd y) = 1 :=
    fun _ hy ↦ eq_one_on_openSubgroup_of_mem_centeredArc p χ L hL hy
  have hbasis_coeff : ∀ k : ℤ,
      ∃ c : ZMod p, ZMod.toCircle c = χ (Multiplicative.ofAdd (basisElem p k)) := by
    intro k
    let z : Circle := χ (Multiplicative.ofAdd (basisElem p k))
    have hpow : z ^ p = 1 := by
      have hp0 : p • basisElem p k = 0 := by
        ext j
        simp only [nsmul_coord, basisElem_coord, zero_coord]
        split_ifs <;> simp
      change (χ (Multiplicative.ofAdd (basisElem p k))) ^ p = 1
      rw [← map_pow, ← ofAdd_nsmul, hp0, ofAdd_zero, map_one]
    let u : rootsOfUnity p Circle :=
      ⟨⟨z, z⁻¹, mul_inv_cancel z, inv_mul_cancel z⟩, by
        rw [mem_rootsOfUnity]
        ext1
        exact hpow⟩
    obtain ⟨c, hc⟩ := (bijective_rootsOfUnityAddChar p).2 u
    refine ⟨c, ?_⟩
    have hc' := congrArg (fun r : rootsOfUnity p Circle ↦ ((r.val : Circleˣ) : Circle)) hc
    simpa [u, z] using hc'
  classical
  let a : ℤ → ZMod p := fun k ↦ Classical.choose (hbasis_coeff k)
  have ha : ∀ k : ℤ, ZMod.toCircle (a k) = χ (Multiplicative.ofAdd (basisElem p k)) :=
    fun k ↦ Classical.choose_spec (hbasis_coeff k)
  let ξ : VilenkinGroup p :=
    { coord := fun i ↦ a (1 - i)
      eventually_zero := ⟨1 - L, fun i hi ↦ by
        have hmem : basisElem p (1 - i) ∈ openSubgroup p L :=
          (basisElem_mem_openSubgroup_iff p (1 - i) L).mpr (by omega)
        have hz : ZMod.toCircle (a (1 - i)) = ZMod.toCircle (0 : ZMod p) := by
          rw [ha (1 - i), hvanish _ hmem, AddChar.map_zero_eq_one]
        exact ZMod.injective_toCircle hz⟩ }
  refine ⟨ξ, PontryaginDual.ext fun mx ↦ ?_⟩
  let x := mx.toAdd
  change pairingCircle p ξ x = χ (Multiplicative.ofAdd x)
  obtain ⟨kx, hkx⟩ := x.eventually_zero
  let tail : VilenkinGroup p :=
    { coord := fun j ↦ if j ≤ L then 0 else x.coord j
      eventually_zero := ⟨max kx (L + 1), fun j hj ↦ by
        by_cases h : j ≤ L
        · simp [h]
        · simp [h, hkx j (by omega)]⟩ }
  have htail : tail ∈ openSubgroup p L := fun j hj ↦ by simp [tail, hj]
  let head : VilenkinGroup p := ∑ j ∈ Finset.Icc kx L, (x.coord j).val • basisElem p j
  have hx_split : x = head + tail := by
    ext i
    rw [add_coord]
    have hhead : head.coord i = if i ∈ Finset.Icc kx L then x.coord i else 0 := by
      have heval : ∀ S : Finset ℤ,
          (∑ j ∈ S, (x.coord j).val • basisElem p j).coord i =
            ∑ j ∈ S, ((x.coord j).val • basisElem p j).coord i := by
        intro S
        induction S using Finset.induction with
        | empty => simp
        | @insert s S hs ih => simp [Finset.sum_insert hs, ih]
      change (∑ j ∈ Finset.Icc kx L, (x.coord j).val • basisElem p j).coord i = _
      rw [heval]
      simp only [nsmul_coord, basisElem_coord]
      by_cases hi : i ∈ Finset.Icc kx L
      · simp only [hi, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [Ne.symm hji]
        · intro hni; exact (hni hi).elim
      · simp only [hi, ↓reduceIte]
        rw [Finset.sum_eq_zero]
        intro j hj
        have hne : i ≠ j := fun heq ↦ hi (heq ▸ hj)
        simp [hne]
    rw [hhead]
    by_cases hiL : i ≤ L
    · have htail0 : tail.coord i = 0 := by simp [tail, hiL]
      rw [htail0, add_zero]
      by_cases hik : kx ≤ i
      · simp [Finset.mem_Icc, hik, hiL]
      · have hnot : i ∉ Finset.Icc kx L := by simp [Finset.mem_Icc, hik]
        simp only [hnot, ↓reduceIte, hkx i (not_le.mp hik)]
    · have hnot : i ∉ Finset.Icc kx L := by simp [Finset.mem_Icc, hiL]
      have htail1 : tail.coord i = x.coord i := by simp [tail, hiL]
      simp only [hnot, ↓reduceIte, htail1, zero_add]
  have hξ_mem : ξ ∈ openSubgroup p (-L) := by
    intro i hi
    have hmem : basisElem p (1 - i) ∈ openSubgroup p L :=
      (basisElem_mem_openSubgroup_iff p (1 - i) L).mpr (by omega)
    have hz : ZMod.toCircle (a (1 - i)) = ZMod.toCircle (0 : ZMod p) := by
      rw [ha (1 - i), hvanish _ hmem, AddChar.map_zero_eq_one]
    exact ZMod.injective_toCircle hz
  have htail_lhs : pairingCircle p ξ tail = 1 := by
    rw [pairingCircle_def, pairingExponent_eq_zero_of_mem_openSubgroup p L hξ_mem htail,
      AddChar.map_zero_eq_one]
  have htail_rhs : χ (Multiplicative.ofAdd tail) = 1 := hvanish tail htail
  have hhead_eq : ∀ S : Finset ℤ,
      pairingCircle p ξ (∑ j ∈ S, (x.coord j).val • basisElem p j) =
        χ (Multiplicative.ofAdd (∑ j ∈ S, (x.coord j).val • basisElem p j)) := by
    intro S
    induction S using Finset.induction with
    | empty => simp [pairingCircle_def]
    | @insert s S hs ih =>
      rw [Finset.sum_insert hs, pairingCircle_def, pairingExponent_add_right,
        AddChar.map_add_eq_mul, ← pairingCircle_def, ← pairingCircle_def, ih,
        ofAdd_add, map_mul]
      congr 1
      rw [pairingCircle_def, pairingExponent_nsmul_right, pairingExponent_basisElem_right,
        AddChar.map_nsmul_eq_pow]
      have hξs : ξ.coord (1 - s) = a s := by simp [ξ]
      rw [hξs, ha s, ← map_pow, ← ofAdd_nsmul]
  rw [hx_split, pairingCircle_def, pairingExponent_add_right, AddChar.map_add_eq_mul,
    ← pairingCircle_def, ← pairingCircle_def, htail_lhs, mul_one,
    ofAdd_add, map_mul, htail_rhs, mul_one]
  exact hhead_eq (Finset.Icc kx L)

private noncomputable def dualAddEquivAux (p : ℕ) [Fact (1 < p)] :
    VilenkinGroup p ≃+ Additive (PontryaginDual (Multiplicative (VilenkinGroup p))) :=
  let f : VilenkinGroup p →+ Additive (PontryaginDual (Multiplicative (VilenkinGroup p))) :=
    { toFun := fun ξ ↦ Additive.ofMul (toPontryaginDual p ξ)
      map_zero' := by simp [toPontryaginDual_zero]
      map_add' := fun ξ₁ ξ₂ ↦ by simp [toPontryaginDual_add] }
  let eqv := Equiv.ofBijective f
    ⟨Additive.ofMul.injective.comp (toPontryaginDual_inj p),
      Additive.ofMul.surjective.comp (toPontryaginDual_surj p)⟩
  { toEquiv := eqv
    map_add' := f.map_add' }

/-- Topological additive group isomorphism between `VilenkinGroup p` and its Pontryagin dual
`Additive (PontryaginDual (Multiplicative (VilenkinGroup p)))`. -/
noncomputable def dualEquiv (p : ℕ) [Fact (1 < p)] :
    VilenkinGroup p ≃ₜ+ Additive (PontryaginDual (Multiplicative (VilenkinGroup p))) where
  toAddEquiv := dualAddEquivAux p
  continuous_toFun := by
    refine ContinuousMonoidHom.continuous_of_continuous_uncurry
      (fun ξ : VilenkinGroup p ↦ (dualAddEquivAux p ξ).toMul) ?_
    have heq : (Function.uncurry fun ξ : VilenkinGroup p ↦
          ((dualAddEquivAux p ξ).toMul : Multiplicative (VilenkinGroup p) → Circle)) =
        Function.uncurry (pairingCircle p) ∘
          fun q : VilenkinGroup p × Multiplicative (VilenkinGroup p) ↦ (q.1, q.2.toAdd) := by
      ext ⟨ξ, x⟩ : 1
      dsimp only [Function.uncurry, Function.comp_apply]
      change toPontryaginDual p ξ x = pairingCircle p ξ x.toAdd
      rw [toPontryaginDual_apply_aux]
    change Continuous (Function.uncurry fun ξ : VilenkinGroup p ↦
      ((dualAddEquivAux p ξ).toMul : Multiplicative (VilenkinGroup p) → Circle))
    rw [heq]
    exact (continuous_uncurry_pairingCircle p).comp (continuous_fst.prodMk continuous_snd)
  continuous_invFun := by
    refine continuous_iff_continuousAt.mpr fun χ₀ ↦ ?_
    rw [ContinuousAt]
    refine (nhds_hasBasis_openSubgroup p ((dualAddEquivAux p).symm χ₀)).tendsto_right_iff.mpr
      fun M _ ↦ ?_
    let K : Set (Multiplicative (VilenkinGroup p)) :=
      Multiplicative.ofAdd '' (openSubgroup p (-M) : Set (VilenkinGroup p))
    have hK : IsCompact K := (isCompact_openSubgroup p (-M)).image continuous_id
    let V : Set (PontryaginDual (Multiplicative (VilenkinGroup p))) :=
      {ψ | Set.MapsTo ψ K (Circle.centeredArc (Real.pi / 2))}
    have hV_open : IsOpen V := isOpen_induced
      (ContinuousMap.isOpen_setOfPred_mapsTo hK (Circle.isOpen_centeredArc (Real.pi / 2)))
    have h1V : (1 : PontryaginDual (Multiplicative (VilenkinGroup p))) ∈ V := by
      intro _ _
      rw [PontryaginDual.one_apply, Circle.mem_centeredArc (by linarith [Real.pi_pos])]
      simp [Real.pi_pos]
    have htoMul : Continuous
        (Additive.toMul : Additive (PontryaginDual (Multiplicative (VilenkinGroup p))) →
          PontryaginDual (Multiplicative (VilenkinGroup p))) :=
      continuous_id
    have hdiff : Continuous
        (fun χ : Additive (PontryaginDual (Multiplicative (VilenkinGroup p))) ↦
          χ.toMul * χ₀.toMul⁻¹) :=
      htoMul.mul continuous_const
    have hpre : {χ : Additive (PontryaginDual (Multiplicative (VilenkinGroup p))) |
        χ.toMul * χ₀.toMul⁻¹ ∈ V} ∈ 𝓝 χ₀ := by
      refine (hV_open.preimage hdiff).mem_nhds ?_
      simpa using h1V
    refine Filter.mem_of_superset hpre fun χ hχ ↦ ?_
    have hξ_sub : toPontryaginDual p ((dualAddEquivAux p).symm χ -
        (dualAddEquivAux p).symm χ₀) ∈ V := by
      have hadd : dualAddEquivAux p ((dualAddEquivAux p).symm χ -
          (dualAddEquivAux p).symm χ₀) = χ - χ₀ := by
        rw [map_sub, (dualAddEquivAux p).apply_symm_apply, (dualAddEquivAux p).apply_symm_apply]
      change (dualAddEquivAux p ((dualAddEquivAux p).symm χ -
        (dualAddEquivAux p).symm χ₀)).toMul ∈ V
      rw [hadd]
      exact hχ
    have hvanish : ∀ y ∈ openSubgroup p (-M),
        pairing p ((dualAddEquivAux p).symm χ - (dualAddEquivAux p).symm χ₀) y = 1 := by
      intro y hy
      have hc : pairingCircle p ((dualAddEquivAux p).symm χ -
          (dualAddEquivAux p).symm χ₀) y = 1 := by
        refine eq_one_on_openSubgroup_of_mem_centeredArc p
          (toPontryaginDual p ((dualAddEquivAux p).symm χ - (dualAddEquivAux p).symm χ₀)) (-M)
          (fun z hz ↦ ?_) hy
        exact hξ_sub ⟨z, hz, rfl⟩
      rw [pairing_eq_coe_pairingCircle, hc, Circle.coe_one]
    have hmem_M : (dualAddEquivAux p).symm χ - (dualAddEquivAux p).symm χ₀ ∈
        openSubgroup p M := by
      have h := (pairing_eq_one_iff_mem_openSubgroup p (-M)
        ((dualAddEquivAux p).symm χ - (dualAddEquivAux p).symm χ₀)).mp hvanish
      rwa [neg_neg] at h
    exact ⟨(dualAddEquivAux p).symm χ - (dualAddEquivAux p).symm χ₀, hmem_M, by simp⟩

private lemma dualEquiv_apply_aux (p : ℕ) [Fact (1 < p)] (ξ : VilenkinGroup p) :
    dualEquiv p ξ = Additive.ofMul (toPontryaginDual p ξ) := rfl

@[simp]
theorem dualEquiv_apply (p : ℕ) [Fact (1 < p)] (ξ : VilenkinGroup p) :
    dualEquiv p ξ = Additive.ofMul (toPontryaginDual p ξ) :=
  dualEquiv_apply_aux p ξ

/-- Annihilator identity under `toPontryaginDual p`: the image of `openSubgroup p (-l)` is
precisely the annihilator of `openSubgroup p l`. -/
theorem annihilator_openSubgroup_eq (p : ℕ) [Fact (1 < p)] (l : ℤ) :
    toPontryaginDual p '' (openSubgroup p (-l) : Set (VilenkinGroup p)) =
      {χ : PontryaginDual (Multiplicative (VilenkinGroup p)) |
        ∀ x ∈ openSubgroup p l, χ (Multiplicative.ofAdd x) = 1} := by
  ext χ
  simp only [mem_image, SetLike.mem_coe, mem_ofPred_eq]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩ x hx
    rw [toPontryaginDual_apply, toAdd_ofAdd, pairingCircle_def,
      pairingExponent_eq_zero_of_mem_openSubgroup p l hξ hx, AddChar.map_zero_eq_one]
  · intro hχ
    obtain ⟨ξ, rfl⟩ := toPontryaginDual_surj p χ
    refine ⟨ξ, ?_, rfl⟩
    refine (pairing_eq_one_iff_mem_openSubgroup p l ξ).mp fun x hx ↦ ?_
    have hx' := hχ x hx
    rw [toPontryaginDual_apply, toAdd_ofAdd] at hx'
    rw [pairing_eq_coe_pairingCircle, hx', Circle.coe_one]

end Pontryagin

section CharacterIntegrals

variable (p : ℕ) [Fact (1 < p)]

private lemma neZero_of_fact : NeZero p :=
  ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one Fact.out)⟩

attribute [local instance] neZero_of_fact

/-- Integrability of `x ↦ pairing p ξ x` on any coset `g +ᵥ openSubgroup p l`. -/
theorem integrableOn_pairing_vadd_openSubgroup (ξ g : VilenkinGroup p) (l : ℤ) :
    IntegrableOn (fun x ↦ pairing p ξ x) (g +ᵥ (openSubgroup p l : Set (VilenkinGroup p)))
      (haarMeasure p) := by
  have hcomp : IsCompact (g +ᵥ (openSubgroup p l : Set (VilenkinGroup p))) :=
    (isCompact_openSubgroup p l).vadd g
  exact (continuous_pairing_right p ξ).continuousOn.integrableOn_compact hcomp

private lemma setIntegral_openSubgroup_pairing_aux (ξ : VilenkinGroup p) (l : ℤ)
    [Decidable (ξ ∈ openSubgroup p (-l))] :
    ∫ x in (openSubgroup p l : Set (VilenkinGroup p)), pairing p ξ x ∂(haarMeasure p) =
      if ξ ∈ openSubgroup p (-l) then ((p : ℝ) ^ (-l) : ℂ) else 0 := by
  let s : Set (VilenkinGroup p) := openSubgroup p l
  have hs_meas : MeasurableSet s := (openSubgroup p l).isOpen.measurableSet
  by_cases hξ : ξ ∈ openSubgroup p (-l)
  · simp only [hξ, ↓reduceIte]
    have hcongr : Set.EqOn (fun x ↦ pairing p ξ x) (fun _ ↦ (1 : ℂ)) s := by
      intro x hx
      exact (pairing_eq_one_iff_mem_openSubgroup p l ξ).mpr hξ x hx
    rw [setIntegral_congr_fun hs_meas hcongr, setIntegral_const, Complex.real_smul, mul_one,
      measureReal_def, haarMeasure_openSubgroup p l]
    have htoReal : ((p : ℝ≥0∞) ^ (-l)).toReal = (p : ℝ) ^ (-l) := by
      rcases le_or_gt 0 (-l) with hnl | hnl
      · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hnl
        rw [hk, zpow_natCast, ENNReal.toReal_pow, ENNReal.toReal_natCast, zpow_natCast]
      · have hpos : 0 ≤ l := by omega
        obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hpos
        rw [hk, ENNReal.zpow_neg, zpow_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
          ENNReal.toReal_natCast, zpow_neg, zpow_natCast]
    rw [htoReal]
    push_cast
    rfl
  · simp only [hξ, ↓reduceIte]
    have hne_all : ¬ ∀ x ∈ openSubgroup p l, pairing p ξ x = 1 :=
      (pairing_eq_one_iff_mem_openSubgroup p l ξ).not.mpr hξ
    push Not at hne_all
    obtain ⟨y₀, hy₀, hpy₀⟩ := hne_all
    have hshift :
        (∫ x, s.indicator (pairing p ξ) (y₀ + x) ∂(haarMeasure p)) =
          ∫ x, s.indicator (pairing p ξ) x ∂(haarMeasure p) :=
      MeasureTheory.integral_add_left_eq_self (μ := haarMeasure p) (s.indicator (pairing p ξ)) y₀
    have hmul :
        (∫ x, s.indicator (pairing p ξ) (y₀ + x) ∂(haarMeasure p)) =
          pairing p ξ y₀ * ∫ x, s.indicator (pairing p ξ) x ∂(haarMeasure p) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      have hmem : y₀ + x ∈ s ↔ x ∈ s :=
        ⟨fun h ↦ show x ∈ openSubgroup p l from by
            simpa using (openSubgroup p l).sub_mem h hy₀,
          fun h ↦ (openSubgroup p l).add_mem hy₀ h⟩
      by_cases hx : x ∈ s
      · simp [hmem.mpr hx, hx, pairing_add_right]
      · have hny : y₀ + x ∉ s := fun h ↦ hx (hmem.mp h)
        simp [hny, hx]
    have hI : (pairing p ξ y₀ - 1) *
        ∫ x in s, pairing p ξ x ∂(haarMeasure p) = 0 := by
      rw [← integral_indicator hs_meas]
      have heq := hmul.symm.trans hshift
      linear_combination heq
    exact (mul_eq_zero.mp hI).resolve_left (sub_ne_zero.mpr hpy₀)

/-- Exact Haar integral of `pairing p ξ` over any coset `g +ᵥ openSubgroup p l`. -/
theorem setIntegral_vadd_openSubgroup_pairing (ξ g : VilenkinGroup p) (l : ℤ)
    [Decidable (ξ ∈ openSubgroup p (-l))] :
    ∫ x in g +ᵥ (openSubgroup p l : Set (VilenkinGroup p)), pairing p ξ x ∂(haarMeasure p) =
      if ξ ∈ openSubgroup p (-l) then ((p : ℝ) ^ (-l) : ℂ) * pairing p ξ g else 0 := by
  let s : Set (VilenkinGroup p) := openSubgroup p l
  have hs_meas : MeasurableSet s := (openSubgroup p l).isOpen.measurableSet
  have hgs_meas : MeasurableSet (g +ᵥ s) := ((openSubgroup p l).isOpen.vadd g).measurableSet
  rw [← integral_indicator hgs_meas]
  have hshift :=
    (MeasureTheory.integral_add_left_eq_self (μ := haarMeasure p)
      ((g +ᵥ s).indicator (pairing p ξ)) g).symm
  have hind :
      (∫ x, (g +ᵥ s).indicator (pairing p ξ) (g + x) ∂(haarMeasure p)) =
        pairing p ξ g * ∫ x in s, pairing p ξ x ∂(haarMeasure p) := by
    rw [← integral_indicator hs_meas, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ s
    · have hgx : g + x ∈ g +ᵥ s := ⟨x, hx, by simp⟩
      simp [hgx, hx, pairing_add_right]
    · have hngx : g + x ∉ g +ᵥ s := by
        rintro ⟨y, hy, hxy⟩
        dsimp only at hxy
        rw [vadd_eq_add] at hxy
        exact hx (add_left_cancel hxy ▸ hy)
      simp [hngx, hx]
  rw [hshift, hind, setIntegral_openSubgroup_pairing_aux]
  split_ifs with hξ
  · ring
  · simp

/-- Exact Haar integral of `starRingEnd ℂ (pairing p ξ x)` over `g +ᵥ openSubgroup p l`. -/
theorem setIntegral_vadd_openSubgroup_conj_pairing (ξ g : VilenkinGroup p) (l : ℤ)
    [Decidable (ξ ∈ openSubgroup p (-l))] :
    ∫ x in g +ᵥ (openSubgroup p l : Set (VilenkinGroup p)),
        starRingEnd ℂ (pairing p ξ x) ∂(haarMeasure p) =
      if ξ ∈ openSubgroup p (-l) then
        ((p : ℝ) ^ (-l) : ℂ) * starRingEnd ℂ (pairing p ξ g)
      else 0 := by
  classical
  have hcongr :
      (∫ x in g +ᵥ (openSubgroup p l : Set (VilenkinGroup p)),
        starRingEnd ℂ (pairing p ξ x) ∂(haarMeasure p)) =
      ∫ x in g +ᵥ (openSubgroup p l : Set (VilenkinGroup p)), pairing p (-ξ) x ∂(haarMeasure p) :=
    setIntegral_congr_fun ((openSubgroup p l).isOpen.vadd g).measurableSet
      fun x _ ↦ starRingEnd_pairing p ξ x
  rw [hcongr, setIntegral_vadd_openSubgroup_pairing, ← starRingEnd_pairing]
  have hmem : -ξ ∈ openSubgroup p (-l) ↔ ξ ∈ openSubgroup p (-l) :=
    (openSubgroup p (-l)).neg_mem_iff
  by_cases hξ : ξ ∈ openSubgroup p (-l) <;> simp [hξ, hmem]

/-- Exact Haar integral of `pairing p ξ` over `openSubgroup p l`. -/
theorem setIntegral_openSubgroup_pairing (ξ : VilenkinGroup p) (l : ℤ)
    [Decidable (ξ ∈ openSubgroup p (-l))] :
    ∫ x in (openSubgroup p l : Set (VilenkinGroup p)), pairing p ξ x ∂(haarMeasure p) =
      if ξ ∈ openSubgroup p (-l) then ((p : ℝ) ^ (-l) : ℂ) else 0 :=
  setIntegral_openSubgroup_pairing_aux p ξ l

/-- Exact Haar integral of `starRingEnd ℂ (pairing p ξ x)` over `openSubgroup p l`. -/
theorem setIntegral_openSubgroup_conj_pairing (ξ : VilenkinGroup p) (l : ℤ)
    [Decidable (ξ ∈ openSubgroup p (-l))] :
    ∫ x in (openSubgroup p l : Set (VilenkinGroup p)),
        starRingEnd ℂ (pairing p ξ x) ∂(haarMeasure p) =
      if ξ ∈ openSubgroup p (-l) then ((p : ℝ) ^ (-l) : ℂ) else 0 := by
  have h := setIntegral_vadd_openSubgroup_conj_pairing p ξ 0 l
  simpa using h

/-- Dual coset character integral (integrating over `ξ ∈ ζ +ᵥ openSubgroup p (-n)`). -/
theorem setIntegral_vadd_openSubgroup_pairing_left (x ζ : VilenkinGroup p) (n : ℤ)
    [Decidable (x ∈ openSubgroup p n)] :
    ∫ ξ in ζ +ᵥ (openSubgroup p (-n) : Set (VilenkinGroup p)), pairing p ξ x ∂(haarMeasure p) =
      if x ∈ openSubgroup p n then ((p : ℝ) ^ n : ℂ) * pairing p ζ x else 0 := by
  classical
  have hcongr :
      (∫ ξ in ζ +ᵥ (openSubgroup p (-n) : Set (VilenkinGroup p)),
        pairing p ξ x ∂(haarMeasure p)) =
      ∫ ξ in ζ +ᵥ (openSubgroup p (-n) : Set (VilenkinGroup p)), pairing p x ξ ∂(haarMeasure p) :=
    setIntegral_congr_fun ((openSubgroup p (-n)).isOpen.vadd ζ).measurableSet
      fun ξ _ ↦ pairing_comm p ξ x
  rw [hcongr, setIntegral_vadd_openSubgroup_pairing, neg_neg, pairing_comm]
  by_cases hx : x ∈ openSubgroup p n <;> simp [hx]

/-- Dual coset conjugate character integral (integrating over `ξ ∈ ζ +ᵥ openSubgroup p (-n)`). -/
theorem setIntegral_vadd_openSubgroup_conj_pairing_left (x ζ : VilenkinGroup p) (n : ℤ)
    [Decidable (x ∈ openSubgroup p n)] :
    ∫ ξ in ζ +ᵥ (openSubgroup p (-n) : Set (VilenkinGroup p)),
        starRingEnd ℂ (pairing p ξ x) ∂(haarMeasure p) =
      if x ∈ openSubgroup p n then ((p : ℝ) ^ n : ℂ) * starRingEnd ℂ (pairing p ζ x) else 0 := by
  classical
  have hcongr :
      (∫ ξ in ζ +ᵥ (openSubgroup p (-n) : Set (VilenkinGroup p)),
        starRingEnd ℂ (pairing p ξ x) ∂(haarMeasure p)) =
      ∫ ξ in ζ +ᵥ (openSubgroup p (-n) : Set (VilenkinGroup p)),
        starRingEnd ℂ (pairing p x ξ) ∂(haarMeasure p) :=
    setIntegral_congr_fun ((openSubgroup p (-n)).isOpen.vadd ζ).measurableSet
      fun ξ _ ↦ by rw [pairing_comm]
  rw [hcongr, setIntegral_vadd_openSubgroup_conj_pairing, neg_neg, pairing_comm]
  by_cases hx : x ∈ openSubgroup p n <;> simp [hx]

/-- Dual subgroup character integral over `openSubgroup p (-n)`. -/
theorem setIntegral_openSubgroup_neg_pairing_left (x : VilenkinGroup p) (n : ℤ)
    [Decidable (x ∈ openSubgroup p n)] :
    ∫ ξ in (openSubgroup p (-n) : Set (VilenkinGroup p)), pairing p ξ x ∂(haarMeasure p) =
      if x ∈ openSubgroup p n then ((p : ℝ) ^ n : ℂ) else 0 := by
  have h := setIntegral_vadd_openSubgroup_pairing_left p x 0 n
  simpa using h

/-- Dual subgroup conjugate character integral over `openSubgroup p (-n)`. -/
theorem setIntegral_openSubgroup_neg_conj_pairing_left (x : VilenkinGroup p) (n : ℤ)
    [Decidable (x ∈ openSubgroup p n)] :
    ∫ ξ in (openSubgroup p (-n) : Set (VilenkinGroup p)),
        starRingEnd ℂ (pairing p ξ x) ∂(haarMeasure p) =
      if x ∈ openSubgroup p n then ((p : ℝ) ^ n : ℂ) else 0 := by
  have h := setIntegral_vadd_openSubgroup_conj_pairing_left p x 0 n
  simpa using h

end CharacterIntegrals

end PaperLib.VilenkinGroup
