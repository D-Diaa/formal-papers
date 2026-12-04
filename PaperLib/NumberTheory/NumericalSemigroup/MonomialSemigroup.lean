module

public import PaperLib.AlgebraicGeometry.Singularity.WeierstrassSemigroup
public import Mathlib.Order.Int.ConditionallyCompleteOrder

/-!
# Explicit and Combinatorial Monomial Numerical Semigroups

This module formalizes the Pfister–Steenbrink classification of monomial numerical semigroups
`Γ : AddSubmonoid ℕ` (numerical semigroups whose semimodule category / punctual Hilbert scheme
admits a smooth monomial characterization) and establishes the equivalence between the three
explicit parametric families and the shift-union conductor criterion, together with the
two-generator syzygy degree bound for semigroup ideals.

## Main declarations

- `AddSubmonoid.monomialSemigroupTypeI`, `AddSubmonoid.monomialSemigroupTypeII`,
  `AddSubmonoid.monomialSemigroupTypeIII`: the three Pfister–Steenbrink explicit monomial
  numerical semigroup families, together with membership characterizations, numerical-semigroup
  proofs, multiplicities, and exact conductors.
- `AddSubmonoid.IsExplicitMonomialSemigroup`: predicate asserting that `Γ` belongs to one of the
  three explicit families (`Type I`, `Type II`, or `Type III`).
- `AddSubmonoid.shiftUnionConductor`, `AddSubmonoid.IsCombinatorialMonomialSemigroup`: the
  shift-union conductor `c(Γ ∪ (x + Γ))` and the combinatorial monomial semigroup criterion
  requiring `shiftUnionConductor Γ x ≤ k` whenever `x ∉ Γ` and `k ∈ Γ ∩ (x + Γ)`.
- `AddSubmonoid.isExplicitMonomialSemigroup_iff_isCombinatorialMonomialSemigroup`: full
  equivalence between `IsExplicitMonomialSemigroup` and `IsCombinatorialMonomialSemigroup` for
  every proper numerical semigroup `Γ ≠ ⊤`.
- `AddSubmonoid.intShiftUnionConductor`, `AddSubmonoid.intShiftUnionConductor_eq`,
  `AddSubmonoid.natShiftUnionConductor`, `AddSubmonoid.natShiftUnionConductor_eq`: integer and
  natural-number shift-conductor translation formulas under translation by `y : ℤ`.
- `AddSubmonoid.syzygy_two_gen_ge`: Pfister–Steenbrink two-generator syzygy bound `z < σ` for
  elements `z ∈ Γ \ Δ` of a `Γ`-ideal `Δ ⊆ Γ` when `γ₂ < γ₁` in `Δ` satisfy `γ₁ - γ₂ ∉ Γ`.

## References

* G. Pfister and J. H. M. Steenbrink, *Reduced Hilbert schemes for irreducible curve
  singularities*, J. Pure Appl. Algebra 77 (1992), 103–116.
-/

@[expose] public section

namespace AddSubmonoid

section ExplicitMonomialSemigroups

/-- The Pfister–Steenbrink Type I monomial numerical semigroup
`{0, m, 2m, ..., s m} ∪ [s m + b, ∞)` for `1 ≤ b`, `b < m`, and `1 ≤ s` (defaulting to `⊤`
outside this parameter range). -/
def monomialSemigroupTypeI (m s b : ℕ) : AddSubmonoid ℕ :=
  if h : 1 ≤ b ∧ b < m ∧ 1 ≤ s then
    { carrier := {k : ℕ | (∃ i ≤ s, k = i * m) ∨ s * m + b ≤ k}
      zero_mem' := Or.inl ⟨0, Nat.zero_le s, by simp⟩
      add_mem' := by
        rintro a c (⟨i, hi, rfl⟩ | ha) (⟨j, hj, rfl⟩ | hc)
        · by_cases hij : i + j ≤ s
          · exact Or.inl ⟨i + j, hij, by ring⟩
          · refine Or.inr ?_
            have hs1 : s + 1 ≤ i + j := by omega
            have hmul : (s + 1) * m ≤ (i + j) * m := Nat.mul_le_mul_right m hs1
            have hsm : (s + 1) * m = s * m + m := by ring
            have hijm : (i + j) * m = i * m + j * m := by ring
            omega
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
        · exact Or.inr (by omega) }
  else
    ⊤

/-- Definitional unfolding of `AddSubmonoid.monomialSemigroupTypeI`. -/
theorem monomialSemigroupTypeI_def (m s b : ℕ) :
    monomialSemigroupTypeI m s b =
      if h : 1 ≤ b ∧ b < m ∧ 1 ≤ s then
        { carrier := {k : ℕ | (∃ i ≤ s, k = i * m) ∨ s * m + b ≤ k}
          zero_mem' := Or.inl ⟨0, Nat.zero_le s, by simp⟩
          add_mem' := by
            rintro a c (⟨i, _, rfl⟩ | ha) (⟨j, _, rfl⟩ | hc)
            · by_cases hij : i + j ≤ s
              · exact Or.inl ⟨i + j, hij, by ring⟩
              · refine Or.inr ?_
                have hs1 : s + 1 ≤ i + j := by omega
                have hmul : (s + 1) * m ≤ (i + j) * m := Nat.mul_le_mul_right m hs1
                have hsm : (s + 1) * m = s * m + m := by ring
                have hijm : (i + j) * m = i * m + j * m := by ring
                omega
            · exact Or.inr (by omega)
            · exact Or.inr (by omega)
            · exact Or.inr (by omega) }
      else
        ⊤ :=
  rfl

/-- Membership characterization for `monomialSemigroupTypeI` in the valid parameter range. -/
@[simp, grind =]
theorem mem_monomialSemigroupTypeI {m s b k : ℕ} (hb : 1 ≤ b) (hbm : b < m) (hs : 1 ≤ s) :
    k ∈ monomialSemigroupTypeI m s b ↔ (∃ i ≤ s, k = i * m) ∨ s * m + b ≤ k := by
  have h : 1 ≤ b ∧ b < m ∧ 1 ≤ s := ⟨hb, hbm, hs⟩
  rw [monomialSemigroupTypeI_def, dite_eq_left h]
  rfl

/-- Every Type I monomial semigroup in the valid parameter range is a numerical semigroup. -/
theorem isNumericalSemigroup_monomialSemigroupTypeI {m s b : ℕ} (hb : 1 ≤ b) (hbm : b < m)
    (hs : 1 ≤ s) :
    (monomialSemigroupTypeI m s b).IsNumericalSemigroup :=
  (isNumericalSemigroup_iff_exists_bound _).mpr
    ⟨s * m + b, fun _ hk ↦ (mem_monomialSemigroupTypeI hb hbm hs).mpr (Or.inr hk)⟩

/-- Multiplicity of `monomialSemigroupTypeI m s b`. -/
theorem numericalMultiplicity_monomialSemigroupTypeI {m s b : ℕ} (hb : 1 ≤ b) (hbm : b < m)
    (hs : 1 ≤ s) :
    (monomialSemigroupTypeI m s b).numericalMultiplicity = m := by
  have hns := isNumericalSemigroup_monomialSemigroupTypeI hb hbm hs
  apply le_antisymm
  · exact numericalMultiplicity_le
      ((mem_monomialSemigroupTypeI hb hbm hs).mpr (Or.inl ⟨1, hs, by ring⟩)) (by omega)
  · have hm_mem := numericalMultiplicity_mem hns
    have hm_pos := numericalMultiplicity_pos hns
    rw [mem_monomialSemigroupTypeI hb hbm hs] at hm_mem
    rcases hm_mem with ⟨i, hi, heq⟩ | hge
    · rcases eq_or_ne i 0 with rfl | hi0
      · omega
      · have : 1 * m ≤ i * m := Nat.mul_le_mul_right m (Nat.pos_of_ne_zero hi0)
        omega
    · have : 1 * m ≤ s * m := Nat.mul_le_mul_right m hs
      omega

/-- Conductor of `monomialSemigroupTypeI m s b` when `2 ≤ b < m` and `1 ≤ s`. -/
theorem numericalConductor_monomialSemigroupTypeI_of_two_le {m s b : ℕ} (hb : 2 ≤ b) (hbm : b < m)
    (hs : 1 ≤ s) :
    (monomialSemigroupTypeI m s b).numericalConductor = s * m + b := by
  have hb1 : 1 ≤ b := by omega
  have hns := isNumericalSemigroup_monomialSemigroupTypeI hb1 hbm hs
  have hF : (monomialSemigroupTypeI m s b).numericalFrobenius = (s * m + b - 1 : ℕ) := by
    rw [numericalFrobenius_eq_natCast_iff, mem_monomialSemigroupTypeI hb1 hbm hs]
    refine ⟨?_, fun k hk ↦ (mem_monomialSemigroupTypeI hb1 hbm hs).mpr (Or.inr (by omega))⟩
    rintro (⟨i, hi, heq⟩ | hge)
    · have : i * m ≤ s * m := Nat.mul_le_mul_right m hi
      omega
    · omega
  have h1 := numericalFrobenius_add_one (monomialSemigroupTypeI m s b)
  rw [hF] at h1
  omega

/-- Conductor of `monomialSemigroupTypeI m s 1` (which equals `s * m`). -/
theorem numericalConductor_monomialSemigroupTypeI_one {m s : ℕ} (hm : 1 < m) (hs : 1 ≤ s) :
    (monomialSemigroupTypeI m s 1).numericalConductor = s * m := by
  have hns := isNumericalSemigroup_monomialSemigroupTypeI le_rfl hm hs
  have hpos : 0 < s * m := Nat.mul_pos hs (by omega)
  have hF : (monomialSemigroupTypeI m s 1).numericalFrobenius = (s * m - 1 : ℕ) := by
    rw [numericalFrobenius_eq_natCast_iff, mem_monomialSemigroupTypeI le_rfl hm hs]
    refine ⟨?_, fun k hk ↦ (mem_monomialSemigroupTypeI le_rfl hm hs).mpr ?_⟩
    · rintro (⟨i, hi, heq⟩ | hge)
      · rcases lt_or_eq_of_le hi with hlt | rfl
        · have : i * m ≤ (s - 1) * m := Nat.mul_le_mul_right m (by omega)
          have hsub : (s - 1) * m + m = s * m := by
            rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hs]
          omega
        · omega
      · omega
    · rcases eq_or_ne k (s * m) with rfl | hne
      · exact Or.inl ⟨s, le_rfl, rfl⟩
      · exact Or.inr (by omega)
  have h1 := numericalFrobenius_add_one (monomialSemigroupTypeI m s 1)
  rw [hF] at h1
  omega

/-- General conductor formula for `monomialSemigroupTypeI m s b`. -/
theorem numericalConductor_monomialSemigroupTypeI {m s b : ℕ} (hb : 1 ≤ b) (hbm : b < m)
    (hs : 1 ≤ s) :
    (monomialSemigroupTypeI m s b).numericalConductor = if b = 1 then s * m else s * m + b := by
  split_ifs with hb1
  · subst hb1
    exact numericalConductor_monomialSemigroupTypeI_one (by omega) hs
  · exact numericalConductor_monomialSemigroupTypeI_of_two_le (by omega) hbm hs

/-- The Pfister–Steenbrink Type II monomial numerical semigroup
`{0} ∪ [m, m + r - 1] ∪ [m + r + 1, ∞)` for `2 ≤ r` and `r ≤ m - 1` (defaulting to `⊤` outside
this parameter range). -/
def monomialSemigroupTypeII (m r : ℕ) : AddSubmonoid ℕ :=
  if h : 2 ≤ r ∧ r ≤ m - 1 then
    { carrier := {k : ℕ | k = 0 ∨ (m ≤ k ∧ k ≤ m + r - 1) ∨ m + r + 1 ≤ k}
      zero_mem' := Or.inl rfl
      add_mem' := by
        have hm : 3 ≤ m := by omega
        rintro a c (rfl | ha | ha) (rfl | hc | hc) <;>
          first
          | exact Or.inl rfl
          | exact Or.inr (Or.inl (by omega))
          | exact Or.inr (Or.inr (by omega)) }
  else
    ⊤

/-- Definitional unfolding of `AddSubmonoid.monomialSemigroupTypeII`. -/
theorem monomialSemigroupTypeII_def (m r : ℕ) :
    monomialSemigroupTypeII m r =
      if h : 2 ≤ r ∧ r ≤ m - 1 then
        { carrier := {k : ℕ | k = 0 ∨ (m ≤ k ∧ k ≤ m + r - 1) ∨ m + r + 1 ≤ k}
          zero_mem' := Or.inl rfl
          add_mem' := by
            have hm : 3 ≤ m := by omega
            rintro a c (rfl | ha | ha) (rfl | hc | hc) <;>
              first
              | exact Or.inl rfl
              | exact Or.inr (Or.inl (by omega))
              | exact Or.inr (Or.inr (by omega)) }
      else
        ⊤ :=
  rfl

/-- Membership characterization for `monomialSemigroupTypeII` in the valid parameter range. -/
@[simp, grind =]
theorem mem_monomialSemigroupTypeII {m r k : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m - 1) :
    k ∈ monomialSemigroupTypeII m r ↔ k = 0 ∨ (m ≤ k ∧ k ≤ m + r - 1) ∨ m + r + 1 ≤ k := by
  have h : 2 ≤ r ∧ r ≤ m - 1 := ⟨hr, hrm⟩
  rw [monomialSemigroupTypeII_def, dite_eq_left h]
  rfl

/-- Every Type II monomial semigroup in the valid parameter range is a numerical semigroup. -/
theorem isNumericalSemigroup_monomialSemigroupTypeII {m r : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m - 1) :
    (monomialSemigroupTypeII m r).IsNumericalSemigroup :=
  (isNumericalSemigroup_iff_exists_bound _).mpr
    ⟨m + r + 1, fun _ hk ↦ (mem_monomialSemigroupTypeII hr hrm).mpr (Or.inr (Or.inr hk))⟩

/-- Multiplicity of `monomialSemigroupTypeII m r`. -/
theorem numericalMultiplicity_monomialSemigroupTypeII {m r : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m - 1) :
    (monomialSemigroupTypeII m r).numericalMultiplicity = m := by
  have hns := isNumericalSemigroup_monomialSemigroupTypeII hr hrm
  apply le_antisymm
  · exact numericalMultiplicity_le
      ((mem_monomialSemigroupTypeII hr hrm).mpr (Or.inr (Or.inl ⟨le_rfl, by omega⟩))) (by omega)
  · have hm_mem := numericalMultiplicity_mem hns
    have hm_pos := numericalMultiplicity_pos hns
    rw [mem_monomialSemigroupTypeII hr hrm] at hm_mem
    omega

/-- Conductor of `monomialSemigroupTypeII m r` (`m + r + 1`). -/
theorem numericalConductor_monomialSemigroupTypeII {m r : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m - 1) :
    (monomialSemigroupTypeII m r).numericalConductor = m + r + 1 := by
  have hns := isNumericalSemigroup_monomialSemigroupTypeII hr hrm
  have hF : (monomialSemigroupTypeII m r).numericalFrobenius = (m + r : ℕ) := by
    rw [numericalFrobenius_eq_natCast_iff, mem_monomialSemigroupTypeII hr hrm]
    refine ⟨by omega, fun k hk ↦
      (mem_monomialSemigroupTypeII hr hrm).mpr (Or.inr (Or.inr (by omega)))⟩
  have h1 := numericalFrobenius_add_one (monomialSemigroupTypeII m r)
  rw [hF] at h1
  omega

/-- The Pfister–Steenbrink Type III monomial numerical semigroup
`{0, m} ∪ [m + 2, 2m] ∪ [2m + 2, ∞)` for `3 ≤ m` (defaulting to `⊤` for `m < 3`). -/
def monomialSemigroupTypeIII (m : ℕ) : AddSubmonoid ℕ :=
  if hm : 3 ≤ m then
    { carrier := {k : ℕ | k = 0 ∨ k = m ∨ (m + 2 ≤ k ∧ k ≤ 2 * m) ∨ 2 * m + 2 ≤ k}
      zero_mem' := Or.inl rfl
      add_mem' := by
        rintro a c (rfl | rfl | ha | ha) (rfl | rfl | hc | hc) <;>
          first
          | exact Or.inl rfl
          | exact Or.inr (Or.inl (by omega))
          | exact Or.inr (Or.inr (Or.inl (by omega)))
          | exact Or.inr (Or.inr (Or.inr (by omega))) }
  else
    ⊤

/-- Definitional unfolding of `AddSubmonoid.monomialSemigroupTypeIII`. -/
theorem monomialSemigroupTypeIII_def (m : ℕ) :
    monomialSemigroupTypeIII m =
      if hm : 3 ≤ m then
        { carrier := {k : ℕ | k = 0 ∨ k = m ∨ (m + 2 ≤ k ∧ k ≤ 2 * m) ∨ 2 * m + 2 ≤ k}
          zero_mem' := Or.inl rfl
          add_mem' := by
            rintro a c (rfl | rfl | ha | ha) (rfl | rfl | hc | hc) <;>
              first
              | exact Or.inl rfl
              | exact Or.inr (Or.inl (by omega))
              | exact Or.inr (Or.inr (Or.inl (by omega)))
              | exact Or.inr (Or.inr (Or.inr (by omega))) }
      else
        ⊤ :=
  rfl

/-- Membership characterization for `monomialSemigroupTypeIII` when `3 ≤ m`. -/
@[simp, grind =]
theorem mem_monomialSemigroupTypeIII {m k : ℕ} (hm : 3 ≤ m) :
    k ∈ monomialSemigroupTypeIII m ↔
      k = 0 ∨ k = m ∨ (m + 2 ≤ k ∧ k ≤ 2 * m) ∨ 2 * m + 2 ≤ k := by
  rw [monomialSemigroupTypeIII_def, dite_eq_left hm]
  rfl

/-- Every Type III monomial semigroup (`3 ≤ m`) is a numerical semigroup. -/
theorem isNumericalSemigroup_monomialSemigroupTypeIII {m : ℕ} (hm : 3 ≤ m) :
    (monomialSemigroupTypeIII m).IsNumericalSemigroup :=
  (isNumericalSemigroup_iff_exists_bound _).mpr
    ⟨2 * m + 2, fun _ hk ↦ (mem_monomialSemigroupTypeIII hm).mpr (Or.inr (Or.inr (Or.inr hk)))⟩

/-- Multiplicity of `monomialSemigroupTypeIII m`. -/
theorem numericalMultiplicity_monomialSemigroupTypeIII {m : ℕ} (hm : 3 ≤ m) :
    (monomialSemigroupTypeIII m).numericalMultiplicity = m := by
  have hns := isNumericalSemigroup_monomialSemigroupTypeIII hm
  apply le_antisymm
  · exact numericalMultiplicity_le
      ((mem_monomialSemigroupTypeIII hm).mpr (Or.inr (Or.inl rfl))) (by omega)
  · have hm_mem := numericalMultiplicity_mem hns
    have hm_pos := numericalMultiplicity_pos hns
    rw [mem_monomialSemigroupTypeIII hm] at hm_mem
    omega

/-- Conductor of `monomialSemigroupTypeIII m` (`2 * m + 2`). -/
theorem numericalConductor_monomialSemigroupTypeIII {m : ℕ} (hm : 3 ≤ m) :
    (monomialSemigroupTypeIII m).numericalConductor = 2 * m + 2 := by
  have hns := isNumericalSemigroup_monomialSemigroupTypeIII hm
  have hF : (monomialSemigroupTypeIII m).numericalFrobenius = (2 * m + 1 : ℕ) := by
    rw [numericalFrobenius_eq_natCast_iff, mem_monomialSemigroupTypeIII hm]
    refine ⟨by omega, fun k hk ↦
      (mem_monomialSemigroupTypeIII hm).mpr (Or.inr (Or.inr (Or.inr (by omega))))⟩
  have h1 := numericalFrobenius_add_one (monomialSemigroupTypeIII m)
  rw [hF] at h1
  omega

/-- A submonoid `Γ : AddSubmonoid ℕ` is an *explicit monomial semigroup* if it belongs to one of
the three Pfister–Steenbrink parametric families (`Type I`, `Type II`, or `Type III`). -/
def IsExplicitMonomialSemigroup (Γ : AddSubmonoid ℕ) : Prop :=
  (∃ m s b, 1 ≤ b ∧ b < m ∧ 1 ≤ s ∧ Γ = monomialSemigroupTypeI m s b) ∨
  (∃ m r, 2 ≤ r ∧ r ≤ m - 1 ∧ Γ = monomialSemigroupTypeII m r) ∨
  (∃ m, 3 ≤ m ∧ Γ = monomialSemigroupTypeIII m)

/-- Unfolding characterization of `AddSubmonoid.IsExplicitMonomialSemigroup`. -/
@[grind =]
theorem isExplicitMonomialSemigroup_iff (Γ : AddSubmonoid ℕ) :
    Γ.IsExplicitMonomialSemigroup ↔
      (∃ m s b, 1 ≤ b ∧ b < m ∧ 1 ≤ s ∧ Γ = monomialSemigroupTypeI m s b) ∨
      (∃ m r, 2 ≤ r ∧ r ≤ m - 1 ∧ Γ = monomialSemigroupTypeII m r) ∨
      (∃ m, 3 ≤ m ∧ Γ = monomialSemigroupTypeIII m) :=
  Iff.rfl

/-- Every explicit monomial semigroup is a numerical semigroup. -/
theorem IsExplicitMonomialSemigroup.isNumericalSemigroup {Γ : AddSubmonoid ℕ}
    (h : Γ.IsExplicitMonomialSemigroup) : Γ.IsNumericalSemigroup := by
  rcases h with ⟨m, s, b, hb, hbm, hs, rfl⟩ | ⟨m, r, hr, hrm, rfl⟩ | ⟨m, hm, rfl⟩
  · exact isNumericalSemigroup_monomialSemigroupTypeI hb hbm hs
  · exact isNumericalSemigroup_monomialSemigroupTypeII hr hrm
  · exact isNumericalSemigroup_monomialSemigroupTypeIII hm

/-- Every explicit monomial semigroup is proper (`Γ ≠ ⊤`, as `1 ∉ Γ`). -/
theorem IsExplicitMonomialSemigroup.ne_top {Γ : AddSubmonoid ℕ}
    (h : Γ.IsExplicitMonomialSemigroup) : Γ ≠ ⊤ := by
  intro htop
  rcases h with ⟨m, s, b, hb, hbm, hs, rfl⟩ | ⟨m, r, hr, hrm, rfl⟩ | ⟨m, hm, rfl⟩
  · have h1 : (1 : ℕ) ∈ monomialSemigroupTypeI m s b := htop ▸ trivial
    rw [mem_monomialSemigroupTypeI hb hbm hs] at h1
    rcases h1 with ⟨i, hi, heq⟩ | hge
    · rcases eq_or_ne i 0 with rfl | hi0
      · omega
      · have : 1 * m ≤ i * m := Nat.mul_le_mul_right m (Nat.pos_of_ne_zero hi0)
        omega
    · have : 1 * m ≤ s * m := Nat.mul_le_mul_right m hs
      omega
  · have h1 : (1 : ℕ) ∈ monomialSemigroupTypeII m r := htop ▸ trivial
    rw [mem_monomialSemigroupTypeII hr hrm] at h1
    omega
  · have h1 : (1 : ℕ) ∈ monomialSemigroupTypeIII m := htop ▸ trivial
    rw [mem_monomialSemigroupTypeIII hm] at h1
    omega

end ExplicitMonomialSemigroups

section CombinatorialCriterion

/-- The *shift-union conductor* `c(Γ ∪ (x + Γ))`: the least `n : ℕ` such that every `k ≥ n`
belongs to `Γ` or `x + Γ`. -/
noncomputable def shiftUnionConductor (Γ : AddSubmonoid ℕ) (x : ℕ) : ℕ :=
  sInf {n : ℕ | ∀ k ≥ n, k ∈ Γ ∨ ∃ g ∈ Γ, k = x + g}

/-- Definitional unfolding of `AddSubmonoid.shiftUnionConductor`. -/
theorem shiftUnionConductor_def (Γ : AddSubmonoid ℕ) (x : ℕ) :
    shiftUnionConductor Γ x = sInf {n : ℕ | ∀ k ≥ n, k ∈ Γ ∨ ∃ g ∈ Γ, k = x + g} :=
  rfl

/-- For a numerical semigroup `Γ`, every `k ≥ shiftUnionConductor Γ x` belongs to `Γ` or
`x + Γ`. -/
theorem mem_or_exists_add_of_shiftUnionConductor_le {Γ : AddSubmonoid ℕ}
    (hΓ : Γ.IsNumericalSemigroup) {x k : ℕ} (hk : shiftUnionConductor Γ x ≤ k) :
    k ∈ Γ ∨ ∃ g ∈ Γ, k = x + g :=
  Nat.sInf_mem (s := {n : ℕ | ∀ m ≥ n, m ∈ Γ ∨ ∃ g ∈ Γ, m = x + g})
    ⟨Γ.numericalConductor, fun _ hm ↦ Or.inl (mem_of_numericalConductor_le hΓ hm)⟩ k hk

/-- Threshold characterization of `shiftUnionConductor` for a numerical semigroup. -/
theorem shiftUnionConductor_le_iff {Γ : AddSubmonoid ℕ} (hΓ : Γ.IsNumericalSemigroup)
    {x n : ℕ} :
    shiftUnionConductor Γ x ≤ n ↔ ∀ k ≥ n, k ∈ Γ ∨ ∃ g ∈ Γ, k = x + g :=
  ⟨fun hn _ hk ↦ mem_or_exists_add_of_shiftUnionConductor_le hΓ (hn.trans hk),
    fun hn ↦ Nat.sInf_le (s := {m : ℕ | ∀ k ≥ m, k ∈ Γ ∨ ∃ g ∈ Γ, k = x + g}) hn⟩

/-- The shift-union conductor never exceeds the conductor of `Γ`. -/
theorem shiftUnionConductor_le_numericalConductor {Γ : AddSubmonoid ℕ}
    (hΓ : Γ.IsNumericalSemigroup) (x : ℕ) :
    shiftUnionConductor Γ x ≤ Γ.numericalConductor :=
  (shiftUnionConductor_le_iff hΓ).mpr fun _ hk ↦ Or.inl (mem_of_numericalConductor_le hΓ hk)

/-- The Pfister–Steenbrink combinatorial monomial semigroup criterion: `Γ` is a numerical
semigroup such that for every gap `x ∉ Γ` and every `k ∈ Γ ∩ (x + Γ)`, `[k, ∞) ⊆ Γ ∪ (x + Γ)`
(equivalently `shiftUnionConductor Γ x ≤ k`). -/
def IsCombinatorialMonomialSemigroup (Γ : AddSubmonoid ℕ) : Prop :=
  Γ.IsNumericalSemigroup ∧
    ∀ x ∉ Γ, ∀ k ∈ Γ, (∃ g ∈ Γ, k = x + g) → shiftUnionConductor Γ x ≤ k

/-- Unfolding characterization of `AddSubmonoid.IsCombinatorialMonomialSemigroup`. -/
@[grind =]
theorem isCombinatorialMonomialSemigroup_iff (Γ : AddSubmonoid ℕ) :
    Γ.IsCombinatorialMonomialSemigroup ↔
      Γ.IsNumericalSemigroup ∧
        ∀ x ∉ Γ, ∀ k ∈ Γ, (∃ g ∈ Γ, k = x + g) → shiftUnionConductor Γ x ≤ k :=
  Iff.rfl

private theorem isCombinatorial_monomialSemigroupTypeI {m s b : ℕ} (hb : 1 ≤ b) (hbm : b < m)
    (hs : 1 ≤ s) :
    (monomialSemigroupTypeI m s b).IsCombinatorialMonomialSemigroup := by
  have hns := isNumericalSemigroup_monomialSemigroupTypeI hb hbm hs
  refine ⟨hns, fun x hx k hk ⟨g, hg, hkeq⟩ ↦ ?_⟩
  rw [shiftUnionConductor_le_iff hns]
  intro n hn
  rw [mem_monomialSemigroupTypeI hb hbm hs] at hx hk hg
  have hk_ge : s * m + b ≤ k := by
    rcases hg with ⟨j, hj, rfl⟩ | hg_ge
    · rcases hk with ⟨i, hi, hik⟩ | hk_ge
      · exfalso
        apply hx
        by_cases hji : j ≤ i
        · refine Or.inl ⟨i - j, by omega, ?_⟩
          rw [Nat.mul_sub_right_distrib]
          omega
        · have hij1 : i + 1 ≤ j := by omega
          have hmul : (i + 1) * m ≤ j * m := Nat.mul_le_mul_right m hij1
          have him : (i + 1) * m = i * m + m := by ring
          omega
      · exact hk_ge
    · omega
  exact Or.inl ((mem_monomialSemigroupTypeI hb hbm hs).mpr (Or.inr (by omega)))

private theorem isCombinatorial_monomialSemigroupTypeII {m r : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m - 1) :
    (monomialSemigroupTypeII m r).IsCombinatorialMonomialSemigroup := by
  have hns := isNumericalSemigroup_monomialSemigroupTypeII hr hrm
  refine ⟨hns, fun x hx k hk ⟨g, hg, hkeq⟩ ↦ ?_⟩
  rw [shiftUnionConductor_le_iff hns]
  intro n hn
  rw [mem_monomialSemigroupTypeII hr hrm] at hx hk hg
  rcases eq_or_ne g 0 with rfl | hg0
  · rw [add_zero] at hkeq; subst hkeq; exact (hx hk).elim
  have hgm : m ≤ g := by omega
  push Not at hx
  by_cases hxr : x ≤ r
  · by_cases hn_eq : n = m + r
    · subst hn_eq
      refine Or.inr ⟨m + r - x, (mem_monomialSemigroupTypeII hr hrm).mpr ?_, by omega⟩
      exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inl ((mem_monomialSemigroupTypeII hr hrm).mpr (by omega))
  · have hk_ge : m + r + 1 ≤ k := by omega
    exact Or.inl ((mem_monomialSemigroupTypeII hr hrm).mpr (Or.inr (Or.inr (by omega))))

private theorem isCombinatorial_monomialSemigroupTypeIII {m : ℕ} (hm : 3 ≤ m) :
    (monomialSemigroupTypeIII m).IsCombinatorialMonomialSemigroup := by
  have hns := isNumericalSemigroup_monomialSemigroupTypeIII hm
  refine ⟨hns, fun x hx k hk ⟨g, hg, hkeq⟩ ↦ ?_⟩
  rw [shiftUnionConductor_le_iff hns]
  intro n hn
  rw [mem_monomialSemigroupTypeIII hm] at hx hk hg
  rcases eq_or_ne g 0 with rfl | hg0
  · rw [add_zero] at hkeq; subst hkeq; exact (hx hk).elim
  have hgm : m ≤ g := by omega
  by_cases hx_lt : x ≤ m - 1
  · have hk_ge : m + 2 ≤ k := by omega
    by_cases hn_eq : n = 2 * m + 1
    · subst hn_eq
      refine Or.inr ⟨2 * m + 1 - x, (mem_monomialSemigroupTypeIII hm).mpr ?_, by omega⟩
      exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · exact Or.inl ((mem_monomialSemigroupTypeIII hm).mpr (by omega))
  · have hk_ge : 2 * m + 2 ≤ k := by omega
    exact Or.inl ((mem_monomialSemigroupTypeIII hm).mpr (Or.inr (Or.inr (Or.inr (by omega)))))

/-- **Forward direction of the Pfister–Steenbrink theorem**: every explicit monomial semigroup
satisfies the combinatorial shift-union conductor criterion. -/
theorem isCombinatorialMonomialSemigroup_of_isExplicitMonomialSemigroup {Γ : AddSubmonoid ℕ}
    (h : Γ.IsExplicitMonomialSemigroup) : Γ.IsCombinatorialMonomialSemigroup := by
  rcases h with ⟨m, s, b, hb, hbm, hs, rfl⟩ | ⟨m, r, hr, hrm, rfl⟩ | ⟨m, hm, rfl⟩
  · exact isCombinatorial_monomialSemigroupTypeI hb hbm hs
  · exact isCombinatorial_monomialSemigroupTypeII hr hrm
  · exact isCombinatorial_monomialSemigroupTypeIII hm

private lemma nsmul_mem_nat {Γ : AddSubmonoid ℕ} {x : ℕ} (hx : x ∈ Γ) (i : ℕ) : i * x ∈ Γ := by
  simpa [smul_eq_mul] using nsmul_mem hx i

private lemma exists_non_multiple_mem {Γ : AddSubmonoid ℕ} (hns : Γ.IsNumericalSemigroup)
    {m : ℕ} (hm2 : 2 ≤ m) : ∃ a ∈ Γ, a % m ≠ 0 := by
  obtain ⟨c, hc_def⟩ : ∃ c, Γ.numericalConductor = c := ⟨_, rfl⟩
  have hc1 : c + 1 ∈ Γ := mem_of_numericalConductor_le hns (by omega)
  have hc2 : c + 2 ∈ Γ := mem_of_numericalConductor_le hns (by omega)
  by_cases h1 : (c + 1) % m = 0
  · refine ⟨c + 2, hc2, ?_⟩
    have hc2_eq : c + 2 = (c + 1) + 1 := by omega
    rw [hc2_eq, Nat.add_mod, h1, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < m)]
    omega
  · exact ⟨c + 1, hc1, h1⟩

private lemma tail_of_comb_case_s_ge_two {Γ : AddSubmonoid ℕ}
    (hcomb : Γ.IsCombinatorialMonomialSemigroup) {m s b : ℕ} (hmΓ : m ∈ Γ) (hb1 : 1 ≤ b)
    (hbm : b < m) (hs2 : 2 ≤ s) (ha₀ : s * m + b ∈ Γ)
    (hmin : ∀ k ∈ Γ, k < s * m + b → ∃ i ≤ s, k = i * m) :
    ∀ n ≥ s * m + b, n ∈ Γ := by
  have hns := hcomb.1
  have hs1_eq : (s - 1) * m + m = s * m := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have hmb_not : m + b ∉ Γ := by
    intro hmem
    have hlt : m + b < s * m + b := by
      have : 2 * m ≤ s * m := Nat.mul_le_mul_right m hs2
      omega
    obtain ⟨i, _, hi⟩ := hmin (m + b) hmem hlt
    have hmod : (m + b) % m = 0 := hi ▸ Nat.mul_mod_left i m
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hbm] at hmod
    omega
  have hs1m : (s - 1) * m ∈ Γ := nsmul_mem_nat hmΓ (s - 1)
  have hsum : s * m + b = (m + b) + (s - 1) * m := by omega
  have hshift : shiftUnionConductor Γ (m + b) ≤ s * m + b :=
    hcomb.2 (m + b) hmb_not (s * m + b) ha₀ ⟨(s - 1) * m, hs1m, hsum⟩
  by_contra hnot_all
  push Not at hnot_all
  let S_bad := {n : ℕ | s * m + b ≤ n ∧ n ∉ Γ}
  have hne_bad : S_bad.Nonempty := hnot_all
  let n₀ := sInf S_bad
  have hn₀_mem : n₀ ∈ S_bad := Nat.sInf_mem hne_bad
  have hn₀_gt : s * m + b < n₀ := by
    rcases eq_or_lt_of_le hn₀_mem.1 with h | hlt
    · rw [← h] at hn₀_mem; exact (hn₀_mem.2 ha₀).elim
    · exact hlt
  have hcov := mem_or_exists_add_of_shiftUnionConductor_le hns (hshift.trans hn₀_mem.1)
  rcases hcov with hn₀Γ | ⟨g', hg'Γ, hn₀_eq⟩
  · exact hn₀_mem.2 hn₀Γ
  · have hg'_gt : (s - 1) * m < g' := by omega
    have hg'_ge : s * m ≤ g' := by
      by_contra hlt_sm
      have hlt_a₀ : g' < s * m + b := by omega
      obtain ⟨i, _, rfl⟩ := hmin g' hg'Γ hlt_a₀
      by_cases his : i ≤ s - 1
      · have : i * m ≤ (s - 1) * m := Nat.mul_le_mul_right m his
        omega
      · have : s * m ≤ i * m := Nat.mul_le_mul_right m (by omega)
        omega
    let u := b + g'
    have hu_lt : u < n₀ := by omega
    have hu_ge : s * m + b ≤ u := by omega
    have huΓ : u ∈ Γ := by
      by_contra hu_not
      exact (Nat.not_lt_of_ge (Nat.sInf_le (s := S_bad) ⟨hu_ge, hu_not⟩)) hu_lt
    have hn₀_sum : n₀ = u + m := by omega
    exact hn₀_mem.2 (hn₀_sum ▸ Γ.add_mem huΓ hmΓ)

private lemma tail_of_comb_typeII {Γ : AddSubmonoid ℕ} (hcomb : Γ.IsCombinatorialMonomialSemigroup)
    {m r : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m - 1) (hmΓ : m ∈ Γ)
    (hlt_m_not : ∀ y, 0 < y → y < m → y ∉ Γ)
    (hmid : ∀ k, m ≤ k → k ≤ m + r - 1 → k ∈ Γ) (hmr_not : m + r ∉ Γ) :
    ∀ n ≥ m + r + 1, n ∈ Γ := by
  have hns := hcomb.1
  have h1_not : (1 : ℕ) ∉ Γ := hlt_m_not 1 (by omega) (by omega)
  have hm1Γ : m + 1 ∈ Γ := hmid (m + 1) (by omega) (by omega)
  have hshift1 : shiftUnionConductor Γ 1 ≤ m + 1 :=
    hcomb.2 1 h1_not (m + 1) hm1Γ ⟨m, hmΓ, by omega⟩
  have hmr1Γ : m + r + 1 ∈ Γ := by
    have hle1 : shiftUnionConductor Γ 1 ≤ m + r + 1 := by omega
    rcases mem_or_exists_add_of_shiftUnionConductor_le hns hle1 with h | ⟨g, hg, heq⟩
    · exact h
    · have : g = m + r := by omega
      subst this; exact (hmr_not hg).elim
  have hbelow2m : ∀ n, m + r + 1 ≤ n → n ≤ 2 * m - 1 → n ∈ Γ := by
    by_contra hnot
    push Not at hnot
    let S_bad := {n : ℕ | m + r + 1 ≤ n ∧ n ≤ 2 * m - 1 ∧ n ∉ Γ}
    obtain ⟨n₁, hn₁_def⟩ : ∃ n₁, sInf S_bad = n₁ := ⟨_, rfl⟩
    have hn₁ : n₁ ∈ S_bad := hn₁_def ▸ Nat.sInf_mem hnot
    have hn₁_ge1 : m + r + 1 ≤ n₁ := hn₁.1
    have hn₁_le_2m : n₁ ≤ 2 * m - 1 := hn₁.2.1
    have hn₁_not : n₁ ∉ Γ := hn₁.2.2
    have hn₁_ge2 : m + r + 2 ≤ n₁ := by
      rcases eq_or_lt_of_le hn₁_ge1 with rfl | hlt
      · exact (hn₁_not hmr1Γ).elim
      · omega
    have hn₁_predΓ : n₁ - 1 ∈ Γ := by
      by_contra hpred_not
      have hmem_bad : n₁ - 1 ∈ S_bad := ⟨by omega, by omega, hpred_not⟩
      have hle_n₁ : n₁ ≤ n₁ - 1 := hn₁_def ▸ Nat.sInf_le (s := S_bad) (hn₁_def.symm ▸ hmem_bad)
      omega
    obtain ⟨x, hx_def⟩ : ∃ x, n₁ - m - r = x := ⟨_, rfl⟩
    have hx_not : x ∉ Γ := hlt_m_not x (by omega) (by omega)
    have hmr_sub1Γ : m + r - 1 ∈ Γ := hmid (m + r - 1) (by omega) (by omega)
    have hshift_x : shiftUnionConductor Γ x ≤ n₁ - 1 :=
      hcomb.2 x hx_not (n₁ - 1) hn₁_predΓ ⟨m + r - 1, hmr_sub1Γ, by omega⟩
    have hle_x : shiftUnionConductor Γ x ≤ n₁ := by omega
    rcases mem_or_exists_add_of_shiftUnionConductor_le hns hle_x with hn₁Γ | ⟨g', hg'Γ, heq⟩
    · exact hn₁_not hn₁Γ
    · have : g' = m + r := by omega
      subst this; exact hmr_not hg'Γ
  have hblock : ∀ k, 2 * m ≤ k → k ≤ 3 * m - 1 → k ∈ Γ := by
    intro k hk1 hk2
    by_cases hk_a : k ≤ 2 * m + r - 1
    · have hsub : k - m ∈ Γ := hmid (k - m) (by omega) (by omega)
      have : k = m + (k - m) := by omega
      exact this ▸ Γ.add_mem hmΓ hsub
    · by_cases hk_b : k = 2 * m + r
      · subst hk_b
        have hsub : m + r - 1 ∈ Γ := hmid (m + r - 1) (by omega) (by omega)
        have : 2 * m + r = (m + 1) + (m + r - 1) := by omega
        exact this ▸ Γ.add_mem hm1Γ hsub
      · have hsub : k - m ∈ Γ := hbelow2m (k - m) (by omega) (by omega)
        have : k = m + (k - m) := by omega
        exact this ▸ Γ.add_mem hmΓ hsub
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n ≤ 2 * m - 1
    · exact hbelow2m n hn hn1
    · by_cases hn2 : n ≤ 3 * m - 1
      · exact hblock n (by omega) hn2
      · have hprev : n - m ∈ Γ := ih (n - m) (by omega) (by omega)
        have : n = (n - m) + m := by omega
        exact this ▸ Γ.add_mem hprev hmΓ

private lemma tail_of_comb_typeIII {m : ℕ} (hm3 : 3 ≤ m) {Γ : AddSubmonoid ℕ} (hmΓ : m ∈ Γ)
    (hmid : ∀ k, m + 2 ≤ k → k ≤ 2 * m → k ∈ Γ) :
    ∀ n ≥ 2 * m + 2, n ∈ Γ := by
  have hm2Γ : m + 2 ∈ Γ := hmid (m + 2) le_rfl (by omega)
  have hblock : ∀ k, 2 * m + 2 ≤ k → k ≤ 3 * m + 2 → k ∈ Γ := by
    intro k hk1 hk2
    by_cases hk_a : k ≤ 3 * m
    · have hsub : k - m ∈ Γ := hmid (k - m) (by omega) (by omega)
      have : k = m + (k - m) := by omega
      exact this ▸ Γ.add_mem hmΓ hsub
    · have hsub : k - (m + 2) ∈ Γ := hmid (k - (m + 2)) (by omega) (by omega)
      have : k = (m + 2) + (k - (m + 2)) := by omega
      exact this ▸ Γ.add_mem hm2Γ hsub
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n ≤ 3 * m + 2
    · exact hblock n hn hn1
    · have hprev : n - m ∈ Γ := ih (n - m) (by omega) (by omega)
      have : n = (n - m) + m := by omega
      exact this ▸ Γ.add_mem hprev hmΓ

/-- **Reverse direction of the Pfister–Steenbrink theorem**: every proper numerical semigroup
`Γ ≠ ⊤` satisfying the combinatorial shift-union conductor criterion belongs to one of the three
explicit families. -/
theorem isExplicitMonomialSemigroup_of_isCombinatorialMonomialSemigroup {Γ : AddSubmonoid ℕ}
    (hcomb : Γ.IsCombinatorialMonomialSemigroup) (hne : Γ ≠ ⊤) :
    Γ.IsExplicitMonomialSemigroup := by
  have hns := hcomb.1
  obtain ⟨m, hm_def⟩ : ∃ m, Γ.numericalMultiplicity = m := ⟨_, rfl⟩
  have hmΓ : m ∈ Γ := hm_def ▸ numericalMultiplicity_mem hns
  have hm_pos : 0 < m := hm_def ▸ numericalMultiplicity_pos hns
  have hm2 : 2 ≤ m := by
    by_contra hm_lt2
    have hm1 : m = 1 := by omega
    apply hne
    apply top_unique
    intro n _
    simpa [hm1] using nsmul_mem_nat hmΓ n
  have hlt_m_not : ∀ x, 0 < x → x < m → x ∉ Γ := fun x hx0 hxm hxΓ ↦
    (Nat.not_lt_of_ge (hm_def ▸ numericalMultiplicity_le hxΓ hx0)) hxm
  let S_non := {a : ℕ | a ∈ Γ ∧ a % m ≠ 0}
  have hne_non : S_non.Nonempty := exists_non_multiple_mem hns hm2
  obtain ⟨a₀, ha₀_def⟩ : ∃ a₀, sInf S_non = a₀ := ⟨_, rfl⟩
  have ha₀_mem : a₀ ∈ S_non := ha₀_def ▸ Nat.sInf_mem hne_non
  obtain ⟨s, hs_def⟩ : ∃ s, a₀ / m = s := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b, a₀ % m = b := ⟨_, rfl⟩
  have ha₀_eq : a₀ = s * m + b := by
    have hdiv := Nat.div_add_mod a₀ m
    have hms : m * s = s * m := mul_comm m s
    rw [hs_def, hb_def] at hdiv
    omega
  have hb_pos : 1 ≤ b := hb_def ▸ Nat.pos_of_ne_zero ha₀_mem.2
  have hbm : b < m := hb_def ▸ Nat.mod_lt a₀ hm_pos
  have ha₀_ge_m : m ≤ a₀ := hm_def ▸ numericalMultiplicity_le ha₀_mem.1 (by omega)
  have hs_pos : 1 ≤ s := by
    by_contra hs0
    have hs_eq : s = 0 := by omega
    rw [hs_eq, zero_mul, zero_add] at ha₀_eq
    omega
  have ha₀_sm_b : s * m + b ∈ Γ := ha₀_eq ▸ ha₀_mem.1
  have hmin_a₀ : ∀ k ∈ Γ, k < s * m + b → ∃ i ≤ s, k = i * m := by
    intro k hkΓ hlt
    have hk_mod : k % m = 0 := by
      by_contra hmod
      have hle_a₀ : a₀ ≤ k := ha₀_def ▸ Nat.sInf_le (s := S_non) ⟨hkΓ, hmod⟩
      omega
    obtain ⟨q, hq_def⟩ : ∃ q, k / m = q := ⟨_, rfl⟩
    have hdiv : k = q * m := by
      have := Nat.div_add_mod k m
      have hmq : m * q = q * m := mul_comm m q
      rw [hq_def] at this
      omega
    refine ⟨q, ?_, hdiv⟩
    by_contra hgt
    have hmul : (s + 1) * m ≤ q * m := Nat.mul_le_mul_right m (by omega)
    have hsm : (s + 1) * m = s * m + m := by ring
    omega
  by_cases hs2 : 2 ≤ s
  · left
    have hs1_le : 1 ≤ s := by omega
    refine ⟨m, s, b, hb_pos, hbm, hs1_le, ?_⟩
    ext k
    rw [mem_monomialSemigroupTypeI hb_pos hbm hs1_le]
    refine ⟨fun hkΓ ↦ ?_, ?_⟩
    · by_cases hlt : k < s * m + b
      · exact Or.inl (hmin_a₀ k hkΓ hlt)
      · exact Or.inr (by omega)
    · rintro (⟨i, _, rfl⟩ | hge)
      · exact nsmul_mem_nat hmΓ i
      · exact tail_of_comb_case_s_ge_two hcomb hmΓ hb_pos hbm hs2 ha₀_sm_b hmin_a₀ k hge
  · have hs1 : s = 1 := by omega
    have hmbΓ : m + b ∈ Γ := by
      have hsm_eq : s * m + b = m + b := by rw [hs1, one_mul]
      exact hsm_eq ▸ ha₀_sm_b
    have hmin_mb : ∀ k ∈ Γ, k < m + b → k = 0 ∨ k = m := by
      intro k hkΓ hlt
      have hlt' : k < s * m + b := by rw [hs1, one_mul]; exact hlt
      obtain ⟨i, hi, rfl⟩ := hmin_a₀ k hkΓ hlt'
      have : i ≤ 1 := by omega
      interval_cases i <;> simp
    by_cases hall_ge : ∀ n ≥ m + b, n ∈ Γ
    · left
      refine ⟨m, 1, b, hb_pos, hbm, le_rfl, ?_⟩
      ext k
      rw [mem_monomialSemigroupTypeI hb_pos hbm le_rfl]
      refine ⟨fun hkΓ ↦ ?_, ?_⟩
      · by_cases hlt : k < 1 * m + b
        · rcases hmin_mb k hkΓ (by omega) with rfl | rfl
          · exact Or.inl ⟨0, Nat.zero_le 1, by simp⟩
          · exact Or.inl ⟨1, le_rfl, by simp⟩
        · exact Or.inr (by omega)
      · rintro (⟨i, hi, rfl⟩ | hge)
        · exact nsmul_mem_nat hmΓ i
        · exact hall_ge k (by omega)
    · push Not at hall_ge
      let S_gap := {u : ℕ | m + b < u ∧ u ∉ Γ}
      have hne_gap : S_gap.Nonempty := by
        obtain ⟨n, hn_ge, hn_not⟩ := hall_ge
        refine ⟨n, ?_, hn_not⟩
        rcases eq_or_lt_of_le hn_ge with rfl | hlt
        · exact (hn_not hmbΓ).elim
        · exact hlt
      obtain ⟨u₀, hu₀_def⟩ : ∃ u₀, sInf S_gap = u₀ := ⟨_, rfl⟩
      have hu₀_mem : u₀ ∈ S_gap := hu₀_def ▸ Nat.sInf_mem hne_gap
      have hu₀_gt_mb : m + b < u₀ := hu₀_mem.1
      have hu₀_not : u₀ ∉ Γ := hu₀_mem.2
      have hmid_u₀ : ∀ k, m + b ≤ k → k < u₀ → k ∈ Γ := by
        intro k hk1 hk2
        rcases eq_or_lt_of_le hk1 with rfl | hlt
        · exact hmbΓ
        · by_contra hk_not
          have hle_u₀ : u₀ ≤ k := hu₀_def ▸ Nat.sInf_le (s := S_gap) ⟨hlt, hk_not⟩
          omega
      have hu₀_le : u₀ ≤ 2 * m + b := by
        by_contra hgt
        have hsub_gt : m + b < u₀ - m := by omega
        have hsub_not : u₀ - m ∉ Γ := by
          intro hsubΓ
          have : u₀ = (u₀ - m) + m := by omega
          exact hu₀_not (this ▸ Γ.add_mem hsubΓ hmΓ)
        have hmem_gap : u₀ - m ∈ S_gap := ⟨hsub_gt, hsub_not⟩
        have hle_u₀ : u₀ ≤ u₀ - m :=
          hu₀_def ▸ Nat.sInf_le (s := S_gap) (hu₀_def.symm ▸ hmem_gap)
        omega
      have hb_not : b ∉ Γ := hlt_m_not b hb_pos hbm
      have hshift_b : shiftUnionConductor Γ b ≤ m + b :=
        hcomb.2 b hb_not (m + b) hmbΓ ⟨m, hmΓ, by omega⟩
      have hu₀_sub_bΓ : u₀ - b ∈ Γ := by
        have hle_b : shiftUnionConductor Γ b ≤ u₀ := by omega
        rcases mem_or_exists_add_of_shiftUnionConductor_le hns hle_b with h | ⟨g, hg, heq⟩
        · exact (hu₀_not h).elim
        · have : g = u₀ - b := by omega
          exact this ▸ hg
      have hu₀_ge : m + 2 * b ≤ u₀ := by
        by_contra hlt
        rcases hmin_mb (u₀ - b) hu₀_sub_bΓ (by omega) with h0 | hm_eq <;> omega
      have hb_le2 : b ≤ 2 := by
        by_contra hb3
        by_cases hu₀_2m : u₀ ≤ 2 * m
        · let x := u₀ - m - b + 1
          have hx_def : x = u₀ - m - b + 1 := rfl
          have hx_not : x ∉ Γ := hlt_m_not x (by omega) (by omega)
          have hxmΓ : x + m ∈ Γ := hmid_u₀ (x + m) (by omega) (by omega)
          have hshift_x : shiftUnionConductor Γ x ≤ x + m :=
            hcomb.2 x hx_not (x + m) hxmΓ ⟨m, hmΓ, by omega⟩
          have hle_x : shiftUnionConductor Γ x ≤ u₀ := by omega
          rcases mem_or_exists_add_of_shiftUnionConductor_le hns hle_x with h | ⟨g, hg, heq⟩
          · exact (hu₀_not h).elim
          · have hg_eq : g = m + b - 1 := by omega
            rw [hg_eq] at hg
            rcases hmin_mb (m + b - 1) hg (by omega) with h0 | hm_eq <;> omega
        · by_cases hu₀_2m1 : u₀ = 2 * m + 1
          · have hm1_not : m - 1 ∉ Γ := hlt_m_not (m - 1) (by omega) (by omega)
            have h2m1Γ : 2 * m - 1 ∈ Γ := hmid_u₀ (2 * m - 1) (by omega) (by omega)
            have hshift_m1 : shiftUnionConductor Γ (m - 1) ≤ 2 * m - 1 :=
              hcomb.2 (m - 1) hm1_not (2 * m - 1) h2m1Γ ⟨m, hmΓ, by omega⟩
            have hle_m1 : shiftUnionConductor Γ (m - 1) ≤ u₀ := by omega
            rcases mem_or_exists_add_of_shiftUnionConductor_le hns hle_m1 with h | ⟨g, hg, heq⟩
            · exact (hu₀_not h).elim
            · have hg_eq : g = m + 2 := by omega
              rw [hg_eq] at hg
              rcases hmin_mb (m + 2) hg (by omega) with h0 | hm_eq <;> omega
          · have hm1_not : m + 1 ∉ Γ := by
              intro hm1Γ
              rcases hmin_mb (m + 1) hm1Γ (by omega) with h0 | hm_eq <;> omega
            have h2m1Γ : 2 * m + 1 ∈ Γ := hmid_u₀ (2 * m + 1) (by omega) (by omega)
            have hshift_m1 : shiftUnionConductor Γ (m + 1) ≤ 2 * m + 1 :=
              hcomb.2 (m + 1) hm1_not (2 * m + 1) h2m1Γ ⟨m, hmΓ, by omega⟩
            have hle_m1 : shiftUnionConductor Γ (m + 1) ≤ u₀ := by omega
            rcases mem_or_exists_add_of_shiftUnionConductor_le hns hle_m1 with h | ⟨g, hg, heq⟩
            · exact (hu₀_not h).elim
            · rcases hmin_mb g hg (by omega) with h0 | hm_eq <;> omega
      rcases eq_or_ne b 1 with hb1 | hb2
      · subst hb1
        right; left
        let r := u₀ - m
        have hr_def : r = u₀ - m := rfl
        have hr2 : 2 ≤ r := by omega
        have h2m1Γ : 2 * m + 1 ∈ Γ := by
          have : 2 * m + 1 = m + (m + 1) := by omega
          exact this ▸ Γ.add_mem hmΓ hmbΓ
        have hrm : r ≤ m - 1 := by
          have hu₀_ne_2m : u₀ ≠ 2 * m := by
            intro h2m
            have : 2 * m = m + m := by omega
            exact hu₀_not (h2m ▸ (this ▸ Γ.add_mem hmΓ hmΓ))
          have hu₀_ne_2m1 : u₀ ≠ 2 * m + 1 := fun h ↦ hu₀_not (h ▸ h2m1Γ)
          omega
        have hmid_II : ∀ k, m ≤ k → k ≤ m + r - 1 → k ∈ Γ := by
          intro k hk1 hk2
          rcases eq_or_lt_of_le hk1 with rfl | hlt
          · exact hmΓ
          · exact hmid_u₀ k (by omega) (by omega)
        have hmr_not : m + r ∉ Γ := by
          have : m + r = u₀ := by omega
          exact this ▸ hu₀_not
        have htail_II := tail_of_comb_typeII hcomb hr2 hrm hmΓ hlt_m_not hmid_II hmr_not
        refine ⟨m, r, hr2, hrm, ?_⟩
        ext k
        rw [mem_monomialSemigroupTypeII hr2 hrm]
        refine ⟨fun hkΓ ↦ ?_, ?_⟩
        · by_cases hlt : k < m + r
          · rcases lt_or_ge k (m + 1) with hlt1 | hge1
            · rcases hmin_mb k hkΓ (by omega) with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl ⟨le_rfl, by omega⟩)
            · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          · rcases eq_or_lt_of_le (le_of_not_gt hlt) with rfl | hgt
            · exact (hmr_not hkΓ).elim
            · exact Or.inr (Or.inr (by omega))
        · rintro (rfl | ⟨hk1, hk2⟩ | hk3)
          · exact Γ.zero_mem
          · exact hmid_II k hk1 hk2
          · exact htail_II k hk3
      · have hb_eq2 : b = 2 := by omega
        subst hb_eq2
        right; right
        have hm3 : 3 ≤ m := by omega
        have hm1_not : m + 1 ∉ Γ := by
          intro hm1Γ
          rcases hmin_mb (m + 1) hm1Γ (by omega) with h0 | hm_eq <;> omega
        have hu₀_gt_2m : 2 * m < u₀ := by
          by_contra hle_2m
          let x := u₀ - m - 1
          have hx_def : x = u₀ - m - 1 := rfl
          have hx_not : x ∉ Γ := hlt_m_not x (by omega) (by omega)
          have hxmΓ : x + m ∈ Γ := hmid_u₀ (x + m) (by omega) (by omega)
          have hshift_x : shiftUnionConductor Γ x ≤ x + m :=
            hcomb.2 x hx_not (x + m) hxmΓ ⟨m, hmΓ, by omega⟩
          have hle_x : shiftUnionConductor Γ x ≤ u₀ := by omega
          rcases mem_or_exists_add_of_shiftUnionConductor_le hns hle_x with h | ⟨g, hg, heq⟩
          · exact (hu₀_not h).elim
          · have : g = m + 1 := by omega
            subst this; exact hm1_not hg
        have hu₀_eq_2m1 : u₀ = 2 * m + 1 := by
          by_contra hne_2m1
          have h2m1Γ : 2 * m + 1 ∈ Γ := hmid_u₀ (2 * m + 1) (by omega) (by omega)
          have hshift_m1 : shiftUnionConductor Γ (m + 1) ≤ 2 * m + 1 :=
            hcomb.2 (m + 1) hm1_not (2 * m + 1) h2m1Γ ⟨m, hmΓ, by omega⟩
          have hle_m1 : shiftUnionConductor Γ (m + 1) ≤ u₀ := by omega
          rcases mem_or_exists_add_of_shiftUnionConductor_le hns hle_m1 with h | ⟨g, hg, heq⟩
          · exact (hu₀_not h).elim
          · have : g = m + 1 := by omega
            subst this; exact hm1_not hg
        have hmid_III : ∀ k, m + 2 ≤ k → k ≤ 2 * m → k ∈ Γ := fun k hk1 hk2 ↦
          hmid_u₀ k hk1 (by omega)
        have h2m1_not : 2 * m + 1 ∉ Γ := hu₀_eq_2m1 ▸ hu₀_not
        have htail_III := tail_of_comb_typeIII hm3 hmΓ hmid_III
        refine ⟨m, hm3, ?_⟩
        ext k
        rw [mem_monomialSemigroupTypeIII hm3]
        refine ⟨fun hkΓ ↦ ?_, ?_⟩
        · by_cases hlt : k < 2 * m + 1
          · rcases lt_or_ge k (m + 2) with hlt2 | hge2
            · rcases hmin_mb k hkΓ hlt2 with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl ⟨hge2, by omega⟩))
          · rcases eq_or_lt_of_le (le_of_not_gt hlt) with rfl | hgt
            · exact (h2m1_not hkΓ).elim
            · exact Or.inr (Or.inr (Or.inr (by omega)))
        · rintro (rfl | rfl | ⟨hk1, hk2⟩ | hk3)
          · exact Γ.zero_mem
          · exact hmΓ
          · exact hmid_III k hk1 hk2
          · exact htail_III k hk3

/-- **Pfister–Steenbrink classification theorem**: a proper numerical semigroup `Γ ≠ ⊤` is an
explicit monomial semigroup (Type I, II, or III) if and only if it satisfies the combinatorial
shift-union conductor criterion. -/
theorem isExplicitMonomialSemigroup_iff_isCombinatorialMonomialSemigroup
    {Γ : AddSubmonoid ℕ} (hne : Γ ≠ ⊤) :
    Γ.IsExplicitMonomialSemigroup ↔ Γ.IsCombinatorialMonomialSemigroup :=
  ⟨isCombinatorialMonomialSemigroup_of_isExplicitMonomialSemigroup,
    fun h ↦ isExplicitMonomialSemigroup_of_isCombinatorialMonomialSemigroup h hne⟩

end CombinatorialCriterion

section ShiftConductorTranslationAndSyzygy

/-- The integer shift-union conductor of `(Γ + y) ∪ (Γ + x + y)` in `ℤ`. -/
noncomputable def intShiftUnionConductor (Γ : AddSubmonoid ℕ) (x : ℕ) (y : ℤ) : ℤ :=
  sInf {m : ℤ | ∀ k ≥ m, (∃ g ∈ Γ, k = (g : ℤ) + y) ∨ (∃ g ∈ Γ, k = (x : ℤ) + y + (g : ℤ))}

/-- Definitional unfolding of `AddSubmonoid.intShiftUnionConductor`. -/
theorem intShiftUnionConductor_def (Γ : AddSubmonoid ℕ) (x : ℕ) (y : ℤ) :
    intShiftUnionConductor Γ x y =
      sInf {m : ℤ | ∀ k ≥ m, (∃ g ∈ Γ, k = (g : ℤ) + y) ∨ (∃ g ∈ Γ, k = (x : ℤ) + y + (g : ℤ))} :=
  rfl

/-- Translation invariance of the integer shift-union conductor:
`intShiftUnionConductor Γ x y = shiftUnionConductor Γ x + y`. -/
theorem intShiftUnionConductor_eq {Γ : AddSubmonoid ℕ} (hΓ : Γ.IsNumericalSemigroup)
    {x : ℕ} (_hx : x ∉ Γ) (y : ℤ) :
    intShiftUnionConductor Γ x y = (shiftUnionConductor Γ x : ℤ) + y := by
  let S_int : Set ℤ :=
    {m : ℤ | ∀ k ≥ m, (∃ g ∈ Γ, k = (g : ℤ) + y) ∨ (∃ g ∈ Γ, k = (x : ℤ) + y + (g : ℤ))}
  let c₀ := shiftUnionConductor Γ x
  have hc₀_mem : (c₀ : ℤ) + y ∈ S_int := by
    intro k hk
    have hnonneg : 0 ≤ k - y := by omega
    let n := (k - y).toNat
    have hn_cast : (n : ℤ) = k - y := Int.toNat_of_nonneg hnonneg
    have hn_ge : c₀ ≤ n := by omega
    rcases mem_or_exists_add_of_shiftUnionConductor_le hΓ hn_ge with hnΓ | ⟨g, hgΓ, hn_eq⟩
    · exact Or.inl ⟨n, hnΓ, by omega⟩
    · refine Or.inr ⟨g, hgΓ, ?_⟩
      have : (n : ℤ) = (x : ℤ) + (g : ℤ) := by exact_mod_cast hn_eq
      omega
  have hy_lb : ∀ m ∈ S_int, y ≤ m := by
    intro m hm
    rcases hm m le_rfl with ⟨g, _, heq⟩ | ⟨g, _, heq⟩ <;> omega
  have hbdd : BddBelow S_int := ⟨y, hy_lb⟩
  have hne_int : S_int.Nonempty := ⟨(c₀ : ℤ) + y, hc₀_mem⟩
  obtain ⟨m₀, hm₀_def⟩ : ∃ m₀, sInf S_int = m₀ := ⟨_, rfl⟩
  apply le_antisymm
  · exact csInf_le hbdd hc₀_mem
  · rw [intShiftUnionConductor_def]
    change (c₀ : ℤ) + y ≤ sInf S_int
    rw [hm₀_def]
    have hm₀_mem : m₀ ∈ S_int := hm₀_def ▸ Int.csInf_mem hne_int hbdd
    have hm₀_ge_y : y ≤ m₀ := hy_lb m₀ hm₀_mem
    let n₀ := (m₀ - y).toNat
    have hn₀_cast : (n₀ : ℤ) = m₀ - y := Int.toNat_of_nonneg (by omega)
    have hc₀_le : c₀ ≤ n₀ := by
      rw [shiftUnionConductor_le_iff hΓ]
      intro n hn
      have hk_ge : m₀ ≤ (n : ℤ) + y := by omega
      rcases hm₀_mem ((n : ℤ) + y) hk_ge with ⟨g, hgΓ, heq⟩ | ⟨g, hgΓ, heq⟩
      · have : n = g := by omega
        exact Or.inl (this ▸ hgΓ)
      · have : n = x + g := by omega
        exact Or.inr ⟨g, hgΓ, this⟩
    omega

/-- The natural-number shift-union conductor of `((Γ + y) ∪ (Γ + x + y)) ∩ ℕ`. -/
noncomputable def natShiftUnionConductor (Γ : AddSubmonoid ℕ) (x : ℕ) (y : ℤ) : ℕ :=
  sInf {n : ℕ | ∀ k ≥ n, (∃ g ∈ Γ, (k : ℤ) = (g : ℤ) + y) ∨
    (∃ g ∈ Γ, (k : ℤ) = (x : ℤ) + y + (g : ℤ))}

/-- Definitional unfolding of `AddSubmonoid.natShiftUnionConductor`. -/
theorem natShiftUnionConductor_def (Γ : AddSubmonoid ℕ) (x : ℕ) (y : ℤ) :
    natShiftUnionConductor Γ x y =
      sInf {n : ℕ | ∀ k ≥ n, (∃ g ∈ Γ, (k : ℤ) = (g : ℤ) + y) ∨
        (∃ g ∈ Γ, (k : ℤ) = (x : ℤ) + y + (g : ℤ))} :=
  rfl

/-- Translation invariance of the natural-number shift-union conductor whenever
`0 ≤ shiftUnionConductor Γ x + y`. -/
theorem natShiftUnionConductor_eq {Γ : AddSubmonoid ℕ} (hΓ : Γ.IsNumericalSemigroup)
    {x : ℕ} (_hx : x ∉ Γ) {y : ℤ} (hy : 0 ≤ (shiftUnionConductor Γ x : ℤ) + y) :
    natShiftUnionConductor Γ x y = ((shiftUnionConductor Γ x : ℤ) + y).toNat := by
  let T_nat : Set ℕ := {n : ℕ | ∀ k ≥ n, (∃ g ∈ Γ, (k : ℤ) = (g : ℤ) + y) ∨
    (∃ g ∈ Γ, (k : ℤ) = (x : ℤ) + y + (g : ℤ))}
  let c₀ := shiftUnionConductor Γ x
  let t := ((c₀ : ℤ) + y).toNat
  have ht_cast : (t : ℤ) = (c₀ : ℤ) + y := Int.toNat_of_nonneg hy
  have ht_mem : t ∈ T_nat := by
    intro k hk
    have hk_ge : (c₀ : ℤ) + y ≤ (k : ℤ) := by omega
    rcases mem_or_exists_add_of_shiftUnionConductor_le hΓ
      (by omega : c₀ ≤ ((k : ℤ) - y).toNat) with hmΓ | ⟨g, hgΓ, hm_eq⟩
    · refine Or.inl ⟨((k : ℤ) - y).toNat, hmΓ, ?_⟩
      have : (((k : ℤ) - y).toNat : ℤ) = (k : ℤ) - y := Int.toNat_of_nonneg (by omega)
      omega
    · refine Or.inr ⟨g, hgΓ, ?_⟩
      have h1 : (((k : ℤ) - y).toNat : ℤ) = (k : ℤ) - y := Int.toNat_of_nonneg (by omega)
      have h2 : (((k : ℤ) - y).toNat : ℤ) = (x : ℤ) + (g : ℤ) := by exact_mod_cast hm_eq
      omega
  have hne_nat : T_nat.Nonempty := ⟨t, ht_mem⟩
  obtain ⟨n₀, hn₀_def⟩ : ∃ n₀, sInf T_nat = n₀ := ⟨_, rfl⟩
  apply le_antisymm
  · exact Nat.sInf_le ht_mem
  · rw [natShiftUnionConductor_def]
    change t ≤ sInf T_nat
    rw [hn₀_def]
    have hn₀_mem : n₀ ∈ T_nat := hn₀_def ▸ Nat.sInf_mem hne_nat
    have hy_le_n₀ : y ≤ (n₀ : ℤ) := by
      by_cases hy0 : y ≤ 0
      · omega
      · rcases hn₀_mem n₀ le_rfl with ⟨g, _, heq⟩ | ⟨g, _, heq⟩ <;> omega
    let m₀ := ((n₀ : ℤ) - y).toNat
    have hm₀_cast : (m₀ : ℤ) = (n₀ : ℤ) - y := Int.toNat_of_nonneg (by omega)
    have hc₀_le : c₀ ≤ m₀ := by
      rw [shiftUnionConductor_le_iff hΓ]
      intro m hm
      let k := ((m : ℤ) + y).toNat
      have hk_cast : (k : ℤ) = (m : ℤ) + y := Int.toNat_of_nonneg (by omega)
      rcases hn₀_mem k (by omega) with ⟨g, hgΓ, heq⟩ | ⟨g, hgΓ, heq⟩
      · have : m = g := by omega
        exact Or.inl (this ▸ hgΓ)
      · have : m = x + g := by omega
        exact Or.inr ⟨g, hgΓ, this⟩
    omega

/-- Integer-cast form of `natShiftUnionConductor_eq`. -/
theorem natShiftUnionConductor_cast_eq {Γ : AddSubmonoid ℕ} (hΓ : Γ.IsNumericalSemigroup)
    {x : ℕ} (hx : x ∉ Γ) {y : ℤ} (hy : 0 ≤ (shiftUnionConductor Γ x : ℤ) + y) :
    (natShiftUnionConductor Γ x y : ℤ) = (shiftUnionConductor Γ x : ℤ) + y := by
  rw [natShiftUnionConductor_eq hΓ hx hy, Int.toNat_of_nonneg hy]

/-- **Pfister–Steenbrink two-generator syzygy bound**: if `Γ` is a combinatorial monomial
semigroup and `Δ ⊆ Γ` is a `Γ`-ideal (`Δ + Γ ⊆ Δ`) containing `γ₂ < γ₁` with `γ₁ - γ₂ ∉ Γ`, then
every common `Γ`-multiple `σ ∈ (γ₁ + Γ) ∩ (γ₂ + Γ)` exceeds every element `z ∈ Γ \ Δ`. -/
theorem syzygy_two_gen_ge {Γ : AddSubmonoid ℕ} (hΓ : Γ.IsCombinatorialMonomialSemigroup)
    {Δ : Set ℕ} (hΔ_sub : Δ ⊆ (Γ : Set ℕ)) (hΔ_add : ∀ d ∈ Δ, ∀ g ∈ Γ, d + g ∈ Δ)
    {γ₁ γ₂ : ℕ} (hlt : γ₂ < γ₁) (hγ₁ : γ₁ ∈ Δ) (hγ₂ : γ₂ ∈ Δ) (hdiff : γ₁ - γ₂ ∉ Γ)
    {σ : ℕ} (hσ : σ ∈ {n : ℕ | (∃ g₁ ∈ Γ, n = γ₁ + g₁) ∧ (∃ g₂ ∈ Γ, n = γ₂ + g₂)}) :
    ∀ z ∈ (Γ : Set ℕ) \ Δ, z < σ := by
  obtain ⟨⟨g₁, hg₁, hσ₁⟩, ⟨g₂, hg₂, hσ₂⟩⟩ := hσ
  have hγ₁Γ : γ₁ ∈ Γ := hΔ_sub hγ₁
  have _hσΓ : σ ∈ Γ := hσ₁ ▸ Γ.add_mem hγ₁Γ hg₁
  have hg₂_eq : g₂ = (γ₁ - γ₂) + g₁ := by omega
  have hshift : shiftUnionConductor Γ (γ₁ - γ₂) ≤ g₂ :=
    hΓ.2 (γ₁ - γ₂) hdiff g₂ hg₂ ⟨g₁, hg₁, hg₂_eq⟩
  intro z ⟨hzΓ, hzΔ⟩
  by_contra hle
  have hsub_ge : g₂ ≤ z - γ₂ := by omega
  rcases mem_or_exists_add_of_shiftUnionConductor_le hΓ.1 (hshift.trans hsub_ge) with
    hnΓ | ⟨g, hgΓ, hn_eq⟩
  · have hz_eq : z = γ₂ + (z - γ₂) := by omega
    exact hzΔ (hz_eq ▸ hΔ_add γ₂ hγ₂ (z - γ₂) hnΓ)
  · have hz_eq : z = γ₁ + g := by omega
    exact hzΔ (hz_eq ▸ hΔ_add γ₁ hγ₁ g hgΓ)

end ShiftConductorTranslationAndSyzygy

section ConcreteWitnesses

/-- Concrete Type I witness: `monomialSemigroupTypeI 3 2 2 = {0, 3, 6} ∪ [8, ∞)` has conductor `8`
and satisfies `IsCombinatorialMonomialSemigroup`. -/
theorem numericalConductor_monomialSemigroupTypeI_three_two_two :
    (monomialSemigroupTypeI 3 2 2).numericalConductor = 8 :=
  numericalConductor_monomialSemigroupTypeI_of_two_le (by decide) (by decide) (by decide)

/-- Concrete Type II witness: `monomialSemigroupTypeII 4 2 = {0, 4, 5} ∪ [7, ∞)` has conductor `7`
and satisfies `IsCombinatorialMonomialSemigroup`. -/
theorem numericalConductor_monomialSemigroupTypeII_four_two :
    (monomialSemigroupTypeII 4 2).numericalConductor = 7 :=
  numericalConductor_monomialSemigroupTypeII (by decide) (by decide)

/-- Concrete Type III witness: `monomialSemigroupTypeIII 3 = {0, 3, 5, 6} ∪ [8, ∞)` has conductor
`8` and satisfies `IsCombinatorialMonomialSemigroup`. -/
theorem numericalConductor_monomialSemigroupTypeIII_three :
    (monomialSemigroupTypeIII 3).numericalConductor = 8 :=
  numericalConductor_monomialSemigroupTypeIII (by decide)

/-- Non-monomial numerical semigroup counterexample: `⟨4, 6, 9⟩` is a numerical semigroup that is
not a combinatorial (hence not an explicit) monomial semigroup, because `2 ∉ ⟨4, 6, 9⟩` and
`6 = 2 + 4 ∈ ⟨4, 6, 9⟩`, yet `7 ∉ ⟨4, 6, 9⟩ ∪ (2 + ⟨4, 6, 9⟩)`. -/
theorem not_isCombinatorialMonomialSemigroup_closure_four_six_nine :
    ¬ (closure ({4, 6, 9} : Set ℕ)).IsCombinatorialMonomialSemigroup := by
  intro ⟨_, hcomb⟩
  have h4 : (4 : ℕ) ∈ closure ({4, 6, 9} : Set ℕ) := subset_closure (by simp)
  have h6 : (6 : ℕ) ∈ closure ({4, 6, 9} : Set ℕ) := subset_closure (by simp)
  have hmem_iff : ∀ n ∈ closure ({4, 6, 9} : Set ℕ),
      n = 0 ∨ n = 4 ∨ n = 6 ∨ 8 ≤ n := by
    intro n hn
    refine closure_induction (fun x hx ↦ ?_) (Or.inl rfl) (fun _ _ _ _ hx hy ↦ ?_) hn
    · rcases hx with rfl | rfl | rfl <;> omega
    · rcases hx with rfl | rfl | rfl | hx <;> rcases hy with rfl | rfl | rfl | hy <;> omega
  have h2_not : (2 : ℕ) ∉ closure ({4, 6, 9} : Set ℕ) := fun h ↦ by
    have := hmem_iff 2 h; omega
  have hshift := hcomb 2 h2_not 6 h6 ⟨4, h4, rfl⟩
  have hg4 : Nat.setGcd ({4, 6, 9} : Set ℕ) ∣ 4 := Nat.setGcd_dvd_of_mem (by simp)
  have hg9 : Nat.setGcd ({4, 6, 9} : Set ℕ) ∣ 9 := Nat.setGcd_dvd_of_mem (by simp)
  have hgcd : Nat.setGcd ({4, 6, 9} : Set ℕ) = 1 := Nat.dvd_one.mp (Nat.dvd_gcd hg4 hg9)
  have h7 := mem_or_exists_add_of_shiftUnionConductor_le
    ((isNumericalSemigroup_iff_setGcd _).mpr (by rw [Nat.setGcd_closure, hgcd]))
    (by omega : shiftUnionConductor (closure ({4, 6, 9} : Set ℕ)) 2 ≤ 7)
  rcases h7 with h7Γ | ⟨g, hgΓ, hg_eq⟩
  · have := hmem_iff 7 h7Γ; omega
  · have := hmem_iff g hgΓ; omega

end ConcreteWitnesses

end AddSubmonoid
