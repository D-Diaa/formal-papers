module

public import PaperLib.Combinatorics.Additive.RegularBohrSet.AbelianCharFourier
public import PaperLib.Combinatorics.Additive.RegularBohrSet.ArchimedeanPhaseNorm
public import PaperLib.Combinatorics.Additive.RegularBohrSet.BourgainRegularity
public import PaperLib.Combinatorics.Additive.RegularBohrSet.LocalFourierKernel

/-!
# Bourgain Regular Bohr Neighborhoods, Boundary Shift Stability, and Density Increment

This module synthesizes `AbelianCharFourier`, `ArchimedeanPhaseNorm`, `BourgainRegularity`, and
`LocalFourierKernel` into Bourgain's regular Bohr set theory on finite abelian groups `G` under
standard Lean axioms.

## Main declarations

* `bohrSet`, `bohrDim`, `bohrProbMeasure`, `bohrComplexMeasure`, `bohrKernelSubgroup`:
  closed Bohr neighborhoods `B(Γ, ρ)`, effective dimension `max |Γ| 1`, normalized Bohr measures,
  and the zero-radius character-kernel subgroup.
* `shiftedFinset_bohrSet_subset`, `bohrSet_card_lower_bound`, `card_bohrSet_two_mul_le`:
  sumset containment, Dirichlet-Minkowski lower volume bound, and global `4 ^ |Γ|` doubling.
* `bohrVolumeProfile`, `IsRegularBohrSet`, `exists_isRegularBohrSet`: Bourgain regularity and
  unconditional existence of a regular radius `ρ ∈ [ρ₀ / 2, ρ₀]` for every `ρ₀ > 0`.
* `card_bohrSet_outer_shell_le`, `card_bohrSet_inner_shell_le`, `card_bohrSet_symm_annulus_le`,
  `sum_abs_sub_bohrProbMeasure_shift_le`, `norm_kernelConv_bohrComplexMeasure_sub_le`:
  boundary shell estimates and `L¹` / convolution shift stability on regular Bohr sets.
* `bohr_local_fourier_inversion`, `norm_one_sub_kernelFourier_bohrComplexMeasure_le`,
  `exists_regularBohrSet_density_increment`: local Fourier inversion, character phase locking, and
  Bourgain's regular Bohr-translate density increment `+ η ^ 2 / 8`.
* Concrete witnesses on `ZMod 5` and `Fin 2 → ZMod 3` plus `zmod5_not_isRegularBohrSet_one_fifth`.

## References

* J. Bourgain (1999), "On triples in arithmetic progression", *Geom. Funct. Anal.* 9, 968-984.
* T. Tao and V. H. Vu (2006), *Additive Combinatorics*, Cambridge Univ. Press, Ch. 4 and Ch. 10.
-/

@[expose] public section

namespace RegularBohrSet

open scoped BigOperators ComplexConjugate symmDiff

/-!
## 1. Bohr Neighborhoods, Effective Dimension, Kernel Subgroups, and Volume Bounds
-/

section BohrCarrierDefs

/-- The closed Bohr neighborhood `B(Γ, ρ) = {x : G | max_{ψ ∈ Γ} ‖ψ(x)‖_{ℝ/ℤ} ≤ ρ}` associated
with a finite set of complex additive characters `Γ` and radius `ρ : ℝ`. -/
noncomputable def bohrSet {G : Type*} [AddCommGroup G] [Fintype G]
    (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) : Finset G :=
  ArchimedeanPhaseNorm.phaseBall Γ ρ

/-- The effective positive Bohr dimension `max |Γ| 1`, equal to `|Γ|` whenever `Γ` is nonempty and
clamped to `1` when `Γ = ∅` so relative regularity windows `1 / (100 * bohrDim Γ)` stay positive. -/
def bohrDim {G : Type*} [AddCommGroup G] (Γ : Finset (AddChar G ℂ)) : ℕ :=
  max Γ.card 1

/-- Normalized real probability mass function supported uniformly on `bohrSet Γ ρ`. -/
noncomputable def bohrProbMeasure {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) : G → ℝ :=
  LocalFourierKernel.setProbMeasure (bohrSet Γ ρ)

/-- Complex-valued probability kernel supported uniformly on `bohrSet Γ ρ`. -/
noncomputable def bohrComplexMeasure {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) : G → ℂ :=
  LocalFourierKernel.complexProbMeasure (bohrSet Γ ρ)

/-- The additive kernel subgroup `{x : G | ∀ ψ ∈ Γ, ψ x = 1}` cut out as the intersection of the
kernels of all characters in `Γ`. -/
def bohrKernelSubgroup {G : Type*} [AddCommGroup G] (Γ : Finset (AddChar G ℂ)) : AddSubgroup G where
  carrier := {x : G | ∀ ψ ∈ Γ, ψ x = 1}
  zero_mem' := by
    intro ψ _hψ
    exact ψ.map_zero_eq_one
  add_mem' := by
    intro x y hx hy ψ hψ
    rw [ψ.map_add_eq_mul, hx ψ hψ, hy ψ hψ, mul_one]
  neg_mem' := by
    intro x hx ψ hψ
    have hsum : ψ (x + -x) = 1 := by
      rw [add_neg_cancel, ψ.map_zero_eq_one]
    rw [ψ.map_add_eq_mul, hx ψ hψ, one_mul] at hsum
    exact hsum

/-- Scoped classical decidability of membership in `bohrKernelSubgroup Γ`. -/
noncomputable scoped instance instDecidablePredMemBohrKernelSubgroup
    {G : Type*} [AddCommGroup G] (Γ : Finset (AddChar G ℂ)) :
    DecidablePred (· ∈ bohrKernelSubgroup Γ) :=
  Classical.decPred _

/-- Pullback compatibility of the canonical torus phase `addCharPhase` along an additive group
homomorphism `φ : G →+ H`. -/
theorem addCharPhase_compAddMonoidHom
    {G H : Type*} [AddCommGroup G] [Finite G] [AddCommGroup H] [Finite H]
    (ψ : AddChar H ℂ) (φ : G →+ H) (x : G) :
    ArchimedeanPhaseNorm.addCharPhase (ψ.compAddMonoidHom φ) x =
      ArchimedeanPhaseNorm.addCharPhase ψ (φ x) := by
  apply ArchimedeanPhaseNorm.unitTorusHomeo.injective
  apply Subtype.ext
  rw [← ArchimedeanPhaseNorm.apply_eq_unitTorusHomeo_addCharPhase]
  rw [← ArchimedeanPhaseNorm.apply_eq_unitTorusHomeo_addCharPhase]
  rfl

/-- Pullback compatibility of the Archimedean phase norm `charPhaseNorm` along an additive group
homomorphism `φ : G →+ H`. -/
theorem charPhaseNorm_compAddMonoidHom
    {G H : Type*} [AddCommGroup G] [Finite G] [AddCommGroup H] [Finite H]
    (ψ : AddChar H ℂ) (φ : G →+ H) (x : G) :
    ArchimedeanPhaseNorm.charPhaseNorm (ψ.compAddMonoidHom φ) x =
      ArchimedeanPhaseNorm.charPhaseNorm ψ (φ x) := by
  rw [ArchimedeanPhaseNorm.charPhaseNorm_def, ArchimedeanPhaseNorm.charPhaseNorm_def]
  rw [addCharPhase_compAddMonoidHom]

end BohrCarrierDefs

section BohrDimAndKernelAPI

variable {G : Type*} [AddCommGroup G]

/-- Lower bound `1 ≤ bohrDim Γ` for every finite frequency set `Γ`. -/
theorem one_le_bohrDim (Γ : Finset (AddChar G ℂ)) : 1 ≤ bohrDim Γ := le_max_right Γ.card 1

/-- Strict positivity `0 < bohrDim Γ` for every finite frequency set `Γ`. -/
theorem bohrDim_pos (Γ : Finset (AddChar G ℂ)) : 0 < bohrDim Γ :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_bohrDim Γ)

/-- Cardinality comparison `Γ.card ≤ bohrDim Γ`. -/
theorem card_le_bohrDim (Γ : Finset (AddChar G ℂ)) : Γ.card ≤ bohrDim Γ := le_max_left Γ.card 1

/-- On the empty frequency set, `bohrDim ∅ = 1`. -/
@[scoped simp]
theorem bohrDim_empty : bohrDim (∅ : Finset (AddChar G ℂ)) = 1 := by
  unfold bohrDim
  simp

/-- When `Γ` is nonempty, `bohrDim Γ` equals `Γ.card`. -/
theorem bohrDim_of_nonempty {Γ : Finset (AddChar G ℂ)} (hΓ : Γ.Nonempty) : bohrDim Γ = Γ.card :=
  max_eq_left (Finset.one_le_card.mpr hΓ)

/-- Monotonicity of `bohrDim` under frequency-set inclusion `Γ₁ ⊆ Γ₂`. -/
theorem bohrDim_mono {Γ₁ Γ₂ : Finset (AddChar G ℂ)} (hsub : Γ₁ ⊆ Γ₂) : bohrDim Γ₁ ≤ bohrDim Γ₂ :=
  max_le_max_right 1 (Finset.card_le_card hsub)

/-- Inserting one character increases `bohrDim` beyond `Γ.card` by at most `1`. -/
theorem bohrDim_insert_le [DecidableEq (AddChar G ℂ)] (ψ : AddChar G ℂ) (Γ : Finset (AddChar G ℂ)) :
    bohrDim (insert ψ Γ) ≤ Γ.card + 1 :=
  max_le (Finset.card_insert_le ψ Γ) (Nat.le_add_left 1 Γ.card)

/-- Membership characterization for `bohrKernelSubgroup Γ`. -/
@[scoped simp]
theorem mem_bohrKernelSubgroup {Γ : Finset (AddChar G ℂ)} {x : G} :
    x ∈ bohrKernelSubgroup Γ ↔ ∀ ψ ∈ Γ, ψ x = 1 := Iff.rfl

/-- Every character in `Γ` belongs to the subgroup annihilator of `bohrKernelSubgroup Γ`. -/
theorem mem_subgroupAnnihilator_bohrKernelSubgroup
    {Γ : Finset (AddChar G ℂ)} {ψ : AddChar G ℂ} (hψ : ψ ∈ Γ) :
    ψ ∈ AbelianCharFourier.subgroupAnnihilator (bohrKernelSubgroup Γ) := by
  rw [AbelianCharFourier.mem_subgroupAnnihilator]
  intro x hx
  exact hx ψ hψ

end BohrDimAndKernelAPI

section BohrSetFintypeAPI

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Definitional unfolding of `bohrSet Γ ρ` as `ArchimedeanPhaseNorm.phaseBall Γ ρ`. -/
theorem bohrSet_def (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) :
    bohrSet Γ ρ = ArchimedeanPhaseNorm.phaseBall Γ ρ := rfl

/-- Uniform phase-norm membership characterization for `bohrSet Γ ρ`. -/
@[scoped simp]
theorem mem_bohrSet {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} {x : G} :
    x ∈ bohrSet Γ ρ ↔ ArchimedeanPhaseNorm.maxPhaseNorm Γ x ≤ ρ :=
  ArchimedeanPhaseNorm.mem_phaseBall

/-- Coordinatewise character phase-norm characterization of `bohrSet Γ ρ` for `0 ≤ ρ`. -/
theorem mem_bohrSet_iff_forall {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} (hρ : 0 ≤ ρ) {x : G} :
    x ∈ bohrSet Γ ρ ↔ ∀ ψ ∈ Γ, ArchimedeanPhaseNorm.charPhaseNorm ψ x ≤ ρ :=
  ArchimedeanPhaseNorm.mem_phaseBall_iff_forall hρ

/-- The group identity `0 : G` belongs to `bohrSet Γ ρ` whenever `0 ≤ ρ`. -/
theorem zero_mem_bohrSet {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : G) ∈ bohrSet Γ ρ := ArchimedeanPhaseNorm.zero_mem_phaseBall hρ

/-- Every Bohr set of nonnegative radius is nonempty. -/
theorem bohrSet_nonempty {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (bohrSet Γ ρ).Nonempty := ArchimedeanPhaseNorm.phaseBall_nonempty hρ

/-- Strict cardinality positivity `0 < (bohrSet Γ ρ).card` for `0 ≤ ρ`. -/
theorem card_bohrSet_pos {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 < (bohrSet Γ ρ).card := (bohrSet_nonempty hρ).card_pos

/-- Symmetry of Bohr sets under negation: `x ∈ bohrSet Γ ρ → -x ∈ bohrSet Γ ρ`. -/
theorem neg_mem_bohrSet {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} {x : G} (hx : x ∈ bohrSet Γ ρ) :
    -x ∈ bohrSet Γ ρ := ArchimedeanPhaseNorm.neg_mem_phaseBall hx

/-- Negation invariance equivalence `-x ∈ bohrSet Γ ρ ↔ x ∈ bohrSet Γ ρ`. -/
@[scoped simp]
theorem neg_mem_bohrSet_iff {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} {x : G} :
    -x ∈ bohrSet Γ ρ ↔ x ∈ bohrSet Γ ρ :=
  ⟨fun hnx ↦ neg_neg x ▸ neg_mem_bohrSet hnx, neg_mem_bohrSet⟩

/-- Approximate-subgroup sumset containment into `bohrSet Γ (ρ₁ + ρ₂)`. -/
theorem add_mem_bohrSet {Γ : Finset (AddChar G ℂ)} {ρ₁ ρ₂ : ℝ} {x y : G}
    (hx : x ∈ bohrSet Γ ρ₁) (hy : y ∈ bohrSet Γ ρ₂) : x + y ∈ bohrSet Γ (ρ₁ + ρ₂) :=
  ArchimedeanPhaseNorm.add_mem_phaseBall hx hy

/-- Approximate-subgroup difference containment into `bohrSet Γ (ρ₁ + ρ₂)`. -/
theorem sub_mem_bohrSet {Γ : Finset (AddChar G ℂ)} {ρ₁ ρ₂ : ℝ} {x y : G}
    (hx : x ∈ bohrSet Γ ρ₁) (hy : y ∈ bohrSet Γ ρ₂) : x - y ∈ bohrSet Γ (ρ₁ + ρ₂) :=
  ArchimedeanPhaseNorm.sub_mem_phaseBall hx hy

/-- Radius monotonicity: `ρ₁ ≤ ρ₂ → bohrSet Γ ρ₁ ⊆ bohrSet Γ ρ₂`. -/
theorem bohrSet_mono_radius {Γ : Finset (AddChar G ℂ)} {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    bohrSet Γ ρ₁ ⊆ bohrSet Γ ρ₂ := ArchimedeanPhaseNorm.phaseBall_mono_radius hρ

/-- Frequency antitonicity: `Γ₁ ⊆ Γ₂ → bohrSet Γ₂ ρ ⊆ bohrSet Γ₁ ρ`. -/
theorem bohrSet_anti_freq {Γ₁ Γ₂ : Finset (AddChar G ℂ)} (hΓ : Γ₁ ⊆ Γ₂) (ρ : ℝ) :
    bohrSet Γ₂ ρ ⊆ bohrSet Γ₁ ρ := ArchimedeanPhaseNorm.phaseBall_anti_freq hΓ ρ

/-- For radii `1 / 2 ≤ ρ`, `bohrSet Γ ρ` covers the entire ambient group `Finset.univ`. -/
theorem bohrSet_eq_univ_of_half_le {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) :
    bohrSet Γ ρ = Finset.univ := ArchimedeanPhaseNorm.phaseBall_eq_univ_of_half_le hρ

/-- Over the empty frequency set and `0 ≤ ρ`, `bohrSet ∅ ρ` equals `Finset.univ`. -/
theorem bohrSet_empty_freq {ρ : ℝ} (hρ : 0 ≤ ρ) :
    bohrSet (∅ : Finset (AddChar G ℂ)) ρ = Finset.univ :=
  ArchimedeanPhaseNorm.phaseBall_empty_freq hρ

/-- Zero-radius Bohr set characterization: `x ∈ bohrSet Γ 0` if and only if `ψ x = 1` for every
`ψ ∈ Γ`. -/
theorem mem_bohrSet_zero_iff (Γ : Finset (AddChar G ℂ)) (x : G) :
    x ∈ bohrSet Γ 0 ↔ ∀ ψ ∈ Γ, ψ x = 1 := by
  rw [mem_bohrSet]
  constructor
  · intro hle
    have heq : ArchimedeanPhaseNorm.maxPhaseNorm Γ x = 0 :=
      le_antisymm hle (ArchimedeanPhaseNorm.maxPhaseNorm_nonneg Γ x)
    exact (ArchimedeanPhaseNorm.maxPhaseNorm_eq_zero_iff Γ x).mp heq
  · intro hall
    rw [(ArchimedeanPhaseNorm.maxPhaseNorm_eq_zero_iff Γ x).mpr hall]

/-- Exact subgroup identification at `ρ = 0`: `bohrSet Γ 0` coincides with the elements of
`bohrKernelSubgroup Γ`. -/
theorem mem_bohrSet_zero_iff_mem_bohrKernelSubgroup (Γ : Finset (AddChar G ℂ)) (x : G) :
    x ∈ bohrSet Γ 0 ↔ x ∈ bohrKernelSubgroup Γ := by
  rw [mem_bohrSet_zero_iff, mem_bohrKernelSubgroup]

/-- Finite-set identity identifying `bohrSet Γ 0` with the subtype filter of
`bohrKernelSubgroup Γ`. -/
theorem bohrSet_zero_eq_filter_bohrKernelSubgroup
    (Γ : Finset (AddChar G ℂ)) [DecidablePred (· ∈ bohrKernelSubgroup Γ)] :
    bohrSet Γ 0 = Finset.univ.filter (· ∈ bohrKernelSubgroup Γ) := by
  ext x
  rw [Finset.mem_filter, mem_bohrSet_zero_iff_mem_bohrKernelSubgroup]
  simp

/-- **Dirichlet-Minkowski Lower Volume Bound** for Bohr sets (Tao-Vu, Lemma 4.20): for every
`0 < ρ ≤ 1`, `(ρ / 2) ^ Γ.card * |G| ≤ |(bohrSet Γ ρ)|`. -/
theorem bohrSet_card_lower_bound (Γ : Finset (AddChar G ℂ)) {ρ : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    (ρ / 2) ^ Γ.card * (Fintype.card G : ℝ) ≤ ((bohrSet Γ ρ).card : ℝ) :=
  ArchimedeanPhaseNorm.phaseBall_card_lower_bound Γ hρ₀ hρ₁

/-- Effective-dimension form of the Dirichlet-Minkowski lower volume bound: for `0 < ρ ≤ 1`,
`(ρ / 2) ^ bohrDim Γ * |G| ≤ |(bohrSet Γ ρ)|`. -/
theorem bohrSet_card_lower_bound_bohrDim (Γ : Finset (AddChar G ℂ)) {ρ : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    (ρ / 2) ^ bohrDim Γ * (Fintype.card G : ℝ) ≤ ((bohrSet Γ ρ).card : ℝ) := by
  have hpow : (ρ / 2) ^ bohrDim Γ ≤ (ρ / 2) ^ Γ.card :=
    pow_le_pow_of_le_one (by positivity) (by linarith) (card_le_bohrDim Γ)
  exact (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans
    (bohrSet_card_lower_bound Γ hρ₀ hρ₁)

/-- **Global `4 ^ |Γ|` Doubling Bound** for Bohr sets (Tao-Vu, Lemma 4.22): for every `0 ≤ ρ`,
`(bohrSet Γ (2 * ρ)).card ≤ 4 ^ Γ.card * (bohrSet Γ ρ).card`. -/
theorem card_bohrSet_two_mul_le (Γ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (bohrSet Γ (2 * ρ)).card ≤ 4 ^ Γ.card * (bohrSet Γ ρ).card :=
  ArchimedeanPhaseNorm.card_phaseBall_two_mul_le Γ hρ

/-- Real-cast formulation of the global `4 ^ |Γ|` doubling bound for `bohrSet`. -/
theorem real_card_bohrSet_two_mul_le (Γ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((bohrSet Γ (2 * ρ)).card : ℝ) ≤ (4 : ℝ) ^ Γ.card * ((bohrSet Γ ρ).card : ℝ) :=
  ArchimedeanPhaseNorm.real_card_phaseBall_two_mul_le Γ hρ

/-- Effective-dimension `4 ^ bohrDim Γ` doubling bound for `bohrSet` when `0 ≤ ρ`. -/
theorem card_bohrSet_two_mul_le_bohrDim (Γ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (bohrSet Γ (2 * ρ)).card ≤ 4 ^ bohrDim Γ * (bohrSet Γ ρ).card := by
  have hpow : 4 ^ Γ.card ≤ 4 ^ bohrDim Γ :=
    Nat.pow_le_pow_right (by norm_num) (card_le_bohrDim Γ)
  exact (card_bohrSet_two_mul_le Γ hρ).trans (Nat.mul_le_mul_right _ hpow)

end BohrSetFintypeAPI

section BohrMeasuresAndShifts

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Outer-shell shift containment: translating `bohrSet Γ ρ` by any element
`y ∈ bohrSet Γ (κ * ρ)` lands inside `bohrSet Γ ((1 + κ) * ρ)`. -/
theorem shiftedFinset_bohrSet_subset {Γ : Finset (AddChar G ℂ)} {ρ κ : ℝ} {y : G}
    (hy : y ∈ bohrSet Γ (κ * ρ)) :
    LocalFourierKernel.shiftedFinset (bohrSet Γ ρ) y ⊆ bohrSet Γ ((1 + κ) * ρ) := by
  intro x hx
  rw [LocalFourierKernel.mem_shiftedFinset_iff] at hx
  have hsum : (x - y) + y ∈ bohrSet Γ (ρ + κ * ρ) := add_mem_bohrSet hx hy
  have hrad : ρ + κ * ρ = (1 + κ) * ρ := by ring
  rwa [sub_add_cancel, hrad] at hsum

/-- Inner-shell shift containment: translating `bohrSet Γ ((1 - κ) * ρ)` by any element
`y ∈ bohrSet Γ (κ * ρ)` lands inside `bohrSet Γ ρ`. -/
theorem shiftedFinset_bohrSet_inner_subset {Γ : Finset (AddChar G ℂ)} {ρ κ : ℝ} {y : G}
    (hy : y ∈ bohrSet Γ (κ * ρ)) :
    LocalFourierKernel.shiftedFinset (bohrSet Γ ((1 - κ) * ρ)) y ⊆ bohrSet Γ ρ := by
  intro x hx
  rw [LocalFourierKernel.mem_shiftedFinset_iff] at hx
  have hsum : (x - y) + y ∈ bohrSet Γ ((1 - κ) * ρ + κ * ρ) := add_mem_bohrSet hx hy
  have hrad : (1 - κ) * ρ + κ * ρ = ρ := by ring
  rwa [sub_add_cancel, hrad] at hsum

/-- Pointwise nonnegativity of `bohrProbMeasure Γ ρ`. -/
theorem bohrProbMeasure_nonneg (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) (x : G) :
    0 ≤ bohrProbMeasure Γ ρ x := LocalFourierKernel.setProbMeasure_nonneg (bohrSet Γ ρ) x

/-- Pointwise upper bound `bohrProbMeasure Γ ρ x ≤ 1`. -/
theorem bohrProbMeasure_le_one (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) (x : G) :
    bohrProbMeasure Γ ρ x ≤ 1 := LocalFourierKernel.setProbMeasure_le_one (bohrSet Γ ρ) x

/-- The complex norm of `bohrComplexMeasure Γ ρ x` equals `bohrProbMeasure Γ ρ x`. -/
theorem norm_bohrComplexMeasure (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) (x : G) :
    ‖bohrComplexMeasure Γ ρ x‖ = bohrProbMeasure Γ ρ x :=
  LocalFourierKernel.norm_complexProbMeasure (bohrSet Γ ρ) x

/-- Total mass normalization `∑ x : G, bohrProbMeasure Γ ρ x = 1` for `0 ≤ ρ`. -/
theorem sum_bohrProbMeasure (Γ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∑ x : G, bohrProbMeasure Γ ρ x = 1 :=
  LocalFourierKernel.sum_setProbMeasure (bohrSet_nonempty hρ)

/-- Total complex mass normalization `∑ x : G, bohrComplexMeasure Γ ρ x = 1` for `0 ≤ ρ`. -/
theorem sum_bohrComplexMeasure (Γ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∑ x : G, bohrComplexMeasure Γ ρ x = 1 :=
  LocalFourierKernel.sum_complexProbMeasure (bohrSet_nonempty hρ)

end BohrMeasuresAndShifts

/-!
## 2. Clipped Volume Profile, Bourgain Regularity, and Unconditional Existence
-/

section BourgainRegularityAPI

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Monotone clipped Bohr cardinality profile `r ↦ |(bohrSet Γ (max r 0))|`, globally monotone and
strictly positive on all of `ℝ`. -/
noncomputable def bohrVolumeProfile (Γ : Finset (AddChar G ℂ)) (r : ℝ) : ℝ :=
  ((bohrSet Γ (max r 0)).card : ℝ)

/-- For nonnegative radii `0 ≤ r`, `bohrVolumeProfile Γ r` agrees with
`((bohrSet Γ r).card : ℝ)`. -/
theorem bohrVolumeProfile_of_nonneg (Γ : Finset (AddChar G ℂ)) {r : ℝ} (hr : 0 ≤ r) :
    bohrVolumeProfile Γ r = ((bohrSet Γ r).card : ℝ) := by
  rw [bohrVolumeProfile, max_eq_left hr]

/-- For nonpositive radii `r ≤ 0`, `bohrVolumeProfile Γ r` equals `((bohrSet Γ 0).card : ℝ)`. -/
theorem bohrVolumeProfile_of_nonpos (Γ : Finset (AddChar G ℂ)) {r : ℝ} (hr : r ≤ 0) :
    bohrVolumeProfile Γ r = ((bohrSet Γ 0).card : ℝ) := by
  rw [bohrVolumeProfile, max_eq_right hr]

/-- Global monotonicity of `bohrVolumeProfile Γ` on `ℝ`. -/
theorem monotone_bohrVolumeProfile (Γ : Finset (AddChar G ℂ)) :
    Monotone (bohrVolumeProfile Γ) := fun _ _ hr ↦ by
  unfold bohrVolumeProfile
  exact_mod_cast Finset.card_le_card (bohrSet_mono_radius (max_le_max_right 0 hr))

/-- Strict positivity `0 < bohrVolumeProfile Γ r` at every real argument `r : ℝ`. -/
theorem bohrVolumeProfile_pos (Γ : Finset (AddChar G ℂ)) (r : ℝ) :
    0 < bohrVolumeProfile Γ r := by
  unfold bohrVolumeProfile
  exact_mod_cast card_bohrSet_pos (le_max_right r 0)

/-- Global `4 ^ bohrDim Γ` doubling inequality for `bohrVolumeProfile Γ` at nonnegative scales. -/
theorem bohrVolumeProfile_two_mul_le (Γ : Finset (AddChar G ℂ)) {r : ℝ} (hr : 0 ≤ r) :
    bohrVolumeProfile Γ (2 * r) ≤ (4 : ℝ) ^ bohrDim Γ * bohrVolumeProfile Γ r := by
  rw [bohrVolumeProfile_of_nonneg Γ (by linarith), bohrVolumeProfile_of_nonneg Γ hr]
  exact_mod_cast card_bohrSet_two_mul_le_bohrDim Γ hr

/-- **Bourgain Regularity of a Bohr Set** (Bourgain 1999, Tao-Vu, Definition 4.24): a Bohr set
`bohrSet Γ ρ` is regular if `0 < ρ` and for every relative radius perturbation `κ : ℝ` with
`|κ| ≤ 1 / (100 * bohrDim Γ)`, the dilated cardinality deviates by at most
`100 * bohrDim Γ * |κ| * |(bohrSet Γ ρ)|`. -/
def IsRegularBohrSet (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) : Prop :=
  0 < ρ ∧
    ∀ κ : ℝ, |κ| ≤ 1 / (100 * (bohrDim Γ : ℝ)) →
      |((bohrSet Γ ((1 + κ) * ρ)).card : ℝ) - ((bohrSet Γ ρ).card : ℝ)| ≤
        100 * (bohrDim Γ : ℝ) * |κ| * ((bohrSet Γ ρ).card : ℝ)

/-- Positivity of the radius `ρ` of any regular Bohr set. -/
theorem IsRegularBohrSet.rho_pos {Γ : Finset (AddChar G ℂ)} {ρ : ℝ}
    (hreg : IsRegularBohrSet Γ ρ) : 0 < ρ :=
  hreg.1

/-- Direct projection of the two-sided cardinality deviation bound for a regular Bohr set. -/
theorem IsRegularBohrSet.abs_card_sub_le {Γ : Finset (AddChar G ℂ)} {ρ κ : ℝ}
    (hreg : IsRegularBohrSet Γ ρ) (hκ : |κ| ≤ 1 / (100 * (bohrDim Γ : ℝ))) :
    |((bohrSet Γ ((1 + κ) * ρ)).card : ℝ) - ((bohrSet Γ ρ).card : ℝ)| ≤
      100 * (bohrDim Γ : ℝ) * |κ| * ((bohrSet Γ ρ).card : ℝ) :=
  hreg.2 κ hκ

private lemma one_add_kappa_pos_of_abs_le_bohrDim {H : Type*} [AddCommGroup H]
    {Γ : Finset (AddChar H ℂ)} {κ : ℝ} (hκ : |κ| ≤ 1 / (100 * (bohrDim Γ : ℝ))) :
    0 < 1 + κ := by
  have hd : (1 : ℝ) ≤ (bohrDim Γ : ℝ) := Nat.one_le_cast.mpr (one_le_bohrDim Γ)
  have h100 : (100 : ℝ) ≤ 100 * (bohrDim Γ : ℝ) := by linarith
  have hwin : 1 / (100 * (bohrDim Γ : ℝ)) ≤ 1 / 100 :=
    one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100) h100
  have hlo : -(1 / 100) ≤ κ := (abs_le.mp (hκ.trans hwin)).1
  linarith

/-- Exact equivalence bridging `IsRegularBohrSet Γ ρ` to `BourgainRegularity.IsRegularScale` on
the clipped volume profile `bohrVolumeProfile Γ`. -/
theorem isRegularBohrSet_iff_isRegularScale (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) :
    IsRegularBohrSet Γ ρ ↔
      BourgainRegularity.IsRegularScale
        (bohrVolumeProfile Γ)
        (100 * (bohrDim Γ : ℝ))
        (1 / (100 * (bohrDim Γ : ℝ)))
        ρ := by
  have hd_pos : (0 : ℝ) < (bohrDim Γ : ℝ) := Nat.cast_pos.mpr (bohrDim_pos Γ)
  have hδ_pos : (0 : ℝ) < 1 / (100 * (bohrDim Γ : ℝ)) := by positivity
  constructor
  · intro hreg
    refine ⟨hreg.1, hδ_pos, ?_⟩
    intro κ hκ
    have hpert : 0 ≤ (1 + κ) * ρ :=
      mul_nonneg (one_add_kappa_pos_of_abs_le_bohrDim hκ).le hreg.1.le
    rw [bohrVolumeProfile_of_nonneg Γ hpert, bohrVolumeProfile_of_nonneg Γ hreg.1.le]
    exact hreg.2 κ hκ
  · intro hscale
    refine ⟨hscale.1, ?_⟩
    intro κ hκ
    have hpert : 0 ≤ (1 + κ) * ρ :=
      mul_nonneg (one_add_kappa_pos_of_abs_le_bohrDim hκ).le hscale.1.le
    have hstep := hscale.2.2 κ hκ
    rwa [bohrVolumeProfile_of_nonneg Γ hpert,
      bohrVolumeProfile_of_nonneg Γ hscale.1.le] at hstep

/-- **Bourgain's Regular Bohr Set Existence Theorem** (Bourgain 1999, Tao-Vu, Lemma 4.25): for
every finite character set `Γ : Finset (AddChar G ℂ)` and every positive scale `0 < ρ₀`, there
exists a radius `ρ ∈ [ρ₀ / 2, ρ₀]` such that `IsRegularBohrSet Γ ρ`. -/
theorem exists_isRegularBohrSet (Γ : Finset (AddChar G ℂ)) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ ρ ∈ Set.Icc (ρ₀ / 2) ρ₀, IsRegularBohrSet Γ ρ := by
  have hdoub :
      bohrVolumeProfile Γ ρ₀ ≤ (4 : ℝ) ^ bohrDim Γ * bohrVolumeProfile Γ (ρ₀ / 2) := by
    have heq : ρ₀ = 2 * (ρ₀ / 2) := by ring
    conv_lhs => rw [heq]
    exact bohrVolumeProfile_two_mul_le Γ (by linarith)
  obtain ⟨ρ, hρ_mem, hρ_scale⟩ :=
    BourgainRegularity.exists_isRegularScale_of_four_pow_doubling
      (monotone_bohrVolumeProfile Γ)
      hρ₀
      (one_le_bohrDim Γ)
      (bohrVolumeProfile_pos Γ (ρ₀ / 2))
      hdoub
  exact ⟨ρ, hρ_mem, (isRegularBohrSet_iff_isRegularScale Γ ρ).mpr hρ_scale⟩

/-- Combined regular-scale selection and Dirichlet-Minkowski lower volume guarantee: for every
`Γ : Finset (AddChar G ℂ)` and every `0 < ρ₀ ≤ 1`, there exists `ρ ∈ [ρ₀ / 2, ρ₀]` satisfying both
`IsRegularBohrSet Γ ρ` and `(ρ₀ / 4) ^ Γ.card * |G| ≤ |(bohrSet Γ ρ)|`. -/
theorem exists_isRegularBohrSet_with_volume_lower_bound
    (Γ : Finset (AddChar G ℂ)) {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ 1) :
    ∃ ρ ∈ Set.Icc (ρ₀ / 2) ρ₀,
      IsRegularBohrSet Γ ρ ∧
        (ρ₀ / 4) ^ Γ.card * (Fintype.card G : ℝ) ≤ ((bohrSet Γ ρ).card : ℝ) := by
  obtain ⟨ρ, hρ_mem, hρ_reg⟩ := exists_isRegularBohrSet Γ hρ₀_pos
  refine ⟨ρ, hρ_mem, hρ_reg, ?_⟩
  have hpow : (ρ₀ / 4) ^ Γ.card ≤ (ρ / 2) ^ Γ.card :=
    pow_le_pow_left₀ (by positivity) (by linarith [hρ_mem.1]) Γ.card
  exact (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans
    (bohrSet_card_lower_bound Γ hρ_reg.rho_pos (hρ_mem.2.trans hρ₀_le))

/-- Over the empty frequency set `Γ = ∅`, every positive radius `0 < ρ` defines a regular Bohr set
since `bohrSet ∅ r = Finset.univ` for all `0 ≤ r`. -/
theorem isRegularBohrSet_empty {ρ : ℝ} (hρ : 0 < ρ) :
    IsRegularBohrSet (∅ : Finset (AddChar G ℂ)) ρ := by
  refine ⟨hρ, ?_⟩
  intro κ hκ
  have hpert : 0 ≤ (1 + κ) * ρ :=
    mul_nonneg (one_add_kappa_pos_of_abs_le_bohrDim hκ).le hρ.le
  rw [bohrSet_empty_freq hpert, bohrSet_empty_freq hρ.le, sub_self, abs_zero]
  positivity

/-- Large-radius saturation regularity: whenever `50 / 99 ≤ ρ`, both `bohrSet Γ ρ` and every
admissible perturbation `bohrSet Γ ((1 + κ) * ρ)` equal `Finset.univ`, so `IsRegularBohrSet Γ ρ`
holds unconditionally. -/
theorem isRegularBohrSet_of_fifty_div_ninety_nine_le
    (Γ : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 50 / 99 ≤ ρ) :
    IsRegularBohrSet Γ ρ := by
  refine ⟨by linarith, ?_⟩
  intro κ hκ
  have hd : (1 : ℝ) ≤ (bohrDim Γ : ℝ) := Nat.one_le_cast.mpr (one_le_bohrDim Γ)
  have hwin : 1 / (100 * (bohrDim Γ : ℝ)) ≤ 1 / 100 :=
    one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100) (by linarith)
  have hlo : -(1 / 100) ≤ κ := (abs_le.mp (hκ.trans hwin)).1
  have h99 : (99 : ℝ) / 100 ≤ 1 + κ := by linarith
  have hpert_half : 1 / 2 ≤ (1 + κ) * ρ := by
    calc
      (1 : ℝ) / 2 = (99 / 100) * (50 / 99) := by norm_num
      _ ≤ (1 + κ) * ρ := mul_le_mul h99 hρ (by norm_num) (by linarith)
  rw [bohrSet_eq_univ_of_half_le hpert_half, bohrSet_eq_univ_of_half_le (by linarith)]
  rw [sub_self, abs_zero]
  positivity

end BourgainRegularityAPI

/-!
## 3. Boundary Shell Doubling Bounds and `L¹` / Convolution Shift Stability
-/

section BoundaryAndShiftStability

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **Outer Boundary Shell Bound** on a regular Bohr set: for `0 ≤ κ ≤ 1 / (100 * bohrDim Γ)`,
`|(bohrSet Γ ((1 + κ) * ρ) \ bohrSet Γ ρ)| ≤ 100 * bohrDim Γ * κ * |(bohrSet Γ ρ)|`. -/
theorem card_bohrSet_outer_shell_le {Γ : Finset (AddChar G ℂ)} {ρ κ : ℝ}
    (hreg : IsRegularBohrSet Γ ρ) (hκ₀ : 0 ≤ κ)
    (hκ : κ ≤ 1 / (100 * (bohrDim Γ : ℝ))) :
    ((bohrSet Γ ((1 + κ) * ρ) \ bohrSet Γ ρ).card : ℝ) ≤
      100 * (bohrDim Γ : ℝ) * κ * ((bohrSet Γ ρ).card : ℝ) := by
  have hrad : ρ ≤ (1 + κ) * ρ := by
    have hpos : 0 < ρ := hreg.rho_pos
    nlinarith
  have hcard :
      ((bohrSet Γ ((1 + κ) * ρ) \ bohrSet Γ ρ).card : ℝ) + ((bohrSet Γ ρ).card : ℝ) =
        ((bohrSet Γ ((1 + κ) * ρ)).card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (bohrSet_mono_radius hrad)
  have habs_κ : |κ| = κ := abs_of_nonneg hκ₀
  have hκ_abs : |κ| ≤ 1 / (100 * (bohrDim Γ : ℝ)) := by
    rw [habs_κ]
    exact hκ
  have hdev := hreg.abs_card_sub_le hκ_abs
  rw [habs_κ] at hdev
  have hle_abs := le_abs_self (((bohrSet Γ ((1 + κ) * ρ)).card : ℝ) - ((bohrSet Γ ρ).card : ℝ))
  linarith

/-- **Inner Boundary Shell Bound** on a regular Bohr set: for `0 ≤ κ ≤ 1 / (100 * bohrDim Γ)`,
`|(bohrSet Γ ρ \ bohrSet Γ ((1 - κ) * ρ))| ≤ 100 * bohrDim Γ * κ * |(bohrSet Γ ρ)|`. -/
theorem card_bohrSet_inner_shell_le {Γ : Finset (AddChar G ℂ)} {ρ κ : ℝ}
    (hreg : IsRegularBohrSet Γ ρ) (hκ₀ : 0 ≤ κ)
    (hκ : κ ≤ 1 / (100 * (bohrDim Γ : ℝ))) :
    ((bohrSet Γ ρ \ bohrSet Γ ((1 - κ) * ρ)).card : ℝ) ≤
      100 * (bohrDim Γ : ℝ) * κ * ((bohrSet Γ ρ).card : ℝ) := by
  have hrad : (1 - κ) * ρ ≤ ρ := by
    have hpos : 0 < ρ := hreg.rho_pos
    nlinarith
  have hcard :
      ((bohrSet Γ ρ \ bohrSet Γ ((1 - κ) * ρ)).card : ℝ) +
          ((bohrSet Γ ((1 - κ) * ρ)).card : ℝ) =
        ((bohrSet Γ ρ).card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (bohrSet_mono_radius hrad)
  have habs_neg : |-κ| = κ := by
    rw [abs_neg]
    exact abs_of_nonneg hκ₀
  have hneg_le : |-κ| ≤ 1 / (100 * (bohrDim Γ : ℝ)) := by
    rw [habs_neg]
    exact hκ
  have hdev := hreg.abs_card_sub_le hneg_le
  have harg : (1 + -κ) * ρ = (1 - κ) * ρ := by ring
  rw [harg, habs_neg] at hdev
  have hneg_abs := neg_le_abs (((bohrSet Γ ((1 - κ) * ρ)).card : ℝ) - ((bohrSet Γ ρ).card : ℝ))
  linarith

/-- **Symmetric Annulus Shell Bound** on a regular Bohr set: for `0 ≤ κ ≤ 1 / (100 * bohrDim Γ)`,
`|(bohrSet Γ ((1 + κ) * ρ) \ bohrSet Γ ((1 - κ) * ρ))| ≤ 200 * bohrDim Γ * κ * |(bohrSet Γ ρ)|`. -/
theorem card_bohrSet_symm_annulus_le {Γ : Finset (AddChar G ℂ)} {ρ κ : ℝ}
    (hreg : IsRegularBohrSet Γ ρ) (hκ₀ : 0 ≤ κ)
    (hκ : κ ≤ 1 / (100 * (bohrDim Γ : ℝ))) :
    ((bohrSet Γ ((1 + κ) * ρ) \ bohrSet Γ ((1 - κ) * ρ)).card : ℝ) ≤
      200 * (bohrDim Γ : ℝ) * κ * ((bohrSet Γ ρ).card : ℝ) := by
  have hpos : 0 < ρ := hreg.rho_pos
  have hsub_in : bohrSet Γ ((1 - κ) * ρ) ⊆ bohrSet Γ ρ := bohrSet_mono_radius (by nlinarith)
  have hsub_out : bohrSet Γ ρ ⊆ bohrSet Γ ((1 + κ) * ρ) := bohrSet_mono_radius (by nlinarith)
  have hcard_full :
      ((bohrSet Γ ((1 + κ) * ρ) \ bohrSet Γ ((1 - κ) * ρ)).card : ℝ) +
          ((bohrSet Γ ((1 - κ) * ρ)).card : ℝ) =
        ((bohrSet Γ ((1 + κ) * ρ)).card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (hsub_in.trans hsub_out)
  have hcard_in :
      ((bohrSet Γ ρ \ bohrSet Γ ((1 - κ) * ρ)).card : ℝ) +
          ((bohrSet Γ ((1 - κ) * ρ)).card : ℝ) =
        ((bohrSet Γ ρ).card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub_in
  have hcard_out :
      ((bohrSet Γ ((1 + κ) * ρ) \ bohrSet Γ ρ).card : ℝ) +
          ((bohrSet Γ ρ).card : ℝ) =
        ((bohrSet Γ ((1 + κ) * ρ)).card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub_out
  have hout := card_bohrSet_outer_shell_le hreg hκ₀ hκ
  have hin := card_bohrSet_inner_shell_le hreg hκ₀ hκ
  linarith

/-- **`L¹` Probability-Measure Shift Stability on a Regular Bohr Set**: if `IsRegularBohrSet Γ ρ`,
`0 ≤ κ ≤ 1 / (100 * bohrDim Γ)`, and `y ∈ bohrSet Γ (κ * ρ)`, then
`∑ x : G, |bohrProbMeasure Γ ρ (x - y) - bohrProbMeasure Γ ρ x| ≤ 200 * bohrDim Γ * κ`. -/
theorem sum_abs_sub_bohrProbMeasure_shift_le {Γ : Finset (AddChar G ℂ)} {ρ κ : ℝ}
    (hreg : IsRegularBohrSet Γ ρ) (hκ₀ : 0 ≤ κ)
    (hκ : κ ≤ 1 / (100 * (bohrDim Γ : ℝ)))
    {y : G} (hy : y ∈ bohrSet Γ (κ * ρ)) :
    ∑ x : G, |bohrProbMeasure Γ ρ (x - y) - bohrProbMeasure Γ ρ x| ≤
      200 * (bohrDim Γ : ℝ) * κ := by
  have hpos : 0 < ρ := hreg.rho_pos
  have hS : (bohrSet Γ ρ).Nonempty := bohrSet_nonempty hpos.le
  have hS_sub : bohrSet Γ ρ ⊆ bohrSet Γ ((1 + κ) * ρ) := bohrSet_mono_radius (by nlinarith)
  have hl1 :=
    LocalFourierKernel.sum_abs_sub_setProbMeasure_le_outer_sdiff hS hS_sub
      (shiftedFinset_bohrSet_subset hy)
  have hshell := card_bohrSet_outer_shell_le hreg hκ₀ hκ
  have hcard_pos : (0 : ℝ) < ((bohrSet Γ ρ).card : ℝ) := by exact_mod_cast hS.card_pos
  have hdiv :
      2 * ((bohrSet Γ ((1 + κ) * ρ) \ bohrSet Γ ρ).card : ℝ) /
          ((bohrSet Γ ρ).card : ℝ) ≤
        200 * (bohrDim Γ : ℝ) * κ := by
    rw [div_le_iff₀ hcard_pos]
    linarith
  exact hl1.trans hdiv

/-- Symmetric `+ y` form of the `L¹` probability-measure shift bound on a regular Bohr set. -/
theorem sum_abs_sub_bohrProbMeasure_add_le {Γ : Finset (AddChar G ℂ)} {ρ κ : ℝ}
    (hreg : IsRegularBohrSet Γ ρ) (hκ₀ : 0 ≤ κ)
    (hκ : κ ≤ 1 / (100 * (bohrDim Γ : ℝ)))
    {y : G} (hy : y ∈ bohrSet Γ (κ * ρ)) :
    ∑ x : G, |bohrProbMeasure Γ ρ (x + y) - bohrProbMeasure Γ ρ x| ≤
      200 * (bohrDim Γ : ℝ) * κ := by
  have hstep := sum_abs_sub_bohrProbMeasure_shift_le hreg hκ₀ hκ (neg_mem_bohrSet hy)
  simpa only [sub_neg_eq_add] using hstep

private lemma kernelConv_sub_shift_eq_sum {H : Type*} [AddCommGroup H] [Fintype H]
    (f ν : H → ℂ) (y z : H) :
    LocalFourierKernel.kernelConv f ν (z - y) = ∑ x : H, f (z - x) * ν (x - y) := by
  change (∑ u : H, f ((z - y) - u) * ν u) = ∑ x : H, f (z - x) * ν (x - y)
  refine (Fintype.sum_equiv (Equiv.subRight y) _ _ ?_).symm
  intro x
  simp only [Equiv.subRight_apply]
  have hsub : z - y - (x - y) = z - x := by abel
  rw [hsub]

/-- **Bounded-Function Bohr Convolution Shift Stability**: if `IsRegularBohrSet Γ ρ`,
`0 ≤ κ ≤ 1 / (100 * bohrDim Γ)`, `‖f x‖ ≤ M` for all `x : G`, and `y ∈ bohrSet Γ (κ * ρ)`, then
shifting the evaluation point of `kernelConv f (bohrComplexMeasure Γ ρ)` by `-y` changes its
value by at most `200 * M * bohrDim Γ * κ`. -/
theorem norm_kernelConv_bohrComplexMeasure_sub_le {Γ : Finset (AddChar G ℂ)} {ρ κ M : ℝ}
    (hreg : IsRegularBohrSet Γ ρ) (hκ₀ : 0 ≤ κ)
    (hκ : κ ≤ 1 / (100 * (bohrDim Γ : ℝ)))
    {f : G → ℂ} (hf : ∀ x : G, ‖f x‖ ≤ M)
    {y : G} (hy : y ∈ bohrSet Γ (κ * ρ)) (z : G) :
    ‖LocalFourierKernel.kernelConv f (bohrComplexMeasure Γ ρ) (z - y) -
        LocalFourierKernel.kernelConv f (bohrComplexMeasure Γ ρ) z‖ ≤
      200 * M * (bohrDim Γ : ℝ) * κ := by
  have hM : 0 ≤ M := (norm_nonneg (f 0)).trans (hf 0)
  rw [kernelConv_sub_shift_eq_sum f (bohrComplexMeasure Γ ρ) y z]
  change ‖(∑ x : G, f (z - x) * LocalFourierKernel.complexProbMeasure (bohrSet Γ ρ) (x - y)) -
      (∑ x : G, f (z - x) * LocalFourierKernel.complexProbMeasure (bohrSet Γ ρ) x)‖ ≤
    200 * M * (bohrDim Γ : ℝ) * κ
  have hlip :=
    LocalFourierKernel.norm_sum_mul_complexProbMeasure_shift_sub_le hf (bohrSet Γ ρ) y z
  have hl1 := sum_abs_sub_bohrProbMeasure_shift_le hreg hκ₀ hκ hy
  unfold bohrProbMeasure at hl1
  have hmul := mul_le_mul_of_nonneg_left hl1 hM
  refine hlip.trans ?_
  linarith

/-- Additive `+ y` form of bounded-function Bohr convolution stability on a regular Bohr set. -/
theorem norm_kernelConv_bohrComplexMeasure_add_le {Γ : Finset (AddChar G ℂ)} {ρ κ M : ℝ}
    (hreg : IsRegularBohrSet Γ ρ) (hκ₀ : 0 ≤ κ)
    (hκ : κ ≤ 1 / (100 * (bohrDim Γ : ℝ)))
    {f : G → ℂ} (hf : ∀ x : G, ‖f x‖ ≤ M)
    {y : G} (hy : y ∈ bohrSet Γ (κ * ρ)) (z : G) :
    ‖LocalFourierKernel.kernelConv f (bohrComplexMeasure Γ ρ) (z + y) -
        LocalFourierKernel.kernelConv f (bohrComplexMeasure Γ ρ) z‖ ≤
      200 * M * (bohrDim Γ : ℝ) * κ := by
  have hstep := norm_kernelConv_bohrComplexMeasure_sub_le hreg hκ₀ hκ hf (neg_mem_bohrSet hy) z
  simpa only [sub_neg_eq_add] using hstep

/-- **Local Translate Density Stability on a Regular Bohr Set**: for any subset `A : Finset G`
and any small shift `y ∈ bohrSet Γ (κ * ρ)` with `0 ≤ κ ≤ 1 / (100 * bohrDim Γ)`,
`|localDensity A (bohrSet Γ ρ) (z + y) - localDensity A (bohrSet Γ ρ) z| ≤ 200 * bohrDim Γ * κ`. -/
theorem abs_localDensity_bohrSet_shift_sub_le {Γ : Finset (AddChar G ℂ)} {ρ κ : ℝ}
    (hreg : IsRegularBohrSet Γ ρ) (hκ₀ : 0 ≤ κ)
    (hκ : κ ≤ 1 / (100 * (bohrDim Γ : ℝ)))
    (A : Finset G) {y : G} (hy : y ∈ bohrSet Γ (κ * ρ)) (z : G) :
    |LocalFourierKernel.localDensity A (bohrSet Γ ρ) (z + y) -
        LocalFourierKernel.localDensity A (bohrSet Γ ρ) z| ≤
      200 * (bohrDim Γ : ℝ) * κ := by
  have hreindex :
      LocalFourierKernel.localDensity A (bohrSet Γ ρ) (z + y) =
        ∑ x : G, (if z + x ∈ A then (1 : ℝ) else 0) * bohrProbMeasure Γ ρ (x - y) := by
    change (∑ u : G, (if (z + y) + u ∈ A then (1 : ℝ) else 0) * bohrProbMeasure Γ ρ u) =
      ∑ x : G, (if z + x ∈ A then (1 : ℝ) else 0) * bohrProbMeasure Γ ρ (x - y)
    refine (Fintype.sum_equiv (Equiv.subRight y) _ _ ?_).symm
    intro x
    simp only [Equiv.subRight_apply]
    have hadd : (z + y) + (x - y) = z + x := by abel
    rw [hadd]
  rw [hreindex]
  change |(∑ x : G, (if z + x ∈ A then (1 : ℝ) else 0) * bohrProbMeasure Γ ρ (x - y)) -
      ∑ x : G, (if z + x ∈ A then (1 : ℝ) else 0) * bohrProbMeasure Γ ρ x| ≤
    200 * (bohrDim Γ : ℝ) * κ
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ Finset.univ).trans ?_
  have hterm :
      ∀ x : G,
        |(if z + x ∈ A then (1 : ℝ) else 0) * bohrProbMeasure Γ ρ (x - y) -
            (if z + x ∈ A then (1 : ℝ) else 0) * bohrProbMeasure Γ ρ x| ≤
          |bohrProbMeasure Γ ρ (x - y) - bohrProbMeasure Γ ρ x| := by
    intro x
    rw [← mul_sub, abs_mul]
    split_ifs
    · rw [abs_one, one_mul]
    · rw [abs_zero, zero_mul]
      exact abs_nonneg _
  exact (Finset.sum_le_sum fun x _ ↦ hterm x).trans
    (sum_abs_sub_bohrProbMeasure_shift_le hreg hκ₀ hκ hy)

end BoundaryAndShiftStability

/-!
## 4. Local Fourier Inversion, Character Phase Locking, and Bohr-Translate Density Increment
-/

section FourierCompat

/-- Exact definitional compatibility between `LocalFourierKernel.groupFourier` and
`AbelianCharFourier.fourierCoeff` on any finite abelian group `G`. -/
theorem groupFourier_eq_fourierCoeff (G : Type*) [AddCommGroup G] [Fintype G] :
    LocalFourierKernel.groupFourier (G := G) =
      AbelianCharFourier.fourierCoeff (G := G) :=
  rfl

/-- Pointwise compatibility
`LocalFourierKernel.groupFourier f ψ = AbelianCharFourier.fourierCoeff f ψ`. -/
@[scoped simp]
theorem groupFourier_apply_eq_fourierCoeff {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (ψ : AddChar G ℂ) :
    LocalFourierKernel.groupFourier f ψ = AbelianCharFourier.fourierCoeff f ψ :=
  rfl

end FourierCompat

section LocalFourierAndDensityIncrement

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **Bohr Convolution-to-Product Formula**: convolving `f` against `bohrComplexMeasure Γ ρ`
multiplies `AbelianCharFourier.fourierCoeff f ψ` by `kernelFourier (bohrComplexMeasure Γ ρ) ψ`. -/
theorem fourierCoeff_kernelConv_bohrComplexMeasure
    (f : G → ℂ) (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) (ψ : AddChar G ℂ) :
    AbelianCharFourier.fourierCoeff
        (LocalFourierKernel.kernelConv f (bohrComplexMeasure Γ ρ)) ψ =
      AbelianCharFourier.fourierCoeff f ψ *
        LocalFourierKernel.kernelFourier (bohrComplexMeasure Γ ρ) ψ :=
  LocalFourierKernel.groupFourier_kernelConv f (bohrComplexMeasure Γ ρ) ψ

/-- **Bohr Local Fourier Inversion Formula**: for every `f : G → ℂ`, frequency set `Γ`, radius `ρ`,
and `x : G`, `kernelConv f (bohrComplexMeasure Γ ρ) x` expands in the character basis with weights
`fourierCoeff f ψ * kernelFourier (bohrComplexMeasure Γ ρ) ψ`. -/
theorem bohr_local_fourier_inversion
    (f : G → ℂ) (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) (x : G) :
    LocalFourierKernel.kernelConv f (bohrComplexMeasure Γ ρ) x =
      ∑ ψ : AddChar G ℂ,
        AbelianCharFourier.fourierCoeff f ψ *
          LocalFourierKernel.kernelFourier (bohrComplexMeasure Γ ρ) ψ * ψ x :=
  LocalFourierKernel.local_fourier_inversion f (bohrComplexMeasure Γ ρ) x

/-- **Bohr Local Difference Parseval Identity**: the normalized `L²` difference between two Bohr
convolutions equals the `L²` Fourier energy weighted by squared kernel-transform differences. -/
theorem bohr_local_fourier_diff_parseval
    (f : G → ℂ) (Γ₁ Γ₂ : Finset (AddChar G ℂ)) (ρ₁ ρ₂ : ℝ) :
    (Fintype.card G : ℝ)⁻¹ *
        ∑ x : G,
          ‖LocalFourierKernel.kernelConv f (bohrComplexMeasure Γ₁ ρ₁) x -
            LocalFourierKernel.kernelConv f (bohrComplexMeasure Γ₂ ρ₂) x‖ ^ 2 =
      ∑ ψ : AddChar G ℂ,
        ‖AbelianCharFourier.fourierCoeff f ψ‖ ^ 2 *
          ‖LocalFourierKernel.kernelFourier (bohrComplexMeasure Γ₁ ρ₁) ψ -
            LocalFourierKernel.kernelFourier (bohrComplexMeasure Γ₂ ρ₂) ψ‖ ^ 2 :=
  LocalFourierKernel.local_fourier_diff_parseval
    f (bohrComplexMeasure Γ₁ ρ₁) (bohrComplexMeasure Γ₂ ρ₂)

/-- **Bohr Character Phase Locking**: for every `0 ≤ r` and every character `ψ ∈ Γ`, the kernel
Fourier transform of `bohrComplexMeasure Γ r` at `ψ` deviates from `1` by at most `2 * π * r`. -/
theorem norm_one_sub_kernelFourier_bohrComplexMeasure_le
    {Γ : Finset (AddChar G ℂ)} {r : ℝ} (hr : 0 ≤ r) {ψ : AddChar G ℂ} (hψ : ψ ∈ Γ) :
    ‖1 - LocalFourierKernel.kernelFourier (bohrComplexMeasure Γ r) ψ‖ ≤ 2 * Real.pi * r := by
  unfold bohrComplexMeasure
  refine LocalFourierKernel.norm_one_sub_kernelFourier_complexProbMeasure_le
    (bohrSet_nonempty hr) ?_
  intro y hy
  calc
    ‖ψ y - 1‖ ≤ 2 * Real.pi * ArchimedeanPhaseNorm.maxPhaseNorm Γ y :=
      ArchimedeanPhaseNorm.norm_sub_one_le_two_pi_mul_maxPhaseNorm hψ y
    _ ≤ 2 * Real.pi * r :=
      mul_le_mul_of_nonneg_left (mem_bohrSet.mp hy) (by positivity)

/-- Lower modulus bound from Bohr character phase locking: for `0 ≤ r` and `ψ ∈ Γ`,
`1 - 2 * π * r ≤ ‖kernelFourier (bohrComplexMeasure Γ r) ψ‖`. -/
theorem one_sub_two_pi_mul_le_norm_kernelFourier_bohrComplexMeasure
    {Γ : Finset (AddChar G ℂ)} {r : ℝ} (hr : 0 ≤ r) {ψ : AddChar G ℂ} (hψ : ψ ∈ Γ) :
    1 - 2 * Real.pi * r ≤
      ‖LocalFourierKernel.kernelFourier (bohrComplexMeasure Γ r) ψ‖ := by
  set w : ℂ := LocalFourierKernel.kernelFourier (bohrComplexMeasure Γ r) ψ
  have htri : (1 : ℝ) ≤ ‖(1 : ℂ) - w‖ + ‖w‖ := by
    calc
      (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖((1 : ℂ) - w) + w‖ := by rw [sub_add_cancel]
      _ ≤ ‖(1 : ℂ) - w‖ + ‖w‖ := norm_add_le ((1 : ℂ) - w) w
  have hlock := norm_one_sub_kernelFourier_bohrComplexMeasure_le hr hψ
  linarith

/-- Half-gain Bohr character phase locking: whenever `0 ≤ r`, `2 * π * r ≤ 1 / 2`, and `ψ ∈ Γ`,
one has `1 / 2 ≤ ‖kernelFourier (bohrComplexMeasure Γ r) ψ‖`. -/
theorem half_le_norm_kernelFourier_bohrComplexMeasure
    {Γ : Finset (AddChar G ℂ)} {r : ℝ} (hr : 0 ≤ r) (hr_pi : 2 * Real.pi * r ≤ 1 / 2)
    {ψ : AddChar G ℂ} (hψ : ψ ∈ Γ) :
    1 / 2 ≤ ‖LocalFourierKernel.kernelFourier (bohrComplexMeasure Γ r) ψ‖ := by
  have hlow := one_sub_two_pi_mul_le_norm_kernelFourier_bohrComplexMeasure hr hψ
  linarith

/-- Fixed-radius Bohr-translate density increment: if `ψ ∈ Γ`, `0 ≤ η`,
`η ≤ ‖fourierCoeff (balancedIndicator A) ψ‖`, `0 ≤ r`, and `2 * π * r ≤ 1 / 2`, then there exists
`x₀ : G` such that `A` has relative density at least `setDensity A + η ^ 2 / 8` on the Bohr
translate `shiftedFinset (bohrSet Γ r) x₀`. -/
theorem exists_bohrSet_translate_density_increment_of_fixed_radius
    {Γ : Finset (AddChar G ℂ)} (A : Finset G) {ψ : AddChar G ℂ} (hψ : ψ ∈ Γ)
    {η r : ℝ} (hη : 0 ≤ η)
    (hfour : η ≤ ‖AbelianCharFourier.fourierCoeff (AbelianCharFourier.balancedIndicator A) ψ‖)
    (hr : 0 ≤ r) (hr_pi : 2 * Real.pi * r ≤ 1 / 2) :
    ∃ x₀ : G,
      AbelianCharFourier.setDensity A + η ^ 2 / 8 ≤
        ((A ∩ LocalFourierKernel.shiftedFinset (bohrSet Γ r) x₀).card : ℝ) /
          ((bohrSet Γ r).card : ℝ) := by
  have hlock : 1 / 2 ≤ ‖LocalFourierKernel.kernelFourier (bohrComplexMeasure Γ r) ψ‖ :=
    half_le_norm_kernelFourier_bohrComplexMeasure hr hr_pi hψ
  have hcorr :
      η / 2 ≤
        ‖LocalFourierKernel.groupFourier
            (fun x ↦ (if x ∈ A then (1 : ℂ) else 0) -
              (((A.card : ℝ) / (Fintype.card G : ℝ) : ℝ) : ℂ)) ψ‖ *
          ‖LocalFourierKernel.kernelFourier
            (LocalFourierKernel.complexProbMeasure (bohrSet Γ r)) ψ‖ := by
    change η / 2 ≤
      ‖AbelianCharFourier.fourierCoeff (AbelianCharFourier.balancedIndicator A) ψ‖ *
        ‖LocalFourierKernel.kernelFourier (bohrComplexMeasure Γ r) ψ‖
    calc
      η / 2 = η * (1 / 2) := by ring
      _ ≤ ‖AbelianCharFourier.fourierCoeff (AbelianCharFourier.balancedIndicator A) ψ‖ *
            ‖LocalFourierKernel.kernelFourier (bohrComplexMeasure Γ r) ψ‖ :=
        mul_le_mul hfour hlock (by norm_num)
          (norm_nonneg
            (AbelianCharFourier.fourierCoeff (AbelianCharFourier.balancedIndicator A) ψ))
  obtain ⟨x₀, hx₀⟩ :=
    LocalFourierKernel.exists_shiftedFinset_density_increment_of_balanced
      (bohrSet_nonempty hr) ψ (by linarith : 0 ≤ η / 2) hcorr
  refine ⟨x₀, ?_⟩
  change (A.card : ℝ) / (Fintype.card G : ℝ) + η ^ 2 / 8 ≤
    ((A ∩ LocalFourierKernel.shiftedFinset (bohrSet Γ r) x₀).card : ℝ) / ((bohrSet Γ r).card : ℝ)
  have hsq : (η / 2) ^ 2 / 2 = η ^ 2 / 8 := by ring
  linarith

/-- **Bourgain's Regular Bohr-Translate Density Increment Theorem** (Balanced-Indicator Form,
Bourgain 1999): let `Γ : Finset (AddChar G ℂ)` be any frequency set, `A : Finset G` any subset,
`ψ : AddChar G ℂ` a character with `0 ≤ η ≤ ‖fourierCoeff (balancedIndicator A) ψ‖`, and `0 < r₀`
with `2 * π * r₀ ≤ 1 / 2`. Writing `Γ' = insert ψ Γ`, there exist a narrowed regular radius
`r ∈ [r₀ / 2, r₀]` and a translate `x₀ : G` such that:
1. `IsRegularBohrSet (insert ψ Γ) r`,
2. `(r₀ / 4) ^ (Γ.card + 1) * |G| ≤ |(bohrSet (insert ψ Γ) r)|`, and
3. `setDensity A + η ^ 2 / 8` is at most the relative density of `A` on
   `shiftedFinset (bohrSet (insert ψ Γ) r) x₀`. -/
theorem exists_regularBohrSet_density_increment_of_balanced
    [DecidableEq (AddChar G ℂ)]
    (Γ : Finset (AddChar G ℂ)) (A : Finset G) (ψ : AddChar G ℂ)
    {η r₀ : ℝ} (hη : 0 ≤ η)
    (hfour : η ≤ ‖AbelianCharFourier.fourierCoeff (AbelianCharFourier.balancedIndicator A) ψ‖)
    (hr₀_pos : 0 < r₀) (hr₀_pi : 2 * Real.pi * r₀ ≤ 1 / 2) :
    ∃ r ∈ Set.Icc (r₀ / 2) r₀,
      IsRegularBohrSet (insert ψ Γ) r ∧
      (r₀ / 4) ^ (Γ.card + 1) * (Fintype.card G : ℝ) ≤
        ((bohrSet (insert ψ Γ) r).card : ℝ) ∧
      ∃ x₀ : G,
        AbelianCharFourier.setDensity A + η ^ 2 / 8 ≤
          ((A ∩ LocalFourierKernel.shiftedFinset (bohrSet (insert ψ Γ) r) x₀).card : ℝ) /
            ((bohrSet (insert ψ Γ) r).card : ℝ) := by
  have hr₀_le_one : r₀ ≤ 1 := by
    have hsin1 : (1 : ℝ) ≤ Real.pi / 2 := by
      rw [← Real.sin_pi_div_two]
      exact Real.sin_le (by positivity)
    nlinarith
  obtain ⟨r, hr_mem, hr_reg, hvol_insert⟩ :=
    exists_isRegularBohrSet_with_volume_lower_bound (insert ψ Γ) hr₀_pos hr₀_le_one
  have hpow : (r₀ / 4) ^ (Γ.card + 1) ≤ (r₀ / 4) ^ (insert ψ Γ).card :=
    pow_le_pow_of_le_one (by positivity) (by linarith) (Finset.card_insert_le ψ Γ)
  have hvol :
      (r₀ / 4) ^ (Γ.card + 1) * (Fintype.card G : ℝ) ≤
        ((bohrSet (insert ψ Γ) r).card : ℝ) :=
    (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans hvol_insert
  have hr_pi : 2 * Real.pi * r ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hr_mem.2 (by positivity)).trans hr₀_pi
  obtain ⟨x₀, hx₀⟩ :=
    exists_bohrSet_translate_density_increment_of_fixed_radius
      A (Finset.mem_insert_self ψ Γ) hη hfour hr_reg.rho_pos.le hr_pi
  exact ⟨r, hr_mem, hr_reg, hvol, ⟨x₀, hx₀⟩⟩

/-- **Bourgain's Regular Bohr-Translate Density Increment Theorem** (Nontrivial-Character
Indicator Form, Bourgain 1999): if `ψ ≠ 0`, `0 ≤ η ≤ ‖fourierCoeff (setIndicatorC A) ψ‖`, and
`0 < r₀` with `2 * π * r₀ ≤ 1 / 2`, then narrowing `Γ` to `insert ψ Γ` at a regular scale
`r ∈ [r₀ / 2, r₀]` yields volume at least `(r₀ / 4) ^ (Γ.card + 1) * |G|` and a regular Bohr
translate carrying density at least `setDensity A + η ^ 2 / 8`. -/
theorem exists_regularBohrSet_density_increment
    [DecidableEq (AddChar G ℂ)]
    (Γ : Finset (AddChar G ℂ)) (A : Finset G) {ψ : AddChar G ℂ} (hψ : ψ ≠ 0)
    {η r₀ : ℝ} (hη : 0 ≤ η)
    (hfour : η ≤ ‖AbelianCharFourier.fourierCoeff (AbelianCharFourier.setIndicatorC A) ψ‖)
    (hr₀_pos : 0 < r₀) (hr₀_pi : 2 * Real.pi * r₀ ≤ 1 / 2) :
    ∃ r ∈ Set.Icc (r₀ / 2) r₀,
      IsRegularBohrSet (insert ψ Γ) r ∧
      (r₀ / 4) ^ (Γ.card + 1) * (Fintype.card G : ℝ) ≤
        ((bohrSet (insert ψ Γ) r).card : ℝ) ∧
      ∃ x₀ : G,
        AbelianCharFourier.setDensity A + η ^ 2 / 8 ≤
          ((A ∩ LocalFourierKernel.shiftedFinset (bohrSet (insert ψ Γ) r) x₀).card : ℝ) /
            ((bohrSet (insert ψ Γ) r).card : ℝ) := by
  rw [← AbelianCharFourier.fourierCoeff_balancedIndicator_of_ne_zero A hψ] at hfour
  exact exists_regularBohrSet_density_increment_of_balanced Γ A ψ hη hfour hr₀_pos hr₀_pi

/-- Large-spectrum formulation of Bourgain's regular Bohr-translate density increment: any mode
`ψ ∈ largeSpectrum (balancedIndicator A) η` with `0 ≤ η` triggers a regular Bohr density increment
`+ η ^ 2 / 8` whenever `0 < r₀ ≤ 1 / (4 * π)`. -/
theorem exists_regularBohrSet_density_increment_of_mem_largeSpectrum
    [DecidableEq (AddChar G ℂ)]
    (Γ : Finset (AddChar G ℂ)) (A : Finset G) {ψ : AddChar G ℂ}
    {η r₀ : ℝ} (hη : 0 ≤ η)
    (hψ : ψ ∈ AbelianCharFourier.largeSpectrum (AbelianCharFourier.balancedIndicator A) η)
    (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ 1 / (4 * Real.pi)) :
    ∃ r ∈ Set.Icc (r₀ / 2) r₀,
      IsRegularBohrSet (insert ψ Γ) r ∧
      (r₀ / 4) ^ (Γ.card + 1) * (Fintype.card G : ℝ) ≤
        ((bohrSet (insert ψ Γ) r).card : ℝ) ∧
      ∃ x₀ : G,
        AbelianCharFourier.setDensity A + η ^ 2 / 8 ≤
          ((A ∩ LocalFourierKernel.shiftedFinset (bohrSet (insert ψ Γ) r) x₀).card : ℝ) /
            ((bohrSet (insert ψ Γ) r).card : ℝ) := by
  have hfour : η ≤ ‖AbelianCharFourier.fourierCoeff (AbelianCharFourier.balancedIndicator A) ψ‖ :=
    AbelianCharFourier.mem_largeSpectrum.mp hψ
  have hr₀_pi : 2 * Real.pi * r₀ ≤ 1 / 2 := by
    have hmul : 2 * Real.pi * r₀ ≤ 2 * Real.pi * (1 / (4 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hr₀_le (by positivity)
    have hcancel : 2 * Real.pi * (1 / (4 * Real.pi)) = (1 : ℝ) / 2 := by
      field_simp [Real.pi_ne_zero]
      ring
    rwa [hcancel] at hmul
  exact exists_regularBohrSet_density_increment_of_balanced Γ A ψ hη hfour hr₀_pos hr₀_pi

end LocalFourierAndDensityIncrement

/-!
## 5. Concrete Unconditional Witnesses and Jump-Radius Non-Regularity Sharpness
-/

section ConcreteWitnessesAndSharpness

/-- Canonical identification on `ZMod n` (`n ≠ 0`) between `ZMod.stdAddChar` and
`AddChar.zmodAddEquiv 1`. -/
theorem stdAddChar_eq_zmodAddEquiv_one (n : ℕ) [NeZero n] :
    ZMod.stdAddChar (N := n) = AddChar.zmodAddEquiv (1 : ZMod n) := by
  ext y
  change (ZMod.toCircle y : ℂ) = ((AddChar.zmod n (1 : ZMod n) y : Circle) : ℂ)
  congr 1
  simp [ZMod.toCircle, AddCircle.toCircle_addChar, AddChar.zmod]
  rfl

/-- Closed rational formula for `charPhaseNorm ZMod.stdAddChar` on `ZMod n` (`n ≠ 0`) at natural
representatives: `charPhaseNorm ZMod.stdAddChar (b : ZMod n) = min (b % n) (n - b % n) / n`. -/
theorem charPhaseNorm_stdAddChar_natCast {n : ℕ} [NeZero n] (b : ℕ) :
    ArchimedeanPhaseNorm.charPhaseNorm (ZMod.stdAddChar (N := n)) (b : ZMod n) =
      ((min (b % n) (n - b % n) : ℕ) : ℝ) / (n : ℝ) := by
  rw [stdAddChar_eq_zmodAddEquiv_one n]
  have h1 : (1 : ZMod n) = ((1 : ℕ) : ZMod n) := Nat.cast_one.symm
  rw [h1, ArchimedeanPhaseNorm.zmod_charPhaseNorm_natCast 1 b, one_mul]

private lemma zmod_bohrSet_stdAddChar_rat {n : ℕ} [NeZero n] (p q : ℕ) (hq : 0 < q) :
    bohrSet ({ZMod.stdAddChar (N := n)} : Finset (AddChar (ZMod n) ℂ)) ((p : ℝ) / (q : ℝ)) =
      Finset.univ.filter (fun x : ZMod n ↦ min (x.val % n) (n - x.val % n) * q ≤ p * n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  ext x
  rw [mem_bohrSet, ArchimedeanPhaseNorm.maxPhaseNorm_singleton, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [charPhaseNorm_stdAddChar_natCast, div_le_div_iff₀ hn_pos hq_pos]
  exact_mod_cast Iff.rfl

private noncomputable abbrev z5Gamma : Finset (AddChar (ZMod 5) ℂ) := {ZMod.stdAddChar (N := 5)}

private lemma zmod5_bohrSet_zero_eq : bohrSet z5Gamma 0 = {0} := by
  rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) by norm_num,
    zmod_bohrSet_stdAddChar_rat 0 1 (by norm_num)]
  decide

private lemma zmod5_bohrSet_one_tenth_eq : bohrSet z5Gamma (1 / 10) = {0} := by
  rw [show (1 / 10 : ℝ) = ((1 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) by norm_num,
    zmod_bohrSet_stdAddChar_rat 1 10 (by norm_num)]
  decide

private lemma zmod5_bohrSet_one_fifth_eq :
    bohrSet z5Gamma (1 / 5) = ({0, 1, 4} : Finset (ZMod 5)) := by
  rw [show (1 / 5 : ℝ) = ((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) by norm_num,
    zmod_bohrSet_stdAddChar_rat 1 5 (by norm_num)]
  decide

private lemma zmod5_bohrSet_thirty_nine_hundredths_eq :
    bohrSet z5Gamma (39 / 100) = ({0, 1, 4} : Finset (ZMod 5)) := by
  rw [show (39 / 100 : ℝ) = ((39 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) by norm_num,
    zmod_bohrSet_stdAddChar_rat 39 100 (by norm_num)]
  decide

private lemma zmod5_bohrSet_of_fifth_le_le_thirty_nine_hundredths {r : ℝ}
    (hlo : 1 / 5 ≤ r) (hhi : r ≤ 39 / 100) :
    bohrSet z5Gamma r = ({0, 1, 4} : Finset (ZMod 5)) := by
  apply Finset.Subset.antisymm
  · rw [← zmod5_bohrSet_thirty_nine_hundredths_eq]
    exact bohrSet_mono_radius hhi
  · rw [← zmod5_bohrSet_one_fifth_eq]
    exact bohrSet_mono_radius hlo

/-- Concrete `ZMod 5` evaluation of `bohrDim`: the singleton frequency set `{ZMod.stdAddChar}`
has effective Bohr dimension `1`. -/
theorem zmod5_bohrDim_stdAddChar :
    bohrDim ({ZMod.stdAddChar (N := 5)} : Finset (AddChar (ZMod 5) ℂ)) = 1 := by
  unfold bohrDim
  rw [Finset.card_singleton]
  decide

/-- Concrete `ZMod 5` evaluation of `bohrSet` at the jump radius `ρ = 1 / 5` and at its inner
perturbation `(1 - 1 / 200) * (1 / 5)`: `B({stdAddChar}, 1 / 5) = {0, 1, 4}` has cardinality `3`,
whereas `B({stdAddChar}, (1 - 1 / 200) * (1 / 5)) = {0}` has cardinality `1`. -/
theorem zmod5_bohrSet_jump_witness :
    bohrSet ({ZMod.stdAddChar (N := 5)} : Finset (AddChar (ZMod 5) ℂ)) (1 / 5) =
        ({0, 1, 4} : Finset (ZMod 5)) ∧
      (bohrSet ({ZMod.stdAddChar (N := 5)} : Finset (AddChar (ZMod 5) ℂ)) (1 / 5)).card = 3 ∧
      bohrSet ({ZMod.stdAddChar (N := 5)} : Finset (AddChar (ZMod 5) ℂ))
          ((1 + (-1 / 200 : ℝ)) * (1 / 5)) = ({0} : Finset (ZMod 5)) ∧
      (bohrSet ({ZMod.stdAddChar (N := 5)} : Finset (AddChar (ZMod 5) ℂ))
          ((1 + (-1 / 200 : ℝ)) * (1 / 5))).card = 1 := by
  have hb2 : bohrSet z5Gamma ((1 + (-1 / 200 : ℝ)) * (1 / 5)) = ({0} : Finset (ZMod 5)) := by
    rw [show ((1 + (-1 / 200 : ℝ)) * (1 / 5)) = ((199 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ) by norm_num,
      zmod_bohrSet_stdAddChar_rat 199 1000 (by norm_num)]
    decide
  have hc3 : ({0, 1, 4} : Finset (ZMod 5)).card = 3 := by decide
  refine ⟨zmod5_bohrSet_one_fifth_eq, ?_, hb2, ?_⟩
  · rw [zmod5_bohrSet_one_fifth_eq]
    exact hc3
  · rw [hb2, Finset.card_singleton]

/-- Concrete `ZMod 5` evaluation of `bohrKernelSubgroup`: the kernel subgroup of
`{ZMod.stdAddChar}` on `ZMod 5` is trivial of cardinality `1`. -/
theorem zmod5_card_bohrKernelSubgroup_stdAddChar :
    Fintype.card
      (bohrKernelSubgroup ({ZMod.stdAddChar (N := 5)} : Finset (AddChar (ZMod 5) ℂ))) = 1 := by
  classical
  rw [Fintype.card_subtype, ← bohrSet_zero_eq_filter_bohrKernelSubgroup]
  rw [zmod5_bohrSet_zero_eq, Finset.card_singleton]

private lemma bohrProbMeasure_apply_eq {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (Γ : Finset (AddChar H ℂ)) (ρ : ℝ) (x : H) :
    bohrProbMeasure Γ ρ x = if x ∈ bohrSet Γ ρ then ((bohrSet Γ ρ).card : ℝ)⁻¹ else 0 := rfl

private lemma bohrComplexMeasure_apply_eq {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (Γ : Finset (AddChar H ℂ)) (ρ : ℝ) (x : H) :
    bohrComplexMeasure Γ ρ x = (bohrProbMeasure Γ ρ x : ℂ) := rfl

/-- Concrete `ZMod 5` evaluation of `bohrProbMeasure` at `ρ = 1 / 5`: points in `{0, 1, 4}` carry
probability mass `1 / 3` while points in `{2, 3}` carry mass `0`. -/
theorem zmod5_bohrProbMeasure_one_fifth :
    bohrProbMeasure ({ZMod.stdAddChar (N := 5)} : Finset (AddChar (ZMod 5) ℂ)) (1 / 5) 1 =
        1 / 3 ∧
      bohrProbMeasure ({ZMod.stdAddChar (N := 5)} : Finset (AddChar (ZMod 5) ℂ)) (1 / 5) 2 = 0 := by
  rw [bohrProbMeasure_apply_eq, bohrProbMeasure_apply_eq, zmod5_bohrSet_one_fifth_eq]
  have hc : ({0, 1, 4} : Finset (ZMod 5)).card = 3 := by decide
  have h1 : (1 : ZMod 5) ∈ ({0, 1, 4} : Finset (ZMod 5)) := by decide
  have h2 : (2 : ZMod 5) ∉ ({0, 1, 4} : Finset (ZMod 5)) := by decide
  exact ⟨by simp only [h1, ↓reduceIte, hc]
            norm_num, by simp [h2]⟩

/-- Concrete `ZMod 5` evaluation of `bohrComplexMeasure` at `ρ = 1 / 5`. -/
theorem zmod5_bohrComplexMeasure_one_fifth :
    bohrComplexMeasure ({ZMod.stdAddChar (N := 5)} : Finset (AddChar (ZMod 5) ℂ)) (1 / 5) 0 =
        (3 : ℂ)⁻¹ ∧
      bohrComplexMeasure ({ZMod.stdAddChar (N := 5)} : Finset (AddChar (ZMod 5) ℂ)) (1 / 5) 3 =
        0 := by
  rw [bohrComplexMeasure_apply_eq, bohrComplexMeasure_apply_eq,
    bohrProbMeasure_apply_eq, bohrProbMeasure_apply_eq, zmod5_bohrSet_one_fifth_eq]
  have hc : ({0, 1, 4} : Finset (ZMod 5)).card = 3 := by decide
  have h0 : (0 : ZMod 5) ∈ ({0, 1, 4} : Finset (ZMod 5)) := by decide
  have h3 : (3 : ZMod 5) ∉ ({0, 1, 4} : Finset (ZMod 5)) := by decide
  exact ⟨by simp only [h0, ↓reduceIte, hc]
            norm_num, by simp [h3]⟩

/-- Concrete `ZMod 5` evaluation of `bohrVolumeProfile` across the jump at `r = 1 / 5`. -/
theorem zmod5_bohrVolumeProfile_witness :
    bohrVolumeProfile ({ZMod.stdAddChar (N := 5)} : Finset (AddChar (ZMod 5) ℂ)) (1 / 10) = 1 ∧
      bohrVolumeProfile ({ZMod.stdAddChar (N := 5)} : Finset (AddChar (ZMod 5) ℂ)) (1 / 5) = 3 := by
  rw [bohrVolumeProfile_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 1 / 10)]
  rw [bohrVolumeProfile_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 1 / 5)]
  rw [zmod5_bohrSet_one_tenth_eq, zmod5_bohrSet_jump_witness.2.1, Finset.card_singleton]
  norm_num

/-- Unconditional concrete regular Bohr set on `ZMod 5` at `ρ = 3 / 10`: the set
`bohrSet {stdAddChar} (3 / 10)` is the genuine proper non-subgroup subset `{0, 1, 4}` of
cardinality `3` and satisfies `IsRegularBohrSet`. -/
theorem zmod5_isRegularBohrSet_three_tenths :
    IsRegularBohrSet ({ZMod.stdAddChar (N := 5)} : Finset (AddChar (ZMod 5) ℂ)) (3 / 10) := by
  refine ⟨by norm_num, ?_⟩
  intro κ hκ
  rw [zmod5_bohrDim_stdAddChar] at hκ ⊢
  have hκ_bounds : -(1 / 100) ≤ κ ∧ κ ≤ 1 / 100 := by
    norm_num at hκ
    exact abs_le.mp hκ
  rw [zmod5_bohrSet_of_fifth_le_le_thirty_nine_hundredths
      (by linarith [hκ_bounds.1]) (by linarith [hκ_bounds.2]),
    zmod5_bohrSet_of_fifth_le_le_thirty_nine_hundredths (by norm_num) (by norm_num)]
  rw [sub_self, abs_zero]
  positivity

/-- **Jump-Radius Non-Regularity Sharpness on `ZMod 5`**: at the exact character phase jump
`ρ = 1 / 5` for `Γ = {ZMod.stdAddChar}` on `ZMod 5` (`bohrDim Γ = 1`), `bohrSet Γ (1 / 5)` has
cardinality `3` whereas at `κ = -1 / 200` (`|κ| ≤ 1 / 100`) `bohrSet Γ ((1 + κ) * (1 / 5))` drops
to cardinality `1`, violating `|1 - 3| ≤ 100 * 1 * (1 / 200) * 3 = 3 / 2`. Consequently,
unregularized Bohr sets can fail boundary stability even for `|Γ| = 1`. -/
theorem zmod5_not_isRegularBohrSet_one_fifth :
    ¬ IsRegularBohrSet ({ZMod.stdAddChar (N := 5)} : Finset (AddChar (ZMod 5) ℂ)) (1 / 5) := by
  intro hreg
  have hκ : |(-1 / 200 : ℝ)| ≤ 1 / (100 * (bohrDim z5Gamma : ℝ)) := by
    rw [zmod5_bohrDim_stdAddChar]
    norm_num
  have hbound := hreg.abs_card_sub_le hκ
  rw [zmod5_bohrDim_stdAddChar, zmod5_bohrSet_jump_witness.2.1,
    zmod5_bohrSet_jump_witness.2.2.2] at hbound
  norm_num at hbound

private lemma zmod3_charPhaseNorm_stdAddChar_cases (a : ZMod 3) :
    ArchimedeanPhaseNorm.charPhaseNorm (ZMod.stdAddChar (N := 3)) a =
      if a = 0 then 0 else 1 / 3 := by
  by_cases ha : a = 0
  · subst ha
    rw [ite_eq_left rfl]
    exact ArchimedeanPhaseNorm.charPhaseNorm_zero_right _
  · simp only [ha, ↓reduceIte]
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    rw [charPhaseNorm_stdAddChar_natCast]
    have hlt : a.val < 3 := ZMod.val_lt a
    have hne0 : a.val ≠ 0 := fun hv ↦ ha ((ZMod.val_eq_zero a).mp hv)
    have hmin : min (a.val % 3) (3 - a.val % 3) = 1 := by omega
    rw [hmin]
    norm_num

private noncomputable abbrev f3Char (i : Fin 2) : AddChar (Fin 2 → ZMod 3) ℂ :=
  (ZMod.stdAddChar (N := 3)).compAddMonoidHom (Pi.evalAddMonoidHom (fun _ : Fin 2 ↦ ZMod 3) i)

private noncomputable abbrev f3Single0 : Finset (AddChar (Fin 2 → ZMod 3) ℂ) := {f3Char 0}

private noncomputable abbrev f3Pair : Finset (AddChar (Fin 2 → ZMod 3) ℂ) := {f3Char 0, f3Char 1}

private lemma fin2_zmod3_coord_chars_ne : f3Char 0 ≠ f3Char 1 := by
  intro heq
  let e0 : Fin 2 → ZMod 3 := fun i ↦ if i = 0 then 1 else 0
  have heval := DFunLike.congr_fun heq e0
  change ZMod.stdAddChar (e0 0) = ZMod.stdAddChar (e0 1) at heval
  have he00 : e0 0 = 1 := by simp [e0]
  have he01 : e0 1 = 0 := by
    change (if (1 : Fin 2) = 0 then (1 : ZMod 3) else 0) = 0
    decide
  rw [he00, he01] at heval
  exact absurd (ZMod.injective_stdAddChar heval) (by decide)

private lemma fin2_zmod3_bohrSet_coord0_of_lt_third {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1 / 3) :
    bohrSet f3Single0 r = Finset.univ.filter (fun v : Fin 2 → ZMod 3 ↦ v 0 = 0) := by
  ext v
  rw [mem_bohrSet, ArchimedeanPhaseNorm.maxPhaseNorm_singleton]
  rw [charPhaseNorm_compAddMonoidHom, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Pi.evalAddMonoidHom_apply]
  rw [zmod3_charPhaseNorm_stdAddChar_cases (v 0)]
  split_ifs with hv0
  · simp [hv0, hr0]
  · exact ⟨fun hle ↦ by linarith, fun hv ↦ False.elim (hv0 hv)⟩

private lemma fin2_zmod3_bohrSet_pair_of_lt_third {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1 / 3) :
    bohrSet f3Pair r = {0} := by
  ext v
  rw [mem_bohrSet_iff_forall hr0, Finset.mem_singleton]
  constructor
  · intro hall
    ext i
    fin_cases i
    · have h0 := hall _ (Finset.mem_insert_self _ _)
      rw [charPhaseNorm_compAddMonoidHom, Pi.evalAddMonoidHom_apply,
        zmod3_charPhaseNorm_stdAddChar_cases (v 0)] at h0
      split_ifs at h0 with hv0
      · exact hv0
      · linarith
    · have h1 := hall _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rw [charPhaseNorm_compAddMonoidHom, Pi.evalAddMonoidHom_apply,
        zmod3_charPhaseNorm_stdAddChar_cases (v 1)] at h1
      split_ifs at h1 with hv1
      · exact hv1
      · linarith
  · rintro rfl ψ _hψ
    rw [ArchimedeanPhaseNorm.charPhaseNorm_zero_right]
    exact hr0

private lemma fin2_zmod3_bohrSet_pair_one_third : bohrSet f3Pair (1 / 3) = Finset.univ := by
  ext v
  simp only [Finset.mem_univ, iff_true]
  rw [mem_bohrSet_iff_forall (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  intro ψ hψ
  rcases Finset.mem_insert.mp hψ with rfl | hmem
  · rw [charPhaseNorm_compAddMonoidHom, Pi.evalAddMonoidHom_apply,
      zmod3_charPhaseNorm_stdAddChar_cases (v 0)]
    split_ifs
    · norm_num
    · exact le_rfl
  · rw [Finset.mem_singleton.mp hmem, charPhaseNorm_compAddMonoidHom,
      Pi.evalAddMonoidHom_apply, zmod3_charPhaseNorm_stdAddChar_cases (v 1)]
    split_ifs
    · norm_num
    · exact le_rfl

/-- Concrete `Fin 2 → ZMod 3` evaluation of `bohrDim`: the two independent coordinate characters
on `(ZMod 3)^2` form a rank-`2` frequency set with `bohrDim = 2`. -/
theorem fin2_zmod3_bohrDim_pair :
    bohrDim
      ({(ZMod.stdAddChar (N := 3)).compAddMonoidHom (Pi.evalAddMonoidHom _ 0),
        (ZMod.stdAddChar (N := 3)).compAddMonoidHom (Pi.evalAddMonoidHom _ 1)} :
        Finset (AddChar (Fin 2 → ZMod 3) ℂ)) = 2 := by
  unfold bohrDim
  rw [Finset.card_pair fin2_zmod3_coord_chars_ne]
  decide

/-- Concrete `Fin 2 → ZMod 3` evaluations of `bohrSet` at radius `1 / 6`: the single-coordinate
Bohr set has cardinality `3`, while the two-coordinate Bohr set has cardinality `1`. -/
theorem fin2_zmod3_bohrSet_one_sixth_witness :
    (bohrSet
        ({(ZMod.stdAddChar (N := 3)).compAddMonoidHom (Pi.evalAddMonoidHom _ 0)} :
          Finset (AddChar (Fin 2 → ZMod 3) ℂ)) (1 / 6)).card = 3 ∧
      (bohrSet
        ({(ZMod.stdAddChar (N := 3)).compAddMonoidHom (Pi.evalAddMonoidHom _ 0),
          (ZMod.stdAddChar (N := 3)).compAddMonoidHom (Pi.evalAddMonoidHom _ 1)} :
          Finset (AddChar (Fin 2 → ZMod 3) ℂ)) (1 / 6)).card = 1 := by
  constructor
  · rw [fin2_zmod3_bohrSet_coord0_of_lt_third (by norm_num) (by norm_num)]
    decide
  · rw [fin2_zmod3_bohrSet_pair_of_lt_third (by norm_num) (by norm_num), Finset.card_singleton]

/-- Concrete `Fin 2 → ZMod 3` evaluation of `bohrKernelSubgroup`: the kernel subgroup of the
first coordinate character on `(ZMod 3)^2` has exact order `3`. -/
theorem fin2_zmod3_card_bohrKernelSubgroup_coord0 :
    Fintype.card
      (bohrKernelSubgroup
        ({(ZMod.stdAddChar (N := 3)).compAddMonoidHom (Pi.evalAddMonoidHom _ 0)} :
          Finset (AddChar (Fin 2 → ZMod 3) ℂ))) = 3 := by
  classical
  rw [Fintype.card_subtype, ← bohrSet_zero_eq_filter_bohrKernelSubgroup]
  rw [fin2_zmod3_bohrSet_coord0_of_lt_third le_rfl (by norm_num)]
  decide

/-- Concrete `Fin 2 → ZMod 3` evaluation of `bohrProbMeasure` at radius `1 / 6` for the first
coordinate character. -/
theorem fin2_zmod3_bohrProbMeasure_coord0_one_sixth :
    bohrProbMeasure
        ({(ZMod.stdAddChar (N := 3)).compAddMonoidHom (Pi.evalAddMonoidHom _ 0)} :
          Finset (AddChar (Fin 2 → ZMod 3) ℂ)) (1 / 6) 0 = 1 / 3 ∧
      bohrProbMeasure
        ({(ZMod.stdAddChar (N := 3)).compAddMonoidHom (Pi.evalAddMonoidHom _ 0)} :
          Finset (AddChar (Fin 2 → ZMod 3) ℂ)) (1 / 6)
        (fun i ↦ if i = 0 then 1 else 0) = 0 := by
  have hb := fin2_zmod3_bohrSet_coord0_of_lt_third (r := 1 / 6) (by norm_num) (by norm_num)
  have hc : (Finset.univ.filter (fun v : Fin 2 → ZMod 3 ↦ v 0 = 0)).card = 3 := by decide
  rw [bohrProbMeasure_apply_eq, bohrProbMeasure_apply_eq, hb]
  have h0 : (0 : Fin 2 → ZMod 3) ∈ Finset.univ.filter (fun v : Fin 2 → ZMod 3 ↦ v 0 = 0) := by
    simp
  have he0 :
      (fun i : Fin 2 ↦ if i = 0 then (1 : ZMod 3) else 0) ∉
        Finset.univ.filter (fun v : Fin 2 → ZMod 3 ↦ v 0 = 0) := by simp
  exact ⟨by simp only [h0, ↓reduceIte, hc]
            norm_num, by simp [he0]⟩

/-- Concrete `Fin 2 → ZMod 3` evaluation of `bohrComplexMeasure` at radius `1 / 6` for the first
coordinate character. -/
theorem fin2_zmod3_bohrComplexMeasure_coord0_one_sixth :
    bohrComplexMeasure
        ({(ZMod.stdAddChar (N := 3)).compAddMonoidHom (Pi.evalAddMonoidHom _ 0)} :
          Finset (AddChar (Fin 2 → ZMod 3) ℂ)) (1 / 6) 0 = (3 : ℂ)⁻¹ ∧
      bohrComplexMeasure
        ({(ZMod.stdAddChar (N := 3)).compAddMonoidHom (Pi.evalAddMonoidHom _ 0)} :
          Finset (AddChar (Fin 2 → ZMod 3) ℂ)) (1 / 6)
        (fun i ↦ if i = 0 then 1 else 0) = 0 := by
  rw [bohrComplexMeasure_apply_eq, bohrComplexMeasure_apply_eq,
    fin2_zmod3_bohrProbMeasure_coord0_one_sixth.1,
    fin2_zmod3_bohrProbMeasure_coord0_one_sixth.2]
  norm_num

/-- Concrete `Fin 2 → ZMod 3` evaluation of `bohrVolumeProfile` for the rank-`2` coordinate
frequency pair across `1 / 6` and `1 / 3`. -/
theorem fin2_zmod3_bohrVolumeProfile_pair_witness :
    bohrVolumeProfile
        ({(ZMod.stdAddChar (N := 3)).compAddMonoidHom (Pi.evalAddMonoidHom _ 0),
          (ZMod.stdAddChar (N := 3)).compAddMonoidHom (Pi.evalAddMonoidHom _ 1)} :
          Finset (AddChar (Fin 2 → ZMod 3) ℂ)) (1 / 6) = 1 ∧
      bohrVolumeProfile
        ({(ZMod.stdAddChar (N := 3)).compAddMonoidHom (Pi.evalAddMonoidHom _ 0),
          (ZMod.stdAddChar (N := 3)).compAddMonoidHom (Pi.evalAddMonoidHom _ 1)} :
          Finset (AddChar (Fin 2 → ZMod 3) ℂ)) (1 / 3) = 9 := by
  rw [bohrVolumeProfile_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 1 / 6),
    bohrVolumeProfile_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 1 / 3),
    fin2_zmod3_bohrSet_one_sixth_witness.2, fin2_zmod3_bohrSet_pair_one_third]
  have hcard : (Finset.univ : Finset (Fin 2 → ZMod 3)).card = 9 := by decide
  rw [hcard]
  norm_num

/-- Unconditional concrete rank-`2` regular Bohr set on `Fin 2 → ZMod 3` at `ρ = 1 / 6`. -/
theorem fin2_zmod3_isRegularBohrSet_pair_one_sixth :
    IsRegularBohrSet
      ({(ZMod.stdAddChar (N := 3)).compAddMonoidHom (Pi.evalAddMonoidHom _ 0),
        (ZMod.stdAddChar (N := 3)).compAddMonoidHom (Pi.evalAddMonoidHom _ 1)} :
        Finset (AddChar (Fin 2 → ZMod 3) ℂ)) (1 / 6) := by
  refine ⟨by norm_num, ?_⟩
  intro κ hκ
  rw [fin2_zmod3_bohrDim_pair] at hκ ⊢
  have hκ_bounds : -(1 / 200) ≤ κ ∧ κ ≤ 1 / 200 := by
    norm_num at hκ
    exact abs_le.mp hκ
  rw [fin2_zmod3_bohrSet_pair_of_lt_third
      (by linarith [hκ_bounds.1]) (by linarith [hκ_bounds.2]),
    fin2_zmod3_bohrSet_pair_of_lt_third (by norm_num) (by norm_num)]
  rw [sub_self, abs_zero]
  positivity

/-- Rank-`2` jump-radius non-regularity witness on `Fin 2 → ZMod 3` at `ρ = 1 / 3`: at
`κ = -1 / 400` (`|κ| ≤ 1 / 200`), the cardinality drops from `9` to `1`, exceeding
`100 * 2 * (1 / 400) * 9 = 9 / 2`. -/
theorem fin2_zmod3_not_isRegularBohrSet_pair_one_third :
    ¬ IsRegularBohrSet
      ({(ZMod.stdAddChar (N := 3)).compAddMonoidHom (Pi.evalAddMonoidHom _ 0),
        (ZMod.stdAddChar (N := 3)).compAddMonoidHom (Pi.evalAddMonoidHom _ 1)} :
        Finset (AddChar (Fin 2 → ZMod 3) ℂ)) (1 / 3) := by
  intro hreg
  have hκ : |(-1 / 400 : ℝ)| ≤ 1 / (100 * (bohrDim f3Pair : ℝ)) := by
    rw [fin2_zmod3_bohrDim_pair]
    norm_num
  have hbound := hreg.abs_card_sub_le hκ
  rw [fin2_zmod3_bohrDim_pair, fin2_zmod3_bohrSet_pair_one_third] at hbound
  rw [fin2_zmod3_bohrSet_pair_of_lt_third (by norm_num) (by norm_num)] at hbound
  have hcard : (Finset.univ : Finset (Fin 2 → ZMod 3)).card = 9 := by decide
  rw [hcard, Finset.card_singleton] at hbound
  norm_num at hbound

end ConcreteWitnessesAndSharpness

end RegularBohrSet
