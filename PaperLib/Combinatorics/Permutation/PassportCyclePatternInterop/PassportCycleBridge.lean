module

public import PaperLib.Combinatorics.PermutationPattern.CycleAvoidance
public import TauCeti.Combinatorics.PermutationTriple.Passport.Label
public import TauCeti.Combinatorics.PermutationTriple.Passport.Normalizer

import PaperLib.GroupTheory.Sequenceable.ZModPerm
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.PermutationTriple.Basic
import TauCeti.Combinatorics.PermutationTriple.CycleData
import TauCeti.Combinatorics.PermutationTriple.EulerCharacteristic
import TauCeti.Combinatorics.PermutationTriple.Passport.Basic
import TauCeti.Combinatorics.PermutationTriple.Passport.Class
import TauCeti.Combinatorics.PermutationTriple.Passport.OfTriple
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Basic

/-!
# Permutation Passports, Full-Cycle Bridges, and Cycle-Form Pattern Avoidance

This module bridges the permutation-triple passport framework (`TauCeti.PassportSpec`,
`TauCeti.PassportLabel`, `TauCeti.PermutationTriple`) with full-cycle predicates and cycle-form
pattern avoidance (`Equiv.Perm.IsFullCycle`, `Equiv.Perm.fullCycles`,
`Equiv.Perm.cycleFormPerm`, `Equiv.Perm.standardCycleForm`, `Equiv.Perm.cyclicAvoidsFinset`,
`PatternPerm.perm1324`, `PatternPerm.perm2431`).

All results are proved under standard Lean axioms.

## Main declarations

Inside `namespace Combinatorics.PassportCyclePatternInterop`:

- **Full-cycle, orbit-count, transport, and partition bridges**:
  `orbitCount_eq_one_of_isFullCycle`, `isFullCycle_iff_orbitCount_eq_one`,
  `isFullCycle_iff_parts_partition_eq_singleton`,
  `isFullCycle_fin_iff_parts_partition_eq_singleton`, `mem_fullCycles_iff_orbitCount_eq_one`,
  `mem_fullCycles_iff_parts_partition_eq_singleton`, `isFullCycle_transport_iff`,
  `mem_fullCycles_transport_iff`, `isPretransitive_of_isFullCycle_mem`,
  `isConnected_of_isFullCycle_component`, `isConnected_of_isFullCycle_σ0`,
  `isConnected_of_isFullCycle_σ1`, `isConnected_of_isFullCycle_σinf`,
  `isConnected_of_mem_fullCycles_σinf`, `isConnected_of_mem_cyclicAvoidsFinset_σinf`,
  `isFullCycle_σinf_iff_laminf_eq`, `mem_fullCycles_σinf_iff_laminf_eq`,
  `mem_fullCycles_σinf_iff_two_le_and_laminf_eq`.
- **Parity, Euler bound, and unicellular Riemann–Hurwitz**:
  `even_sum_card_cycleData_add_degree`, `even_card_passport_of_exists_generatingTriple`,
  `parity_and_eulerBound_of_exists_generatingTriple`,
  `unicellular_parity_of_exists_generatingTriple`,
  `unicellular_parity_and_eulerBound_of_exists_generatingTriple`,
  `fullCycleTriple_riemannHurwitz_genus`, `fullCyclePassport_riemannHurwitz_genus`.
- **Cycle-form conjugation and admissibility**:
  `isAdmissible_conjugate_cycleFormPerm_iff`, `mem_conjugate_cycleFormPerm_G_iff`,
  `cycleFormPerm_admissiblePassport_iff`, `isAdmissible_conjugate_standardCycleForm_iff`,
  `mem_conjugate_standardCycleForm_G_iff`, `standardCycleForm_admissiblePassport_iff`,
  `smul_inv_cycleFormPerm_σinf`, `smul_inv_standardCycleForm_σinf`.
- **Simultaneous conjugation and normalizer invariance**:
  `generatingTriple_conjugation_passportInvariant`,
  `generatingTriple_normalizer_passportInvariant`,
  `exists_conjugate_generatingTriple_σinf_eq_finRotate`.
- **Passport label and `passportOf` roundtrip invariants**:
  `passportLabel_specRoundtrip_invariants`, `passportSpec_of_hasLabel_invariants`,
  `generatingTriple_of_hasLabel_invariants`, `passportOf_toConnected_of_isFullCycle_σinf`.
- **Positive and negative sharpness witnesses**:
  `perm1324_cycleType_passport_witness`, `parity_sharpness_witness_fin3`,
  `eulerBound_sharpness_witness_fin3`, `cycleFormPerm_admissibility_sharpness_fin2`.

## References

- K. Archer, C. Borsh, J. Bridges, C. Graves, and D. Jeske, *Cyclic permutations avoiding
  patterns in both one-line and cycle forms*, Discrete Mathematics.
- G. Butler and J. McKay, *The transitive groups of degree up to eleven*, Communications in
  Algebra 11 (1983), 863–911.
- S. K. Lando and A. K. Zvonkin, *Graphs on Surfaces and Their Applications*, Encyclopaedia of
  Mathematical Sciences 141, Springer, 2004, §1.1 and §1.5.
- M. Musty, S. Schiavone, J. Sijsling, and J. Voight, *A database of Belyi maps*, ANTS XIII,
  The Open Book Series 2 (2019), 375–392, §2.
-/

public section

namespace Combinatorics.PassportCyclePatternInterop

open TauCeti Equiv Equiv.Perm

section FullCycleBridges

private lemma isFullCycle_permCongr_iff {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (π : Perm α) : (e.permCongr π).IsFullCycle ↔ π.IsFullCycle := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.permCongr e⟩
  have h1 : e.symm.permCongr (e.permCongr π) = π := by
    ext x
    simp [Equiv.permCongr_apply]
  exact h1 ▸ h.permCongr e.symm

/-- A full-cycle permutation on a finite nonempty type has orbit count `1`. -/
theorem orbitCount_eq_one_of_isFullCycle {α : Type*} [Fintype α] [Nonempty α]
    {π : Perm α} (hπ : π.IsFullCycle) : TauCeti.orbitCount π = 1 :=
  TauCeti.orbitCount_eq_one_of_forall_sameCycle (isFullCycle_iff_forall_sameCycle.mp hπ)

/-- On a finite nonempty type, a permutation is a full cycle if and only if its orbit count
is `1`. -/
theorem isFullCycle_iff_orbitCount_eq_one {α : Type*} [Fintype α] [Nonempty α]
    (π : Perm α) : π.IsFullCycle ↔ TauCeti.orbitCount π = 1 := by
  refine ⟨orbitCount_eq_one_of_isFullCycle, fun h ↦ ?_⟩
  exact isFullCycle_iff_forall_sameCycle.mpr (TauCeti.orbitCount_le_one_iff.mp h.le)

/-- On a finite nonempty type, a permutation is a full cycle if and only if its full cycle
partition has the single part `Fintype.card α`. -/
theorem isFullCycle_iff_parts_partition_eq_singleton {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (π : Perm α) : π.IsFullCycle ↔ π.partition.parts = {Fintype.card α} := by
  constructor
  · intro hπ
    obtain ⟨x⟩ := ‹Nonempty α›
    have hsame : ∀ y, π.SameCycle x y := isFullCycle_iff_forall_sameCycle.mp hπ x
    simpa only [Equiv.Perm.fullCycleType_def] using π.fullCycleType_of_forall_sameCycle hsame
  · intro hparts
    rw [isFullCycle_iff_orbitCount_eq_one, Equiv.Perm.orbitCount_eq_card_parts_partition, hparts,
      Multiset.card_singleton]

/-- Specialization of `isFullCycle_iff_parts_partition_eq_singleton` to `Fin n` (`n ≠ 0`). -/
theorem isFullCycle_fin_iff_parts_partition_eq_singleton {n : ℕ} (hn : n ≠ 0)
    (π : Perm (Fin n)) : π.IsFullCycle ↔ π.partition.parts = {n} := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  simpa only [Fintype.card_fin] using isFullCycle_iff_parts_partition_eq_singleton π

/-- A permutation of `Fin n` lies in `Equiv.Perm.fullCycles n` if and only if `2 ≤ n` and its
orbit count is `1`. -/
theorem mem_fullCycles_iff_orbitCount_eq_one {n : ℕ} (π : Perm (Fin n)) :
    π ∈ Equiv.Perm.fullCycles n ↔ 2 ≤ n ∧ TauCeti.orbitCount π = 1 := by
  rw [Equiv.Perm.mem_fullCycles]
  constructor
  · rintro ⟨hn, hπ⟩
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact ⟨hn, orbitCount_eq_one_of_isFullCycle hπ⟩
  · rintro ⟨hn, horb⟩
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact ⟨hn, (isFullCycle_iff_orbitCount_eq_one π).mpr horb⟩

/-- A permutation of `Fin n` lies in `Equiv.Perm.fullCycles n` if and only if `2 ≤ n` and its
full cycle partition is `{n}`. -/
theorem mem_fullCycles_iff_parts_partition_eq_singleton {n : ℕ} (π : Perm (Fin n)) :
    π ∈ Equiv.Perm.fullCycles n ↔ 2 ≤ n ∧ π.partition.parts = {n} := by
  rw [Equiv.Perm.mem_fullCycles]
  constructor
  · rintro ⟨hn, hπ⟩
    exact ⟨hn, (isFullCycle_fin_iff_parts_partition_eq_singleton (by omega) π).mp hπ⟩
  · rintro ⟨hn, hparts⟩
    exact ⟨hn, (isFullCycle_fin_iff_parts_partition_eq_singleton (by omega) π).mpr hparts⟩

/-- Transporting a permutation triple along a sheet equivalence `e : Fin n ≃ Fin m` preserves
full-cyclicity of every branch component. -/
theorem isFullCycle_transport_iff {n m : ℕ} (e : Fin n ≃ Fin m)
    (t : TauCeti.PermutationTriple n) (i : Fin 3) :
    ((TauCeti.PermutationTriple.transport e t).component i).IsFullCycle ↔
      (t.component i).IsFullCycle := by
  fin_cases i
  · change ((TauCeti.PermutationTriple.transport e t).component 0).IsFullCycle ↔
      (t.component 0).IsFullCycle
    simp only [TauCeti.PermutationTriple.component_zero,
      TauCeti.PermutationTriple.transport_apply_σ0, Equiv.permCongrHom_coe]
    exact isFullCycle_permCongr_iff e t.σ0
  · change ((TauCeti.PermutationTriple.transport e t).component 1).IsFullCycle ↔
      (t.component 1).IsFullCycle
    simp only [TauCeti.PermutationTriple.component_one,
      TauCeti.PermutationTriple.transport_apply_σ1, Equiv.permCongrHom_coe]
    exact isFullCycle_permCongr_iff e t.σ1
  · change ((TauCeti.PermutationTriple.transport e t).component 2).IsFullCycle ↔
      (t.component 2).IsFullCycle
    simp only [TauCeti.PermutationTriple.component_two,
      TauCeti.PermutationTriple.transport_apply_σinf, Equiv.permCongrHom_coe]
    exact isFullCycle_permCongr_iff e t.σinf

/-- Transporting a permutation triple along `e : Fin n ≃ Fin m` preserves membership in
`Equiv.Perm.fullCycles` at every branch component. -/
theorem mem_fullCycles_transport_iff {n m : ℕ} (e : Fin n ≃ Fin m)
    (t : TauCeti.PermutationTriple n) (i : Fin 3) :
    (TauCeti.PermutationTriple.transport e t).component i ∈ Equiv.Perm.fullCycles m ↔
      t.component i ∈ Equiv.Perm.fullCycles n := by
  have hm : m = n := by simpa using Fintype.card_congr e.symm
  rw [Equiv.Perm.mem_fullCycles, Equiv.Perm.mem_fullCycles, isFullCycle_transport_iff, hm]

/-- Any subgroup of `Perm α` containing a full-cycle permutation acts pretransitively on `α`. -/
theorem isPretransitive_of_isFullCycle_mem {α : Type*} [Fintype α] {G : Subgroup (Perm α)}
    {π : Perm α} (hπ : π.IsFullCycle) (hmem : π ∈ G) : MulAction.IsPretransitive G α :=
  ⟨fun x y ↦
    let ⟨k, hk⟩ := (isFullCycle_iff_forall_exists_pow_apply_eq.mp hπ) x y
    ⟨⟨π ^ k, pow_mem hmem k⟩, hk⟩⟩

/-- A permutation triple of nonzero degree with at least one full-cycle component is connected. -/
theorem isConnected_of_isFullCycle_component {n : ℕ} {t : TauCeti.PermutationTriple n}
    (hn : n ≠ 0) {i : Fin 3} (hcyc : (t.component i).IsFullCycle) : t.IsConnected := by
  rw [TauCeti.PermutationTriple.isConnected_iff]
  refine ⟨hn, isPretransitive_of_isFullCycle_mem hcyc ?_⟩
  fin_cases i
  · change t.component 0 ∈ t.monodromyGroup
    rw [TauCeti.PermutationTriple.component_zero]
    exact t.σ0_mem_monodromyGroup
  · change t.component 1 ∈ t.monodromyGroup
    rw [TauCeti.PermutationTriple.component_one]
    exact t.σ1_mem_monodromyGroup
  · change t.component 2 ∈ t.monodromyGroup
    rw [TauCeti.PermutationTriple.component_two]
    exact t.σinf_mem_monodromyGroup

/-- A permutation triple of nonzero degree whose `0`-component is a full cycle is connected. -/
theorem isConnected_of_isFullCycle_σ0 {n : ℕ} {t : TauCeti.PermutationTriple n}
    (hn : n ≠ 0) (hcyc : t.σ0.IsFullCycle) : t.IsConnected :=
  isConnected_of_isFullCycle_component hn (i := 0)
    (by simpa only [TauCeti.PermutationTriple.component_zero] using hcyc)

/-- A permutation triple of nonzero degree whose `1`-component is a full cycle is connected. -/
theorem isConnected_of_isFullCycle_σ1 {n : ℕ} {t : TauCeti.PermutationTriple n}
    (hn : n ≠ 0) (hcyc : t.σ1.IsFullCycle) : t.IsConnected :=
  isConnected_of_isFullCycle_component hn (i := 1)
    (by simpa only [TauCeti.PermutationTriple.component_one] using hcyc)

/-- A permutation triple of nonzero degree whose `∞`-component is a full cycle is connected. -/
theorem isConnected_of_isFullCycle_σinf {n : ℕ} {t : TauCeti.PermutationTriple n}
    (hn : n ≠ 0) (hcyc : t.σinf.IsFullCycle) : t.IsConnected :=
  isConnected_of_isFullCycle_component hn (i := 2)
    (by simpa only [TauCeti.PermutationTriple.component_two] using hcyc)

/-- Any permutation triple whose `∞`-component lies in `fullCycles n` is connected. -/
theorem isConnected_of_mem_fullCycles_σinf {n : ℕ} {t : TauCeti.PermutationTriple n}
    (hcyc : t.σinf ∈ Equiv.Perm.fullCycles n) : t.IsConnected := by
  rw [Equiv.Perm.mem_fullCycles] at hcyc
  exact isConnected_of_isFullCycle_σinf (by omega) hcyc.2

/-- Any permutation triple whose `∞`-component lies in `Equiv.Perm.cyclicAvoidsFinset n σ τ`
is connected. -/
theorem isConnected_of_mem_cyclicAvoidsFinset_σinf {n : ℕ} {t : TauCeti.PermutationTriple n}
    {σ τ : PatternPerm} (hcyc : t.σinf ∈ Equiv.Perm.cyclicAvoidsFinset n σ τ) :
    t.IsConnected :=
  isConnected_of_mem_fullCycles_σinf
    (Equiv.Perm.cyclicAvoidsFinset_subset_fullCycles n σ τ hcyc)

/-- For a generating triple of `P` in nonzero degree `n`, `t.σinf.IsFullCycle` holds if and
only if `P.laminf = {n}`. -/
theorem isFullCycle_σinf_iff_laminf_eq {n : ℕ} {P : TauCeti.PassportSpec n}
    {t : TauCeti.PermutationTriple n} (hn : n ≠ 0) (ht : P.IsGeneratingTriple t) :
    t.σinf.IsFullCycle ↔ P.laminf = {n} := by
  rw [isFullCycle_fin_iff_parts_partition_eq_singleton hn, ← t.cycleData_σinf, ht.cycleData_eq]

/-- For a generating triple of `P` in degree `n ≥ 2`, `t.σinf ∈ fullCycles n` holds if and only
if `P.laminf = {n}`. -/
theorem mem_fullCycles_σinf_iff_laminf_eq {n : ℕ} {P : TauCeti.PassportSpec n}
    {t : TauCeti.PermutationTriple n} (hn : 2 ≤ n) (ht : P.IsGeneratingTriple t) :
    t.σinf ∈ Equiv.Perm.fullCycles n ↔ P.laminf = {n} := by
  rw [Equiv.Perm.mem_fullCycles, and_iff_right hn,
    isFullCycle_σinf_iff_laminf_eq (by omega) ht]

/-- Degree-unconstrained equivalence between `t.σinf ∈ fullCycles n` and `2 ≤ n ∧ P.laminf = {n}`
for any generating triple `t` of `P`. -/
theorem mem_fullCycles_σinf_iff_two_le_and_laminf_eq {n : ℕ} {P : TauCeti.PassportSpec n}
    {t : TauCeti.PermutationTriple n} (ht : P.IsGeneratingTriple t) :
    t.σinf ∈ Equiv.Perm.fullCycles n ↔ 2 ≤ n ∧ P.laminf = {n} := by
  rw [mem_fullCycles_iff_parts_partition_eq_singleton, ← t.cycleData_σinf, ht.cycleData_eq]

end FullCycleBridges

section ParityAndRiemannHurwitz

/-- For every permutation triple `t` of degree `n`, `n + c₀ + c₁ + c_∞` is even, where
`c₀, c₁, c_∞` are the cardinalities of the three full cycle partitions in `t.cycleData`. -/
theorem even_sum_card_cycleData_add_degree {n : ℕ} (t : TauCeti.PermutationTriple n) :
    Even (n + t.cycleData.1.card + t.cycleData.2.1.card + t.cycleData.2.2.card) := by
  obtain ⟨k, hk⟩ := t.even_eulerChar
  have hchi := t.eulerChar_eq_cycleCounts
  rw [t.cycleCounts_eq_card_cycleData] at hchi
  dsimp only at hchi
  have hZ : ((n + t.cycleData.1.card + t.cycleData.2.1.card + t.cycleData.2.2.card : ℕ) : ℤ) =
      2 * (k + (n : ℤ)) := by
    omega
  rw [← Int.even_natCast, hZ]
  exact even_two_mul (k + (n : ℤ))

/-- Any passport admitting a generating triple satisfies the parity condition
`Even (n + P.lam0.card + P.lam1.card + P.laminf.card)`. -/
theorem even_card_passport_of_exists_generatingTriple {n : ℕ} {P : TauCeti.PassportSpec n}
    (hex : ∃ t : TauCeti.PermutationTriple n, P.IsGeneratingTriple t) :
    Even (n + P.lam0.card + P.lam1.card + P.laminf.card) := by
  obtain ⟨t, ht⟩ := hex
  have ⟨_, h0, h1, hinf⟩ := TauCeti.PassportSpec.isGeneratingTriple_iff.mp ht
  have hev := even_sum_card_cycleData_add_degree t
  rwa [h0, h1, hinf] at hev

/-- If a passport `P` with pretransitive reference subgroup `P.G` admits a generating triple,
then both the parity condition `Even (n + |λ₀| + |λ₁| + |λ_∞|)` and the Euler bound
`|λ₀| + |λ₁| + |λ_∞| ≤ n + 2` hold. -/
theorem parity_and_eulerBound_of_exists_generatingTriple {n : ℕ} {P : TauCeti.PassportSpec n}
    (hG : MulAction.IsPretransitive P.G (Fin n))
    (hex : ∃ t : TauCeti.PermutationTriple n, P.IsGeneratingTriple t) :
    Even (n + P.lam0.card + P.lam1.card + P.laminf.card) ∧
      P.lam0.card + P.lam1.card + P.laminf.card ≤ n + 2 := by
  refine ⟨even_card_passport_of_exists_generatingTriple hex, ?_⟩
  obtain ⟨t, ht⟩ := hex
  have ⟨_, h0, h1, hinf⟩ := TauCeti.PassportSpec.isGeneratingTriple_iff.mp ht
  rcases eq_or_ne n 0 with rfl | hn
  · have hlam0 : P.lam0 = 0 := by
      rw [← h0, t.cycleData_σ0, Equiv.Perm.parts_partition_eq_zero_iff.mpr (by simp)]
    have hlam1 : P.lam1 = 0 := by
      rw [← h1, t.cycleData_σ1, Equiv.Perm.parts_partition_eq_zero_iff.mpr (by simp)]
    have hlaminf : P.laminf = 0 := by
      rw [← hinf, t.cycleData_σinf, Equiv.Perm.parts_partition_eq_zero_iff.mpr (by simp)]
    simp [hlam0, hlam1, hlaminf]
  · have hconn : t.IsConnected := ht.isConnected hn hG
    have hle := hconn.eulerChar_le_two
    rw [t.eulerChar_eq_cycleCounts, t.cycleCounts_eq_card_cycleData, h0, h1, hinf] at hle
    dsimp only at hle
    omega

/-- Unicellular parity criterion: if `P.laminf = {n}` and `P` admits a generating triple, then
`n + 1 + P.lam0.card + P.lam1.card` is even. -/
theorem unicellular_parity_of_exists_generatingTriple {n : ℕ} {P : TauCeti.PassportSpec n}
    (hinf : P.laminf = {n})
    (hex : ∃ t : TauCeti.PermutationTriple n, P.IsGeneratingTriple t) :
    Even (n + 1 + P.lam0.card + P.lam1.card) := by
  have hev := even_card_passport_of_exists_generatingTriple hex
  rw [hinf, Multiset.card_singleton] at hev
  have hcomm : n + 1 + P.lam0.card + P.lam1.card =
      n + P.lam0.card + P.lam1.card + 1 := by omega
  rwa [hcomm]

/-- Unicellular parity and Euler bound without pretransitivity hypotheses: `P.laminf = {n}`
and an existing generating triple force `n ≠ 0`, connectedness, parity, and
`P.lam0.card + P.lam1.card ≤ n + 1`. -/
theorem unicellular_parity_and_eulerBound_of_exists_generatingTriple {n : ℕ}
    {P : TauCeti.PassportSpec n} (hinf : P.laminf = {n})
    (hex : ∃ t : TauCeti.PermutationTriple n, P.IsGeneratingTriple t) :
    Even (n + 1 + P.lam0.card + P.lam1.card) ∧ P.lam0.card + P.lam1.card ≤ n + 1 := by
  refine ⟨unicellular_parity_of_exists_generatingTriple hinf hex, ?_⟩
  obtain ⟨t, ht⟩ := hex
  have ⟨_, h0, h1, htinf⟩ := TauCeti.PassportSpec.isGeneratingTriple_iff.mp ht
  have hparts : t.σinf.partition.parts = {n} := by
    rw [← t.cycleData_σinf, htinf, hinf]
  have hn : n ≠ 0 := by
    rintro rfl
    have hzero : t.σinf.partition.parts = 0 := by simp
    rw [hzero] at hparts
    exact absurd (congrArg Multiset.card hparts) (by simp)
  have hfull : t.σinf.IsFullCycle :=
    (isFullCycle_fin_iff_parts_partition_eq_singleton hn t.σinf).mpr hparts
  have hconn : t.IsConnected := isConnected_of_isFullCycle_σinf hn hfull
  have hle := hconn.eulerChar_le_two
  rw [t.eulerChar_eq_cycleCounts, t.cycleCounts_eq_card_cycleData, h0, h1, htinf, hinf,
    Multiset.card_singleton] at hle
  dsimp only at hle
  omega

/-- For any degree-`n` permutation triple `t` with `t.σinf ∈ Equiv.Perm.fullCycles n`, `t` is
connected and satisfies the unicellular Euler characteristic and Riemann–Hurwitz genus
identities. -/
theorem fullCycleTriple_riemannHurwitz_genus {n : ℕ} {t : TauCeti.PermutationTriple n}
    (hcyc : t.σinf ∈ Equiv.Perm.fullCycles n) :
    t.IsConnected ∧
      t.eulerChar = (TauCeti.orbitCount t.σ0 : ℤ) + TauCeti.orbitCount t.σ1 + 1 - n ∧
      2 * t.genus + TauCeti.orbitCount t.σ0 + TauCeti.orbitCount t.σ1 = n + 1 := by
  have hconn : t.IsConnected := isConnected_of_mem_fullCycles_σinf hcyc
  have horb : TauCeti.orbitCount t.σinf = 1 :=
    ((mem_fullCycles_iff_orbitCount_eq_one t.σinf).mp hcyc).2
  have heuler :
      t.eulerChar = (TauCeti.orbitCount t.σ0 : ℤ) + TauCeti.orbitCount t.σ1 + 1 - n := by
    rw [t.eulerChar_def, horb]
    push_cast
    ring
  have hrh : 2 * t.genus + TauCeti.orbitCount t.σ0 + TauCeti.orbitCount t.σ1 = n + 1 := by
    have h2 := hconn.two_sub_two_mul_genus
    rw [heuler] at h2
    omega
  exact ⟨hconn, heuler, hrh⟩

/-- Specialization of `fullCycleTriple_riemannHurwitz_genus` to a generating triple `g` of a
unicellular passport `P` with `2 ≤ n` and `P.laminf = {n}`. -/
theorem fullCyclePassport_riemannHurwitz_genus {n : ℕ} {P : TauCeti.PassportSpec n}
    (hn : 2 ≤ n) (hinf : P.laminf = {n}) (g : P.GeneratingTriple) :
    g.1.σinf ∈ Equiv.Perm.fullCycles n ∧
      g.1.IsConnected ∧
      g.1.eulerChar = (P.lam0.card : ℤ) + P.lam1.card + 1 - n ∧
      2 * g.1.genus + P.lam0.card + P.lam1.card = n + 1 := by
  have hcyc : g.1.σinf ∈ Equiv.Perm.fullCycles n :=
    (mem_fullCycles_σinf_iff_laminf_eq hn g.2).mpr hinf
  obtain ⟨hconn, heuler, hrh⟩ := fullCycleTriple_riemannHurwitz_genus hcyc
  have ⟨_, h0, h1, _⟩ := TauCeti.PassportSpec.isGeneratingTriple_iff.mp g.2
  have hc0 : TauCeti.orbitCount g.1.σ0 = P.lam0.card := by
    rw [Equiv.Perm.orbitCount_eq_card_parts_partition, ← g.1.cycleData_σ0, h0]
  have hc1 : TauCeti.orbitCount g.1.σ1 = P.lam1.card := by
    rw [Equiv.Perm.orbitCount_eq_card_parts_partition, ← g.1.cycleData_σ1, h1]
  rw [hc0, hc1] at heuler hrh
  exact ⟨hcyc, hconn, heuler, hrh⟩

end ParityAndRiemannHurwitz

section CycleFormAdmissibility

/-- Conjugating a passport specification by a cycle-form permutation preserves admissibility. -/
theorem isAdmissible_conjugate_cycleFormPerm_iff {n : ℕ} (P : TauCeti.PassportSpec n)
    {π : Perm (Fin n)} (hπ : π.IsFullCycle) (a : Fin n) :
    (P.conjugate (π.cycleFormPerm hπ a)).IsAdmissible ↔ P.IsAdmissible :=
  TauCeti.PassportSpec.isAdmissible_conjugate_iff P (π.cycleFormPerm hπ a)

/-- A full cycle `π` lies in the reference subgroup of `P.conjugate (π.cycleFormPerm hπ a)` if
and only if `finRotate n ∈ P.G`. -/
theorem mem_conjugate_cycleFormPerm_G_iff {n : ℕ} (P : TauCeti.PassportSpec n)
    {π : Perm (Fin n)} (hπ : π.IsFullCycle) (a : Fin n) :
    π ∈ (P.conjugate (π.cycleFormPerm hπ a)).G ↔ finRotate n ∈ P.G := by
  rw [TauCeti.PassportSpec.conjugate_G, Subgroup.mem_map]
  constructor
  · rintro ⟨g, hg, hconj⟩
    have hmul : (MulAut.conj (π.cycleFormPerm hπ a)).toMonoidHom g =
        (MulAut.conj (π.cycleFormPerm hπ a)).toMonoidHom (finRotate n) := by
      simpa [MulAut.conj_apply] using
        hconj.trans (Equiv.Perm.cycleFormPerm_conj_finRotate π hπ a).symm
    have hginj : g = finRotate n := (MulAut.conj (π.cycleFormPerm hπ a)).injective hmul
    exact hginj ▸ hg
  · intro hfin
    refine ⟨finRotate n, hfin, ?_⟩
    simpa [MulAut.conj_apply] using Equiv.Perm.cycleFormPerm_conj_finRotate π hπ a

/-- When `finRotate n ∈ P.G`, conjugating `P` by `π.cycleFormPerm hπ a` places the full cycle
`π` inside the conjugated reference subgroup (making it pretransitive), so admissibility reduces
to the three partition conditions alone. -/
theorem cycleFormPerm_admissiblePassport_iff {n : ℕ} (P : TauCeti.PassportSpec n)
    {π : Perm (Fin n)} (hπ : π.IsFullCycle) (a : Fin n) (hfin : finRotate n ∈ P.G) :
    (P.conjugate (π.cycleFormPerm hπ a)).IsAdmissible ↔
      ∀ i : Fin 3, (P.partition i).sum = n ∧ ∀ j ∈ P.partition i, 0 < j := by
  have hn : n ≠ 0 := Nat.ne_of_gt a.pos
  have hmem : π ∈ (P.conjugate (π.cycleFormPerm hπ a)).G :=
    (mem_conjugate_cycleFormPerm_G_iff P hπ a).mpr hfin
  have htrans : MulAction.IsPretransitive (P.conjugate (π.cycleFormPerm hπ a)).G (Fin n) :=
    isPretransitive_of_isFullCycle_mem hπ hmem
  rw [TauCeti.PassportSpec.isAdmissible_iff_partition]
  simp only [TauCeti.PassportSpec.partition_conjugate]
  exact ⟨fun h ↦ h.2.2, fun hpart ↦ ⟨hn, htrans, hpart⟩⟩

/-- Conjugating a passport specification by a standard cycle-form permutation preserves
admissibility. -/
theorem isAdmissible_conjugate_standardCycleForm_iff {n : ℕ} (P : TauCeti.PassportSpec n)
    {π : Perm (Fin n)} (hπ : π.IsFullCycle) (hn : 0 < n) :
    (P.conjugate (π.standardCycleForm hπ hn)).IsAdmissible ↔ P.IsAdmissible :=
  TauCeti.PassportSpec.isAdmissible_conjugate_iff P (π.standardCycleForm hπ hn)

/-- A full cycle `π` lies in the reference subgroup of `P.conjugate (π.standardCycleForm hπ hn)`
if and only if `finRotate n ∈ P.G`. -/
theorem mem_conjugate_standardCycleForm_G_iff {n : ℕ} (P : TauCeti.PassportSpec n)
    {π : Perm (Fin n)} (hπ : π.IsFullCycle) (hn : 0 < n) :
    π ∈ (P.conjugate (π.standardCycleForm hπ hn)).G ↔ finRotate n ∈ P.G := by
  rw [Equiv.Perm.standardCycleForm_def]
  exact mem_conjugate_cycleFormPerm_G_iff P hπ ⟨0, hn⟩

/-- Counterpart of `cycleFormPerm_admissiblePassport_iff` for `Equiv.Perm.standardCycleForm`. -/
theorem standardCycleForm_admissiblePassport_iff {n : ℕ} (P : TauCeti.PassportSpec n)
    {π : Perm (Fin n)} (hπ : π.IsFullCycle) (hn : 0 < n) (hfin : finRotate n ∈ P.G) :
    (P.conjugate (π.standardCycleForm hπ hn)).IsAdmissible ↔
      ∀ i : Fin 3, (P.partition i).sum = n ∧ ∀ j ∈ P.partition i, 0 < j := by
  rw [Equiv.Perm.standardCycleForm_def]
  exact cycleFormPerm_admissiblePassport_iff P hπ ⟨0, hn⟩ hfin

/-- Conjugating a permutation triple `t` with full-cycle `t.σinf` by the inverse of
`t.σinf.cycleFormPerm hcyc a` normalizes its `∞`-component to `finRotate n`. -/
theorem smul_inv_cycleFormPerm_σinf {n : ℕ} {t : TauCeti.PermutationTriple n}
    (hcyc : t.σinf.IsFullCycle) (a : Fin n) :
    ((t.σinf.cycleFormPerm hcyc a)⁻¹ • t).σinf = finRotate n := by
  rw [TauCeti.PermutationTriple.smul_σinf, inv_inv]
  have h := Equiv.Perm.cycleFormPerm_conj_finRotate t.σinf hcyc a
  calc
    (t.σinf.cycleFormPerm hcyc a)⁻¹ * t.σinf * t.σinf.cycleFormPerm hcyc a
      = (t.σinf.cycleFormPerm hcyc a)⁻¹ *
          (t.σinf.cycleFormPerm hcyc a * finRotate n * (t.σinf.cycleFormPerm hcyc a)⁻¹) *
          t.σinf.cycleFormPerm hcyc a := by rw [h]
    _ = finRotate n := by group

/-- Conjugating a permutation triple `t` of positive degree with full-cycle `t.σinf` by the
inverse of `t.σinf.standardCycleForm hcyc hn` normalizes its `∞`-component to `finRotate n`. -/
theorem smul_inv_standardCycleForm_σinf {n : ℕ} {t : TauCeti.PermutationTriple n}
    (hcyc : t.σinf.IsFullCycle) (hn : 0 < n) :
    ((t.σinf.standardCycleForm hcyc hn)⁻¹ • t).σinf = finRotate n := by
  rw [Equiv.Perm.standardCycleForm_def]
  exact smul_inv_cycleFormPerm_σinf hcyc ⟨0, hn⟩

end CycleFormAdmissibility

section ConjugationAndNormalizer

/-- Simultaneous sheet relabeling by `τ : Perm (Fin n)` carries a generating triple of `P` to a
generating triple of `P.conjugate τ` while preserving cycle data, Euler characteristic, genus, and
full-cycle membership at `∞`. -/
theorem generatingTriple_conjugation_passportInvariant {n : ℕ} {P : TauCeti.PassportSpec n}
    (g : P.GeneratingTriple) (τ : Perm (Fin n)) :
    (P.conjugate τ).IsGeneratingTriple (τ • g.1) ∧
      (τ • g.1).cycleData = (P.lam0, P.lam1, P.laminf) ∧
      (τ • g.1).eulerChar = g.1.eulerChar ∧
      (τ • g.1).genus = g.1.genus ∧
      ((τ • g.1).σinf ∈ Equiv.Perm.fullCycles n ↔ g.1.σinf ∈ Equiv.Perm.fullCycles n) := by
  refine ⟨(TauCeti.PassportSpec.isGeneratingTriple_conjugate_smul_iff τ).mpr g.2, ?_, ?_, ?_, ?_⟩
  · rw [TauCeti.PermutationTriple.cycleData_smul, g.2.cycleData_eq]
  · exact TauCeti.PermutationTriple.eulerChar_smul τ g.1
  · exact TauCeti.PermutationTriple.genus_smul τ g.1
  · rw [TauCeti.PermutationTriple.smul_σinf, Equiv.Perm.mem_fullCycles, Equiv.Perm.mem_fullCycles,
      Equiv.Perm.isFullCycle_conj_iff]

/-- Conjugating a generating triple `g` of `P` by an element of the normalizer of `P.G` stays
within `P.GeneratingTriple`, preserves the passport isomorphism class `g.toClass hn hG`, and
preserves cycle data, Euler characteristic, genus, and full-cycle membership at `∞`. -/
theorem generatingTriple_normalizer_passportInvariant {n : ℕ} {P : TauCeti.PassportSpec n}
    (hn : n ≠ 0) (hG : MulAction.IsPretransitive P.G (Fin n)) (g : P.GeneratingTriple)
    (τ : Subgroup.normalizer (P.G : Set (Perm (Fin n)))) :
    P.IsGeneratingTriple (τ • g).1 ∧
      TauCeti.PassportSpec.HasPassport ((τ • g).toConnectedTriple hn hG) P ∧
      (τ • g).toClass hn hG = g.toClass hn hG ∧
      (τ • g).1.cycleData = (P.lam0, P.lam1, P.laminf) ∧
      (τ • g).1.eulerChar = g.1.eulerChar ∧
      (τ • g).1.genus = g.1.genus ∧
      ((τ • g).1.σinf ∈ Equiv.Perm.fullCycles n ↔ g.1.σinf ∈ Equiv.Perm.fullCycles n) := by
  refine ⟨(τ • g).2,
    TauCeti.PassportSpec.GeneratingTriple.hasPassport_toConnectedTriple hn hG (τ • g),
    TauCeti.PassportSpec.GeneratingTriple.toClass_smul hn hG τ g, ?_, ?_, ?_, ?_⟩
  · exact (τ • g).2.cycleData_eq
  · rw [TauCeti.PassportSpec.GeneratingTriple.coe_smul]
    exact TauCeti.PermutationTriple.eulerChar_smul (τ : Perm (Fin n)) g.1
  · rw [TauCeti.PassportSpec.GeneratingTriple.coe_smul]
    exact TauCeti.PermutationTriple.genus_smul (τ : Perm (Fin n)) g.1
  · rw [TauCeti.PassportSpec.GeneratingTriple.coe_smul, TauCeti.PermutationTriple.smul_σinf,
      Equiv.Perm.mem_fullCycles, Equiv.Perm.mem_fullCycles, Equiv.Perm.isFullCycle_conj_iff]

/-- Every generating triple `g` of a passport `P` whose `∞`-component is a full cycle admits a
conjugating permutation `τ` such that `τ • g.1` generates `P.conjugate τ` with `σinf = finRotate n`
and `finRotate n ∈ (P.conjugate τ).G`. -/
theorem exists_conjugate_generatingTriple_σinf_eq_finRotate {n : ℕ}
    {P : TauCeti.PassportSpec n} (g : P.GeneratingTriple) (hcyc : g.1.σinf.IsFullCycle) :
    ∃ τ : Perm (Fin n),
      (P.conjugate τ).IsGeneratingTriple (τ • g.1) ∧
        (τ • g.1).σinf = finRotate n ∧
        finRotate n ∈ (P.conjugate τ).G := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hgen := (generatingTriple_conjugation_passportInvariant g 1).1
    have hσ : ((1 : Perm (Fin 0)) • g.1).σinf = finRotate 0 := Subsingleton.elim _ _
    exact ⟨1, hgen, hσ, hσ ▸ hgen.σinf_mem⟩
  · let τ : Perm (Fin n) := (g.1.σinf.standardCycleForm hcyc hn)⁻¹
    have hgen := (generatingTriple_conjugation_passportInvariant g τ).1
    have hσ : (τ • g.1).σinf = finRotate n := smul_inv_standardCycleForm_σinf hcyc hn
    exact ⟨τ, hgen, hσ, hσ ▸ hgen.σinf_mem⟩

end ConjugationAndNormalizer

section PassportLabelRoundtrip

/-- Roundtrip invariants of a `TauCeti.PassportLabel`: positive bounded group number,
self-labeling of `L.toPassportSpec`, pretransitivity of its reference subgroup, and reduction of
admissibility to the three partition conditions. -/
theorem passportLabel_specRoundtrip_invariants {n : ℕ} (L : TauCeti.PassportLabel n) :
    0 < L.groupNumber ∧
      L.groupNumber ≤ TauCeti.numTransitiveGroups n ∧
      L.toPassportSpec.HasLabel L ∧
      MulAction.IsPretransitive L.toPassportSpec.G (Fin n) ∧
      (L.toPassportSpec.IsAdmissible ↔
        (L.lam0.sum = n ∧ ∀ i ∈ L.lam0, 0 < i) ∧
          (L.lam1.sum = n ∧ ∀ i ∈ L.lam1, 0 < i) ∧
          (L.laminf.sum = n ∧ ∀ i ∈ L.laminf, 0 < i)) := by
  have hn : n ≠ 0 := (TauCeti.pos_of_transitiveGroupIndex L.group).ne'
  have htrans : MulAction.IsPretransitive L.toPassportSpec.G (Fin n) := by
    rw [TauCeti.PassportLabel.toPassportSpec_G]
    exact TauCeti.isPretransitive_referenceSubgroup n L.group
  refine ⟨L.groupNumber_pos, L.groupNumber_le, L.hasLabel_toPassportSpec, htrans, ?_⟩
  rw [TauCeti.PassportSpec.isAdmissible_iff_partition]
  simp only [Fin.forall_fin_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    IsEmpty.forall_iff, and_true, TauCeti.PassportSpec.partition_zero,
    TauCeti.PassportSpec.partition_one, TauCeti.PassportSpec.partition_two,
    TauCeti.PassportLabel.toPassportSpec_lam0, TauCeti.PassportLabel.toPassportSpec_lam1,
    TauCeti.PassportLabel.toPassportSpec_laminf]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hn, htrans, h⟩⟩

/-- Any passport specification carrying label `L` has the same `passportSize`, admissibility, and
connected triple invariants (`HasPassport`, `cycleData`, `eulerChar`) as `L.toPassportSpec`. -/
theorem passportSpec_of_hasLabel_invariants {n : ℕ} {P : TauCeti.PassportSpec n}
    {L : TauCeti.PassportLabel n} (hPL : P.HasLabel L) :
    P.passportSize = L.toPassportSpec.passportSize ∧
      (P.IsAdmissible ↔ L.toPassportSpec.IsAdmissible) ∧
      MulAction.IsPretransitive P.G (Fin n) ∧
      (∀ t : TauCeti.ConnectedTriple n, TauCeti.PassportSpec.HasPassport t P →
        TauCeti.PassportSpec.HasPassport t L.toPassportSpec ∧
          t.1.cycleData = (L.lam0, L.lam1, L.laminf) ∧
          t.1.eulerChar = (L.lam0.card : ℤ) + L.lam1.card + L.laminf.card - n) := by
  obtain ⟨τ, hτ⟩ :=
    (TauCeti.PassportSpec.hasLabel_iff_exists_conjugate_eq_toPassportSpec P L).mp hPL
  have hlab := (TauCeti.PassportSpec.hasLabel_iff P L).mp hPL
  refine ⟨?_, ?_, hlab.1.isPretransitive, fun t ht ↦ ?_⟩
  · rw [← hτ, TauCeti.PassportSpec.passportSize_conjugate]
  · rw [← hτ, TauCeti.PassportSpec.isAdmissible_conjugate_iff]
  · have htL : TauCeti.PassportSpec.HasPassport t L.toPassportSpec := by
      rwa [← hτ, TauCeti.PassportSpec.hasPassport_conjugate_iff]
    have htp := (TauCeti.PassportSpec.hasPassport_iff t P).mp ht
    have hcd : t.1.cycleData = (L.lam0, L.lam1, L.laminf) :=
      Prod.ext (htp.2.1.trans hlab.2.1)
        (Prod.ext (htp.2.2.1.trans hlab.2.2.1) (htp.2.2.2.trans hlab.2.2.2))
    have hchi : t.1.eulerChar = (L.lam0.card : ℤ) + L.lam1.card + L.laminf.card - n := by
      rw [t.1.eulerChar_eq_cycleCounts, t.1.cycleCounts_eq_card_cycleData,
        htp.2.1, htp.2.2.1, htp.2.2.2, hlab.2.1, hlab.2.2.1, hlab.2.2.2]
    exact ⟨htL, hcd, hchi⟩

/-- Every generating triple of a labeled passport `P` (`P.HasLabel L`) is connected with cycle
data and Euler characteristic determined directly by `L`. -/
theorem generatingTriple_of_hasLabel_invariants {n : ℕ} {P : TauCeti.PassportSpec n}
    {L : TauCeti.PassportLabel n} (hPL : P.HasLabel L)
    {t : TauCeti.PermutationTriple n} (ht : P.IsGeneratingTriple t) :
    t.IsConnected ∧
      t.cycleData = (L.lam0, L.lam1, L.laminf) ∧
      t.eulerChar = (L.lam0.card : ℤ) + L.lam1.card + L.laminf.card - n := by
  have hn : n ≠ 0 := (TauCeti.pos_of_transitiveGroupIndex L.group).ne'
  have hlab := (TauCeti.PassportSpec.hasLabel_iff P L).mp hPL
  have hconn : t.IsConnected := ht.isConnected hn hlab.1.isPretransitive
  let hc : TauCeti.ConnectedTriple n := ⟨t, hconn⟩
  have hpass : TauCeti.PassportSpec.HasPassport hc P :=
    (TauCeti.PassportSpec.isGeneratingTriple_iff_monodromyGroup_eq_and_hasPassport.mp ht).2
  have hinv := (passportSpec_of_hasLabel_invariants hPL).2.2.2 hc hpass
  exact ⟨hconn, hinv.2.1, hinv.2.2⟩

/-- For any nonzero-degree permutation triple `t` with full-cycle `t.σinf`, the induced connected
triple `tc := ⟨t, isConnected_of_isFullCycle_σinf hn hcyc⟩` produces a unicellular admissible
passport `tc.passportOf` with `laminf = {n}`, generating triple `t`, and positive
`passportSize`. -/
theorem passportOf_toConnected_of_isFullCycle_σinf {n : ℕ} {t : TauCeti.PermutationTriple n}
    (hn : n ≠ 0) (hcyc : t.σinf.IsFullCycle) :
    let tc : TauCeti.ConnectedTriple n := ⟨t, isConnected_of_isFullCycle_σinf hn hcyc⟩
    tc.passportOf.G = t.monodromyGroup ∧
      tc.passportOf.lam0 = t.cycleData.1 ∧
      tc.passportOf.lam1 = t.cycleData.2.1 ∧
      tc.passportOf.laminf = {n} ∧
      tc.passportOf.IsAdmissible ∧
      tc.passportOf.IsGeneratingTriple t ∧
      0 < tc.passportOf.passportSize := by
  intro tc
  have hlaminf : tc.passportOf.laminf = {n} := by
    rw [tc.passportOf_laminf, t.cycleData_σinf,
      (isFullCycle_fin_iff_parts_partition_eq_singleton hn t.σinf).mp hcyc]
  have hgen : tc.passportOf.IsGeneratingTriple t := by
    rw [TauCeti.PassportSpec.isGeneratingTriple_iff]
    exact ⟨tc.passportOf_G.symm, tc.passportOf_lam0.symm, tc.passportOf_lam1.symm,
      tc.passportOf_laminf.symm⟩
  exact ⟨tc.passportOf_G, tc.passportOf_lam0, tc.passportOf_lam1, hlaminf,
    tc.isAdmissible_passportOf, hgen, tc.passportSize_passportOf_pos⟩

end PassportLabelRoundtrip

section Witnesses

/-- Positive degree-4 witness unifying `PatternPerm.perm1324`, cycle-form avoidance
`Equiv.Perm.cyclicAvoidsFinset`, full-cycle monodromy, `PassportLabel`, and genus `0`:
with `t.σ0 = swap 1 2` (containing `1324` with partition `{2, 1, 1}`),
`t.σ1 = (finRotate 4)⁻¹ * (swap 1 2)⁻¹` (a 3-cycle with partition `{3, 1}`), and
`t.σinf = (t.σ1 * t.σ0)⁻¹ = finRotate 4`, `t` generates `S₄` (`4T5`) and realizes the admissible
label `⟨4, {2, 1, 1}, {3, 1}, {4}⟩` in genus `0`. -/
theorem perm1324_cycleType_passport_witness :
    let t : TauCeti.PermutationTriple 4 :=
      TauCeti.PermutationTriple.ofTwo (Equiv.swap (1 : Fin 4) 2)
        ((finRotate 4)⁻¹ * (Equiv.swap (1 : Fin 4) 2)⁻¹)
    let L : TauCeti.PassportLabel 4 := ⟨⟨4, by simp⟩, {2, 1, 1}, {3, 1}, {4}⟩
    t.σ0.ContainsPattern PatternPerm.perm1324 ∧
      t.σinf ∈
        Equiv.Perm.cyclicAvoidsFinset 4 PatternPerm.perm2431 PatternPerm.perm1324 ∧
      t.σinf ∈ Equiv.Perm.fullCycles 4 ∧
      t.IsConnected ∧
      t.genus = 0 ∧
      L.toPassportSpec.IsAdmissible ∧
      L.toPassportSpec.IsGeneratingTriple t := by
  intro t L
  have hσinf : t.σinf = finRotate 4 := by
    simp only [t, TauCeti.PermutationTriple.ofTwo_σinf]
    group
  have hpat : t.σ0.ContainsPattern PatternPerm.perm1324 := by
    simpa only [t, TauCeti.PermutationTriple.ofTwo_σ0] using Equiv.Perm.perm1324_witness_fin4.1
  have havoid :
      t.σinf ∈ Equiv.Perm.cyclicAvoidsFinset 4 PatternPerm.perm2431 PatternPerm.perm1324 :=
    hσinf ▸ Equiv.Perm.finRotate_four_mem_cyclicAvoidsFinset
  have hfull : t.σinf ∈ Equiv.Perm.fullCycles 4 :=
    hσinf ▸ Equiv.Perm.finRotate_mem_fullCycles.mpr (by omega)
  have hpart0 : t.σ0.partition.parts = {2, 1, 1} := by
    rw [show t.σ0 = Equiv.swap (1 : Fin 4) 2 from rfl,
      Equiv.Perm.parts_partition_swap (by decide : (1 : Fin 4) ≠ 2)]
    simp [Multiset.replicate_succ]
  have hpart1 : t.σ1.partition.parts = {3, 1} := by
    have hc : t.σ1.computedCycleType = {3, 1} := by decide +kernel
    simpa only [Equiv.Perm.computedCycleType_eq_fullCycleType, Equiv.Perm.fullCycleType_def]
      using hc
  have hpartinf : t.σinf.partition.parts = {4} := by
    rw [hσinf]
    exact TauCeti.parts_partition_finRotate (by decide)
  have horb0 : TauCeti.orbitCount t.σ0 = 3 := by
    rw [Equiv.Perm.orbitCount_eq_card_parts_partition, hpart0]
    decide
  have horb1 : TauCeti.orbitCount t.σ1 = 2 := by
    rw [Equiv.Perm.orbitCount_eq_card_parts_partition, hpart1]
    decide
  obtain ⟨hconn, -, hrh⟩ := fullCycleTriple_riemannHurwitz_genus hfull
  have hgenus : t.genus = 0 := by
    rw [horb0, horb1] at hrh
    omega
  have hadm : L.toPassportSpec.IsAdmissible := by
    refine (passportLabel_specRoundtrip_invariants L).2.2.2.2.mpr ⟨?_, ?_, ?_⟩
    · exact ⟨by decide, by dsimp only [L]; decide⟩
    · exact ⟨by decide, by dsimp only [L]; decide⟩
    · exact ⟨by decide, by dsimp only [L]; decide⟩
  have hmono : t.monodromyGroup = ⊤ := by
    refine top_le_iff.mp ?_
    have hadj : (2 : Fin 4) = finRotate 4 1 := by decide
    have hcyc4 : (finRotate 4).IsCycle := isCycle_finRotate (n := 2)
    have hsupp4 : (finRotate 4).support = Finset.univ := support_finRotate (n := 2)
    have hcl : Subgroup.closure {finRotate 4, Equiv.swap (1 : Fin 4) (finRotate 4 1)} = ⊤ :=
      Equiv.Perm.closure_cycle_adjacent_swap hcyc4 hsupp4 1
    rw [← hcl, Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hσinf ▸ t.σinf_mem_monodromyGroup
    · rw [← hadj]
      exact t.σ0_mem_monodromyGroup
  have hgen : L.toPassportSpec.IsGeneratingTriple t := by
    rw [TauCeti.PassportSpec.isGeneratingTriple_iff, TauCeti.PassportLabel.toPassportSpec_G,
      TauCeti.PassportLabel.toPassportSpec_lam0, TauCeti.PassportLabel.toPassportSpec_lam1,
      TauCeti.PassportLabel.toPassportSpec_laminf]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hmono, TauCeti.referenceSubgroup_four_four]
    · rw [t.cycleData_σ0, hpart0]
    · rw [t.cycleData_σ1, hpart1]
    · rw [t.cycleData_σinf, hpartinf]
  exact ⟨hpat, havoid, hfull, hconn, hgenus, hadm, hgen⟩

private lemma forall_partition_sum_pos {n : ℕ} {P : TauCeti.PassportSpec n}
    (h0 : P.lam0.sum = n ∧ ∀ j ∈ P.lam0, 0 < j)
    (h1 : P.lam1.sum = n ∧ ∀ j ∈ P.lam1, 0 < j)
    (h2 : P.laminf.sum = n ∧ ∀ j ∈ P.laminf, 0 < j) :
    ∀ i : Fin 3, (P.partition i).sum = n ∧ ∀ j ∈ P.partition i, 0 < j := by
  intro i
  fin_cases i
  · change (P.partition 0).sum = n ∧ ∀ j ∈ P.partition 0, 0 < j
    rwa [TauCeti.PassportSpec.partition_zero]
  · change (P.partition 1).sum = n ∧ ∀ j ∈ P.partition 1, 0 < j
    rwa [TauCeti.PassportSpec.partition_one]
  · change (P.partition 2).sum = n ∧ ∀ j ∈ P.partition 2, 0 < j
    rwa [TauCeti.PassportSpec.partition_two]

/-- Negative sharpness witness (a): on `Fin 3`, `P := ⟨⊤, {3}, {3}, {2, 1}⟩` is admissible yet
violates the parity criterion `Even (3 + |λ₀| + |λ₁| + |λ_∞|)`, so it admits no generating
triple. -/
theorem parity_sharpness_witness_fin3 :
    let P : TauCeti.PassportSpec 3 := ⟨⊤, {3}, {3}, {2, 1}⟩
    P.IsAdmissible ∧
      ¬ Even (3 + P.lam0.card + P.lam1.card + P.laminf.card) ∧
      ¬ ∃ t : TauCeti.PermutationTriple 3, P.IsGeneratingTriple t := by
  intro P
  have htop : MulAction.IsPretransitive (⊤ : Subgroup (Perm (Fin 3))) (Fin 3) :=
    ⟨fun x y ↦ ⟨⟨Equiv.swap x y, Subgroup.mem_top _⟩, Equiv.swap_apply_left x y⟩⟩
  have hadm : P.IsAdmissible := by
    rw [TauCeti.PassportSpec.isAdmissible_iff_partition]
    exact ⟨by decide, htop, forall_partition_sum_pos
      ⟨by decide, by dsimp only [P]; decide⟩
      ⟨by decide, by dsimp only [P]; decide⟩
      ⟨by decide, by dsimp only [P]; decide⟩⟩
  have hodd : ¬ Even (3 + P.lam0.card + P.lam1.card + P.laminf.card) := by
    have hval : 3 + P.lam0.card + P.lam1.card + P.laminf.card = 7 := by decide
    rw [hval]
    decide
  have hno : ¬ ∃ t : TauCeti.PermutationTriple 3, P.IsGeneratingTriple t :=
    fun hex ↦ hodd (even_card_passport_of_exists_generatingTriple hex)
  exact ⟨hadm, hodd, hno⟩

/-- Negative sharpness witness for the Euler bound: on `Fin 3`, `P := ⟨⊤, {1, 1, 1}, {1, 1, 1},
{1, 1, 1}⟩` is admissible and satisfies the parity condition `Even (3 + 3 + 3 + 3)`, yet violates
`|λ₀| + |λ₁| + |λ_∞| ≤ 3 + 2`, so it admits no generating triple. -/
theorem eulerBound_sharpness_witness_fin3 :
    let P : TauCeti.PassportSpec 3 := ⟨⊤, {1, 1, 1}, {1, 1, 1}, {1, 1, 1}⟩
    P.IsAdmissible ∧
      Even (3 + P.lam0.card + P.lam1.card + P.laminf.card) ∧
      ¬ (P.lam0.card + P.lam1.card + P.laminf.card ≤ 3 + 2) ∧
      ¬ ∃ t : TauCeti.PermutationTriple 3, P.IsGeneratingTriple t := by
  intro P
  have htop : MulAction.IsPretransitive (⊤ : Subgroup (Perm (Fin 3))) (Fin 3) :=
    ⟨fun x y ↦ ⟨⟨Equiv.swap x y, Subgroup.mem_top _⟩, Equiv.swap_apply_left x y⟩⟩
  have hadm : P.IsAdmissible := by
    rw [TauCeti.PassportSpec.isAdmissible_iff_partition]
    exact ⟨by decide, htop, forall_partition_sum_pos
      ⟨by decide, by dsimp only [P]; decide⟩
      ⟨by decide, by dsimp only [P]; decide⟩
      ⟨by decide, by dsimp only [P]; decide⟩⟩
  have hev : Even (3 + P.lam0.card + P.lam1.card + P.laminf.card) := by
    have hval : 3 + P.lam0.card + P.lam1.card + P.laminf.card = 12 := by decide
    rw [hval]
    decide
  have hnotle : ¬ (P.lam0.card + P.lam1.card + P.laminf.card ≤ 3 + 2) := by decide
  have hno : ¬ ∃ t : TauCeti.PermutationTriple 3, P.IsGeneratingTriple t :=
    fun hex ↦ hnotle (parity_and_eulerBound_of_exists_generatingTriple htop hex).2
  exact ⟨hadm, hev, hnotle, hno⟩

/-- Negative sharpness witness (b): on `Fin 2`, `P := ⟨⊥, {2}, {2}, {2}⟩` satisfies all three
partition conditions yet `finRotate 2 ∉ P.G`, so conjugating by `cycleFormPerm` does not yield an
admissible passport. -/
theorem cycleFormPerm_admissibility_sharpness_fin2 :
    let P : TauCeti.PassportSpec 2 := ⟨⊥, {2}, {2}, {2}⟩
    let hπ : (finRotate 2).IsFullCycle := Equiv.Perm.isFullCycle_finRotate 2
    (∀ i : Fin 3, (P.partition i).sum = 2 ∧ ∀ j ∈ P.partition i, 0 < j) ∧
      finRotate 2 ∉ P.G ∧
      ¬ (P.conjugate ((finRotate 2).cycleFormPerm hπ 0)).IsAdmissible := by
  intro P hπ
  have hpart : ∀ i : Fin 3, (P.partition i).sum = 2 ∧ ∀ j ∈ P.partition i, 0 < j :=
    forall_partition_sum_pos
      ⟨by decide, by dsimp only [P]; decide⟩
      ⟨by decide, by dsimp only [P]; decide⟩
      ⟨by decide, by dsimp only [P]; decide⟩
  have hnotmem : finRotate 2 ∉ P.G := by
    simp only [P, Subgroup.mem_bot]
    decide
  have hnotadm : ¬ (P.conjugate ((finRotate 2).cycleFormPerm hπ 0)).IsAdmissible := by
    rw [isAdmissible_conjugate_cycleFormPerm_iff, TauCeti.PassportSpec.isAdmissible_iff_partition]
    rintro ⟨-, htrans, -⟩
    obtain ⟨g, hg⟩ := htrans.exists_smul_eq (0 : Fin 2) 1
    have hbot : (g : Perm (Fin 2)) = 1 := Subgroup.mem_bot.mp g.2
    simp [Subgroup.smul_def, hbot] at hg
  exact ⟨hpart, hnotmem, hnotadm⟩

end Witnesses

end Combinatorics.PassportCyclePatternInterop
