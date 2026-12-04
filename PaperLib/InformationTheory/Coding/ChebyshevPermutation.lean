module

public import PaperLib.GroupTheory.Perm.BandwidthOne
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Rat.Floor
public import TauCeti.GroupTheory.Perm.FiberSubgroup

/-!
# Permutation Codes under Chebyshev Distance and Congruence-Class Subgroups

This module develops the metric and algebraic foundations of permutation codes in the symmetric
group `Equiv.Perm (Fin n)` under the Chebyshev ($\ell_\infty$) distance:

1. **Chebyshev distance on permutations**: `Equiv.Perm.chebyshevDist` measuring
   $\max_{j \in \mathrm{Fin}\,n} |\pi(j) - \sigma(j)|$, together with metric axioms (reflexivity,
   symmetry, triangle inequality, separation), coordinatewise bounds, right-translation invariance,
   inversion symmetry at the identity, upper bound $n - 1$, and equivalence with
   `Equiv.Perm.IsBandwidthOne` at radius $1$ from the identity.
2. **Minimum Chebyshev distance of permutation codes**: `Finset.chebyshevMinDist` and
   `Set.chebyshevMinDist` valued in `ℕ∞` (evaluating to `⊤` on empty and singleton codes, and to
   the minimum pairwise Chebyshev distance on codes of size at least $2$), with characterization
   and attainment APIs.
3. **Congruence-class (direct-product group) permutation codes**: `Equiv.Perm.modResidueSubgroup`
   and `Equiv.Perm.modResidueCode` consisting of permutations preserving residues modulo $d$,
   realized via `TauCeti.fiberSubgroup` with explicit direct-product group isomorphism
   `Equiv.Perm.modResidueSubgroupMulEquivPiPerm`, exact residue-fiber cardinalities, both closed
   cardinality formulas
   $\bigl(\lceil n / d \rceil!\bigr)^{n \bmod d} \bigl(\lfloor n / d \rfloor!\bigr)^{d - n \bmod d}$
   and $\prod_{j=0}^{n-1} (\lfloor j / d \rfloor + 1)$, and exact minimum Chebyshev distance ($d$
   for $1 \le d < n$, and `⊤` for $n \le d$).

## Main declarations

- `Equiv.Perm.chebyshevDist`, `Equiv.Perm.chebyshevDist_def`, `Equiv.Perm.chebyshevDist_self`,
  `Equiv.Perm.chebyshevDist_comm`, `Equiv.Perm.chebyshevDist_triangle`,
  `Equiv.Perm.chebyshevDist_eq_zero_iff`, `Equiv.Perm.chebyshevDist_pos_iff`,
  `Equiv.Perm.natAbs_sub_le_chebyshevDist`, `Equiv.Perm.chebyshevDist_le_iff`,
  `Equiv.Perm.exists_natAbs_sub_eq_chebyshevDist`, `Equiv.Perm.chebyshevDist_mul_right`,
  `Equiv.Perm.chebyshevDist_inv_one`, `Equiv.Perm.chebyshevDist_le_pred`,
  `Equiv.Perm.isBandwidthOne_iff_chebyshevDist_one_le`.
- `Finset.chebyshevMinDist`, `Finset.chebyshevMinDist_def`, `Finset.chebyshevMinDist_empty`,
  `Finset.chebyshevMinDist_singleton`, `Finset.chebyshevMinDist_eq_top_iff`,
  `Finset.chebyshevMinDist_le`, `Finset.le_chebyshevMinDist_iff`,
  `Finset.exists_chebyshevDist_eq_chebyshevMinDist`, `Finset.chebyshevMinDist_anti`,
  `Set.chebyshevMinDist`, `Set.chebyshevMinDist_def`, `Finset.chebyshevMinDist_coe`.
- `Equiv.Perm.modResidueSubgroup`, `Equiv.Perm.mem_modResidueSubgroup_iff`,
  `Equiv.Perm.modResidueSubgroupMulEquivPiPerm`, `Equiv.Perm.modResidueCode`,
  `Equiv.Perm.mem_modResidueCode_iff`, `Equiv.Perm.card_filter_mod_eq`,
  `Equiv.Perm.card_modResidueCode_eq_pow_succ_mul_pow`,
  `Equiv.Perm.card_modResidueCode_eq_pow_factorial`,
  `Equiv.Perm.card_modResidueCode_eq_pow_factorial_of_dvd`,
  `Equiv.Perm.card_modResidueCode_eq_prod_range`,
  `Equiv.Perm.le_chebyshevMinDist_modResidueCode`,
  `Equiv.Perm.chebyshevMinDist_modResidueCode_of_lt`,
  `Equiv.Perm.chebyshevMinDist_modResidueCode_of_le`.
- Concrete examples: `Equiv.Perm.card_modResidueCode_six_two`,
  `Equiv.Perm.chebyshevMinDist_modResidueCode_six_two`,
  `Equiv.Perm.chebyshevDist_swap_zero_two_fin_four`.
-/

public section

open scoped BigOperators

namespace Equiv.Perm

/-! ### Section 1: Chebyshev Distance on Permutations -/

/-- The Chebyshev ($\ell_\infty$) distance between two permutations $\pi, \sigma \in S_n$, defined
as $\max_{j \in \mathrm{Fin}\,n} |\pi(j) - \sigma(j)|$. -/
def chebyshevDist {n : ℕ} (π σ : Perm (Fin n)) : ℕ :=
  Finset.univ.sup fun j : Fin n ↦ Int.natAbs ((π j : ℤ) - (σ j : ℤ))

theorem chebyshevDist_def {n : ℕ} (π σ : Perm (Fin n)) :
    π.chebyshevDist σ = Finset.univ.sup fun j : Fin n ↦ Int.natAbs ((π j : ℤ) - (σ j : ℤ)) := by
  unfold chebyshevDist
  rfl

/-- Every coordinate difference $|\pi(j) - \sigma(j)|$ is bounded by the Chebyshev distance. -/
theorem natAbs_sub_le_chebyshevDist {n : ℕ} (π σ : Perm (Fin n)) (j : Fin n) :
    Int.natAbs ((π j : ℤ) - (σ j : ℤ)) ≤ π.chebyshevDist σ := by
  rw [chebyshevDist_def]
  exact Finset.le_sup (f := fun i : Fin n ↦ Int.natAbs ((π i : ℤ) - (σ i : ℤ))) (Finset.mem_univ j)

/-- Characterization of upper bounds on the Chebyshev distance between two permutations. -/
theorem chebyshevDist_le_iff {n : ℕ} {π σ : Perm (Fin n)} {k : ℕ} :
    π.chebyshevDist σ ≤ k ↔ ∀ j : Fin n, Int.natAbs ((π j : ℤ) - (σ j : ℤ)) ≤ k := by
  simp [chebyshevDist_def]

@[simp]
theorem chebyshevDist_zero_length (π σ : Perm (Fin 0)) : π.chebyshevDist σ = 0 := by
  simp [chebyshevDist_def]

@[simp]
theorem chebyshevDist_self {n : ℕ} (π : Perm (Fin n)) : π.chebyshevDist π = 0 := by
  simp [chebyshevDist_def]

/-- Symmetry of the Chebyshev distance on `Perm (Fin n)`. -/
theorem chebyshevDist_comm {n : ℕ} (π σ : Perm (Fin n)) :
    π.chebyshevDist σ = σ.chebyshevDist π := by
  unfold chebyshevDist
  congr 1 with j
  omega

/-- Triangle inequality for the Chebyshev distance on `Perm (Fin n)`. -/
theorem chebyshevDist_triangle {n : ℕ} (π ρ σ : Perm (Fin n)) :
    π.chebyshevDist σ ≤ π.chebyshevDist ρ + ρ.chebyshevDist σ := by
  rw [chebyshevDist_le_iff]
  intro j
  have h1 := natAbs_sub_le_chebyshevDist π ρ j
  have h2 := natAbs_sub_le_chebyshevDist ρ σ j
  omega

/-- The Chebyshev distance vanishes if and only if the two permutations are equal. -/
@[simp]
theorem chebyshevDist_eq_zero_iff {n : ℕ} {π σ : Perm (Fin n)} :
    π.chebyshevDist σ = 0 ↔ π = σ := by
  constructor
  · intro h
    ext j
    have hj : Int.natAbs ((π j : ℤ) - (σ j : ℤ)) ≤ 0 := by
      rw [← h]
      exact natAbs_sub_le_chebyshevDist π σ j
    omega
  · rintro rfl
    exact chebyshevDist_self π

/-- The Chebyshev distance is positive if and only if the two permutations are distinct. -/
@[simp]
theorem chebyshevDist_pos_iff {n : ℕ} {π σ : Perm (Fin n)} :
    0 < π.chebyshevDist σ ↔ π ≠ σ := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, chebyshevDist_eq_zero_iff]

/-- On `Fin n` with `0 < n`, some coordinate attains `chebyshevDist π σ`. -/
theorem exists_natAbs_sub_eq_chebyshevDist {n : ℕ} (hn : 0 < n) (π σ : Perm (Fin n)) :
    ∃ j : Fin n, Int.natAbs ((π j : ℤ) - (σ j : ℤ)) = π.chebyshevDist σ := by
  rw [chebyshevDist_def]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ :=
    Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n)) hne
      (fun i : Fin n ↦ Int.natAbs ((π i : ℤ) - (σ i : ℤ)))
  exact ⟨j, hj.symm⟩

/-- Right-multiplication invariance of the Chebyshev distance on `Perm (Fin n)`. -/
@[simp]
theorem chebyshevDist_mul_right {n : ℕ} (π σ τ : Perm (Fin n)) :
    (π * τ).chebyshevDist (σ * τ) = π.chebyshevDist σ := by
  apply le_antisymm
  · rw [chebyshevDist_le_iff]
    intro j
    exact natAbs_sub_le_chebyshevDist π σ (τ j)
  · rw [chebyshevDist_le_iff]
    intro j
    simpa using natAbs_sub_le_chebyshevDist (π * τ) (σ * τ) (τ.symm j)

/-- Distance from the identity permutation is invariant under group inversion. -/
@[simp]
theorem chebyshevDist_inv_one {n : ℕ} (π : Perm (Fin n)) :
    π⁻¹.chebyshevDist 1 = π.chebyshevDist 1 := by
  have h := chebyshevDist_mul_right π⁻¹ 1 π
  simpa [chebyshevDist_comm] using h.symm

/-- Every Chebyshev distance in `Perm (Fin n)` is at most `n - 1`. -/
theorem chebyshevDist_le_pred {n : ℕ} (π σ : Perm (Fin n)) :
    π.chebyshevDist σ ≤ n - 1 := by
  rw [chebyshevDist_le_iff]
  intro j
  have hπ := (π j).isLt
  have hσ := (σ j).isLt
  omega

/-- A permutation on `Fin n` has bandwidth one if and only if its Chebyshev distance to the
identity permutation is at most `1`. -/
theorem isBandwidthOne_iff_chebyshevDist_one_le {n : ℕ} (σ : Perm (Fin n)) :
    σ.IsBandwidthOne ↔ σ.chebyshevDist 1 ≤ 1 := by
  rw [isBandwidthOne_iff, chebyshevDist_le_iff]
  refine forall_congr' fun j ↦ ?_
  simp only [Perm.one_apply]
  omega

end Equiv.Perm

/-! ### Section 2: Minimum Chebyshev Distance of Permutation Codes -/

namespace Finset

/-- The minimum Chebyshev distance of a finite permutation code `C ⊆ Perm (Fin n)`, valued in `ℕ∞`
so that codes with at most one codeword have minimum distance `⊤` ($\infty$). -/
def chebyshevMinDist {n : ℕ} (C : Finset (Equiv.Perm (Fin n))) : ℕ∞ :=
  C.offDiag.inf fun p ↦ (p.1.chebyshevDist p.2 : ℕ∞)

theorem chebyshevMinDist_def {n : ℕ} (C : Finset (Equiv.Perm (Fin n))) :
    C.chebyshevMinDist = C.offDiag.inf fun p ↦ (p.1.chebyshevDist p.2 : ℕ∞) := by
  unfold chebyshevMinDist
  rfl

@[simp]
theorem chebyshevMinDist_empty {n : ℕ} :
    (∅ : Finset (Equiv.Perm (Fin n))).chebyshevMinDist = ⊤ := by
  simp [chebyshevMinDist_def]

@[simp]
theorem chebyshevMinDist_singleton {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ({π} : Finset (Equiv.Perm (Fin n))).chebyshevMinDist = ⊤ := by
  simp [chebyshevMinDist_def]

/-- Any two distinct codewords in `C` have Chebyshev distance at least `C.chebyshevMinDist`. -/
theorem chebyshevMinDist_le {n : ℕ} {C : Finset (Equiv.Perm (Fin n))}
    {π σ : Equiv.Perm (Fin n)} (hπ : π ∈ C) (hσ : σ ∈ C) (hne : π ≠ σ) :
    C.chebyshevMinDist ≤ (π.chebyshevDist σ : ℕ∞) := by
  rw [chebyshevMinDist_def]
  exact Finset.inf_le (b := (π, σ)) (Finset.mem_offDiag.mpr ⟨hπ, hσ, hne⟩)

/-- Characterization of lower bounds on `C.chebyshevMinDist`. -/
theorem le_chebyshevMinDist_iff {n : ℕ} {C : Finset (Equiv.Perm (Fin n))} {d : ℕ∞} :
    d ≤ C.chebyshevMinDist ↔
      ∀ π ∈ C, ∀ σ ∈ C, π ≠ σ → d ≤ (π.chebyshevDist σ : ℕ∞) := by
  rw [chebyshevMinDist_def, Finset.le_inf_iff]
  constructor
  · intro h π hπ σ hσ hne
    exact h (π, σ) (Finset.mem_offDiag.mpr ⟨hπ, hσ, hne⟩)
  · intro h p hp
    rcases Finset.mem_offDiag.mp hp with ⟨h1, h2, hne⟩
    exact h p.1 h1 p.2 h2 hne

/-- `C.chebyshevMinDist = ⊤` if and only if `C` contains at most one codeword. -/
@[simp]
theorem chebyshevMinDist_eq_top_iff {n : ℕ} {C : Finset (Equiv.Perm (Fin n))} :
    C.chebyshevMinDist = ⊤ ↔ C.card ≤ 1 := by
  rw [chebyshevMinDist_def, Finset.inf_eq_top_iff]
  constructor
  · intro h
    by_contra hgt
    push Not at hgt
    obtain ⟨π, hπ, σ, hσ, hne⟩ := Finset.one_lt_card.mp hgt
    exact ENat.natCast_ne_top _ (h (π, σ) (Finset.mem_offDiag.mpr ⟨hπ, hσ, hne⟩))
  · intro hle p hp
    rcases Finset.mem_offDiag.mp hp with ⟨h1, h2, hne⟩
    have hgt : 1 < C.card := Finset.one_lt_card.mpr ⟨p.1, h1, p.2, h2, hne⟩
    omega

/-- Whenever `C` has at least two codewords, a pair of distinct codewords attains
`C.chebyshevMinDist`. -/
theorem exists_chebyshevDist_eq_chebyshevMinDist {n : ℕ} {C : Finset (Equiv.Perm (Fin n))}
    (hC : 2 ≤ C.card) :
    ∃ π ∈ C, ∃ σ ∈ C, π ≠ σ ∧ (π.chebyshevDist σ : ℕ∞) = C.chebyshevMinDist := by
  rw [chebyshevMinDist_def]
  obtain ⟨π₀, hπ₀, σ₀, hσ₀, hne₀⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
  have hoff : C.offDiag.Nonempty := ⟨(π₀, σ₀), Finset.mem_offDiag.mpr ⟨hπ₀, hσ₀, hne₀⟩⟩
  obtain ⟨⟨π, σ⟩, hp, heq⟩ :=
    Finset.exists_mem_eq_inf C.offDiag hoff (fun p ↦ (p.1.chebyshevDist p.2 : ℕ∞))
  rcases Finset.mem_offDiag.mp hp with ⟨hπ, hσ, hne⟩
  exact ⟨π, hπ, σ, hσ, hne, heq.symm⟩

/-- Larger codes have smaller or equal minimum Chebyshev distance. -/
theorem chebyshevMinDist_anti {n : ℕ} {C₁ C₂ : Finset (Equiv.Perm (Fin n))} (h : C₁ ⊆ C₂) :
    C₂.chebyshevMinDist ≤ C₁.chebyshevMinDist := by
  rw [le_chebyshevMinDist_iff]
  intro π hπ σ hσ hne
  exact chebyshevMinDist_le (h hπ) (h hσ) hne

end Finset

namespace Set

/-- The minimum Chebyshev distance of a subset `C ⊆ Perm (Fin n)`, valued in `ℕ∞`. -/
noncomputable def chebyshevMinDist {n : ℕ} (C : Set (Equiv.Perm (Fin n))) : ℕ∞ := by
  classical
  exact C.toFinset.chebyshevMinDist

theorem chebyshevMinDist_def {n : ℕ} (C : Set (Equiv.Perm (Fin n))) [Fintype C] :
    C.chebyshevMinDist = C.toFinset.chebyshevMinDist := by
  unfold chebyshevMinDist
  congr 2
  apply Subsingleton.elim

end Set

namespace Finset

@[simp]
theorem chebyshevMinDist_coe {n : ℕ} (C : Finset (Equiv.Perm (Fin n))) :
    (C : Set (Equiv.Perm (Fin n))).chebyshevMinDist = C.chebyshevMinDist := by
  classical
  simp [Set.chebyshevMinDist]

end Finset

/-! ### Section 3: Congruence-Class (Direct-Product Group) Permutation Codes -/

namespace Equiv.Perm

/-- The subgroup of permutations on `Fin n` preserving every residue class modulo `d`, i.e.,
$\{\pi \in S_n \mid \forall i,\, \pi(i) \equiv i \pmod d\}$. -/
def modResidueSubgroup (n d : ℕ) : Subgroup (Perm (Fin n)) :=
  TauCeti.fiberSubgroup fun i : Fin n ↦ i.val % d

@[simp]
theorem mem_modResidueSubgroup_iff {n d : ℕ} {π : Perm (Fin n)} :
    π ∈ modResidueSubgroup n d ↔ ∀ i : Fin n, (π i).val % d = i.val % d := by
  unfold modResidueSubgroup
  exact TauCeti.mem_fiberSubgroup

/-- For `0 < d`, `modResidueSubgroup n d` is canonically isomorphic to the direct product of the
symmetric groups on the `d` congruence classes `{i : Fin n // i.val % d = r.val}`. -/
def modResidueSubgroupMulEquivPiPerm (n d : ℕ) [NeZero d] :
    modResidueSubgroup n d ≃* ∀ r : Fin d, Perm {i : Fin n // i.val % d = r.val} :=
  let f : Fin n → Fin d := fun i ↦ ⟨i.val % d, Nat.mod_lt _ (NeZero.pos d)⟩
  have hsub : modResidueSubgroup n d = TauCeti.fiberSubgroup f := by
    ext π
    simp [mem_modResidueSubgroup_iff, TauCeti.mem_fiberSubgroup, f, Fin.ext_iff]
  (MulEquiv.subgroupCongr hsub).trans <|
    (TauCeti.fiberSubgroupMulEquivPiPerm f).trans <|
      MulEquiv.piCongrRight fun r ↦
        let e : {a : Fin n // f a = r} ≃ {i : Fin n // i.val % d = r.val} :=
          { toFun := fun x ↦ ⟨x.1, congrArg Fin.val x.2⟩
            invFun := fun x ↦ ⟨x.1, Fin.ext x.2⟩
            left_inv := fun x ↦ by cases x; rfl
            right_inv := fun x ↦ by cases x; rfl }
        { Equiv.permCongr e with map_mul' := fun _ _ ↦ by ext; simp [Equiv.permCongr_apply] }

/-- The finite permutation code of length `n` consisting of all permutations preserving congruence
classes modulo `d` (the direct-product group permutation code). -/
def modResidueCode (n d : ℕ) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun π : Perm (Fin n) ↦ ∀ i : Fin n, (π i).val % d = i.val % d

theorem modResidueCode_def (n d : ℕ) :
    modResidueCode n d =
      Finset.univ.filter fun π : Perm (Fin n) ↦ ∀ i : Fin n, (π i).val % d = i.val % d := by
  unfold modResidueCode
  rfl

@[simp]
theorem mem_modResidueCode_iff {n d : ℕ} {π : Perm (Fin n)} :
    π ∈ modResidueCode n d ↔ ∀ i : Fin n, (π i).val % d = i.val % d := by
  simp [modResidueCode_def]

theorem one_mem_modResidueCode (n d : ℕ) : (1 : Perm (Fin n)) ∈ modResidueCode n d := by
  simp

theorem modResidueCode_nonempty (n d : ℕ) : (modResidueCode n d).Nonempty :=
  ⟨1, one_mem_modResidueCode n d⟩

private lemma card_modResidueCode_eq_natCard_subgroup (n d : ℕ) :
    (modResidueCode n d).card = Nat.card (modResidueSubgroup n d) := by
  have heq :
      (modResidueCode n d : Set (Perm (Fin n))) =
        (modResidueSubgroup n d : Set (Perm (Fin n))) := by
    ext π
    simp
  rw [← Set.ncard_coe_finset (modResidueCode n d), heq, ← Nat.card_coe_set_eq]
  rfl

/-- Exact cardinality of the `r`-th congruence class `{i ∈ Fin n | i ≡ r (mod d)}` for `r < d`:
`n / d + 1` when `r < n % d`, and `n / d` when `n % d ≤ r`. -/
theorem card_filter_mod_eq {n d r : ℕ} (hd : 0 < d) (hr : r < d) :
    (Finset.univ.filter fun i : Fin n ↦ i.val % d = r).card =
      if r < n % d then n / d + 1 else n / d := by
  let k : ℕ := if r < n % d then n / d + 1 else n / d
  have hbij :
      (Finset.univ.filter fun i : Fin n ↦ i.val % d = r).card = (Finset.range k).card := by
    refine Finset.card_bij (fun i _ ↦ i.val / d) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Finset.mem_range]
      have hdiv := Nat.div_add_mod i.val d
      have hndiv := Nat.div_add_mod n d
      have hnmod := Nat.mod_lt n hd
      have hilt := i.isLt
      dsimp [k]
      split_ifs with hlt
      · by_contra hge
        have : n / d + 1 ≤ i.val / d := by omega
        have : d * (n / d) + d ≤ d * (i.val / d) := by
          simpa [mul_add] using Nat.mul_le_mul_left d this
        omega
      · by_contra hge
        have : n / d ≤ i.val / d := by omega
        have : d * (n / d) ≤ d * (i.val / d) := Nat.mul_le_mul_left d this
        omega
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      ext
      rw [← Nat.div_add_mod i₁.val d, ← Nat.div_add_mod i₂.val d, heq, hi₁, hi₂]
    · intro q hq
      rw [Finset.mem_range] at hq
      have hndiv := Nat.div_add_mod n d
      have hlt_n : d * q + r < n := by
        dsimp [k] at hq
        split_ifs at hq with hlt
        · have hle : q ≤ n / d := by omega
          rcases eq_or_lt_of_le hle with rfl | hstrict
          · omega
          · have : d * q + d ≤ d * (n / d) := by
              simpa [mul_add] using Nat.mul_le_mul_left d hstrict
            omega
        · have : d * q + d ≤ d * (n / d) := by
            simpa [mul_add] using Nat.mul_le_mul_left d hq
          omega
      refine ⟨⟨d * q + r, hlt_n⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      · dsimp
        rw [Nat.mul_add_div hd, Nat.div_eq_zero_iff.mpr (Or.inr hr), add_zero]
  simpa [k] using hbij

private lemma natCeil_rat_div_eq {n d : ℕ} (hd : 0 < d) :
    ⌈(n : ℚ) / (d : ℚ)⌉₊ = if 0 < n % d then n / d + 1 else n / d := by
  have hdq : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  have hndiv := Nat.div_add_mod n d
  split_ifs with hrem
  · rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _), div_le_iff₀ hdq, lt_div_iff₀ hdq]
    have hsub : n / d + 1 - 1 = n / d := rfl
    rw [hsub]
    constructor
    · exact_mod_cast (by nlinarith : (n / d) * d < n)
    · exact_mod_cast (by nlinarith [Nat.mod_lt n hd] : n ≤ (n / d + 1) * d)
  · have hrem0 : n % d = 0 := by omega
    have hn_eq : (n : ℚ) = (n / d : ℕ) * (d : ℚ) := by
      have : (n / d) * d = n := by
        rw [mul_comm]
        omega
      exact_mod_cast this.symm
    rw [hn_eq, mul_div_cancel_right₀ _ (ne_of_gt hdq), Nat.ceil_natCast]

/-- Natural-number factorial-power formula for the cardinality of `modResidueCode n d`:
`((n / d + 1)!) ^ (n % d) * ((n / d)!) ^ (d - n % d)`. -/
theorem card_modResidueCode_eq_pow_succ_mul_pow {n d : ℕ} (hd : 0 < d) :
    (modResidueCode n d).card =
      ((n / d + 1).factorial) ^ (n % d) * ((n / d).factorial) ^ (d - n % d) := by
  have : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let f : Fin n → Fin d := fun i ↦ ⟨i.val % d, Nat.mod_lt _ hd⟩
  have hsub : modResidueSubgroup n d = TauCeti.fiberSubgroup f := by
    ext π
    simp [mem_modResidueSubgroup_iff, TauCeti.mem_fiberSubgroup, f, Fin.ext_iff]
  rw [card_modResidueCode_eq_natCard_subgroup, hsub, TauCeti.natCard_fiberSubgroup]
  let g : ℕ → ℕ := fun r ↦ if r < n % d then (n / d + 1).factorial else (n / d).factorial
  have hprod :
      (∏ r : Fin d, (Finset.univ.filter fun a : Fin n ↦ f a = r).card.factorial) =
        ∏ r ∈ Finset.range d, g r := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hfilt :
        (Finset.univ.filter fun a : Fin n ↦ f a = r) =
          (Finset.univ.filter fun a : Fin n ↦ a.val % d = r.val) := by
      ext a
      simp [f, Fin.ext_iff]
    rw [hfilt, card_filter_mod_eq hd r.isLt, apply_ite Nat.factorial]
  rw [hprod]
  have hd_split : d = n % d + (d - n % d) := (Nat.add_sub_of_le (le_of_lt (Nat.mod_lt n hd))).symm
  have hsplit :
      ∏ r ∈ Finset.range d, g r =
        (∏ r ∈ Finset.range (n % d), g r) *
          ∏ r ∈ Finset.range (d - n % d), g (n % d + r) := by
    rw [← Finset.prod_range_add g (n % d) (d - n % d), ← hd_split]
  rw [hsplit]
  congr 1
  · calc
      (∏ x ∈ Finset.range (n % d), g x) =
          ∏ _x ∈ Finset.range (n % d), (n / d + 1).factorial := by
        refine Finset.prod_congr rfl fun x hx ↦ ?_
        rw [Finset.mem_range] at hx
        simp [g, hx]
      _ = ((n / d + 1).factorial) ^ (n % d) := by simp
  · calc
      (∏ x ∈ Finset.range (d - n % d), g (n % d + x)) =
          ∏ _x ∈ Finset.range (d - n % d), (n / d).factorial := by
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        have : ¬ n % d + x < n % d := by omega
        simp [g, this]
      _ = ((n / d).factorial) ^ (d - n % d) := by simp

/-- Closed factorial-power formula for the cardinality of `modResidueCode n d`:
`((⌈n / d⌉!).^(n % d)) * ((⌊n / d⌋!).^(d - n % d))`. -/
theorem card_modResidueCode_eq_pow_factorial {n d : ℕ} (hd : 0 < d) :
    (modResidueCode n d).card =
      ((⌈(n : ℚ) / (d : ℚ)⌉₊).factorial) ^ (n % d) * ((n / d).factorial) ^ (d - n % d) := by
  rw [card_modResidueCode_eq_pow_succ_mul_pow hd, natCeil_rat_div_eq hd]
  rcases Nat.eq_zero_or_pos (n % d) with h0 | hpos
  · simp [h0]
  · simp [hpos]

/-- When `d` divides `n`, `modResidueCode n d` has size `((n / d)!) ^ d`. -/
theorem card_modResidueCode_eq_pow_factorial_of_dvd {n d : ℕ} (hd : 0 < d) (hdvd : d ∣ n) :
    (modResidueCode n d).card = ((n / d).factorial) ^ d := by
  rw [card_modResidueCode_eq_pow_succ_mul_pow hd, Nat.mod_eq_zero_of_dvd hdvd]
  simp

/-- Product formula for the cardinality of `modResidueCode n d`:
$|G| = \prod_{j=0}^{n-1} (\lfloor j / d \rfloor + 1)$. -/
theorem card_modResidueCode_eq_prod_range {n d : ℕ} (hd : 0 < d) :
    (modResidueCode n d).card = ∏ j ∈ Finset.range n, (j / d + 1) := by
  rw [card_modResidueCode_eq_pow_succ_mul_pow hd]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih]
    have hmdiv := Nat.div_add_mod m d
    have hmod_lt : m % d < d := Nat.mod_lt m hd
    by_cases hwrap : m % d + 1 < d
    · have hdiv_eq : (m + 1) / d = m / d := by
        have : m + 1 = d * (m / d) + (m % d + 1) := by omega
        rw [this, Nat.mul_add_div hd, Nat.div_eq_zero_iff.mpr (Or.inr hwrap), add_zero]
      have hmod_eq : (m + 1) % d = m % d + 1 := by
        have : m + 1 = d * (m / d) + (m % d + 1) := by omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
      have hsub_eq : d - m % d = (d - (m % d + 1)) + 1 := by omega
      rw [hdiv_eq, hmod_eq, hsub_eq, pow_succ, pow_succ, Nat.factorial_succ]
      ring
    · have hmod_last : m % d + 1 = d := by omega
      have hdiv_eq : (m + 1) / d = m / d + 1 := by
        have : m + 1 = d * (m / d + 1) := by nlinarith
        rw [this, Nat.mul_div_right _ hd]
      have hmod_eq : (m + 1) % d = 0 := by
        have : m + 1 = d * (m / d + 1) := by nlinarith
        rw [this, Nat.mul_mod_right]
      have hsub_eq : d - m % d = 1 := by omega
      rw [hdiv_eq, hmod_eq, hsub_eq]
      let F : ℕ := (m / d + 1).factorial
      have hexp : F ^ d = F ^ (m % d) * F := by
        rw [← pow_succ, hmod_last]
      calc
        F ^ 0 * F ^ (d - 0) = F ^ d := by simp
        _ = F ^ (m % d) * F := hexp
        _ = F ^ (m % d) * ((m / d).factorial) ^ 1 * (m / d + 1) := by
          dsimp [F]
          rw [pow_one, Nat.factorial_succ]
          ring

/-- Every congruence-class permutation code modulo `d` has minimum Chebyshev distance at least
`d`. -/
theorem le_chebyshevMinDist_modResidueCode {n d : ℕ} (hd : 0 < d) :
    (d : ℕ∞) ≤ (modResidueCode n d).chebyshevMinDist := by
  rw [Finset.le_chebyshevMinDist_iff]
  intro π hπ σ hσ hne
  rw [mem_modResidueCode_iff] at hπ hσ
  have hex : ∃ j : Fin n, π j ≠ σ j := by
    by_contra hall
    push Not at hall
    exact hne (Equiv.ext hall)
  obtain ⟨j, hj⟩ := hex
  have hmod : (π j).val % d = (σ j).val % d := by rw [hπ j, hσ j]
  have hqne : (π j).val / d ≠ (σ j).val / d := by
    intro hq
    apply hj
    ext
    rw [← Nat.div_add_mod (π j).val d, ← Nat.div_add_mod (σ j).val d, hq, hmod]
  have hdiv1 := Nat.div_add_mod (π j).val d
  have hdiv2 := Nat.div_add_mod (σ j).val d
  have hge : d ≤ Int.natAbs (((π j : Fin n) : ℤ) - ((σ j : Fin n) : ℤ)) := by
    rcases lt_or_gt_of_ne hqne with hlt | hgt
    · have : d * ((π j).val / d + 1) ≤ d * ((σ j).val / d) := Nat.mul_le_mul_left d hlt
      have : (π j).val + d ≤ (σ j).val := by nlinarith
      omega
    · have : d * ((σ j).val / d + 1) ≤ d * ((π j).val / d) := Nat.mul_le_mul_left d hgt
      have : (σ j).val + d ≤ (π j).val := by nlinarith
      omega
  exact ENat.natCast_le_natCast.mpr (hge.trans (natAbs_sub_le_chebyshevDist π σ j))

/-- When `n ≤ d`, `modResidueCode n d` consists solely of the identity permutation and therefore
has minimum Chebyshev distance `⊤`. -/
theorem chebyshevMinDist_modResidueCode_of_le {n d : ℕ} (hnd : n ≤ d) :
    (modResidueCode n d).chebyshevMinDist = ⊤ := by
  have hsub : modResidueCode n d = {1} := by
    ext π
    simp only [mem_modResidueCode_iff, Finset.mem_singleton]
    constructor
    · intro h
      ext i
      have hi := h i
      rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (π i).isLt hnd),
        Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hnd)] at hi
      exact hi
    · rintro rfl _
      rfl
  rw [hsub, Finset.chebyshevMinDist_singleton]

/-- When `0 < d < n`, `modResidueCode n d` has exact minimum Chebyshev distance `d`. -/
theorem chebyshevMinDist_modResidueCode_of_lt {n d : ℕ} (hd : 0 < d) (hdn : d < n) :
    (modResidueCode n d).chebyshevMinDist = (d : ℕ∞) := by
  apply le_antisymm
  · let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨d, hdn⟩
    have hab : a ≠ b := by
      intro h
      have : (0 : ℕ) = d := congrArg Fin.val h
      omega
    let τ : Perm (Fin n) := Equiv.swap a b
    have hτ : τ ∈ modResidueCode n d := by
      rw [mem_modResidueCode_iff]
      intro i
      by_cases hia : i = a
      · subst hia
        simp [τ, a, b]
      · by_cases hib : i = b
        · subst hib
          simp [τ, Equiv.swap_apply_right, a, b]
        · simp [τ, Equiv.swap_apply_of_ne_of_ne hia hib]
    have hne : τ ≠ 1 := by
      intro h
      have : τ a = a := by simp [h]
      simp only [τ, Equiv.swap_apply_left] at this
      exact hab.symm this
    have hdist : τ.chebyshevDist 1 ≤ d := by
      rw [chebyshevDist_le_iff]
      intro j
      by_cases hja : j = a
      · subst hja
        simp [τ, a, b]
      · by_cases hjb : j = b
        · subst hjb
          simp [τ, Equiv.swap_apply_right, a, b]
        · simp [τ, Equiv.swap_apply_of_ne_of_ne hja hjb]
    exact (Finset.chebyshevMinDist_le hτ (one_mem_modResidueCode n d) hne).trans
      (ENat.natCast_le_natCast.mpr hdist)
  · exact le_chebyshevMinDist_modResidueCode hd

/-! ### Section 4: Concrete Examples -/

/-- The congruence-class permutation code of length `6` and modulus `2` has size `36`. -/
theorem card_modResidueCode_six_two : (modResidueCode 6 2).card = 36 := by
  rw [card_modResidueCode_eq_pow_factorial_of_dvd (n := 6) (d := 2) (by omega) ⟨3, rfl⟩]
  norm_num [Nat.factorial]

/-- The congruence-class permutation code of length `6` and modulus `2` has minimum Chebyshev
distance `2`. -/
theorem chebyshevMinDist_modResidueCode_six_two :
    (modResidueCode 6 2).chebyshevMinDist = 2 :=
  chebyshevMinDist_modResidueCode_of_lt (by omega) (by omega)

/-- On `Fin 4`, swapping `0` and `2` lies at Chebyshev distance `2` from the identity. -/
theorem chebyshevDist_swap_zero_two_fin_four :
    (Equiv.swap (0 : Fin 4) 2).chebyshevDist 1 = 2 := by
  apply le_antisymm
  · rw [chebyshevDist_le_iff]
    decide
  · have h := natAbs_sub_le_chebyshevDist (Equiv.swap (0 : Fin 4) 2) 1 0
    simpa using h

end Equiv.Perm

end
