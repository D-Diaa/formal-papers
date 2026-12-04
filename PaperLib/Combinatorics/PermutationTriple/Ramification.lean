module

public import TauCeti.Combinatorics.PermutationTriple.BranchPoints
public import TauCeti.Combinatorics.PermutationTriple.Examples

/-!
# Ramification Excess, Combinatorial Riemann–Hurwitz, and Bicolored Plane Trees

This module formalizes the reflection-length (ramification-excess) formulation of the combinatorial
Riemann–Hurwitz formula on `TauCeti.PermutationTriple` and characterizes Shabat polynomial triples
and bicolored plane trees as reflection geodesics:

* **Permutation reflection length (`Equiv.Perm.reflectionLength`)**: for `σ : Perm (Fin n)`,
  `σ.reflectionLength := n - TauCeti.orbitCount σ` equals the minimal length of a transposition
  factorization of `σ` (`Equiv.Perm.isLeast_reflectionLength`) and the cycle-length ramification
  sum `(σ.partition.parts.map (· - 1)).sum` (`Equiv.Perm.reflectionLength_eq_sum_pred_parts`). It
  characterizes `1` (`r(σ) = 0`) and transpositions (`r(σ) = 1`), determines `Perm.sign σ` by
  parity, and satisfies `r(σ * τ) ≤ r(σ) + r(τ)`.
* **Total ramification and Riemann–Hurwitz (`totalRamification`)**: for `t : PermutationTriple n`,
  `t.totalRamification := r(σ₀) + r(σ₁) + r(σ_∞)` satisfies `t.eulerChar = 2 * n - R(t)` in `ℤ`,
  is always even, is invariant under sheet relabeling, sheet transport, and all `S₃` branch-point
  reindexings, and is additive over `disjointSum`. For connected `t`,
  `t.totalRamification = 2 * (n - 1 + t.genus)`, yielding the four-way equivalence for genus zero
  and two-point unramified rigidity.
* **Polynomial triples and plane trees (`IsPolynomialTriple`, `IsPlaneTree`)**: every polynomial
  triple (`n ≠ 0` and `orbitCount t.σinf = 1`) is automatically connected with
  `orbitCount t.σ0 + orbitCount t.σ1 + 2 * t.genus = n + 1`, characterizing plane trees both by
  `orbitCount t.σ0 + orbitCount t.σ1 = n + 1` and by reflection geodesic additivity
  `t.σ0.reflectionLength + t.σ1.reflectionLength = t.σinf.reflectionLength`.

## Main declarations

* `Equiv.Perm.reflectionLength`: ramification excess `n - TauCeti.orbitCount σ` on `Perm (Fin n)`.
* `Equiv.Perm.reflectionLength_eq_sum_pred_parts`, `Equiv.Perm.reflectionLength_eq_zero_iff`,
  `Equiv.Perm.reflectionLength_eq_one_iff`, `Equiv.Perm.sign_eq_neg_one_pow_reflectionLength`,
  `Equiv.Perm.reflectionLength_mul_le`: partition-sum formula, characterizations of `0` and `1`,
  sign parity, and reflection triangle inequality.
* `TauCeti.PermutationTriple.totalRamification`,
  `TauCeti.PermutationTriple.eulerChar_eq_two_mul_sub_totalRamification`,
  `TauCeti.PermutationTriple.IsConnected.totalRamification_eq`,
  `TauCeti.PermutationTriple.IsConnected.genus_eq_zero_tfae`,
  `TauCeti.PermutationTriple.eq_one_and_degree_eq_one`: total ramification, Riemann–Hurwitz,
  genus-zero equivalences, and two-point unramified rigidity.
* `TauCeti.PermutationTriple.IsPolynomialTriple`, `TauCeti.PermutationTriple.IsPlaneTree`,
  `TauCeti.PermutationTriple.IsPolynomialTriple.isConnected`,
  `TauCeti.PermutationTriple.isPlaneTree_iff_orbitCount_add`,
  `TauCeti.PermutationTriple.isPlaneTree_iff_reflectionLength_add`: polynomial triples and plane
  trees.
-/

public section

/-! ### Reflection length (ramification excess) on `Perm (Fin n)` -/

namespace Equiv.Perm

open Equiv TauCeti

section ReflectionLength

variable {m n : ℕ}

/-- The reflection length (or ramification excess) `n - orbitCount σ` of `σ : Perm (Fin n)`: the
minimal number of transpositions factoring `σ`, equivalently the sum of `ℓ - 1` over all cycles. -/
noncomputable def reflectionLength (σ : Perm (Fin n)) : ℕ := n - orbitCount σ

/-- Defining formula for `Equiv.Perm.reflectionLength`. -/
theorem reflectionLength_def (σ : Perm (Fin n)) : σ.reflectionLength = n - orbitCount σ := by rfl

/-- Exact natural-number partition of `n` into reflection length and orbit count, guarding the
natural-number subtraction in `Equiv.Perm.reflectionLength`. -/
theorem reflectionLength_add_orbitCount (σ : Perm (Fin n)) :
    σ.reflectionLength + orbitCount σ = n := by
  have hle : orbitCount σ ≤ n := by simpa only [Nat.card_fin] using σ.orbitCount_le_card
  rw [reflectionLength_def]
  omega

/-- The reflection length of a permutation of `Fin n` is at most `n`. -/
theorem reflectionLength_le (σ : Perm (Fin n)) : σ.reflectionLength ≤ n := by
  rw [reflectionLength_def]
  exact Nat.sub_le _ _

/-- The reflection length of `σ : Perm (Fin n)` is the least length of a factorization of `σ` into
transpositions. -/
theorem isLeast_reflectionLength (σ : Perm (Fin n)) :
    IsLeast {k : ℕ | ∃ L : List (Perm (Fin n)), (∀ g ∈ L, g.IsSwap) ∧ L.prod = σ ∧ L.length = k}
      σ.reflectionLength := by
  simpa only [reflectionLength_def, Nat.card_fin] using σ.isLeast_card_sub_orbitCount

/-- The identity permutation on `Fin n` has reflection length zero. -/
@[simp, grind =] theorem reflectionLength_one : (1 : Perm (Fin n)).reflectionLength = 0 := by
  rw [reflectionLength_def, orbitCount_one, Nat.card_fin, Nat.sub_self]

/-- Reflection length is invariant under inversion. -/
@[simp, grind =] theorem reflectionLength_inv (σ : Perm (Fin n)) :
    σ⁻¹.reflectionLength = σ.reflectionLength := by
  rw [reflectionLength_def, reflectionLength_def, orbitCount_inv]

/-- Reflection length is invariant under conjugation. -/
@[simp, grind =] theorem reflectionLength_conj (τ σ : Perm (Fin n)) :
    (τ * σ * τ⁻¹).reflectionLength = σ.reflectionLength := by
  rw [reflectionLength_def, reflectionLength_def, orbitCount_conj]

/-- Conjugate permutations of `Fin n` have equal reflection length. -/
theorem _root_.IsConj.reflectionLength_eq {σ τ : Perm (Fin n)} (h : IsConj σ τ) :
    σ.reflectionLength = τ.reflectionLength := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  exact (reflectionLength_conj g σ).symm

/-- Products of two permutations in either order have the same reflection length. -/
theorem reflectionLength_mul_comm (σ τ : Perm (Fin n)) :
    (σ * τ).reflectionLength = (τ * σ).reflectionLength := by
  rw [reflectionLength_def, reflectionLength_def, orbitCount_mul_comm]

/-- Transporting a permutation along `Fin m ≃ Fin n` preserves its reflection length. -/
@[simp, grind =] theorem reflectionLength_permCongr (e : Fin m ≃ Fin n) (σ : Perm (Fin m)) :
    (e.permCongr σ).reflectionLength = σ.reflectionLength := by
  have hcard : m = n := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  subst hcard
  rw [reflectionLength_def, reflectionLength_def, Equiv.orbitCount_permCongr]

/-- Reflection length is additive over blockwise sum permutations `finSumPerm`. -/
@[simp, grind =] theorem reflectionLength_finSumPerm (σ : Perm (Fin m)) (τ : Perm (Fin n)) :
    (finSumPerm σ τ).reflectionLength = σ.reflectionLength + τ.reflectionLength := by
  have hsum := (finSumPerm σ τ).reflectionLength_add_orbitCount
  have hσ := σ.reflectionLength_add_orbitCount
  have hτ := τ.reflectionLength_add_orbitCount
  rw [orbitCount_finSumPerm] at hsum
  omega

private lemma sum_map_sub_one_add_card {s : Multiset ℕ} (hs : ∀ x ∈ s, 1 ≤ x) :
    (s.map (· - 1)).sum + s.card = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : 1 ≤ a := hs a (Multiset.mem_cons_self a s)
    have htail := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    omega

/-- Cycle-length ramification formula: the reflection length of `σ : Perm (Fin n)` equals the sum
of `ℓ - 1` over all parts `ℓ` of its full cycle partition `σ.partition.parts`. -/
theorem reflectionLength_eq_sum_pred_parts (σ : Perm (Fin n)) :
    σ.reflectionLength = (σ.partition.parts.map (· - 1)).sum := by
  have hparts := sum_map_sub_one_add_card (s := σ.partition.parts) fun x hx ↦
    σ.partition.parts_pos hx
  have hsum : σ.partition.parts.sum = n := by
    simpa only [Fintype.card_fin] using σ.partition.parts_sum
  have hcard := σ.orbitCount_eq_card_parts_partition
  have hadd := σ.reflectionLength_add_orbitCount
  omega

/-- A permutation of `Fin n` has reflection length zero if and only if it is the identity. -/
@[simp] theorem reflectionLength_eq_zero_iff {σ : Perm (Fin n)} :
    σ.reflectionLength = 0 ↔ σ = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ reflectionLength_one⟩
  by_contra hne
  have hlt : orbitCount σ < n := by
    simpa only [Nat.card_fin] using orbitCount_lt_card_of_ne_one hne
  have hadd := σ.reflectionLength_add_orbitCount
  omega

/-- A transposition of two distinct elements of `Fin n` has reflection length `1`. -/
theorem reflectionLength_swap {a b : Fin n} (hab : a ≠ b) :
    (Equiv.swap a b).reflectionLength = 1 := by
  have hswap : orbitCount (Equiv.swap a b) + 1 = n := by
    simpa only [Nat.card_fin] using orbitCount_swap_add_one hab
  have hadd := (Equiv.swap a b).reflectionLength_add_orbitCount
  omega

/-- A permutation of `Fin n` has reflection length `1` if and only if it is a transposition. -/
theorem reflectionLength_eq_one_iff {σ : Perm (Fin n)} : σ.reflectionLength = 1 ↔ σ.IsSwap := by
  constructor
  · intro h
    obtain ⟨L, hL, rfl, hlen⟩ := σ.isLeast_reflectionLength.1
    rw [h, List.length_eq_one_iff] at hlen
    obtain ⟨g, rfl⟩ := hlen
    simpa only [List.prod_singleton] using hL g (List.mem_singleton_self g)
  · rintro ⟨a, b, hab, rfl⟩
    exact reflectionLength_swap hab

/-- The sign of `σ : Perm (Fin n)` is `(-1)` raised to its reflection length. -/
theorem sign_eq_neg_one_pow_reflectionLength (σ : Perm (Fin n)) :
    Perm.sign σ = (-1 : ℤˣ) ^ σ.reflectionLength := by
  simpa only [Fintype.card_fin, ← reflectionLength_def] using
    σ.sign_eq_neg_one_pow_card_sub_orbitCount

/-- The reflection length of `σ : Perm (Fin n)` is even if and only if `Perm.sign σ = 1`. -/
theorem even_reflectionLength_iff_sign_eq_one {σ : Perm (Fin n)} :
    Even σ.reflectionLength ↔ Perm.sign σ = 1 := by
  rw [sign_eq_neg_one_pow_reflectionLength,
    (neg_one_pow_eq_one_iff_even (R := ℤˣ) (by decide)).symm]

/-- Triangle inequality (subadditivity) for reflection length on `Perm (Fin n)`. -/
theorem reflectionLength_mul_le (σ τ : Perm (Fin n)) :
    (σ * τ).reflectionLength ≤ σ.reflectionLength + τ.reflectionLength := by
  have hbound : orbitCount σ + orbitCount τ ≤ orbitCount (σ * τ) + n := by
    simpa only [mul_inv_cancel_right, orbitCount_inv, Nat.card_fin] using
      (σ * τ).orbitCount_mul_add_orbitCount_le_orbitCount_add_card τ⁻¹
  have hprod := (σ * τ).reflectionLength_add_orbitCount
  have hσ := σ.reflectionLength_add_orbitCount
  have hτ := τ.reflectionLength_add_orbitCount
  omega

end ReflectionLength

end Equiv.Perm

/-! ### Total ramification, Riemann–Hurwitz, polynomial triples, and plane trees -/

namespace TauCeti.PermutationTriple

open Equiv Equiv.Perm

section TotalRamification

variable {m n : ℕ}

/-- The total ramification `R(t) = r(σ₀) + r(σ₁) + r(σ_∞)` of a degree-`n` permutation triple `t`,
summing the reflection lengths of its three branch-point monodromies. -/
noncomputable def totalRamification (t : PermutationTriple n) : ℕ :=
  t.σ0.reflectionLength + t.σ1.reflectionLength + t.σinf.reflectionLength

/-- Defining formula for `TauCeti.PermutationTriple.totalRamification`. -/
theorem totalRamification_def (t : PermutationTriple n) : t.totalRamification =
      t.σ0.reflectionLength + t.σ1.reflectionLength + t.σinf.reflectionLength := by rfl

/-- Total ramification plus the three component cycle counts equals `3 * n`. -/
theorem totalRamification_add_orbitCount (t : PermutationTriple n) :
    t.totalRamification + orbitCount t.σ0 + orbitCount t.σ1 + orbitCount t.σinf = 3 * n := by
  have h0 := t.σ0.reflectionLength_add_orbitCount
  have h1 := t.σ1.reflectionLength_add_orbitCount
  have hinf := t.σinf.reflectionLength_add_orbitCount
  rw [totalRamification_def]
  omega

/-- **Unconditional combinatorial Riemann–Hurwitz identity**: in `ℤ`, `t.eulerChar` equals
`2 * n - t.totalRamification`. -/
theorem eulerChar_eq_two_mul_sub_totalRamification (t : PermutationTriple n) :
    t.eulerChar = 2 * (n : ℤ) - (t.totalRamification : ℤ) := by
  have h := t.totalRamification_add_orbitCount
  rw [eulerChar_def]
  omega

/-- The total ramification of every permutation triple is even. -/
theorem even_totalRamification (t : PermutationTriple n) : Even t.totalRamification := by
  obtain ⟨k, hk⟩ := t.even_eulerChar
  have hchi := t.eulerChar_eq_two_mul_sub_totalRamification
  exact ⟨((n : ℤ) - k).toNat, by omega⟩

private lemma totalRamification_eq_of_eulerChar_eq {t t' : PermutationTriple n}
    (h : t.eulerChar = t'.eulerChar) : t.totalRamification = t'.totalRamification := by
  have h1 := t.eulerChar_eq_two_mul_sub_totalRamification
  have h2 := t'.eulerChar_eq_two_mul_sub_totalRamification
  omega

/-- The trivial permutation triple `1` has total ramification zero. -/
@[simp, grind =]
theorem totalRamification_one : (1 : PermutationTriple n).totalRamification = 0 := by
  simp [totalRamification_def]

/-- Sheet relabeling preserves total ramification. -/
@[simp, grind =] theorem totalRamification_smul (τ : Perm (Fin n)) (t : PermutationTriple n) :
    (τ • t).totalRamification = t.totalRamification :=
  totalRamification_eq_of_eulerChar_eq (eulerChar_smul τ t)

/-- Isomorphic permutation triples have the same total ramification. -/
theorem totalRamification_eq_of_equivalent {t t' : PermutationTriple n} (h : Equivalent t t') :
    t.totalRamification = t'.totalRamification :=
  totalRamification_eq_of_eulerChar_eq (eulerChar_eq_of_equivalent h)

/-- Transporting sheet labels along `e : Fin n ≃ Fin m` preserves total ramification. -/
@[simp, grind =] theorem totalRamification_transport (e : Fin n ≃ Fin m) (t : PermutationTriple n) :
    (transport e t).totalRamification = t.totalRamification := by
  simp [totalRamification_def, Equiv.permCongrHom_coe]

/-- Branch-point braiding `swap01` preserves total ramification. -/
@[simp, grind =] theorem totalRamification_swap01 (t : PermutationTriple n) :
    (swap01 t).totalRamification = t.totalRamification :=
  totalRamification_eq_of_eulerChar_eq (eulerChar_swap01 t)

/-- Branch-point braiding `swap1Inf` preserves total ramification. -/
@[simp, grind =] theorem totalRamification_swap1Inf (t : PermutationTriple n) :
    (swap1Inf t).totalRamification = t.totalRamification :=
  totalRamification_eq_of_eulerChar_eq (eulerChar_swap1Inf t)

/-- Branch-point braiding `swap0Inf` preserves total ramification. -/
@[simp, grind =] theorem totalRamification_swap0Inf (t : PermutationTriple n) :
    (swap0Inf t).totalRamification = t.totalRamification :=
  totalRamification_eq_of_eulerChar_eq (eulerChar_swap0Inf t)

/-- Cyclic branch-point rotation `rot` preserves total ramification. -/
@[simp, grind =] theorem totalRamification_rot (t : PermutationTriple n) :
    (rot t).totalRamification = t.totalRamification :=
  totalRamification_eq_of_eulerChar_eq (eulerChar_rot t)

/-- Inverse cyclic branch-point rotation `rotInv` preserves total ramification. -/
@[simp, grind =] theorem totalRamification_rotInv (t : PermutationTriple n) :
    (rotInv t).totalRamification = t.totalRamification :=
  totalRamification_eq_of_eulerChar_eq (eulerChar_rotInv t)

/-- Total ramification is invariant under all `S₃` branch-point reindexings. -/
@[simp, grind =]
theorem totalRamification_reindexBranchPoints (t : PermutationTriple n) (ρ : Perm (Fin 3)) :
    (t.reindexBranchPoints ρ).totalRamification = t.totalRamification :=
  totalRamification_eq_of_eulerChar_eq (eulerChar_reindexBranchPoints t ρ)

/-- Total ramification is additive over disjoint sums of permutation triples. -/
@[simp, grind =]
theorem totalRamification_disjointSum (s : PermutationTriple m) (t : PermutationTriple n) :
    (s.disjointSum t).totalRamification = s.totalRamification + t.totalRamification := by
  have hs := s.eulerChar_eq_two_mul_sub_totalRamification
  have ht := t.eulerChar_eq_two_mul_sub_totalRamification
  have hst := (s.disjointSum t).eulerChar_eq_two_mul_sub_totalRamification
  have hadd := eulerChar_disjointSum s t
  omega

/-- **Connected Riemann–Hurwitz formula**: for a connected degree-`n` permutation triple `t`,
`t.totalRamification = 2 * (n - 1 + t.genus)`. -/
theorem IsConnected.totalRamification_eq {t : PermutationTriple n} (ht : t.IsConnected) :
    t.totalRamification = 2 * (n - 1 + t.genus) := by
  have hn : n ≠ 0 := ht.ne_zero
  have hchi := ht.two_sub_two_mul_genus
  have hrh := t.eulerChar_eq_two_mul_sub_totalRamification
  omega

/-- Subtraction-free connected Riemann–Hurwitz equation:
`t.totalRamification + 2 = 2 * n + 2 * t.genus`. -/
theorem IsConnected.totalRamification_add_two {t : PermutationTriple n} (ht : t.IsConnected) :
    t.totalRamification + 2 = 2 * n + 2 * t.genus := by
  have hn : n ≠ 0 := ht.ne_zero
  have h := ht.totalRamification_eq
  omega

/-- A connected degree-`n` permutation triple has total ramification at least `2 * (n - 1)`. -/
theorem IsConnected.two_mul_pred_le_totalRamification {t : PermutationTriple n}
    (ht : t.IsConnected) : 2 * (n - 1) ≤ t.totalRamification := by
  rw [ht.totalRamification_eq]
  omega

/-- A connected permutation triple has genus zero if and only if its Euler characteristic is `2`. -/
theorem genus_eq_zero_iff_eulerChar_eq_two {t : PermutationTriple n} (ht : t.IsConnected) :
    t.genus = 0 ↔ t.eulerChar = 2 := by
  have hchi := ht.two_sub_two_mul_genus
  omega

/-- A connected degree-`n` permutation triple has genus zero if and only if its total ramification
attains `2 * (n - 1)`. -/
theorem genus_eq_zero_iff_totalRamification {t : PermutationTriple n} (ht : t.IsConnected) :
    t.genus = 0 ↔ t.totalRamification = 2 * (n - 1) := by
  have hr := ht.totalRamification_eq
  omega

/-- A connected degree-`n` permutation triple has genus zero if and only if the sum of its three
branch-point cycle counts equals `n + 2`. -/
theorem genus_eq_zero_iff_sum_orbitCount {t : PermutationTriple n} (ht : t.IsConnected) :
    t.genus = 0 ↔ orbitCount t.σ0 + orbitCount t.σ1 + orbitCount t.σinf = n + 2 := by
  rw [genus_eq_zero_iff_eulerChar_eq_two ht, eulerChar_def]
  omega

/-- Four-way equivalence characterizing genus-zero connected permutation triples. -/
theorem IsConnected.genus_eq_zero_tfae {t : PermutationTriple n} (ht : t.IsConnected) : List.TFAE
      [t.genus = 0,
       t.eulerChar = 2,
       t.totalRamification = 2 * (n - 1),
       orbitCount t.σ0 + orbitCount t.σ1 + orbitCount t.σinf = n + 2] := by
  tfae_have 1 ↔ 2 := genus_eq_zero_iff_eulerChar_eq_two ht
  tfae_have 1 ↔ 3 := genus_eq_zero_iff_totalRamification ht
  tfae_have 1 ↔ 4 := genus_eq_zero_iff_sum_orbitCount ht
  tfae_finish

/-- If at least two of `t.σ0, t.σ1, t.σinf` equal `1`, the product relation forces `t = 1`. -/
theorem eq_one_of_two_components_eq_one {t : PermutationTriple n}
    (h : (t.σ0 = 1 ∧ t.σ1 = 1) ∨ (t.σ0 = 1 ∧ t.σinf = 1) ∨ (t.σ1 = 1 ∧ t.σinf = 1)) :
    t = 1 := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, hinf⟩ | ⟨h1, hinf⟩
  · exact ext_of_two h0 h1
  · exact eq_one_of_σ0_eq_one_of_σinf_eq_one h0 hinf
  · exact eq_one_of_σ1_eq_one_of_σinf_eq_one h1 hinf

/-- **Two-point unramified rigidity**: a connected permutation triple unramified (`= 1`) over at
least two of the three branch points is trivial of degree `1` (`t = 1` and `n = 1`). -/
theorem eq_one_and_degree_eq_one {t : PermutationTriple n} (ht : t.IsConnected)
    (h : (t.σ0 = 1 ∧ t.σ1 = 1) ∨ (t.σ0 = 1 ∧ t.σinf = 1) ∨ (t.σ1 = 1 ∧ t.σinf = 1)) :
    t = 1 ∧ n = 1 := by
  have ht1 : t = 1 := eq_one_of_two_components_eq_one h
  exact ⟨ht1, isConnected_one_iff.mp (ht1 ▸ ht)⟩

end TotalRamification

/-! ### Polynomial (Shabat) triples and bicolored plane trees -/

section PolynomialAndPlaneTrees

variable {m n : ℕ}

/-- A degree-`n` permutation triple `t` is a *polynomial triple* (or *Shabat triple*) if `n ≠ 0`
and `orbitCount t.σinf = 1`. -/
def IsPolynomialTriple (t : PermutationTriple n) : Prop := n ≠ 0 ∧ orbitCount t.σinf = 1

/-- Characterization of `IsPolynomialTriple` as positive degree with a single cycle at `∞`. -/
@[grind =] theorem isPolynomialTriple_iff (t : PermutationTriple n) :
    t.IsPolynomialTriple ↔ n ≠ 0 ∧ orbitCount t.σinf = 1 := Iff.rfl

/-- Being a polynomial triple is invariant under sheet relabeling. -/
@[simp, grind =] theorem isPolynomialTriple_smul_iff (τ : Perm (Fin n)) (t : PermutationTriple n) :
    (τ • t).IsPolynomialTriple ↔ t.IsPolynomialTriple := by
  rw [isPolynomialTriple_iff, isPolynomialTriple_iff, smul_σinf, orbitCount_conj]

/-- Isomorphic permutation triples are polynomial triples together. -/
theorem Equivalent.isPolynomialTriple_iff {t t' : PermutationTriple n} (h : Equivalent t t') :
    t.IsPolynomialTriple ↔ t'.IsPolynomialTriple := by
  obtain ⟨τ, rfl⟩ := equivalent_iff_exists_smul_eq.mp h
  exact (isPolynomialTriple_smul_iff τ t).symm

/-- Being a polynomial triple is invariant under sheet transport along `e : Fin n ≃ Fin m`. -/
@[simp, grind =]
theorem isPolynomialTriple_transport_iff (e : Fin n ≃ Fin m) (t : PermutationTriple n) :
    (transport e t).IsPolynomialTriple ↔ t.IsPolynomialTriple := by
  obtain rfl : n = m := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  rw [isPolynomialTriple_iff, isPolynomialTriple_iff, transport_apply_σinf,
    Equiv.permCongrHom_coe, Equiv.orbitCount_permCongr]

/-- Every polynomial triple is automatically connected: its single cycle at `∞` acts transitively
on the nonempty sheet set `Fin n`. -/
theorem IsPolynomialTriple.isConnected {t : PermutationTriple n} (ht : t.IsPolynomialTriple) :
    t.IsConnected := by
  rw [isConnected_iff]
  refine ⟨ht.1, ⟨fun x y ↦ ?_⟩⟩
  obtain ⟨k, hk⟩ := (orbitCount_le_one_iff.mp ht.2.le) x y
  exact ⟨⟨t.σinf ^ k, zpow_mem t.σinf_mem_monodromyGroup k⟩, hk⟩

/-- Riemann–Hurwitz identity for a polynomial triple:
`orbitCount t.σ0 + orbitCount t.σ1 + 2 * t.genus = n + 1`. -/
theorem IsPolynomialTriple.orbitCount_add_two_mul_genus {t : PermutationTriple n}
    (ht : t.IsPolynomialTriple) :
    orbitCount t.σ0 + orbitCount t.σ1 + 2 * t.genus = n + 1 := by
  have hchi := ht.isConnected.two_sub_two_mul_genus
  rw [eulerChar_def, ht.2] at hchi
  omega

/-- A degree-`n` permutation triple `t` is a *bicolored plane tree* if it is connected, has
`orbitCount t.σinf = 1`, and has genus `0`. -/
def IsPlaneTree (t : PermutationTriple n) : Prop :=
  t.IsConnected ∧ orbitCount t.σinf = 1 ∧ t.genus = 0

/-- Characterization of `IsPlaneTree` as connected, single-cycled at `∞`, and of genus `0`. -/
@[grind =] theorem isPlaneTree_iff (t : PermutationTriple n) :
    t.IsPlaneTree ↔ t.IsConnected ∧ orbitCount t.σinf = 1 ∧ t.genus = 0 := Iff.rfl

/-- Every bicolored plane tree is a polynomial triple. -/
theorem IsPlaneTree.isPolynomialTriple {t : PermutationTriple n} (ht : t.IsPlaneTree) :
    t.IsPolynomialTriple := ⟨ht.1.ne_zero, ht.2.1⟩

/-- A permutation triple is a bicolored plane tree if and only if it is a genus-zero polynomial
triple. -/
theorem isPlaneTree_iff_isPolynomialTriple_and_genus (t : PermutationTriple n) :
    t.IsPlaneTree ↔ t.IsPolynomialTriple ∧ t.genus = 0 :=
  ⟨fun ht ↦ ⟨ht.isPolynomialTriple, ht.2.2⟩, fun ⟨hp, hg⟩ ↦ ⟨hp.isConnected, hp.2, hg⟩⟩

/-- Being a bicolored plane tree is invariant under sheet relabeling. -/
@[simp, grind =] theorem isPlaneTree_smul_iff (τ : Perm (Fin n)) (t : PermutationTriple n) :
    (τ • t).IsPlaneTree ↔ t.IsPlaneTree := by
  rw [isPlaneTree_iff, isPlaneTree_iff, isConnected_smul_iff, smul_σinf, orbitCount_conj,
    genus_smul]

/-- Isomorphic permutation triples are bicolored plane trees together. -/
theorem Equivalent.isPlaneTree_iff {t t' : PermutationTriple n} (h : Equivalent t t') :
    t.IsPlaneTree ↔ t'.IsPlaneTree := by
  obtain ⟨τ, rfl⟩ := equivalent_iff_exists_smul_eq.mp h
  exact (isPlaneTree_smul_iff τ t).symm

/-- Being a bicolored plane tree is invariant under sheet transport along `e : Fin n ≃ Fin m`. -/
@[simp, grind =] theorem isPlaneTree_transport_iff (e : Fin n ≃ Fin m) (t : PermutationTriple n) :
    (transport e t).IsPlaneTree ↔ t.IsPlaneTree := by
  rw [isPlaneTree_iff_isPolynomialTriple_and_genus, isPlaneTree_iff_isPolynomialTriple_and_genus,
    isPolynomialTriple_transport_iff, genus_transport]

/-- Vertex-edge count characterization of bicolored plane trees: `t` is a plane tree if and only if
`n ≠ 0`, `orbitCount t.σinf = 1`, and `orbitCount t.σ0 + orbitCount t.σ1 = n + 1`. -/
theorem isPlaneTree_iff_orbitCount_add (t : PermutationTriple n) : t.IsPlaneTree ↔
      n ≠ 0 ∧ orbitCount t.σinf = 1 ∧ orbitCount t.σ0 + orbitCount t.σ1 = n + 1 := by
  rw [isPlaneTree_iff_isPolynomialTriple_and_genus]
  refine ⟨fun ⟨hp, hg⟩ ↦ ⟨hp.1, hp.2, ?_⟩, fun ⟨hn, hinf, hsum⟩ ↦ ?_⟩
  · have h := hp.orbitCount_add_two_mul_genus
    omega
  · have hp : t.IsPolynomialTriple := ⟨hn, hinf⟩
    have h := hp.orbitCount_add_two_mul_genus
    exact ⟨hp, by omega⟩

/-- **Reflection-geodesic characterization of bicolored plane trees**: `t` is a plane tree if and
only if `n ≠ 0`, `orbitCount t.σinf = 1`, and
`t.σ0.reflectionLength + t.σ1.reflectionLength = t.σinf.reflectionLength`. -/
theorem isPlaneTree_iff_reflectionLength_add (t : PermutationTriple n) : t.IsPlaneTree ↔
      n ≠ 0 ∧ orbitCount t.σinf = 1 ∧
        t.σ0.reflectionLength + t.σ1.reflectionLength = t.σinf.reflectionLength := by
  rw [isPlaneTree_iff_orbitCount_add]
  have h0 := t.σ0.reflectionLength_add_orbitCount
  have h1 := t.σ1.reflectionLength_add_orbitCount
  have hinf := t.σinf.reflectionLength_add_orbitCount
  exact and_congr_right fun hn ↦ and_congr_right fun hc ↦ by omega

end PolynomialAndPlaneTrees

/-! ### Plane-tree and polynomial-triple witnesses -/

section Witnesses

/-- Every positive-degree cyclic triple `cyclicTriple n` (`z ↦ zⁿ`, star tree) is a bicolored plane
tree. -/
theorem isPlaneTree_cyclicTriple {n : ℕ} (hn : n ≠ 0) : (cyclicTriple n).IsPlaneTree := by
  have hc : orbitCount (cyclicTriple n).σinf = 1 := by
    simpa only [cycleCounts_σinf] using congrArg (fun p ↦ p.2.2) (cycleCounts_cyclicTriple hn)
  exact ⟨isConnected_cyclicTriple_iff.mpr hn, hc, genus_cyclicTriple hn⟩

/-- In degree `3`, `cyclicTriple 3` is a bicolored plane tree. -/
theorem isPlaneTree_cyclicTriple_three : (cyclicTriple 3).IsPlaneTree :=
  isPlaneTree_cyclicTriple three_ne_zero

/-- In degree `3`, `cyclicPowTriple 3 1` is a polynomial triple of genus `1`, hence not a bicolored
plane tree. -/
theorem isPolynomialTriple_cyclicPowTriple_three :
    (cyclicPowTriple 3 1).IsPolynomialTriple ∧ (cyclicPowTriple 3 1).genus = 1 ∧
      ¬ (cyclicPowTriple 3 1).IsPlaneTree := by
  have hk : (1 : ℕ).Coprime 3 := by decide
  have hk' : (1 + 1 : ℕ).Coprime 3 := by decide
  have hcd := cycleData_cyclicPowTriple hk hk'
  have hinf : orbitCount (cyclicPowTriple 3 1).σinf = 1 := by
    have hcc := cycleCounts_eq_card_cycleData (cyclicPowTriple 3 1)
    rw [hcd] at hcc
    simpa only [cycleCounts_σinf, Multiset.card_singleton] using congrArg (fun p ↦ p.2.2) hcc
  have hg : (cyclicPowTriple 3 1).genus = 1 := by
    rw [genus_cyclicPowTriple hk hk']
  exact ⟨⟨three_ne_zero, hinf⟩, hg, fun ht ↦ by have h0 := ht.2.2; omega⟩

/-- In degree `3`, `s3Triple` is connected of genus `0` but is not a polynomial triple (`σinf` has
two cycles `{2, 1}`). -/
theorem not_isPolynomialTriple_s3Triple : s3Triple.IsConnected ∧ ¬ s3Triple.IsPolynomialTriple := by
  refine ⟨isConnected_s3Triple, fun ⟨_, hinf⟩ ↦ ?_⟩
  have hcc := cycleCounts_eq_card_cycleData s3Triple
  rw [cycleData_s3Triple] at hcc
  have h2 : orbitCount s3Triple.σinf = 2 := by
    have h := congrArg (fun p ↦ p.2.2) hcc
    simpa only [cycleCounts_σinf, Multiset.insert_eq_cons, Multiset.card_cons,
      Multiset.card_singleton] using h
  omega

end Witnesses

end TauCeti.PermutationTriple
