module

public import TauCeti.Combinatorics.PermutationTriple.BranchPoints
public import TauCeti.Combinatorics.PermutationTriple.Examples

/-!
# Clean Ribbon Maps, Euler's Polyhedral Formula, and Walsh's Edge-Doubling

This module develops Grothendieck's pre-clean and clean permutation triples (combinatorial surface
ribbon maps), Euler's polyhedral formula `V - E + F = χ`, and Walsh's canonical bipartite
edge-doubling construction on `TauCeti.PermutationTriple`:

* **Block-exchange involution (`Equiv.Perm.finBlockSwap`)**: canonical fixed-point-free involution
  on `Fin (n + n)` swapping `Fin.castAdd n i` and `Fin.natAdd n i` via `finSumFinEquiv` and
  exchanging the two blocks of `finSumPerm` under conjugation.
* **Pre-clean and clean ribbon maps (`IsPreclean`, `IsClean`)**: pre-cleanliness (`σ₁² = 1`) and
  cleanliness (`σ₁² = 1` with no fixed points) are invariant under sheet relabeling, sheet
  transport, and Poincaré vertex–face duality `swap0Inf`. For a clean degree-`n` triple `t`, every
  sheet has minimal period `2` under `t.σ1`, `t.σ1.partition.parts` consists of `orbitCount t.σ1`
  parts equal to `2`, `2 * orbitCount t.σ1 = n` (so `n` is even), and Euler's polyhedral formula
  `t.eulerChar = orbitCount t.σ0 - orbitCount t.σ1 + orbitCount t.σinf` holds in `ℤ`.
* **Walsh's bipartite edge-doubling (`walshDouble`)**: sends any degree-`n` triple `t` (hypermap)
  to the clean degree-`(n + n)` triple `ofTwo (finSumPerm t.σ0 t.σ1) (finBlockSwap n)`. The map
  `walshDouble` is injective and equivariant under diagonal relabeling `finSumPerm ρ ρ`, doubles
  every part of `t.cycleData.2.2`, has cycle counts `(c(σ₀) + c(σ₁), n, c(σ_∞))`, and preserves
  `eulerChar`, `IsConnected`, and `genus` identically.

## Main declarations

* `Equiv.Perm.finBlockSwap`: canonical fixed-point-free block-exchange involution on `Fin (n + n)`.
* `TauCeti.PermutationTriple.IsPreclean`, `TauCeti.PermutationTriple.IsClean`: pre-clean and clean
  permutation triples, with invariance under `smul`, `transport`, and `swap0Inf`.
* `TauCeti.PermutationTriple.IsClean.minimalPeriod_σ1`,
  `TauCeti.PermutationTriple.IsClean.parts_partition_σ1`,
  `TauCeti.PermutationTriple.IsClean.two_mul_orbitCount_σ1`,
  `TauCeti.PermutationTriple.IsClean.even_degree`,
  `TauCeti.PermutationTriple.IsClean.eulerChar_eq`: cycle structure, even degree, and Euler's
  polyhedral formula for clean triples.
* `TauCeti.PermutationTriple.walshDouble`, `TauCeti.PermutationTriple.isClean_walshDouble`,
  `TauCeti.PermutationTriple.walshDouble_injective`, `TauCeti.PermutationTriple.walshDouble_smul`,
  `TauCeti.PermutationTriple.cycleData_walshDouble`,
  `TauCeti.PermutationTriple.eulerChar_walshDouble`,
  `TauCeti.PermutationTriple.isConnected_walshDouble_iff`,
  `TauCeti.PermutationTriple.genus_walshDouble`: Walsh's bipartite edge-doubling construction and
  its exact combinatorial and topological preservation theorems.
-/

public section

/-! ### Canonical block-swap involution on `Fin (n + n)` -/

namespace Equiv.Perm

open Equiv

section FinBlockSwap

variable {n : ℕ}

/-- The canonical fixed-point-free block-exchange involution on `Fin (n + n)`, swapping
`Fin.castAdd n i` and `Fin.natAdd n i` for every `i : Fin n` via `finSumFinEquiv`. -/
def finBlockSwap (n : ℕ) : Perm (Fin (n + n)) :=
  finSumFinEquiv.permCongr (Equiv.sumComm (Fin n) (Fin n))

/-- Defining formula for `Equiv.Perm.finBlockSwap`. -/
theorem finBlockSwap_def (n : ℕ) :
    finBlockSwap n = finSumFinEquiv.permCongr (Equiv.sumComm (Fin n) (Fin n)) := by rfl

/-- `finBlockSwap n` sends the left summand index `Fin.castAdd n i` to `Fin.natAdd n i`. -/
@[simp, grind =] theorem finBlockSwap_apply_castAdd (i : Fin n) :
    finBlockSwap n (Fin.castAdd n i) = Fin.natAdd n i := by
  rw [← finSumFinEquiv_apply_left, finBlockSwap_def, Equiv.permCongr_apply,
    Equiv.symm_apply_apply, Equiv.sumComm_apply, Sum.swap_inl, finSumFinEquiv_apply_right]

/-- `finBlockSwap n` sends the right summand index `Fin.natAdd n i` to `Fin.castAdd n i`. -/
@[grind =] theorem finBlockSwap_apply_natAdd (i : Fin n) :
    finBlockSwap n (Fin.natAdd n i) = Fin.castAdd n i := by
  rw [← finSumFinEquiv_apply_right, finBlockSwap_def, Equiv.permCongr_apply,
    Equiv.symm_apply_apply, Equiv.sumComm_apply, Sum.swap_inr, finSumFinEquiv_apply_left]

/-- `finBlockSwap n` sends the right summand index `i.addNat n` to `Fin.castAdd n i`. -/
@[simp, grind =] theorem finBlockSwap_apply_addNat (i : Fin n) :
    finBlockSwap n (i.addNat n) = Fin.castAdd n i := by
  rw [← Fin.natAdd_eq_addNat, finBlockSwap_apply_natAdd]

private lemma finSumPerm_apply_addNat (σ τ : Perm (Fin n)) (j : Fin n) :
    finSumPerm σ τ (j.addNat n) = (τ j).addNat n := by
  rw [← Fin.natAdd_eq_addNat, finSumPerm_apply_natAdd, Fin.natAdd_eq_addNat]

/-- The block-exchange permutation `finBlockSwap n` is involutive. -/
theorem finBlockSwap_involutive (n : ℕ) : Function.Involutive (finBlockSwap n) := by
  intro x
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective x <;> simp

/-- Squaring `finBlockSwap n` yields the identity permutation on `Fin (n + n)`. -/
@[simp, grind =] theorem finBlockSwap_mul_self (n : ℕ) : finBlockSwap n * finBlockSwap n = 1 :=
  Equiv.ext (finBlockSwap_involutive n)

/-- The block-exchange involution `finBlockSwap n` is its own inverse. -/
@[simp, grind =] theorem finBlockSwap_inv (n : ℕ) : (finBlockSwap n)⁻¹ = finBlockSwap n :=
  inv_eq_iff_mul_eq_one.mpr (finBlockSwap_mul_self n)

/-- The block-exchange involution `finBlockSwap n` has no fixed points. -/
theorem finBlockSwap_apply_ne (x : Fin (n + n)) : finBlockSwap n x ≠ x := by
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective x
  · simp only [finSumFinEquiv_apply_left, finBlockSwap_apply_castAdd, ne_eq, Fin.ext_iff,
      Fin.val_natAdd, Fin.val_castAdd]
    omega
  · simp only [finSumFinEquiv_apply_right, finBlockSwap_apply_natAdd, ne_eq, Fin.ext_iff,
      Fin.val_castAdd, Fin.val_natAdd]
    omega

/-- Conjugating `finSumPerm σ τ` by `finBlockSwap n` swaps its two summand permutations. -/
@[simp] theorem finBlockSwap_mul_finSumPerm_mul_finBlockSwap (σ τ : Perm (Fin n)) :
    finBlockSwap n * finSumPerm σ τ * finBlockSwap n = finSumPerm τ σ := by
  ext x
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective x <;> simp [finSumPerm_apply_addNat]

end FinBlockSwap

end Equiv.Perm

/-! ### Pre-clean and clean ribbon maps, Euler's polyhedral formula, and Walsh edge-doubling -/

namespace TauCeti.PermutationTriple

open Equiv Equiv.Perm _root_.MulAction

section CleanAndWalsh

variable {m n : ℕ}

/-- A permutation triple `t` is *pre-clean* if `t.σ1 * t.σ1 = 1`. -/
def IsPreclean (t : PermutationTriple n) : Prop := t.σ1 * t.σ1 = 1

/-- Characterization of `IsPreclean` by the involution equation `t.σ1 * t.σ1 = 1`. -/
@[grind =] theorem isPreclean_iff (t : PermutationTriple n) :
    t.IsPreclean ↔ t.σ1 * t.σ1 = 1 := Iff.rfl

/-- For a pre-clean triple, `t.σ1` is an involutive permutation of `Fin n`. -/
theorem IsPreclean.involutive_σ1 {t : PermutationTriple n} (ht : t.IsPreclean) :
    Function.Involutive t.σ1 := fun x ↦
  DFunLike.congr_fun ht x

/-- For a pre-clean triple, `t.σ1` is its own inverse. -/
theorem IsPreclean.σ1_inv {t : PermutationTriple n} (ht : t.IsPreclean) : t.σ1⁻¹ = t.σ1 :=
  inv_eq_iff_mul_eq_one.mpr ht

/-- The trivial permutation triple `1` is pre-clean in every degree. -/
@[simp] theorem isPreclean_one : (1 : PermutationTriple n).IsPreclean := by
  rw [isPreclean_iff, one_σ1, mul_one]

/-- Pre-cleanliness is invariant under sheet relabeling. -/
@[simp, grind =] theorem isPreclean_smul_iff (τ : Perm (Fin n)) (t : PermutationTriple n) :
    (τ • t).IsPreclean ↔ t.IsPreclean := by
  have key : ∀ (υ : Perm (Fin n)) (s : PermutationTriple n), s.IsPreclean → (υ • s).IsPreclean := by
    intro υ s hs
    rw [isPreclean_iff, smul_σ1]
    calc
      υ * s.σ1 * υ⁻¹ * (υ * s.σ1 * υ⁻¹) = υ * (s.σ1 * s.σ1) * υ⁻¹ := by group
      _ = 1 := by rw [s.isPreclean_iff.mp hs]; group
  exact ⟨fun h ↦ by simpa using key τ⁻¹ (τ • t) h, key τ t⟩

/-- Isomorphic permutation triples are pre-clean together. -/
theorem Equivalent.isPreclean_iff {t t' : PermutationTriple n} (h : Equivalent t t') :
    t.IsPreclean ↔ t'.IsPreclean := by
  obtain ⟨τ, rfl⟩ := equivalent_iff_exists_smul_eq.mp h
  exact (isPreclean_smul_iff τ t).symm

/-- Pre-cleanliness is invariant under sheet transport along `e : Fin n ≃ Fin m`. -/
@[simp, grind =] theorem isPreclean_transport_iff (e : Fin n ≃ Fin m) (t : PermutationTriple n) :
    (transport e t).IsPreclean ↔ t.IsPreclean := by
  rw [isPreclean_iff, isPreclean_iff, transport_apply_σ1, ← map_mul]
  exact map_eq_one_iff e.permCongrHom e.permCongrHom.injective

/-- Pre-cleanliness is invariant under Poincaré vertex–face duality `swap0Inf`. -/
@[simp, grind =] theorem isPreclean_swap0Inf_iff (t : PermutationTriple n) :
    (swap0Inf t).IsPreclean ↔ t.IsPreclean := by rw [isPreclean_iff, isPreclean_iff, swap0Inf_σ1]

/-- A permutation triple `t` is *clean* if `t.σ1` is a fixed-point-free involution
(`t.σ1 * t.σ1 = 1` and `∀ x, t.σ1 x ≠ x`). -/
def IsClean (t : PermutationTriple n) : Prop := t.σ1 * t.σ1 = 1 ∧ ∀ x, t.σ1 x ≠ x

/-- Characterization of `IsClean` as `t.σ1 * t.σ1 = 1` with no fixed points. -/
@[grind =] theorem isClean_iff (t : PermutationTriple n) :
    t.IsClean ↔ t.σ1 * t.σ1 = 1 ∧ ∀ x, t.σ1 x ≠ x := Iff.rfl

/-- Every clean permutation triple is pre-clean. -/
theorem IsClean.isPreclean {t : PermutationTriple n} (ht : t.IsClean) : t.IsPreclean := ht.1

/-- Cleanliness is invariant under sheet relabeling. -/
@[simp, grind =] theorem isClean_smul_iff (τ : Perm (Fin n)) (t : PermutationTriple n) :
    (τ • t).IsClean ↔ t.IsClean := by
  have key : ∀ (υ : Perm (Fin n)) (s : PermutationTriple n), s.IsClean → (υ • s).IsClean := by
    intro υ s hs
    refine ⟨(isPreclean_smul_iff υ s).mpr hs.isPreclean, fun x hx ↦ hs.2 (υ⁻¹ x) ?_⟩
    have hx' := congrArg (υ⁻¹ : Perm (Fin n)) hx
    simpa [smul_σ1, Perm.mul_apply] using hx'
  exact ⟨fun h ↦ by simpa using key τ⁻¹ (τ • t) h, key τ t⟩

/-- Isomorphic permutation triples are clean together. -/
theorem Equivalent.isClean_iff {t t' : PermutationTriple n} (h : Equivalent t t') :
    t.IsClean ↔ t'.IsClean := by
  obtain ⟨τ, rfl⟩ := equivalent_iff_exists_smul_eq.mp h
  exact (isClean_smul_iff τ t).symm

/-- Cleanliness is invariant under sheet transport along `e : Fin n ≃ Fin m`. -/
@[simp, grind =] theorem isClean_transport_iff (e : Fin n ≃ Fin m) (t : PermutationTriple n) :
    (transport e t).IsClean ↔ t.IsClean := by
  refine ⟨fun ⟨hp, hne⟩ ↦ ⟨(isPreclean_transport_iff e t).mp hp, fun x hx ↦ hne (e x) ?_⟩,
    fun ⟨hp, hne⟩ ↦ ⟨(isPreclean_transport_iff e t).mpr hp, fun y hy ↦ hne (e.symm y) ?_⟩⟩
  · simp [transport_apply_σ1, Equiv.permCongrHom_coe, hx]
  · have hy' := congrArg e.symm hy
    simpa [transport_apply_σ1, Equiv.permCongrHom_coe] using hy'

/-- Cleanliness is invariant under Poincaré vertex–face duality `swap0Inf`. -/
@[simp, grind =] theorem isClean_swap0Inf_iff (t : PermutationTriple n) :
    (swap0Inf t).IsClean ↔ t.IsClean := by rw [isClean_iff, isClean_iff, swap0Inf_σ1]

/-- Every sheet of a clean permutation triple has minimal period `2` under `t.σ1`. -/
theorem IsClean.minimalPeriod_σ1 {t : PermutationTriple n} (ht : t.IsClean) (x : Fin n) :
    Function.minimalPeriod t.σ1 x = 2 := by
  have hper : Function.IsPeriodicPt t.σ1 2 x := by
    change (t.σ1^[2]) x = x
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    exact ht.isPreclean.involutive_σ1 x
  have hdvd : Function.minimalPeriod t.σ1 x ∣ 2 := hper.minimalPeriod_dvd
  have hpos : 0 < Function.minimalPeriod t.σ1 x := hper.minimalPeriod_pos (by decide)
  have hne1 : Function.minimalPeriod t.σ1 x ≠ 1 := by
    intro h1
    have hfix := Function.isPeriodicPt_minimalPeriod t.σ1 x
    rw [h1, Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_one] at hfix
    exact ht.2 x hfix
  have hle : Function.minimalPeriod t.σ1 x ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- For a clean permutation triple `t`, `t.σ1.partition.parts` consists of `orbitCount t.σ1` parts
equal to `2`. -/
theorem IsClean.parts_partition_σ1 {t : PermutationTriple n} (ht : t.IsClean) :
    t.σ1.partition.parts = Multiset.replicate (orbitCount t.σ1) 2 := by
  classical
  let _ : Fintype (Quotient (SameCycle.setoid t.σ1)) := Fintype.ofFinite _
  have hmap := fullCycleType_eq_map_univ t.σ1 (Equiv.refl _) (f := fun _ ↦ 2) fun x ↦
    (ht.minimalPeriod_σ1 x).symm
  rw [← fullCycleType_def, hmap, Multiset.map_const', Finset.card_val, Finset.card_univ,
    orbitCount_def, Nat.card_eq_fintype_card]

/-- In a clean degree-`n` permutation triple `t`, `2 * orbitCount t.σ1 = n`. -/
theorem IsClean.two_mul_orbitCount_σ1 {t : PermutationTriple n} (ht : t.IsClean) :
    2 * orbitCount t.σ1 = n := by
  have hsum := t.σ1.partition.parts_sum
  rw [ht.parts_partition_σ1, Multiset.sum_replicate, smul_eq_mul, Fintype.card_fin,
    mul_comm] at hsum
  exact hsum

/-- Every clean permutation triple has even degree. -/
theorem IsClean.even_degree {t : PermutationTriple n} (ht : t.IsClean) : Even n :=
  ⟨orbitCount t.σ1, by have h := ht.two_mul_orbitCount_σ1; omega⟩

/-- **Euler's polyhedral formula for clean maps** (`V - E + F = χ`): for a clean permutation triple
`t`, `t.eulerChar = orbitCount t.σ0 - orbitCount t.σ1 + orbitCount t.σinf`. -/
theorem IsClean.eulerChar_eq {t : PermutationTriple n} (ht : t.IsClean) :
    t.eulerChar = (orbitCount t.σ0 : ℤ) - orbitCount t.σ1 + orbitCount t.σinf := by
  have h := ht.two_mul_orbitCount_σ1
  rw [eulerChar_def]
  omega

/-- **Walsh's bipartite edge-doubling**: maps an arbitrary degree-`n` permutation triple `t` to a
clean degree-`(n + n)` triple with `(walshDouble t).σ0 = finSumPerm t.σ0 t.σ1` and
`(walshDouble t).σ1 = finBlockSwap n`. -/
def walshDouble (t : PermutationTriple n) : PermutationTriple (n + n) :=
  ofTwo (finSumPerm t.σ0 t.σ1) (finBlockSwap n)

/-- Defining formula for `TauCeti.PermutationTriple.walshDouble`. -/
theorem walshDouble_def (t : PermutationTriple n) :
    walshDouble t = ofTwo (finSumPerm t.σ0 t.σ1) (finBlockSwap n) := by rfl

/-- The `0`-component of `walshDouble t` is the blockwise sum `finSumPerm t.σ0 t.σ1`. -/
@[simp, grind =] theorem walshDouble_σ0 (t : PermutationTriple n) :
    (walshDouble t).σ0 = finSumPerm t.σ0 t.σ1 := by rfl

/-- The `1`-component of `walshDouble t` is the block-exchange involution `finBlockSwap n`. -/
@[simp, grind =] theorem walshDouble_σ1 (t : PermutationTriple n) :
    (walshDouble t).σ1 = finBlockSwap n := by rfl

/-- The `∞`-component of `walshDouble t` is `(finBlockSwap n * finSumPerm t.σ0 t.σ1)⁻¹`. -/
@[simp, grind =] theorem walshDouble_σinf (t : PermutationTriple n) :
    (walshDouble t).σinf = (finBlockSwap n * finSumPerm t.σ0 t.σ1)⁻¹ := by rfl

/-- Walsh's edge-doubling `walshDouble t` is always a clean permutation triple. -/
theorem isClean_walshDouble (t : PermutationTriple n) : (walshDouble t).IsClean :=
  ⟨finBlockSwap_mul_self n, finBlockSwap_apply_ne⟩

/-- Walsh's edge-doubling map `walshDouble : PermutationTriple n → PermutationTriple (n + n)` is
injective. -/
theorem walshDouble_injective : Function.Injective (walshDouble (n := n)) := by
  intro t t' h
  have h0 := congrArg PermutationTriple.σ0 h
  rw [walshDouble_σ0, walshDouble_σ0] at h0
  refine ext_of_two (Equiv.ext fun i ↦ ?_) (Equiv.ext fun j ↦ ?_)
  · apply Fin.castAdd_injective n
    simpa only [finSumPerm_apply_castAdd] using DFunLike.congr_fun h0 (Fin.castAdd n i)
  · apply Fin.natAdd_injective n
    simpa only [finSumPerm_apply_natAdd] using DFunLike.congr_fun h0 (Fin.natAdd n j)

/-- Walsh's edge-doubling is equivariant under diagonal sheet relabeling `finSumPerm ρ ρ`. -/
@[simp, grind =] theorem walshDouble_smul (ρ : Perm (Fin n)) (t : PermutationTriple n) :
    walshDouble (ρ • t) = finSumPerm ρ ρ • walshDouble t := by
  apply ext_of_two
  · simp only [walshDouble_σ0, smul_σ0, smul_σ1, finSumPerm_inv, finSumPerm_mul]
  · rw [walshDouble_σ1, smul_σ1, walshDouble_σ1, eq_mul_inv_iff_mul_eq]
    calc
      finBlockSwap n * finSumPerm ρ ρ
          = finBlockSwap n * finSumPerm ρ ρ * (finBlockSwap n * finBlockSwap n) := by
            rw [finBlockSwap_mul_self, mul_one]
      _ = finBlockSwap n * finSumPerm ρ ρ * finBlockSwap n * finBlockSwap n := by group
      _ = finSumPerm ρ ρ * finBlockSwap n := by
            rw [finBlockSwap_mul_finSumPerm_mul_finBlockSwap]

/-- Isomorphic permutation triples have isomorphic Walsh edge-doublings. -/
theorem Equivalent.walshDouble {t t' : PermutationTriple n} (h : Equivalent t t') :
    Equivalent (walshDouble t) (walshDouble t') := by
  obtain ⟨ρ, rfl⟩ := equivalent_iff_exists_smul_eq.mp h
  exact equivalent_iff_exists_smul_eq.mpr ⟨finSumPerm ρ ρ, (walshDouble_smul ρ t).symm⟩

private def walshSumPerm (σ₀ σ₁ : Perm (Fin n)) : Perm (Fin n ⊕ Fin n) :=
  Equiv.sumComm (Fin n) (Fin n) * Perm.sumCongr σ₀ σ₁

private lemma walshSumPerm_sq (σ₀ σ₁ : Perm (Fin n)) :
    walshSumPerm σ₀ σ₁ ^ 2 = Perm.sumCongr (σ₁ * σ₀) (σ₀ * σ₁) := by
  ext z
  rcases z with x | y <;> simp [walshSumPerm, sq]

private lemma walshSumPerm_pow_two_mul_inl (σ₀ σ₁ : Perm (Fin n)) (k : ℕ) (x : Fin n) :
    (walshSumPerm σ₀ σ₁ ^ (2 * k)) (.inl x) = .inl (((σ₁ * σ₀) ^ k) x) := by
  rw [pow_mul, walshSumPerm_sq, Perm.sumCongr_pow, Perm.sumCongr_apply, Sum.map_inl]

private lemma walshSumPerm_zpow_two_mul_inl (σ₀ σ₁ : Perm (Fin n)) (k : ℤ) (x : Fin n) :
    (walshSumPerm σ₀ σ₁ ^ (2 * k)) (.inl x) = .inl (((σ₁ * σ₀) ^ k) x) := by
  have hsq : (walshSumPerm σ₀ σ₁ ^ (2 : ℤ)) = Perm.sumCongr (σ₁ * σ₀) (σ₀ * σ₁) := by
    simpa only [zpow_ofNat] using walshSumPerm_sq σ₀ σ₁
  rw [zpow_mul, hsq, Perm.sumCongr_zpow, Perm.sumCongr_apply, Sum.map_inl]

private def walshOrbitEquiv (σ₀ σ₁ : Perm (Fin n)) :
    Quotient (SameCycle.setoid (σ₁ * σ₀)) ≃
      Quotient (SameCycle.setoid (walshSumPerm σ₀ σ₁)) where
  toFun := Quotient.map Sum.inl fun x y ⟨k, hk⟩ ↦
    ⟨2 * k, by rw [walshSumPerm_zpow_two_mul_inl, hk]⟩
  invFun := Quotient.map (Sum.elim id σ₁) fun z w hzw ↦
    hzw.map_of_forall_sameCycle_apply fun
      | .inl x => ⟨1, by simp [walshSumPerm]⟩
      | .inr y => SameCycle.refl _ _
  left_inv q := Quotient.inductionOn q fun _ ↦ rfl
  right_inv q := Quotient.inductionOn q fun
    | .inl _ => rfl
    | .inr y =>
      have hstep : (walshSumPerm σ₀ σ₁).SameCycle (.inr y) (.inl (σ₁ y)) :=
        ⟨1, by simp [walshSumPerm]⟩
      Quotient.sound hstep.symm

private lemma minimalPeriod_walshSumPerm_inl (σ₀ σ₁ : Perm (Fin n)) (x : Fin n) :
    Function.minimalPeriod (walshSumPerm σ₀ σ₁) (.inl x) =
      2 * Function.minimalPeriod (σ₁ * σ₀) x := by
  set τ := walshSumPerm σ₀ σ₁
  set p := Function.minimalPeriod (σ₁ * σ₀) x
  set q := Function.minimalPeriod τ (.inl x)
  apply Nat.dvd_antisymm
  · refine Function.IsPeriodicPt.minimalPeriod_dvd ?_
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow,
      walshSumPerm_pow_two_mul_inl, Perm.coe_pow]
    exact congrArg Sum.inl (Function.isPeriodicPt_minimalPeriod (σ₁ * σ₀) x)
  · have hq : (τ ^ q) (.inl x) = .inl x := by
      rw [Perm.coe_pow]
      exact Function.isPeriodicPt_minimalPeriod τ (.inl x)
    have hmod : q % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
      · exact h0
      · exfalso
        have hdecomp : q = 1 + 2 * (q / 2) := by omega
        rw [hdecomp, pow_add, pow_one, Perm.mul_apply, walshSumPerm_pow_two_mul_inl] at hq
        simp [τ, walshSumPerm] at hq
    have hdvd : p ∣ q / 2 := by
      refine Function.IsPeriodicPt.minimalPeriod_dvd ?_
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]
      have hdecomp : 2 * (q / 2) = q := by omega
      have h1 := walshSumPerm_pow_two_mul_inl σ₀ σ₁ (q / 2) x
      rw [hdecomp, hq] at h1
      exact Sum.inl.inj h1.symm
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k, ?_⟩
    calc
      q = 2 * (q / 2) := by omega
      _ = 2 * (p * k) := by rw [hk]
      _ = 2 * p * k := (mul_assoc 2 p k).symm

private lemma parts_partition_walshSumPerm (σ₀ σ₁ : Perm (Fin n)) :
    (walshSumPerm σ₀ σ₁).partition.parts = ((σ₁ * σ₀).partition.parts).map (2 * ·) := by
  classical
  set τ := walshSumPerm σ₀ σ₁
  set ρ := σ₁ * σ₀
  let _ : Fintype (Quotient (SameCycle.setoid ρ)) := Fintype.ofFinite _
  let f : Quotient (SameCycle.setoid ρ) → ℕ :=
    Quotient.lift (Function.minimalPeriod ρ) fun _ _ h ↦ h.minimalPeriod_eq
  have hρ := fullCycleType_eq_map_univ ρ (Equiv.refl _) (f := f) fun _ ↦ rfl
  have hτ := fullCycleType_eq_map_univ τ (walshOrbitEquiv σ₀ σ₁).symm (f := fun c ↦ 2 * f c)
    fun z ↦ by
      rcases z with x | y
      · exact (minimalPeriod_walshSumPerm_inl σ₀ σ₁ x).symm
      · have hstep : τ.SameCycle (.inr y) (.inl (σ₁ y)) := ⟨1, by simp [τ, walshSumPerm]⟩
        calc
          2 * f ((walshOrbitEquiv σ₀ σ₁).symm (Quotient.mk _ (.inr y)))
              = 2 * Function.minimalPeriod ρ (σ₁ y) := rfl
          _ = Function.minimalPeriod τ (.inl (σ₁ y)) :=
              (minimalPeriod_walshSumPerm_inl σ₀ σ₁ (σ₁ y)).symm
          _ = Function.minimalPeriod τ (.inr y) := hstep.symm.minimalPeriod_eq
  rw [← fullCycleType_def, ← fullCycleType_def, hτ, hρ, Multiset.map_map]
  rfl

private lemma finBlockSwap_mul_finSumPerm_eq_permCongr (σ₀ σ₁ : Perm (Fin n)) :
    finBlockSwap n * finSumPerm σ₀ σ₁ = finSumFinEquiv.permCongr (walshSumPerm σ₀ σ₁) := by
  have hsum : finSumPerm σ₀ σ₁ = finSumFinEquiv.permCongr (Perm.sumCongr σ₀ σ₁) :=
    Equiv.ext fun x ↦ finSumPerm_apply σ₀ σ₁ x
  rw [finBlockSwap_def, hsum, ← Equiv.permCongrHom_coe, ← map_mul]
  rfl

/-- The `0`-component of `walshDouble t` has `orbitCount t.σ0 + orbitCount t.σ1` cycles. -/
theorem orbitCount_walshDouble_σ0 (t : PermutationTriple n) :
    orbitCount (walshDouble t).σ0 = orbitCount t.σ0 + orbitCount t.σ1 := by
  rw [walshDouble_σ0, orbitCount_finSumPerm]

/-- The `1`-component of `walshDouble t` has `n` cycles. -/
theorem orbitCount_walshDouble_σ1 (t : PermutationTriple n) :
    orbitCount (walshDouble t).σ1 = n := by
  have h := (isClean_walshDouble t).two_mul_orbitCount_σ1
  omega

/-- The `∞`-component of `walshDouble t` has the same number of cycles as `t.σinf`. -/
theorem orbitCount_walshDouble_σinf (t : PermutationTriple n) :
    orbitCount (walshDouble t).σinf = orbitCount t.σinf := by
  rw [walshDouble_σinf, orbitCount_inv, finBlockSwap_mul_finSumPerm_eq_permCongr,
    Equiv.orbitCount_permCongr, orbitCount_def,
    ← Nat.card_congr (walshOrbitEquiv t.σ0 t.σ1), ← orbitCount_def,
    t.σ1_mul_σ0_eq_σinf_inv, orbitCount_inv]

/-- The full cycle partition of `(walshDouble t).σinf` doubles every part of that of `t.σinf`. -/
theorem cycleData_walshDouble_σinf (t : PermutationTriple n) :
    (walshDouble t).cycleData.2.2 = t.cycleData.2.2.map (2 * ·) := by
  rw [cycleData_σinf, cycleData_σinf, walshDouble_σinf, parts_partition_inv,
    finBlockSwap_mul_finSumPerm_eq_permCongr, parts_partition_permCongr,
    parts_partition_walshSumPerm, t.σ1_mul_σ0_eq_σinf_inv, parts_partition_inv]

/-- Full ordered cycle data of `walshDouble t`. -/
@[simp, grind =] theorem cycleData_walshDouble (t : PermutationTriple n) :
    (walshDouble t).cycleData =
      (t.cycleData.1 + t.cycleData.2.1, Multiset.replicate n 2, t.cycleData.2.2.map (2 * ·)) := by
  refine Prod.ext ?_ (Prod.ext ?_ (cycleData_walshDouble_σinf t))
  · simp [cycleData_σ0]
  · rw [cycleData_σ1, (isClean_walshDouble t).parts_partition_σ1, orbitCount_walshDouble_σ1]

/-- Ordered cycle counts of `walshDouble t`. -/
@[simp, grind =] theorem cycleCounts_walshDouble (t : PermutationTriple n) :
    (walshDouble t).cycleCounts = (orbitCount t.σ0 + orbitCount t.σ1, n, orbitCount t.σinf) := by
  simp only [Prod.ext_iff, cycleCounts_σ0, cycleCounts_σ1, cycleCounts_σinf]
  exact ⟨orbitCount_walshDouble_σ0 t, orbitCount_walshDouble_σ1 t, orbitCount_walshDouble_σinf t⟩

/-- Walsh's edge-doubling preserves the Euler characteristic identically. -/
@[simp, grind =] theorem eulerChar_walshDouble (t : PermutationTriple n) :
    (walshDouble t).eulerChar = t.eulerChar := by
  rw [(isClean_walshDouble t).eulerChar_eq, orbitCount_walshDouble_σ0, orbitCount_walshDouble_σ1,
    orbitCount_walshDouble_σinf, eulerChar_def]
  push_cast
  ring

/-- Walsh's edge-doubling preserves connectedness identically. -/
@[simp, grind =] theorem isConnected_walshDouble_iff (t : PermutationTriple n) :
    (walshDouble t).IsConnected ↔ t.IsConnected := by
  rw [isConnected_iff, isConnected_iff]
  refine ⟨fun ⟨hnn, hw⟩ ↦ ⟨by omega, ⟨fun x y ↦ ?_⟩⟩, fun ⟨hn, ht⟩ ↦ ⟨by omega, ⟨fun u v ↦ ?_⟩⟩⟩
  · let proj : Fin (n + n) → Fin n := fun z ↦ Sum.elim id id (finSumFinEquiv.symm z)
    have hproj_cast (i : Fin n) : proj (Fin.castAdd n i) = i := by
      rw [← finSumFinEquiv_apply_left]
      dsimp only [proj]
      rw [Equiv.symm_apply_apply, Sum.elim_inl, id_eq]
    have hproj_nat (i : Fin n) : proj (Fin.natAdd n i) = i := by
      rw [← finSumFinEquiv_apply_right]
      dsimp only [proj]
      rw [Equiv.symm_apply_apply, Sum.elim_inr, id_eq]
    let q : Fin (n + n) → orbitRel.Quotient t.monodromyGroup (Fin n) :=
      fun z ↦ Quotient.mk'' (proj z)
    have hq0 (z : Fin (n + n)) : q ((walshDouble t).σ0 z) = q z := by
      obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective z
      · dsimp only [q]
        rw [finSumFinEquiv_apply_left, walshDouble_σ0, finSumPerm_apply_castAdd,
          hproj_cast, hproj_cast]
        exact Quotient.sound (mem_orbit i (⟨t.σ0, t.σ0_mem_monodromyGroup⟩ : t.monodromyGroup))
      · dsimp only [q]
        rw [finSumFinEquiv_apply_right, walshDouble_σ0, finSumPerm_apply_natAdd,
          hproj_nat, hproj_nat]
        exact Quotient.sound (mem_orbit j (⟨t.σ1, t.σ1_mem_monodromyGroup⟩ : t.monodromyGroup))
    have hq1 (z : Fin (n + n)) : q ((walshDouble t).σ1 z) = q z := by
      obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective z
      · dsimp only [q]
        rw [finSumFinEquiv_apply_left, walshDouble_σ1, finBlockSwap_apply_castAdd,
          hproj_nat, hproj_cast]
      · dsimp only [q]
        rw [finSumFinEquiv_apply_right, walshDouble_σ1, finBlockSwap_apply_natAdd,
          hproj_cast, hproj_nat]
    obtain ⟨w, hwxy⟩ := hw.exists_smul_eq (Fin.castAdd n x) (Fin.castAdd n y)
    have hqw : q (Fin.castAdd n y) = q (Fin.castAdd n x) := by
      calc
        q (Fin.castAdd n y) = q (w.1 (Fin.castAdd n x)) := congrArg q hwxy.symm
        _ = q (Fin.castAdd n x) := (walshDouble t).apply_eq_of_mem_monodromyGroup hq0 hq1 w.2 _
    dsimp only [q] at hqw
    rw [hproj_cast, hproj_cast] at hqw
    exact mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact' hqw))
  · set W := (walshDouble t).monodromyGroup
    let q : Fin (n + n) → orbitRel.Quotient W (Fin (n + n)) := Quotient.mk''
    have hg0_mem : finSumPerm t.σ0 t.σ1 ∈ W := (walshDouble t).σ0_mem_monodromyGroup
    have hswap_mem : finBlockSwap n ∈ W := (walshDouble t).σ1_mem_monodromyGroup
    have hg1_mem : finSumPerm t.σ1 t.σ0 ∈ W := by
      rw [← finBlockSwap_mul_finSumPerm_mul_finBlockSwap]
      exact mul_mem (mul_mem hswap_mem hg0_mem) hswap_mem
    let f : Fin n → orbitRel.Quotient W (Fin (n + n)) := fun i ↦ q (Fin.castAdd n i)
    have hf0 (i : Fin n) : f (t.σ0 i) = f i := by
      change q (Fin.castAdd n (t.σ0 i)) = q (Fin.castAdd n i)
      rw [← finSumPerm_apply_castAdd t.σ0 t.σ1 i]
      exact Quotient.sound (mem_orbit _ (⟨finSumPerm t.σ0 t.σ1, hg0_mem⟩ : W))
    have hf1 (i : Fin n) : f (t.σ1 i) = f i := by
      change q (Fin.castAdd n (t.σ1 i)) = q (Fin.castAdd n i)
      rw [← finSumPerm_apply_castAdd t.σ1 t.σ0 i]
      exact Quotient.sound (mem_orbit _ (⟨finSumPerm t.σ1 t.σ0, hg1_mem⟩ : W))
    have hcast_eq (i j : Fin n) : q (Fin.castAdd n j) = q (Fin.castAdd n i) := by
      obtain ⟨g, hg⟩ := ht.exists_smul_eq i j
      calc
        q (Fin.castAdd n j) = f (g.1 i) := congrArg f hg.symm
        _ = f i := t.apply_eq_of_mem_monodromyGroup hf0 hf1 g.2 i
    have hnat_eq (i : Fin n) : q (Fin.natAdd n i) = q (Fin.castAdd n i) := by
      rw [← finBlockSwap_apply_castAdd i]
      exact Quotient.sound (mem_orbit _ (⟨finBlockSwap n, hswap_mem⟩ : W))
    have hquv : q v = q u := by
      obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective u <;>
        obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective v <;>
        simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      · exact hcast_eq i j
      · exact (hnat_eq j).trans (hcast_eq i j)
      · exact (hcast_eq i j).trans (hnat_eq i).symm
      · exact (hnat_eq j).trans ((hcast_eq i j).trans (hnat_eq i).symm)
    exact mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact' hquv))

/-- Walsh's edge-doubling preserves the genus identically. -/
@[simp, grind =] theorem genus_walshDouble (t : PermutationTriple n) :
    (walshDouble t).genus = t.genus := by rw [genus_def, genus_def, eulerChar_walshDouble]

end CleanAndWalsh

/-! ### Clean and pre-clean map witnesses -/

section Witnesses

/-- In degree `4`, `walshDouble (cyclicTriple 2)` is a connected clean permutation triple. -/
theorem isClean_walshDouble_cyclicTriple_two :
    (walshDouble (cyclicTriple 2)).IsConnected ∧ (walshDouble (cyclicTriple 2)).IsClean :=
  ⟨(isConnected_walshDouble_iff (cyclicTriple 2)).mpr
      (isConnected_cyclicTriple_iff.mpr two_ne_zero),
    isClean_walshDouble (cyclicTriple 2)⟩

/-- In degree `4`, `cyclicTriple 4` is connected and pre-clean (`σ₁ = 1`) without being clean. -/
theorem isPreclean_not_isClean_cyclicTriple_four :
    (cyclicTriple 4).IsConnected ∧ (cyclicTriple 4).IsPreclean ∧ ¬ (cyclicTriple 4).IsClean := by
  refine ⟨isConnected_cyclicTriple_iff.mpr four_ne_zero, ?_, fun hc ↦ hc.2 0 rfl⟩
  rw [isPreclean_iff, cyclicTriple_σ1, mul_one]

/-- In degree `4`, `ofTwo (finRotate 4) c[0, 1, 2]` is connected and not pre-clean. -/
theorem not_isPreclean_ofTwo_finRotate_four :
    (ofTwo (finRotate 4) (c[0, 1, 2] : Perm (Fin 4))).IsConnected ∧
      ¬ (ofTwo (finRotate 4) (c[0, 1, 2] : Perm (Fin 4))).IsPreclean := by
  refine ⟨isConnected_iff.mpr
    ⟨four_ne_zero, isPretransitive_of_finRotate_mem (σ0_mem_monodromyGroup _)⟩, fun hp ↦ ?_⟩
  have hp' : (c[0, 1, 2] : Perm (Fin 4)) * (c[0, 1, 2] : Perm (Fin 4)) = 1 := by
    simpa only [isPreclean_iff, ofTwo_σ1] using hp
  have h0 : ((c[0, 1, 2] : Perm (Fin 4)) * (c[0, 1, 2] : Perm (Fin 4))) 0 = 0 :=
    DFunLike.congr_fun hp' (0 : Fin 4)
  revert h0
  decide

end Witnesses

end TauCeti.PermutationTriple
