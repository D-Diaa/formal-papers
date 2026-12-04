module

public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns
public import PaperLib.GroupTheory.Perm.Denoncourt.Interval
public import PaperLib.Order.Lattice.JoinIrreducibleBirkhoff

/-!
# Denoncourt Vectors, Base Posets, Join-Irreducibles, and `231`-Pattern Comparability

This module develops Denoncourt's join-irreducible base poset $M_\omega$ for the distributive
lattice $\mathbf{c}(\Lambda_\omega)$ of Lehmer codes of lower intervals in the left weak Bruhat
order on `Equiv.Perm (Fin n)`:

1. **Denoncourt vectors $m_{i,x}(\omega)$**: `Equiv.Perm.denoncourtVec` defines the vector
   `Fin n → ℕ` whose $j$-th entry is $0$ for $j < i$, $x$ for $j = i$, $0$ for $i < j$ with
   $\omega(j) < \omega(i)$, and $\max\{0, x - c_{i,j}(\omega)\} = x - c_{i,j}(\omega)$ (in `ℕ`)
   for $i < j$ with $\omega(i) < \omega(j)$, equipped with a complete `@[simp, grind =]` API.
2. **Universal property and membership**: for $x \le \mathbf{c}(\omega)(i)$,
   `ω.denoncourtVec i x ∈ ω.lehmerCodeInterval`; for all $v \in \mathbf{c}(\Lambda_\omega)$ and
   $x \in \mathbb{N}$, `ω.denoncourtVec i x ≤ v ↔ x ≤ v i`, giving the join decomposition
   `v = Finset.univ.sup fun i ↦ ω.denoncourtVec i (v i)`.
3. **Denoncourt chains $C_i(\omega)$ and base poset $M_\omega$**: computable `Finset (Fin n → ℕ)`
   (`denoncourtChain`, `denoncourtBasePoset`), so `↥(ω.denoncourtBasePoset)` inherits
   `PartialOrder`, `Fintype`, and `DecidableEq`. Each chain $C_i(\omega)$ is order-isomorphic to
   `Fin (ω.lehmerCode i)` (`denoncourtChainOrderIsoFin`), chains are disjoint, parameter pairs
   $(i, x)$ are unique, and $|M_\omega| = \sum_i c_i(\omega) = |\mathrm{Inv}(\omega)|$.
4. **Join-irreducibles of $\mathbf{c}(\Lambda_\omega)$**: `v : ↥(ω.lehmerCodeInterval)` is
   join-irreducible (`SupIrred`) iff `v.1 ∈ ω.denoncourtBasePoset`, yielding the order
   isomorphisms `denoncourtBasePosetIsoSupIrred` and `lehmerCodeIntervalIsoLowerSetBasePoset`.
5. **Comparability and `231`-pattern characterization**: cross-chain order never increases the
   base index; chains across inversions are incomparable; for $i < j$, $\omega(i) < \omega(j)$,
   and $1 \le y$, $m_{j,y}(\omega) \le m_{i,x}(\omega) \iff m_{j,y}(\omega) < m_{i,x}(\omega)
   \iff y + c_{i,j}(\omega) \le x$. Thus $M_\omega$ has a cross-chain comparability iff $\omega$
   contains the pattern `231` (`Equiv.Perm.ContainsPattern PatternPerm.perm231`).
6. **Concrete `[Nontrivial]` witnesses on `Fin 3`**: base posets, cardinalities, comparabilities,
   and `231` containment/avoidance for `finRotate 3` (`231`) and `(finRotate 3)⁻¹` (`312`).

## Main declarations

- Vectors & API: `Equiv.Perm.denoncourtVec`, `denoncourtVec_def`, `denoncourtVec_apply_lt`,
  `denoncourtVec_apply_self`, `denoncourtVec_apply_of_inv`, `denoncourtVec_apply_of_mem_inversions`,
  `denoncourtVec_apply_of_not_inv`, `denoncourtVec_apply_int_max`, `denoncourtVec_apply_le`,
  `denoncourtVec_zero`, `denoncourtVec_eq_zero_iff`, `denoncourtVec_apply_of_gt_eq_zero_iff`,
  `denoncourtVec_apply_pos_iff`, `le_of_denoncourtVec_apply_pos`.
- Universal property: `denoncourtVec_mem_lehmerCodeInterval`, `denoncourtVec_le_iff_of_mem`,
  `eq_sup_denoncourtVec_of_mem`.
- Chains & base poset: `denoncourtChain`, `denoncourtBasePoset`, `mem_denoncourtChain_iff`,
  `mem_denoncourtBasePoset_iff`, `denoncourtVec_mono`, `denoncourtVec_le_same_iff`,
  `denoncourtVec_lt_same_iff`, `denoncourtVec_strictMono`, `denoncourtVec_injective_right`,
  `denoncourtVec_eq_iff`, `isChain_denoncourtChain`, `disjoint_denoncourtChain`,
  `pairwise_disjoint_denoncourtChain`, `card_denoncourtChain`, `card_denoncourtBasePoset`,
  `card_denoncourtBasePoset_eq_card_inversions`, `denoncourtBasePoset_eq_empty_iff`,
  `existsUnique_denoncourt_params_of_mem`, `existsUnique_denoncourtChain_of_mem`,
  `denoncourtChainOrderIsoFin`.
- Join-irreducibles & Birkhoff: `supIrred_denoncourtVec`, `supIrred_lehmerCodeInterval_iff`,
  `set_val_supIrred_eq_denoncourtBasePoset`, `denoncourtBasePosetIsoSupIrred`,
  `lehmerCodeIntervalIsoLowerSetBasePoset`, `natCard_supIrred_lehmerCodeInterval`.
- Comparability & `231`-pattern: `not_denoncourtVec_le_of_lt`, `le_index_of_denoncourtVec_le`,
  `denoncourtChain_incomparable_of_lt_of_gt`, `denoncourtChain_incomparable_of_mem_inversions`,
  `denoncourtVec_le_iff_add_le`, `denoncourtVec_lt_iff_add_le`, `denoncourtVec_lt_iff_int_le`,
  `lt_of_denoncourtVec_le`, `denoncourtVec_gt_implies_lt`,
  `exists_denoncourtVec_lt_iff_tailInvCount_pos`, `exists_denoncourtVec_lt_iff_exists_tailInv`,
  `exists_cross_chain_lt_iff_containsPattern_perm231`,
  `avoidsPattern_perm231_iff_forall_chain_incomparable`.
- Witnesses: `card_denoncourtBasePoset_finRotate_three`, `denoncourtVec_finRotate_three_lt`,
  `containsPattern_perm231_finRotate_three`, `card_denoncourtBasePoset_finRotate_three_inv`,
  `denoncourtBasePoset_finRotate_three_inv_eq_chain`, `avoidsPattern_perm231_finRotate_three_inv`.
-/

@[expose] public section

namespace Equiv.Perm

variable {n : ℕ}

section DenoncourtVectors

/-- The Denoncourt vector $m_{i,x}(\omega) : \mathrm{Fin}\,n \to \mathbb{N}$: $0$ for $j < i$,
$x$ for $j = i$, $0$ for $i < j$ with $\omega(j) < \omega(i)$, and
$\max\{0, x - c_{i,j}(\omega)\} = x - c_{i,j}(\omega)$ (in `ℕ`) for $i < j$ with
$\omega(i) < \omega(j)$. -/
def denoncourtVec (ω : Perm (Fin n)) (i : Fin n) (x : ℕ) : Fin n → ℕ :=
  fun j ↦
    if j < i then 0 else if j = i then x else if ω j < ω i then 0 else x - ω.intervalInvCount i j

theorem denoncourtVec_def (ω : Perm (Fin n)) (i : Fin n) (x : ℕ) :
    ω.denoncourtVec i x = fun j ↦
      if j < i then 0 else if j = i then x
      else if ω j < ω i then 0 else x - ω.intervalInvCount i j := rfl

/-- For `j < i`, the `j`-th coordinate of `ω.denoncourtVec i x` is `0`. -/
theorem denoncourtVec_apply_lt {ω : Perm (Fin n)} {i j : Fin n} (x : ℕ) (hji : j < i) :
    ω.denoncourtVec i x j = 0 := by simp [denoncourtVec_def, hji]

/-- The diagonal entry `(ω.denoncourtVec i x) i` equals `x`. -/
@[simp, grind =] theorem denoncourtVec_apply_self (ω : Perm (Fin n)) (i : Fin n) (x : ℕ) :
    ω.denoncourtVec i x i = x := by simp [denoncourtVec_def]

/-- When `i < j` and `ω j < ω i`, the `j`-th coordinate of `ω.denoncourtVec i x` is `0`. -/
theorem denoncourtVec_apply_of_inv {ω : Perm (Fin n)} {i j : Fin n} (x : ℕ) (hij : i < j)
    (hω : ω j < ω i) : ω.denoncourtVec i x j = 0 := by
  simp [denoncourtVec_def, hij.not_gt, hij.ne', hω]

/-- When `(i, j) ∈ Finset.univ.inversions ω`, `(ω.denoncourtVec i x) j = 0`. -/
theorem denoncourtVec_apply_of_mem_inversions {ω : Perm (Fin n)} {i j : Fin n} (x : ℕ)
    (hinv : (i, j) ∈ Finset.univ.inversions ω) : ω.denoncourtVec i x j = 0 :=
  have h := Finset.mem_inversions.mp hinv; denoncourtVec_apply_of_inv x h.2.2.1 h.2.2.2

/-- When `i < j` and `ω i < ω j`, `(ω.denoncourtVec i x) j = x - ω.intervalInvCount i j`. -/
theorem denoncourtVec_apply_of_not_inv {ω : Perm (Fin n)} {i j : Fin n} (x : ℕ) (hij : i < j)
    (hω : ω i < ω j) : ω.denoncourtVec i x j = x - ω.intervalInvCount i j := by
  simp [denoncourtVec_def, hij.not_gt, hij.ne', hω.not_gt]

/-- Integer-cast formula matching Denoncourt's $\max\{0, x - c_{i,j}(\omega)\}$ clause. -/
theorem denoncourtVec_apply_int_max {ω : Perm (Fin n)} {i j : Fin n} (x : ℕ) (hij : i < j)
    (hω : ω i < ω j) :
    (ω.denoncourtVec i x j : ℤ) = max 0 ((x : ℤ) - (ω.intervalInvCount i j : ℤ)) := by
  rw [denoncourtVec_apply_of_not_inv x hij hω]; omega

/-- Every coordinate of `ω.denoncourtVec i x` is at most `x`. -/
theorem denoncourtVec_apply_le (ω : Perm (Fin n)) (i j : Fin n) (x : ℕ) :
    ω.denoncourtVec i x j ≤ x := by
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · rw [denoncourtVec_apply_lt x hlt]; exact Nat.zero_le x
  · rw [denoncourtVec_apply_self]
  · rcases (ω.injective.ne hgt.ne').lt_or_gt with hω | hω
    · rw [denoncourtVec_apply_of_inv x hgt hω]; exact Nat.zero_le x
    · rw [denoncourtVec_apply_of_not_inv x hgt hω]; exact Nat.sub_le _ _

/-- For parameter `x = 0`, every coordinate of `ω.denoncourtVec i 0` is `0`. -/
@[simp, grind =] theorem denoncourtVec_apply_zero (ω : Perm (Fin n)) (i j : Fin n) :
    ω.denoncourtVec i 0 j = 0 := Nat.eq_zero_of_le_zero (ω.denoncourtVec_apply_le i j 0)

/-- For parameter `x = 0`, `ω.denoncourtVec i 0` is the zero function `0`. -/
@[simp, grind =] theorem denoncourtVec_zero (ω : Perm (Fin n)) (i : Fin n) :
    ω.denoncourtVec i 0 = 0 := funext fun j ↦ ω.denoncourtVec_apply_zero i j

/-- `ω.denoncourtVec i x = 0` if and only if `x = 0`. -/
@[simp, grind =] theorem denoncourtVec_eq_zero_iff (ω : Perm (Fin n)) (i : Fin n) (x : ℕ) :
    ω.denoncourtVec i x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by simpa [denoncourtVec_apply_self] using congrFun h i,
    fun hx ↦ hx ▸ ω.denoncourtVec_zero i⟩

/-- For `i < j`, `ω.denoncourtVec i x j = 0` iff `ω j < ω i` or `x ≤ ω.intervalInvCount i j`. -/
theorem denoncourtVec_apply_of_gt_eq_zero_iff {ω : Perm (Fin n)} {i j : Fin n} (x : ℕ)
    (hij : i < j) :
    ω.denoncourtVec i x j = 0 ↔ ω j < ω i ∨ x ≤ ω.intervalInvCount i j := by
  rcases (ω.injective.ne hij.ne').lt_or_gt with hω | hω
  · simp [denoncourtVec_apply_of_inv x hij hω, hω]
  · simp [denoncourtVec_apply_of_not_inv x hij hω, hω.not_gt, Nat.sub_eq_zero_iff_le]

/-- Characterization of strictly positive entries of `ω.denoncourtVec i x`. -/
theorem denoncourtVec_apply_pos_iff (ω : Perm (Fin n)) (i j : Fin n) (x : ℕ) :
    0 < ω.denoncourtVec i x j ↔
      (j = i ∧ 0 < x) ∨ (i < j ∧ ω i < ω j ∧ ω.intervalInvCount i j < x) := by
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · simp [denoncourtVec_apply_lt x hlt, hlt.ne, hlt.not_gt]
  · simp [denoncourtVec_apply_self]
  · rcases (ω.injective.ne hgt.ne').lt_or_gt with hω | hω
    · simp [denoncourtVec_apply_of_inv x hgt hω, hgt.ne', hω.not_gt]
    · simp [denoncourtVec_apply_of_not_inv x hgt hω, hgt, hgt.ne', hω]

/-- Any coordinate where `ω.denoncourtVec i x` is nonzero satisfies `i ≤ j`. -/
theorem le_of_denoncourtVec_apply_pos {ω : Perm (Fin n)} {i j : Fin n} {x : ℕ}
    (h : 0 < ω.denoncourtVec i x j) : i ≤ j := by
  by_contra hlt
  rw [denoncourtVec_apply_lt x (lt_of_not_ge hlt)] at h; exact lt_irrefl 0 h

end DenoncourtVectors

section UniversalPropertyAndMembership

/-- Whenever `x ≤ ω.lehmerCode i`, `ω.denoncourtVec i x` belongs to `ω.lehmerCodeInterval`. -/
theorem denoncourtVec_mem_lehmerCodeInterval {ω : Perm (Fin n)} {i : Fin n} {x : ℕ}
    (hx : x ≤ ω.lehmerCode i) : ω.denoncourtVec i x ∈ ω.lehmerCodeInterval := by
  rw [mem_lehmerCodeInterval_iff]
  refine ⟨fun j ↦ ?_, fun a b hab hωab ↦ ?_⟩
  · rcases lt_trichotomy j i with hlt | rfl | hgt
    · rw [denoncourtVec_apply_lt x hlt]; exact Nat.zero_le _
    · rw [denoncourtVec_apply_self]; exact hx
    · rcases (ω.injective.ne hgt.ne').lt_or_gt with hω | hω
      · rw [denoncourtVec_apply_of_inv x hgt hω]; exact Nat.zero_le _
      · rw [denoncourtVec_apply_of_not_inv x hgt hω]
        have := lehmerCode_le_lehmerCode_add_intervalInvCount hgt hω; omega
  · rcases lt_trichotomy a i with hlt | rfl | hgt
    · rw [denoncourtVec_apply_lt x hlt]; exact Nat.zero_le _
    · rw [denoncourtVec_apply_self, denoncourtVec_apply_of_not_inv x hab hωab]; omega
    · rcases (ω.injective.ne hgt.ne').lt_or_gt with hω | hω
      · rw [denoncourtVec_apply_of_inv x hgt hω]; exact Nat.zero_le _
      · rw [denoncourtVec_apply_of_not_inv x hgt hω,
          denoncourtVec_apply_of_not_inv x (lt_trans hgt hab) (lt_trans hω hωab)]
        have := intervalInvCount_le_add (b := b) hω; omega

/-- **Universal property of Denoncourt vectors**: for any `v ∈ ω.lehmerCodeInterval` and any
`x : ℕ`, `ω.denoncourtVec i x ≤ v` holds if and only if `x ≤ v i`. -/
theorem denoncourtVec_le_iff_of_mem {ω : Perm (Fin n)} {i : Fin n} {x : ℕ} {v : Fin n → ℕ}
    (hv : v ∈ ω.lehmerCodeInterval) : ω.denoncourtVec i x ≤ v ↔ x ≤ v i := by
  rw [Pi.le_def]
  refine ⟨fun hle ↦ by simpa only [denoncourtVec_apply_self] using hle i, fun hx j ↦ ?_⟩
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · rw [denoncourtVec_apply_lt x hlt]; exact Nat.zero_le _
  · rw [denoncourtVec_apply_self]; exact hx
  · rcases (ω.injective.ne hgt.ne').lt_or_gt with hω | hω
    · rw [denoncourtVec_apply_of_inv x hgt hω]; exact Nat.zero_le _
    · rw [denoncourtVec_apply_of_not_inv x hgt hω]
      have hineq := (mem_lehmerCodeInterval_iff.mp hv).2 i j hgt hω
      exact Nat.sub_le_of_le_add (le_trans hx (by omega))

/-- Every `v ∈ ω.lehmerCodeInterval` equals the pointwise supremum of the Denoncourt vectors
`ω.denoncourtVec i (v i)` over `i : Fin n`. -/
theorem eq_sup_denoncourtVec_of_mem {ω : Perm (Fin n)} {v : Fin n → ℕ}
    (hv : v ∈ ω.lehmerCodeInterval) :
    v = Finset.univ.sup fun i : Fin n ↦ ω.denoncourtVec i (v i) := by
  refine le_antisymm (fun j ↦ ?_)
    (Finset.sup_le fun i _ ↦ (denoncourtVec_le_iff_of_mem hv).mpr le_rfl)
  have hle : ω.denoncourtVec j (v j) ≤
      Finset.univ.sup fun i : Fin n ↦ ω.denoncourtVec i (v i) :=
    Finset.le_sup (f := fun i : Fin n ↦ ω.denoncourtVec i (v i)) (Finset.mem_univ j)
  simpa only [denoncourtVec_apply_self] using hle j

end UniversalPropertyAndMembership

section ChainsAndBasePoset

/-- Monotonicity of `x ↦ ω.denoncourtVec i x`. -/
theorem denoncourtVec_mono (ω : Perm (Fin n)) (i : Fin n) : Monotone (ω.denoncourtVec i) := by
  intro x y hxy j
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · rw [denoncourtVec_apply_lt x hlt, denoncourtVec_apply_lt y hlt]
  · rw [denoncourtVec_apply_self, denoncourtVec_apply_self]; exact hxy
  · rcases (ω.injective.ne hgt.ne').lt_or_gt with hω | hω
    · rw [denoncourtVec_apply_of_inv x hgt hω, denoncourtVec_apply_of_inv y hgt hω]
    · rw [denoncourtVec_apply_of_not_inv x hgt hω, denoncourtVec_apply_of_not_inv y hgt hω]
      exact Nat.sub_le_sub_right hxy _

/-- Order comparison within a single Denoncourt chain: `m_{i,x}(ω) ≤ m_{i,y}(ω) ↔ x ≤ y`. -/
@[simp, grind =] theorem denoncourtVec_le_same_iff (ω : Perm (Fin n)) (i : Fin n) {x y : ℕ} :
    ω.denoncourtVec i x ≤ ω.denoncourtVec i y ↔ x ≤ y :=
  ⟨fun h ↦ by simpa only [denoncourtVec_apply_self] using h i, fun h ↦ ω.denoncourtVec_mono i h⟩

/-- Strict order comparison within a single chain: `m_{i,x}(ω) < m_{i,y}(ω) ↔ x < y`. -/
@[simp, grind =] theorem denoncourtVec_lt_same_iff (ω : Perm (Fin n)) (i : Fin n) {x y : ℕ} :
    ω.denoncourtVec i x < ω.denoncourtVec i y ↔ x < y := by
  simp only [lt_iff_le_not_ge, denoncourtVec_le_same_iff]

/-- Strict monotonicity of `x ↦ ω.denoncourtVec i x`. -/
theorem denoncourtVec_strictMono (ω : Perm (Fin n)) (i : Fin n) :
    StrictMono (ω.denoncourtVec i) := fun _ _ h ↦ (ω.denoncourtVec_lt_same_iff i).mpr h

/-- Injectivity of `x ↦ ω.denoncourtVec i x`. -/
theorem denoncourtVec_injective_right (ω : Perm (Fin n)) (i : Fin n) :
    Function.Injective (ω.denoncourtVec i) := (ω.denoncourtVec_strictMono i).injective

/-- Two positive-parameter Denoncourt vectors coincide iff both indices and parameters agree. -/
theorem denoncourtVec_eq_iff {ω : Perm (Fin n)} {i j : Fin n} {x y : ℕ} (hx : 1 ≤ x)
    (hy : 1 ≤ y) : ω.denoncourtVec i x = ω.denoncourtVec j y ↔ i = j ∧ x = y := by
  refine ⟨fun heq ↦ ?_, fun ⟨hij, hxy⟩ ↦ hij ▸ hxy ▸ rfl⟩
  have hij : i = j := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have h0 := congrFun heq i
      rw [denoncourtVec_apply_self, denoncourtVec_apply_lt y hlt] at h0; omega
    · rfl
    · have h0 := congrFun heq j
      rw [denoncourtVec_apply_lt x hgt, denoncourtVec_apply_self] at h0; omega
  subst hij
  exact ⟨rfl, by simpa only [denoncourtVec_apply_self] using congrFun heq i⟩

/-- The `i`-th Denoncourt chain $C_i(\omega) = \{m_{i,x}(\omega) \mid 1 \le x \le c_i(\omega)\}$
as a computable `Finset (Fin n → ℕ)`. -/
def denoncourtChain (ω : Perm (Fin n)) (i : Fin n) : Finset (Fin n → ℕ) :=
  (Finset.Icc 1 (ω.lehmerCode i)).image (ω.denoncourtVec i)

theorem denoncourtChain_def (ω : Perm (Fin n)) (i : Fin n) :
    ω.denoncourtChain i = (Finset.Icc 1 (ω.lehmerCode i)).image (ω.denoncourtVec i) := rfl

@[simp, grind =] theorem mem_denoncourtChain_iff {ω : Perm (Fin n)} {i : Fin n} {v : Fin n → ℕ} :
    v ∈ ω.denoncourtChain i ↔
      ∃ x : ℕ, 1 ≤ x ∧ x ≤ ω.lehmerCode i ∧ v = ω.denoncourtVec i x := by
  simp only [denoncourtChain_def, Finset.mem_image, Finset.mem_Icc]
  exact ⟨fun ⟨x, ⟨h1, h2⟩, heq⟩ ↦ ⟨x, h1, h2, heq.symm⟩,
    fun ⟨x, h1, h2, heq⟩ ↦ ⟨x, ⟨h1, h2⟩, heq.symm⟩⟩

theorem denoncourtVec_mem_denoncourtChain {ω : Perm (Fin n)} {i : Fin n} {x : ℕ}
    (hx1 : 1 ≤ x) (hx2 : x ≤ ω.lehmerCode i) : ω.denoncourtVec i x ∈ ω.denoncourtChain i :=
  mem_denoncourtChain_iff.mpr ⟨x, hx1, hx2, rfl⟩

/-- The chain `ω.denoncourtChain i` is empty iff `ω.lehmerCode i = 0`. -/
@[simp, grind =] theorem denoncourtChain_eq_empty_iff (ω : Perm (Fin n)) (i : Fin n) :
    ω.denoncourtChain i = ∅ ↔ ω.lehmerCode i = 0 := by
  rw [denoncourtChain_def, Finset.image_eq_empty, Finset.Icc_eq_empty_iff]; omega

/-- Every element of `ω.denoncourtChain i` lies in `ω.lehmerCodeInterval`. -/
theorem denoncourtChain_subset_lehmerCodeInterval (ω : Perm (Fin n)) (i : Fin n) :
    ω.denoncourtChain i ⊆ ω.lehmerCodeInterval := fun _ hv ↦ by
  obtain ⟨_, _, hx2, rfl⟩ := mem_denoncourtChain_iff.mp hv
  exact denoncourtVec_mem_lehmerCodeInterval hx2

/-- Each Denoncourt chain `ω.denoncourtChain i` is totally ordered (`IsChain (· ≤ ·)`). -/
theorem isChain_denoncourtChain (ω : Perm (Fin n)) (i : Fin n) :
    IsChain (· ≤ ·) (ω.denoncourtChain i : Set (Fin n → ℕ)) := fun _ hu _ hv _ ↦ by
  obtain ⟨x, _, _, rfl⟩ := mem_denoncourtChain_iff.mp hu
  obtain ⟨y, _, _, rfl⟩ := mem_denoncourtChain_iff.mp hv
  exact (le_total x y).imp (fun h ↦ ω.denoncourtVec_mono i h) (fun h ↦ ω.denoncourtVec_mono i h)

/-- Distinct Denoncourt chains (`i ≠ j`) are disjoint. -/
theorem disjoint_denoncourtChain {ω : Perm (Fin n)} {i j : Fin n} (hij : i ≠ j) :
    _root_.Disjoint (ω.denoncourtChain i) (ω.denoncourtChain j) := by
  rw [Finset.disjoint_left]; intro v hvi hvj
  obtain ⟨x, hx1, _, rfl⟩ := mem_denoncourtChain_iff.mp hvi
  obtain ⟨y, hy1, _, heq⟩ := mem_denoncourtChain_iff.mp hvj
  exact hij ((denoncourtVec_eq_iff hx1 hy1).mp heq).1

/-- The family of Denoncourt chains `i ↦ ω.denoncourtChain i` is pairwise disjoint on `Fin n`. -/
theorem pairwise_disjoint_denoncourtChain (ω : Perm (Fin n)) :
    _root_.Set.PairwiseDisjoint (_root_.Set.univ : _root_.Set (Fin n)) ω.denoncourtChain :=
  fun _ _ _ _ hij ↦ ω.disjoint_denoncourtChain hij

/-- The cardinality of `ω.denoncourtChain i` equals `ω.lehmerCode i`. -/
@[simp, grind =] theorem card_denoncourtChain (ω : Perm (Fin n)) (i : Fin n) :
    (ω.denoncourtChain i).card = ω.lehmerCode i := by
  rw [denoncourtChain_def, Finset.card_image_of_injective _ (ω.denoncourtVec_injective_right i),
    Nat.card_Icc]; omega

/-- Canonical order isomorphism identifying `↥(ω.denoncourtChain i)` with
`Fin (ω.lehmerCode i)`. -/
def denoncourtChainOrderIsoFin (ω : Perm (Fin n)) (i : Fin n) :
    ↥(ω.denoncourtChain i) ≃o Fin (ω.lehmerCode i) where
  toFun v := ⟨v.1 i - 1, by
    obtain ⟨x, hx1, hx2, hv⟩ := mem_denoncourtChain_iff.mp v.2
    rw [hv, denoncourtVec_apply_self]; omega⟩
  invFun k := ⟨ω.denoncourtVec i (k.val + 1),
    denoncourtVec_mem_denoncourtChain (by omega) (by omega)⟩
  left_inv v := by
    apply Subtype.ext
    obtain ⟨x, hx1, _, hv⟩ := mem_denoncourtChain_iff.mp v.2
    change ω.denoncourtVec i (v.1 i - 1 + 1) = v.1
    rw [hv, denoncourtVec_apply_self, show x - 1 + 1 = x by omega]
  right_inv k := by ext; simp
  map_rel_iff' {a b} := by
    obtain ⟨x, hx1, _, ha⟩ := mem_denoncourtChain_iff.mp a.2
    obtain ⟨y, hy1, _, hb⟩ := mem_denoncourtChain_iff.mp b.2
    change a.1 i - 1 ≤ b.1 i - 1 ↔ a.1 ≤ b.1
    rw [ha, hb, denoncourtVec_apply_self, denoncourtVec_apply_self, denoncourtVec_le_same_iff]
    omega

@[simp, grind =] theorem denoncourtChainOrderIsoFin_apply_val (ω : Perm (Fin n)) (i : Fin n)
    (v : ↥(ω.denoncourtChain i)) : (ω.denoncourtChainOrderIsoFin i v).val = v.1 i - 1 := rfl

@[simp, grind =] theorem denoncourtChainOrderIsoFin_symm_apply_val (ω : Perm (Fin n)) (i : Fin n)
    (k : Fin (ω.lehmerCode i)) :
    ((ω.denoncourtChainOrderIsoFin i).symm k).1 = ω.denoncourtVec i (k.val + 1) := rfl

/-- The Denoncourt base poset $M_\omega = \bigcup_{i \in \mathrm{Fin}\,n} C_i(\omega)$ as a
computable `Finset (Fin n → ℕ)`. Its coercion `↥(ω.denoncourtBasePoset)` inherits `PartialOrder`,
`Fintype`, and `DecidableEq`. -/
def denoncourtBasePoset (ω : Perm (Fin n)) : Finset (Fin n → ℕ) :=
  (Finset.univ : Finset (Fin n)).biUnion ω.denoncourtChain

theorem denoncourtBasePoset_def (ω : Perm (Fin n)) :
    ω.denoncourtBasePoset = (Finset.univ : Finset (Fin n)).biUnion ω.denoncourtChain := rfl

theorem mem_denoncourtBasePoset_iff_exists_chain {ω : Perm (Fin n)} {v : Fin n → ℕ} :
    v ∈ ω.denoncourtBasePoset ↔ ∃ i : Fin n, v ∈ ω.denoncourtChain i := by
  simp [denoncourtBasePoset_def]

@[simp, grind =] theorem mem_denoncourtBasePoset_iff {ω : Perm (Fin n)} {v : Fin n → ℕ} :
    v ∈ ω.denoncourtBasePoset ↔
      ∃ (i : Fin n) (x : ℕ), 1 ≤ x ∧ x ≤ ω.lehmerCode i ∧ v = ω.denoncourtVec i x := by
  simp [mem_denoncourtBasePoset_iff_exists_chain, mem_denoncourtChain_iff]

theorem denoncourtVec_mem_denoncourtBasePoset {ω : Perm (Fin n)} {i : Fin n} {x : ℕ}
    (hx1 : 1 ≤ x) (hx2 : x ≤ ω.lehmerCode i) : ω.denoncourtVec i x ∈ ω.denoncourtBasePoset :=
  mem_denoncourtBasePoset_iff.mpr ⟨i, x, hx1, hx2, rfl⟩

theorem denoncourtChain_subset_denoncourtBasePoset (ω : Perm (Fin n)) (i : Fin n) :
    ω.denoncourtChain i ⊆ ω.denoncourtBasePoset :=
  Finset.subset_biUnion_of_mem ω.denoncourtChain (Finset.mem_univ i)

/-- Every element of `ω.denoncourtBasePoset` belongs to `ω.lehmerCodeInterval`. -/
theorem denoncourtBasePoset_subset_lehmerCodeInterval (ω : Perm (Fin n)) :
    ω.denoncourtBasePoset ⊆ ω.lehmerCodeInterval := by
  rw [denoncourtBasePoset_def, Finset.biUnion_subset]
  exact fun i _ ↦ ω.denoncourtChain_subset_lehmerCodeInterval i

/-- The cardinality of `ω.denoncourtBasePoset` equals $\sum_i \mathbf{c}(\omega)(i)$. -/
theorem card_denoncourtBasePoset (ω : Perm (Fin n)) :
    ω.denoncourtBasePoset.card = ∑ i : Fin n, ω.lehmerCode i := by
  rw [denoncourtBasePoset_def,
    Finset.card_biUnion fun i _ j _ hij ↦ ω.disjoint_denoncourtChain hij]
  exact Finset.sum_congr rfl fun i _ ↦ ω.card_denoncourtChain i

/-- The cardinality of `ω.denoncourtBasePoset` equals `(Finset.univ.inversions ω).card`. -/
theorem card_denoncourtBasePoset_eq_card_inversions (ω : Perm (Fin n)) :
    ω.denoncourtBasePoset.card = (Finset.univ.inversions ω).card := by
  rw [card_denoncourtBasePoset, sum_lehmerCode_eq_card_inversions]

/-- The Denoncourt base poset of the identity permutation is empty. -/
@[simp, grind =] theorem denoncourtBasePoset_one (n : ℕ) :
    (1 : Perm (Fin n)).denoncourtBasePoset = ∅ := by ext v; simp

/-- `ω.denoncourtBasePoset` is empty if and only if `ω = 1`. -/
@[simp, grind =] theorem denoncourtBasePoset_eq_empty_iff (ω : Perm (Fin n)) :
    ω.denoncourtBasePoset = ∅ ↔ ω = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ denoncourtBasePoset_one n⟩
  have hinv : Finset.univ.inversions ω = ∅ := Finset.card_eq_zero.mp <| by
    rw [← card_denoncourtBasePoset_eq_card_inversions, h, Finset.card_empty]
  have hsub : Finset.univ.inversions ω ⊆ Finset.univ.inversions (1 : Perm (Fin n)) := by
    rw [hinv]; exact Finset.empty_subset _
  exact ((TauCeti.permCoxeterSystem n).leftWeakLE_one_iff).mp
    (inversions_subset_iff_leftWeakLE.mp hsub)

/-- Unique parameterization of elements in `ω.denoncourtBasePoset` as `ω.denoncourtVec i x`. -/
theorem existsUnique_denoncourt_params_of_mem {ω : Perm (Fin n)} {v : Fin n → ℕ}
    (hv : v ∈ ω.denoncourtBasePoset) :
    ∃! p : Fin n × ℕ, 1 ≤ p.2 ∧ p.2 ≤ ω.lehmerCode p.1 ∧ v = ω.denoncourtVec p.1 p.2 := by
  obtain ⟨i, x, hx1, hx2, rfl⟩ := mem_denoncourtBasePoset_iff.mp hv
  refine ⟨(i, x), ⟨hx1, hx2, rfl⟩, fun ⟨j, y⟩ ⟨hy1, _, heq⟩ ↦ ?_⟩
  obtain ⟨hij, hxy⟩ := (denoncourtVec_eq_iff hx1 hy1).mp heq
  exact Prod.ext hij.symm hxy.symm

/-- Every element of `ω.denoncourtBasePoset` belongs to a unique Denoncourt chain. -/
theorem existsUnique_denoncourtChain_of_mem {ω : Perm (Fin n)} {v : Fin n → ℕ}
    (hv : v ∈ ω.denoncourtBasePoset) : ∃! i : Fin n, v ∈ ω.denoncourtChain i := by
  obtain ⟨i, hi⟩ := mem_denoncourtBasePoset_iff_exists_chain.mp hv
  exact ⟨i, hi, fun j hj ↦ by_contra fun hji ↦
    Finset.disjoint_left.mp (ω.disjoint_denoncourtChain hji) hj hi⟩

end ChainsAndBasePoset

section JoinIrreducibles

/-- Every Denoncourt vector `ω.denoncourtVec i x` (`1 ≤ x ≤ ω.lehmerCode i`) is join-irreducible
(`SupIrred`) in `↥(ω.lehmerCodeInterval)`. -/
theorem supIrred_denoncourtVec {ω : Perm (Fin n)} {i : Fin n} {x : ℕ} (hx1 : 1 ≤ x)
    (hx2 : x ≤ ω.lehmerCode i) :
    SupIrred (⟨ω.denoncourtVec i x, denoncourtVec_mem_lehmerCodeInterval hx2⟩ :
      ↥(ω.lehmerCodeInterval)) := by
  rw [supIrred_iff_ne_bot_and_forall]
  refine ⟨fun hbot ↦ ?_, fun u w huw ↦ ?_⟩
  · have hi := congrFun (congrArg Subtype.val hbot) i
    simp only [val_bot_lehmerCodeInterval, Pi.zero_apply, denoncourtVec_apply_self] at hi; omega
  · have hi : max (u.1 i) (w.1 i) = x := by
      simpa only [val_sup_lehmerCodeInterval, Pi.sup_apply, denoncourtVec_apply_self] using
        congrFun (congrArg Subtype.val huw) i
    rcases le_total (u.1 i) (w.1 i) with hle | hle
    · rw [max_eq_right hle] at hi
      exact Or.inr (le_antisymm (huw ▸ le_sup_right)
        ((denoncourtVec_le_iff_of_mem w.2).mpr hi.symm.le))
    · rw [max_eq_left hle] at hi
      exact Or.inl (le_antisymm (huw ▸ le_sup_left)
        ((denoncourtVec_le_iff_of_mem u.2).mpr hi.symm.le))

/-- Denoncourt's join-irreducible characterization: an element
`v : ↥(ω.lehmerCodeInterval)` is join-irreducible (`SupIrred`) iff
`v.1 ∈ ω.denoncourtBasePoset`. -/
theorem supIrred_lehmerCodeInterval_iff {ω : Perm (Fin n)} (v : ↥(ω.lehmerCodeInterval)) :
    SupIrred v ↔ v.1 ∈ ω.denoncourtBasePoset := by
  constructor
  · intro hv
    have hne : v ≠ ⊥ := (supIrred_iff_ne_bot_and_forall.mp hv).1
    let g : Fin n → ↥(ω.lehmerCodeInterval) := fun i ↦
      ⟨ω.denoncourtVec i (v.1 i),
        denoncourtVec_mem_lehmerCodeInterval ((mem_lehmerCodeInterval_iff.mp v.2).1 i)⟩
    have hsup : v = Finset.univ.sup g := by
      refine le_antisymm (fun j ↦ ?_)
        (Finset.sup_le fun i _ ↦ (denoncourtVec_le_iff_of_mem v.2).mpr le_rfl)
      have hj : g j ≤ Finset.univ.sup g := Finset.le_sup (Finset.mem_univ j)
      simpa only [g, denoncourtVec_apply_self] using hj j
    have hle_img : v ≤ (Finset.univ.image g).sup id := by rw [Finset.sup_image]; exact hsup.le
    obtain ⟨u, hu, hvu⟩ := hv.le_finset_sup_iff.mp hle_img
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    have heq : v = g i := le_antisymm hvu ((denoncourtVec_le_iff_of_mem v.2).mpr le_rfl)
    have hvi : 1 ≤ v.1 i := by
      by_contra hlt; have h0 : v.1 i = 0 := by omega
      exact hne <| Subtype.ext <| by
        rw [congrArg Subtype.val heq, show (g i).1 = ω.denoncourtVec i (v.1 i) from rfl, h0,
          denoncourtVec_zero, val_bot_lehmerCodeInterval]
    exact mem_denoncourtBasePoset_iff.mpr
      ⟨i, v.1 i, hvi, (mem_lehmerCodeInterval_iff.mp v.2).1 i, congrArg Subtype.val heq⟩
  · intro hv
    obtain ⟨i, x, hx1, hx2, heq⟩ := mem_denoncourtBasePoset_iff.mp hv
    rw [show v = ⟨ω.denoncourtVec i x, denoncourtVec_mem_lehmerCodeInterval hx2⟩ from
      Subtype.ext heq]
    exact supIrred_denoncourtVec hx1 hx2

/-- Set-level equality identifying the underlying `Fin n → ℕ` values of join-irreducible elements
of `↥(ω.lehmerCodeInterval)` with `ω.denoncourtBasePoset`. -/
theorem set_val_supIrred_eq_denoncourtBasePoset (ω : Perm (Fin n)) :
    {v : Fin n → ℕ | ∃ hv : v ∈ ω.lehmerCodeInterval,
        SupIrred (⟨v, hv⟩ : ↥(ω.lehmerCodeInterval))} =
      (ω.denoncourtBasePoset : Set (Fin n → ℕ)) := by
  ext v; simp only [Set.mem_ofPred_eq, Finset.mem_coe]
  exact ⟨fun ⟨hv, hsup⟩ ↦ (supIrred_lehmerCodeInterval_iff ⟨v, hv⟩).mp hsup,
    fun hv ↦ ⟨denoncourtBasePoset_subset_lehmerCodeInterval ω hv,
      (supIrred_lehmerCodeInterval_iff _).mpr hv⟩⟩

/-- Canonical order isomorphism identifying `↥(ω.denoncourtBasePoset)` with the join-irreducible
subposet `{v : ↥(ω.lehmerCodeInterval) // SupIrred v}`. -/
def denoncourtBasePosetIsoSupIrred (ω : Perm (Fin n)) :
    ↥(ω.denoncourtBasePoset) ≃o {v : ↥(ω.lehmerCodeInterval) // SupIrred v} where
  toFun u := ⟨⟨u.1, denoncourtBasePoset_subset_lehmerCodeInterval ω u.2⟩,
    (supIrred_lehmerCodeInterval_iff _).mpr u.2⟩
  invFun v := ⟨v.1.1, (supIrred_lehmerCodeInterval_iff v.1).mp v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem denoncourtBasePosetIsoSupIrred_def (ω : Perm (Fin n)) :
    (ω.denoncourtBasePosetIsoSupIrred :
      ↥(ω.denoncourtBasePoset) → {v : ↥(ω.lehmerCodeInterval) // SupIrred v}) =
      fun u ↦ ⟨⟨u.1, denoncourtBasePoset_subset_lehmerCodeInterval ω u.2⟩,
        (supIrred_lehmerCodeInterval_iff _).mpr u.2⟩ := rfl

@[simp, grind =] theorem denoncourtBasePosetIsoSupIrred_apply_val (ω : Perm (Fin n))
    (u : ↥(ω.denoncourtBasePoset)) :
    ((ω.denoncourtBasePosetIsoSupIrred u).1 : Fin n → ℕ) = u.1 := rfl

@[simp, grind =] theorem denoncourtBasePosetIsoSupIrred_symm_apply_val (ω : Perm (Fin n))
    (v : {v : ↥(ω.lehmerCodeInterval) // SupIrred v}) :
    ((ω.denoncourtBasePosetIsoSupIrred.symm v) : Fin n → ℕ) = v.1.1 := rfl

/-- The cardinality (`Nat.card`) of `{v : ↥(ω.lehmerCodeInterval) // SupIrred v}` equals
`(Finset.univ.inversions ω).card`. -/
theorem natCard_supIrred_lehmerCodeInterval (ω : Perm (Fin n)) :
    Nat.card {v : ↥(ω.lehmerCodeInterval) // SupIrred v} = (Finset.univ.inversions ω).card := by
  rw [Nat.card_congr ω.denoncourtBasePosetIsoSupIrred.symm.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_coe, card_denoncourtBasePoset_eq_card_inversions]

/-- **Birkhoff representation over the Denoncourt base poset**: canonical order isomorphism
between `↥(ω.lehmerCodeInterval)` and `LowerSet ↥(ω.denoncourtBasePoset)`. -/
noncomputable def lehmerCodeIntervalIsoLowerSetBasePoset (ω : Perm (Fin n)) :
    ↥(ω.lehmerCodeInterval) ≃o LowerSet ↥(ω.denoncourtBasePoset) :=
  orderIsoLowerSetOfSupIrredOrderIso ω.denoncourtBasePosetIsoSupIrred.symm

theorem lehmerCodeIntervalIsoLowerSetBasePoset_def (ω : Perm (Fin n)) :
    ω.lehmerCodeIntervalIsoLowerSetBasePoset =
      orderIsoLowerSetOfSupIrredOrderIso ω.denoncourtBasePosetIsoSupIrred.symm := rfl

@[simp, grind =] theorem mem_lehmerCodeIntervalIsoLowerSetBasePoset_iff {ω : Perm (Fin n)}
    (v : ↥(ω.lehmerCodeInterval)) (u : ↥(ω.denoncourtBasePoset)) :
    u ∈ ω.lehmerCodeIntervalIsoLowerSetBasePoset v ↔ u.1 ≤ v.1 := by
  rw [lehmerCodeIntervalIsoLowerSetBasePoset_def, mem_orderIsoLowerSetOfSupIrredOrderIso_iff]; rfl

/-- Inverse order characterization for `lehmerCodeIntervalIsoLowerSetBasePoset`. -/
theorem lehmerCodeIntervalIsoLowerSetBasePoset_symm_le_iff {ω : Perm (Fin n)}
    (I : LowerSet ↥(ω.denoncourtBasePoset)) (v : ↥(ω.lehmerCodeInterval)) :
    ω.lehmerCodeIntervalIsoLowerSetBasePoset.symm I ≤ v ↔ ∀ u ∈ I, u.1 ≤ v.1 := by
  rw [OrderIso.symm_apply_le]
  exact ⟨fun h u hu ↦ (mem_lehmerCodeIntervalIsoLowerSetBasePoset_iff v u).mp (h hu),
    fun h u hu ↦ (mem_lehmerCodeIntervalIsoLowerSetBasePoset_iff v u).mpr (h u hu)⟩

end JoinIrreducibles

section ComparabilityAndPattern231

/-- Cross-chain comparability in `M_ω` can never increase the base index: for `i < j` and
`1 ≤ x`, `ω.denoncourtVec i x ≤ ω.denoncourtVec j y` is impossible. -/
theorem not_denoncourtVec_le_of_lt {ω : Perm (Fin n)} {i j : Fin n} (hij : i < j) {x y : ℕ}
    (hx : 1 ≤ x) : ¬ ω.denoncourtVec i x ≤ ω.denoncourtVec j y := fun hle ↦ by
  have hi : ω.denoncourtVec i x i ≤ ω.denoncourtVec j y i := hle i
  rw [denoncourtVec_apply_self, denoncourtVec_apply_lt y hij] at hi; omega

/-- Any comparability `ω.denoncourtVec i x ≤ ω.denoncourtVec j y` with `1 ≤ x` forces `j ≤ i`. -/
theorem le_index_of_denoncourtVec_le {ω : Perm (Fin n)} {i j : Fin n} {x y : ℕ} (hx : 1 ≤ x)
    (h : ω.denoncourtVec i x ≤ ω.denoncourtVec j y) : j ≤ i :=
  le_of_not_gt fun hij ↦ not_denoncourtVec_le_of_lt hij hx h

/-- Denoncourt's incomparability criterion: if `i < j` and `ω j < ω i`, then every element of
`ω.denoncourtChain i` is incomparable with every element of `ω.denoncourtChain j`. -/
theorem denoncourtChain_incomparable_of_lt_of_gt {ω : Perm (Fin n)} {i j : Fin n} (hij : i < j)
    (hinv : ω j < ω i) {u v : Fin n → ℕ} (hu : u ∈ ω.denoncourtChain i)
    (hv : v ∈ ω.denoncourtChain j) : ¬ u ≤ v ∧ ¬ v ≤ u := by
  obtain ⟨x, hx1, _, rfl⟩ := mem_denoncourtChain_iff.mp hu
  obtain ⟨y, hy1, _, rfl⟩ := mem_denoncourtChain_iff.mp hv
  refine ⟨not_denoncourtVec_le_of_lt hij hx1, fun hle ↦ ?_⟩
  have hj : ω.denoncourtVec j y j ≤ ω.denoncourtVec i x j := hle j
  rw [denoncourtVec_apply_self, denoncourtVec_apply_of_inv x hij hinv] at hj; omega

/-- Denoncourt's incomparability criterion (`Finset.univ.inversions` form): whenever
`(i, j) ∈ Finset.univ.inversions ω`, the chains `C_i(ω)` and `C_j(ω)` are incomparable. -/
theorem denoncourtChain_incomparable_of_mem_inversions {ω : Perm (Fin n)} {i j : Fin n}
    (hinv : (i, j) ∈ Finset.univ.inversions ω) {u v : Fin n → ℕ} (hu : u ∈ ω.denoncourtChain i)
    (hv : v ∈ ω.denoncourtChain j) : ¬ u ≤ v ∧ ¬ v ≤ u :=
  have h := Finset.mem_inversions.mp hinv
  denoncourtChain_incomparable_of_lt_of_gt h.2.2.1 h.2.2.2 hu hv

/-- If `i < j`, `1 ≤ y`, and `ω.denoncourtVec j y ≤ ω.denoncourtVec i x`, then `ω i < ω j`. -/
theorem lt_of_denoncourtVec_le {ω : Perm (Fin n)} {i j : Fin n} (hij : i < j) {x y : ℕ}
    (hy : 1 ≤ y) (h : ω.denoncourtVec j y ≤ ω.denoncourtVec i x) : ω i < ω j := by
  rcases (ω.injective.ne hij.ne).lt_or_gt with hlt | hgt
  · exact hlt
  · exfalso
    have hj : ω.denoncourtVec j y j ≤ ω.denoncourtVec i x j := h j
    rw [denoncourtVec_apply_self, denoncourtVec_apply_of_inv x hij hgt] at hj; omega

/-- Strict version: for `i < j` and `1 ≤ y`, `ω.denoncourtVec j y < ω.denoncourtVec i x` implies
`ω i < ω j`. -/
theorem denoncourtVec_gt_implies_lt {ω : Perm (Fin n)} {i j : Fin n} (hij : i < j) {x y : ℕ}
    (hy : 1 ≤ y) (h : ω.denoncourtVec j y < ω.denoncourtVec i x) : ω i < ω j :=
  lt_of_denoncourtVec_le hij hy h.le

/-- Denoncourt's comparability criterion (`≤` form): for `i < j`, `ω i < ω j`, and `1 ≤ y`,
`ω.denoncourtVec j y ≤ ω.denoncourtVec i x ↔ y + ω.intervalInvCount i j ≤ x`. -/
theorem denoncourtVec_le_iff_add_le {ω : Perm (Fin n)} {i j : Fin n} (hij : i < j)
    (hω : ω i < ω j) {x y : ℕ} (hy : 1 ≤ y) :
    ω.denoncourtVec j y ≤ ω.denoncourtVec i x ↔ y + ω.intervalInvCount i j ≤ x := by
  rw [Pi.le_def]
  constructor
  · intro hle
    have hj : ω.denoncourtVec j y j ≤ ω.denoncourtVec i x j := hle j
    rw [denoncourtVec_apply_self, denoncourtVec_apply_of_not_inv x hij hω] at hj; omega
  · intro hadd k
    rcases lt_trichotomy k j with hlt | rfl | hgt
    · rw [denoncourtVec_apply_lt y hlt]; exact Nat.zero_le _
    · rw [denoncourtVec_apply_self, denoncourtVec_apply_of_not_inv x hij hω]
      exact Nat.le_sub_of_add_le hadd
    · rcases (ω.injective.ne hgt.ne').lt_or_gt with hωk | hωk
      · rw [denoncourtVec_apply_of_inv y hgt hωk]; exact Nat.zero_le _
      · rw [denoncourtVec_apply_of_not_inv y hgt hωk,
          denoncourtVec_apply_of_not_inv x (lt_trans hij hgt) (lt_trans hω hωk)]
        have hsub := intervalInvCount_le_add (b := k) hω
        change y - ω.intervalInvCount j k ≤ x - ω.intervalInvCount i k; omega

/-- Denoncourt's comparability criterion (`<` form): for `i < j`, `ω i < ω j`, and `1 ≤ y`,
`ω.denoncourtVec j y < ω.denoncourtVec i x ↔ y + ω.intervalInvCount i j ≤ x`. -/
theorem denoncourtVec_lt_iff_add_le {ω : Perm (Fin n)} {i j : Fin n} (hij : i < j)
    (hω : ω i < ω j) {x y : ℕ} (hy : 1 ≤ y) :
    ω.denoncourtVec j y < ω.denoncourtVec i x ↔ y + ω.intervalInvCount i j ≤ x := by
  rw [← denoncourtVec_le_iff_add_le hij hω hy]
  refine ⟨fun h ↦ h.le, fun hle ↦ lt_of_le_of_ne hle fun heq ↦ ?_⟩
  have hadd := (denoncourtVec_le_iff_add_le hij hω hy).mp hle
  have hi := congrFun heq i
  rw [denoncourtVec_apply_lt y hij, denoncourtVec_apply_self] at hi; omega

/-- Denoncourt's comparability criterion (`ℤ` form): for `i < j`, `ω i < ω j`, and `1 ≤ y`,
`ω.denoncourtVec j y < ω.denoncourtVec i x ↔ (y : ℤ) ≤ (x : ℤ) - (ω.intervalInvCount i j : ℤ)`. -/
theorem denoncourtVec_lt_iff_int_le {ω : Perm (Fin n)} {i j : Fin n} (hij : i < j)
    (hω : ω i < ω j) {x y : ℕ} (hy : 1 ≤ y) :
    ω.denoncourtVec j y < ω.denoncourtVec i x ↔
      (y : ℤ) ≤ (x : ℤ) - (ω.intervalInvCount i j : ℤ) := by
  rw [denoncourtVec_lt_iff_add_le hij hω hy]; omega

/-- Existence of a comparability between `C_i(ω)` and `C_j(ω)` (`i < j`) is equivalent to
`ω i < ω j` and `0 < ω.tailInvCount i j`. -/
theorem exists_denoncourtVec_lt_iff_tailInvCount_pos {ω : Perm (Fin n)} {i j : Fin n}
    (hij : i < j) :
    (∃ x y : ℕ, 1 ≤ x ∧ x ≤ ω.lehmerCode i ∧ 1 ≤ y ∧ y ≤ ω.lehmerCode j ∧
        ω.denoncourtVec j y < ω.denoncourtVec i x) ↔
      ω i < ω j ∧ 0 < ω.tailInvCount i j := by
  constructor
  · rintro ⟨x, y, _, hx2, hy1, _, hlt⟩
    have hω : ω i < ω j := denoncourtVec_gt_implies_lt hij hy1 hlt
    have hadd := (denoncourtVec_lt_iff_add_le hij hω hy1).mp hlt
    have hdecomp := lehmerCode_eq_intervalInvCount_add_tailInvCount hij hω
    exact ⟨hω, by omega⟩
  · rintro ⟨hω, hpos⟩
    have hdecomp := lehmerCode_eq_intervalInvCount_add_tailInvCount hij hω
    have htail := tailInvCount_le_lehmerCode hω
    refine ⟨ω.lehmerCode i, 1, by omega, le_rfl, le_rfl, by omega, ?_⟩
    rw [denoncourtVec_lt_iff_add_le hij hω le_rfl]; omega

/-- Denoncourt's index-pair comparability criterion: for `i < j`, there exist elements
`m_{j,y}(ω) < m_{i,x}(ω)` in `C_j(ω)` and `C_i(ω)` iff `ω i < ω j` and `∃ l > j, ω l < ω i`. -/
theorem exists_denoncourtVec_lt_iff_exists_tailInv {ω : Perm (Fin n)} {i j : Fin n}
    (hij : i < j) :
    (∃ x y : ℕ, 1 ≤ x ∧ x ≤ ω.lehmerCode i ∧ 1 ≤ y ∧ y ≤ ω.lehmerCode j ∧
        ω.denoncourtVec j y < ω.denoncourtVec i x) ↔
      ω i < ω j ∧ ∃ l : Fin n, j < l ∧ ω l < ω i := by
  rw [exists_denoncourtVec_lt_iff_tailInvCount_pos hij, tailInvCount_pos_iff]

/-- Denoncourt's `231`-pattern characterization: the base poset `M_ω` has a cross-chain strict
comparability iff `ω` contains the pattern `231`. -/
theorem exists_cross_chain_lt_iff_containsPattern_perm231 (ω : Perm (Fin n)) :
    (∃ (i j : Fin n) (x y : ℕ), i < j ∧ 1 ≤ x ∧ x ≤ ω.lehmerCode i ∧ 1 ≤ y ∧
        y ≤ ω.lehmerCode j ∧ ω.denoncourtVec j y < ω.denoncourtVec i x) ↔
      ω.ContainsPattern PatternPerm.perm231 := by
  rw [containsPattern_perm231_iff]
  constructor
  · rintro ⟨i, j, x, y, hij, hx1, hx2, hy1, hy2, hlt⟩
    obtain ⟨hω, l, hjl, hli⟩ :=
      (exists_denoncourtVec_lt_iff_exists_tailInv hij).mp ⟨x, y, hx1, hx2, hy1, hy2, hlt⟩
    exact ⟨i, j, l, hij, hjl, hli, hω⟩
  · rintro ⟨i, j, l, hij, hjl, hli, hω⟩
    obtain ⟨x, y, hx1, hx2, hy1, hy2, hlt⟩ :=
      (exists_denoncourtVec_lt_iff_exists_tailInv hij).mpr ⟨hω, l, hjl, hli⟩
    exact ⟨i, j, x, y, hij, hx1, hx2, hy1, hy2, hlt⟩

/-- `ω` avoids the pattern `231` iff distinct Denoncourt chains `C_i(ω)` and `C_j(ω)` (`i ≠ j`)
are completely incomparable. -/
theorem avoidsPattern_perm231_iff_forall_chain_incomparable (ω : Perm (Fin n)) :
    ω.AvoidsPattern PatternPerm.perm231 ↔
      ∀ i j : Fin n, i ≠ j →
        ∀ u ∈ ω.denoncourtChain i, ∀ v ∈ ω.denoncourtChain j, ¬ u ≤ v := by
  rw [avoidsPattern_iff, ← exists_cross_chain_lt_iff_containsPattern_perm231]
  constructor
  · intro hnot i j hij u hu v hv hle
    obtain ⟨x, hx1, hx2, rfl⟩ := mem_denoncourtChain_iff.mp hu
    obtain ⟨y, hy1, hy2, rfl⟩ := mem_denoncourtChain_iff.mp hv
    have hji : j < i := lt_of_le_of_ne (le_index_of_denoncourtVec_le hx1 hle) hij.symm
    have hlt : ω.denoncourtVec i x < ω.denoncourtVec j y := lt_of_le_of_ne hle fun heq ↦
      hij ((denoncourtVec_eq_iff hx1 hy1).mp heq).1
    exact hnot ⟨j, i, y, x, hji, hy1, hy2, hx1, hx2, hlt⟩
  · rintro hinc ⟨i, j, x, y, hij, hx1, hx2, hy1, hy2, hlt⟩
    exact hinc j i hij.ne' (ω.denoncourtVec j y) (denoncourtVec_mem_denoncourtChain hy1 hy2)
      (ω.denoncourtVec i x) (denoncourtVec_mem_denoncourtChain hx1 hx2) hlt.le

end ComparabilityAndPattern231

section Witnesses

/-- Concrete `[Nontrivial]` witness on `Fin 3` (`231` = `finRotate 3`): base poset size is `2`. -/
theorem card_denoncourtBasePoset_finRotate_three :
    (finRotate 3).denoncourtBasePoset.card = 2 := by
  rw [card_denoncourtBasePoset, Fin.sum_univ_three, lehmerCode_finRotate_three.1,
    lehmerCode_finRotate_three.2.1, lehmerCode_finRotate_three.2.2]

/-- Concrete `[Nontrivial]` witness on `Fin 3` (`231` = `finRotate 3`): $m_{1,1} < m_{0,1}$. -/
theorem denoncourtVec_finRotate_three_lt :
    (finRotate 3).denoncourtVec 1 1 < (finRotate 3).denoncourtVec 0 1 := by
  rw [denoncourtVec_lt_iff_add_le (by decide : (0 : Fin 3) < 1) (by decide) le_rfl]; decide

/-- Concrete `[Nontrivial]` witness on `Fin 3` (`231` = `finRotate 3`): contains `231`. -/
theorem containsPattern_perm231_finRotate_three :
    (finRotate 3).ContainsPattern PatternPerm.perm231 := by
  rw [← exists_cross_chain_lt_iff_containsPattern_perm231]
  exact ⟨0, 1, 1, 1, by decide, le_rfl, lehmerCode_finRotate_three.1.ge, le_rfl,
    lehmerCode_finRotate_three.2.1.ge, denoncourtVec_finRotate_three_lt⟩

/-- Concrete `[Nontrivial]` witness on `Fin 3` (`312` = `(finRotate 3)⁻¹`): base poset size `2`. -/
theorem card_denoncourtBasePoset_finRotate_three_inv :
    ((finRotate 3)⁻¹).denoncourtBasePoset.card = 2 := by
  rw [card_denoncourtBasePoset, Fin.sum_univ_three]; decide

private lemma finRotate_three_inv_chain_empty :
    ((finRotate 3)⁻¹).denoncourtChain 1 = ∅ ∧ ((finRotate 3)⁻¹).denoncourtChain 2 = ∅ :=
  ⟨(denoncourtChain_eq_empty_iff _ 1).mpr (by decide),
   (denoncourtChain_eq_empty_iff _ 2).mpr (by decide)⟩

/-- Concrete `[Nontrivial]` witness on `Fin 3` (`312` = `(finRotate 3)⁻¹`): the base poset
consists of the single chain `denoncourtChain 0`. -/
theorem denoncourtBasePoset_finRotate_three_inv_eq_chain :
    ((finRotate 3)⁻¹).denoncourtBasePoset = ((finRotate 3)⁻¹).denoncourtChain 0 := by
  have ⟨hc1, hc2⟩ := finRotate_three_inv_chain_empty
  ext v; simp only [mem_denoncourtBasePoset_iff_exists_chain]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hv ↦ ⟨0, hv⟩⟩
  fin_cases i <;> simp_all [Fin.mk_one, Fin.reduceFinMk]

/-- Concrete `[Nontrivial]` negative witness on `Fin 3` (`312` = `(finRotate 3)⁻¹`): avoids `231`,
reflecting the absence of cross-chain comparabilities in its base poset. -/
theorem avoidsPattern_perm231_finRotate_three_inv :
    ((finRotate 3)⁻¹).AvoidsPattern PatternPerm.perm231 := by
  rw [avoidsPattern_perm231_iff_forall_chain_incomparable]
  have ⟨hc1, hc2⟩ := finRotate_three_inv_chain_empty
  intro i j hij u hu v hv; fin_cases i <;> fin_cases j <;> simp_all [Fin.mk_one, Fin.reduceFinMk]

end Witnesses

end Equiv.Perm
