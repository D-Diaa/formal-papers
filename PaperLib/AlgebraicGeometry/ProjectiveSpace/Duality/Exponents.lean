module

public import PaperLib.AlgebraicGeometry.Cohomology.SerreDualityProjective
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf

import Mathlib.Data.Int.Interval

/-!
# Laurent Exponents, Involutive Duality, and the Canonical Laurent Trace

This module develops the monomial exponent combinatorics and canonical residue trace underlying
Serre duality on projective space:
1. Nonnegative integer multi-indices `nonnegativeExponents κ m` of total degree `m`, bijections with
   multisets `Sym κ j`, and exact binomial/multichoose cardinalities.
2. The Laurent exponent involution `laurentDualExponent κ : (κ → ℤ) → (κ → ℤ)` (`α ↦ -α - 1`),
   restricting to `laurentDualExponentEquiv κ m` and `serreExponentEquiv`, the unique all-`(-1)`
   top residue exponent `topResidueExponent κ`, and negative-exponent cardinality formulas.
3. Evaluation at `topResidueExponent κ` (`negativeExponentsTopLinearEquiv`) and the choice-free
   canonical Laurent trace `laurentTraceLinearEquivOfEquiv`.

## Main declarations

* `TauCeti.SymmetricAlgebra.laurentDualExponent`,
  `TauCeti.SymmetricAlgebra.laurentDualExponentEquiv`,
  `TauCeti.SymmetricAlgebra.negativeExponentsEquivNonnegative`,
  `TauCeti.SymmetricAlgebra.serreExponentEquiv`.
* `TauCeti.SymmetricAlgebra.nonnegativeExponents`,
  `TauCeti.SymmetricAlgebra.nonnegativeExponentsCast`,
  `TauCeti.SymmetricAlgebra.zeroNonnegativeExponent`,
  `TauCeti.SymmetricAlgebra.nonnegativeExponentsEquivSym`,
  `TauCeti.SymmetricAlgebra.natCard_nonnegativeExponents_nat`,
  `TauCeti.SymmetricAlgebra.natCard_nonnegativeExponents_eq_choose`.
* `TauCeti.SymmetricAlgebra.negativeExponentsCast`,
  `TauCeti.SymmetricAlgebra.topResidueExponent`,
  `TauCeti.SymmetricAlgebra.negativeExponents_eq_empty_of_lt`,
  `TauCeti.SymmetricAlgebra.negativeExponents_neg_card_eq_singleton`,
  `TauCeti.SymmetricAlgebra.natCard_negativeExponents_sub_nat`,
  `TauCeti.SymmetricAlgebra.natCard_negativeExponents_choose_and_multichoose`.
* `TauCeti.SymmetricAlgebra.negativeExponentsTopLinearEquiv`,
  `TauCeti.SymmetricAlgebra.laurentTraceLinearEquivOfEquiv`.
-/

public section
noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.SymmetricAlgebra

/-! ### Part 1: Nonnegative Exponents, Laurent Involution, and Negative-Exponent Counting -/

section RawInvolution

/-- The Laurent exponent involution $\delta_\kappa : \mathbb{Z}^\kappa \to \mathbb{Z}^\kappa$
sending $\alpha \mapsto (i \mapsto -\alpha_i - 1)$. -/
def laurentDualExponent (κ : Type*) (α : κ → ℤ) : κ → ℤ := fun i ↦ -α i - 1

/-- Unfolding equation for `laurentDualExponent`. -/
theorem laurentDualExponent_def (κ : Type*) (α : κ → ℤ) :
    laurentDualExponent κ α = fun i ↦ -α i - 1 := by rfl

@[simp, grind =] theorem laurentDualExponent_apply {κ : Type*} (α : κ → ℤ) (i : κ) :
    laurentDualExponent κ α i = -α i - 1 := by rfl

/-- `laurentDualExponent κ` is a strict involution on $\mathbb{Z}^\kappa$. -/
@[simp, grind =] theorem laurentDualExponent_laurentDualExponent {κ : Type*} (α : κ → ℤ) :
    laurentDualExponent κ (laurentDualExponent κ α) = α := by ext i; simp [laurentDualExponent]

/-- Two multi-indices $\alpha, \beta \in \mathbb{Z}^\kappa$ satisfy $\alpha_i + \beta_i = -1$ for
all $i$ if and only if $\beta = \delta_\kappa(\alpha)$. -/
theorem add_eq_neg_one_iff_eq_laurentDualExponent {κ : Type*} (α β : κ → ℤ) :
    (∀ i, α i + β i = -1) ↔ β = laurentDualExponent κ α := by
  rw [funext_iff]; exact forall_congr' fun i ↦ by rw [laurentDualExponent_apply]; omega

end RawInvolution

section Exponents

variable {κ : Type*} [Fintype κ]

variable (κ) in
/-- The set $\mathcal{E}^+_\kappa(m)$ of nonnegative integer multi-indices of total degree $m$. -/
def nonnegativeExponents (m : ℤ) : Set (κ → ℤ) := {α | ∑ i, α i = m ∧ ∀ i, 0 ≤ α i}

variable (κ) in
/-- Unfolding equation for `nonnegativeExponents`. -/
theorem nonnegativeExponents_def (m : ℤ) :
    nonnegativeExponents κ m = {α | ∑ i, α i = m ∧ ∀ i, 0 ≤ α i} := by rfl

@[simp, grind =] theorem mem_nonnegativeExponents {m : ℤ} {α : κ → ℤ} :
    α ∈ nonnegativeExponents κ m ↔ ∑ i, α i = m ∧ ∀ i, 0 ≤ α i := Iff.rfl

/-- Reindexing equality of degree for `nonnegativeExponents κ`. -/
def nonnegativeExponentsCast {m m' : ℤ} (h : m = m') :
    nonnegativeExponents κ m ≃ nonnegativeExponents κ m' :=
  (Equiv.refl (κ → ℤ)).subtypeEquiv fun _ ↦ by simp [h]

@[simp, grind =] theorem coe_nonnegativeExponentsCast_apply {m m' : ℤ} (h : m = m')
    (α : nonnegativeExponents κ m) : (nonnegativeExponentsCast h α : κ → ℤ) = α.1 := by rfl

@[simp, grind =] theorem coe_nonnegativeExponentsCast_symm_apply {m m' : ℤ} (h : m = m')
    (α : nonnegativeExponents κ m') : ((nonnegativeExponentsCast h).symm α : κ → ℤ) = α.1 := by rfl

variable (κ) in
/-- `nonnegativeExponents κ m` is finite, since each entry lies in $[0, m]$. -/
instance instFiniteNonnegativeExponents (m : ℤ) : Finite (nonnegativeExponents κ m) := by
  refine Set.Finite.to_subtype ((Set.Finite.pi (t := fun _ : κ ↦ Set.Icc 0 m)
    fun _ ↦ Set.finite_Icc _ _).subset ?_)
  rintro α ⟨hsum, hnonneg⟩ i -; refine ⟨hnonneg i, ?_⟩
  classical
  have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i, α j := Finset.sum_nonneg fun j _ ↦ hnonneg j
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum; omega

/-- For $m < 0$, there are no nonnegative multi-indices of total sum $m$. -/
theorem isEmpty_nonnegativeExponents_of_neg {m : ℤ} (hm : m < 0) :
    IsEmpty (nonnegativeExponents κ m) :=
  ⟨fun α ↦ hm.not_ge ((Finset.sum_nonneg fun i _ ↦ α.2.2 i).trans_eq α.2.1)⟩

@[simp, grind =] theorem nonnegativeExponents_eq_empty_of_neg {m : ℤ} (hm : m < 0) :
    nonnegativeExponents κ m = ∅ := by
  ext α; exact ⟨fun hα ↦ (isEmpty_nonnegativeExponents_of_neg hm).false ⟨α, hα⟩, False.elim⟩

variable (κ) in
/-- The zero multi-index $0 \in \mathbb{Z}^\kappa$ as an element of `nonnegativeExponents κ 0`. -/
def zeroNonnegativeExponent : nonnegativeExponents κ 0 := ⟨0, by simp, fun _ ↦ le_rfl⟩

variable (κ) in
/-- Underlying function of `zeroNonnegativeExponent` is `0`. -/
theorem zeroNonnegativeExponent_def : (zeroNonnegativeExponent κ : κ → ℤ) = 0 := by rfl

@[simp, grind =] theorem coe_zeroNonnegativeExponent_apply (i : κ) :
    (zeroNonnegativeExponent κ : κ → ℤ) i = 0 := by rfl

variable (κ) in
/-- At degree $m = 0$, `nonnegativeExponents κ 0` has unique element `0`. -/
instance uniqueNonnegativeExponentsZero : Unique (nonnegativeExponents κ 0) where
  default := zeroNonnegativeExponent κ
  uniq α := by
    ext i; exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ α.2.2 j).mp α.2.1 i (Finset.mem_univ i)

variable (κ) in
@[simp, grind =] theorem nonnegativeExponents_zero_eq_singleton :
    nonnegativeExponents κ 0 = {0} := by
  ext α; refine ⟨fun hα ↦ ?_, fun h ↦ h.symm ▸ (zeroNonnegativeExponent κ).2⟩
  exact Set.mem_singleton_iff.mpr (congrArg Subtype.val
    (Subsingleton.elim (⟨α, hα⟩ : nonnegativeExponents κ 0) (zeroNonnegativeExponent κ)))

variable (κ) in
/-- Bijection between nonnegative integer multi-indices of degree $j \in \mathbb{N}$ and degree-$j$
multisets `Sym κ j`, sending a multiset to its multiplicity vector in $\mathbb{Z}^\kappa$. -/
def nonnegativeExponentsEquivSym (j : ℕ) : nonnegativeExponents κ (j : ℤ) ≃ Sym κ j where
  toFun α := (Sym.equivFinsuppDegree κ j).symm
    ⟨Finsupp.equivFunOnFinite.symm fun i ↦ (α.1 i).toNat, by
      rw [Finsupp.degree_eq_sum]; refine Nat.cast_injective (R := ℤ) ?_; rw [Nat.cast_sum]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans α.2.1
      rw [Finsupp.equivFunOnFinite_symm_apply_apply, Int.toNat_of_nonneg (α.2.2 i)]⟩
  invFun s := ⟨fun i ↦ ((Sym.equivFinsuppDegree κ j s).1 i : ℤ), by
    refine ⟨?_, fun _ ↦ Nat.cast_nonneg _⟩
    rw [← Nat.cast_sum, ← Finsupp.degree_eq_sum, (Sym.equivFinsuppDegree κ j s).2]⟩
  left_inv α := by
    ext i; simp only [Equiv.apply_symm_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
    exact Int.toNat_of_nonneg (α.2.2 i)
  right_inv s := by apply (Sym.equivFinsuppDegree κ j).injective; ext i; simp

@[simp, grind =] theorem coe_nonnegativeExponentsEquivSym_symm_apply (j : ℕ) (s : Sym κ j)
    (i : κ) : ((nonnegativeExponentsEquivSym κ j).symm s : κ → ℤ) i =
      ((Sym.equivFinsuppDegree κ j s).1 i : ℤ) := by rfl

@[simp] theorem equivFinsuppDegree_nonnegativeExponentsEquivSym_apply (j : ℕ)
    (α : nonnegativeExponents κ (j : ℤ)) (i : κ) :
    (((Sym.equivFinsuppDegree κ j (nonnegativeExponentsEquivSym κ j α)).1 i : ℕ) : ℤ) = α.1 i := by
  rw [← coe_nonnegativeExponentsEquivSym_symm_apply, Equiv.symm_apply_apply]

variable (κ) in
/-- For $j \in \mathbb{N}$, `Nat.card (nonnegativeExponents κ j) = (card κ).multichoose j`. -/
theorem natCard_nonnegativeExponents_nat (j : ℕ) :
    Nat.card (nonnegativeExponents κ (j : ℤ)) = (Fintype.card κ).multichoose j := by
  classical
  rw [Nat.card_congr (nonnegativeExponentsEquivSym κ j), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_multichoose]

/-- When $\lvert \kappa \rvert = n + 1$, `Nat.card (nonnegativeExponents κ j) = (j + n).choose n`.
-/
theorem natCard_nonnegativeExponents_eq_choose {n : ℕ} (hκ : Fintype.card κ = n + 1) (j : ℕ) :
    Nat.card (nonnegativeExponents κ (j : ℤ)) = (j + n).choose n := by
  rw [natCard_nonnegativeExponents_nat, hκ, Nat.multichoose_eq,
    show n + 1 + j - 1 = j + n by omega, Nat.choose_symm_add, add_comm]

/-- When $m < 0$, `Nat.card (nonnegativeExponents κ m) = 0`. -/
theorem natCard_nonnegativeExponents_of_neg {m : ℤ} (hm : m < 0) :
    Nat.card (nonnegativeExponents κ m) = 0 := by
  have := isEmpty_nonnegativeExponents_of_neg (κ := κ) hm
  exact Nat.card_eq_zero.mpr (.inl inferInstance)

/-- Sum of `laurentDualExponent κ α` over a finite index set $\kappa$. -/
theorem sum_laurentDualExponent (α : κ → ℤ) :
    ∑ i, laurentDualExponent κ α i = -(Fintype.card κ : ℤ) - ∑ i, α i := by
  simp_rw [laurentDualExponent_apply, sub_eq_add_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- `laurentDualExponent κ` maps `nonnegativeExponents κ m` into
`negativeExponents κ (-(Fintype.card κ : ℤ) - m)`. -/
theorem laurentDualExponent_mem_negativeExponents {m : ℤ} {α : κ → ℤ}
    (hα : α ∈ nonnegativeExponents κ m) :
    laurentDualExponent κ α ∈ negativeExponents κ (-(Fintype.card κ : ℤ) - m) := by
  rw [mem_negativeExponents]; refine ⟨by rw [sum_laurentDualExponent, hα.1], fun i ↦ ?_⟩
  have := hα.2 i; rw [laurentDualExponent_apply]; omega

/-- `laurentDualExponent κ` maps `negativeExponents κ l` into
`nonnegativeExponents κ (-(Fintype.card κ : ℤ) - l)`. -/
theorem laurentDualExponent_mem_nonnegativeExponents {l : ℤ} {β : κ → ℤ}
    (hβ : β ∈ negativeExponents κ l) :
    laurentDualExponent κ β ∈ nonnegativeExponents κ (-(Fintype.card κ : ℤ) - l) := by
  obtain ⟨hsum, hneg⟩ := mem_negativeExponents.mp hβ
  rw [mem_nonnegativeExponents]; refine ⟨by rw [sum_laurentDualExponent, hsum], fun i ↦ ?_⟩
  have := hneg i; rw [laurentDualExponent_apply]; omega

variable (κ) in
/-- The Laurent exponent duality bijection
$\delta_\kappa : \mathcal{E}^+_\kappa(m) \simeq \mathcal{E}^-_\kappa(-\lvert \kappa \rvert - m)$. -/
def laurentDualExponentEquiv (m : ℤ) :
    nonnegativeExponents κ m ≃ negativeExponents κ (-(Fintype.card κ : ℤ) - m) where
  toFun α := ⟨laurentDualExponent κ α.1, laurentDualExponent_mem_negativeExponents α.2⟩
  invFun β := ⟨laurentDualExponent κ β.1, by
    have hmem := laurentDualExponent_mem_nonnegativeExponents β.2
    rwa [show -(Fintype.card κ : ℤ) - (-(Fintype.card κ : ℤ) - m) = m by ring] at hmem⟩
  left_inv α := Subtype.ext (laurentDualExponent_laurentDualExponent α.1)
  right_inv β := Subtype.ext (laurentDualExponent_laurentDualExponent β.1)

@[simp, grind =] theorem coe_laurentDualExponentEquiv_apply (m : ℤ)
    (α : nonnegativeExponents κ m) :
    (laurentDualExponentEquiv κ m α : κ → ℤ) = laurentDualExponent κ α.1 := by rfl

@[simp, grind =] theorem coe_laurentDualExponentEquiv_symm_apply (m : ℤ)
    (β : negativeExponents κ (-(Fintype.card κ : ℤ) - m)) :
    ((laurentDualExponentEquiv κ m).symm β : κ → ℤ) = laurentDualExponent κ β.1 := by rfl

variable (κ) in
/-- Inverse-direction form of `laurentDualExponentEquiv` indexed directly by $\ell \in \mathbb{Z}$:
$\mathcal{E}^-_\kappa(\ell) \simeq \mathcal{E}^+_\kappa(-\lvert \kappa \rvert - \ell)$. -/
def negativeExponentsEquivNonnegative (l : ℤ) :
    negativeExponents κ l ≃ nonnegativeExponents κ (-(Fintype.card κ : ℤ) - l) where
  toFun β := ⟨laurentDualExponent κ β.1, laurentDualExponent_mem_nonnegativeExponents β.2⟩
  invFun α := ⟨laurentDualExponent κ α.1, by
    have hmem := laurentDualExponent_mem_negativeExponents α.2
    rwa [show -(Fintype.card κ : ℤ) - (-(Fintype.card κ : ℤ) - l) = l by ring] at hmem⟩
  left_inv β := Subtype.ext (laurentDualExponent_laurentDualExponent β.1)
  right_inv α := Subtype.ext (laurentDualExponent_laurentDualExponent α.1)

@[simp, grind =] theorem coe_negativeExponentsEquivNonnegative_apply (l : ℤ)
    (β : negativeExponents κ l) :
    (negativeExponentsEquivNonnegative κ l β : κ → ℤ) = laurentDualExponent κ β.1 := by rfl

@[simp, grind =] theorem coe_negativeExponentsEquivNonnegative_symm_apply (l : ℤ)
    (α : nonnegativeExponents κ (-(Fintype.card κ : ℤ) - l)) :
    ((negativeExponentsEquivNonnegative κ l).symm α : κ → ℤ) = laurentDualExponent κ α.1 := by rfl

/-- Reindexing equality of degree for `negativeExponents κ`. -/
def negativeExponentsCast {l l' : ℤ} (h : l = l') :
    negativeExponents κ l ≃ negativeExponents κ l' :=
  (Equiv.refl (κ → ℤ)).subtypeEquiv fun _ ↦ by simp [h]

@[simp, grind =] theorem coe_negativeExponentsCast_apply {l l' : ℤ} (h : l = l')
    (β : negativeExponents κ l) : (negativeExponentsCast h β : κ → ℤ) = β.1 := by rfl

@[simp, grind =] theorem coe_negativeExponentsCast_symm_apply {l l' : ℤ} (h : l = l')
    (β : negativeExponents κ l') : ((negativeExponentsCast h).symm β : κ → ℤ) = β.1 := by rfl

variable (κ) in
/-- The all-$(-1)$ top Laurent residue exponent $\mathbf{1}^-_\kappa = (-1, \dots, -1)$ in
`negativeExponents κ (-(Fintype.card κ : ℤ))`. -/
def topResidueExponent : negativeExponents κ (-(Fintype.card κ : ℤ)) :=
  ⟨fun _ ↦ -1, by rw [mem_negativeExponents]; exact ⟨by simp, fun _ ↦ by omega⟩⟩

variable (κ) in
/-- Underlying function of `topResidueExponent` is the constant `-1` tuple. -/
theorem topResidueExponent_def : (topResidueExponent κ : κ → ℤ) = fun _ ↦ -1 := by rfl

@[simp, grind =] theorem coe_topResidueExponent_apply (i : κ) :
    (topResidueExponent κ : κ → ℤ) i = -1 := by rfl

variable (κ) in
@[simp, grind =] theorem laurentDualExponent_zero :
    laurentDualExponent κ 0 = (topResidueExponent κ : κ → ℤ) := by
  ext i; simp [laurentDualExponent, topResidueExponent]

@[simp, grind =] theorem negativeExponents_eq_empty_of_lt {l : ℤ}
    (hl : -(Fintype.card κ : ℤ) < l) : negativeExponents κ l = ∅ := by
  ext β; exact ⟨fun hβ ↦ (isEmpty_negativeExponents_of_neg_card_lt hl).false ⟨β, hβ⟩, False.elim⟩

variable (κ) in
@[simp, grind =] theorem negativeExponents_neg_card_eq_singleton :
    negativeExponents κ (-(Fintype.card κ : ℤ)) = {(topResidueExponent κ : κ → ℤ)} := by
  let _ : Unique (negativeExponents κ (-(Fintype.card κ : ℤ))) := uniqueNegativeExponentsNegCard
  ext β; refine ⟨fun hβ ↦ ?_, fun h ↦ h.symm ▸ (topResidueExponent κ).2⟩
  exact Set.mem_singleton_iff.mpr (congrArg Subtype.val
    (Subsingleton.elim (⟨β, hβ⟩ : negativeExponents κ (-(Fintype.card κ : ℤ)))
      (topResidueExponent κ)))

variable (κ) in
/-- Equal cardinality of `nonnegativeExponents κ m` and
`negativeExponents κ (-(Fintype.card κ : ℤ) - m)` for all $m \in \mathbb{Z}$. -/
theorem natCard_nonnegativeExponents_eq_natCard_negativeExponents (m : ℤ) :
    Nat.card (nonnegativeExponents κ m) =
      Nat.card (negativeExponents κ (-(Fintype.card κ : ℤ) - m)) :=
  Nat.card_congr (laurentDualExponentEquiv κ m)

/-- For $\lvert \kappa \rvert = n + 1$ and $k \in \mathbb{N}$,
`negativeExponents κ (-(n : ℤ) - 1 - (k : ℤ))` has cardinality $\binom{k + n}{n}$. -/
theorem natCard_negativeExponents_sub_nat {n : ℕ} (hκ : Fintype.card κ = n + 1) (k : ℕ) :
    Nat.card (negativeExponents κ (-(n : ℤ) - 1 - (k : ℤ))) = (k + n).choose n := by
  have heq : -(n : ℤ) - 1 - (k : ℤ) = -(Fintype.card κ : ℤ) - (k : ℤ) := by rw [hκ]; push_cast; ring
  rw [heq, ← natCard_nonnegativeExponents_eq_natCard_negativeExponents,
    natCard_nonnegativeExponents_eq_choose hκ]

/-- General $\ell \le -n - 1$ binomial and multichoose formula for `negativeExponents κ l`:
for $\lvert \kappa \rvert = n + 1$ and any integer $\ell \le -n - 1$, if $k, r \in \mathbb{N}$
satisfy $(k : \mathbb{Z}) = -\ell - n - 1$ and $(r : \mathbb{Z}) = -\ell - 1$, then
`Nat.card (negativeExponents κ l) = r.choose n` and equals `(n + 1).multichoose k`. -/
theorem natCard_negativeExponents_choose_and_multichoose {n : ℕ}
    (hκ : Fintype.card κ = n + 1) {l : ℤ}
    {k r : ℕ} (hk : (k : ℤ) = -l - (n : ℤ) - 1) (hr : (r : ℤ) = -l - 1) :
    Nat.card (negativeExponents κ l) = r.choose n ∧
      Nat.card (negativeExponents κ l) = (n + 1).multichoose k := by
  have hl : l = -(n : ℤ) - 1 - (k : ℤ) := by omega
  have hrk : r = k + n := by omega
  rw [hl, hrk, natCard_negativeExponents_sub_nat hκ k]; refine ⟨rfl, ?_⟩
  rw [Nat.multichoose_eq, show n + 1 + k - 1 = k + n by omega, Nat.choose_symm_add, add_comm]

/-- When $\ell > -\lvert \kappa \rvert$, `Nat.card (negativeExponents κ l) = 0`. -/
theorem natCard_negativeExponents_of_lt {l : ℤ} (hl : -(Fintype.card κ : ℤ) < l) :
    Nat.card (negativeExponents κ l) = 0 := by
  have := isEmpty_negativeExponents_of_neg_card_lt hl
  exact Nat.card_eq_zero.mpr (.inl inferInstance)

/-- Laurent exponent bijection between $\mathcal{E}^+_\kappa(m)$ and
$\mathcal{E}^-_\kappa(-n - 1 - m)$ when $\lvert \kappa \rvert = n + 1$. -/
def serreExponentEquiv {n : ℕ} (hκ : Fintype.card κ = n + 1) (m : ℤ) :
    nonnegativeExponents κ m ≃ negativeExponents κ (-(n : ℤ) - 1 - m) :=
  (laurentDualExponentEquiv κ m).trans (negativeExponentsCast (by rw [hκ]; push_cast; ring))

@[simp, grind =] theorem coe_serreExponentEquiv_apply {n : ℕ} (hκ : Fintype.card κ = n + 1) (m : ℤ)
    (α : nonnegativeExponents κ m) :
    (serreExponentEquiv hκ m α : κ → ℤ) = laurentDualExponent κ α.1 := by rfl

@[simp, grind =] theorem coe_serreExponentEquiv_symm_apply {n : ℕ} (hκ : Fintype.card κ = n + 1)
    (m : ℤ) (β : negativeExponents κ (-(n : ℤ) - 1 - m)) :
    ((serreExponentEquiv hκ m).symm β : κ → ℤ) = laurentDualExponent κ β.1 := by rfl

end Exponents

/-! ### Part 2: Finite Free Residue Evaluation and Canonical Laurent Trace -/

universe u

section ResidueTrace

variable {R : Type*} [CommRing R]

variable (R) in
/-- Evaluation of a finitely supported function on `negativeExponents κ (-(Fintype.card κ : ℤ))`
at the unique top residue exponent `topResidueExponent κ`, as an $R$-linear equivalence onto $R$. -/
def negativeExponentsTopLinearEquiv (κ : Type*) [Fintype κ] :
    (negativeExponents κ (-(Fintype.card κ : ℤ)) →₀ R) ≃ₗ[R] R where
  toFun f := f (topResidueExponent κ)
  invFun r := Finsupp.single (topResidueExponent κ) r
  left_inv f := Finsupp.ext fun x ↦ by
    let _ : Unique (negativeExponents κ (-(Fintype.card κ : ℤ))) := uniqueNegativeExponentsNegCard
    rw [Subsingleton.elim x (topResidueExponent κ), Finsupp.single_eq_same]
  right_inv _ := Finsupp.single_eq_same
  map_add' f g := Finsupp.add_apply f g (topResidueExponent κ)
  map_smul' c f := Finsupp.smul_apply c f (topResidueExponent κ)

@[simp, grind =] theorem negativeExponentsTopLinearEquiv_apply (κ : Type*) [Fintype κ]
    (f : negativeExponents κ (-(Fintype.card κ : ℤ)) →₀ R) :
    negativeExponentsTopLinearEquiv R κ f = f (topResidueExponent κ) := by rfl

@[simp, grind =] theorem negativeExponentsTopLinearEquiv_symm_apply (κ : Type*) [Fintype κ]
    (r : R) : (negativeExponentsTopLinearEquiv R κ).symm r =
      Finsupp.single (topResidueExponent κ) r := by rfl

private def finsuppSingleUniqueLinearEquiv {ι : Type*} (x₀ : ι) (huniq : ∀ x : ι, x = x₀) :
    (ι →₀ R) ≃ₗ[R] R where
  toFun f := f x₀
  invFun r := Finsupp.single x₀ r
  left_inv f := Finsupp.ext fun x ↦ by rw [huniq x, Finsupp.single_eq_same]
  right_inv _ := Finsupp.single_eq_same
  map_add' f g := Finsupp.add_apply f g x₀
  map_smul' c f := Finsupp.smul_apply c f x₀

end ResidueTrace

section TraceOfEquiv

variable {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M] {κ : Type*} [Fintype κ]
local notation "𝒜" => homogeneousSubmodule R M

/-- Choice-free canonical Laurent trace isomorphism
$\mathrm{tr}_\tau : H^n(\mathrm{Proj}(\mathrm{Sym}_R(M)), \mathcal{O}(-n - 1)) \xrightarrow{\sim} R$
associated to any top-cohomology coordinate isomorphism $\tau$ where $\lvert \kappa \rvert = n + 1$.
-/
def laurentTraceLinearEquivOfEquiv {n : ℕ} (hκ : Fintype.card κ = n + 1)
    (τ : Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1)) n ≃ₗ[R]
      (negativeExponents κ (-(n : ℤ) - 1) →₀ R)) :
    Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1)) n ≃ₗ[R] R :=
  let hl : -(n : ℤ) - 1 = -(Fintype.card κ : ℤ) := by rw [hκ]; push_cast; ring
  let _ : Unique (negativeExponents κ (-(Fintype.card κ : ℤ))) := uniqueNegativeExponentsNegCard
  let e := negativeExponentsCast (κ := κ) hl
  τ.trans (finsuppSingleUniqueLinearEquiv (e.symm (topResidueExponent κ)) fun β ↦
    e.injective (by rw [e.apply_symm_apply]; exact Subsingleton.elim _ _))

@[simp, grind =] theorem laurentTraceLinearEquivOfEquiv_apply {n : ℕ} (hκ : Fintype.card κ = n + 1)
    (τ : Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1)) n ≃ₗ[R]
      (negativeExponents κ (-(n : ℤ) - 1) →₀ R))
    (η : Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1)) n) :
    laurentTraceLinearEquivOfEquiv hκ τ η =
      τ η ((negativeExponentsCast (by rw [hκ]; push_cast; ring)).symm (topResidueExponent κ)) := by
  rw [laurentTraceLinearEquivOfEquiv, LinearEquiv.trans_apply]
  rfl

@[simp, grind =] theorem laurentTraceLinearEquivOfEquiv_symm_apply {n : ℕ}
    (hκ : Fintype.card κ = n + 1)
    (τ : Cohomology (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1)) n ≃ₗ[R]
      (negativeExponents κ (-(n : ℤ) - 1) →₀ R)) (r : R) :
    (laurentTraceLinearEquivOfEquiv hκ τ).symm r =
      τ.symm (Finsupp.single
        ((negativeExponentsCast (by rw [hκ]; push_cast; ring)).symm (topResidueExponent κ)) r) := by
  rw [laurentTraceLinearEquivOfEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply]
  congr 1

end TraceOfEquiv

end TauCeti.SymmetricAlgebra

end
end
