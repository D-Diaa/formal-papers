module

public import PaperLib.AlgebraicGeometry.WeightedProjectiveLine.StringGroup.Basic

import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Geigle–Lenzing String Groups: Canonical Normal Form, Effective Order, and Canonical Interval

Canonical normal-form theory, effective cone partial order, and canonical interval structure on
`StringGroup p` for positive weight sequences `p : Fin t → ℕ`:

1. **Canonical normal form**: Euclidean normal-form bijection
   `normalFormEquiv : StringGroup p ≃ NormalForm p`, unique arm and canonical coefficients
   `coeffGen` and `coeffCanonical`, decidable equality `decidableEqOfPos`, and nontriviality of the
   canonical element (`canonical_ne_zero`).
2. **Effective cone and translation-invariant order**: `effectiveSubmonoid`, `Preorder` and
   `IsOrderedAddMonoid` instances, normal-form characterization
   `mem_effectiveSubmonoid_iff : y ∈ effectiveSubmonoid p ↔ 0 ≤ coeffCanonical hp y`, antisymmetry
   `le_antisymm_of_pos`, and strict monotonicity of weighted degree (`degree_lt_degree_of_lt`).
3. **Canonical interval**: complete classification `zero_le_and_le_canonical_iff` of
   $[0, \vec{c}] \subseteq \mathbb{L}(\mathbf{p})$, vertex index type `CanonicalIndex` with
   `Fintype` instance of cardinality $2 + \sum_i (p_i - 1)$ (`card_canonicalIndex`), and explicit
   bijection `canonicalIndexEquiv`.

## Main declarations

* `AlgebraicGeometry.StringGroup.NormalForm`, `AlgebraicGeometry.StringGroup.ofNormalForm`,
  `AlgebraicGeometry.StringGroup.normalFormEquiv`, `AlgebraicGeometry.StringGroup.coeffGen`,
  `AlgebraicGeometry.StringGroup.coeffCanonical`, `AlgebraicGeometry.StringGroup.decidableEqOfPos`,
  `AlgebraicGeometry.StringGroup.canonical_ne_zero`
* `AlgebraicGeometry.StringGroup.effectiveSubmonoid`,
  `AlgebraicGeometry.StringGroup.instPreorder`,
  `AlgebraicGeometry.StringGroup.instIsOrderedAddMonoid`,
  `AlgebraicGeometry.StringGroup.mem_effectiveSubmonoid_iff`,
  `AlgebraicGeometry.StringGroup.neg_canonical_notMem_effectiveSubmonoid`,
  `AlgebraicGeometry.StringGroup.le_antisymm_of_pos`,
  `AlgebraicGeometry.StringGroup.degree_lt_degree_of_lt`
* `AlgebraicGeometry.StringGroup.zero_le_and_le_canonical_iff`,
  `AlgebraicGeometry.StringGroup.CanonicalIndex`,
  `AlgebraicGeometry.StringGroup.CanonicalIndex.optionSigmaEquiv`,
  `AlgebraicGeometry.StringGroup.instFintypeCanonicalIndex`,
  `AlgebraicGeometry.StringGroup.card_canonicalIndex`,
  `AlgebraicGeometry.StringGroup.CanonicalIndex.toStringGroup`,
  `AlgebraicGeometry.StringGroup.canonicalIndexEquiv`
-/

public section

namespace AlgebraicGeometry

namespace StringGroup

/-! ### 1. Canonical normal form -/

section NormalForm

/-- The canonical normal-form parameter space `(∀ i : Fin t, Fin (p i)) × ℤ` for elements
$\sum_i r_i \vec{x}_i + l \vec{c} \in \mathbb{L}(\mathbf{p})$ with $0 \le r_i < p_i$. -/
abbrev NormalForm {t : ℕ} (p : Fin t → ℕ) : Type := (∀ i : Fin t, Fin (p i)) × ℤ

/-- Reconstructs an element of `StringGroup p` from its canonical normal-form parameters. -/
def ofNormalForm {t : ℕ} (p : Fin t → ℕ) (nf : NormalForm p) : StringGroup p :=
  ∑ i : Fin t, (nf.1 i : ℕ) • gen p i + nf.2 • canonical p

/-- Definitional unfolding of `StringGroup.ofNormalForm`. -/
theorem ofNormalForm_def {t : ℕ} (p : Fin t → ℕ) (nf : NormalForm p) :
    ofNormalForm p nf = ∑ i : Fin t, (nf.1 i : ℕ) • gen p i + nf.2 • canonical p := by rfl

private def rawToNormalForm {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i)
    (x : (Fin t → ℤ) × ℤ) : NormalForm p := (fun i ↦ ⟨(x.1 i % (p i : ℤ)).toNat, by
      have hpos : (0 : ℤ) < (p i : ℤ) := by exact_mod_cast hp i
      have hnn := Int.emod_nonneg (x.1 i) hpos.ne'
      have hlt := Int.emod_lt_of_pos (x.1 i) hpos
      omega⟩,
    x.2 + ∑ i : Fin t, x.1 i / (p i : ℤ))

private lemma rawToNormalForm_eq_of_sub_mem {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i)
    {x y : (Fin t → ℤ) × ℤ} (h : x - y ∈ stringRelSubgroup p) :
    rawToNormalForm hp x = rawToNormalForm hp y := by
  obtain ⟨k, hk1, hk2⟩ := mem_stringRelSubgroup_iff.mp h
  have hx1 : ∀ i, x.1 i = y.1 i + k i * (p i : ℤ) := fun i ↦ by
    have hi := hk1 i; simp only [Prod.fst_sub, Pi.sub_apply] at hi; linarith
  have hx2 : x.2 = y.2 - ∑ i : Fin t, k i := by simp only [Prod.snd_sub] at hk2; linarith
  ext i
  · dsimp [rawToNormalForm]; rw [hx1 i, Int.add_mul_emod_self_right]
  · dsimp [rawToNormalForm]
    have hdiv : ∀ j : Fin t, x.1 j / (p j : ℤ) = y.1 j / (p j : ℤ) + k j := fun j ↦
      hx1 j ▸ Int.add_mul_ediv_right _ _ (Nat.cast_ne_zero.mpr (hp j).ne')
    simp_rw [hdiv, Finset.sum_add_distrib, hx2]; ring

private def toNormalForm {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    StringGroup p → NormalForm p :=
  Quotient.lift (rawToNormalForm hp) fun _ _ hxy ↦
    rawToNormalForm_eq_of_sub_mem hp (mk_eq_mk_iff.mp (by rw [mk_def]; exact Quotient.sound hxy))

private lemma toNormalForm_mk {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i)
    (a : Fin t → ℤ) (l : ℤ) : toNormalForm hp (mk p (a, l)) = rawToNormalForm hp (a, l) := by
  rw [toNormalForm, mk_def]; rfl

/-- Explicit canonical normal-form bijection `StringGroup p ≃ NormalForm p` for positive weights
`0 < p i`, sending `mk p (a, l)` to `(fun i ↦ a i mod p i, l + ∑ i, a i / p i)`. -/
def normalFormEquiv {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) : StringGroup p ≃ NormalForm p where
  toFun := toNormalForm hp
  invFun := ofNormalForm p
  left_inv y := by
    obtain ⟨⟨a, l⟩, rfl⟩ := mk_surjective p y
    rw [toNormalForm_mk, ofNormalForm_def, mk_eq_sum_gen_add_canonical]; dsimp [rawToNormalForm]
    have hrem : ∀ i : Fin t, (((a i % (p i : ℤ)).toNat : ℕ) : ℤ) = a i % (p i : ℤ) := fun i ↦
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_ne_zero.mpr (hp i).ne'))
    have hterm : ∀ i : Fin t, a i • gen p i =
        (a i % (p i : ℤ)).toNat • gen p i + (a i / (p i : ℤ)) • canonical p := fun i ↦ by
      conv_lhs => rw [← Int.ediv_mul_add_emod (a i) (p i : ℤ)]
      rw [add_zsmul, mul_zsmul, zsmul_gen, ← hrem i, natCast_zsmul]; abel
    simp_rw [hterm]; rw [Finset.sum_add_distrib, ← Finset.sum_smul, add_zsmul]; abel
  right_inv := fun ⟨r, l⟩ ↦ by
    have hmk : ofNormalForm p (r, l) = mk p (fun i ↦ (r i : ℤ), l) := by
      rw [ofNormalForm_def, mk_eq_sum_gen_add_canonical]; simp [natCast_zsmul]
    rw [hmk]; change toNormalForm hp (mk p (fun i ↦ (r i : ℤ), l)) = (r, l)
    rw [toNormalForm_mk]
    ext i
    · dsimp [rawToNormalForm]
      rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast (r i).isLt), Int.toNat_natCast]
    · dsimp [rawToNormalForm]
      have hdiv : ∀ j : Fin t, ((r j : ℕ) : ℤ) / (p j : ℤ) = 0 := fun j ↦
        Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast (r j).isLt)
      simp [hdiv]

/-- Inverse evaluation of `normalFormEquiv hp` as `ofNormalForm p`. -/
@[simp, grind =] theorem normalFormEquiv_symm_apply {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i)
    (nf : NormalForm p) : (normalFormEquiv hp).symm nf = ofNormalForm p nf := by rfl

/-- Left inverse identity `ofNormalForm p (normalFormEquiv hp y) = y`. -/
@[simp, grind =] theorem ofNormalForm_normalFormEquiv {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i)
    (y : StringGroup p) : ofNormalForm p (normalFormEquiv hp y) = y :=
  (normalFormEquiv hp).symm_apply_apply y

/-- Right inverse identity `normalFormEquiv hp (ofNormalForm p nf) = nf`. -/
@[simp, grind =] theorem normalFormEquiv_ofNormalForm {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i)
    (nf : NormalForm p) : normalFormEquiv hp (ofNormalForm p nf) = nf :=
  (normalFormEquiv hp).apply_symm_apply nf

/-- The $i$-th arm coefficient $r_i \in \{0, \dots, p_i - 1\}$ in the canonical normal form of
`y : StringGroup p`. -/
def coeffGen {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) (y : StringGroup p) (i : Fin t) : ℕ :=
  ((normalFormEquiv hp y).1 i : ℕ)

/-- Definitional unfolding of `StringGroup.coeffGen`. -/
theorem coeffGen_def {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) (y : StringGroup p)
    (i : Fin t) : coeffGen hp y i = ((normalFormEquiv hp y).1 i : ℕ) := by rfl

/-- The canonical coefficient $l \in \mathbb{Z}$ of $\vec{c}$ in the canonical normal form of
`y : StringGroup p`. -/
def coeffCanonical {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) (y : StringGroup p) : ℤ :=
  (normalFormEquiv hp y).2

/-- Definitional unfolding of `StringGroup.coeffCanonical`. -/
theorem coeffCanonical_def {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) (y : StringGroup p) :
    coeffCanonical hp y = (normalFormEquiv hp y).2 := by rfl

/-- Strict upper bound `coeffGen hp y i < p i`. -/
theorem coeffGen_lt {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) (y : StringGroup p)
    (i : Fin t) : coeffGen hp y i < p i := ((normalFormEquiv hp y).1 i).isLt

/-- Canonical normal-form decomposition $y = \sum_i r_i(y) \vec{x}_i + l(y) \vec{c}$. -/
theorem eq_sum_coeffGen_add_coeffCanonical {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i)
    (y : StringGroup p) :
    y = ∑ i : Fin t, coeffGen hp y i • gen p i + coeffCanonical hp y • canonical p := by
  conv_lhs => rw [← ofNormalForm_normalFormEquiv hp y]
  rw [ofNormalForm_def]; rfl

/-- Arm coefficient of a quotient representative `mk p (a, l)`. -/
theorem coeffGen_mk {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) (a : Fin t → ℤ) (l : ℤ)
    (i : Fin t) : coeffGen hp (mk p (a, l)) i = (a i % (p i : ℤ)).toNat := by
  rw [coeffGen_def]
  change ((toNormalForm hp (mk p (a, l))).1 i : ℕ) = _
  rw [toNormalForm_mk]; rfl

/-- Canonical coefficient of a quotient representative `mk p (a, l)`. -/
theorem coeffCanonical_mk {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) (a : Fin t → ℤ) (l : ℤ) :
    coeffCanonical hp (mk p (a, l)) = l + ∑ i : Fin t, a i / (p i : ℤ) := by
  rw [coeffCanonical_def]
  change (toNormalForm hp (mk p (a, l))).2 = _
  rw [toNormalForm_mk]; rfl

/-- Uniqueness of arm coefficients in canonical normal form. -/
theorem coeffGen_eq_of_sum_eq {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) {y : StringGroup p}
    {r : Fin t → ℕ} {l : ℤ} (hr : ∀ i, r i < p i)
    (hy : y = ∑ i : Fin t, r i • gen p i + l • canonical p) : coeffGen hp y = r := by
  have hy' : y = ofNormalForm p (fun i ↦ ⟨r i, hr i⟩, l) := hy
  funext i; rw [hy', coeffGen_def, normalFormEquiv_ofNormalForm]

/-- Uniqueness of the canonical coefficient in canonical normal form. -/
theorem coeffCanonical_eq_of_sum_eq {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i)
    {y : StringGroup p} {r : Fin t → ℕ} {l : ℤ} (hr : ∀ i, r i < p i)
    (hy : y = ∑ i : Fin t, r i • gen p i + l • canonical p) : coeffCanonical hp y = l := by
  have hy' : y = ofNormalForm p (fun i ↦ ⟨r i, hr i⟩, l) := hy
  rw [hy', coeffCanonical_def, normalFormEquiv_ofNormalForm]

/-- Two elements of `StringGroup p` are equal iff their canonical normal-form coefficients agree. -/
theorem ext_iff_coeff {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) {y z : StringGroup p} :
    y = z ↔ coeffGen hp y = coeffGen hp z ∧ coeffCanonical hp y = coeffCanonical hp z :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨hr, hl⟩ ↦ by
    rw [eq_sum_coeffGen_add_coeffCanonical hp y, eq_sum_coeffGen_add_coeffCanonical hp z, hr, hl]⟩

/-- Decidable equality on `StringGroup p` for positive weights `0 < p i`. -/
def decidableEqOfPos {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) : DecidableEq (StringGroup p) :=
  (normalFormEquiv hp).decidableEq

/-- Every arm coefficient of `0` is `0`. -/
@[simp, grind =] theorem coeffGen_zero {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) (i : Fin t) :
    coeffGen hp 0 i = 0 :=
  congrFun (coeffGen_eq_of_sum_eq hp (r := 0) (l := 0) (fun j ↦ hp j) (by simp)) i

/-- The canonical coefficient of `0` is `0`. -/
@[simp, grind =] theorem coeffCanonical_zero {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    coeffCanonical hp 0 = 0 :=
  coeffCanonical_eq_of_sum_eq hp (r := 0) (l := 0) (fun j ↦ hp j) (by simp)

/-- Every arm coefficient of `canonical p` is `0`. -/
@[simp, grind =] theorem coeffGen_canonical {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i)
    (i : Fin t) : coeffGen hp (canonical p) i = 0 :=
  congrFun (coeffGen_eq_of_sum_eq hp (r := 0) (l := 1) (fun j ↦ hp j) (by simp)) i

/-- The canonical coefficient of `canonical p` is `1`. -/
@[simp, grind =] theorem coeffCanonical_canonical {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    coeffCanonical hp (canonical p) = 1 :=
  coeffCanonical_eq_of_sum_eq hp (r := 0) (l := 1) (fun j ↦ hp j) (by simp)

/-- Every arm coefficient of `m • canonical p` is `0` (for `m : ℤ`). -/
@[simp, grind =] theorem coeffGen_zsmul_canonical {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i)
    (m : ℤ) (i : Fin t) : coeffGen hp (m • canonical p) i = 0 :=
  congrFun (coeffGen_eq_of_sum_eq hp (r := 0) (l := m) (fun j ↦ hp j) (by simp)) i

/-- The canonical coefficient of `m • canonical p` is `m` (for `m : ℤ`). -/
@[simp, grind =] theorem coeffCanonical_zsmul_canonical {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 0 < p i) (m : ℤ) : coeffCanonical hp (m • canonical p) = m :=
  coeffCanonical_eq_of_sum_eq hp (r := 0) (l := m) (fun j ↦ hp j) (by simp)

/-- Every arm coefficient of `m • canonical p` is `0` (for `m : ℕ`). -/
@[simp, grind =] theorem coeffGen_nsmul_canonical {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i)
    (m : ℕ) (i : Fin t) : coeffGen hp (m • canonical p) i = 0 := by
  rw [← natCast_zsmul, coeffGen_zsmul_canonical]

/-- The canonical coefficient of `m • canonical p` is `m` (for `m : ℕ`). -/
@[simp, grind =] theorem coeffCanonical_nsmul_canonical {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 0 < p i) (m : ℕ) : coeffCanonical hp (m • canonical p) = m := by
  rw [← natCast_zsmul, coeffCanonical_zsmul_canonical]

private lemma add_zsmul_canonical_eq_sum {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i)
    (y : StringGroup p) (m : ℤ) : y + m • canonical p =
      ∑ j : Fin t, coeffGen hp y j • gen p j + (coeffCanonical hp y + m) • canonical p := by
  conv_lhs => rw [eq_sum_coeffGen_add_coeffCanonical hp y]
  rw [add_zsmul]; abel

/-- Shifting `y` by `m • canonical p` leaves every arm coefficient unchanged. -/
@[simp, grind =] theorem coeffGen_add_zsmul_canonical {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i)
    (y : StringGroup p) (m : ℤ) (i : Fin t) :
    coeffGen hp (y + m • canonical p) i = coeffGen hp y i :=
  congrFun (coeffGen_eq_of_sum_eq hp (coeffGen_lt hp y) (add_zsmul_canonical_eq_sum hp y m)) i

/-- Shifting `y` by `m • canonical p` shifts `coeffCanonical` by `+ m`. -/
@[simp, grind =] theorem coeffCanonical_add_zsmul_canonical {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 0 < p i) (y : StringGroup p) (m : ℤ) :
    coeffCanonical hp (y + m • canonical p) = coeffCanonical hp y + m :=
  coeffCanonical_eq_of_sum_eq hp (coeffGen_lt hp y) (add_zsmul_canonical_eq_sum hp y m)

private lemma nsmul_gen_eq_ite_sum {t : ℕ} (p : Fin t → ℕ) (i : Fin t) (s : ℕ) :
    s • gen p i = ∑ k : Fin t, (if k = i then s else 0) • gen p k + (0 : ℤ) • canonical p := by
  rw [zero_zsmul, add_zero, Fintype.sum_eq_single i fun k hki ↦ by simp [hki]]; simp

/-- Arm coefficients of `s • gen p i` for `s < p i`. -/
theorem coeffGen_nsmul_gen_of_lt {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) {i : Fin t}
    {s : ℕ} (hs : s < p i) (j : Fin t) : coeffGen hp (s • gen p i) j = if j = i then s else 0 :=
  congrFun (coeffGen_eq_of_sum_eq hp
    (fun k ↦ by split_ifs with hki; exacts [hki ▸ hs, hp k]) (nsmul_gen_eq_ite_sum p i s)) j

/-- The canonical coefficient of `s • gen p i` is `0` for `s < p i`. -/
theorem coeffCanonical_nsmul_gen_of_lt {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) {i : Fin t}
    {s : ℕ} (hs : s < p i) : coeffCanonical hp (s • gen p i) = 0 := coeffCanonical_eq_of_sum_eq hp
    (fun k ↦ by split_ifs with hki; exacts [hki ▸ hs, hp k]) (nsmul_gen_eq_ite_sum p i s)

/-- When `p i = 1`, the generator `gen p i` equals `canonical p`. -/
@[simp, grind =] theorem gen_eq_canonical_of_weight_eq_one {t : ℕ} {p : Fin t → ℕ} {i : Fin t}
    (hi : p i = 1) : gen p i = canonical p := by simpa [hi] using nsmul_gen p i

/-- For positive weights `0 < p i`, the canonical element `canonical p` is nonzero. -/
theorem canonical_ne_zero {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) : canonical p ≠ 0 :=
  fun h ↦ (degree_canonical_pos hp).ne' (by simpa using congrArg (degree p) h)

end NormalForm

/-! ### 2. Effective cone, partial order, and canonical interval -/

section EffectiveConeAndOrder

/-- The effective cone (submonoid) $\mathbb{L}_+(\mathbf{p})$ of `StringGroup p`, generated as an
additive submonoid by all arm generators `gen p i` together with `canonical p`. -/
def effectiveSubmonoid {t : ℕ} (p : Fin t → ℕ) : AddSubmonoid (StringGroup p) :=
  AddSubmonoid.closure (Set.range (gen p) ∪ {canonical p})

/-- Definitional unfolding of `StringGroup.effectiveSubmonoid`. -/
theorem effectiveSubmonoid_def {t : ℕ} (p : Fin t → ℕ) :
    effectiveSubmonoid p = AddSubmonoid.closure (Set.range (gen p) ∪ {canonical p}) := by rfl

/-- Each arm generator `gen p i` lies in `effectiveSubmonoid p`. -/
theorem gen_mem_effectiveSubmonoid {t : ℕ} (p : Fin t → ℕ) (i : Fin t) :
    gen p i ∈ effectiveSubmonoid p := AddSubmonoid.subset_closure (Or.inl ⟨i, rfl⟩)

/-- The canonical element `canonical p` lies in `effectiveSubmonoid p`. -/
theorem canonical_mem_effectiveSubmonoid {t : ℕ} (p : Fin t → ℕ) :
    canonical p ∈ effectiveSubmonoid p := AddSubmonoid.subset_closure (Or.inr rfl)

/-- When `t ≥ 1` (`Nonempty (Fin t)`), `canonical p = p i₀ • gen p i₀` already lies in the
submonoid generated by `Set.range (gen p)`. -/
theorem effectiveSubmonoid_eq_closure_gen {t : ℕ} {p : Fin t → ℕ} [Nonempty (Fin t)] :
    effectiveSubmonoid p = AddSubmonoid.closure (Set.range (gen p)) := by
  obtain ⟨i₀⟩ := ‹Nonempty (Fin t)›
  refine le_antisymm (effectiveSubmonoid_def p ▸ AddSubmonoid.closure_le.mpr ?_)
    (AddSubmonoid.closure_mono Set.subset_union_left)
  rintro y (hy | rfl)
  · exact AddSubmonoid.subset_closure hy
  · rw [← nsmul_gen p i₀]
    have hmem : gen p i₀ ∈ AddSubmonoid.closure (Set.range (gen p)) :=
      AddSubmonoid.subset_closure ⟨i₀, rfl⟩
    exact nsmul_mem hmem (p i₀)

/-- Translation-invariant preorder on `StringGroup p` defined by `z - y ∈ effectiveSubmonoid p`. -/
instance instPreorder {t : ℕ} (p : Fin t → ℕ) : Preorder (StringGroup p) where
  le y z := z - y ∈ effectiveSubmonoid p
  le_refl y := by rw [sub_self]; exact zero_mem _
  le_trans _ _ _ hxy hyz := by simpa only [sub_add_sub_cancel] using add_mem hyz hxy

/-- Characterization of `y ≤ z` as `z - y ∈ effectiveSubmonoid p`. -/
theorem le_iff_sub_mem_effectiveSubmonoid {t : ℕ} {p : Fin t → ℕ} {y z : StringGroup p} :
    y ≤ z ↔ z - y ∈ effectiveSubmonoid p := Iff.rfl

/-- Characterization of `0 ≤ y` as membership in `effectiveSubmonoid p`. -/
@[simp, grind =] theorem zero_le_iff_mem_effectiveSubmonoid {t : ℕ} {p : Fin t → ℕ}
    {y : StringGroup p} : 0 ≤ y ↔ y ∈ effectiveSubmonoid p := by
  rw [le_iff_sub_mem_effectiveSubmonoid, sub_zero]

/-- Translation invariance (`IsOrderedAddMonoid`) of the effective cone order on `StringGroup p`. -/
instance instIsOrderedAddMonoid {t : ℕ} (p : Fin t → ℕ) : IsOrderedAddMonoid (StringGroup p) where
  add_le_add_left _ _ hyz _ := by rwa [le_iff_sub_mem_effectiveSubmonoid, add_sub_add_right_eq_sub]

/-- Every arm generator `gen p i` is effective (`0 ≤ gen p i`). -/
theorem gen_nonneg {t : ℕ} (p : Fin t → ℕ) (i : Fin t) : 0 ≤ gen p i :=
  zero_le_iff_mem_effectiveSubmonoid.mpr (gen_mem_effectiveSubmonoid p i)

/-- The canonical element `canonical p` is effective (`0 ≤ canonical p`). -/
theorem canonical_nonneg {t : ℕ} (p : Fin t → ℕ) : 0 ≤ canonical p :=
  zero_le_iff_mem_effectiveSubmonoid.mpr (canonical_mem_effectiveSubmonoid p)

/-- Normal-form characterization of the effective submonoid: for positive weights `0 < p i`,
`y ∈ effectiveSubmonoid p ↔ 0 ≤ coeffCanonical hp y`. -/
theorem mem_effectiveSubmonoid_iff {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i)
    (y : StringGroup p) : y ∈ effectiveSubmonoid p ↔ 0 ≤ coeffCanonical hp y := by
  refine ⟨fun hy ↦ ?_, fun hl ↦ ?_⟩
  · rw [effectiveSubmonoid_def] at hy
    refine AddSubmonoid.closure_induction (fun z hz ↦ ?_) (by simp) (fun u v _ _ hu hv ↦ ?_) hy
    · rcases hz with ⟨i, rfl⟩ | rfl
      · by_cases hi : 1 < p i
        · simpa using (coeffCanonical_nsmul_gen_of_lt hp hi).ge
        · rw [gen_eq_canonical_of_weight_eq_one (by have := hp i; omega),
            coeffCanonical_canonical hp]
          exact zero_le_one
      · rw [coeffCanonical_canonical hp]; exact zero_le_one
    · have huv : u + v = mk p (fun i ↦ (coeffGen hp u i + coeffGen hp v i : ℤ),
          coeffCanonical hp u + coeffCanonical hp v) := by
        conv_lhs =>
          rw [eq_sum_coeffGen_add_coeffCanonical hp u, eq_sum_coeffGen_add_coeffCanonical hp v]
        rw [mk_eq_sum_gen_add_canonical]
        simp [add_zsmul, natCast_zsmul, Finset.sum_add_distrib]; abel
      rw [huv, coeffCanonical_mk]
      have hdiv : 0 ≤ ∑ i : Fin t, ((coeffGen hp u i + coeffGen hp v i : ℤ) / (p i : ℤ)) :=
        Finset.sum_nonneg fun i _ ↦ Int.ediv_nonneg (by positivity) (Nat.cast_nonneg _)
      linarith
  · rw [eq_sum_coeffGen_add_coeffCanonical hp y]
    refine add_mem
      (sum_mem fun i _ ↦ nsmul_mem (gen_mem_effectiveSubmonoid p i) (coeffGen hp y i)) ?_
    lift coeffCanonical hp y to ℕ using hl with m
    rw [natCast_zsmul]; exact nsmul_mem (canonical_mem_effectiveSubmonoid p) m

/-- For positive weights `0 < p i`, `-canonical p` does not belong to `effectiveSubmonoid p`. -/
theorem neg_canonical_notMem_effectiveSubmonoid {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    -canonical p ∉ effectiveSubmonoid p := by
  rw [mem_effectiveSubmonoid_iff hp, ← neg_one_zsmul, coeffCanonical_zsmul_canonical hp]
  omega

/-- Normal-form characterization of `y ≤ z` for positive weights `0 < p i`. -/
theorem le_iff_coeffCanonical_sub_nonneg {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i)
    {y z : StringGroup p} : y ≤ z ↔ 0 ≤ coeffCanonical hp (z - y) := by
  rw [le_iff_sub_mem_effectiveSubmonoid, mem_effectiveSubmonoid_iff hp]

/-- Monotonicity of `degree p` with respect to the effective order for positive weights. -/
theorem degree_nonneg_of_le {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) {y z : StringGroup p}
    (hyz : y ≤ z) : degree p y ≤ degree p z := by
  rw [← sub_nonneg, ← map_sub]
  rw [le_iff_sub_mem_effectiveSubmonoid, effectiveSubmonoid_def] at hyz
  refine AddSubmonoid.closure_induction (fun w hw ↦ ?_) (by simp)
    (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact add_nonneg hu hv) hyz
  rcases hw with ⟨i, rfl⟩ | rfl
  · exact (degree_gen_pos hp i).le
  · exact (degree_canonical_pos hp).le

/-- If `y ∈ effectiveSubmonoid p` and `degree p y = 0` for positive weights, then `y = 0`. -/
theorem eq_zero_of_mem_effectiveSubmonoid_of_degree_eq_zero {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 0 < p i) {y : StringGroup p} (hy : y ∈ effectiveSubmonoid p)
    (hdeg : degree p y = 0) : y = 0 := by
  have hl : 0 ≤ coeffCanonical hp y := (mem_effectiveSubmonoid_iff hp y).mp hy
  have hdeg_sum : ∑ i : Fin t, (coeffGen hp y i : ℤ) * degree p (gen p i) +
      coeffCanonical hp y * degree p (canonical p) = 0 := by
    have hd := congrArg (degree p) (eq_sum_coeffGen_add_coeffCanonical hp y)
    rw [hdeg, map_add, map_sum] at hd; simpa [nsmul_eq_mul, zsmul_eq_mul] using hd.symm
  have hgen_nn : ∀ i : Fin t, 0 ≤ (coeffGen hp y i : ℤ) * degree p (gen p i) := fun i ↦
    mul_nonneg (Nat.cast_nonneg _) (degree_gen_pos hp i).le
  have hcan_nn : 0 ≤ coeffCanonical hp y * degree p (canonical p) :=
    mul_nonneg hl (degree_canonical_pos hp).le
  have hsum_nn : 0 ≤ ∑ i : Fin t, (coeffGen hp y i : ℤ) * degree p (gen p i) :=
    Finset.sum_nonneg fun i _ ↦ hgen_nn i
  have hcan_zero : coeffCanonical hp y = 0 :=
    (mul_eq_zero.mp (by linarith : coeffCanonical hp y * degree p (canonical p) = 0)).resolve_right
      (degree_canonical_pos hp).ne'
  have hgen_zero : ∀ i : Fin t, coeffGen hp y i = 0 := fun i ↦ by
    have hs0 : ∑ j : Fin t, (coeffGen hp y j : ℤ) * degree p (gen p j) = 0 := by linarith
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hgen_nn j).mp hs0 i (Finset.mem_univ i)
    exact_mod_cast (mul_eq_zero.mp hi).resolve_right (degree_gen_pos hp i).ne'
  exact (ext_iff_coeff hp).mpr ⟨funext fun i ↦ by simp [hgen_zero i], by simp [hcan_zero]⟩

/-- Antisymmetry of `≤` on `StringGroup p` for positive weights `0 < p i`. -/
theorem le_antisymm_of_pos {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) {y z : StringGroup p}
    (hyz : y ≤ z) (hzy : z ≤ y) : y = z := by
  have hdeg : degree p (z - y) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact le_antisymm (degree_nonneg_of_le hp hzy) (degree_nonneg_of_le hp hyz)
  exact (sub_eq_zero.mp (eq_zero_of_mem_effectiveSubmonoid_of_degree_eq_zero hp hyz hdeg)).symm

/-- Strict monotonicity of `degree p` on `StringGroup p` for positive weights `0 < p i`. -/
theorem degree_lt_degree_of_lt {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) {y z : StringGroup p}
    (hyz : y < z) : degree p y < degree p z := by
  refine lt_of_le_of_ne (degree_nonneg_of_le hp hyz.le) fun hdeg ↦ hyz.not_ge ?_
  rw [sub_eq_zero.mp (eq_zero_of_mem_effectiveSubmonoid_of_degree_eq_zero hp hyz.le
    (by rw [map_sub, hdeg, sub_self]))]

/-- For `s ≤ p i`, every arm multiple `s • gen p i` lies in `[0, canonical p]`. -/
theorem zero_le_and_nsmul_gen_le_canonical {t : ℕ} {p : Fin t → ℕ} {i : Fin t} {s : ℕ}
    (hs : s ≤ p i) : 0 ≤ s • gen p i ∧ s • gen p i ≤ canonical p := by
  refine ⟨zero_le_iff_mem_effectiveSubmonoid.mpr (nsmul_mem (gen_mem_effectiveSubmonoid p i) s), ?_⟩
  rw [le_iff_sub_mem_effectiveSubmonoid, ← nsmul_gen p i]
  have hsub : p i • gen p i - s • gen p i = (p i - s) • gen p i :=
    (eq_sub_of_add_eq (by rw [← add_nsmul, Nat.sub_add_cancel hs])).symm
  exact hsub ▸ nsmul_mem (gen_mem_effectiveSubmonoid p i) (p i - s)

/-- Complete characterization of the canonical interval $[0, \vec{c}]$ in `StringGroup p` for
positive weights `0 < p i`: its elements are `0`, `canonical p`, and the interior arm vertices
`s • gen p i` for `0 < s < p i`. -/
theorem zero_le_and_le_canonical_iff {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i)
    (y : StringGroup p) : (0 ≤ y ∧ y ≤ canonical p) ↔
      y = 0 ∨ y = canonical p ∨ ∃ (i : Fin t) (s : ℕ), 0 < s ∧ s < p i ∧ y = s • gen p i := by
  refine ⟨fun ⟨hy0, hyc⟩ ↦ ?_, ?_⟩
  · have hl0 : 0 ≤ coeffCanonical hp y :=
      (mem_effectiveSubmonoid_iff hp y).mp (zero_le_iff_mem_effectiveSubmonoid.mp hy0)
    by_cases hgen0 : ∀ i : Fin t, coeffGen hp y i = 0
    · set m := coeffCanonical hp y
      have hy_can : y = m • canonical p := by
        conv_lhs => rw [eq_sum_coeffGen_add_coeffCanonical hp y]
        simp [hgen0, m]
      have hsub : canonical p - y = ((1 : ℤ) - m) • canonical p := by
        rw [hy_can, sub_zsmul, one_zsmul]; abel
      have hl1 : 0 ≤ (1 : ℤ) - m := by
        have hmem := (le_iff_coeffCanonical_sub_nonneg hp).mp hyc
        rwa [hsub, coeffCanonical_zsmul_canonical hp] at hmem
      rcases (by omega : m = 0 ∨ m = 1) with hm0 | hm1
      · exact Or.inl (by rw [hy_can, hm0, zero_zsmul])
      · exact Or.inr (Or.inl (by rw [hy_can, hm1, one_zsmul]))
    · push Not at hgen0
      obtain ⟨i₀, hi₀_ne⟩ := hgen0
      have hsub_mk : canonical p - y =
          mk p (fun j ↦ -(coeffGen hp y j : ℤ), 1 - coeffCanonical hp y) := by
        conv_lhs => rw [eq_sum_coeffGen_add_coeffCanonical hp y]
        rw [mk_eq_sum_gen_add_canonical]
        simp [sub_zsmul, natCast_zsmul, Finset.sum_neg_distrib]; abel
      have hdiv_neg : ∀ j : Fin t,
          (-(coeffGen hp y j : ℤ)) / (p j : ℤ) = if coeffGen hp y j = 0 then 0 else -1 := fun j ↦ by
        split_ifs with hj0
        · simp [hj0]
        · have hj_pos : 0 < coeffGen hp y j := Nat.pos_of_ne_zero hj0
          have hj_lt : coeffGen hp y j < p j := coeffGen_lt hp y j
          have hdecomp : -(coeffGen hp y j : ℤ) =
              ((p j : ℤ) - (coeffGen hp y j : ℤ)) + (-1 : ℤ) * (p j : ℤ) := by ring
          rw [hdecomp, Int.add_mul_ediv_right _ _ (Nat.cast_ne_zero.mpr (hp j).ne'),
            Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
      have hcoeff_sub : 0 ≤ 1 - coeffCanonical hp y +
          ∑ j : Fin t, (if coeffGen hp y j = 0 then (0 : ℤ) else -1) := by
        have hmem := (le_iff_coeffCanonical_sub_nonneg hp).mp hyc
        rwa [hsub_mk, coeffCanonical_mk, Finset.sum_congr rfl fun j _ ↦ hdiv_neg j] at hmem
      have hother : ∀ j : Fin t, j ≠ i₀ → coeffGen hp y j = 0 := fun j hji₀ ↦ by
        by_contra hj_ne
        have hs_compl := Finset.sum_sdiff (Finset.subset_univ ({i₀, j} : Finset (Fin t)))
          (f := fun k : Fin t ↦ if coeffGen hp y k = 0 then (0 : ℤ) else -1)
        have hcompl : ∑ k ∈ Finset.univ \ {i₀, j},
            (if coeffGen hp y k = 0 then (0 : ℤ) else -1) ≤ 0 :=
          Finset.sum_nonpos fun k _ ↦ by split_ifs <;> norm_num
        have hpair : ∑ k ∈ ({i₀, j} : Finset (Fin t)),
            (if coeffGen hp y k = 0 then (0 : ℤ) else -1) = -2 := by
          rw [Finset.sum_pair hji₀.symm]; simp [hi₀_ne, hj_ne]
        rw [hpair] at hs_compl; linarith
      have hsum_m1 : ∑ j : Fin t, (if coeffGen hp y j = 0 then (0 : ℤ) else -1) = -1 := by
        rw [Fintype.sum_eq_single i₀ fun j hji₀ ↦ by simp [hother j hji₀]]; simp [hi₀_ne]
      have hl_zero : coeffCanonical hp y = 0 := by linarith
      refine Or.inr (Or.inr ⟨i₀, coeffGen hp y i₀, Nat.pos_of_ne_zero hi₀_ne,
        coeffGen_lt hp y i₀, ?_⟩)
      conv_lhs => rw [eq_sum_coeffGen_add_coeffCanonical hp y]
      rw [hl_zero, zero_zsmul, add_zero,
        Fintype.sum_eq_single i₀ fun j hji₀ ↦ by simp [hother j hji₀]]
  · rintro (rfl | rfl | ⟨i, s, _, hs_lt, rfl⟩)
    · exact ⟨le_rfl, canonical_nonneg p⟩
    · exact ⟨canonical_nonneg p, le_rfl⟩
    · exact zero_le_and_nsmul_gen_le_canonical hs_lt.le

/-- Canonical vertex index type for the interval $[0, \vec{c}] \subseteq \mathbb{L}(\mathbf{p})$,
consisting of `zero`, `arm i s` (`i : Fin t`, `s : Fin (p i - 1)`), and `top`. -/
inductive CanonicalIndex {t : ℕ} (p : Fin t → ℕ) : Type
  /-- The bottom vertex $0 \in [0, \vec{c}]$. -/
  | zero : CanonicalIndex p
  /-- The $s$-th interior vertex $(s + 1)\vec{x}_i$ along arm $i$. -/
  | arm (i : Fin t) (s : Fin (p i - 1)) : CanonicalIndex p
  /-- The top vertex $\vec{c} \in [0, \vec{c}]$. -/
  | top : CanonicalIndex p
  deriving DecidableEq

/-- Auxiliary equivalence between `CanonicalIndex p` and a nested `Option`-`Sigma` type. -/
def CanonicalIndex.optionSigmaEquiv {t : ℕ} (p : Fin t → ℕ) :
    CanonicalIndex p ≃ Option (Option (Σ i : Fin t, Fin (p i - 1))) where
  toFun | .zero => none | .top => some none | .arm i s => some (some ⟨i, s⟩)
  invFun | none => .zero | some none => .top | some (some ⟨i, s⟩) => .arm i s
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with _ | (_ | ⟨i, s⟩) <;> rfl

/-- Evaluation of `CanonicalIndex.optionSigmaEquiv` on `zero`. -/
@[simp, grind =] theorem CanonicalIndex.optionSigmaEquiv_zero {t : ℕ} (p : Fin t → ℕ) :
    CanonicalIndex.optionSigmaEquiv p .zero = none := by rfl

/-- Evaluation of `CanonicalIndex.optionSigmaEquiv` on an interior arm vertex `arm i s`. -/
@[simp, grind =] theorem CanonicalIndex.optionSigmaEquiv_arm {t : ℕ} (p : Fin t → ℕ) (i : Fin t)
    (s : Fin (p i - 1)) :
    CanonicalIndex.optionSigmaEquiv p (.arm i s) = some (some ⟨i, s⟩) := by rfl

/-- Evaluation of `CanonicalIndex.optionSigmaEquiv` on `top`. -/
@[simp, grind =] theorem CanonicalIndex.optionSigmaEquiv_top {t : ℕ} (p : Fin t → ℕ) :
    CanonicalIndex.optionSigmaEquiv p .top = some none := by rfl

/-- Inverse evaluation of `CanonicalIndex.optionSigmaEquiv` on `none`. -/
@[simp, grind =] theorem CanonicalIndex.optionSigmaEquiv_symm_none {t : ℕ} (p : Fin t → ℕ) :
    (CanonicalIndex.optionSigmaEquiv p).symm none = .zero := by rfl

/-- Inverse evaluation of `CanonicalIndex.optionSigmaEquiv` on `some none`. -/
@[simp, grind =] theorem CanonicalIndex.optionSigmaEquiv_symm_some_none {t : ℕ} (p : Fin t → ℕ) :
    (CanonicalIndex.optionSigmaEquiv p).symm (some none) = .top := by rfl

/-- Inverse evaluation of `CanonicalIndex.optionSigmaEquiv` on `some (some x)`. -/
@[simp, grind =] theorem CanonicalIndex.optionSigmaEquiv_symm_some_some {t : ℕ} (p : Fin t → ℕ)
    (x : Σ i : Fin t, Fin (p i - 1)) :
    (CanonicalIndex.optionSigmaEquiv p).symm (some (some x)) = .arm x.1 x.2 := by rfl

/-- Finite type instance on `CanonicalIndex p`. -/
instance instFintypeCanonicalIndex {t : ℕ} (p : Fin t → ℕ) : Fintype (CanonicalIndex p) :=
  Fintype.ofEquiv _ (CanonicalIndex.optionSigmaEquiv p).symm

/-- The number of vertices in `CanonicalIndex p` is $2 + \sum_{i=0}^{t-1} (p_i - 1)$. -/
theorem card_canonicalIndex {t : ℕ} (p : Fin t → ℕ) :
    Fintype.card (CanonicalIndex p) = 2 + ∑ i : Fin t, (p i - 1) := by
  rw [Fintype.card_congr (CanonicalIndex.optionSigmaEquiv p)]
  simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_fin]; omega

/-- Evaluates a `CanonicalIndex p` vertex as an element of `StringGroup p`. -/
def CanonicalIndex.toStringGroup {t : ℕ} {p : Fin t → ℕ} : CanonicalIndex p → StringGroup p
  | .zero => 0
  | .arm i s => (s.1 + 1) • gen p i
  | .top => canonical p

/-- Evaluation of `CanonicalIndex.toStringGroup` on `zero`. -/
@[simp, grind =] theorem CanonicalIndex.toStringGroup_zero {t : ℕ} {p : Fin t → ℕ} :
    (CanonicalIndex.zero : CanonicalIndex p).toStringGroup = 0 := by rfl

/-- Evaluation of `CanonicalIndex.toStringGroup` on an interior arm vertex `arm i s`. -/
@[simp, grind =] theorem CanonicalIndex.toStringGroup_arm {t : ℕ} {p : Fin t → ℕ} (i : Fin t)
    (s : Fin (p i - 1)) : (CanonicalIndex.arm i s).toStringGroup = (s.1 + 1) • gen p i := by rfl

/-- Evaluation of `CanonicalIndex.toStringGroup` on `top`. -/
@[simp, grind =] theorem CanonicalIndex.toStringGroup_top {t : ℕ} {p : Fin t → ℕ} :
    (CanonicalIndex.top : CanonicalIndex p).toStringGroup = canonical p := by rfl

/-- Every `CanonicalIndex p` vertex maps into the canonical interval `[0, canonical p]`. -/
theorem CanonicalIndex.zero_le_and_le_canonical {t : ℕ} {p : Fin t → ℕ} (v : CanonicalIndex p) :
    0 ≤ v.toStringGroup ∧ v.toStringGroup ≤ canonical p := by
  cases v with
  | zero => exact ⟨le_rfl, canonical_nonneg p⟩
  | top => exact ⟨canonical_nonneg p, le_rfl⟩
  | arm i s => exact zero_le_and_nsmul_gen_le_canonical (by have hs := s.isLt; omega)

private lemma arm_ne_zero {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) (i : Fin t)
    (s : Fin (p i - 1)) : (s.1 + 1) • gen p i ≠ 0 := fun h ↦ by
  have hs_lt : s.1 + 1 < p i := by have hs := s.isLt; omega
  have hc := congrArg (fun y ↦ coeffGen hp y i) h
  simp [coeffGen_nsmul_gen_of_lt hp hs_lt] at hc

private lemma arm_ne_canonical {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) (i : Fin t)
    (s : Fin (p i - 1)) : (s.1 + 1) • gen p i ≠ canonical p := fun h ↦ by
  have hs_lt : s.1 + 1 < p i := by have hs := s.isLt; omega
  have hc := congrArg (coeffCanonical hp) h
  simp [coeffCanonical_nsmul_gen_of_lt hp hs_lt] at hc

/-- For positive weights `0 < p i`, `CanonicalIndex.toStringGroup` is injective. -/
theorem CanonicalIndex.toStringGroup_injective {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    Function.Injective (CanonicalIndex.toStringGroup (p := p))
  | .zero, .zero, _ | .top, .top, _ => rfl
  | .zero, .arm i s, h => absurd h.symm (arm_ne_zero hp i s)
  | .arm i s, .zero, h => absurd h (arm_ne_zero hp i s)
  | .zero, .top, h => absurd h.symm (canonical_ne_zero hp)
  | .top, .zero, h => absurd h (canonical_ne_zero hp)
  | .arm i s, .top, h => absurd h (arm_ne_canonical hp i s)
  | .top, .arm i s, h => absurd h.symm (arm_ne_canonical hp i s)
  | .arm i₁ s₁, .arm i₂ s₂, huv => by
    have hs₁_lt : s₁.1 + 1 < p i₁ := by have hs := s₁.isLt; omega
    have hs₂_lt : s₂.1 + 1 < p i₂ := by have hs := s₂.isLt; omega
    have hc := congrArg (fun y ↦ coeffGen hp y i₁) huv
    simp only [CanonicalIndex.toStringGroup_arm, coeffGen_nsmul_gen_of_lt hp hs₁_lt,
      coeffGen_nsmul_gen_of_lt hp hs₂_lt, ↓reduceIte] at hc
    by_cases hij : i₁ = i₂
    · subst hij; simp only [↓reduceIte] at hc; exact congrArg _ (Fin.ext (by omega))
    · simp only [hij, ↓reduceIte] at hc; omega

/-- Bijection between `CanonicalIndex p` and `{ y : StringGroup p // 0 ≤ y ∧ y ≤ canonical p }`
for positive weights `0 < p i`. -/
noncomputable def canonicalIndexEquiv {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    CanonicalIndex p ≃ { y : StringGroup p // 0 ≤ y ∧ y ≤ canonical p } :=
  Equiv.ofBijective (fun v ↦ ⟨v.toStringGroup, v.zero_le_and_le_canonical⟩)
    ⟨fun _ _ h ↦ CanonicalIndex.toStringGroup_injective hp (congrArg Subtype.val h),
      fun ⟨y, hy⟩ ↦ by
        rcases (zero_le_and_le_canonical_iff hp y).mp hy with rfl | rfl | ⟨i, s, hs0, hslt, rfl⟩
        · exact ⟨.zero, rfl⟩
        · exact ⟨.top, rfl⟩
        · exact ⟨.arm i ⟨s - 1, by omega⟩,
            Subtype.ext (by simp [CanonicalIndex.toStringGroup_arm, Nat.sub_add_cancel hs0])⟩⟩

/-- Underlying `StringGroup p` element of `canonicalIndexEquiv hp v`. -/
@[simp, grind =] theorem canonicalIndexEquiv_apply_coe {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 0 < p i) (v : CanonicalIndex p) :
    (canonicalIndexEquiv hp v : StringGroup p) = v.toStringGroup := by rfl

end EffectiveConeAndOrder

end StringGroup

end AlgebraicGeometry
