module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.CharZero

import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic

/-!
# Multivalued Softly and Weakly Nested Canalizing Functions

Develops softly canalizing, softly nested canalizing (SNC), and weakly nested canalizing (WNC)
functions over finite integer box domains $\prod_i \Omega_i$ and finite product alphabets
$\prod_i \mathrm{Fin}\,k_i$, together with coordinate-restriction invariance and the
coordinate-peeling characterization of SNC functions.

## Main definitions

- `PaperLib.MultivaluedFunction.intRange`, `PaperLib.MultivaluedFunction.finEquivIntRange`,
  `PaperLib.MultivaluedFunction.Domain`, `PaperLib.MultivaluedFunction.restrictDomain`,
  `PaperLib.MultivaluedFunction.restrictIncl`, `PaperLib.MultivaluedFunction.restrictFun`,
  `PaperLib.MultivaluedFunction.subsetDomain`, `PaperLib.MultivaluedFunction.subsetIncl`,
  `PaperLib.MultivaluedFunction.subsetFun`, `PaperLib.MultivaluedFunction.constSliceDomain`,
  `PaperLib.MultivaluedFunction.constSliceIncl`, `PaperLib.MultivaluedFunction.constSliceFun`:
  canonical integer intervals, product domains, coordinate-erasure restrictions, subset embeddings,
  and coordinate slices.
- `PaperLib.MultivaluedFunction.IsSoftlyCanalizingAt`,
  `PaperLib.MultivaluedFunction.IsSoftlyCanalizing`,
  `PaperLib.MultivaluedFunction.IsSoftlyNestedCanalizing`,
  `PaperLib.MultivaluedFunction.IsWeaklyNestedCanalizing`,
  `PaperLib.MultivaluedFunction.liftFun`,
  `PaperLib.MultivaluedFunction.IsSoftlyNestedCanalizingFun`,
  `PaperLib.MultivaluedFunction.IsWeaklyNestedCanalizingFun`,
  `PaperLib.MultivaluedFunction.IsSoftlyNestedCanalizingNet`,
  `PaperLib.MultivaluedFunction.IsWeaklyNestedCanalizingNet`: softly and weakly nested canalizing
  functions, lifts from finite product domains, and multivalued networks.
- `PaperLib.MultivaluedFunction.peelLen`, `PaperLib.MultivaluedFunction.peeledSet`,
  `PaperLib.MultivaluedFunction.IsPeelingData`: peeling lengths, remaining candidate sets, and
  peeling-data interface on finite integer box domains.

## Main results

- `PaperLib.MultivaluedFunction.IsSoftlyNestedCanalizing.isWeaklyNestedCanalizing`,
  `PaperLib.MultivaluedFunction.isSoftlyNestedCanalizing_const`: every SNC function is WNC and
  every constant function on a nonempty box domain is SNC.
- `PaperLib.MultivaluedFunction.IsWeaklyNestedCanalizing.restrict_subset`,
  `PaperLib.MultivaluedFunction.IsSoftlyNestedCanalizing.restrict_convex`,
  `PaperLib.MultivaluedFunction.IsSoftlyNestedCanalizing.const_slice`: coordinate restriction
  invariance under arbitrary sub-boxes (for WNC) and order-convex sub-boxes or constant slices
  (for SNC).
- `PaperLib.MultivaluedFunction.IsPeelingData.card_peeledSet_ge_two`,
  `PaperLib.MultivaluedFunction.IsPeelingData.mem_peeledSet`,
  `PaperLib.MultivaluedFunction.IsPeelingData.mem_domain`,
  `PaperLib.MultivaluedFunction.IsPeelingData.eval_eq`: structural and evaluation properties of
  valid peeling data.

## References

- D. Murrugarra and R. Laubenbacher, *The number of multistate nested canalyzing functions*,
  Physica D: Nonlinear Phenomena (2012), DOI: 10.1016/j.physd.2012.02.011.
- C. Kadelka, Y. Li, J. Kuipers, J. O. Adeyeye, and R. Laubenbacher, *Multistate nested canalizing
  functions and their networks*, Theoretical Computer Science (2017),
  DOI: 10.1016/j.tcs.2017.01.031.
- É. Remy and P. Ruet, *From multivalued to Boolean functions: Preservation of soft nested
  canalization*, Theoretical Computer Science (2023), DOI: 10.1016/j.tcs.2023.114277.
-/

public section

namespace PaperLib.MultivaluedFunction

/-! ### Standard Integer Intervals and Finite Product Domains -/

section IntDomain

/-- The standard integer interval $\{0, 1, \dots, k - 1\} \subset \mathbb{Z}$. -/
def intRange (k : ℕ) : Finset ℤ :=
  (Finset.range k).map Nat.castEmbedding

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.intRange`. -/
lemma intRange_def (k : ℕ) :
    intRange k = (Finset.range k).map Nat.castEmbedding := by
  rw [intRange]

/-- An integer $x$ lies in `intRange k` if and only if $0 \le x < k$. -/
@[simp, grind =]
lemma mem_intRange_iff {k : ℕ} {x : ℤ} :
    x ∈ intRange k ↔ 0 ≤ x ∧ x < k := by
  simp only [intRange, Finset.mem_map, Finset.mem_range]
  refine ⟨?_, fun ⟨hx0, _hxk⟩ ↦ ⟨x.toNat, ?_, ?_⟩⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨Int.natCast_nonneg m, Int.ofNat_lt.mpr hm⟩
  · omega
  · exact Int.toNat_of_nonneg hx0

/-- The cardinality of `intRange k` equals $k$. -/
@[simp, grind =]
lemma card_intRange (k : ℕ) :
    (intRange k).card = k := by
  simp [intRange]

/-- For $0 < k$, `intRange k` is nonempty. -/
lemma intRange_nonempty {k : ℕ} (hk : 0 < k) :
    (intRange k).Nonempty :=
  ⟨0, mem_intRange_iff.mpr ⟨le_rfl, Int.natCast_pos.mpr hk⟩⟩

/-- `intRange k` is nonempty if and only if $0 < k$. -/
@[simp, grind =]
lemma intRange_nonempty_iff {k : ℕ} :
    (intRange k).Nonempty ↔ 0 < k := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, intRange_nonempty⟩
  have h := mem_intRange_iff.mp hx
  omega

/-- For $0 < k$, the minimum element of `intRange k` is $0$. -/
@[simp, grind =]
lemma min'_intRange {k : ℕ} (hk : 0 < k) :
    (intRange k).min' (intRange_nonempty hk) = 0 := by
  refine le_antisymm ?_ ?_
  · exact Finset.min'_le _ _ (mem_intRange_iff.mpr ⟨le_rfl, Int.natCast_pos.mpr hk⟩)
  · exact Finset.le_min' _ _ _ fun y hy ↦ (mem_intRange_iff.mp hy).1

/-- For $0 < k$, the maximum element of `intRange k` is $k - 1$. -/
@[simp, grind =]
lemma max'_intRange {k : ℕ} (hk : 0 < k) :
    (intRange k).max' (intRange_nonempty hk) = (k : ℤ) - 1 := by
  refine le_antisymm ?_ ?_
  · exact Finset.max'_le _ _ _ fun y hy ↦ by
      have h := mem_intRange_iff.mp hy
      omega
  · exact Finset.le_max' _ _ (mem_intRange_iff.mpr (by omega))

/-- Canonical order isomorphism $\mathrm{Fin}\,k \simeq_{\mathrm{ord}} \{x \in \mathbb{Z} \mid x
\in \mathrm{intRange}\,k\}$. -/
def finEquivIntRange {k : ℕ} : Fin k ≃o {x : ℤ // x ∈ intRange k} where
  toFun i := ⟨i, mem_intRange_iff.mpr ⟨Int.natCast_nonneg i, Int.ofNat_lt.mpr i.isLt⟩⟩
  invFun x := ⟨x.1.toNat, by
    have hx := mem_intRange_iff.mp x.2
    omega⟩
  left_inv i := by
    ext
    simp
  right_inv x := by
    ext
    have hx := mem_intRange_iff.mp x.2
    simp [Int.toNat_of_nonneg hx.1]
  map_rel_iff' := by
    intro a b
    exact Int.ofNat_le.trans Fin.le_def.symm

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.finEquivIntRange`. -/
lemma finEquivIntRange_def {k : ℕ} :
    ⇑(finEquivIntRange (k := k)) =
      fun i : Fin k ↦
        ⟨i, mem_intRange_iff.mpr ⟨Int.natCast_nonneg i, Int.ofNat_lt.mpr i.isLt⟩⟩ := by
  rw [finEquivIntRange]
  rfl

/-- Applying `finEquivIntRange` to `i : Fin k` yields `(i : ℤ)`. -/
@[simp, grind =]
lemma finEquivIntRange_apply {k : ℕ} (i : Fin k) :
    (finEquivIntRange i : ℤ) = i := by
  rw [finEquivIntRange]
  rfl

/-- Applying `finEquivIntRange.symm` to `x` yields `x.1.toNat` as a natural number. -/
@[simp, grind =]
lemma finEquivIntRange_symm_apply {k : ℕ} (x : {x : ℤ // x ∈ intRange k}) :
    (finEquivIntRange.symm x : ℕ) = x.1.toNat := by
  rw [finEquivIntRange]
  rfl

/-- Coercing `finEquivIntRange.symm x` to `ℤ` recovers `x.1`. -/
lemma coe_finEquivIntRange_symm {k : ℕ} (x : {x : ℤ // x ∈ intRange k}) :
    ((finEquivIntRange.symm x : ℕ) : ℤ) = x.1 := by
  have hx := mem_intRange_iff.mp x.2
  simp [Int.toNat_of_nonneg hx.1]

/-- Finite product domain $\prod_{i=0}^{n-1} \Omega_i$ of integer states. -/
abbrev Domain {n : ℕ} (Ω : Fin n → Finset ℤ) : Type :=
  (i : Fin n) → {x : ℤ // x ∈ Ω i}

/-- The cardinality of `Domain Ω` is the product of the coordinate set cardinalities. -/
lemma card_domain {n : ℕ} (Ω : Fin n → Finset ℤ) :
    Fintype.card (Domain Ω) = ∏ i, (Ω i).card := by
  simp [Fintype.card_pi]

/-- `Domain Ω` is nonempty if and only if each coordinate set `Ω i` is nonempty. -/
lemma nonempty_domain_iff {n : ℕ} (Ω : Fin n → Finset ℤ) :
    Nonempty (Domain Ω) ↔ ∀ i, (Ω i).Nonempty :=
  ⟨fun ⟨x⟩ i ↦ ⟨(x i).1, (x i).2⟩,
    fun h ↦ ⟨fun i ↦ ⟨(h i).choose, (h i).choose_spec⟩⟩⟩

/-- `Fintype.card (Domain Ω) = 1` if and only if every coordinate set has cardinality $1$. -/
lemma card_domain_eq_one_iff {n : ℕ} (Ω : Fin n → Finset ℤ) :
    Fintype.card (Domain Ω) = 1 ↔ ∀ i, (Ω i).card = 1 := by
  rw [card_domain, Finset.prod_eq_one_iff]
  simp

/-- When all coordinate sets are nonempty, `1 < Fintype.card (Domain Ω)` if and only if some
coordinate set has cardinality at least $2$. -/
lemma one_lt_card_domain_iff {n : ℕ} (Ω : Fin n → Finset ℤ) (hΩ : ∀ i, (Ω i).Nonempty) :
    1 < Fintype.card (Domain Ω) ↔ ∃ i, 2 ≤ (Ω i).card := by
  have hpos : 0 < Fintype.card (Domain Ω) := by
    rw [card_domain]
    exact Finset.prod_pos fun i _ ↦ (hΩ i).card_pos
  rw [show (1 < Fintype.card (Domain Ω) ↔ Fintype.card (Domain Ω) ≠ 1) by omega,
    ne_eq, card_domain_eq_one_iff]
  push Not
  refine exists_congr fun i ↦ ?_
  have h1 := (hΩ i).card_pos
  omega

/-- Coordinate-erasure restriction of `Ω`, removing `a` from coordinate `i`. -/
def restrictDomain {n : ℕ} (Ω : Fin n → Finset ℤ) (i : Fin n) (a : ℤ) : Fin n → Finset ℤ :=
  Function.update Ω i ((Ω i).erase a)

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.restrictDomain`. -/
lemma restrictDomain_def {n : ℕ} (Ω : Fin n → Finset ℤ) (i : Fin n) (a : ℤ) :
    restrictDomain Ω i a = Function.update Ω i ((Ω i).erase a) := by
  rw [restrictDomain]

/-- At coordinate `i`, `restrictDomain Ω i a` erases `a`. -/
@[simp, grind =]
lemma restrictDomain_same {n : ℕ} (Ω : Fin n → Finset ℤ) (i : Fin n) (a : ℤ) :
    restrictDomain Ω i a i = (Ω i).erase a := by
  simp [restrictDomain]

/-- At coordinates `j ≠ i`, `restrictDomain Ω i a` leaves `Ω j` unchanged. -/
@[simp, grind =]
lemma restrictDomain_of_ne {n : ℕ} (Ω : Fin n → Finset ℤ) {i j : Fin n} (hji : j ≠ i) (a : ℤ) :
    restrictDomain Ω i a j = Ω j := by
  simp [restrictDomain, hji]

/-- Every coordinate set of `restrictDomain Ω i a` is a subset of `Ω`. -/
lemma restrictDomain_subset {n : ℕ} (Ω : Fin n → Finset ℤ) (i : Fin n) (a : ℤ) (j : Fin n) :
    restrictDomain Ω i a j ⊆ Ω j := by
  by_cases h : j = i
  · subst h
    simp [Finset.erase_subset]
  · simp [h]

/-- Erasing `a` from a coordinate with cardinality at least $2$ preserves coordinate
nonemptiness. -/
lemma restrictDomain_nonempty {n : ℕ} {Ω : Fin n → Finset ℤ}
    (hΩ : ∀ j, (Ω j).Nonempty) {i : Fin n} (hi : 2 ≤ (Ω i).card) (a : ℤ) :
    ∀ j, (restrictDomain Ω i a j).Nonempty := by
  intro j
  by_cases hji : j = i
  · subst hji
    rw [restrictDomain_same, ← Finset.card_pos]
    have hcard := Finset.pred_card_le_card_erase (s := Ω j) (a := a)
    omega
  · simpa [hji] using hΩ j

/-- Canonical inclusion `Domain (restrictDomain Ω i a) → Domain Ω`. -/
def restrictIncl {n : ℕ} (Ω : Fin n → Finset ℤ) (i : Fin n) (a : ℤ)
    (x : Domain (restrictDomain Ω i a)) : Domain Ω :=
  fun j ↦ ⟨(x j).1, restrictDomain_subset Ω i a j (x j).2⟩

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.restrictIncl`. -/
lemma restrictIncl_def {n : ℕ} (Ω : Fin n → Finset ℤ) (i : Fin n) (a : ℤ)
    (x : Domain (restrictDomain Ω i a)) :
    restrictIncl Ω i a x = fun j ↦ ⟨(x j).1, restrictDomain_subset Ω i a j (x j).2⟩ := by
  funext j
  rw [restrictIncl]

/-- `restrictIncl` preserves integer coordinate values. -/
@[simp, grind =]
lemma restrictIncl_apply_coe {n : ℕ} (Ω : Fin n → Finset ℤ) (i : Fin n) (a : ℤ)
    (x : Domain (restrictDomain Ω i a)) (j : Fin n) :
    (restrictIncl Ω i a x j).1 = (x j).1 := by
  rw [restrictIncl_def]

/-- Every point in `Domain (restrictDomain Ω i a)` avoids `a` at coordinate `i`. -/
lemma restrictIncl_ne {n : ℕ} (Ω : Fin n → Finset ℤ) (i : Fin n) (a : ℤ)
    (x : Domain (restrictDomain Ω i a)) :
    (restrictIncl Ω i a x i).1 ≠ a := by
  have hx : (x i).1 ∈ (Ω i).erase a := by
    simpa [restrictDomain_same] using (x i).2
  exact (Finset.mem_erase.mp hx).1

/-- Restriction of `f : Domain Ω → β` to `Domain (restrictDomain Ω i a)`. -/
def restrictFun {n : ℕ} {β : Type*} (Ω : Fin n → Finset ℤ) (i : Fin n) (a : ℤ)
    (f : Domain Ω → β) (x : Domain (restrictDomain Ω i a)) : β :=
  f (restrictIncl Ω i a x)

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.restrictFun`. -/
lemma restrictFun_def {n : ℕ} {β : Type*} (Ω : Fin n → Finset ℤ) (i : Fin n) (a : ℤ)
    (f : Domain Ω → β) :
    restrictFun Ω i a f = fun x ↦ f (restrictIncl Ω i a x) := by
  funext x
  rw [restrictFun]

/-- Evaluating `restrictFun Ω i a f` at `x` evaluates `f` at `restrictIncl Ω i a x`. -/
@[simp, grind =]
lemma restrictFun_apply {n : ℕ} {β : Type*} (Ω : Fin n → Finset ℤ) (i : Fin n) (a : ℤ)
    (f : Domain Ω → β) (x : Domain (restrictDomain Ω i a)) :
    restrictFun Ω i a f x = f (restrictIncl Ω i a x) := by
  rw [restrictFun]

/-- Coordinatewise intersection domain `fun i ↦ Ω i ∩ Ω' i`. -/
def subsetDomain {n : ℕ} (Ω Ω' : Fin n → Finset ℤ) : Fin n → Finset ℤ :=
  fun i ↦ Ω i ∩ Ω' i

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.subsetDomain`. -/
lemma subsetDomain_def {n : ℕ} (Ω Ω' : Fin n → Finset ℤ) :
    subsetDomain Ω Ω' = fun i ↦ Ω i ∩ Ω' i := by
  funext i
  rw [subsetDomain]

/-- Coordinatewise evaluation of `subsetDomain`. -/
@[simp, grind =]
lemma subsetDomain_apply {n : ℕ} (Ω Ω' : Fin n → Finset ℤ) (i : Fin n) :
    subsetDomain Ω Ω' i = Ω i ∩ Ω' i := by
  rw [subsetDomain_def]

/-- When `∀ i, Ω' i ⊆ Ω i`, `subsetDomain Ω Ω'` equals `Ω'`. -/
lemma subsetDomain_eq_right {n : ℕ} {Ω Ω' : Fin n → Finset ℤ} (h : ∀ i, Ω' i ⊆ Ω i) :
    subsetDomain Ω Ω' = Ω' := by
  ext i x
  simp only [subsetDomain_apply, Finset.mem_inter, and_iff_right_iff_imp]
  exact fun hx ↦ h i hx

/-- Canonical inclusion `Domain Ω' → Domain Ω` along coordinatewise inclusions `∀ i, Ω' i ⊆ Ω i`. -/
def subsetIncl {n : ℕ} {Ω Ω' : Fin n → Finset ℤ} (h : ∀ i, Ω' i ⊆ Ω i)
    (x : Domain Ω') : Domain Ω :=
  fun i ↦ ⟨(x i).1, h i (x i).2⟩

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.subsetIncl`. -/
lemma subsetIncl_def {n : ℕ} {Ω Ω' : Fin n → Finset ℤ} (h : ∀ i, Ω' i ⊆ Ω i)
    (x : Domain Ω') :
    subsetIncl h x = fun i ↦ ⟨(x i).1, h i (x i).2⟩ := by
  funext i
  rw [subsetIncl]

/-- `subsetIncl` preserves integer coordinate values. -/
@[simp, grind =]
lemma subsetIncl_apply_coe {n : ℕ} {Ω Ω' : Fin n → Finset ℤ} (h : ∀ i, Ω' i ⊆ Ω i)
    (x : Domain Ω') (i : Fin n) :
    (subsetIncl h x i).1 = (x i).1 := by
  rw [subsetIncl_def]

/-- Restriction of `f : Domain Ω → β` along coordinatewise inclusions `∀ i, Ω' i ⊆ Ω i`. -/
def subsetFun {n : ℕ} {β : Type*} {Ω Ω' : Fin n → Finset ℤ} (h : ∀ i, Ω' i ⊆ Ω i)
    (f : Domain Ω → β) (x : Domain Ω') : β :=
  f (subsetIncl h x)

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.subsetFun`. -/
lemma subsetFun_def {n : ℕ} {β : Type*} {Ω Ω' : Fin n → Finset ℤ} (h : ∀ i, Ω' i ⊆ Ω i)
    (f : Domain Ω → β) :
    subsetFun h f = fun x ↦ f (subsetIncl h x) := by
  funext x
  rw [subsetFun]

/-- Evaluating `subsetFun h f` at `x` evaluates `f` at `subsetIncl h x`. -/
@[simp, grind =]
lemma subsetFun_apply {n : ℕ} {β : Type*} {Ω Ω' : Fin n → Finset ℤ} (h : ∀ i, Ω' i ⊆ Ω i)
    (f : Domain Ω → β) (x : Domain Ω') :
    subsetFun h f x = f (subsetIncl h x) := by
  rw [subsetFun]

/-- Constant-coordinate slice domain fixing coordinate `i` to `{c}`. -/
def constSliceDomain {n : ℕ} (Ω : Fin n → Finset ℤ) (i : Fin n) (c : ℤ) : Fin n → Finset ℤ :=
  Function.update Ω i {c}

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.constSliceDomain`. -/
lemma constSliceDomain_def {n : ℕ} (Ω : Fin n → Finset ℤ) (i : Fin n) (c : ℤ) :
    constSliceDomain Ω i c = Function.update Ω i {c} := by
  rw [constSliceDomain]

/-- At coordinate `i`, `constSliceDomain Ω i c` equals `{c}`. -/
@[simp, grind =]
lemma constSliceDomain_same {n : ℕ} (Ω : Fin n → Finset ℤ) (i : Fin n) (c : ℤ) :
    constSliceDomain Ω i c i = {c} := by
  simp [constSliceDomain]

/-- At coordinates `j ≠ i`, `constSliceDomain Ω i c` leaves `Ω j` unchanged. -/
@[simp, grind =]
lemma constSliceDomain_of_ne {n : ℕ} (Ω : Fin n → Finset ℤ) {i j : Fin n} (hji : j ≠ i)
    (c : ℤ) :
    constSliceDomain Ω i c j = Ω j := by
  simp [constSliceDomain, hji]

/-- For `c ∈ Ω i`, every coordinate set of `constSliceDomain Ω i c` is a subset of `Ω`. -/
lemma constSliceDomain_subset {n : ℕ} (Ω : Fin n → Finset ℤ) (i : Fin n) {c : ℤ}
    (hc : c ∈ Ω i) (j : Fin n) :
    constSliceDomain Ω i c j ⊆ Ω j := by
  by_cases hji : j = i
  · subst hji
    simp [hc]
  · simp [hji]

/-- Canonical inclusion `Domain (constSliceDomain Ω i c) → Domain Ω`. -/
def constSliceIncl {n : ℕ} (Ω : Fin n → Finset ℤ) (i : Fin n) {c : ℤ} (hc : c ∈ Ω i)
    (x : Domain (constSliceDomain Ω i c)) : Domain Ω :=
  subsetIncl (constSliceDomain_subset Ω i hc) x

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.constSliceIncl`. -/
lemma constSliceIncl_def {n : ℕ} (Ω : Fin n → Finset ℤ) (i : Fin n) {c : ℤ} (hc : c ∈ Ω i) :
    constSliceIncl Ω i hc = subsetIncl (constSliceDomain_subset Ω i hc) := by
  funext x
  rw [constSliceIncl]

/-- `constSliceIncl` preserves integer coordinate values. -/
@[simp, grind =]
lemma constSliceIncl_apply_coe {n : ℕ} (Ω : Fin n → Finset ℤ) (i : Fin n) {c : ℤ}
    (hc : c ∈ Ω i) (x : Domain (constSliceDomain Ω i c)) (j : Fin n) :
    (constSliceIncl Ω i hc x j).1 = (x j).1 := by
  rw [constSliceIncl, subsetIncl_apply_coe]

/-- Restriction of `f : Domain Ω → β` to the coordinate slice `x i = c`. -/
def constSliceFun {n : ℕ} {β : Type*} (Ω : Fin n → Finset ℤ) (i : Fin n) (c : ℤ)
    (hc : c ∈ Ω i) (f : Domain Ω → β) (x : Domain (constSliceDomain Ω i c)) : β :=
  f (constSliceIncl Ω i hc x)

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.constSliceFun`. -/
lemma constSliceFun_def {n : ℕ} {β : Type*} (Ω : Fin n → Finset ℤ) (i : Fin n) (c : ℤ)
    (hc : c ∈ Ω i) (f : Domain Ω → β) :
    constSliceFun Ω i c hc f = fun x ↦ f (constSliceIncl Ω i hc x) := by
  funext x
  rw [constSliceFun]

/-- Evaluating `constSliceFun Ω i c hc f` at `x` evaluates `f` at `constSliceIncl Ω i hc x`. -/
@[simp, grind =]
lemma constSliceFun_apply {n : ℕ} {β : Type*} (Ω : Fin n → Finset ℤ) (i : Fin n) (c : ℤ)
    (hc : c ∈ Ω i) (f : Domain Ω → β) (x : Domain (constSliceDomain Ω i c)) :
    constSliceFun Ω i c hc f x = f (constSliceIncl Ω i hc x) := by
  rw [constSliceFun]

end IntDomain

/-! ### Softly and Weakly Nested Canalizing Functions -/

section SoftNestedCanalizing

/-- A function `f : Domain Ω → β` is softly canalizing at coordinate `i`, input value `a`, and
output `b` if `f x = b` whenever `(x i).1 = a`. -/
def IsSoftlyCanalizingAt {n : ℕ} {β : Type*} (Ω : Fin n → Finset ℤ) (f : Domain Ω → β)
    (i : Fin n) (a : ℤ) (b : β) : Prop :=
  ∀ x : Domain Ω, (x i).1 = a → f x = b

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.IsSoftlyCanalizingAt`. -/
lemma isSoftlyCanalizingAt_def {n : ℕ} {β : Type*} (Ω : Fin n → Finset ℤ) (f : Domain Ω → β)
    (i : Fin n) (a : ℤ) (b : β) :
    IsSoftlyCanalizingAt Ω f i a b ↔ ∀ x : Domain Ω, (x i).1 = a → f x = b :=
  Iff.rfl

/-- A function `f : Domain Ω → β` is softly canalizing if there exist `i`, `a ∈ Ω i`, and `b`
such that `IsSoftlyCanalizingAt Ω f i a b`. -/
def IsSoftlyCanalizing {n : ℕ} {β : Type*} (Ω : Fin n → Finset ℤ) (f : Domain Ω → β) : Prop :=
  ∃ i a b, a ∈ Ω i ∧ IsSoftlyCanalizingAt Ω f i a b

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.IsSoftlyCanalizing`. -/
lemma isSoftlyCanalizing_def {n : ℕ} {β : Type*} (Ω : Fin n → Finset ℤ) (f : Domain Ω → β) :
    IsSoftlyCanalizing Ω f ↔ ∃ i a b, a ∈ Ω i ∧ IsSoftlyCanalizingAt Ω f i a b :=
  Iff.rfl

/-- Characterization of `IsSoftlyCanalizing`. -/
lemma isSoftlyCanalizing_iff {n : ℕ} {β : Type*} (Ω : Fin n → Finset ℤ) (f : Domain Ω → β) :
    IsSoftlyCanalizing Ω f ↔ ∃ i a b, a ∈ Ω i ∧ ∀ x : Domain Ω, (x i).1 = a → f x = b :=
  Iff.rfl

/-- Softly nested canalizing (SNC) functions on `Domain Ω`, peeling extreme coordinate values
(`min'` or `max'`) down to a singleton product domain. -/
inductive IsSoftlyNestedCanalizing {n : ℕ} {β : Type*} :
    (Ω : Fin n → Finset ℤ) → (Domain Ω → β) → Prop where
  | base (Ω : Fin n → Finset ℤ) (f : Domain Ω → β)
      (hne : ∀ i, (Ω i).Nonempty) (hcard : Fintype.card (Domain Ω) = 1) :
      IsSoftlyNestedCanalizing Ω f
  | step (Ω : Fin n → Finset ℤ) (f : Domain Ω → β)
      (hne : ∀ i, (Ω i).Nonempty) (hcard : 1 < Fintype.card (Domain Ω))
      (i : Fin n) (hi : 2 ≤ (Ω i).card) (a : ℤ) (ha : a ∈ Ω i)
      (hext : a = (Ω i).min' (hne i) ∨ a = (Ω i).max' (hne i))
      (b : β) (hcan : IsSoftlyCanalizingAt Ω f i a b)
      (hrest : IsSoftlyNestedCanalizing (restrictDomain Ω i a) (restrictFun Ω i a f)) :
      IsSoftlyNestedCanalizing Ω f

/-- Weakly nested canalizing (WNC) functions on `Domain Ω`, peeling arbitrary coordinate values
down to a singleton product domain. -/
inductive IsWeaklyNestedCanalizing {n : ℕ} {β : Type*} :
    (Ω : Fin n → Finset ℤ) → (Domain Ω → β) → Prop where
  | base (Ω : Fin n → Finset ℤ) (f : Domain Ω → β)
      (hne : ∀ i, (Ω i).Nonempty) (hcard : Fintype.card (Domain Ω) = 1) :
      IsWeaklyNestedCanalizing Ω f
  | step (Ω : Fin n → Finset ℤ) (f : Domain Ω → β)
      (hne : ∀ i, (Ω i).Nonempty) (hcard : 1 < Fintype.card (Domain Ω))
      (i : Fin n) (hi : 2 ≤ (Ω i).card) (a : ℤ) (ha : a ∈ Ω i)
      (b : β) (hcan : IsSoftlyCanalizingAt Ω f i a b)
      (hrest : IsWeaklyNestedCanalizing (restrictDomain Ω i a) (restrictFun Ω i a f)) :
      IsWeaklyNestedCanalizing Ω f

/-- Every SNC function has nonempty coordinate sets. -/
lemma IsSoftlyNestedCanalizing.nonempty_domain {n : ℕ} {β : Type*} {Ω : Fin n → Finset ℤ}
    {f : Domain Ω → β} (hf : IsSoftlyNestedCanalizing Ω f) :
    ∀ i, (Ω i).Nonempty := by
  cases hf with
  | base _ _ hne _ => exact hne
  | step _ _ hne _ _ _ _ _ _ _ _ _ => exact hne

/-- Every WNC function has nonempty coordinate sets. -/
lemma IsWeaklyNestedCanalizing.nonempty_domain {n : ℕ} {β : Type*} {Ω : Fin n → Finset ℤ}
    {f : Domain Ω → β} (hf : IsWeaklyNestedCanalizing Ω f) :
    ∀ i, (Ω i).Nonempty := by
  cases hf with
  | base _ _ hne _ => exact hne
  | step _ _ hne _ _ _ _ _ _ _ _ => exact hne

/-- SNC is invariant under pointwise function equality. -/
lemma IsSoftlyNestedCanalizing.of_fun_eq {n : ℕ} {β : Type*} {Ω : Fin n → Finset ℤ}
    {f g : Domain Ω → β} (hf : IsSoftlyNestedCanalizing Ω f) (hfg : ∀ x, f x = g x) :
    IsSoftlyNestedCanalizing Ω g := by
  obtain rfl : f = g := funext hfg
  exact hf

/-- SNC is invariant under domain equality with matching values. -/
lemma IsSoftlyNestedCanalizing.congr_domain {n : ℕ} {β : Type*}
    {Ω₁ Ω₂ : Fin n → Finset ℤ} (hΩ : Ω₁ = Ω₂)
    {f₁ : Domain Ω₁ → β} {f₂ : Domain Ω₂ → β}
    (hf_eq : ∀ (x₁ : Domain Ω₁) (x₂ : Domain Ω₂), (∀ i, (x₁ i).1 = (x₂ i).1) → f₁ x₁ = f₂ x₂)
    (h₁ : IsSoftlyNestedCanalizing Ω₁ f₁) :
    IsSoftlyNestedCanalizing Ω₂ f₂ := by
  subst hΩ
  exact h₁.of_fun_eq fun x ↦ hf_eq x x fun _ ↦ rfl

/-- WNC is invariant under pointwise function equality. -/
lemma IsWeaklyNestedCanalizing.of_fun_eq {n : ℕ} {β : Type*} {Ω : Fin n → Finset ℤ}
    {f g : Domain Ω → β} (hf : IsWeaklyNestedCanalizing Ω f) (hfg : ∀ x, f x = g x) :
    IsWeaklyNestedCanalizing Ω g := by
  obtain rfl : f = g := funext hfg
  exact hf

/-- Post-composing an SNC function with any map `g : β → γ` preserves SNC. -/
lemma IsSoftlyNestedCanalizing.comp {n : ℕ} {β γ : Type*} {Ω : Fin n → Finset ℤ}
    {f : Domain Ω → β} (hf : IsSoftlyNestedCanalizing Ω f) (g : β → γ) :
    IsSoftlyNestedCanalizing Ω (g ∘ f) := by
  induction hf with
  | base Ω f hne hcard => exact .base Ω (g ∘ f) hne hcard
  | step Ω f hne hcard i hi a ha hext b hcan _ ih =>
      refine .step Ω (g ∘ f) hne hcard i hi a ha hext (g b) (fun x hx ↦ ?_) ih
      simp [hcan x hx]

/-- Post-composing a WNC function with any map `g : β → γ` preserves WNC. -/
lemma IsWeaklyNestedCanalizing.comp {n : ℕ} {β γ : Type*} {Ω : Fin n → Finset ℤ}
    {f : Domain Ω → β} (hf : IsWeaklyNestedCanalizing Ω f) (g : β → γ) :
    IsWeaklyNestedCanalizing Ω (g ∘ f) := by
  induction hf with
  | base Ω f hne hcard => exact .base Ω (g ∘ f) hne hcard
  | step Ω f hne hcard i hi a ha b hcan _ ih =>
      refine .step Ω (g ∘ f) hne hcard i hi a ha (g b) (fun x hx ↦ ?_) ih
      simp [hcan x hx]

/-- Every SNC function is WNC. -/
theorem IsSoftlyNestedCanalizing.isWeaklyNestedCanalizing {n : ℕ} {β : Type*}
    {Ω : Fin n → Finset ℤ} {f : Domain Ω → β} (hf : IsSoftlyNestedCanalizing Ω f) :
    IsWeaklyNestedCanalizing Ω f := by
  induction hf with
  | base Ω f hne hcard => exact .base Ω f hne hcard
  | step Ω f hne hcard i hi a ha _ b hcan _ ih => exact .step Ω f hne hcard i hi a ha b hcan ih

/-- Restricting `Ω` by erasing `a ∈ Ω i` strictly decreases `Fintype.card (Domain Ω)`. -/
lemma card_domain_restrict_lt {n : ℕ} {Ω : Fin n → Finset ℤ}
    (hΩ : ∀ j, (Ω j).Nonempty) {i : Fin n} (a : ℤ) (ha : a ∈ Ω i) :
    Fintype.card (Domain (restrictDomain Ω i a)) < Fintype.card (Domain Ω) := by
  rw [card_domain, card_domain,
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ (restrictDomain Ω i a j).card) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ (Ω j).card) (Finset.mem_univ i)]
  have hrest :
      ∏ j ∈ Finset.univ.erase i, (restrictDomain Ω i a j).card =
        ∏ j ∈ Finset.univ.erase i, (Ω j).card := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [restrictDomain_of_ne _ (Finset.mem_erase.mp hj).1]
  have hpos : 0 < ∏ j ∈ Finset.univ.erase i, (Ω j).card :=
    Finset.prod_pos fun j _ ↦ (hΩ j).card_pos
  rw [hrest, restrictDomain_same]
  exact Nat.mul_lt_mul_of_pos_right (Finset.card_erase_lt_of_mem ha) hpos

private lemma card_domain_eq_one_of_subset {n : ℕ} {Ω Ω' : Fin n → Finset ℤ}
    (hcard : Fintype.card (Domain Ω) = 1) (hsub : ∀ i, Ω' i ⊆ Ω i)
    (hne : ∀ i, (Ω' i).Nonempty) :
    Fintype.card (Domain Ω') = 1 := by
  rw [card_domain_eq_one_iff] at hcard ⊢
  intro i
  have hle : (Ω' i).card ≤ (Ω i).card := Finset.card_le_card (hsub i)
  have hpos : 1 ≤ (Ω' i).card := (hne i).card_pos
  have hi := hcard i
  omega

/-- Every nonempty box domain with `Fintype.card (Domain Ω) ≠ 1` satisfies
`1 < Fintype.card (Domain Ω)`. -/
lemma one_lt_card_domain_of_nonempty {n : ℕ} {Ω : Fin n → Finset ℤ}
    (hne : ∀ i, (Ω i).Nonempty) (hne1 : Fintype.card (Domain Ω) ≠ 1) :
    1 < Fintype.card (Domain Ω) := by
  have hpos : 0 < Fintype.card (Domain Ω) := by
    rw [card_domain]
    exact Finset.prod_pos fun i _ ↦ (hne i).card_pos
  omega

/-- Every constant function on a nonempty box domain is SNC. -/
theorem isSoftlyNestedCanalizing_const {n : ℕ} {β : Type*} (Ω : Fin n → Finset ℤ)
    (hne : ∀ i, (Ω i).Nonempty) (c : β) :
    IsSoftlyNestedCanalizing Ω (fun _ ↦ c) := by
  suffices h : ∀ N : ℕ, ∀ Ω : Fin n → Finset ℤ, (∀ i, (Ω i).Nonempty) →
      Fintype.card (Domain Ω) = N → IsSoftlyNestedCanalizing Ω (fun _ ↦ c) from
    h (Fintype.card (Domain Ω)) Ω hne rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
      intro Ω hΩ hN
      by_cases h1 : Fintype.card (Domain Ω) = 1
      · exact .base Ω (fun _ ↦ c) hΩ h1
      · have hgt : 1 < Fintype.card (Domain Ω) := one_lt_card_domain_of_nonempty hΩ h1
        obtain ⟨i, hi⟩ := (one_lt_card_domain_iff Ω hΩ).mp hgt
        let a := (Ω i).min' (hΩ i)
        have ha : a ∈ Ω i := Finset.min'_mem _ (hΩ i)
        refine .step Ω (fun _ ↦ c) hΩ hgt i hi a ha (Or.inl rfl) c (fun _ _ ↦ rfl) ?_
        have hlt := card_domain_restrict_lt hΩ a ha
        exact ih _ (hN ▸ hlt) (restrictDomain Ω i a) (restrictDomain_nonempty hΩ hi a) rfl

/-- Restricting a WNC function to any nonempty sub-box `Ω' ⊆ Ω` preserves WNC. -/
theorem IsWeaklyNestedCanalizing.restrict_subset {n : ℕ} {β : Type*}
    {Ω Ω' : Fin n → Finset ℤ} {f : Domain Ω → β}
    (hf : IsWeaklyNestedCanalizing Ω f) (hsub : ∀ i, Ω' i ⊆ Ω i)
    (hne : ∀ i, (Ω' i).Nonempty) :
    IsWeaklyNestedCanalizing Ω' (subsetFun hsub f) := by
  induction hf generalizing Ω' with
  | base Ω f _ hcard =>
      exact .base Ω' (subsetFun hsub f) hne (card_domain_eq_one_of_subset hcard hsub hne)
  | step Ω f _ _ i _ a _ b hcan _ ih =>
      by_cases h1 : Fintype.card (Domain Ω') = 1
      · exact .base Ω' (subsetFun hsub f) hne h1
      · have hgt : 1 < Fintype.card (Domain Ω') := one_lt_card_domain_of_nonempty hne h1
        by_cases ha' : a ∈ Ω' i
        · by_cases hi' : (Ω' i).card = 1
          · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hi'
            have hau : a = u := by
              rw [hu, Finset.mem_singleton] at ha'
              exact ha'
            subst hau
            have hconst : subsetFun hsub f = fun _ ↦ b := by
              ext x
              refine hcan (subsetIncl hsub x) ?_
              have hx : (x i).1 ∈ ({a} : Finset ℤ) := hu ▸ (x i).2
              exact Finset.mem_singleton.mp hx
            rw [hconst]
            exact (isSoftlyNestedCanalizing_const Ω' hne b).isWeaklyNestedCanalizing
          · have hi2 : 2 ≤ (Ω' i).card := by
              have hpos_i := (hne i).card_pos
              omega
            have hsub' : ∀ j, restrictDomain Ω' i a j ⊆ restrictDomain Ω i a j := by
              intro j
              by_cases hji : j = i
              · subst hji
                simpa using Finset.erase_subset_erase a (hsub j)
              · simpa [hji] using hsub j
            refine .step Ω' (subsetFun hsub f) hne hgt i hi2 a ha' b ?_ ?_
            · intro x hx
              exact hcan (subsetIncl hsub x) hx
            · exact (ih hsub' (restrictDomain_nonempty hne hi2 a)).of_fun_eq fun _ ↦ rfl
        · have hsub' : ∀ j, Ω' j ⊆ restrictDomain Ω i a j := by
            intro j
            by_cases hji : j = i
            · subst hji
              rw [restrictDomain_same]
              exact Finset.subset_erase.mpr ⟨hsub j, ha'⟩
            · simpa [hji] using hsub j
          exact (ih hsub' hne).of_fun_eq fun _ ↦ rfl

private lemma min'_mem_of_subset {s t : Finset ℤ} (ht : t.Nonempty) (hs : s.Nonempty)
    (hst : t ⊆ s) (hm : s.min' hs ∈ t) : t.min' ht = s.min' hs :=
  le_antisymm (Finset.min'_le _ _ hm)
    (Finset.le_min' _ _ _ fun _ hy ↦ Finset.min'_le _ _ (hst hy))

private lemma max'_mem_of_subset {s t : Finset ℤ} (ht : t.Nonempty) (hs : s.Nonempty)
    (hst : t ⊆ s) (hm : s.max' hs ∈ t) : t.max' ht = s.max' hs :=
  le_antisymm (Finset.max'_le _ _ _ fun _ hy ↦ Finset.le_max' _ _ (hst hy))
    (Finset.le_max' _ _ hm)

/-- Restricting an SNC function to any nonempty order-convex sub-box `Ω' ⊆ Ω` preserves SNC. -/
theorem IsSoftlyNestedCanalizing.restrict_convex {n : ℕ} {β : Type*}
    {Ω Ω' : Fin n → Finset ℤ} {f : Domain Ω → β}
    (hf : IsSoftlyNestedCanalizing Ω f) (hsub : ∀ i, Ω' i ⊆ Ω i)
    (hne : ∀ i, (Ω' i).Nonempty)
    (hconv : ∀ i, ∀ x ∈ Ω i, ∀ y ∈ Ω' i, ∀ z ∈ Ω' i, y ≤ x → x ≤ z → x ∈ Ω' i) :
    IsSoftlyNestedCanalizing Ω' (subsetFun hsub f) := by
  induction hf generalizing Ω' with
  | base Ω f _ hcard =>
      exact .base Ω' (subsetFun hsub f) hne (card_domain_eq_one_of_subset hcard hsub hne)
  | step Ω f hneΩ _ i _ a _ hext b hcan _ ih =>
      by_cases h1 : Fintype.card (Domain Ω') = 1
      · exact .base Ω' (subsetFun hsub f) hne h1
      · have hgt : 1 < Fintype.card (Domain Ω') := one_lt_card_domain_of_nonempty hne h1
        by_cases ha' : a ∈ Ω' i
        · by_cases hi' : (Ω' i).card = 1
          · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hi'
            have hau : a = u := by
              rw [hu, Finset.mem_singleton] at ha'
              exact ha'
            subst hau
            have hconst : subsetFun hsub f = fun _ ↦ b := by
              ext x
              refine hcan (subsetIncl hsub x) ?_
              have hx : (x i).1 ∈ ({a} : Finset ℤ) := hu ▸ (x i).2
              exact Finset.mem_singleton.mp hx
            rw [hconst]
            exact isSoftlyNestedCanalizing_const Ω' hne b
          · have hi2 : 2 ≤ (Ω' i).card := by
              have hpos_i := (hne i).card_pos
              omega
            have hext' : a = (Ω' i).min' (hne i) ∨ a = (Ω' i).max' (hne i) := by
              rcases hext with rfl | rfl
              · exact Or.inl (min'_mem_of_subset (hne i) (hneΩ i) (hsub i) ha').symm
              · exact Or.inr (max'_mem_of_subset (hne i) (hneΩ i) (hsub i) ha').symm
            have hsub' : ∀ j, restrictDomain Ω' i a j ⊆ restrictDomain Ω i a j := by
              intro j
              by_cases hji : j = i
              · subst hji
                simpa using Finset.erase_subset_erase a (hsub j)
              · simpa [hji] using hsub j
            have hconv' : ∀ j, ∀ x ∈ restrictDomain Ω i a j, ∀ y ∈ restrictDomain Ω' i a j,
                ∀ z ∈ restrictDomain Ω' i a j, y ≤ x → x ≤ z → x ∈ restrictDomain Ω' i a j := by
              intro j x hx y hy z hz hyx hxz
              by_cases hji : j = i
              · subst hji
                rw [restrictDomain_same] at hx hy hz ⊢
                rw [Finset.mem_erase] at hx hy hz ⊢
                exact ⟨hx.1, hconv j x hx.2 y hy.2 z hz.2 hyx hxz⟩
              · simp only [hji, ne_eq, not_false_eq_true, restrictDomain_of_ne] at hx hy hz ⊢
                exact hconv j x hx y hy z hz hyx hxz
            refine .step Ω' (subsetFun hsub f) hne hgt i hi2 a ha' hext' b
              (fun x hx ↦ hcan (subsetIncl hsub x) hx) ?_
            exact (ih hsub' (restrictDomain_nonempty hne hi2 a) hconv').of_fun_eq fun _ ↦ rfl
        · have hsub' : ∀ j, Ω' j ⊆ restrictDomain Ω i a j := by
            intro j
            by_cases hji : j = i
            · subst hji
              rw [restrictDomain_same]
              exact Finset.subset_erase.mpr ⟨hsub j, ha'⟩
            · simpa [hji] using hsub j
          have hconv' : ∀ j, ∀ x ∈ restrictDomain Ω i a j, ∀ _y ∈ Ω' j, ∀ _z ∈ Ω' j,
              _y ≤ x → x ≤ _z → x ∈ Ω' j := by
            intro j x hx _y hy _z hz hyx hxz
            exact hconv j x (restrictDomain_subset Ω i a j hx) _y hy _z hz hyx hxz
          exact (ih hsub' hne hconv').of_fun_eq fun _ ↦ rfl

/-- Restricting an SNC function to a constant coordinate slice `x i = c` preserves SNC. -/
theorem IsSoftlyNestedCanalizing.const_slice {n : ℕ} {β : Type*}
    {Ω : Fin n → Finset ℤ} {f : Domain Ω → β}
    (hf : IsSoftlyNestedCanalizing Ω f) (i : Fin n) (c : ℤ) (hc : c ∈ Ω i) :
    IsSoftlyNestedCanalizing (constSliceDomain Ω i c) (constSliceFun Ω i c hc f) := by
  refine hf.restrict_convex (constSliceDomain_subset Ω i hc) ?_ ?_
  · intro j
    by_cases hji : j = i
    · subst hji
      simp
    · simpa [hji] using hf.nonempty_domain j
  · intro j x hx y hy z hz hyx hxz
    by_cases hji : j = i
    · subst hji
      rw [constSliceDomain_same, Finset.mem_singleton] at hy hz ⊢
      omega
    · simp only [hji, ne_eq, not_false_eq_true, constSliceDomain_of_ne]
      exact hx

/-- Canonical lift of `f : ((i : Fin n) → Fin (k i)) → β` to `Domain (fun i ↦ intRange (k i)) →
β`. -/
def liftFun {n : ℕ} {β : Type*} {k : Fin n → ℕ}
    (f : ((i : Fin n) → Fin (k i)) → β) :
    Domain (fun i ↦ intRange (k i)) → β :=
  fun x ↦ f (fun i ↦ finEquivIntRange.symm (x i))

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.liftFun`. -/
lemma liftFun_def {n : ℕ} {β : Type*} {k : Fin n → ℕ}
    (f : ((i : Fin n) → Fin (k i)) → β) :
    liftFun f = fun x ↦ f (fun i ↦ finEquivIntRange.symm (x i)) := by
  funext x
  rw [liftFun]

/-- Evaluating `liftFun f` at `x` applies `f` to `fun i ↦ finEquivIntRange.symm (x i)`. -/
@[simp, grind =]
lemma liftFun_apply {n : ℕ} {β : Type*} {k : Fin n → ℕ}
    (f : ((i : Fin n) → Fin (k i)) → β) (x : Domain (fun i ↦ intRange (k i))) :
    liftFun f x = f (fun i ↦ finEquivIntRange.symm (x i)) := by
  rw [liftFun]

/-- Softly nested canalizing predicate for functions on `((i : Fin n) → Fin (k i))`. -/
def IsSoftlyNestedCanalizingFun {n : ℕ} {β : Type*} {k : Fin n → ℕ}
    (f : ((i : Fin n) → Fin (k i)) → β) : Prop :=
  IsSoftlyNestedCanalizing (fun i ↦ intRange (k i)) (liftFun f)

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.IsSoftlyNestedCanalizingFun`. -/
lemma isSoftlyNestedCanalizingFun_def {n : ℕ} {β : Type*} {k : Fin n → ℕ}
    (f : ((i : Fin n) → Fin (k i)) → β) :
    IsSoftlyNestedCanalizingFun f ↔
      IsSoftlyNestedCanalizing (fun i ↦ intRange (k i)) (liftFun f) :=
  Iff.rfl

/-- Weakly nested canalizing predicate for functions on `((i : Fin n) → Fin (k i))`. -/
def IsWeaklyNestedCanalizingFun {n : ℕ} {β : Type*} {k : Fin n → ℕ}
    (f : ((i : Fin n) → Fin (k i)) → β) : Prop :=
  IsWeaklyNestedCanalizing (fun i ↦ intRange (k i)) (liftFun f)

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.IsWeaklyNestedCanalizingFun`. -/
lemma isWeaklyNestedCanalizingFun_def {n : ℕ} {β : Type*} {k : Fin n → ℕ}
    (f : ((i : Fin n) → Fin (k i)) → β) :
    IsWeaklyNestedCanalizingFun f ↔
      IsWeaklyNestedCanalizing (fun i ↦ intRange (k i)) (liftFun f) :=
  Iff.rfl

/-- Every SNC function on `((i : Fin n) → Fin (k i))` is WNC. -/
lemma IsSoftlyNestedCanalizingFun.isWeaklyNestedCanalizingFun {n : ℕ} {β : Type*}
    {k : Fin n → ℕ} {f : ((i : Fin n) → Fin (k i)) → β}
    (hf : IsSoftlyNestedCanalizingFun f) :
    IsWeaklyNestedCanalizingFun f :=
  hf.isWeaklyNestedCanalizing

/-- A multivalued network `F` is SNC when every coordinate component `fun x ↦ F x j` is SNC. -/
def IsSoftlyNestedCanalizingNet {n : ℕ} {k : Fin n → ℕ}
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))) : Prop :=
  ∀ j : Fin n, IsSoftlyNestedCanalizingFun (fun x ↦ F x j)

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.IsSoftlyNestedCanalizingNet`. -/
lemma isSoftlyNestedCanalizingNet_def {n : ℕ} {k : Fin n → ℕ}
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))) :
    IsSoftlyNestedCanalizingNet F ↔ ∀ j : Fin n, IsSoftlyNestedCanalizingFun (fun x ↦ F x j) :=
  Iff.rfl

/-- A multivalued network `F` is WNC when every coordinate component `fun x ↦ F x j` is WNC. -/
def IsWeaklyNestedCanalizingNet {n : ℕ} {k : Fin n → ℕ}
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))) : Prop :=
  ∀ j : Fin n, IsWeaklyNestedCanalizingFun (fun x ↦ F x j)

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.IsWeaklyNestedCanalizingNet`. -/
lemma isWeaklyNestedCanalizingNet_def {n : ℕ} {k : Fin n → ℕ}
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))) :
    IsWeaklyNestedCanalizingNet F ↔ ∀ j : Fin n, IsWeaklyNestedCanalizingFun (fun x ↦ F x j) :=
  Iff.rfl

/-- Every SNC network is WNC. -/
lemma IsSoftlyNestedCanalizingNet.isWeaklyNestedCanalizingNet {n : ℕ} {k : Fin n → ℕ}
    {F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))}
    (hF : IsSoftlyNestedCanalizingNet F) :
    IsWeaklyNestedCanalizingNet F :=
  fun j ↦ (hF j).isWeaklyNestedCanalizingFun

end SoftNestedCanalizing

/-! ### Peeling Characterization of SNC Functions -/

section Peeling

/-- The total peeling length $K = \sum_{i=0}^{n-1} |\Omega_i| - n$ of a box domain `Ω`. -/
def peelLen {n : ℕ} (Ω : Fin n → Finset ℤ) : ℕ :=
  (∑ i, (Ω i).card) - n

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.peelLen`. -/
lemma peelLen_def {n : ℕ} (Ω : Fin n → Finset ℤ) :
    peelLen Ω = (∑ i, (Ω i).card) - n := by
  rw [peelLen]

/-- When all coordinate sets are nonempty, `peelLen Ω = ∑ i, ((Ω i).card - 1)`. -/
lemma peelLen_eq_sum_card_sub_one {n : ℕ} {Ω : Fin n → Finset ℤ}
    (hΩ : ∀ i, (Ω i).Nonempty) :
    peelLen Ω = ∑ i, ((Ω i).card - 1) := by
  have hsum : (∑ i : Fin n, ((Ω i).card - 1)) + n = ∑ i : Fin n, (Ω i).card := by
    calc
      (∑ i : Fin n, ((Ω i).card - 1)) + n
          = (∑ i : Fin n, ((Ω i).card - 1)) + ∑ _i : Fin n, 1 := by simp
      _ = ∑ i : Fin n, (((Ω i).card - 1) + 1) := by rw [← Finset.sum_add_distrib]
      _ = ∑ i : Fin n, (Ω i).card := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hpos := (hΩ i).card_pos
            omega
  rw [peelLen]
  omega

/-- Peeling one element `a ∈ Ω i` from a coordinate with cardinality at least $2$ decreases
`peelLen` by $1$. -/
lemma peelLen_restrictDomain {n : ℕ} {Ω : Fin n → Finset ℤ}
    (hΩ : ∀ j, (Ω j).Nonempty) {i : Fin n} (hi : 2 ≤ (Ω i).card) {a : ℤ} (ha : a ∈ Ω i) :
    peelLen Ω = peelLen (restrictDomain Ω i a) + 1 := by
  rw [peelLen_eq_sum_card_sub_one hΩ,
    peelLen_eq_sum_card_sub_one (restrictDomain_nonempty hΩ hi a)]
  have hrest :
      (∑ j : Fin n, ((restrictDomain Ω i a j).card - 1)) + 1 =
        ((restrictDomain Ω i a i).card - 1 + 1) +
          ∑ j ∈ Finset.univ.erase i, ((restrictDomain Ω i a j).card - 1) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (restrictDomain Ω i a j).card - 1)
      (Finset.mem_univ i)]
    omega
  rw [hrest, ← Finset.add_sum_erase Finset.univ (fun j ↦ (Ω j).card - 1) (Finset.mem_univ i)]
  congr 1
  · rw [restrictDomain_same, Finset.card_erase_of_mem ha]
    omega
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [restrictDomain_of_ne _ (Finset.mem_erase.mp hj).1]

/-- Remaining candidate values on coordinate `v r` before step `r`. -/
def peeledSet {n : ℕ} (Ω : Fin n → Finset ℤ) {K : ℕ} (v : Fin K → Fin n) (a : Fin K → ℤ)
    (r : Fin K) : Finset ℤ :=
  Ω (v r) \ (Finset.univ.filter (fun j : Fin K ↦ j < r ∧ v j = v r)).image a

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.peeledSet`. -/
lemma peeledSet_def {n : ℕ} (Ω : Fin n → Finset ℤ) {K : ℕ} (v : Fin K → Fin n) (a : Fin K → ℤ)
    (r : Fin K) :
    peeledSet Ω v a r =
      Ω (v r) \ (Finset.univ.filter (fun j : Fin K ↦ j < r ∧ v j = v r)).image a := by
  rw [peeledSet]

/-- Every remaining candidate set `peeledSet Ω v a r` is a subset of `Ω (v r)`. -/
lemma peeledSet_subset {n : ℕ} (Ω : Fin n → Finset ℤ) {K : ℕ} (v : Fin K → Fin n)
    (a : Fin K → ℤ) (r : Fin K) :
    peeledSet Ω v a r ⊆ Ω (v r) :=
  Finset.sdiff_subset

/-- At step `0`, the remaining candidate set `peeledSet Ω v a 0` equals `Ω (v 0)`. -/
lemma peeledSet_zero {n K : ℕ} (Ω : Fin n → Finset ℤ) (v : Fin (K + 1) → Fin n)
    (a : Fin (K + 1) → ℤ) :
    peeledSet Ω v a 0 = Ω (v 0) := by
  ext x
  simp [peeledSet]

/-- Restricting `Ω` at `(v 0, a 0)` shifts `peeledSet` indices by `Fin.succ`. -/
lemma peeledSet_restrictDomain_succ {n K : ℕ} (Ω : Fin n → Finset ℤ)
    (v : Fin (K + 1) → Fin n) (a : Fin (K + 1) → ℤ) (r : Fin K) :
    peeledSet (restrictDomain Ω (v 0) (a 0)) (fun t ↦ v t.succ) (fun t ↦ a t.succ) r =
      peeledSet Ω v a r.succ := by
  ext x
  simp only [peeledSet, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, not_exists, not_and]
  by_cases hv : v r.succ = v 0
  · rw [hv, restrictDomain_same, Finset.mem_erase]
    refine ⟨fun ⟨⟨hxa, hxΩ⟩, hsub⟩ ↦ ⟨hxΩ, fun j ⟨hj, hvj⟩ heq ↦ ?_⟩,
      fun ⟨hxΩ, hsub⟩ ↦ ⟨⟨fun h ↦ hsub 0 ⟨Fin.succ_pos r, rfl⟩ h.symm, hxΩ⟩,
        fun t ⟨ht, hvt⟩ ↦ hsub t.succ ⟨Fin.succ_lt_succ_iff.mpr ht, hvt⟩⟩⟩
    exact Fin.cases (fun _ _ h ↦ hxa h.symm)
      (fun t hlt hvt heq ↦ hsub t ⟨Fin.succ_lt_succ_iff.mp hlt, hvt⟩ heq) j hj hvj heq
  · rw [restrictDomain_of_ne _ hv]
    refine and_congr_right fun _ ↦
      ⟨fun hsub j ⟨hlt, hvj⟩ heq ↦ ?_, fun hsub t ⟨hlt, hvt⟩ ↦
        hsub t.succ ⟨Fin.succ_lt_succ_iff.mpr hlt, hvt⟩⟩
    exact Fin.cases (fun _ hv0 _ ↦ hv hv0.symm)
      (fun t hlt' hvt heq ↦ hsub t ⟨Fin.succ_lt_succ_iff.mp hlt', hvt⟩ heq) j hlt hvj heq

/-- A triple `(v, a, b)` of length `peelLen Ω` is valid peeling data for `f : Domain Ω → β` if at
each step `r`, the remaining set `peeledSet Ω v a r` has size at least $2$, `a r` is its minimum or
maximum, and `f x = b r` on the first-hit cylinder `(∀ j < r, (x (v j)).1 ≠ a j) ∧ (x (v r)).1 =
a r`. -/
def IsPeelingData {n : ℕ} {β : Type*} (Ω : Fin n → Finset ℤ) (f : Domain Ω → β)
    (v : Fin (peelLen Ω) → Fin n) (a : Fin (peelLen Ω) → ℤ) (b : Fin (peelLen Ω) → β) :
    Prop :=
  ∀ r : Fin (peelLen Ω),
    ∃ hne : (peeledSet Ω v a r).Nonempty,
      2 ≤ (peeledSet Ω v a r).card ∧
      (a r = (peeledSet Ω v a r).min' hne ∨ a r = (peeledSet Ω v a r).max' hne) ∧
      ∀ x : Domain Ω, (∀ j : Fin (peelLen Ω), j < r → (x (v j)).1 ≠ a j) →
        (x (v r)).1 = a r → f x = b r

/-- Definitional unfolding of `PaperLib.MultivaluedFunction.IsPeelingData`. -/
lemma isPeelingData_def {n : ℕ} {β : Type*} (Ω : Fin n → Finset ℤ) (f : Domain Ω → β)
    (v : Fin (peelLen Ω) → Fin n) (a : Fin (peelLen Ω) → ℤ) (b : Fin (peelLen Ω) → β) :
    IsPeelingData Ω f v a b ↔
      ∀ r : Fin (peelLen Ω),
        ∃ hne : (peeledSet Ω v a r).Nonempty,
          2 ≤ (peeledSet Ω v a r).card ∧
          (a r = (peeledSet Ω v a r).min' hne ∨ a r = (peeledSet Ω v a r).max' hne) ∧
          ∀ x : Domain Ω, (∀ j : Fin (peelLen Ω), j < r → (x (v j)).1 ≠ a j) →
            (x (v r)).1 = a r → f x = b r :=
  Iff.rfl

/-- At each step `r` of valid peeling data, `peeledSet Ω v a r` has cardinality at least $2$. -/
lemma IsPeelingData.card_peeledSet_ge_two {n : ℕ} {β : Type*} {Ω : Fin n → Finset ℤ}
    {f : Domain Ω → β} {v : Fin (peelLen Ω) → Fin n} {a : Fin (peelLen Ω) → ℤ}
    {b : Fin (peelLen Ω) → β} (h : IsPeelingData Ω f v a b) (r : Fin (peelLen Ω)) :
    2 ≤ (peeledSet Ω v a r).card :=
  (h r).choose_spec.1

/-- At each step `r` of valid peeling data, `a r` belongs to `peeledSet Ω v a r`. -/
lemma IsPeelingData.mem_peeledSet {n : ℕ} {β : Type*} {Ω : Fin n → Finset ℤ}
    {f : Domain Ω → β} {v : Fin (peelLen Ω) → Fin n} {a : Fin (peelLen Ω) → ℤ}
    {b : Fin (peelLen Ω) → β} (h : IsPeelingData Ω f v a b) (r : Fin (peelLen Ω)) :
    a r ∈ peeledSet Ω v a r := by
  obtain ⟨hne, _, hext, _⟩ := h r
  rcases hext with hmin | hmax
  · exact hmin ▸ Finset.min'_mem _ hne
  · exact hmax ▸ Finset.max'_mem _ hne

/-- At each step `r` of valid peeling data, `a r` belongs to `Ω (v r)`. -/
lemma IsPeelingData.mem_domain {n : ℕ} {β : Type*} {Ω : Fin n → Finset ℤ}
    {f : Domain Ω → β} {v : Fin (peelLen Ω) → Fin n} {a : Fin (peelLen Ω) → ℤ}
    {b : Fin (peelLen Ω) → β} (h : IsPeelingData Ω f v a b) (r : Fin (peelLen Ω)) :
    a r ∈ Ω (v r) :=
  peeledSet_subset Ω v a r (h.mem_peeledSet r)

/-- Evaluation rule along valid peeling data. -/
lemma IsPeelingData.eval_eq {n : ℕ} {β : Type*} {Ω : Fin n → Finset ℤ}
    {f : Domain Ω → β} {v : Fin (peelLen Ω) → Fin n} {a : Fin (peelLen Ω) → ℤ}
    {b : Fin (peelLen Ω) → β} (h : IsPeelingData Ω f v a b) (r : Fin (peelLen Ω))
    {x : Domain Ω} (hprev : ∀ j : Fin (peelLen Ω), j < r → (x (v j)).1 ≠ a j)
    (hcur : (x (v r)).1 = a r) :
    f x = b r :=
  (h r).choose_spec.2.2 x hprev hcur

end Peeling

end PaperLib.MultivaluedFunction
