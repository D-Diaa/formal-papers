module

public import PaperLib.Algebra.AffineMonoid.CSemigroup.Basic
public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.FinCases

/-!
# Gaps, Frobenius Elements, Symmetry, Irreducibility, and Witnesses for C-Semigroups

This module develops monomial-order transport on `Fin p → ℕ`, gaps, genus, pseudo-Frobenius
elements, fundamental gaps, Apéry sets, Frobenius elements, and the characterization of
irreducible `𝒞`-semigroups as symmetric or pseudo-symmetric, together with separating witnesses
on `Fin 2 → ℕ`.

## Main declarations

- `MonomialOrder.piAddEquivSyn`: additive equivalence `(Fin p → ℕ) ≃+ m.syn` with monotonicity
  and strict addition monotonicity.
- `AddSubmonoid.cGaps`, `AddSubmonoid.cGenus`, `AddSubmonoid.cPseudoFrobenius`,
  `AddSubmonoid.cFundamentalGaps`, `AddSubmonoid.cAperySet`, `AddSubmonoid.frobeniusElem`:
  gap invariants, quotient transport for fundamental gaps, Apéry sets, and Frobenius elements.
- `AddSubmonoid.IsCIrreducible`, `AddSubmonoid.IsCSymmetric`,
  `AddSubmonoid.IsCPseudoSymmetric`,
  `AddSubmonoid.IsCSemigroup.mem_cGaps_iff_exists_cPseudoFrobenius`,
  `AddSubmonoid.IsCSemigroup.isCSymmetric_iff`,
  `AddSubmonoid.IsCSemigroup.isCPseudoSymmetric_iff`,
  `AddSubmonoid.IsCSemigroup.isCIrreducible_iff_isCSymmetric_or_isCPseudoSymmetric`:
  characterizations of gaps, symmetry, pseudo-symmetry, and irreducibility for `𝒞`-semigroups.
- `AffineAddMonoid.upperDiagCone`, `AffineAddMonoid.omitOneZeroSubmonoid`,
  `AffineAddMonoid.omitTwoOneZeroSubmonoid`, `AffineAddMonoid.omitAxesSubmonoid`: concrete
  witnesses on `Fin 2 → ℕ`.
-/

@[expose] public section

/-! ### Monomial Orders, Gaps, Pseudo-Frobenius, Frobenius Element, and Irreducibility -/

section FrobeniusAndIrreducibility

namespace MonomialOrder

variable {p : ℕ} (m : MonomialOrder (Fin p))

/-- Transport of a `MonomialOrder (Fin p)` to an additive equivalence `(Fin p → ℕ) ≃+ m.syn` via
`Finsupp.addEquivFunOnFinite.symm`. -/
noncomputable def piAddEquivSyn : (Fin p → ℕ) ≃+ m.syn :=
  Finsupp.addEquivFunOnFinite.symm.trans m.toSyn

/-- Definitional unfolding of `MonomialOrder.piAddEquivSyn`. -/
lemma piAddEquivSyn_def : m.piAddEquivSyn = Finsupp.addEquivFunOnFinite.symm.trans m.toSyn := rfl

/-- Evaluation of `MonomialOrder.piAddEquivSyn`. -/
@[simp, grind =]
lemma piAddEquivSyn_apply (x : Fin p → ℕ) :
    m.piAddEquivSyn x = m.toSyn (Finsupp.equivFunOnFinite.symm x) := rfl

/-- `MonomialOrder.piAddEquivSyn` is monotone with respect to the coordinatewise order on
`Fin p → ℕ`. -/
theorem piAddEquivSyn_monotone : Monotone m.piAddEquivSyn := fun _ _ hxy ↦
  m.toSyn_monotone (fun i ↦ hxy i)

/-- `MonomialOrder.piAddEquivSyn` is strictly monotone with respect to the coordinatewise order on
`Fin p → ℕ`. -/
theorem piAddEquivSyn_strictMono : StrictMono m.piAddEquivSyn :=
  m.piAddEquivSyn_monotone.strictMono_of_injective m.piAddEquivSyn.injective

/-- Zero is the minimum element under `MonomialOrder.piAddEquivSyn`. -/
lemma piAddEquivSyn_zero_le (x : Fin p → ℕ) : 0 ≤ m.piAddEquivSyn x := m.zero_le _

/-- `m.piAddEquivSyn x ≤ m.piAddEquivSyn (x + y)` for all `x, y : Fin p → ℕ`. -/
theorem piAddEquivSyn_le_add_right (x y : Fin p → ℕ) :
    m.piAddEquivSyn x ≤ m.piAddEquivSyn (x + y) := m.piAddEquivSyn_monotone le_self_add

/-- Adding a nonzero vector strictly increases the transported monomial order. -/
theorem piAddEquivSyn_lt_add_right (x : Fin p → ℕ) {y : Fin p → ℕ} (hy : y ≠ 0) :
    m.piAddEquivSyn x < m.piAddEquivSyn (x + y) := by
  have hy0 : 0 < m.piAddEquivSyn y :=
    lt_of_le_of_ne (m.piAddEquivSyn_zero_le y) (Ne.symm (mt (AddEquiv.map_eq_zero_iff _).mp hy))
  rw [map_add]
  exact lt_add_of_pos_right _ hy0

end MonomialOrder

namespace AddSubmonoid

section GapInvariants

variable {p : ℕ}

/-- The set of gaps `(C : Set (Fin p → ℕ)) \ S` of `S` inside `C`. -/
def cGaps (S C : AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ) := (C : Set (Fin p → ℕ)) \ S

/-- Definitional unfolding of `AddSubmonoid.cGaps`. -/
lemma cGaps_def (S C : AddSubmonoid (Fin p → ℕ)) : S.cGaps C = (C : Set (Fin p → ℕ)) \ S := rfl

/-- An element belongs to `S.cGaps C` if and only if it lies in `C` and not in `S`. -/
@[simp, grind =]
lemma mem_cGaps_iff {S C : AddSubmonoid (Fin p → ℕ)} {x : Fin p → ℕ} :
    x ∈ S.cGaps C ↔ x ∈ C ∧ x ∉ S := Iff.rfl

/-- The genus `(S.cGaps C).ncard` of `S` relative to `C`. -/
noncomputable def cGenus (S C : AddSubmonoid (Fin p → ℕ)) : ℕ := (S.cGaps C).ncard

/-- Definitional unfolding of `AddSubmonoid.cGenus`. -/
lemma cGenus_def (S C : AddSubmonoid (Fin p → ℕ)) : S.cGenus C = (S.cGaps C).ncard := rfl

/-- The set of pseudo-Frobenius elements `{x ∈ S.cGaps C | ∀ s ∈ S, s ≠ 0 → x + s ∈ S}`. -/
def cPseudoFrobenius (S C : AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ) :=
  {x ∈ S.cGaps C | ∀ s ∈ S, s ≠ 0 → x + s ∈ S}

/-- Definitional unfolding of `AddSubmonoid.cPseudoFrobenius`. -/
lemma cPseudoFrobenius_def (S C : AddSubmonoid (Fin p → ℕ)) :
    S.cPseudoFrobenius C = {x ∈ S.cGaps C | ∀ s ∈ S, s ≠ 0 → x + s ∈ S} := rfl

/-- Characterization of membership in `AddSubmonoid.cPseudoFrobenius`. -/
@[simp, grind =]
lemma mem_cPseudoFrobenius_iff {S C : AddSubmonoid (Fin p → ℕ)} {x : Fin p → ℕ} :
    x ∈ S.cPseudoFrobenius C ↔ x ∈ S.cGaps C ∧ ∀ s ∈ S, s ≠ 0 → x + s ∈ S := Iff.rfl

/-- Every pseudo-Frobenius element is a gap. -/
theorem cPseudoFrobenius_subset_cGaps (S C : AddSubmonoid (Fin p → ℕ)) :
    S.cPseudoFrobenius C ⊆ S.cGaps C := fun _ hx ↦ hx.1

/-- The set of fundamental gaps `{x ∈ S.cGaps C | 2 • x ∈ S ∧ 3 • x ∈ S}`. -/
def cFundamentalGaps (S C : AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ) :=
  {x ∈ S.cGaps C | 2 • x ∈ S ∧ 3 • x ∈ S}

/-- Definitional unfolding of `AddSubmonoid.cFundamentalGaps`. -/
lemma cFundamentalGaps_def (S C : AddSubmonoid (Fin p → ℕ)) :
    S.cFundamentalGaps C = {x ∈ S.cGaps C | 2 • x ∈ S ∧ 3 • x ∈ S} := rfl

/-- Characterization of membership in `AddSubmonoid.cFundamentalGaps`. -/
@[simp, grind =]
lemma mem_cFundamentalGaps_iff {S C : AddSubmonoid (Fin p → ℕ)} {x : Fin p → ℕ} :
    x ∈ S.cFundamentalGaps C ↔ x ∈ S.cGaps C ∧ 2 • x ∈ S ∧ 3 • x ∈ S := Iff.rfl

/-- Every fundamental gap is a gap. -/
theorem cFundamentalGaps_subset_cGaps (S C : AddSubmonoid (Fin p → ℕ)) :
    S.cFundamentalGaps C ⊆ S.cGaps C := fun _ hx ↦ hx.1

/-- The Apéry set `{x ∈ S | ∃ h ∈ S.cGaps C, v + h = x}` of `S` relative to `v` and cone `C`. -/
def cAperySet (S C : AddSubmonoid (Fin p → ℕ)) (v : Fin p → ℕ) : Set (Fin p → ℕ) :=
  {x ∈ S | ∃ h ∈ S.cGaps C, v + h = x}

/-- Definitional unfolding of `AddSubmonoid.cAperySet`. -/
lemma cAperySet_def (S C : AddSubmonoid (Fin p → ℕ)) (v : Fin p → ℕ) :
    S.cAperySet C v = {x ∈ S | ∃ h ∈ S.cGaps C, v + h = x} := rfl

/-- Characterization of membership in `AddSubmonoid.cAperySet`. -/
@[simp, grind =]
lemma mem_cAperySet_iff {S C : AddSubmonoid (Fin p → ℕ)} {v x : Fin p → ℕ} :
    x ∈ S.cAperySet C v ↔ x ∈ S ∧ ∃ h ∈ S.cGaps C, v + h = x := Iff.rfl

/-- Every element of `S.cAperySet C v` belongs to `S`. -/
theorem cAperySet_subset (S C : AddSubmonoid (Fin p → ℕ)) (v : Fin p → ℕ) :
    S.cAperySet C v ⊆ S := fun _ hx ↦ hx.1

/-- Fundamental gaps of `S.nsmulQuotient d` (`0 < d`) are precisely elements `x` such that `d • x`
is a fundamental gap of `S`. -/
theorem IsCSemigroup.mem_cFundamentalGaps_nsmulQuotient_iff {S C : AddSubmonoid (Fin p → ℕ)}
    (hCS : S.IsCSemigroup C) {d : ℕ} (hd : 0 < d) {x : Fin p → ℕ} :
    x ∈ (S.nsmulQuotient d).cFundamentalGaps C ↔ d • x ∈ S.cFundamentalGaps C := by
  simp only [mem_cFundamentalGaps_iff, mem_cGaps_iff, mem_nsmulQuotient_iff]
  constructor
  · rintro ⟨⟨hxC, hxS⟩, h2, h3⟩
    exact ⟨⟨C.nsmul_mem hxC d, hxS⟩, by rwa [nsmul_left_comm], by rwa [nsmul_left_comm]⟩
  · rintro ⟨⟨hdxC, hdxS⟩, h2, h3⟩
    have hxC : x ∈ C := by
      rcases hCS.isPosIntCone.nsmulSaturated hdxC with h0 | hxC
      · exact absurd h0 hd.ne'
      · exact hxC
    exact ⟨⟨hxC, hdxS⟩, by rwa [nsmul_left_comm] at h2, by rwa [nsmul_left_comm] at h3⟩

/-- Apéry set of `S.nsmulQuotient d` (`0 < d`) relative to `v` corresponds to elements `x` whose
multiple `d • x` lies in `S.cAperySet C (d • v)`. -/
theorem IsCSemigroup.mem_cAperySet_nsmulQuotient_iff {S C : AddSubmonoid (Fin p → ℕ)}
    (hCS : S.IsCSemigroup C) {d : ℕ} (hd : 0 < d) {v x : Fin p → ℕ} :
    x ∈ (S.nsmulQuotient d).cAperySet C v ↔ d • x ∈ S.cAperySet C (d • v) := by
  simp only [mem_cAperySet_iff, mem_nsmulQuotient_iff, mem_cGaps_iff]
  constructor
  · rintro ⟨hdxS, h, ⟨hhC, hhS⟩, rfl⟩
    exact ⟨hdxS, d • h, ⟨C.nsmul_mem hhC d, hhS⟩, (smul_add d v h).symm⟩
  · rintro ⟨hdxS, h', ⟨hh'C, hh'S⟩, hsum⟩
    have hvle : ∀ i, v i ≤ x i := fun i ↦ by
      have hi := congr_fun hsum i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
      exact Nat.le_of_mul_le_mul_left (by omega : d * v i ≤ d * x i) hd
    have hmul : d • (fun i ↦ x i - v i) = h' := by
      ext i
      have hi := congr_fun hsum i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      have := hvle i
      rw [Nat.mul_sub_left_distrib]; omega
    refine ⟨hdxS, fun i ↦ x i - v i, ⟨?_, fun hmem ↦ hh'S (hmul ▸ hmem)⟩,
      funext fun i ↦ by simp [hvle i]⟩
    rcases hCS.isPosIntCone.nsmulSaturated (hmul ▸ hh'C) with h0 | hhC
    · exact absurd h0 hd.ne'
    · exact hhC

end GapInvariants

section FrobeniusElem

variable {p : ℕ}

/-- The Frobenius element of `S` in `C` with respect to a monomial order
`m : MonomialOrder (Fin p)`, defined as the `m`-maximum of `S.cGaps C` when `S.cGaps C` is
finite and nonempty, and `0` otherwise. -/
noncomputable def frobeniusElem (S : AddSubmonoid (Fin p → ℕ)) (m : MonomialOrder (Fin p))
    (C : AddSubmonoid (Fin p → ℕ)) : Fin p → ℕ :=
  @dite (Fin p → ℕ) ((S.cGaps C).Finite ∧ (S.cGaps C).Nonempty) (Classical.propDecidable _)
    (fun h ↦ (m.piAddEquivSyn).symm ((h.1.toFinset.image m.piAddEquivSyn).max'
      (by obtain ⟨x, hx⟩ := h.2
          exact ⟨m.piAddEquivSyn x, Finset.mem_image_of_mem _ (h.1.mem_toFinset.mpr hx)⟩)))
    (fun _ ↦ 0)

/-- Definitional unfolding of `AddSubmonoid.frobeniusElem`. -/
lemma frobeniusElem_def (S : AddSubmonoid (Fin p → ℕ)) (m : MonomialOrder (Fin p))
    (C : AddSubmonoid (Fin p → ℕ)) :
    S.frobeniusElem m C =
      @dite (Fin p → ℕ) ((S.cGaps C).Finite ∧ (S.cGaps C).Nonempty) (Classical.propDecidable _)
        (fun h ↦ (m.piAddEquivSyn).symm ((h.1.toFinset.image m.piAddEquivSyn).max'
          (by obtain ⟨x, hx⟩ := h.2
              exact ⟨m.piAddEquivSyn x, Finset.mem_image_of_mem _ (h.1.mem_toFinset.mpr hx)⟩)))
        (fun _ ↦ 0) := rfl

/-- Outside the finite nonempty gap regime, `frobeniusElem` defaults to `0`. -/
lemma frobeniusElem_of_not {S C : AddSubmonoid (Fin p → ℕ)} (m : MonomialOrder (Fin p))
    (h : ¬ ((S.cGaps C).Finite ∧ (S.cGaps C).Nonempty)) : S.frobeniusElem m C = 0 := by
  rw [frobeniusElem_def, dite_eq_right_of_eq_false (eq_false h)]

/-- When `S.cGaps C` is finite and nonempty, `S.frobeniusElem m C` belongs to `S.cGaps C`. -/
theorem frobeniusElem_mem_cGaps {S C : AddSubmonoid (Fin p → ℕ)} (m : MonomialOrder (Fin p))
    (hfin : (S.cGaps C).Finite) (hne : (S.cGaps C).Nonempty) :
    S.frobeniusElem m C ∈ S.cGaps C := by
  have h : (S.cGaps C).Finite ∧ (S.cGaps C).Nonempty := ⟨hfin, hne⟩
  rw [frobeniusElem_def, dite_eq_left_of_eq_true (eq_true h)]
  set img := h.1.toFinset.image m.piAddEquivSyn
  have himg_ne : img.Nonempty := by
    obtain ⟨x, hx⟩ := h.2
    exact ⟨m.piAddEquivSyn x, Finset.mem_image_of_mem _ (h.1.mem_toFinset.mpr hx)⟩
  obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp (Finset.max'_mem img himg_ne)
  have hsymm : (m.piAddEquivSyn).symm (img.max' himg_ne) = y := by
    rw [← hy_eq, AddEquiv.symm_apply_apply]
  exact hsymm ▸ h.1.mem_toFinset.mp hy

/-- Every gap in `S.cGaps C` is at most `S.frobeniusElem m C` under `m.piAddEquivSyn`. -/
theorem le_frobeniusElem_of_mem_cGaps {S C : AddSubmonoid (Fin p → ℕ)}
    (m : MonomialOrder (Fin p)) (hfin : (S.cGaps C).Finite) {x : Fin p → ℕ}
    (hx : x ∈ S.cGaps C) :
    m.piAddEquivSyn x ≤ m.piAddEquivSyn (S.frobeniusElem m C) := by
  have h : (S.cGaps C).Finite ∧ (S.cGaps C).Nonempty := ⟨hfin, ⟨x, hx⟩⟩
  rw [frobeniusElem_def, dite_eq_left_of_eq_true (eq_true h), AddEquiv.apply_symm_apply]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (h.1.mem_toFinset.mpr hx))

/-- When `S ≤ C` and `S.cGaps C` is finite and nonempty, `S.frobeniusElem m C` is a
pseudo-Frobenius element of `S`. -/
theorem frobeniusElem_mem_cPseudoFrobenius {S C : AddSubmonoid (Fin p → ℕ)}
    (m : MonomialOrder (Fin p)) (hSC : S ≤ C) (hfin : (S.cGaps C).Finite)
    (hne : (S.cGaps C).Nonempty) :
    S.frobeniusElem m C ∈ S.cPseudoFrobenius C := by
  have hf_gap := frobeniusElem_mem_cGaps m hfin hne
  refine ⟨hf_gap, fun s hs hs0 ↦ ?_⟩
  by_contra hnot
  exact absurd (le_frobeniusElem_of_mem_cGaps m hfin ⟨C.add_mem hf_gap.1 (hSC hs), hnot⟩)
    (not_le_of_gt (m.piAddEquivSyn_lt_add_right (S.frobeniusElem m C) hs0))

/-- When `S ≤ C` and `S.cGaps C` is finite and nonempty, `S.frobeniusElem m C` is a fundamental
gap of `S`. -/
theorem frobeniusElem_mem_cFundamentalGaps {S C : AddSubmonoid (Fin p → ℕ)}
    (m : MonomialOrder (Fin p)) (_ : S ≤ C) (hfin : (S.cGaps C).Finite)
    (hne : (S.cGaps C).Nonempty) :
    S.frobeniusElem m C ∈ S.cFundamentalGaps C := by
  have hf_gap := frobeniusElem_mem_cGaps m hfin hne
  have hf0 : S.frobeniusElem m C ≠ 0 := fun h0 ↦ hf_gap.2 (h0 ▸ S.zero_mem)
  refine ⟨hf_gap, ?_, ?_⟩
  · by_contra h2
    have hle := le_frobeniusElem_of_mem_cGaps m hfin ⟨C.nsmul_mem hf_gap.1 2, h2⟩
    rw [two_nsmul] at hle
    exact absurd hle (not_le_of_gt (m.piAddEquivSyn_lt_add_right (S.frobeniusElem m C) hf0))
  · by_contra h3
    have hle := le_frobeniusElem_of_mem_cGaps m hfin ⟨C.nsmul_mem hf_gap.1 3, h3⟩
    have h2ne : 2 • S.frobeniusElem m C ≠ 0 := fun h0 ↦ hf0 (funext fun i ↦ by
      have hi : 2 * S.frobeniusElem m C i = 0 := by simpa [Pi.smul_apply] using congr_fun h0 i
      change S.frobeniusElem m C i = 0
      omega)
    have h3eq : 3 • S.frobeniusElem m C = S.frobeniusElem m C + 2 • S.frobeniusElem m C := by
      module
    rw [h3eq] at hle
    exact absurd hle (not_le_of_gt (m.piAddEquivSyn_lt_add_right (S.frobeniusElem m C) h2ne))

/-- `S.frobeniusElem m C` is the maximum element of `S.cPseudoFrobenius C` with respect to `m`. -/
theorem frobeniusElem_eq_max_cPseudoFrobenius {S C : AddSubmonoid (Fin p → ℕ)}
    (m : MonomialOrder (Fin p)) (hSC : S ≤ C) (hfin : (S.cGaps C).Finite)
    (hne : (S.cGaps C).Nonempty) {f : Fin p → ℕ} (hfPF : f ∈ S.cPseudoFrobenius C)
    (hfmax : ∀ x ∈ S.cPseudoFrobenius C, m.piAddEquivSyn x ≤ m.piAddEquivSyn f) :
    f = S.frobeniusElem m C :=
  m.piAddEquivSyn.injective <| le_antisymm
    (le_frobeniusElem_of_mem_cGaps m hfin (cPseudoFrobenius_subset_cGaps S C hfPF))
    (hfmax (S.frobeniusElem m C) (frobeniusElem_mem_cPseudoFrobenius m hSC hfin hne))

/-- If `S.IsCSemigroup C` and `S < C`, then `S.cGaps C` is nonempty. -/
theorem IsCSemigroup.cGaps_nonempty_of_lt {S C : AddSubmonoid (Fin p → ℕ)}
    (_ : S.IsCSemigroup C) (hlt : S < C) : (S.cGaps C).Nonempty := by
  obtain ⟨x, hxC, hxS⟩ := IsConcreteLE.exists_of_lt hlt
  exact ⟨x, hxC, hxS⟩

/-- If `S` is a `𝒞`-semigroup with `S < C` whose Frobenius element has all even coordinates, then
the Frobenius element of `S.nsmulQuotient 2` is `fun i ↦ S.frobeniusElem m C i / 2`. -/
theorem IsCSemigroup.frobeniusElem_nsmulQuotient_two {S C : AddSubmonoid (Fin p → ℕ)}
    (m : MonomialOrder (Fin p)) (hCS : S.IsCSemigroup C) (hlt : S < C)
    (heven : ∀ i, 2 ∣ S.frobeniusElem m C i) :
    (S.nsmulQuotient 2).frobeniusElem m C = fun i ↦ S.frobeniusElem m C i / 2 := by
  let h : Fin p → ℕ := fun i ↦ S.frobeniusElem m C i / 2
  have h2h : 2 • h = S.frobeniusElem m C := funext fun i ↦ by
    simpa only [Pi.smul_apply, smul_eq_mul, h] using Nat.mul_div_cancel' (heven i)
  have hf_gap := frobeniusElem_mem_cGaps m hCS.finite_sdiff (hCS.cGaps_nonempty_of_lt hlt)
  have hhC : h ∈ C := by
    rcases hCS.isPosIntCone.nsmulSaturated (h2h ▸ hf_gap.1) with h0 | hhC
    · exact absurd h0 (by decide)
    · exact hhC
  have hh_gap : h ∈ (S.nsmulQuotient 2).cGaps C :=
    ⟨hhC, fun hhS ↦ hf_gap.2 (by simpa [h2h] using mem_nsmulQuotient_iff.mp hhS)⟩
  have hCS2 := hCS.nsmulQuotient (by decide : 0 < 2)
  have hf2_gap := frobeniusElem_mem_cGaps m hCS2.finite_sdiff ⟨h, hh_gap⟩
  have hle1 := le_frobeniusElem_of_mem_cGaps m hCS2.finite_sdiff hh_gap
  have h2f2_gap : 2 • (S.nsmulQuotient 2).frobeniusElem m C ∈ S.cGaps C :=
    ⟨C.nsmul_mem hf2_gap.1 2, fun hmem ↦ hf2_gap.2 (mem_nsmulQuotient_iff.mpr hmem)⟩
  have hle2' : m.piAddEquivSyn (2 • (S.nsmulQuotient 2).frobeniusElem m C) ≤
      m.piAddEquivSyn (2 • h) :=
    h2h ▸ le_frobeniusElem_of_mem_cGaps m hCS.finite_sdiff h2f2_gap
  have hle2 : m.piAddEquivSyn ((S.nsmulQuotient 2).frobeniusElem m C) ≤ m.piAddEquivSyn h := by
    have hmul : 2 • m.piAddEquivSyn ((S.nsmulQuotient 2).frobeniusElem m C) ≤
        2 • m.piAddEquivSyn h := by simpa only [map_nsmul] using hle2'
    rw [two_nsmul, two_nsmul] at hmul
    by_contra hlt'; push Not at hlt'
    exact absurd (add_lt_add hlt' hlt') (not_lt_of_ge hmul)
  exact m.piAddEquivSyn.injective (le_antisymm hle2 hle1)

end FrobeniusElem

section SymmetryAndIrreducibility

variable {p : ℕ}

/-- A submonoid `S` is *`𝒞`-irreducible* relative to `C` if `S < C` and `S` cannot be written as
the intersection `T₁ ⊓ T₂` of two `𝒞`-semigroups strictly containing `S`. -/
def IsCIrreducible (S C : AddSubmonoid (Fin p → ℕ)) : Prop :=
  S < C ∧ ∀ T₁ T₂, T₁.IsCSemigroup C → T₂.IsCSemigroup C → S < T₁ → S < T₂ → T₁ ⊓ T₂ ≠ S

/-- Definitional unfolding of `AddSubmonoid.IsCIrreducible`. -/
lemma isCIrreducible_def (S C : AddSubmonoid (Fin p → ℕ)) :
    S.IsCIrreducible C ↔
      S < C ∧ ∀ T₁ T₂, T₁.IsCSemigroup C → T₂.IsCSemigroup C → S < T₁ → S < T₂ → T₁ ⊓ T₂ ≠ S :=
  Iff.rfl

/-- Characterization of `AddSubmonoid.IsCIrreducible`. -/
@[grind =]
lemma isCIrreducible_iff {S C : AddSubmonoid (Fin p → ℕ)} :
    S.IsCIrreducible C ↔
      S < C ∧ ∀ T₁ T₂, T₁.IsCSemigroup C → T₂.IsCSemigroup C → S < T₁ → S < T₂ → T₁ ⊓ T₂ ≠ S :=
  Iff.rfl

/-- A submonoid `S` is *`𝒞`-symmetric* (with respect to `m` and `C`) if `S < C` and
`S.cPseudoFrobenius C = {S.frobeniusElem m C}`. -/
def IsCSymmetric (S : AddSubmonoid (Fin p → ℕ)) (m : MonomialOrder (Fin p))
    (C : AddSubmonoid (Fin p → ℕ)) : Prop :=
  S < C ∧ S.cPseudoFrobenius C = {S.frobeniusElem m C}

/-- Definitional unfolding of `AddSubmonoid.IsCSymmetric`. -/
lemma isCSymmetric_def (S : AddSubmonoid (Fin p → ℕ)) (m : MonomialOrder (Fin p))
    (C : AddSubmonoid (Fin p → ℕ)) :
    S.IsCSymmetric m C ↔ S < C ∧ S.cPseudoFrobenius C = {S.frobeniusElem m C} := Iff.rfl

/-- Characterization of `AddSubmonoid.IsCSymmetric`. -/
@[grind =]
lemma isCSymmetric_iff {S C : AddSubmonoid (Fin p → ℕ)} {m : MonomialOrder (Fin p)} :
    S.IsCSymmetric m C ↔ S < C ∧ S.cPseudoFrobenius C = {S.frobeniusElem m C} := Iff.rfl

/-- A submonoid `S` is *`𝒞`-pseudo-symmetric* (with respect to `m` and `C`) if `S < C`, every
coordinate of `S.frobeniusElem m C` is even, and
`S.cPseudoFrobenius C = {S.frobeniusElem m C, fun i ↦ S.frobeniusElem m C i / 2}`. -/
def IsCPseudoSymmetric (S : AddSubmonoid (Fin p → ℕ)) (m : MonomialOrder (Fin p))
    (C : AddSubmonoid (Fin p → ℕ)) : Prop :=
  S < C ∧ (∀ i, 2 ∣ S.frobeniusElem m C i) ∧
    S.cPseudoFrobenius C = {S.frobeniusElem m C, fun i ↦ S.frobeniusElem m C i / 2}

/-- Definitional unfolding of `AddSubmonoid.IsCPseudoSymmetric`. -/
lemma isCPseudoSymmetric_def (S : AddSubmonoid (Fin p → ℕ)) (m : MonomialOrder (Fin p))
    (C : AddSubmonoid (Fin p → ℕ)) :
    S.IsCPseudoSymmetric m C ↔
      S < C ∧ (∀ i, 2 ∣ S.frobeniusElem m C i) ∧
        S.cPseudoFrobenius C = {S.frobeniusElem m C, fun i ↦ S.frobeniusElem m C i / 2} :=
  Iff.rfl

/-- Characterization of `AddSubmonoid.IsCPseudoSymmetric`. -/
@[grind =]
lemma isCPseudoSymmetric_iff {S C : AddSubmonoid (Fin p → ℕ)} {m : MonomialOrder (Fin p)} :
    S.IsCPseudoSymmetric m C ↔
      S < C ∧ (∀ i, 2 ∣ S.frobeniusElem m C i) ∧
        S.cPseudoFrobenius C = {S.frobeniusElem m C, fun i ↦ S.frobeniusElem m C i / 2} :=
  Iff.rfl

/-- For a `𝒞`-semigroup `S` and `x ∈ C`, `x ∉ S` if and only if there exist
`f ∈ S.cPseudoFrobenius C` and `s ∈ S` such that `x + s = f`. -/
theorem IsCSemigroup.mem_cGaps_iff_exists_cPseudoFrobenius {S C : AddSubmonoid (Fin p → ℕ)}
    (hCS : S.IsCSemigroup C) {x : Fin p → ℕ} (hxC : x ∈ C) :
    x ∉ S ↔ ∃ f ∈ S.cPseudoFrobenius C, ∃ s ∈ S, x + s = f := by
  classical
  constructor
  · intro hxS
    let A : Set (Fin p → ℕ) := {y ∈ S.cGaps C | ∃ s ∈ S, x + s = y}
    have hAfin : A.Finite := hCS.finite_sdiff.subset fun y hy ↦ hy.1
    let weight : (Fin p → ℕ) → ℕ := fun y ↦ ∑ i : Fin p, y i
    obtain ⟨f, hfA, hfmax⟩ := Finset.exists_max_image hAfin.toFinset weight
      ⟨x, hAfin.mem_toFinset.mpr ⟨⟨hxC, hxS⟩, 0, S.zero_mem, add_zero x⟩⟩
    have hfA' : f ∈ A := hAfin.mem_toFinset.mp hfA
    refine ⟨f, ⟨hfA'.1, fun t htS ht0 ↦ ?_⟩, hfA'.2⟩
    by_contra hft
    obtain ⟨s, hsS, hxs⟩ := hfA'.2
    have hle := hfmax (f + t) (hAfin.mem_toFinset.mpr
      ⟨⟨C.add_mem hfA'.1.1 (hCS.le htS), hft⟩, s + t, S.add_mem hsS htS, by rw [← add_assoc, hxs]⟩)
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin p, t i₀ ≠ 0 := by
      by_contra! hall; exact ht0 (funext hall)
    have hlt : weight f < weight (f + t) := by
      dsimp only [weight]
      have hsum : (∑ i : Fin p, (f + t) i) = (∑ i : Fin p, f i) + ∑ i : Fin p, t i := by
        simp [Finset.sum_add_distrib]
      have hpos : 0 < ∑ i : Fin p, t i :=
        Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i₀, Finset.mem_univ i₀, Nat.pos_of_ne_zero hi₀⟩
      omega
    exact absurd hle (not_le_of_gt hlt)
  · rintro ⟨f, hfPF, s, hsS, rfl⟩ hxS
    exact hfPF.1.2 (S.add_mem hxS hsS)

/-- A `𝒞`-semigroup `S` with `S < C` is `𝒞`-symmetric with respect to `m` if and only if for
every `x ∈ C`, `x ∈ S ↔ ¬ ∃ s ∈ S, x + s = S.frobeniusElem m C`. -/
theorem IsCSemigroup.isCSymmetric_iff {S C : AddSubmonoid (Fin p → ℕ)}
    (m : MonomialOrder (Fin p)) (hCS : S.IsCSemigroup C) (hlt : S < C) :
    S.IsCSymmetric m C ↔ ∀ x ∈ C, (x ∈ S ↔ ¬ ∃ s ∈ S, x + s = S.frobeniusElem m C) := by
  have hne := hCS.cGaps_nonempty_of_lt hlt
  have hfPF := frobeniusElem_mem_cPseudoFrobenius m hCS.le hCS.finite_sdiff hne
  constructor
  · intro hsym x hxC
    rw [AddSubmonoid.isCSymmetric_iff] at hsym
    have hnot := hCS.mem_cGaps_iff_exists_cPseudoFrobenius hxC
    rw [hsym.2] at hnot
    simp only [Set.mem_singleton_iff, exists_eq_left] at hnot
    exact (not_iff_comm.mp hnot).symm
  · intro h
    refine ⟨hlt, Set.Subset.antisymm (fun g hgPF ↦ ?_) (Set.singleton_subset_iff.mpr hfPF)⟩
    have hg_gap := cPseudoFrobenius_subset_cGaps S C hgPF
    have hex : ∃ s ∈ S, g + s = S.frobeniusElem m C := by
      by_contra hno
      exact hg_gap.2 ((h g hg_gap.1).mpr hno)
    obtain ⟨s, hsS, hgs⟩ := hex
    by_cases hs0 : s = 0
    · simpa [hs0] using hgs
    · exact absurd (hgs ▸ hgPF.2 s hsS hs0) hfPF.1.2

/-- A `𝒞`-semigroup `S` with `S < C` is `𝒞`-pseudo-symmetric with respect to `m` if and only if
`S.frobeniusElem m C` has all even coordinates and for every `x ∈ C`,
`x ∈ S ↔ (¬ ∃ s ∈ S, x + s = S.frobeniusElem m C) ∧ 2 • x ≠ S.frobeniusElem m C`. -/
theorem IsCSemigroup.isCPseudoSymmetric_iff {S C : AddSubmonoid (Fin p → ℕ)}
    (m : MonomialOrder (Fin p)) (hCS : S.IsCSemigroup C) (hlt : S < C) :
    S.IsCPseudoSymmetric m C ↔
      (∀ i, 2 ∣ S.frobeniusElem m C i) ∧
        ∀ x ∈ C, (x ∈ S ↔ (¬ ∃ s ∈ S, x + s = S.frobeniusElem m C) ∧
          2 • x ≠ S.frobeniusElem m C) := by
  have hne := hCS.cGaps_nonempty_of_lt hlt
  have hf_gap := frobeniusElem_mem_cGaps m hCS.finite_sdiff hne
  have hfPF := frobeniusElem_mem_cPseudoFrobenius m hCS.le hCS.finite_sdiff hne
  set f := S.frobeniusElem m C
  let half : Fin p → ℕ := fun i ↦ f i / 2
  constructor
  · rintro ⟨_, h2, hPF⟩
    have h2half : 2 • half = f := funext fun i ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul, half] using Nat.mul_div_cancel' (h2 i)
    have hhalfPF : half ∈ S.cPseudoFrobenius C := by rw [hPF]; exact Or.inr rfl
    refine ⟨h2, fun x hxC ↦ ⟨fun hxS ↦ ⟨?_, ?_⟩, fun ⟨hno, hne2⟩ ↦ ?_⟩⟩
    · rintro ⟨s, hsS, hxs⟩; exact hf_gap.2 (hxs ▸ S.add_mem hxS hsS)
    · intro h2x
      have hhalf_eq : x = half := funext fun i ↦ by
        have hi : 2 * x i = 2 * half i := by simpa using congr_fun (h2x.trans h2half.symm) i
        omega
      exact hhalfPF.1.2 (hhalf_eq ▸ hxS)
    · by_contra hxS
      have hex := (hCS.mem_cGaps_iff_exists_cPseudoFrobenius hxC).mp hxS
      rw [hPF] at hex
      rcases hex with ⟨g, rfl | rfl, s, hsS, hxs⟩
      · exact hno ⟨s, hsS, hxs⟩
      · by_cases hs0 : s = 0
        · exact hne2 (by
            change x + s = half at hxs
            rw [hs0, add_zero] at hxs
            rw [hxs, h2half])
        · refine hno ⟨half + s, hhalfPF.2 s hsS hs0, ?_⟩
          calc
            x + (half + s) = (x + s) + half := by abel
            _ = half + half := by rw [hxs]
            _ = f := by rw [← two_nsmul, h2half]
  · rintro ⟨h2, h⟩
    have h2half : 2 • half = f := funext fun i ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul, half] using Nat.mul_div_cancel' (h2 i)
    have hhalfC : half ∈ C := by
      rcases hCS.isPosIntCone.nsmulSaturated (h2half ▸ hf_gap.1) with h0 | hhC
      · exact absurd h0 (by decide)
      · exact hhC
    have hhalf_notS : half ∉ S := fun hmem ↦ ((h half hhalfC).mp hmem).2 h2half
    have hhalfPF : half ∈ S.cPseudoFrobenius C := by
      refine ⟨⟨hhalfC, hhalf_notS⟩, fun s hsS hs0 ↦ ?_⟩
      refine (h (half + s) (C.add_mem hhalfC (hCS.le hsS))).mpr ⟨?_, ?_⟩
      · rintro ⟨t, htS, hst⟩
        have hst' : half + (s + t) = half + half := by
          calc
            half + (s + t) = half + s + t := by abel
            _ = f := hst
            _ = half + half := by rw [← h2half, two_nsmul]
        exact hhalf_notS (add_left_cancel hst' ▸ S.add_mem hsS htS)
      · intro h2hs
        have h2s0 : 2 • s = 0 := add_left_cancel (by
          calc
            f + 2 • s = 2 • half + 2 • s := by rw [h2half]
            _ = 2 • (half + s) := by rw [nsmul_add]
            _ = f + 0 := by rw [h2hs, add_zero])
        exact hs0 (funext fun i ↦ by
          have hi : 2 * s i = 0 := by simpa [Pi.smul_apply] using congr_fun h2s0 i
          change s i = 0
          omega)
    refine ⟨hlt, h2, Set.Subset.antisymm (fun g hgPF ↦ ?_) ?_⟩
    · have hg_gap := cPseudoFrobenius_subset_cGaps S C hgPF
      have hdisj : (∃ s ∈ S, g + s = f) ∨ 2 • g = f := by
        by_contra hboth; rw [not_or] at hboth
        exact hg_gap.2 ((h g hg_gap.1).mpr hboth)
      rcases hdisj with ⟨s, hsS, hgs⟩ | h2g
      · by_cases hs0 : s = 0
        · exact Or.inl (by simpa [hs0] using hgs)
        · exact absurd (hgs ▸ hgPF.2 s hsS hs0) hf_gap.2
      · refine Or.inr (funext fun i ↦ ?_)
        have hi : 2 * g i = 2 * half i := by simpa using congr_fun (h2g.trans h2half.symm) i
        change g i = half i
        omega
    · rintro x (rfl | rfl)
      · exact hfPF
      · exact hhalfPF

private lemma mem_closure_insert_iff {M : Type*} [AddCommMonoid M] {S : AddSubmonoid M} {x z : M} :
    z ∈ closure (insert x (S : Set M)) ↔ ∃ (k : ℕ) (s : M), s ∈ S ∧ s + k • x = z := by
  constructor
  · intro hz
    induction hz using closure_induction with
    | mem y hy =>
      rcases hy with rfl | hyS
      · exact ⟨1, 0, S.zero_mem, by simp⟩
      · exact ⟨0, y, hyS, by simp⟩
    | zero => exact ⟨0, 0, S.zero_mem, by simp⟩
    | add a b _ _ iha ihb =>
      obtain ⟨k₁, s₁, hs₁, ha⟩ := iha; obtain ⟨k₂, s₂, hs₂, hb⟩ := ihb
      exact ⟨k₁ + k₂, s₁ + s₂, S.add_mem hs₁ hs₂, by rw [← ha, ← hb, add_nsmul]; abel⟩
  · rintro ⟨k, s, hsS, rfl⟩
    exact add_mem (subset_closure (Or.inr hsS)) (nsmul_mem (subset_closure (Or.inl rfl)) k)

private lemma exists_gap_witness_of_not_sym_not_psym {p : ℕ} {S C : AddSubmonoid (Fin p → ℕ)}
    (m : MonomialOrder (Fin p)) (hCS : S.IsCSemigroup C) (hlt : S < C)
    (hnotSym : ¬ S.IsCSymmetric m C) (hnotPsym : ¬ S.IsCPseudoSymmetric m C) :
    ∃ x ∈ S.cGaps C, (¬ ∃ s ∈ S, x + s = S.frobeniusElem m C) ∧
      2 • x ≠ S.frobeniusElem m C := by
  have hf_gap := frobeniusElem_mem_cGaps m hCS.finite_sdiff (hCS.cGaps_nonempty_of_lt hlt)
  set f := S.frobeniusElem m C
  by_cases h2 : ∀ i, 2 ∣ f i
  · have hnot : ¬ ∀ x ∈ C, (x ∈ S ↔ (¬ ∃ s ∈ S, x + s = f) ∧ 2 • x ≠ f) := fun hall ↦
      hnotPsym ((hCS.isCPseudoSymmetric_iff m hlt).mpr ⟨h2, hall⟩)
    simp only [not_forall] at hnot
    obtain ⟨x, hxC, hxiff⟩ := hnot
    have hx_notS : x ∉ S := fun hxS ↦ hxiff (iff_of_true hxS
      ⟨fun ⟨s, hsS, hxs⟩ ↦ hf_gap.2 (hxs ▸ S.add_mem hxS hsS),
       fun h2x ↦ hf_gap.2 (h2x ▸ S.nsmul_mem hxS 2)⟩)
    have hcond : (¬ ∃ s ∈ S, x + s = f) ∧ 2 • x ≠ f := by
      by_contra hno
      exact hxiff (iff_of_false hx_notS hno)
    exact ⟨x, ⟨hxC, hx_notS⟩, hcond⟩
  · have hnot : ¬ ∀ x ∈ C, (x ∈ S ↔ ¬ ∃ s ∈ S, x + s = f) := fun hall ↦
      hnotSym ((hCS.isCSymmetric_iff m hlt).mpr hall)
    simp only [not_forall] at hnot
    obtain ⟨x, hxC, hxiff⟩ := hnot
    have hx_notS : x ∉ S := fun hxS ↦ hxiff (iff_of_true hxS
      (fun ⟨s, hsS, hxs⟩ ↦ hf_gap.2 (hxs ▸ S.add_mem hxS hsS)))
    have hno : ¬ ∃ s ∈ S, x + s = f := by
      intro hne_no
      exact hxiff (iff_of_false hx_notS (not_not_intro hne_no))
    have hne2 : 2 • x ≠ f := fun h2x ↦ h2 fun i ↦ by
      have hi : 2 * x i = f i := by simpa using congr_fun h2x i
      exact ⟨x i, hi.symm⟩
    exact ⟨x, ⟨hxC, hx_notS⟩, hno, hne2⟩

/-- **Characterization of irreducible `𝒞`-semigroups**: a `𝒞`-semigroup `S` with `S < C` is
`𝒞`-irreducible if and only if it is either `𝒞`-symmetric or `𝒞`-pseudo-symmetric with respect
to any monomial order `m : MonomialOrder (Fin p)`. -/
theorem IsCSemigroup.isCIrreducible_iff_isCSymmetric_or_isCPseudoSymmetric
    {S C : AddSubmonoid (Fin p → ℕ)} (m : MonomialOrder (Fin p)) (hCS : S.IsCSemigroup C)
    (hlt : S < C) :
    S.IsCIrreducible C ↔ S.IsCSymmetric m C ∨ S.IsCPseudoSymmetric m C := by
  classical
  have hne := hCS.cGaps_nonempty_of_lt hlt
  have hf_gap := frobeniusElem_mem_cGaps m hCS.finite_sdiff hne
  have hfPF := frobeniusElem_mem_cPseudoFrobenius m hCS.le hCS.finite_sdiff hne
  set f := S.frobeniusElem m C
  constructor
  · intro hirr
    by_contra hneither
    rw [not_or] at hneither
    let B : Set (Fin p → ℕ) := {x ∈ S.cGaps C | (¬ ∃ s ∈ S, x + s = f) ∧ 2 • x ≠ f}
    have hBne : B.Nonempty := exists_gap_witness_of_not_sym_not_psym m hCS hlt hneither.1 hneither.2
    have hBfin : B.Finite := hCS.finite_sdiff.subset fun _ hy ↦ hy.1
    obtain ⟨x, hxB_fin, hxmax⟩ :=
      Finset.exists_max_image hBfin.toFinset m.piAddEquivSyn
        (by simpa [Set.Finite.toFinset_nonempty])
    have hxB : x ∈ B := hBfin.mem_toFinset.mp hxB_fin
    let T₁ : AddSubmonoid (Fin p → ℕ) := closure (insert f (S : Set (Fin p → ℕ)))
    let T₂ : AddSubmonoid (Fin p → ℕ) := closure (insert x (S : Set (Fin p → ℕ)))
    have hT₁_mem : ∀ z, z ∈ T₁ ↔ z = f ∨ z ∈ S := by
      intro z
      rw [mem_closure_insert_iff]
      constructor
      · rintro ⟨k, s, hsS, rfl⟩
        rcases k with _ | _ | k
        · exact Or.inr (by simpa using hsS)
        · by_cases hs0 : s = 0
          · exact Or.inl (by simp [hs0])
          · exact Or.inr (by rw [one_nsmul, add_comm]; exact hfPF.2 s hsS hs0)
        · have hfund := frobeniusElem_mem_cFundamentalGaps m hCS.le hCS.finite_sdiff hne
          have hpow : ∀ n : ℕ, 2 ≤ n → n • f ∈ S := by
            intro n hn
            induction n using Nat.strong_induction_on with
            | _ n ihn =>
              rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | hn4
              · exact hfund.2.1
              · exact hfund.2.2
              · have heq : n • f = (n - 2) • f + 2 • f := by
                  rw [← add_nsmul, Nat.sub_add_cancel (by omega)]
                exact heq ▸ S.add_mem (ihn (n - 2) (by omega) (by omega)) hfund.2.1
          exact Or.inr (S.add_mem hsS (hpow (k + 2) (by omega)))
      · rintro (rfl | hzS)
        · exact ⟨1, 0, S.zero_mem, by simp⟩
        · exact ⟨0, z, hzS, by simp⟩
    have hT₁_CS : T₁.IsCSemigroup C :=
      ⟨hCS.isPosIntCone, closure_le.mpr (by rintro y (rfl | hyS); exacts [hf_gap.1, hCS.le hyS]),
        hCS.finite_sdiff.subset (Set.sdiff_subset_sdiff_right fun y hyS ↦
          subset_closure (Or.inr hyS))⟩
    have hT₂_CS : T₂.IsCSemigroup C :=
      ⟨hCS.isPosIntCone, closure_le.mpr (by rintro y (rfl | hyS); exacts [hxB.1.1, hCS.le hyS]),
        hCS.finite_sdiff.subset (Set.sdiff_subset_sdiff_right fun y hyS ↦
          subset_closure (Or.inr hyS))⟩
    have hST₁ : S < T₁ := lt_of_le_of_ne (fun _ hy ↦ subset_closure (Or.inr hy)) fun hEq ↦
      hf_gap.2 (hEq ▸ subset_closure (Or.inl rfl))
    have hST₂ : S < T₂ := lt_of_le_of_ne (fun _ hy ↦ subset_closure (Or.inr hy)) fun hEq ↦
      hxB.1.2 (hEq ▸ subset_closure (Or.inl rfl))
    have hf_notT₂ : f ∉ T₂ := by
      intro hfT₂
      let K : Set ℕ := {k : ℕ | ∃ s ∈ S, s + k • x = f}
      have hKne : K.Nonempty := mem_closure_insert_iff.mp hfT₂
      obtain ⟨k, hk_min, s, hsS, hsk⟩ :
          ∃ k : ℕ, (∀ m < k, m ∉ K) ∧ ∃ s ∈ S, s + k • x = f :=
        ⟨Nat.find hKne, fun m hm ↦ Nat.find_min hKne hm, Nat.find_spec hKne⟩
      have hx0 : x ≠ 0 := fun h0 ↦ hxB.1.2 (h0 ▸ S.zero_mem)
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | rfl | hk3
      · rw [zero_nsmul, add_zero] at hsk; exact hf_gap.2 (hsk ▸ hsS)
      · rw [one_nsmul, add_comm] at hsk; exact hxB.2.1 ⟨s, hsS, hsk⟩
      · by_cases hs0 : s = 0
        · rw [hs0, zero_add] at hsk; exact hxB.2.2 hsk
        · have hk2_ge : 2 ≤ 2 := le_rfl
          let y := s + (2 - 1) • x
          have hyC : y ∈ C := C.add_mem (hCS.le hsS) (C.nsmul_mem hxB.1.1 (2 - 1))
          have hyS : y ∉ S := fun hyS ↦ hxB.2.1 ⟨y, hyS, by
            dsimp [y]; rw [← hsk, two_nsmul]; abel⟩
          have hnz : s + (2 - 2) • x ≠ 0 := by simpa using hs0
          have hxy_lt : m.piAddEquivSyn x < m.piAddEquivSyn y := by
            have hy_eq : y = x + s := by dsimp [y]; simp [add_comm]
            rw [hy_eq]; exact m.piAddEquivSyn_lt_add_right x hs0
          have hy_notB : y ∉ B := fun hyB ↦
            absurd (hxmax y (hBfin.mem_toFinset.mpr hyB)) (not_le_of_gt hxy_lt)
          have hdisj : (∃ t ∈ S, y + t = f) ∨ 2 • y = f := by
            simp only [B, Set.mem_ofPred_eq, mem_cGaps_iff, hyC, hyS, not_false_eq_true,
              and_self, true_and, not_and, not_not] at hy_notB
            by_cases h1 : ∃ t ∈ S, y + t = f
            · exact Or.inl h1
            · exact Or.inr (hy_notB h1)
          rcases hdisj with ⟨t, htS, hyt⟩ | h2y
          · exact hk_min 1 (by omega) ⟨s + t, S.add_mem hsS htS, by
              dsimp [y] at hyt; rw [← hyt, one_nsmul]; abel⟩
          · have hy_eq_x : y = x := add_left_cancel (by
              calc
                y + y = 2 • y := (two_nsmul y).symm
                _ = f := h2y
                _ = s + 2 • x := hsk.symm
                _ = y + x := by dsimp [y]; rw [one_nsmul, two_nsmul]; abel)
            exact lt_irrefl _ (hy_eq_x ▸ hxy_lt)
      · have hk2_ge : 2 ≤ k := by omega
        let y := s + (k - 1) • x
        have hyC : y ∈ C := C.add_mem (hCS.le hsS) (C.nsmul_mem hxB.1.1 (k - 1))
        have hyS : y ∉ S := fun hyS ↦ hxB.2.1 ⟨y, hyS, by
          dsimp [y]; rw [← hsk]
          calc
            x + (s + (k - 1) • x) = s + (1 • x + (k - 1) • x) := by rw [one_nsmul]; abel
            _ = s + (1 + (k - 1)) • x := by rw [← add_nsmul]
            _ = s + k • x := by rw [Nat.add_sub_of_le (by omega)]⟩
        have hnz : s + (k - 2) • x ≠ 0 := by
          intro h0
          obtain ⟨i, hi⟩ : ∃ i : Fin p, x i ≠ 0 := by
            by_contra! hall; exact hx0 (funext hall)
          have hi0 : s i + (k - 2) * x i = 0 := by simpa using congr_fun h0 i
          have hmul : (k - 2) * x i = 0 := by omega
          rcases mul_eq_zero.mp hmul with hk2' | hxi0 <;> omega
        have hxy_lt : m.piAddEquivSyn x < m.piAddEquivSyn y := by
          have hy_eq : y = x + (s + (k - 2) • x) := by
            dsimp [y]
            have hk12 : 1 + (k - 2) = k - 1 := by omega
            calc
              s + (k - 1) • x = s + (1 + (k - 2)) • x := by rw [hk12]
              _ = s + (1 • x + (k - 2) • x) := by rw [add_nsmul]
              _ = x + (s + (k - 2) • x) := by rw [one_nsmul]; abel
          rw [hy_eq]
          exact m.piAddEquivSyn_lt_add_right x hnz
        have hy_notB : y ∉ B := fun hyB ↦
          absurd (hxmax y (hBfin.mem_toFinset.mpr hyB)) (not_le_of_gt hxy_lt)
        have hdisj : (∃ t ∈ S, y + t = f) ∨ 2 • y = f := by
          simp only [B, Set.mem_ofPred_eq, mem_cGaps_iff, hyC, hyS, not_false_eq_true, and_self,
            true_and, not_and, not_not] at hy_notB
          by_cases h1 : ∃ t ∈ S, y + t = f
          · exact Or.inl h1
          · exact Or.inr (hy_notB h1)
        rcases hdisj with ⟨t, htS, hyt⟩ | h2y
        · exact hk_min (k - 1) (by omega)
            ⟨s + t, S.add_mem hsS htS, by dsimp [y] at hyt; rw [← hyt]; abel⟩
        · have hy_eq_x : y = x := add_left_cancel (by
            have hk1' : (k - 1) + 1 = k := by omega
            calc
              y + y = 2 • y := (two_nsmul y).symm
              _ = f := h2y
              _ = s + k • x := hsk.symm
              _ = s + ((k - 1) • x + 1 • x) := by rw [← add_nsmul, hk1']
              _ = y + x := by dsimp [y]; rw [one_nsmul]; abel)
          exact lt_irrefl _ (hy_eq_x ▸ hxy_lt)
    have hinter : T₁ ⊓ T₂ = S := by
      refine le_antisymm (fun z ⟨hz1, hz2⟩ ↦ ?_) (le_inf hST₁.le hST₂.le)
      rcases (hT₁_mem z).mp hz1 with rfl | hzS
      · exact absurd hz2 hf_notT₂
      · exact hzS
    exact hirr.2 T₁ T₂ hT₁_CS hT₂_CS hST₁ hST₂ hinter
  · rintro (hsym | hpsym)
    · refine ⟨hlt, fun T₁ T₂ hT₁ hT₂ hST₁ hST₂ hEq ↦ ?_⟩
      obtain ⟨x₁, hx₁T₁, hx₁S⟩ := IsConcreteLE.exists_of_lt hST₁
      obtain ⟨x₂, hx₂T₂, hx₂S⟩ := IsConcreteLE.exists_of_lt hST₂
      have hsym' := (hCS.isCSymmetric_iff m hlt).mp hsym
      obtain ⟨s₁, hs₁S, hxs₁⟩ : ∃ s₁ ∈ S, x₁ + s₁ = f := by
        by_contra hno; exact hx₁S ((hsym' x₁ (hT₁.le hx₁T₁)).mpr hno)
      obtain ⟨s₂, hs₂S, hxs₂⟩ : ∃ s₂ ∈ S, x₂ + s₂ = f := by
        by_contra hno; exact hx₂S ((hsym' x₂ (hT₂.le hx₂T₂)).mpr hno)
      exact hf_gap.2 (hEq ▸ ⟨hxs₁ ▸ T₁.add_mem hx₁T₁ (hST₁.le hs₁S),
        hxs₂ ▸ T₂.add_mem hx₂T₂ (hST₂.le hs₂S)⟩)
    · refine ⟨hlt, fun T₁ T₂ hT₁ hT₂ hST₁ hST₂ hEq ↦ ?_⟩
      obtain ⟨x₁, hx₁T₁, hx₁S⟩ := IsConcreteLE.exists_of_lt hST₁
      obtain ⟨x₂, hx₂T₂, hx₂S⟩ := IsConcreteLE.exists_of_lt hST₂
      have hpsym' := (hCS.isCPseudoSymmetric_iff m hlt).mp hpsym
      have hmem_T : ∀ {T : AddSubmonoid (Fin p → ℕ)}, T.IsCSemigroup C → S < T →
          ∀ x ∈ T, x ∉ S → f ∈ T := by
        intro T hT hST x hxT hxS
        have hdisj : (∃ s ∈ S, x + s = f) ∨ 2 • x = f := by
          by_contra hboth; rw [not_or] at hboth
          exact hxS ((hpsym'.2 x (hT.le hxT)).mpr hboth)
        rcases hdisj with ⟨s, hsS, hxs⟩ | h2x
        · exact hxs ▸ T.add_mem hxT (hST.le hsS)
        · exact h2x ▸ T.nsmul_mem hxT 2
      exact hf_gap.2 (hEq ▸ ⟨hmem_T hT₁ hST₁ x₁ hx₁T₁ hx₁S, hmem_T hT₂ hST₂ x₂ hx₂T₂ hx₂S⟩)

end SymmetryAndIrreducibility

end AddSubmonoid

end FrobeniusAndIrreducibility

/-! ### Concrete Positive and Negative Witnesses on `Fin 2 → ℕ` -/

section Witnesses

namespace AffineAddMonoid

/-- Explicit pair constructor `(a, b) : Fin 2 → ℕ`. -/
def vec2 (a b : ℕ) : Fin 2 → ℕ
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

/-- Definitional unfolding of `AffineAddMonoid.vec2`. -/
lemma vec2_def (a b : ℕ) :
    vec2 a b = fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b := rfl

/-- First coordinate of `AffineAddMonoid.vec2`. -/
@[simp, grind =]
lemma vec2_zero (a b : ℕ) : vec2 a b 0 = a := rfl

/-- Second coordinate of `AffineAddMonoid.vec2`. -/
@[simp, grind =]
lemma vec2_one (a b : ℕ) : vec2 a b 1 = b := rfl

private lemma eq_vec2_iff (x : Fin 2 → ℕ) (a b : ℕ) : x = vec2 a b ↔ x 0 = a ∧ x 1 = b :=
  ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> simp [h0, h1]⟩

/-- Addition of two vectors not equal to `(1, 0)` cannot equal `(1, 0)`. -/
theorem add_ne_vec2_one_zero {x y : Fin 2 → ℕ}
    (hx : x ≠ vec2 1 0) (hy : y ≠ vec2 1 0) (heq : x + y = vec2 1 0) : False := by
  have h0 : x 0 + y 0 = 1 := by simpa using congr_fun heq 0
  have h1 : x 1 + y 1 = 0 := by simpa using congr_fun heq 1
  rcases (show (x 0 = 0 ∧ y 0 = 1) ∨ (x 0 = 1 ∧ y 0 = 0) by omega) with
    ⟨_, hy0⟩ | ⟨hx0, _⟩
  · exact hy ((eq_vec2_iff y 1 0).mpr ⟨hy0, by omega⟩)
  · exact hx ((eq_vec2_iff x 1 0).mpr ⟨hx0, by omega⟩)

/-- Addition of two vectors not equal to `(0, 1)` cannot equal `(0, 1)`. -/
theorem add_ne_vec2_zero_one {x y : Fin 2 → ℕ}
    (hx : x ≠ vec2 0 1) (hy : y ≠ vec2 0 1) (heq : x + y = vec2 0 1) : False := by
  have h0 : x 0 + y 0 = 0 := by simpa using congr_fun heq 0
  have h1 : x 1 + y 1 = 1 := by simpa using congr_fun heq 1
  rcases (show (x 1 = 0 ∧ y 1 = 1) ∨ (x 1 = 1 ∧ y 1 = 0) by omega) with
    ⟨_, hy1⟩ | ⟨hx1, _⟩
  · exact hy ((eq_vec2_iff y 0 1).mpr ⟨by omega, hy1⟩)
  · exact hx ((eq_vec2_iff x 0 1).mpr ⟨by omega, hx1⟩)

/-- The proper positive integer cone `{(x, y) : Fin 2 → ℕ | y ≤ x}`. -/
def upperDiagCone : AddSubmonoid (Fin 2 → ℕ) where
  carrier := {x : Fin 2 → ℕ | x 1 ≤ x 0}
  zero_mem' := by simp
  add_mem' ha hb := Nat.add_le_add ha hb

/-- Definitional unfolding of `AffineAddMonoid.upperDiagCone`. -/
lemma upperDiagCone_def :
    upperDiagCone =
      { carrier := {x : Fin 2 → ℕ | x 1 ≤ x 0}
        zero_mem' := by simp
        add_mem' := fun ha hb ↦ Nat.add_le_add ha hb } := rfl

/-- Membership characterization for `AffineAddMonoid.upperDiagCone`. -/
@[simp, grind =]
lemma mem_upperDiagCone_iff {x : Fin 2 → ℕ} : x ∈ upperDiagCone ↔ x 1 ≤ x 0 := Iff.rfl

/-- `AffineAddMonoid.upperDiagCone` is a proper positive integer cone in `Fin 2 → ℕ`. -/
theorem isPosIntCone_upperDiagCone : upperDiagCone.IsPosIntCone := by
  refine ⟨AddSubmonoid.isAddFG_iff.mpr ⟨{vec2 1 0, vec2 1 1}, ?_⟩, fun n x hx ↦ ?_⟩
  · refine le_antisymm (AddSubmonoid.closure_le.mpr ?_) fun x hx ↦ ?_
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
        Set.singleton_subset_iff, SetLike.mem_coe, mem_upperDiagCone_iff, vec2_zero, vec2_one]
      decide
    · have hle : x 1 ≤ x 0 := mem_upperDiagCone_iff.mp hx
      have heq : x = (x 0 - x 1) • vec2 1 0 + x 1 • vec2 1 1 := by
        ext i; fin_cases i <;> simp; omega
      rw [heq]
      exact add_mem (nsmul_mem (AddSubmonoid.subset_closure (by simp)) _)
        (nsmul_mem (AddSubmonoid.subset_closure (by simp)) _)
  · by_cases hn : n = 0
    · exact Or.inl hn
    · exact Or.inr (Nat.le_of_mul_le_mul_left (mem_upperDiagCone_iff.mp hx) (Nat.pos_of_ne_zero hn))

/-- `AffineAddMonoid.upperDiagCone` is strictly smaller than `⊤`. -/
theorem upperDiagCone_lt_top : upperDiagCone < ⊤ :=
  lt_top_iff_ne_top.mpr fun htop ↦ by
    have hmem : vec2 0 1 ∈ upperDiagCone := htop.symm ▸ AddSubmonoid.mem_top _
    have hle : (1 : ℕ) ≤ 0 := mem_upperDiagCone_iff.mp hmem
    omega

/-- The `ℕ²`-semigroup `ℕ² \ {(1, 0)}`, a symmetric `𝒞`-semigroup of genus `1`. -/
def omitOneZeroSubmonoid : AddSubmonoid (Fin 2 → ℕ) where
  carrier := {x : Fin 2 → ℕ | x ≠ vec2 1 0}
  zero_mem' h := by have := congr_fun h 0; simp at this
  add_mem' ha hb hab := add_ne_vec2_one_zero ha hb hab

/-- Definitional unfolding of `AffineAddMonoid.omitOneZeroSubmonoid`. -/
lemma omitOneZeroSubmonoid_def :
    omitOneZeroSubmonoid =
      { carrier := {x : Fin 2 → ℕ | x ≠ vec2 1 0}
        zero_mem' := fun h ↦ by have := congr_fun h 0; simp at this
        add_mem' := fun ha hb hab ↦ add_ne_vec2_one_zero ha hb hab } := rfl

/-- Membership characterization for `AffineAddMonoid.omitOneZeroSubmonoid`. -/
@[simp, grind =]
lemma mem_omitOneZeroSubmonoid_iff {x : Fin 2 → ℕ} : x ∈ omitOneZeroSubmonoid ↔ x ≠ vec2 1 0 :=
  Iff.rfl

/-- `omitOneZeroSubmonoid` is a `𝒞`-semigroup with ambient cone `⊤`. -/
theorem isCSemigroup_omitOneZeroSubmonoid : omitOneZeroSubmonoid.IsCSemigroup ⊤ := by
  refine ⟨AddSubmonoid.IsPosIntCone.top, le_top, ?_⟩
  have heq : (↑(⊤ : AddSubmonoid (Fin 2 → ℕ)) : Set (Fin 2 → ℕ)) \ omitOneZeroSubmonoid =
      {vec2 1 0} := by ext x; simp
  exact heq ▸ Set.finite_singleton _

/-- `omitOneZeroSubmonoid` has genus `1` inside `⊤`. -/
theorem cGenus_omitOneZeroSubmonoid : omitOneZeroSubmonoid.cGenus ⊤ = 1 := by
  have heq : omitOneZeroSubmonoid.cGaps ⊤ = {vec2 1 0} := by ext x; simp
  rw [AddSubmonoid.cGenus_def, heq, Set.ncard_singleton]

private lemma omitOneZeroSubmonoid_lt_top : omitOneZeroSubmonoid < ⊤ :=
  lt_top_iff_ne_top.mpr fun h ↦
    (mem_omitOneZeroSubmonoid_iff.mp (h.symm ▸ AddSubmonoid.mem_top (vec2 1 0))) rfl

/-- `omitOneZeroSubmonoid` is `𝒞`-symmetric with respect to `MonomialOrder.lex` and `⊤`. -/
theorem isCSymmetric_lex_omitOneZeroSubmonoid :
    omitOneZeroSubmonoid.IsCSymmetric MonomialOrder.lex ⊤ := by
  refine (isCSemigroup_omitOneZeroSubmonoid.isCSymmetric_iff MonomialOrder.lex
    omitOneZeroSubmonoid_lt_top).mpr ?_
  have hf : omitOneZeroSubmonoid.frobeniusElem MonomialOrder.lex ⊤ = vec2 1 0 := by
    simpa using AddSubmonoid.frobeniusElem_mem_cGaps (S := omitOneZeroSubmonoid) (C := ⊤)
      MonomialOrder.lex isCSemigroup_omitOneZeroSubmonoid.finite_sdiff
      (isCSemigroup_omitOneZeroSubmonoid.cGaps_nonempty_of_lt omitOneZeroSubmonoid_lt_top)
  rw [hf]
  intro x _
  rw [mem_omitOneZeroSubmonoid_iff]
  refine ⟨fun hx ⟨s, hs, hxs⟩ ↦ add_ne_vec2_one_zero hx hs hxs, ?_⟩
  rintro hno rfl
  exact hno ⟨0, omitOneZeroSubmonoid.zero_mem, add_zero (vec2 1 0)⟩

/-- `omitOneZeroSubmonoid` is `𝒞`-irreducible inside `⊤`. -/
theorem isCIrreducible_omitOneZeroSubmonoid : omitOneZeroSubmonoid.IsCIrreducible ⊤ :=
  (isCSemigroup_omitOneZeroSubmonoid.isCIrreducible_iff_isCSymmetric_or_isCPseudoSymmetric
    MonomialOrder.lex omitOneZeroSubmonoid_lt_top).mpr
    (Or.inl isCSymmetric_lex_omitOneZeroSubmonoid)

/-- The `ℕ²`-semigroup `ℕ² \ {(2, 0), (1, 0)}`, a pseudo-symmetric (hence irreducible,
non-symmetric) `𝒞`-semigroup whose quotient by `2` is `omitOneZeroSubmonoid`. -/
def omitTwoOneZeroSubmonoid : AddSubmonoid (Fin 2 → ℕ) where
  carrier := {x : Fin 2 → ℕ | x ≠ vec2 2 0 ∧ x ≠ vec2 1 0}
  zero_mem' := ⟨fun h ↦ by have := congr_fun h 0; simp at this,
    fun h ↦ by have := congr_fun h 0; simp at this⟩
  add_mem' {a b} ha hb := by
    refine ⟨fun h2 ↦ ?_, fun h1 ↦ add_ne_vec2_one_zero ha.2 hb.2 h1⟩
    have h0 : a 0 + b 0 = 2 := by simpa using congr_fun h2 0
    have h1' : a 1 + b 1 = 0 := by simpa using congr_fun h2 1
    rcases (show (a 0 = 0 ∧ b 0 = 2) ∨ (a 0 = 1 ∧ b 0 = 1) ∨ (a 0 = 2 ∧ b 0 = 0) by omega) with
      ⟨_, hb0⟩ | ⟨ha0, _⟩ | ⟨ha0, _⟩
    · exact hb.1 ((eq_vec2_iff b 2 0).mpr ⟨hb0, by omega⟩)
    · exact ha.2 ((eq_vec2_iff a 1 0).mpr ⟨ha0, by omega⟩)
    · exact ha.1 ((eq_vec2_iff a 2 0).mpr ⟨ha0, by omega⟩)

/-- Definitional unfolding of `AffineAddMonoid.omitTwoOneZeroSubmonoid`. -/
lemma omitTwoOneZeroSubmonoid_def :
    omitTwoOneZeroSubmonoid =
      { carrier := {x : Fin 2 → ℕ | x ≠ vec2 2 0 ∧ x ≠ vec2 1 0}
        zero_mem' := omitTwoOneZeroSubmonoid.zero_mem'
        add_mem' := omitTwoOneZeroSubmonoid.add_mem' } := rfl

/-- Membership characterization for `AffineAddMonoid.omitTwoOneZeroSubmonoid`. -/
@[simp, grind =]
lemma mem_omitTwoOneZeroSubmonoid_iff {x : Fin 2 → ℕ} :
    x ∈ omitTwoOneZeroSubmonoid ↔ x ≠ vec2 2 0 ∧ x ≠ vec2 1 0 := Iff.rfl

/-- `omitTwoOneZeroSubmonoid` is a `𝒞`-semigroup with ambient cone `⊤`. -/
theorem isCSemigroup_omitTwoOneZeroSubmonoid : omitTwoOneZeroSubmonoid.IsCSemigroup ⊤ := by
  refine ⟨AddSubmonoid.IsPosIntCone.top, le_top, ?_⟩
  have heq : (↑(⊤ : AddSubmonoid (Fin 2 → ℕ)) : Set (Fin 2 → ℕ)) \ omitTwoOneZeroSubmonoid =
      {vec2 2 0, vec2 1 0} := by
    ext x
    simp only [Set.mem_sdiff, SetLike.mem_coe, AddSubmonoid.mem_top,
      mem_omitTwoOneZeroSubmonoid_iff, true_and, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  exact heq ▸ (Set.finite_singleton _).insert _

private lemma omitTwoOneZeroSubmonoid_lt_top : omitTwoOneZeroSubmonoid < ⊤ :=
  lt_top_iff_ne_top.mpr fun h ↦
    (mem_omitTwoOneZeroSubmonoid_iff.mp (h.symm ▸ AddSubmonoid.mem_top (vec2 2 0))).1 rfl

private lemma frobeniusElem_lex_omitTwoOneZeroSubmonoid :
    omitTwoOneZeroSubmonoid.frobeniusElem MonomialOrder.lex ⊤ = vec2 2 0 := by
  have hmem := AddSubmonoid.frobeniusElem_mem_cGaps (S := omitTwoOneZeroSubmonoid) (C := ⊤)
    MonomialOrder.lex isCSemigroup_omitTwoOneZeroSubmonoid.finite_sdiff
    (isCSemigroup_omitTwoOneZeroSubmonoid.cGaps_nonempty_of_lt omitTwoOneZeroSubmonoid_lt_top)
  simp only [AddSubmonoid.mem_cGaps_iff, AddSubmonoid.mem_top, mem_omitTwoOneZeroSubmonoid_iff,
    true_and, not_and_or, not_not] at hmem
  rcases hmem with h2 | h1
  · exact h2
  · exfalso
    have h2gap : vec2 2 0 ∈ omitTwoOneZeroSubmonoid.cGaps ⊤ := by
      refine ⟨trivial, fun hmem ↦ ?_⟩
      exact hmem.1 rfl
    have hle := AddSubmonoid.le_frobeniusElem_of_mem_cGaps (S := omitTwoOneZeroSubmonoid)
      (C := ⊤) MonomialOrder.lex isCSemigroup_omitTwoOneZeroSubmonoid.finite_sdiff h2gap
    rw [h1] at hle
    have hadd : vec2 2 0 = vec2 1 0 + vec2 1 0 := by ext i; fin_cases i <;> simp
    have hlt' : MonomialOrder.lex.piAddEquivSyn (vec2 1 0) <
        MonomialOrder.lex.piAddEquivSyn (vec2 2 0) :=
      hadd ▸ MonomialOrder.lex.piAddEquivSyn_lt_add_right (vec2 1 0)
        (fun h ↦ by have := congr_fun h 0; simp at this)
    exact absurd hle (not_le_of_gt hlt')

/-- `omitTwoOneZeroSubmonoid` is `𝒞`-pseudo-symmetric with respect to `MonomialOrder.lex` and
`⊤`. -/
theorem isCPseudoSymmetric_lex_omitTwoOneZeroSubmonoid :
    omitTwoOneZeroSubmonoid.IsCPseudoSymmetric MonomialOrder.lex ⊤ := by
  refine (isCSemigroup_omitTwoOneZeroSubmonoid.isCPseudoSymmetric_iff MonomialOrder.lex
    omitTwoOneZeroSubmonoid_lt_top).mpr ⟨?_, ?_⟩
  · rw [frobeniusElem_lex_omitTwoOneZeroSubmonoid]
    intro i; fin_cases i <;> simp
  · rw [frobeniusElem_lex_omitTwoOneZeroSubmonoid]
    intro x _
    rw [mem_omitTwoOneZeroSubmonoid_iff]
    constructor
    · rintro ⟨hx2, hx1⟩
      refine ⟨?_, ?_⟩
      · rintro ⟨s, hs, hxs⟩
        have h0 : x 0 + s 0 = 2 := by simpa using congr_fun hxs 0
        have h1 : x 1 + s 1 = 0 := by simpa using congr_fun hxs 1
        rcases (show (x 0 = 0 ∧ s 0 = 2) ∨ (x 0 = 1 ∧ s 0 = 1) ∨ (x 0 = 2 ∧ s 0 = 0) by omega)
          with ⟨_, hs0⟩ | ⟨hx0, _⟩ | ⟨hx0, _⟩
        · exact (mem_omitTwoOneZeroSubmonoid_iff.mp hs).1 ((eq_vec2_iff s 2 0).mpr ⟨hs0, by omega⟩)
        · exact hx1 ((eq_vec2_iff x 1 0).mpr ⟨hx0, by omega⟩)
        · exact hx2 ((eq_vec2_iff x 2 0).mpr ⟨hx0, by omega⟩)
      · intro h2x; apply hx1; ext i; have hi := congr_fun h2x i
        fin_cases i <;> simp at hi ⊢ <;> omega
    · rintro ⟨hno, hne2⟩
      refine ⟨?_, fun heq ↦ hne2 ?_⟩
      · rintro rfl; exact hno ⟨0, omitTwoOneZeroSubmonoid.zero_mem, add_zero (vec2 2 0)⟩
      · rw [heq]; ext i; fin_cases i <;> simp

/-- `omitTwoOneZeroSubmonoid` is not `𝒞`-symmetric with respect to `MonomialOrder.lex` and `⊤`. -/
theorem not_isCSymmetric_lex_omitTwoOneZeroSubmonoid :
    ¬ omitTwoOneZeroSubmonoid.IsCSymmetric MonomialOrder.lex ⊤ := by
  intro hsym
  have hiff := (isCSemigroup_omitTwoOneZeroSubmonoid.isCSymmetric_iff MonomialOrder.lex
    omitTwoOneZeroSubmonoid_lt_top).mp hsym
  rw [frobeniusElem_lex_omitTwoOneZeroSubmonoid] at hiff
  have h10 : vec2 1 0 ∈ omitTwoOneZeroSubmonoid := (hiff (vec2 1 0) trivial).mpr (by
    rintro ⟨s, hs, hxs⟩
    have h0 : 1 + s 0 = 2 := by simpa using congr_fun hxs 0
    have h1 : 0 + s 1 = 0 := by simpa using congr_fun hxs 1
    exact (mem_omitTwoOneZeroSubmonoid_iff.mp hs).2 ((eq_vec2_iff s 1 0).mpr ⟨by omega, by omega⟩))
  exact (mem_omitTwoOneZeroSubmonoid_iff.mp h10).2 rfl

/-- `omitTwoOneZeroSubmonoid` is `𝒞`-irreducible inside `⊤`. -/
theorem isCIrreducible_omitTwoOneZeroSubmonoid : omitTwoOneZeroSubmonoid.IsCIrreducible ⊤ :=
  (isCSemigroup_omitTwoOneZeroSubmonoid.isCIrreducible_iff_isCSymmetric_or_isCPseudoSymmetric
    MonomialOrder.lex omitTwoOneZeroSubmonoid_lt_top).mpr
    (Or.inr isCPseudoSymmetric_lex_omitTwoOneZeroSubmonoid)

/-- Taking the quotient by `2` of `omitTwoOneZeroSubmonoid` yields `omitOneZeroSubmonoid`. -/
theorem nsmulQuotient_two_omitTwoOneZeroSubmonoid :
    omitTwoOneZeroSubmonoid.nsmulQuotient 2 = omitOneZeroSubmonoid := by
  ext x
  simp only [AddSubmonoid.mem_nsmulQuotient_iff, mem_omitTwoOneZeroSubmonoid_iff,
    mem_omitOneZeroSubmonoid_iff]
  constructor
  · rintro ⟨h2, _⟩ rfl; apply h2; ext i; fin_cases i <;> simp
  · intro hx
    refine ⟨fun h2 ↦ hx ?_, fun h1 ↦ ?_⟩
    · ext i
      have hi : 2 * x i = vec2 2 0 i := by simpa [Pi.smul_apply] using congr_fun h2 i
      fin_cases i
      · simp at hi ⊢; omega
      · simp at hi ⊢; omega
    · have h0 : 2 * x 0 = 1 := by simpa using congr_fun h1 0
      omega

/-- The `ℕ²`-semigroup `ℕ² \ {(1, 0), (0, 1)}`, a reducible `𝒞`-semigroup that is neither
symmetric nor pseudo-symmetric. -/
def omitAxesSubmonoid : AddSubmonoid (Fin 2 → ℕ) where
  carrier := {x : Fin 2 → ℕ | x ≠ vec2 1 0 ∧ x ≠ vec2 0 1}
  zero_mem' := ⟨fun h ↦ by have := congr_fun h 0; simp at this,
    fun h ↦ by have := congr_fun h 1; simp at this⟩
  add_mem' ha hb :=
    ⟨fun h10 ↦ add_ne_vec2_one_zero ha.1 hb.1 h10, fun h01 ↦ add_ne_vec2_zero_one ha.2 hb.2 h01⟩

/-- Definitional unfolding of `AffineAddMonoid.omitAxesSubmonoid`. -/
lemma omitAxesSubmonoid_def :
    omitAxesSubmonoid =
      { carrier := {x : Fin 2 → ℕ | x ≠ vec2 1 0 ∧ x ≠ vec2 0 1}
        zero_mem' := omitAxesSubmonoid.zero_mem'
        add_mem' := omitAxesSubmonoid.add_mem' } := rfl

/-- Membership characterization for `AffineAddMonoid.omitAxesSubmonoid`. -/
@[simp, grind =]
lemma mem_omitAxesSubmonoid_iff {x : Fin 2 → ℕ} :
    x ∈ omitAxesSubmonoid ↔ x ≠ vec2 1 0 ∧ x ≠ vec2 0 1 := Iff.rfl

/-- `omitAxesSubmonoid` is a `𝒞`-semigroup with ambient cone `⊤`. -/
theorem isCSemigroup_omitAxesSubmonoid : omitAxesSubmonoid.IsCSemigroup ⊤ := by
  refine ⟨AddSubmonoid.IsPosIntCone.top, le_top, ?_⟩
  have heq : (↑(⊤ : AddSubmonoid (Fin 2 → ℕ)) : Set (Fin 2 → ℕ)) \ omitAxesSubmonoid =
      {vec2 1 0, vec2 0 1} := by
    ext x
    simp only [Set.mem_sdiff, SetLike.mem_coe, AddSubmonoid.mem_top, mem_omitAxesSubmonoid_iff,
      true_and, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  exact heq ▸ (Set.finite_singleton _).insert _

private lemma omitAxesSubmonoid_lt_top : omitAxesSubmonoid < ⊤ :=
  lt_top_iff_ne_top.mpr fun h ↦
    (mem_omitAxesSubmonoid_iff.mp (h.symm ▸ AddSubmonoid.mem_top (vec2 1 0))).1 rfl

private lemma frobeniusElem_lex_omitAxesSubmonoid :
    omitAxesSubmonoid.frobeniusElem MonomialOrder.lex ⊤ = vec2 1 0 := by
  have hmem := AddSubmonoid.frobeniusElem_mem_cGaps (S := omitAxesSubmonoid) (C := ⊤)
    MonomialOrder.lex isCSemigroup_omitAxesSubmonoid.finite_sdiff
    (isCSemigroup_omitAxesSubmonoid.cGaps_nonempty_of_lt omitAxesSubmonoid_lt_top)
  simp only [AddSubmonoid.mem_cGaps_iff, AddSubmonoid.mem_top, mem_omitAxesSubmonoid_iff,
    true_and, not_and_or, not_not] at hmem
  rcases hmem with h10 | h01
  · exact h10
  · exfalso
    have h10gap : vec2 1 0 ∈ omitAxesSubmonoid.cGaps ⊤ := by
      refine ⟨trivial, fun hmem ↦ ?_⟩
      exact hmem.1 rfl
    have hle := AddSubmonoid.le_frobeniusElem_of_mem_cGaps (S := omitAxesSubmonoid)
      (C := ⊤) MonomialOrder.lex isCSemigroup_omitAxesSubmonoid.finite_sdiff h10gap
    rw [h01] at hle
    have hlt' : MonomialOrder.lex.piAddEquivSyn (vec2 0 1) <
        MonomialOrder.lex.piAddEquivSyn (vec2 1 0) := by
      change MonomialOrder.lex.toSyn (Finsupp.equivFunOnFinite.symm (vec2 0 1)) <
        MonomialOrder.lex.toSyn (Finsupp.equivFunOnFinite.symm (vec2 1 0))
      rw [MonomialOrder.lex_lt_iff]
      use 0
      simp
    exact absurd hle (not_le_of_gt hlt')

/-- `omitAxesSubmonoid` is not `𝒞`-symmetric with respect to `MonomialOrder.lex` and `⊤`. -/
theorem not_isCSymmetric_lex_omitAxesSubmonoid :
    ¬ omitAxesSubmonoid.IsCSymmetric MonomialOrder.lex ⊤ := by
  intro hsym
  have hiff := (isCSemigroup_omitAxesSubmonoid.isCSymmetric_iff MonomialOrder.lex
    omitAxesSubmonoid_lt_top).mp hsym
  rw [frobeniusElem_lex_omitAxesSubmonoid] at hiff
  have h01 : vec2 0 1 ∈ omitAxesSubmonoid := (hiff (vec2 0 1) trivial).mpr (by
    rintro ⟨s, _, hxs⟩; have h1 : 1 + s 1 = 0 := by simpa using congr_fun hxs 1
    omega)
  exact (mem_omitAxesSubmonoid_iff.mp h01).2 rfl

/-- `omitAxesSubmonoid` is not `𝒞`-pseudo-symmetric with respect to `MonomialOrder.lex` and `⊤`.
-/
theorem not_isCPseudoSymmetric_lex_omitAxesSubmonoid :
    ¬ omitAxesSubmonoid.IsCPseudoSymmetric MonomialOrder.lex ⊤ := by
  intro hpsym
  have h2 := hpsym.2.1 0
  rw [frobeniusElem_lex_omitAxesSubmonoid] at h2
  simp at h2

/-- `omitAxesSubmonoid` is not `𝒞`-irreducible inside `⊤`. -/
theorem not_isCIrreducible_omitAxesSubmonoid : ¬ omitAxesSubmonoid.IsCIrreducible ⊤ := by
  rw [isCSemigroup_omitAxesSubmonoid.isCIrreducible_iff_isCSymmetric_or_isCPseudoSymmetric
    MonomialOrder.lex omitAxesSubmonoid_lt_top]
  exact not_or.mpr ⟨not_isCSymmetric_lex_omitAxesSubmonoid,
    not_isCPseudoSymmetric_lex_omitAxesSubmonoid⟩

end AffineAddMonoid

end Witnesses
