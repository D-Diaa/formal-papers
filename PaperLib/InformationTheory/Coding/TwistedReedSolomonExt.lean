module

public import PaperLib.InformationTheory.Coding.SchurProductExtra

/-!
# Monomial-Omitted Polynomial Subspaces and Twisted Generalized Reed–Solomon Codes

This module formalizes monomial-omitted polynomial subspaces `Polynomial.monomialOmit` and
Beelen–Puchinger–Rosenkilde Twisted Generalized Reed–Solomon (`CodingTheory.tgrsCode`) and Twisted
Reed–Solomon (`CodingTheory.trsCode`) evaluation codes over arbitrary fields:

1. **Monomial-omitted polynomial subspaces (`Polynomial.monomialOmit`)**: the `R`-submodule of
   `Polynomial.degreeLT R k` consisting of polynomials whose `X ^ j`-coefficient vanishes for all
   `j ∈ H`, its explicit coordinate equivalence `Polynomial.monomialOmitEquiv`, its exact dimension
   `k - ((Finset.range k).filter (· ∈ H)).card` over fields, and the exact criterion
   `Polynomial.squareSubspace_monomialOmit_singleton_eq_degreeLT_iff` characterizing when the
   polynomial square of a single-omitted monomial subspace equals
   `Polynomial.degreeLT F (2 * k - 1)` (`2 ≤ h ∧ h + 3 ≤ k`).
2. **Twisted Generalized Reed–Solomon codes (`CodingTheory.tgrsCode`, `CodingTheory.trsCode`)**:
   the linear twisted-polynomial map `tgrsTwistedPoly`, its polynomial image `tgrsPolySubspace`,
   coefficient recovery and injectivity when all twists are positive, exact encoding equivalence and
   dimension `k`, reduction to `TauCeti.grsCode` when `η = 0`, and the exact GRS-intersection
   identity `tgrsCode_inf_grsCode` of dimension `k - Fintype.card κ` when hooks and twists are
   injective and twist coefficients are nonzero.
3. **Concrete `[6, 3, 4]_{13}` MDS non-GRS witness**: over `ZMod 13` on the order-`6` subgroup of
   nonzero squares, we exhibit both a non-MDS single-twist TRS code (`η = 12`) and a
   `[6, 3, 4]_{13}` MDS single-twist TRS code (`η = 2`) whose Schur square has dimension
   `6 > 5 = 2 * 3 - 1` and is therefore not monomially equivalent to any Generalized Reed–Solomon
   code.

## Main declarations

* `Polynomial.monomialOmit`, `Polynomial.mem_monomialOmit`, `Polynomial.monomialOmit_le_degreeLT`,
  `Polynomial.monomialOmit_empty`, `Polynomial.X_pow_mem_monomialOmit_iff`,
  `Polynomial.monomialOmit_eq_span`, `Polynomial.monomialOmitEquiv`,
  `Polynomial.finrank_monomialOmit`, `Polynomial.finrank_monomialOmit_singleton`,
  `Polynomial.squareSubspace_monomialOmit_singleton_eq_degreeLT_iff`.
* `CodingTheory.tgrsTwistedPoly`, `CodingTheory.tgrsPolySubspace`,
  `CodingTheory.coeff_tgrsTwistedPoly_of_lt`, `CodingTheory.injective_tgrsTwistedPoly`,
  `CodingTheory.tgrsPolySubspace_le_degreeLT`, `CodingTheory.tgrsCode`, `CodingTheory.trsCode`,
  `CodingTheory.tgrsCode_zero_eta`, `CodingTheory.tgrsEncodingEquiv`,
  `CodingTheory.finrank_tgrsCode`, `CodingTheory.tgrsPolySubspace_inf_degreeLT`,
  `CodingTheory.tgrsCode_inf_grsCode`, `CodingTheory.finrank_tgrsCode_inf_grsCode`.
* `CodingTheory.zmod13Squares`, `CodingTheory.not_isMDS_trsCode_zmod13_eta_twelve`,
  `CodingTheory.isMDS_trsCode_zmod13_eta_two`,
  `CodingTheory.schurSquare_trsCode_zmod13_eta_two_eq_top`,
  `CodingTheory.not_isMonomialEquivalent_trsCode_zmod13_grsCode`.
-/

public section

noncomputable section

/-! ### Monomial-omitted polynomial subspaces -/

namespace Polynomial

section MonomialOmitSemiring

private theorem finset_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι) (g : ι → R[X])
    (m : ℕ) : (∑ i ∈ s, g i).coeff m = ∑ i ∈ s, (g i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private theorem coeff_eq_zero_of_mem_degreeLT {R : Type*} [Semiring R] {k m : ℕ} {f : R[X]}
    (hf : f ∈ Polynomial.degreeLT R k) (hm : k ≤ m) : f.coeff m = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [Polynomial.mem_degreeLT, Nat.cast_zero] at hf
    have hf0 : f = 0 := Polynomial.degree_eq_bot.mp (by
      cases hdeg : f.degree with
      | bot => rfl
      | coe d =>
        rw [hdeg] at hf
        exact absurd hf (not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le d))))
    simp [hf0]
  · exact Polynomial.coeff_eq_zero_of_degree_lt
      ((Polynomial.mem_degreeLT.mp hf).trans_le (Nat.cast_le.mpr hm))

/-- The **monomial-omitted polynomial subspace** `monomialOmit R k H ≤ R[X]`, consisting of all
polynomials of degree strictly less than `k` whose `X ^ j`-coefficient vanishes for all `j ∈ H`. -/
def monomialOmit (R : Type*) [Semiring R] (k : ℕ) (H : Set ℕ) : Submodule R R[X] where
  carrier := { f | f ∈ Polynomial.degreeLT R k ∧ ∀ j ∈ H, f.coeff j = 0 }
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ ↦ Polynomial.coeff_zero _⟩
  add_mem' {f g} hf hg := ⟨Submodule.add_mem _ hf.1 hg.1, fun j hj ↦ by
    rw [Polynomial.coeff_add, hf.2 j hj, hg.2 j hj, add_zero]⟩
  smul_mem' c {f} hf := ⟨Submodule.smul_mem _ c hf.1, fun j hj ↦ by
    rw [AddMonoidAlgebra.coeff_smul_apply, hf.2 j hj, smul_zero]⟩

/-- Defining carrier characterization of `monomialOmit`. -/
theorem monomialOmit_def (R : Type*) [Semiring R] (k : ℕ) (H : Set ℕ) :
    (monomialOmit R k H : Set R[X]) =
      { f | f ∈ Polynomial.degreeLT R k ∧ ∀ j ∈ H, f.coeff j = 0 } := (rfl)

/-- Membership in `monomialOmit R k H` holds iff `f ∈ Polynomial.degreeLT R k` and `f.coeff j = 0`
for all `j ∈ H`. -/
@[simp, grind =]
theorem mem_monomialOmit {R : Type*} [Semiring R] {k : ℕ} {H : Set ℕ} {f : R[X]} :
    f ∈ monomialOmit R k H ↔ f ∈ Polynomial.degreeLT R k ∧ ∀ j ∈ H, f.coeff j = 0 := Iff.rfl

/-- `monomialOmit R k H` is contained in `Polynomial.degreeLT R k`. -/
theorem monomialOmit_le_degreeLT {R : Type*} [Semiring R] (k : ℕ) (H : Set ℕ) :
    monomialOmit R k H ≤ Polynomial.degreeLT R k := fun _ hf ↦ hf.1

/-- Omitting the empty set of exponents recovers `Polynomial.degreeLT R k`. -/
@[simp]
theorem monomialOmit_empty {R : Type*} [Semiring R] (k : ℕ) :
    monomialOmit R k ∅ = Polynomial.degreeLT R k := by
  ext f; simp

/-- `monomialOmit R k H` is antitone in the omitted exponent set `H`. -/
theorem monomialOmit_antitone {R : Type*} [Semiring R] (k : ℕ) {H₁ H₂ : Set ℕ} (hH : H₁ ⊆ H₂) :
    monomialOmit R k H₂ ≤ monomialOmit R k H₁ :=
  fun _ hf ↦ ⟨hf.1, fun j hj ↦ hf.2 j (hH hj)⟩

/-- Over a nontrivial semiring, `X ^ j` belongs to `monomialOmit R k H` iff `j < k` and `j ∉ H`. -/
theorem X_pow_mem_monomialOmit_iff {R : Type*} [Semiring R] [Nontrivial R] {k : ℕ} {H : Set ℕ}
    {j : ℕ} : (X : R[X]) ^ j ∈ monomialOmit R k H ↔ j < k ∧ j ∉ H := by
  rw [mem_monomialOmit, Polynomial.mem_degreeLT, Polynomial.degree_X_pow, Nat.cast_lt]
  refine and_congr_right fun _ ↦
    ⟨fun h hjH ↦ (one_ne_zero : (1 : R) ≠ 0) ?_, fun hjH i hiH ↦ ?_⟩
  · simpa [Polynomial.coeff_X_pow] using h j hjH
  · have hij : i ≠ j := fun h ↦ hjH (h ▸ hiH)
    simp [Polynomial.coeff_X_pow, hij]

/-- `monomialOmit R k H` is spanned by the retained monomials `X ^ j` with `j < k` and `j ∉ H`. -/
theorem monomialOmit_eq_span {R : Type*} [Semiring R] (k : ℕ) (H : Set ℕ) :
    monomialOmit R k H =
      Submodule.span R ((fun j : ℕ ↦ (X : R[X]) ^ j) '' { j | j < k ∧ j ∉ H }) := by
  classical
  refine le_antisymm ?_ ?_
  · intro f hf
    have hfeq : f = ∑ j ∈ (Finset.range k).filter (· ∉ H), f.coeff j • (X : R[X]) ^ j := by
      ext m
      rw [finset_sum_coeff]
      simp only [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow, smul_eq_mul]
      by_cases hmk : m < k
      · by_cases hmH : m ∈ H
        · rw [hf.2 m hmH, Finset.sum_eq_zero]
          intro j hj
          have hne : j ≠ m := fun h ↦ (Finset.mem_filter.mp hj).2 (h ▸ hmH)
          simp [hne.symm]
        · rw [Finset.sum_eq_single m]
          · simp
          · intro j _ hne
            simp [hne.symm]
          · intro hm
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmk, hmH⟩) hm
      · rw [coeff_eq_zero_of_mem_degreeLT hf.1 (Nat.le_of_not_lt hmk), Finset.sum_eq_zero]
        intro j hj
        have hne : j ≠ m := Nat.ne_of_lt
          (lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) (Nat.le_of_not_lt hmk))
        simp [hne.symm]
    rw [hfeq]
    refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [Finset.mem_filter, Finset.mem_range] at hj
    exact ⟨j, hj, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨j, ⟨hjk, hjH⟩, rfl⟩
    refine ⟨?_, fun i hiH ↦ ?_⟩
    · rw [Polynomial.mem_degreeLT]
      exact (Polynomial.degree_X_pow_le j).trans_lt (Nat.cast_lt.mpr hjk)
    · have hij : i ≠ j := fun h ↦ hjH (h ▸ hiH)
      simp [Polynomial.coeff_X_pow, hij]

/-- Explicit coordinate linear equivalence between `{j : Fin k // (j : ℕ) ∉ H} → R` and
`monomialOmit R k H`. -/
def monomialOmitEquiv (R : Type*) [Semiring R] (k : ℕ) (H : Set ℕ) [DecidablePred (· ∈ H)] :
    ({ j : Fin k // (j : ℕ) ∉ H } → R) ≃ₗ[R] monomialOmit R k H where
  toFun c := ⟨∑ j : { j : Fin k // (j : ℕ) ∉ H }, Polynomial.monomial (j.1 : ℕ) (c j), by
    refine ⟨Submodule.sum_mem _ fun j _ ↦ ?_, fun i hiH ↦ ?_⟩
    · rw [Polynomial.mem_degreeLT]
      exact (Polynomial.degree_monomial_le (j.1 : ℕ) (c j)).trans_lt (Nat.cast_lt.mpr j.1.isLt)
    · rw [finset_sum_coeff]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hij : (j.1 : ℕ) ≠ i := fun h ↦ j.2 (h ▸ hiH)
      simp [Polynomial.coeff_monomial, hij]⟩
  map_add' c₁ c₂ := by
    apply Subtype.ext
    simp [map_add, Finset.sum_add_distrib]
  map_smul' r c := by
    apply Subtype.ext
    simp only [Submodule.coe_smul, RingHom.id_apply, Finset.smul_sum, Polynomial.smul_monomial,
      Pi.smul_apply]
  invFun f j := f.1.coeff (j.1 : ℕ)
  left_inv c := by
    ext j₀
    change (∑ j : { j : Fin k // (j : ℕ) ∉ H }, Polynomial.monomial (j.1 : ℕ) (c j)).coeff
      (j₀.1 : ℕ) = c j₀
    rw [finset_sum_coeff, Finset.sum_eq_single j₀]
    · simp
    · intro j _ hne
      have hval : (j.1 : ℕ) ≠ (j₀.1 : ℕ) := fun h ↦ hne (Subtype.ext (Fin.ext h))
      simp [Polynomial.coeff_monomial, hval]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  right_inv f := by
    apply Subtype.ext
    ext m
    change (∑ j : { j : Fin k // (j : ℕ) ∉ H },
      Polynomial.monomial (j.1 : ℕ) (f.1.coeff (j.1 : ℕ))).coeff m = f.1.coeff m
    rw [finset_sum_coeff]
    by_cases hmk : m < k
    · by_cases hmH : m ∈ H
      · rw [f.2.2 m hmH]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : (j.1 : ℕ) ≠ m := fun h ↦ j.2 (h ▸ hmH)
        simp [Polynomial.coeff_monomial, hne]
      · let jm : { j : Fin k // (j : ℕ) ∉ H } := ⟨⟨m, hmk⟩, hmH⟩
        rw [Finset.sum_eq_single jm]
        · simp [jm]
        · intro j _ hne
          have hval : (j.1 : ℕ) ≠ m := fun h ↦ hne (Subtype.ext (Fin.ext h))
          simp [Polynomial.coeff_monomial, hval]
        · intro h; exact absurd (Finset.mem_univ jm) h
    · rw [coeff_eq_zero_of_mem_degreeLT f.2.1 (Nat.le_of_not_lt hmk)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : (j.1 : ℕ) ≠ m := Nat.ne_of_lt (lt_of_lt_of_le j.1.isLt (Nat.le_of_not_lt hmk))
      simp [Polynomial.coeff_monomial, hne]

/-- Coefficient evaluation of `monomialOmitEquiv` on a retained exponent `j`. -/
@[simp]
theorem coeff_monomialOmitEquiv_apply {R : Type*} [Semiring R] (k : ℕ) (H : Set ℕ)
    [DecidablePred (· ∈ H)] (c : { j : Fin k // (j : ℕ) ∉ H } → R)
    (j : { j : Fin k // (j : ℕ) ∉ H }) :
    (monomialOmitEquiv R k H c : R[X]).coeff (j.1 : ℕ) = c j :=
  congrFun ((monomialOmitEquiv R k H).left_inv c) j

end MonomialOmitSemiring

section MonomialOmitField

variable {F : Type*} [Field F]

/-- `monomialOmit F k H` is finite-dimensional over `F`. -/
instance finiteDimensional_monomialOmit (k : ℕ) (H : Set ℕ) :
    FiniteDimensional F (monomialOmit F k H) := by
  classical
  exact Module.Finite.equiv (monomialOmitEquiv F k H)

/-- Exact dimension of `monomialOmit F k H` over a field `F`. -/
theorem finrank_monomialOmit (k : ℕ) (H : Set ℕ) [DecidablePred (· ∈ H)] :
    Module.finrank F (monomialOmit F k H) =
      k - ((Finset.range k).filter (· ∈ H)).card := by
  rw [← (monomialOmitEquiv F k H).finrank_eq, Module.finrank_eq_card_basis (Pi.basisFun F _),
    Fintype.card_subtype]
  have hcard : (Finset.univ.filter fun j : Fin k ↦ (j : ℕ) ∉ H).card +
      (Finset.univ.filter fun j : Fin k ↦ (j : ℕ) ∈ H).card = k := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2)]
    convert Finset.card_fin k
    ext j
    by_cases h : (j : ℕ) ∈ H <;> simp [h]
  have himg : (Finset.univ.filter fun j : Fin k ↦ (j : ℕ) ∈ H).card =
      ((Finset.range k).filter (· ∈ H)).card := by
    refine Finset.card_bij (fun (j : Fin k) _ ↦ (j : ℕ))
      (fun j hj ↦ by
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_range.mpr j.isLt, hj.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ by
        rw [Finset.mem_filter, Finset.mem_range] at hm
        exact ⟨⟨m, hm.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.2⟩, rfl⟩)
  omega

/-- Omitting a single exponent `h < k` from `Polynomial.degreeLT F k` produces a subspace of
dimension `k - 1`. -/
@[simp]
theorem finrank_monomialOmit_singleton {k h : ℕ} (hh : h < k) :
    Module.finrank F (monomialOmit F k {h}) = k - 1 := by
  classical
  rw [finrank_monomialOmit]
  have hfilt : (Finset.range k).filter (· ∈ ({h} : Set ℕ)) = {h} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Set.mem_singleton_iff, Finset.mem_singleton]
    omega
  rw [hfilt, Finset.card_singleton]

private theorem coeff_eq_zero_of_mem_squareSubspace_monomialOmit {k h m : ℕ}
    (hno : ∀ a < k, ∀ b < k, a ≠ h → b ≠ h → a + b ≠ m)
    {q : F[X]} (hq : q ∈ squareSubspace (monomialOmit F k {h})) : q.coeff m = 0 := by
  rw [squareSubspace_def, mulSubspace_def] at hq
  refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
    (fun x y _ _ hx hy ↦ by rw [Polynomial.coeff_add, hx, hy, add_zero])
    (fun c x _ hx ↦ by rw [AddMonoidAlgebra.coeff_smul_apply, hx, smul_zero]) hq
  obtain ⟨f, hf, g, hg, rfl⟩ := hx
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  by_cases hpa : p.1 < k
  · by_cases hpb : p.2 < k
    · by_cases hah : p.1 = h
      · simp [hah, hf.2 h (Set.mem_singleton h)]
      · by_cases hbh : p.2 = h
        · simp [hbh, hg.2 h (Set.mem_singleton h)]
        · exact absurd hp (hno p.1 hpa p.2 hpb hah hbh)
    · simp [coeff_eq_zero_of_mem_degreeLT hg.1 (Nat.le_of_not_lt hpb)]
  · simp [coeff_eq_zero_of_mem_degreeLT hf.1 (Nat.le_of_not_lt hpa)]

/-- **Square of a single-omitted monomial subspace**: for `2 ≤ k` and `h < k`,
`squareSubspace (monomialOmit F k {h}) = Polynomial.degreeLT F (2 * k - 1)` if and only if
`2 ≤ h ∧ h + 3 ≤ k`. -/
theorem squareSubspace_monomialOmit_singleton_eq_degreeLT_iff {k h : ℕ} (hk : 2 ≤ k) (hh : h < k) :
    squareSubspace (monomialOmit F k {h}) = Polynomial.degreeLT F (2 * k - 1) ↔
      2 ≤ h ∧ h + 3 ≤ k := by
  constructor
  · intro heq
    have hmem : ∀ m < 2 * k - 1,
        (X : F[X]) ^ m ∈ squareSubspace (monomialOmit F k {h}) := by
      intro m hm
      rw [heq, Polynomial.mem_degreeLT, Polynomial.degree_X_pow]
      exact Nat.cast_lt.mpr hm
    refine ⟨?_, ?_⟩
    · by_contra hlt2
      have hh01 : h = 0 ∨ h = 1 := by omega
      rcases hh01 with rfl | rfl
      · have h0 := coeff_eq_zero_of_mem_squareSubspace_monomialOmit (m := 0)
          (fun a _ b _ ha _ hab ↦ ha (by omega)) (hmem 0 (by omega))
        simp at h0
      · have h1 := coeff_eq_zero_of_mem_squareSubspace_monomialOmit (m := 1)
          (fun a _ b _ ha hb hab ↦ by omega) (hmem 1 (by omega))
        simp at h1
    · by_contra hgt
      have hhk : h = k - 1 ∨ h = k - 2 := by omega
      rcases hhk with rfl | rfl
      · have hm := coeff_eq_zero_of_mem_squareSubspace_monomialOmit (m := 2 * k - 2)
          (fun a ha b hb hah _ hab ↦ hah (by omega)) (hmem (2 * k - 2) (by omega))
        simp at hm
      · have hm := coeff_eq_zero_of_mem_squareSubspace_monomialOmit (m := 2 * k - 3)
          (fun a ha b hb hah hbh hab ↦ by omega) (hmem (2 * k - 3) (by omega))
        simp at hm
  · rintro ⟨hh2, hhk3⟩
    refine le_antisymm ?_ ?_
    · exact (squareSubspace_mono (monomialOmit_le_degreeLT k {h})).trans_eq
        (squareSubspace_degreeLT (by omega))
    · intro p hp
      have hpeq : p = ∑ m ∈ Finset.range (2 * k - 1), p.coeff m • (X : F[X]) ^ m := by
        ext r
        rw [finset_sum_coeff]
        simp only [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow, smul_eq_mul]
        by_cases hr : r < 2 * k - 1
        · rw [Finset.sum_eq_single r]
          · simp
          · intro m _ hm; simp [hm.symm]
          · intro hm; exact absurd (Finset.mem_range.mpr hr) hm
        · rw [coeff_eq_zero_of_mem_degreeLT hp (Nat.le_of_not_lt hr), Finset.sum_eq_zero]
          intro m hm
          have hne : m ≠ r := Nat.ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hm)
            (Nat.le_of_not_lt hr))
          simp [hne.symm]
      rw [hpeq]
      refine Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ ?_
      rw [Finset.mem_range] at hm
      have hXmem : ∀ d < k, d ≠ h → (X : F[X]) ^ d ∈ monomialOmit F k {h} := fun d hd hdh ↦ by
        rw [X_pow_mem_monomialOmit_iff]; exact ⟨hd, by simpa using hdh⟩
      by_cases hmk : m < k
      · by_cases hmh : m = h
        · subst hmh
          have hprod : (X : F[X]) ^ m = (X : F[X]) ^ 1 * (X : F[X]) ^ (m - 1) := by
            rw [← pow_add]; congr 1; omega
          rw [hprod]
          exact mul_mem_squareSubspace (hXmem 1 (by omega) (by omega))
            (hXmem (m - 1) (by omega) (by omega))
        · have hprod : (X : F[X]) ^ m = (X : F[X]) ^ 0 * (X : F[X]) ^ m := by simp
          rw [hprod]
          exact mul_mem_squareSubspace (hXmem 0 (by omega) (by omega)) (hXmem m hmk hmh)
      · by_cases hrh : m - (k - 1) = h
        · have hprod : (X : F[X]) ^ m = (X : F[X]) ^ (k - 2) * (X : F[X]) ^ (h + 1) := by
            rw [← pow_add]; congr 1; omega
          rw [hprod]
          exact mul_mem_squareSubspace (hXmem (k - 2) (by omega) (by omega))
            (hXmem (h + 1) (by omega) (by omega))
        · have hprod : (X : F[X]) ^ m =
              (X : F[X]) ^ (k - 1) * (X : F[X]) ^ (m - (k - 1)) := by
            rw [← pow_add]; congr 1; omega
          rw [hprod]
          exact mul_mem_squareSubspace (hXmem (k - 1) (by omega) (by omega))
            (hXmem (m - (k - 1)) (by omega) hrh)

end MonomialOmitField

end Polynomial

/-! ### Twisted Generalized Reed–Solomon codes -/

namespace CodingTheory

open TauCeti Polynomial

section TGRSDefinitions

variable {F ι κ : Type*} [Field F] [Fintype κ]

/-- Linear map `(Fin k → F) →ₗ[F] F[X]` sending a message vector `f` to its `(h, t, η)`-twisted
polynomial `∑ j : Fin k, f j • X ^ j + ∑ r : κ, (η r * f (h r)) • X ^ (k - 1 + t r)`. -/
def tgrsTwistedPoly {k : ℕ} (h : κ → Fin k) (t : κ → ℕ) (η : κ → F) :
    (Fin k → F) →ₗ[F] F[X] where
  toFun f :=
    (∑ j : Fin k, Polynomial.monomial (j : ℕ) (f j)) +
      ∑ r : κ, Polynomial.monomial (k - 1 + t r) (η r * f (h r))
  map_add' f g := by
    simp only [Pi.add_apply, mul_add, map_add, Finset.sum_add_distrib]
    abel
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, Finset.smul_sum,
      Polynomial.smul_monomial]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_left_comm]

/-- Explicit formula for `tgrsTwistedPoly h t η f`. -/
theorem tgrsTwistedPoly_apply {k : ℕ} (h : κ → Fin k) (t : κ → ℕ) (η : κ → F) (f : Fin k → F) :
    tgrsTwistedPoly h t η f =
      (∑ j : Fin k, Polynomial.monomial (j : ℕ) (f j)) +
        ∑ r : κ, Polynomial.monomial (k - 1 + t r) (η r * f (h r)) := (rfl)

/-- Pointwise polynomial evaluation of `tgrsTwistedPoly h t η f` at `x : F`. -/
@[simp]
theorem eval_tgrsTwistedPoly {k : ℕ} (h : κ → Fin k) (t : κ → ℕ) (η : κ → F)
    (f : Fin k → F) (x : F) :
    (tgrsTwistedPoly h t η f).eval x =
      (∑ j : Fin k, f j * x ^ (j : ℕ)) + ∑ r : κ, η r * f (h r) * x ^ (k - 1 + t r) := by
  rw [tgrsTwistedPoly_apply, Polynomial.eval_add]
  change (Polynomial.evalRingHom x) (∑ j : Fin k, Polynomial.monomial (j : ℕ) (f j)) +
    (Polynomial.evalRingHom x) (∑ r : κ, Polynomial.monomial (k - 1 + t r) (η r * f (h r))) = _
  simp [map_sum]

/-- The **twisted polynomial subspace** `tgrsPolySubspace h t η ≤ F[X]`, defined as the range of
`tgrsTwistedPoly h t η`. -/
def tgrsPolySubspace {k : ℕ} (h : κ → Fin k) (t : κ → ℕ) (η : κ → F) : Submodule F F[X] :=
  LinearMap.range (tgrsTwistedPoly h t η)

/-- `tgrsPolySubspace h t η` is the range of `tgrsTwistedPoly h t η`. -/
theorem tgrsPolySubspace_def {k : ℕ} (h : κ → Fin k) (t : κ → ℕ) (η : κ → F) :
    tgrsPolySubspace h t η = LinearMap.range (tgrsTwistedPoly h t η) := (rfl)

/-- Membership characterization for `tgrsPolySubspace h t η`. -/
@[simp, grind =]
theorem mem_tgrsPolySubspace {k : ℕ} {h : κ → Fin k} {t : κ → ℕ} {η : κ → F} {p : F[X]} :
    p ∈ tgrsPolySubspace h t η ↔ ∃ f : Fin k → F, tgrsTwistedPoly h t η f = p :=
  LinearMap.mem_range

/-- When every twist `t r` is positive, the `X ^ j`-coefficient of `tgrsTwistedPoly h t η f` for
every `j : Fin k` equals `f j`. -/
@[simp]
theorem coeff_tgrsTwistedPoly_of_lt {k : ℕ} {h : κ → Fin k} {t : κ → ℕ}
    (ht : ∀ r, 1 ≤ t r) (η : κ → F) (f : Fin k → F) (j : Fin k) :
    (tgrsTwistedPoly h t η f).coeff (j : ℕ) = f j := by
  rw [tgrsTwistedPoly_apply, Polynomial.coeff_add, Polynomial.finset_sum_coeff,
    Polynomial.finset_sum_coeff]
  have h1 : (∑ i : Fin k, (Polynomial.monomial (i : ℕ) (f i)).coeff (j : ℕ)) = f j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hne
      have hval : (i : ℕ) ≠ (j : ℕ) := fun hv ↦ hne (Fin.ext hv)
      simp [Polynomial.coeff_monomial, hval]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have h2 : (∑ r : κ, (Polynomial.monomial (k - 1 + t r) (η r * f (h r))).coeff (j : ℕ)) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hr := ht r
    have hjlt := j.isLt
    have hne : k - 1 + t r ≠ (j : ℕ) := by omega
    simp [Polynomial.coeff_monomial, hne]
  rw [h1, h2, add_zero]

/-- When all twists are positive (`∀ r, 1 ≤ t r`), `tgrsTwistedPoly h t η` is injective. -/
theorem injective_tgrsTwistedPoly {k : ℕ} {h : κ → Fin k} {t : κ → ℕ}
    (ht : ∀ r, 1 ≤ t r) (η : κ → F) :
    Function.Injective (tgrsTwistedPoly h t η) := by
  intro f g hfg
  ext j
  simpa [coeff_tgrsTwistedPoly_of_lt ht η] using congrArg (fun p : F[X] ↦ p.coeff (j : ℕ)) hfg

/-- Linear isomorphism `(Fin k → F) ≃ₗ[F] tgrsPolySubspace h t η` when all twists are positive. -/
def tgrsPolyEncodingEquiv {k : ℕ} {h : κ → Fin k} {t : κ → ℕ}
    (ht : ∀ r, 1 ≤ t r) (η : κ → F) :
    (Fin k → F) ≃ₗ[F] tgrsPolySubspace h t η :=
  LinearEquiv.ofInjective (tgrsTwistedPoly h t η) (injective_tgrsTwistedPoly ht η)

/-- `tgrsPolySubspace h t η` has exact dimension `k` whenever all twists are positive. -/
theorem finrank_tgrsPolySubspace {k : ℕ} {h : κ → Fin k} {t : κ → ℕ}
    (ht : ∀ r, 1 ≤ t r) (η : κ → F) :
    Module.finrank F (tgrsPolySubspace h t η) = k := by
  rw [← (tgrsPolyEncodingEquiv ht η).finrank_eq, Module.finrank_fin_fun]

/-- If `∀ r, 1 ≤ t r` and `∀ r, t r ≤ d`, then
`tgrsPolySubspace h t η ≤ Polynomial.degreeLT F (k + d)`. -/
theorem tgrsPolySubspace_le_degreeLT {k d : ℕ} {h : κ → Fin k} {t : κ → ℕ}
    (ht1 : ∀ r, 1 ≤ t r) (htd : ∀ r, t r ≤ d) (η : κ → F) :
    tgrsPolySubspace h t η ≤ Polynomial.degreeLT F (k + d) := by
  rintro _ ⟨f, rfl⟩
  rw [tgrsTwistedPoly_apply]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ ↦ ?_) (Submodule.sum_mem _ fun r _ ↦ ?_)
  · rw [Polynomial.mem_degreeLT]
    exact (Polynomial.degree_monomial_le _ _).trans_lt (Nat.cast_lt.mpr (by omega))
  · rw [Polynomial.mem_degreeLT]
    have := ht1 r; have := htd r; have := (h r).isLt
    exact (Polynomial.degree_monomial_le _ _).trans_lt (Nat.cast_lt.mpr (by omega))

/-- When `η = 0`, `tgrsPolySubspace h t 0` equals `Polynomial.degreeLT F k`. -/
@[simp]
theorem tgrsPolySubspace_zero_eta {k : ℕ} (h : κ → Fin k) (t : κ → ℕ) :
    tgrsPolySubspace h t (0 : κ → F) = Polynomial.degreeLT F k := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨f, rfl⟩
    simp only [tgrsTwistedPoly_apply, Pi.zero_apply, zero_mul, map_zero, Finset.sum_const_zero,
      add_zero]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [Polynomial.mem_degreeLT]
    exact (Polynomial.degree_monomial_le _ _).trans_lt (Nat.cast_lt.mpr j.isLt)
  · intro p hp
    refine ⟨fun j ↦ p.coeff (j : ℕ), ?_⟩
    simp only [tgrsTwistedPoly_apply, Pi.zero_apply, zero_mul, map_zero, Finset.sum_const_zero,
      add_zero]
    ext m
    rw [Polynomial.finset_sum_coeff]
    simp only [Polynomial.coeff_monomial]
    by_cases hmk : m < k
    · rw [Finset.sum_eq_single (⟨m, hmk⟩ : Fin k)]
      · simp
      · intro j _ hne
        have hval : (j : ℕ) ≠ m := fun hv ↦ hne (Fin.ext hv)
        simp [hval]
      · intro hm; exact absurd (Finset.mem_univ (⟨m, hmk⟩ : Fin k)) hm
    · rw [Finset.sum_eq_zero]
      · rcases Nat.eq_zero_or_pos k with rfl | _
        · rw [Polynomial.mem_degreeLT, Nat.cast_zero] at hp
          have hp0 : p = 0 := Polynomial.degree_eq_bot.mp (by
            cases hd : p.degree with
            | bot => rfl
            | coe d =>
              rw [hd] at hp
              exact absurd hp (not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le d))))
          simp [hp0]
        · exact (Polynomial.coeff_eq_zero_of_degree_lt
            ((Polynomial.mem_degreeLT.mp hp).trans_le
              (Nat.cast_le.mpr (Nat.le_of_not_lt hmk)))).symm
      · intro j _
        have hval : (j : ℕ) ≠ m := Nat.ne_of_lt (lt_of_lt_of_le j.isLt (Nat.le_of_not_lt hmk))
        simp [hval]

/-- The **Twisted Generalized Reed–Solomon (TGRS) code** `tgrsCode α v h t η ≤ ι → F`, defined as
the `v`-weighted evaluation on `α` of `tgrsPolySubspace h t η`. -/
def tgrsCode {k : ℕ} (α : ι → F) (v : ι → Fˣ) (h : κ → Fin k) (t : κ → ℕ) (η : κ → F) :
    LinearCode F ι :=
  (tgrsPolySubspace h t η).map (grsFullEvalLinearMap α v)

/-- Defining polynomial-evaluation presentation of `tgrsCode`. -/
theorem tgrsCode_def {k : ℕ} (α : ι → F) (v : ι → Fˣ) (h : κ → Fin k) (t : κ → ℕ) (η : κ → F) :
    tgrsCode α v h t η = (tgrsPolySubspace h t η).map (grsFullEvalLinearMap α v) := (rfl)

/-- Membership characterization for `tgrsCode α v h t η`. -/
@[simp, grind =]
theorem mem_tgrsCode {k : ℕ} {α : ι → F} {v : ι → Fˣ} {h : κ → Fin k} {t : κ → ℕ} {η : κ → F}
    {x : ι → F} :
    x ∈ tgrsCode α v h t η ↔
      ∃ f : Fin k → F, grsFullEvalLinearMap α v (tgrsTwistedPoly h t η f) = x := by
  rw [tgrsCode_def, Submodule.mem_map]
  exact ⟨fun ⟨_, ⟨f, rfl⟩, hx⟩ ↦ ⟨f, hx⟩, fun ⟨f, hx⟩ ↦ ⟨_, ⟨f, rfl⟩, hx⟩⟩

/-- The unweighted **Twisted Reed–Solomon (TRS) code** `trsCode α h t η := tgrsCode α 1 h t η`. -/
def trsCode {k : ℕ} (α : ι → F) (h : κ → Fin k) (t : κ → ℕ) (η : κ → F) : LinearCode F ι :=
  tgrsCode α 1 h t η

/-- `trsCode α h t η` is `tgrsCode α 1 h t η`. -/
theorem trsCode_def {k : ℕ} (α : ι → F) (h : κ → Fin k) (t : κ → ℕ) (η : κ → F) :
    trsCode α h t η = tgrsCode α 1 h t η := (rfl)

/-- When `η = 0`, `tgrsCode α v h t 0` coincides with `grsCode α v k`. -/
@[simp]
theorem tgrsCode_zero_eta {k : ℕ} (α : ι → F) (v : ι → Fˣ) (h : κ → Fin k) (t : κ → ℕ) :
    tgrsCode α v h t (0 : κ → F) = grsCode α v k := by
  rw [tgrsCode_def, tgrsPolySubspace_zero_eta, grsCode_eq_map_degreeLT]

/-- When the twist index type `κ` is empty, `tgrsCode α v h t η` coincides with `grsCode α v k`. -/
theorem tgrsCode_of_isEmpty [IsEmpty κ] {k : ℕ} (α : ι → F) (v : ι → Fˣ)
    (h : κ → Fin k) (t : κ → ℕ) (η : κ → F) :
    tgrsCode α v h t η = grsCode α v k := by
  have heq : η = 0 := Subsingleton.elim _ _
  rw [heq, tgrsCode_zero_eta]

end TGRSDefinitions

section TGRSDimensionAndIntersection

variable {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ]

/-- Under `k ≤ Fintype.card ι`, `∀ r, 1 ≤ t r`, and `∀ r, t r ≤ Fintype.card ι - k`,
`tgrsPolySubspace h t η` is contained in `Polynomial.degreeLT F (Fintype.card ι)`. -/
theorem tgrsPolySubspace_le_degreeLT_card {k : ℕ} (hk : k ≤ Fintype.card ι)
    {h : κ → Fin k} {t : κ → ℕ} (ht1 : ∀ r, 1 ≤ t r)
    (htn : ∀ r, t r ≤ Fintype.card ι - k) (η : κ → F) :
    tgrsPolySubspace h t η ≤ Polynomial.degreeLT F (Fintype.card ι) :=
  (tgrsPolySubspace_le_degreeLT ht1 htn η).trans_eq (by rw [Nat.add_sub_of_le hk])

/-- Linear encoding isomorphism `(Fin k → F) ≃ₗ[F] tgrsCode α v h t η`. -/
def tgrsEncodingEquiv {k : ℕ} {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    (hk : k ≤ Fintype.card ι) {h : κ → Fin k} {t : κ → ℕ}
    (ht1 : ∀ r, 1 ≤ t r) (htn : ∀ r, t r ≤ Fintype.card ι - k) (η : κ → F) :
    (Fin k → F) ≃ₗ[F] tgrsCode α v h t η :=
  (LinearEquiv.ofInjective ((grsFullEvalLinearMap α v).comp (tgrsTwistedPoly h t η)) (by
    intro f g hfg
    have hmem := tgrsPolySubspace_le_degreeLT_card (h := h) hk ht1 htn η
    have hp : tgrsTwistedPoly h t η f = tgrsTwistedPoly h t η g :=
      injectiveOn_degreeLT_grsFullEvalLinearMap hα v (hmem ⟨f, rfl⟩) (hmem ⟨g, rfl⟩) hfg
    exact injective_tgrsTwistedPoly ht1 η hp)).trans
    (LinearEquiv.ofEq _ _ (by
      rw [LinearMap.range_comp, ← tgrsPolySubspace_def, ← tgrsCode_def]))

/-- **Dimension of a TGRS code**: when `α` is injective, `k ≤ Fintype.card ι`, `1 ≤ t r`, and
`t r ≤ Fintype.card ι - k`, `tgrsCode α v h t η` has exact dimension `k`. -/
theorem finrank_tgrsCode {k : ℕ} {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    (hk : k ≤ Fintype.card ι) {h : κ → Fin k} {t : κ → ℕ}
    (ht1 : ∀ r, 1 ≤ t r) (htn : ∀ r, t r ≤ Fintype.card ι - k) (η : κ → F) :
    Module.finrank F (tgrsCode α v h t η) = k := by
  rw [← (tgrsEncodingEquiv hα v hk ht1 htn η).finrank_eq, Module.finrank_fin_fun]

/-- **Exact polynomial intersection of TGRS and GRS**: when `t` is injective, `∀ r, 1 ≤ t r`, and
`∀ r, η r ≠ 0`, `tgrsPolySubspace h t η ⊓ Polynomial.degreeLT F k` equals
`Polynomial.monomialOmit F k (Fin.val '' Set.range h)`. -/
theorem tgrsPolySubspace_inf_degreeLT {k : ℕ} {h : κ → Fin k} {t : κ → ℕ}
    (ht_inj : Function.Injective t) (ht1 : ∀ r, 1 ≤ t r)
    {η : κ → F} (hη : ∀ r, η r ≠ 0) :
    tgrsPolySubspace h t η ⊓ Polynomial.degreeLT F k =
      Polynomial.monomialOmit F k (Fin.val '' Set.range h) := by
  ext p
  rw [Submodule.mem_inf, mem_tgrsPolySubspace, Polynomial.mem_monomialOmit]
  constructor
  · rintro ⟨⟨f, rfl⟩, hpdeg⟩
    refine ⟨hpdeg, ?_⟩
    rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
    rw [coeff_tgrsTwistedPoly_of_lt ht1 η f (h r)]
    have hkn : 1 ≤ k := Nat.one_le_of_lt (h r).isLt
    have hc0 : (tgrsTwistedPoly h t η f).coeff (k - 1 + t r) = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt
        ((Polynomial.mem_degreeLT.mp hpdeg).trans_le (Nat.cast_le.mpr (by have := ht1 r; omega)))
    rw [tgrsTwistedPoly_apply, Polynomial.coeff_add, Polynomial.finset_sum_coeff,
      Polynomial.finset_sum_coeff] at hc0
    have hlow : (∑ j : Fin k, (Polynomial.monomial (j : ℕ) (f j)).coeff (k - 1 + t r)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have := j.isLt; have := ht1 r
      have hne : (j : ℕ) ≠ k - 1 + t r := by omega
      simp [Polynomial.coeff_monomial, hne]
    have hhigh : (∑ s : κ,
        (Polynomial.monomial (k - 1 + t s) (η s * f (h s))).coeff (k - 1 + t r)) =
        η r * f (h r) := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hsr
        have hts : t s ≠ t r := fun h ↦ hsr (ht_inj h)
        have hne : k - 1 + t s ≠ k - 1 + t r := by omega
        rw [Polynomial.coeff_monomial_apply, ite_eq_right_iff]
        exact fun h ↦ absurd h hne
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [hlow, hhigh, zero_add, mul_eq_zero] at hc0
    exact hc0.resolve_left (hη r)
  · rintro ⟨hpdeg, hpvan⟩
    refine ⟨⟨fun j ↦ p.coeff (j : ℕ), ?_⟩, hpdeg⟩
    have htwist : ∀ r : κ, p.coeff (h r : ℕ) = 0 :=
      fun r ↦ hpvan (h r : ℕ) ⟨h r, ⟨r, rfl⟩, rfl⟩
    rw [tgrsTwistedPoly_apply]
    have h2 : (∑ r : κ,
        Polynomial.monomial (k - 1 + t r) (η r * p.coeff (h r : ℕ))) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp [htwist r]
    rw [h2, add_zero]
    ext m
    rw [Polynomial.finset_sum_coeff]
    simp only [Polynomial.coeff_monomial]
    by_cases hmk : m < k
    · rw [Finset.sum_eq_single (⟨m, hmk⟩ : Fin k)]
      · simp
      · intro j _ hne
        have hval : (j : ℕ) ≠ m := fun hv ↦ hne (Fin.ext hv)
        simp [hval]
      · intro hm; exact absurd (Finset.mem_univ (⟨m, hmk⟩ : Fin k)) hm
    · rw [Finset.sum_eq_zero]
      · rcases Nat.eq_zero_or_pos k with rfl | _
        · rw [Polynomial.mem_degreeLT, Nat.cast_zero] at hpdeg
          have hp0 : p = 0 := Polynomial.degree_eq_bot.mp (by
            cases hd : p.degree with
            | bot => rfl
            | coe d =>
              rw [hd] at hpdeg
              exact absurd hpdeg (not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le d))))
          simp [hp0]
        · exact (Polynomial.coeff_eq_zero_of_degree_lt
            ((Polynomial.mem_degreeLT.mp hpdeg).trans_le
              (Nat.cast_le.mpr (Nat.le_of_not_lt hmk)))).symm
      · intro j _
        have hval : (j : ℕ) ≠ m := Nat.ne_of_lt (lt_of_lt_of_le j.isLt (Nat.le_of_not_lt hmk))
        simp [hval]

/-- **Code-level intersection of TGRS and GRS**: under injective `α`, injective `t`, `1 ≤ t r`,
`t r ≤ Fintype.card ι - k`, and `η r ≠ 0`, `tgrsCode α v h t η ⊓ grsCode α v k` equals the
evaluation of `Polynomial.monomialOmit F k (Fin.val '' Set.range h)`. -/
theorem tgrsCode_inf_grsCode {k : ℕ} {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    (hk : k ≤ Fintype.card ι) {h : κ → Fin k} {t : κ → ℕ}
    (ht_inj : Function.Injective t) (ht1 : ∀ r, 1 ≤ t r)
    (htn : ∀ r, t r ≤ Fintype.card ι - k) {η : κ → F} (hη : ∀ r, η r ≠ 0) :
    tgrsCode α v h t η ⊓ grsCode α v k =
      (Polynomial.monomialOmit F k (Fin.val '' Set.range h)).map (grsFullEvalLinearMap α v) := by
  rw [tgrsCode_def, grsCode_eq_map_degreeLT, ← tgrsPolySubspace_inf_degreeLT ht_inj ht1 hη]
  refine le_antisymm ?_ (le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right))
  rintro x ⟨⟨p, hp, rfl⟩, ⟨q, hq, hqp⟩⟩
  have hpdeg : p ∈ Polynomial.degreeLT F (Fintype.card ι) :=
    tgrsPolySubspace_le_degreeLT_card hk ht1 htn η hp
  have hqdeg : q ∈ Polynomial.degreeLT F (Fintype.card ι) :=
    (Polynomial.degreeLT_mono (R := F) hk) hq
  have hpq : p = q := injectiveOn_degreeLT_grsFullEvalLinearMap hα v hpdeg hqdeg hqp.symm
  exact Submodule.mem_map_of_mem ⟨hp, hpq ▸ hq⟩

/-- When `h` and `t` are both injective and `η` is everywhere nonzero, the intersection
`tgrsCode α v h t η ⊓ grsCode α v k` has exact dimension `k - Fintype.card κ`. -/
theorem finrank_tgrsCode_inf_grsCode {k : ℕ} {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    (hk : k ≤ Fintype.card ι) {h : κ → Fin k} (hh_inj : Function.Injective h)
    {t : κ → ℕ} (ht_inj : Function.Injective t) (ht1 : ∀ r, 1 ≤ t r)
    (htn : ∀ r, t r ≤ Fintype.card ι - k) {η : κ → F} (hη : ∀ r, η r ≠ 0) :
    Module.finrank F (tgrsCode α v h t η ⊓ grsCode α v k : Submodule F (ι → F)) =
      k - Fintype.card κ := by
  classical
  rw [tgrsCode_inf_grsCode hα v hk ht_inj ht1 htn hη, ← LinearMap.range_domRestrict]
  have hinj : Function.Injective ((grsFullEvalLinearMap α v).domRestrict
      (Polynomial.monomialOmit F k (Fin.val '' Set.range h))) := by
    intro p q hpq
    have hle := (Polynomial.monomialOmit_le_degreeLT k (Fin.val '' Set.range h)).trans
      (Polynomial.degreeLT_mono (R := F) hk)
    exact Subtype.ext (injectiveOn_degreeLT_grsFullEvalLinearMap hα v (hle p.2) (hle q.2) hpq)
  rw [LinearMap.finrank_range_of_inj hinj, Polynomial.finrank_monomialOmit]
  have hcard : ((Finset.range k).filter (· ∈ (Fin.val '' Set.range h))).card =
      Fintype.card κ := by
    rw [← Finset.card_univ]
    symm
    refine Finset.card_bij (fun (r : κ) _ ↦ (h r : ℕ))
      (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (h r).isLt, ⟨h r, ⟨r, rfl⟩, rfl⟩⟩)
      (fun r₁ _ r₂ _ heq ↦ hh_inj (Fin.ext heq))
      (fun m hm ↦ by
        obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩⟩ := Finset.mem_filter.mp hm
        exact ⟨r, Finset.mem_univ r, rfl⟩)
  rw [hcard]

end TGRSDimensionAndIntersection

/-- Monomial equivalence preserves the dimension of the Schur square of a linear code. -/
theorem finrank_schurSquare_eq_of_isMonomialEquivalent {F ι ι' : Type*} [Field F]
    {C : LinearCode F ι} {D : LinearCode F ι'} (hCD : IsMonomialEquivalent C D) :
    Module.finrank F (schurSquare C) = Module.finrank F (schurSquare D) := by
  obtain ⟨u, e, rfl⟩ := isMonomialEquivalent_iff.mp hCD
  have hsq : schurSquare (C.map (monomialEquiv u e).toLinearMap) =
      (schurSquare C).map (monomialEquiv (u * u) e).toLinearMap := by
    refine le_antisymm ?_ ?_
    · rw [schurSquare_def, schurCode_def, Submodule.span_le]
      rintro _ ⟨x, ⟨a, ha, rfl⟩, y, ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨a * b, mul_mem_schurSquare ha hb, ?_⟩
      ext j
      simp only [LinearEquiv.coe_coe, monomialEquiv_apply, Pi.mul_apply, Units.val_mul]
      ring
    · rw [Submodule.map_le_iff_le_comap, schurSquare_def, schurCode_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      change monomialEquiv (u * u) e (a * b) ∈
        schurSquare (C.map (monomialEquiv u e).toLinearMap)
      have heq : monomialEquiv (u * u) e (a * b) =
          monomialEquiv u e a * monomialEquiv u e b := by
        ext j
        simp only [monomialEquiv_apply, Pi.mul_apply, Units.val_mul]
        ring
      rw [heq]
      exact mul_mem_schurSquare (Submodule.mem_map_of_mem ha) (Submodule.mem_map_of_mem hb)
  rw [hsq, LinearEquiv.finrank_map_eq]

/-! ### Concrete `[6, 3, 4]_{13}` MDS non-GRS witness over `ZMod 13` -/

section ConcreteWitnessesZMod13

local instance instFactPrimeThirteen : Fact (Nat.Prime 13) :=
  ⟨by decide⟩

/-- The order-`6` multiplicative subgroup `{1, 3, 4, 9, 10, 12}` of nonzero squares in `ZMod 13`. -/
def zmod13Squares : Finset (ZMod 13) := {1, 3, 4, 9, 10, 12}

private theorem card_zmod13Squares : zmod13Squares.card = 6 := by decide

private theorem pow_six_eq_one_of_mem_zmod13Squares {x : ZMod 13} (hx : x ∈ zmod13Squares) :
    x ^ 6 = 1 := by
  revert x; decide

/-- Non-MDS single-twist TRS witness over `ZMod 13`: for `η = 12` (`-1 mod 13`),
`trsCode Subtype.val ![0] ![1] ![12]` on `zmod13Squares` has a nonzero codeword of weight `3 < 4`
and is therefore not MDS. -/
theorem not_isMDS_trsCode_zmod13_eta_twelve :
    ¬ IsMDS (trsCode (Subtype.val : zmod13Squares → ZMod 13)
      (![0] : Fin 1 → Fin 3) (![1] : Fin 1 → ℕ) (![12] : Fin 1 → ZMod 13)) := by
  intro hmds
  let C := trsCode (Subtype.val : zmod13Squares → ZMod 13)
    (![0] : Fin 1 → Fin 3) (![1] : Fin 1 → ℕ) (![12] : Fin 1 → ZMod 13)
  have hcard : Fintype.card zmod13Squares = 6 := by
    rw [Fintype.card_coe]; exact card_zmod13Squares
  have hdim : Module.finrank (ZMod 13) C = 3 :=
    finrank_tgrsCode Subtype.val_injective 1 (by omega)
      (fun r ↦ by fin_cases r; simp) (fun r ↦ by fin_cases r; simp [hcard]) _
  let I : Finset zmod13Squares :=
    {⟨1, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩}
  have hIcard : I.card = 3 := by decide
  let s : Set zmod13Squares := { x | x ∉ I }
  have hs_ncard : s.ncard = Fintype.card zmod13Squares - Module.finrank (ZMod 13) C := by
    have hsc : s = (I : Set zmod13Squares)ᶜ := rfl
    rw [hsc, Set.ncard_compl, Set.ncard_coe_finset, hIcard, Nat.card_eq_fintype_card, hcard, hdim]
  have hsh_bot : shorten C s = ⊥ :=
    (isMDS_iff_forall_shorten_eq_bot hmds.ne_bot).mp hmds s hs_ncard
  let f : Fin 3 → ZMod 13 := ![1, 0, 0]
  let w : zmod13Squares → ZMod 13 :=
    grsFullEvalLinearMap Subtype.val 1 (tgrsTwistedPoly ![0] ![1] ![12] f)
  let y : s → ZMod 13 := fun j ↦ w j.1
  have hy_mem : y ∈ shorten C s := by
    refine mem_shorten.mpr ⟨w, mem_tgrsCode.mpr ⟨f, rfl⟩, fun i hi ↦ ?_, fun _ ↦ rfl⟩
    have hiI : i ∈ I := by simpa [s] using hi
    simp only [w, grsFullEvalLinearMap_apply, Pi.one_apply, Units.val_one, one_mul,
      eval_tgrsTwistedPoly]
    revert i hiI; decide
  rw [hsh_bot, Submodule.mem_bot] at hy_mem
  have hy4 := congrFun hy_mem ⟨⟨4, by decide⟩, by decide⟩
  simp only [y, w, grsFullEvalLinearMap_apply, Pi.one_apply, Units.val_one, one_mul,
    eval_tgrsTwistedPoly, Pi.zero_apply] at hy4
  revert hy4; decide

/-- `[6, 3, 4]_{13}` MDS single-twist TRS witness over `ZMod 13` with `η = 2`. -/
theorem isMDS_trsCode_zmod13_eta_two :
    IsMDS (trsCode (Subtype.val : zmod13Squares → ZMod 13)
      (![0] : Fin 1 → Fin 3) (![1] : Fin 1 → ℕ) (![2] : Fin 1 → ZMod 13)) := by
  let C := trsCode (Subtype.val : zmod13Squares → ZMod 13)
    (![0] : Fin 1 → Fin 3) (![1] : Fin 1 → ℕ) (![2] : Fin 1 → ZMod 13)
  have hcard : Fintype.card zmod13Squares = 6 := by
    rw [Fintype.card_coe]; exact card_zmod13Squares
  have hdim : Module.finrank (ZMod 13) C = 3 :=
    finrank_tgrsCode Subtype.val_injective 1 (by omega)
      (fun r ↦ by fin_cases r; simp) (fun r ↦ by fin_cases r; simp [hcard]) _
  have hne_bot : C ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  rw [isMDS_iff_forall_shorten_eq_bot hne_bot]
  intro s hs
  classical
  let I : Finset zmod13Squares := Finset.univ.filter (· ∉ s)
  have hs_eq : s = { x | x ∉ I } := by ext x; simp [I]
  have hIcard : I.card = 3 := by
    have hsc : (I : Set zmod13Squares) = sᶜ := by ext x; simp [I]
    have hnc := Set.ncard_coe_finset I
    rw [hsc, Set.ncard_compl, Nat.card_eq_fintype_card, hcard, hs, hcard, hdim] at hnc
    omega
  rw [hs_eq, eq_bot_iff]
  intro y hy
  dsimp only [C] at hy
  rw [trsCode_def, tgrsCode_def,
    mem_shorten_map_grsFullEvalLinearMap_iff Subtype.val_injective] at hy
  obtain ⟨g, hgP, rfl⟩ := hy
  obtain ⟨f, hfg⟩ := mem_tgrsPolySubspace.mp hgP
  by_cases hg0 : g = 0
  · subst hg0; simp [map_zero]
  · exfalso
    have hpdeg : tgrsTwistedPoly (![0] : Fin 1 → Fin 3) ![1] ![2] f ∈
        Polynomial.degreeLT (ZMod 13) 4 :=
      tgrsPolySubspace_le_degreeLT (d := 1) (fun r ↦ by fin_cases r; simp)
        (fun r ↦ by fin_cases r; rfl) ![2] ⟨f, rfl⟩
    rw [hfg] at hpdeg
    have hgdeg : g ∈ Polynomial.degreeLT (ZMod 13) 1 := by
      simpa [hIcard] using
        (vanishingPoly_mul_mem_degreeLT_iff Subtype.val I 4 g).mp hpdeg
    have hgnat : g.natDegree = 0 := by
      have := (Polynomial.natDegree_lt_iff_degree_lt hg0).mpr (Polynomial.mem_degreeLT.mp hgdeg)
      omega
    have hgeq : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hgnat
    set c : ZMod 13 := g.coeff 0
    have hc0 : c ≠ 0 := fun hc ↦ hg0 (by rw [hgeq, hc, map_zero])
    have hc3 : (tgrsTwistedPoly (![0] : Fin 1 → Fin 3) ![1] ![2] f).coeff 3 = 2 * f 0 := by
      rw [tgrsTwistedPoly_apply, Polynomial.coeff_add, Polynomial.finset_sum_coeff,
        Polynomial.finset_sum_coeff]
      simp [Fin.sum_univ_three, Polynomial.coeff_monomial]
    have hv3 : (vanishingPoly Subtype.val I * Polynomial.C c).coeff 3 = c := by
      rw [mul_comm, Polynomial.C_mul', AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
        ← hIcard, ← natDegree_vanishingPoly Subtype.val I,
        ← Polynomial.leadingCoeff, (monic_vanishingPoly Subtype.val I).leadingCoeff, mul_one]
    have hcf : 2 * f 0 = c := by
      rw [← hc3, hfg, hgeq, hv3]
    have hf0_ne : f 0 ≠ 0 := fun h0 ↦ hc0 (by rw [← hcf, h0, mul_zero])
    have hev0 : (tgrsTwistedPoly (![0] : Fin 1 → Fin 3) ![1] ![2] f).eval 0 = f 0 := by
      rw [eval_tgrsTwistedPoly]
      simp [Fin.sum_univ_three]
    have hev_prod : (vanishingPoly Subtype.val I * Polynomial.C c).eval 0 =
        -(∏ i ∈ I, i.1) * (2 * f 0) := by
      rw [Polynomial.eval_mul, eval_vanishingPoly, Polynomial.eval_C, ← hcf]
      have hneg : (∏ i ∈ I, (0 - i.1)) = -(∏ i ∈ I, i.1) := by
        have h1 : (∏ i ∈ I, (0 - i.1)) = ∏ i ∈ I, ((-1 : ZMod 13) * i.1) :=
          Finset.prod_congr rfl fun i _ ↦ by ring
        rw [h1, Finset.prod_mul_distrib, Finset.prod_const, hIcard]
        ring
      rw [hneg]
    have hprod_eq : (∏ i ∈ I, i.1) = 6 := by
      have h0eq : f 0 = -(∏ i ∈ I, i.1) * (2 * f 0) :=
        hev0.symm.trans (by rw [hfg, hgeq, hev_prod])
      have hmul : (1 + 2 * ∏ i ∈ I, i.1) * f 0 = 0 := by
        calc
          (1 + 2 * ∏ i ∈ I, i.1) * f 0 = f 0 + (∏ i ∈ I, i.1) * (2 * f 0) := by ring
          _ = (-∏ i ∈ I, i.1) * (2 * f 0) + (∏ i ∈ I, i.1) * (2 * f 0) :=
            congrArg (· + (∏ i ∈ I, i.1) * (2 * f 0)) h0eq
          _ = 0 := by ring
      have hlin : 1 + 2 * ∏ i ∈ I, i.1 = 0 := (mul_eq_zero.mp hmul).resolve_right hf0_ne
      have h6 : (2 : ZMod 13) * 6 + 1 = 0 := by decide
      have h2ne : (2 : ZMod 13) ≠ 0 := by decide
      exact mul_left_cancel₀ h2ne (by
        calc
          2 * (∏ i ∈ I, i.1) = (1 + 2 * ∏ i ∈ I, i.1) - 1 := by ring
          _ = 0 - 1 := by rw [hlin]
          _ = 2 * 6 := by rw [← h6]; ring)
    have hpow1 : (∏ i ∈ I, i.1) ^ 6 = 1 := by
      rw [← Finset.prod_pow]
      exact Finset.prod_eq_one fun i _ ↦ pow_six_eq_one_of_mem_zmod13Squares i.2
    rw [hprod_eq] at hpow1
    revert hpow1; decide

/-- The Schur square of the `[6, 3, 4]_{13}` MDS TRS code `trsCode Subtype.val ![0] ![1] ![2]`
equals the full ambient space `⊤` (dimension `6`). -/
theorem schurSquare_trsCode_zmod13_eta_two_eq_top :
    schurSquare (trsCode (Subtype.val : zmod13Squares → ZMod 13)
      (![0] : Fin 1 → Fin 3) (![1] : Fin 1 → ℕ) (![2] : Fin 1 → ZMod 13)) = ⊤ := by
  let P := tgrsPolySubspace (![0] : Fin 1 → Fin 3) (![1] : Fin 1 → ℕ) (![2] : Fin 1 → ZMod 13)
  let ev := grsFullEvalLinearMap (Subtype.val : zmod13Squares → ZMod 13) 1
  rw [trsCode_def, tgrsCode_def, schurSquare_map_grsFullEvalLinearMap, one_mul]
  have h1p : (1 + 2 * (X : (ZMod 13)[X]) ^ 3) ∈ P := by
    refine ⟨![1, 0, 0], ?_⟩
    rw [tgrsTwistedPoly_apply]
    simp [Fin.sum_univ_three, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_ofNat]
  have hXp : (X : (ZMod 13)[X]) ∈ P := by
    refine ⟨![0, 1, 0], ?_⟩
    rw [tgrsTwistedPoly_apply]
    simp [Fin.sum_univ_three, ← Polynomial.C_mul_X_pow_eq_monomial]
  have hX2p : (X : (ZMod 13)[X]) ^ 2 ∈ P := by
    refine ⟨![0, 0, 1], ?_⟩
    rw [tgrsTwistedPoly_apply]
    simp [Fin.sum_univ_three, ← Polynomial.C_mul_X_pow_eq_monomial]
  set S := (Polynomial.squareSubspace P).map ev
  have hX2s : ev (X ^ 2) ∈ S := Submodule.mem_map_of_mem (by
    simpa [sq] using Polynomial.mul_mem_squareSubspace hXp hXp)
  have hX3s : ev (X ^ 3) ∈ S := Submodule.mem_map_of_mem (by
    have : (X : (ZMod 13)[X]) * X ^ 2 = X ^ 3 := by ring
    exact this ▸ Polynomial.mul_mem_squareSubspace hXp hX2p)
  have hX4s : ev (X ^ 4) ∈ S := Submodule.mem_map_of_mem (by
    have : (X : (ZMod 13)[X]) ^ 2 * X ^ 2 = X ^ 4 := by ring
    exact this ▸ Polynomial.mul_mem_squareSubspace hX2p hX2p)
  have hXs : ev X ∈ S := by
    have hprod : ev (X * (1 + 2 * X ^ 3)) ∈ S :=
      Submodule.mem_map_of_mem (Polynomial.mul_mem_squareSubspace hXp h1p)
    have hrel : ev X = ev (X * (1 + 2 * X ^ 3)) - (2 : ZMod 13) • ev (X ^ 4) := by
      ext j; simp [ev]; ring
    rw [hrel]
    exact Submodule.sub_mem _ hprod (Submodule.smul_mem _ _ hX4s)
  have hX5s : ev (X ^ 5) ∈ S := by
    have hprod : ev (X ^ 2 * (1 + 2 * X ^ 3)) ∈ S :=
      Submodule.mem_map_of_mem (Polynomial.mul_mem_squareSubspace hX2p h1p)
    have hrel : ev (X ^ 5) =
        (7 : ZMod 13) • (ev (X ^ 2 * (1 + 2 * X ^ 3)) - ev (X ^ 2)) := by
      ext j
      simp only [ev, grsFullEvalLinearMap_apply, Pi.smul_apply, Pi.sub_apply, Pi.one_apply,
        smul_eq_mul, Units.val_one, one_mul, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X]
      have h72 : (7 : ZMod 13) * 2 = 1 := by decide
      calc
        (j.1 : ZMod 13) ^ 5 = (7 * 2) * (j.1 : ZMod 13) ^ 5 := by rw [h72, one_mul]
        _ = 7 * ((j.1 : ZMod 13) ^ 2 * (1 + 2 * (j.1 : ZMod 13) ^ 3) -
              (j.1 : ZMod 13) ^ 2) := by ring
    rw [hrel]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hprod hX2s)
  have h1s : ev 1 ∈ S := by
    have hprod : ev ((1 + 2 * X ^ 3) * (1 + 2 * X ^ 3)) ∈ S :=
      Submodule.mem_map_of_mem (Polynomial.mul_mem_squareSubspace h1p h1p)
    have hrel : ev 1 =
        (8 : ZMod 13) • (ev ((1 + 2 * X ^ 3) * (1 + 2 * X ^ 3)) - (4 : ZMod 13) • ev (X ^ 3)) := by
      ext j
      simp only [ev, grsFullEvalLinearMap_apply, Pi.smul_apply, Pi.sub_apply, Pi.one_apply,
        smul_eq_mul, Units.val_one, one_mul, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X]
      have hj6 : (j.1 : ZMod 13) ^ 6 = 1 := pow_six_eq_one_of_mem_zmod13Squares j.2
      have h85 : (8 : ZMod 13) * 5 = 1 := by decide
      calc
        (1 : ZMod 13) = 8 * 5 := h85.symm
        _ = 8 * (1 + 4 * (j.1 : ZMod 13) ^ 6) := by rw [hj6]; ring
        _ = 8 * ((1 + 2 * (j.1 : ZMod 13) ^ 3) * (1 + 2 * (j.1 : ZMod 13) ^ 3) -
              4 * (j.1 : ZMod 13) ^ 3) := by ring
    rw [hrel]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hprod (Submodule.smul_mem _ _ hX3s))
  rw [eq_top_iff, ← reedSolomonCode_eq_top_of_card_le Subtype.val_injective (k := 6)
    (by rw [Fintype.card_coe, card_zmod13Squares]), reedSolomonCode_eq_map_degreeLT,
    Submodule.map_le_iff_le_comap]
  intro p hp
  have hpeq : p = ∑ m ∈ Finset.range 6, p.coeff m • (X : (ZMod 13)[X]) ^ m := by
    ext r
    rw [Polynomial.finset_sum_coeff]
    simp only [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow, smul_eq_mul]
    by_cases hr : r < 6
    · rw [Finset.sum_eq_single r]
      · simp
      · intro m _ hm; simp [hm.symm]
      · intro hm; exact absurd (Finset.mem_range.mpr hr) hm
    · rw [Polynomial.coeff_eq_zero_of_degree_lt
        ((Polynomial.mem_degreeLT.mp hp).trans_le (Nat.cast_le.mpr (Nat.le_of_not_lt hr))),
        Finset.sum_eq_zero]
      intro m hm
      have hne : m ≠ r := Nat.ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hm)
        (Nat.le_of_not_lt hr))
      simp [hne.symm]
  rw [hpeq]
  refine Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ ?_
  rw [Submodule.mem_comap]
  rw [Finset.mem_range] at hm
  interval_cases m
  · simpa using h1s
  · simpa using hXs
  · simpa using hX2s
  · simpa using hX3s
  · simpa using hX4s
  · simpa using hX5s

/-- The `[6, 3, 4]_{13}` MDS TRS code `trsCode Subtype.val ![0] ![1] ![2]` is not monomially
equivalent to any Generalized Reed–Solomon code `grsCode α' v' 3`. -/
theorem not_isMonomialEquivalent_trsCode_zmod13_grsCode {ι' : Type*}
    (α' : ι' → ZMod 13) (v' : ι' → (ZMod 13)ˣ) :
    ¬ IsMonomialEquivalent
      (trsCode (Subtype.val : zmod13Squares → ZMod 13)
        (![0] : Fin 1 → Fin 3) (![1] : Fin 1 → ℕ) (![2] : Fin 1 → ZMod 13))
      (grsCode α' v' 3) := by
  intro hmeq
  have hdim_eq := finrank_schurSquare_eq_of_isMonomialEquivalent hmeq
  rw [schurSquare_trsCode_zmod13_eta_two_eq_top, finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_zmod13Squares,
    grsCode_schurSquare α' v' (by omega), grsCode_eq_map_degreeLT] at hdim_eq
  have hle : Module.finrank (ZMod 13)
      ((Polynomial.degreeLT (ZMod 13) (2 * 3 - 1)).map (grsFullEvalLinearMap α' (v' * v'))) ≤ 5 :=
    (Submodule.finrank_map_le _ _).trans_eq (Polynomial.finrank_degreeLT 5)
  omega

end ConcreteWitnessesZMod13

end CodingTheory
