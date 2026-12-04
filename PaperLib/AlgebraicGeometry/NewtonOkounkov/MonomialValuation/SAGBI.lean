module

public import PaperLib.AlgebraicGeometry.NewtonOkounkov.MonomialValuation.SignedOrder
public import PaperLib.RingTheory.Groebner.UniversalBasis

/-!
# Dickson Well-Foundedness, Monomial-Order Valuations, SAGBI Equivalence, and Robbiano–Sweedler

When the variable index type `σ` is finite and an additive equivalence `e : (σ →₀ ℕ) ≃+ S`
satisfies the positive-cone condition `0 ≤ e a` for all `a`, Dickson's lemma
(`MonomialOrder.wellFoundedLT_of_addEquiv`) guarantees well-founded ascent on the valuation
semigroup of `MvPolynomial.oppositeDegreeValuationOfAddEquiv e k` and identifies Khovanskii bases
with SAGBI bases for `MonomialOrder.ofAddEquiv e h0`. Specializing to any `m : MonomialOrder σ`
defines `m.oppositeDegreeValuation k`, establishes one-dimensional leaves, well-founded ascent, and
the SAGBI–Khovanskii equivalence, and transports the Robbiano–Sweedler non-finiteness theorem to
Khovanskii bases.

## Main declarations

* `MvPolynomial`: `wellFoundedGT_semigroup_oppositeDegreeValuationOfAddEquiv`,
  `wellFoundedGT_semigroup_restrictSubalgebra_oppositeDegreeValuationOfAddEquiv`,
  `isSubalgebraKhovanskiiBasis_oppositeDegreeValuationOfAddEquiv_iff_isSAGBIBasis`,
  `not_isSubalgebraKhovanskiiBasis_finset_robbianoSweedlerSubalgebra`,
  `not_isKhovanskiiBasis_of_finite_robbianoSweedlerSubalgebra`,
  `not_isSubalgebraKhovanskiiBasis_finset_robbianoSweedlerSubalgebra_of_nonneg`,
  `not_isKhovanskiiBasis_of_finite_robbianoSweedlerSubalgebra_of_nonneg`.
* `MonomialOrder`: `SignedSyn`, `coeSignedSyn`, `degreeOfAddEquiv_toSyn_eq_degree`,
  `oppositeDegreeValuation`, `mem_semigroup_oppositeDegreeValuation_iff`,
  `hasOneDimLeaves_oppositeDegreeValuation`,
  `hasOneDimLeaves_restrictSubalgebra_oppositeDegreeValuation`,
  `wellFoundedGT_semigroup_oppositeDegreeValuation`,
  `wellFoundedGT_semigroup_restrictSubalgebra_oppositeDegreeValuation`,
  `isSubalgebraKhovanskiiBasis_oppositeDegreeValuation_iff_isSAGBIBasis`,
  `isKhovanskiiBasis_restrictSubalgebra_oppositeDegreeValuation_iff_isSAGBIBasis`.
-/

@[expose] public section

namespace MvPolynomial

section DicksonWellFounded
variable {σ k S : Type*} [Field k] [AddCommMonoid S] [LinearOrder S] [IsOrderedAddMonoid S]

/-- **Dickson well-foundedness on `[Finite σ]`.** When `σ` is finite and `0 ≤ e a` holds for all
`a : σ →₀ ℕ`, Dickson's lemma (`MonomialOrder.wellFoundedLT_of_addEquiv`) makes `(· > ·)`
well-founded on `(oppositeDegreeValuationOfAddEquiv e k).semigroup`. -/
theorem wellFoundedGT_semigroup_oppositeDegreeValuationOfAddEquiv [Finite σ]
    (e : (σ →₀ ℕ) ≃+ S) (h0 : ∀ a, 0 ≤ e a) :
    WellFoundedGT (oppositeDegreeValuationOfAddEquiv e k).semigroup := by
  have hwfS : WellFoundedLT S := MonomialOrder.wellFoundedLT_of_addEquiv e h0
  let Semi := (oppositeDegreeValuationOfAddEquiv e k).semigroup
  have hex : ∀ s : Semi, ∃ a : σ →₀ ℕ, -e.coeSignedSyn a = s.1 := fun s ↦
    (mem_semigroup_oppositeDegreeValuationOfAddEquiv_iff (k := k) e).mp s.2
  let φ : Semi → S := fun s ↦ e (hex s).choose
  refine ⟨(Subrelation.wf (r := InvImage (· < ·) φ) ?_ (InvImage.wf φ hwfS)).apply⟩
  intro x y hgt; have hlt : y.1 < x.1 := hgt
  rwa [← (hex y).choose_spec, ← (hex x).choose_spec, neg_lt_neg_iff,
    e.coeSignedSyn_lt_coeSignedSyn_iff] at hlt

/-- **Dickson well-foundedness on subalgebras for `[Finite σ]`.** When `σ` is finite and
`0 ≤ e a` holds for all `a : σ →₀ ℕ`, Dickson's lemma makes `(· > ·)` well-founded on
`((oppositeDegreeValuationOfAddEquiv e k).restrictSubalgebra A).semigroup` for every `k`-subalgebra
`A ≤ MvPolynomial σ k`. -/
theorem wellFoundedGT_semigroup_restrictSubalgebra_oppositeDegreeValuationOfAddEquiv [Finite σ]
    (e : (σ →₀ ℕ) ≃+ S) (h0 : ∀ a, 0 ≤ e a) (A : Subalgebra k (MvPolynomial σ k)) :
    WellFoundedGT ((oppositeDegreeValuationOfAddEquiv e k).restrictSubalgebra A).semigroup := by
  have hwf : WellFounded (fun x y : (oppositeDegreeValuationOfAddEquiv e k).semigroup ↦ x > y) :=
    wellFoundedGT_semigroup_oppositeDegreeValuationOfAddEquiv (k := k) e h0
  let inc : ((oppositeDegreeValuationOfAddEquiv e k).restrictSubalgebra A).semigroup →
      (oppositeDegreeValuationOfAddEquiv e k).semigroup :=
    fun x ↦ ⟨x.1, (oppositeDegreeValuationOfAddEquiv e k).semigroup_restrictSubalgebra_le A x.2⟩
  exact ⟨(Subrelation.wf (q := fun x y ↦ x > y) (r := InvImage (· > ·) inc)
    (fun {_ _} h ↦ h) (InvImage.wf inc hwf)).apply⟩

end DicksonWellFounded
end MvPolynomial

namespace MonomialOrder

section OppositeDegreeValuation
open MvPolynomial
variable {σ : Type*} (m : MonomialOrder σ)

/-- The ordered Grothendieck group `m.toSyn.SignedSyn` extending a monomial order `m` from
`σ →₀ ℕ` to `σ →₀ ℤ`. -/
abbrev SignedSyn : Type _ := m.toSyn.SignedSyn

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Canonical additive embedding `(σ →₀ ℕ) →+ m.SignedSyn` into the ordered Grothendieck group of
`m`, forwarding transparently to the canonical `AddEquiv.coeSignedSyn m.toSyn`. -/
noncomputable abbrev coeSignedSyn : (σ →₀ ℕ) →+ m.SignedSyn := m.toSyn.coeSignedSyn

/-- For any `m : MonomialOrder σ`, `MvPolynomial.degreeOfAddEquiv m.toSyn` equals `m.degree`. -/
@[simp] theorem degreeOfAddEquiv_toSyn_eq_degree {k : Type*} [Field k] (f : MvPolynomial σ k) :
    degreeOfAddEquiv m.toSyn f = m.degree f := by
  by_cases hf : f = 0
  · rw [hf, degreeOfAddEquiv_zero, m.degree_zero]
  · rw [degreeOfAddEquiv_eq_iff m.toSyn hf]
    exact ⟨m.degree_mem_support hf, fun _ hb ↦ m.le_degree hb⟩

/-- The opposite-degree valuation `v_m : k[σ] → m.SignedSyn ∪ {⊤}` sending `0` to `⊤` and each
nonzero polynomial `f` to `-m.toSyn.coeSignedSyn (m.degree f)`. -/
noncomputable def oppositeDegreeValuation (k : Type*) [Field k] :
    AlgebraValuation k (MvPolynomial σ k) m.SignedSyn :=
  oppositeDegreeValuationOfAddEquiv m.toSyn k

/-- Definitional unfolding of `m.oppositeDegreeValuation k`. -/
theorem oppositeDegreeValuation_def (k : Type*) [Field k] :
    m.oppositeDegreeValuation k = oppositeDegreeValuationOfAddEquiv m.toSyn k := rfl

/-- For `f ≠ 0`, `m.oppositeDegreeValuation k f` equals
`-m.toSyn.coeSignedSyn (m.degree f)`. -/
@[simp, grind =] theorem oppositeDegreeValuation_eq_of_ne_zero {k : Type*} [Field k]
    {f : MvPolynomial σ k} (hf : f ≠ 0) :
    m.oppositeDegreeValuation k f =
      ((-m.toSyn.coeSignedSyn (m.degree f) : m.SignedSyn) : WithTop m.SignedSyn) := by
  rw [oppositeDegreeValuation_def, oppositeDegreeValuationOfAddEquiv_eq_of_ne_zero m.toSyn hf,
    m.degreeOfAddEquiv_toSyn_eq_degree]

/-- For `c ≠ 0`, `m.oppositeDegreeValuation k (monomial a c)` equals
`-m.toSyn.coeSignedSyn a`. -/
@[simp high, grind =] theorem oppositeDegreeValuation_monomial {k : Type*} [Field k] (a : σ →₀ ℕ)
    {c : k} (hc : c ≠ 0) :
    m.oppositeDegreeValuation k (monomial a c) =
      ((-m.toSyn.coeSignedSyn a : m.SignedSyn) : WithTop m.SignedSyn) :=
  oppositeDegreeValuationOfAddEquiv_monomial m.toSyn a hc

/-- Evaluating `m.oppositeDegreeValuation k` at `X i` gives
`-m.toSyn.coeSignedSyn (Finsupp.single i 1)`. -/
@[simp high, grind =] theorem oppositeDegreeValuation_X (k : Type*) [Field k] (i : σ) :
    m.oppositeDegreeValuation k (X i) =
      ((-m.toSyn.coeSignedSyn (Finsupp.single i 1) : m.SignedSyn) : WithTop m.SignedSyn) :=
  oppositeDegreeValuationOfAddEquiv_X m.toSyn k i

end OppositeDegreeValuation

section OppositeDegreeSAGBI
open MvPolynomial
variable {σ k : Type*} [Field k] (m : MonomialOrder σ)

/-- The valuation semigroup of `m.oppositeDegreeValuation k` consists of
`-m.toSyn.coeSignedSyn a` for `a : σ →₀ ℕ`. -/
theorem mem_semigroup_oppositeDegreeValuation_iff {x : m.SignedSyn} :
    x ∈ (m.oppositeDegreeValuation k).semigroup ↔ ∃ a : σ →₀ ℕ, -m.toSyn.coeSignedSyn a = x :=
  mem_semigroup_oppositeDegreeValuationOfAddEquiv_iff m.toSyn

/-- For every monomial order `m` and field `k`, `m.oppositeDegreeValuation k` has leaves of
dimension at most one over `k`. -/
theorem hasOneDimLeaves_oppositeDegreeValuation :
    (m.oppositeDegreeValuation k).HasOneDimLeaves :=
  hasOneDimLeaves_oppositeDegreeValuationOfAddEquiv m.toSyn

/-- For every `k`-subalgebra `A ≤ MvPolynomial σ k`, the restricted valuation
`(m.oppositeDegreeValuation k).restrictSubalgebra A` has leaves of dimension at most one over
`k`. -/
theorem hasOneDimLeaves_restrictSubalgebra_oppositeDegreeValuation
    (A : Subalgebra k (MvPolynomial σ k)) :
    ((m.oppositeDegreeValuation k).restrictSubalgebra A).HasOneDimLeaves :=
  hasOneDimLeaves_restrictSubalgebra_oppositeDegreeValuationOfAddEquiv m.toSyn A

/-- For every `m : MonomialOrder σ`, `(· > ·)` is well-founded on
`(m.oppositeDegreeValuation k).semigroup`. -/
theorem wellFoundedGT_semigroup_oppositeDegreeValuation :
    WellFoundedGT (m.oppositeDegreeValuation k).semigroup := by
  let S := (m.oppositeDegreeValuation k).semigroup
  have hex : ∀ s : S, ∃ a : σ →₀ ℕ, -m.toSyn.coeSignedSyn a = s.1 := fun s ↦
    (m.mem_semigroup_oppositeDegreeValuation_iff (k := k)).mp s.2
  let φ : S → m.syn := fun s ↦ m.toSyn (hex s).choose
  refine ⟨(Subrelation.wf (r := InvImage (· < ·) φ) ?_
    (InvImage.wf φ m.wellFoundedLT_syn)).apply⟩
  intro x y hgt; have hlt : y.1 < x.1 := hgt
  rwa [← (hex y).choose_spec, ← (hex x).choose_spec, neg_lt_neg_iff,
    m.toSyn.coeSignedSyn_lt_coeSignedSyn_iff] at hlt

/-- For every `m : MonomialOrder σ` and `A ≤ MvPolynomial σ k`, `(· > ·)` is well-founded on
`((m.oppositeDegreeValuation k).restrictSubalgebra A).semigroup`. -/
theorem wellFoundedGT_semigroup_restrictSubalgebra_oppositeDegreeValuation
    (A : Subalgebra k (MvPolynomial σ k)) :
    WellFoundedGT ((m.oppositeDegreeValuation k).restrictSubalgebra A).semigroup := by
  have hwf : WellFounded (fun x y : (m.oppositeDegreeValuation k).semigroup ↦ x > y) :=
    m.wellFoundedGT_semigroup_oppositeDegreeValuation (k := k)
  let inc : ((m.oppositeDegreeValuation k).restrictSubalgebra A).semigroup →
      (m.oppositeDegreeValuation k).semigroup :=
    fun x ↦ ⟨x.1, (m.oppositeDegreeValuation k).semigroup_restrictSubalgebra_le A x.2⟩
  exact ⟨(Subrelation.wf (q := fun x y ↦ x > y) (r := InvImage (· > ·) inc)
    (fun {_ _} h ↦ h) (InvImage.wf inc hwf)).apply⟩

/-- **SAGBI–Khovanskii equivalence (ambient form).** `B` is a subalgebra Khovanskii basis of `A`
for `m.oppositeDegreeValuation k` iff `B` is a SAGBI basis of `A` for `m`. -/
theorem isSubalgebraKhovanskiiBasis_oppositeDegreeValuation_iff_isSAGBIBasis
    (B : Set (MvPolynomial σ k)) (A : Subalgebra k (MvPolynomial σ k)) :
    (m.oppositeDegreeValuation k).IsSubalgebraKhovanskiiBasis B A ↔ m.IsSAGBIBasis B A := by
  rw [m.oppositeDegreeValuation_def,
    isSubalgebraKhovanskiiBasis_oppositeDegreeValuationOfAddEquiv_iff,
    show degreeOfAddEquiv m.toSyn = (m.degree : MvPolynomial σ k → σ →₀ ℕ) from
      funext m.degreeOfAddEquiv_toSyn_eq_degree,
    m.isSAGBIBasis_iff_degree_mem_closure]
  refine and_congr_right fun hBA ↦ ⟨fun hcl f hfA hf0 ↦ ?_, fun hall ↦ ?_⟩
  · change m.degree f ∈ (AddSubmonoid.closure (m.degree '' (B \ {0})) : Set (σ →₀ ℕ))
    rw [hcl]; exact ⟨f, hfA, hf0, rfl⟩
  · ext a; refine ⟨fun ha ↦ ?_, fun ⟨f, hfA, hf0, hdeg⟩ ↦ hdeg ▸ hall f hfA hf0⟩
    have hle : AddSubmonoid.closure (m.degree '' (B \ {0})) ≤ m.leadingExponents A :=
      AddSubmonoid.closure_le.mpr fun _ ⟨b, ⟨hbB, hb0⟩, hdeg⟩ ↦
        m.mem_leadingExponents_iff.mpr ⟨b, hBA hbB, hb0, hdeg⟩
    exact m.mem_leadingExponents_iff.mp (hle ha)

/-- **SAGBI–Khovanskii equivalence (intrinsic subalgebra form).** `B₀ : Set A` is a Khovanskii
basis of `(A, (m.oppositeDegreeValuation k).restrictSubalgebra A)` iff `Subtype.val '' B₀` is a
SAGBI basis of `A` for `m`. -/
theorem isKhovanskiiBasis_restrictSubalgebra_oppositeDegreeValuation_iff_isSAGBIBasis
    (A : Subalgebra k (MvPolynomial σ k)) (B₀ : Set A) :
    ((m.oppositeDegreeValuation k).restrictSubalgebra A).IsKhovanskiiBasis B₀ ↔
      m.IsSAGBIBasis (Subtype.val '' B₀) A := by
  rw [← (m.oppositeDegreeValuation k).isSubalgebraKhovanskiiBasis_image_val_iff,
    m.isSubalgebraKhovanskiiBasis_oppositeDegreeValuation_iff_isSAGBIBasis]

end OppositeDegreeSAGBI
end MonomialOrder

namespace MvPolynomial

section DicksonAndRobbianoSweedler
variable {σ k S : Type*} [Field k] [AddCommMonoid S] [LinearOrder S] [IsOrderedAddMonoid S]

/-- **Dickson SAGBI–Khovanskii equivalence on `[Finite σ]`.** When `σ` is finite and `0 ≤ e a`
holds for all `a : σ →₀ ℕ`, `B` is a subalgebra Khovanskii basis of `A` for
`oppositeDegreeValuationOfAddEquiv e k` iff `B` is a SAGBI basis of `A` for
`MonomialOrder.ofAddEquiv e h0`. -/
theorem isSubalgebraKhovanskiiBasis_oppositeDegreeValuationOfAddEquiv_iff_isSAGBIBasis [Finite σ]
    (e : (σ →₀ ℕ) ≃+ S) (h0 : ∀ a, 0 ≤ e a) (B : Set (MvPolynomial σ k))
    (A : Subalgebra k (MvPolynomial σ k)) :
    (oppositeDegreeValuationOfAddEquiv e k).IsSubalgebraKhovanskiiBasis B A ↔
      (MonomialOrder.ofAddEquiv e h0).IsSAGBIBasis B A :=
  let m := MonomialOrder.ofAddEquiv e h0
  m.isSubalgebraKhovanskiiBasis_oppositeDegreeValuation_iff_isSAGBIBasis B A

/-- **Robbiano–Sweedler non-finiteness (`Finset` form).** Over any field `k` and monomial order `m`
on `Fin 2`, no `G : Finset (MvPolynomial (Fin 2) k)` is a subalgebra Khovanskii basis of
`robbianoSweedlerSubalgebra k` for `m.oppositeDegreeValuation k`. -/
theorem not_isSubalgebraKhovanskiiBasis_finset_robbianoSweedlerSubalgebra
    (m : MonomialOrder (Fin 2)) (G : Finset (MvPolynomial (Fin 2) k)) :
    ¬ (m.oppositeDegreeValuation k).IsSubalgebraKhovanskiiBasis
        (G : Set (MvPolynomial (Fin 2) k)) (robbianoSweedlerSubalgebra k) := by
  rw [m.isSubalgebraKhovanskiiBasis_oppositeDegreeValuation_iff_isSAGBIBasis]
  exact not_isSAGBIBasis_finset_robbianoSweedlerSubalgebra m G

/-- **Robbiano–Sweedler non-finiteness (intrinsic `Set.Finite` form).** Over any field `k` and
monomial order `m` on `Fin 2`, no finite `B₀ : Set (robbianoSweedlerSubalgebra k)` is a Khovanskii
basis of `(m.oppositeDegreeValuation k).restrictSubalgebra (robbianoSweedlerSubalgebra k)`. -/
theorem not_isKhovanskiiBasis_of_finite_robbianoSweedlerSubalgebra
    (m : MonomialOrder (Fin 2)) {B₀ : Set (robbianoSweedlerSubalgebra k)} (hB₀ : B₀.Finite) :
    ¬ ((m.oppositeDegreeValuation k).restrictSubalgebra
        (robbianoSweedlerSubalgebra k)).IsKhovanskiiBasis B₀ := by
  rw [m.isKhovanskiiBasis_restrictSubalgebra_oppositeDegreeValuation_iff_isSAGBIBasis]
  exact not_isSAGBIBasis_of_finite_robbianoSweedlerSubalgebra m (hB₀.image Subtype.val)

/-- **Robbiano–Sweedler non-finiteness (`AddEquiv` `Finset` form).** For any additive equivalence
`e : (Fin 2 →₀ ℕ) ≃+ S` satisfying `∀ a, 0 ≤ e a`, no `G : Finset (MvPolynomial (Fin 2) k)` is a
subalgebra Khovanskii basis of `robbianoSweedlerSubalgebra k` for
`oppositeDegreeValuationOfAddEquiv e k`. -/
theorem not_isSubalgebraKhovanskiiBasis_finset_robbianoSweedlerSubalgebra_of_nonneg
    (e : (Fin 2 →₀ ℕ) ≃+ S) (h0 : ∀ a, 0 ≤ e a) (G : Finset (MvPolynomial (Fin 2) k)) :
    ¬ (oppositeDegreeValuationOfAddEquiv e k).IsSubalgebraKhovanskiiBasis
        (G : Set (MvPolynomial (Fin 2) k)) (robbianoSweedlerSubalgebra k) := by
  rw [isSubalgebraKhovanskiiBasis_oppositeDegreeValuationOfAddEquiv_iff_isSAGBIBasis e h0]
  exact not_isSAGBIBasis_finset_robbianoSweedlerSubalgebra (MonomialOrder.ofAddEquiv e h0) G

/-- **Robbiano–Sweedler non-finiteness (`AddEquiv` intrinsic `Set.Finite` form).** For any additive
equivalence `e : (Fin 2 →₀ ℕ) ≃+ S` satisfying `∀ a, 0 ≤ e a`, no finite
`B₀ : Set (robbianoSweedlerSubalgebra k)` is a Khovanskii basis of
`(oppositeDegreeValuationOfAddEquiv e k).restrictSubalgebra (robbianoSweedlerSubalgebra k)`. -/
theorem not_isKhovanskiiBasis_of_finite_robbianoSweedlerSubalgebra_of_nonneg
    (e : (Fin 2 →₀ ℕ) ≃+ S) (h0 : ∀ a, 0 ≤ e a)
    {B₀ : Set (robbianoSweedlerSubalgebra k)} (hB₀ : B₀.Finite) :
    ¬ ((oppositeDegreeValuationOfAddEquiv e k).restrictSubalgebra
        (robbianoSweedlerSubalgebra k)).IsKhovanskiiBasis B₀ :=
  not_isKhovanskiiBasis_of_finite_robbianoSweedlerSubalgebra (MonomialOrder.ofAddEquiv e h0) hB₀

end DicksonAndRobbianoSweedler
end MvPolynomial
