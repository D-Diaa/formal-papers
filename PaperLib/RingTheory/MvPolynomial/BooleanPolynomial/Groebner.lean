module

public import PaperLib.RingTheory.MvPolynomial.BooleanPolynomial.Basic
public import TauCeti.RingTheory.MvPolynomial.Groebner.Basic
public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
import TauCeti.RingTheory.MvPolynomial.Groebner.Finite
public import TauCeti.Data.Finsupp.MonomialOrder.Refinement

/-!
# Boolean Gröbner Bases and Monomial-Order Normal Forms

For a variable index type `σ` and the two-element field `ZMod 2`, any ideal
`I : Ideal (PaperLib.BooleanPolynomial σ (ZMod 2))` lifts along the canonical quotient homomorphism
`PaperLib.BooleanPolynomial.mk` to the polynomial ideal
`PaperLib.BooleanPolynomial.comapMk I := I.comap mk` containing
`PaperLib.MvPolynomial.booleanIdemIdeal σ (ZMod 2)`.

With respect to any monomial order `m : MonomialOrder σ`, a finite multilinear subset
`G : Finset (MvPolynomial σ (ZMod 2))` is a *Boolean Gröbner basis* of `I`
(`PaperLib.BooleanPolynomial.IsBooleanGroebnerBasis m G I`) if `mk g ∈ I` for all `g ∈ G` and the
leading monomial `m.degree p` of every nonzero multilinear polynomial `p ∈ comapMk I` is divisible
by `m.degree g` for some nonzero `g ∈ G`. Because multilinear reduction preserves leading monomials
whose exponent vector is multilinear, `IsBooleanGroebnerBasis m G I` holds if and only if `G` is
multilinear and `(G : Set _) ∪ Set.range (fun i ↦ X i ^ 2 - X i)` is a Gröbner basis of
`comapMk I` in `MvPolynomial σ (ZMod 2)`.

Using this equivalence and polynomial Gröbner basis theory over the Noetherian field `ZMod 2`, we
establish existence of finite Boolean Gröbner bases for finite `σ`, existence and uniqueness of
multilinear normal forms (`PaperLib.BooleanPolynomial.IsBooleanGroebnerBasis.normalForm`),
independence of normal forms from the choice of Boolean Gröbner basis (for a fixed monomial order
`m`), a finite-table reduction criterion
(`PaperLib.BooleanPolynomial.isBooleanGroebnerBasis_of_reduction`), a weighted lexicographic order
API (`PaperLib.BooleanPolynomial.wlex`), and concrete `Fin 2` witnesses separating normal forms
under `MonomialOrder.lex` vs `wlex ![1, 2]` and refuting incomplete bases.

## Main declarations

* `PaperLib.BooleanPolynomial.comapMk`, `PaperLib.BooleanPolynomial.booleanIdemIdeal_le_comapMk`:
  lifting an ideal of `PaperLib.BooleanPolynomial σ (ZMod 2)` to `MvPolynomial σ (ZMod 2)`.
* `PaperLib.BooleanPolynomial.degree_multilinearReduce_of_forall_degree_le_one`,
  `PaperLib.BooleanPolynomial.degree_X_sq_sub_X`,
  `PaperLib.BooleanPolynomial.leadingCoeff_X_sq_sub_X`: preservation of multilinear leading
  exponents under `PaperLib.MvPolynomial.multilinearReduce` and leading data of the idempotence
  generators `X i ^ 2 - X i`.
* `PaperLib.BooleanPolynomial.IsBooleanGroebnerBasis`,
  `PaperLib.BooleanPolynomial.liftedBasis`,
  `PaperLib.BooleanPolynomial.isBooleanGroebnerBasis_iff_isGroebnerBasis`,
  `PaperLib.BooleanPolynomial.exists_isBooleanGroebnerBasis`: definition of Boolean Gröbner bases,
  equivalence with lifted polynomial Gröbner bases, and finite existence over finite `σ`.
* `PaperLib.BooleanPolynomial.IsBooleanGroebnerBasis.normalForm`,
  `PaperLib.BooleanPolynomial.IsBooleanGroebnerBasis.existsUnique_normalForm`,
  `PaperLib.BooleanPolynomial.IsBooleanGroebnerBasis.normalForm_eq_iff`,
  `PaperLib.BooleanPolynomial.IsBooleanGroebnerBasis.normalForm_eq_zero_iff_mem`,
  `PaperLib.BooleanPolynomial.IsBooleanGroebnerBasis.normalForm_eq_of_isBooleanGroebnerBasis`,
  `PaperLib.BooleanPolynomial.isBooleanGroebnerBasis_of_reduction`: unique multilinear normal
  forms, basis independence, and reduction-table verification criterion.
* `PaperLib.BooleanPolynomial.wlex` and concrete `Fin 2` witnesses: weighted lexicographic orders,
  monomial-order separation of normal forms for `⟨var 0 + var 1⟩`, and non-Gröbner basis witness
  `{X 0 * X 1}` for `⟨var 0 * var 1, var 0 + var 1⟩`.
-/

public section

namespace PaperLib

namespace BooleanPolynomial

open _root_.MvPolynomial
open PaperLib.MvPolynomial
  (IsMultilinear booleanIdemIdeal X_sq_sub_X_mem_booleanIdemIdeal isMultilinear_X
    isMultilinear_add isMultilinear_monomial isMultilinear_multilinearReduce isMultilinear_sum
    multilinearReduce multilinearReduce_def)
open scoped MonomialOrder

/-! ### 1. Ideal Lifting and Multilinear Monomial Order Bridge -/

section IdealLiftAndBridge

private lemma zmodTwo_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

/-- Over `ZMod 2`, every nonzero polynomial has unit leading coefficient in any monomial order. -/
theorem isUnit_leadingCoeff_zmodTwo {σ : Type*} (m : MonomialOrder σ)
    {p : MvPolynomial σ (ZMod 2)} (hp : p ≠ 0) : IsUnit (m.leadingCoeff p) := by
  rw [zmodTwo_eq_one_of_ne_zero (m.leadingCoeff_ne_zero_iff.mpr hp)]
  exact isUnit_one

/-- Lift an ideal `I` of `PaperLib.BooleanPolynomial σ (ZMod 2)` along
`PaperLib.BooleanPolynomial.mk` to an ideal of `MvPolynomial σ (ZMod 2)`. -/
@[expose]
noncomputable def comapMk {σ : Type*} (I : Ideal (BooleanPolynomial σ (ZMod 2))) :
    Ideal (MvPolynomial σ (ZMod 2)) :=
  I.comap mk

/-- Definitional unfolding of `PaperLib.BooleanPolynomial.comapMk`. -/
theorem comapMk_def {σ : Type*} (I : Ideal (BooleanPolynomial σ (ZMod 2))) :
    comapMk I = I.comap mk :=
  rfl

/-- Membership characterization for `PaperLib.BooleanPolynomial.comapMk`. -/
@[simp, grind =]
theorem mem_comapMk_iff {σ : Type*} {I : Ideal (BooleanPolynomial σ (ZMod 2))}
    {p : MvPolynomial σ (ZMod 2)} : p ∈ comapMk I ↔ mk p ∈ I :=
  Iff.rfl

/-- The idempotence ideal `PaperLib.MvPolynomial.booleanIdemIdeal σ (ZMod 2)` is always contained
in `comapMk I`. -/
theorem booleanIdemIdeal_le_comapMk {σ : Type*} (I : Ideal (BooleanPolynomial σ (ZMod 2))) :
    booleanIdemIdeal σ (ZMod 2) ≤ comapMk I := by
  intro p hp
  rw [mem_comapMk_iff, mk_def, Ideal.Quotient.eq_zero_iff_mem.mpr hp]
  exact I.zero_mem

/-- Membership of `mk p` in `I` is equivalent to membership of `p` in `comapMk I`. -/
theorem mk_mem_iff_mem_comapMk {σ : Type*} {I : Ideal (BooleanPolynomial σ (ZMod 2))}
    {p : MvPolynomial σ (ZMod 2)} : mk p ∈ I ↔ p ∈ comapMk I :=
  Iff.rfl

/-- `PaperLib.MvPolynomial.multilinearReduce p` lies in `comapMk I` iff `p` lies in `comapMk I`. -/
theorem multilinearReduce_mem_comapMk_iff {σ : Type*} {I : Ideal (BooleanPolynomial σ (ZMod 2))}
    {p : MvPolynomial σ (ZMod 2)} : multilinearReduce p ∈ comapMk I ↔ p ∈ comapMk I := by
  rw [mem_comapMk_iff, mk_multilinearReduce, mem_comapMk_iff]

/-- `multilinearRep f` lies in `comapMk I` iff `f` lies in `I`. -/
theorem multilinearRep_mem_comapMk_iff {σ : Type*} {I : Ideal (BooleanPolynomial σ (ZMod 2))}
    {f : BooleanPolynomial σ (ZMod 2)} : multilinearRep f ∈ comapMk I ↔ f ∈ I := by
  rw [mem_comapMk_iff, mk_multilinearRep]

/-- Clamping positive exponents to `1` does not increase an exponent vector coordinatewise. -/
theorem mapRange_clamp_le {σ : Type*} (c : σ →₀ ℕ) :
    c.mapRange (fun k ↦ if k = 0 then 0 else 1) (by simp) ≤ c := by
  intro i
  simp only [Finsupp.mapRange_apply]
  split_ifs <;> omega

private lemma mapRange_clamp_eq_self_of_forall_le_one {σ : Type*} {c : σ →₀ ℕ}
    (hc : ∀ i : σ, c i ≤ 1) :
    c.mapRange (fun k ↦ if k = 0 then 0 else 1) (by simp) = c := by
  ext i
  simp only [Finsupp.mapRange_apply]
  have hci := hc i
  split_ifs <;> omega

/-- Clamping positive exponents to `1` never increases an exponent vector in any monomial order
`m`. -/
theorem mapRange_clamp_order_le {σ : Type*} (m : MonomialOrder σ) (c : σ →₀ ℕ) :
    c.mapRange (fun k ↦ if k = 0 then 0 else 1) (by simp) ≼[m] c :=
  m.toSyn_monotone (mapRange_clamp_le c)

/-- If the leading exponent `m.degree p` is multilinear (`∀ i, m.degree p i ≤ 1`), then a monomial
`c ∈ p.support` clamps to `m.degree p` iff `c = m.degree p`. -/
theorem mapRange_clamp_eq_degree_iff {σ B : Type*} [CommSemiring B] (m : MonomialOrder σ)
    {p : MvPolynomial σ B} (hdeg : ∀ i : σ, m.degree p i ≤ 1) {c : σ →₀ ℕ}
    (hc : c ∈ p.support) :
    c.mapRange (fun k ↦ if k = 0 then 0 else 1) (by simp) = m.degree p ↔ c = m.degree p := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact mapRange_clamp_eq_self_of_forall_le_one hdeg⟩
  have hle_coord : m.degree p ≤ c := h ▸ mapRange_clamp_le c
  have hle_ord : m.degree p ≼[m] c := m.toSyn_monotone hle_coord
  have hge_ord : c ≼[m] m.degree p := m.le_degree hc
  exact m.toSyn.injective (le_antisymm hge_ord hle_ord)

/-- If `p ≠ 0` has a multilinear leading exponent `m.degree p`, then the coefficient of
`m.degree p` in `PaperLib.MvPolynomial.multilinearReduce p` equals `m.leadingCoeff p`. -/
theorem coeff_multilinearReduce_degree {σ B : Type*} [CommSemiring B] (m : MonomialOrder σ)
    {p : MvPolynomial σ B} (hp : p ≠ 0) (hdeg : ∀ i : σ, m.degree p i ≤ 1) :
    (multilinearReduce p).coeff (m.degree p) = m.leadingCoeff p := by
  classical
  rw [multilinearReduce_def, coeff_sum]
  rw [Finset.sum_eq_single (m.degree p)]
  · rw [mapRange_clamp_eq_self_of_forall_le_one hdeg, coeff_monomial, ite_eq_left rfl,
      MonomialOrder.leadingCoeff]
  · intro c hc hne
    rw [coeff_monomial]
    split_ifs with heq
    · exact absurd ((mapRange_clamp_eq_degree_iff m hdeg hc).mp heq) hne
    · rfl
  · intro hnot
    exact absurd (m.degree_mem_support hp) hnot

/-- If `p ≠ 0` has a multilinear leading exponent `m.degree p`, then
`PaperLib.MvPolynomial.multilinearReduce p` is nonzero. -/
theorem multilinearReduce_ne_zero_of_forall_degree_le_one {σ B : Type*} [CommSemiring B]
    (m : MonomialOrder σ) {p : MvPolynomial σ B} (hp : p ≠ 0)
    (hdeg : ∀ i : σ, m.degree p i ≤ 1) : multilinearReduce p ≠ 0 := by
  intro h0
  have hc := coeff_multilinearReduce_degree m hp hdeg
  rw [h0] at hc
  change (0 : B) = m.leadingCoeff p at hc
  exact (m.leadingCoeff_ne_zero_iff.mpr hp) hc.symm

/-- If `p ≠ 0` has a multilinear leading exponent `m.degree p`, then
`PaperLib.MvPolynomial.multilinearReduce p` has the same leading exponent `m.degree p`. -/
theorem degree_multilinearReduce_of_forall_degree_le_one {σ B : Type*} [CommSemiring B]
    (m : MonomialOrder σ) {p : MvPolynomial σ B} (hp : p ≠ 0)
    (hdeg : ∀ i : σ, m.degree p i ≤ 1) : m.degree (multilinearReduce p) = m.degree p := by
  classical
  refine m.toSyn.injective (le_antisymm (m.degree_le_iff.mpr fun d hd ↦ ?_) (m.le_degree ?_))
  · rw [multilinearReduce_def] at hd
    obtain ⟨c, hc, hdc⟩ := Finset.mem_biUnion.mp (support_sum hd)
    have hdeq : d = c.mapRange (fun k ↦ if k = 0 then 0 else 1) (by simp) :=
      Finset.mem_singleton.mp (support_monomial_subset hdc)
    rw [hdeq]
    exact (mapRange_clamp_order_le m c).trans (m.le_degree hc)
  · rw [mem_support_iff, coeff_multilinearReduce_degree m hp hdeg]
    exact m.leadingCoeff_ne_zero_iff.mpr hp

private lemma degree_X_lt_degree_X_sq {σ R : Type*} [CommRing R] [Nontrivial R]
    (m : MonomialOrder σ) (i : σ) :
    m.degree (X i : MvPolynomial σ R) ≺[m] m.degree ((X i : MvPolynomial σ R) ^ 2) := by
  classical
  have hdeg_sq : m.degree ((X i : MvPolynomial σ R) ^ 2) = Finsupp.single i 2 := by
    rw [X_pow_eq_monomial, m.degree_monomial, ite_eq_right one_ne_zero]
  have hlt : Finsupp.single i 1 < Finsupp.single i 2 := by
    refine lt_of_le_of_ne (Finsupp.single_mono (by omega)) fun h ↦ ?_
    have hi := congrArg (fun d : σ →₀ ℕ ↦ d i) h
    simp only [Finsupp.single_eq_same] at hi
    omega
  rw [m.degree_X, hdeg_sq]
  exact m.toSyn_strictMono hlt

/-- In any monomial order `m` and nontrivial commutative ring `R`, the leading exponent of
`X i ^ 2 - X i` is `Finsupp.single i 2`. -/
theorem degree_X_sq_sub_X {σ R : Type*} [CommRing R] [Nontrivial R] (m : MonomialOrder σ)
    (i : σ) : m.degree ((X i : MvPolynomial σ R) ^ 2 - X i) = Finsupp.single i 2 := by
  classical
  rw [m.degree_sub_of_lt (degree_X_lt_degree_X_sq m i), X_pow_eq_monomial, m.degree_monomial,
    ite_eq_right one_ne_zero]

/-- In any monomial order `m` and nontrivial commutative ring `R`, the leading coefficient of
`X i ^ 2 - X i` is `1`. -/
theorem leadingCoeff_X_sq_sub_X {σ R : Type*} [CommRing R] [Nontrivial R] (m : MonomialOrder σ)
    (i : σ) : m.leadingCoeff ((X i : MvPolynomial σ R) ^ 2 - X i) = 1 := by
  rw [m.leadingCoeff_sub_of_lt (degree_X_lt_degree_X_sq m i), X_pow_eq_monomial,
    m.leadingCoeff_monomial]

/-- In any nontrivial commutative ring `R`, `X i ^ 2 - X i ≠ 0`. -/
theorem X_sq_sub_X_ne_zero {σ R : Type*} [CommRing R] [Nontrivial R] (i : σ) :
    (X i : MvPolynomial σ R) ^ 2 - X i ≠ 0 := by
  classical
  intro h0
  have hcoeff := congrArg (fun p : MvPolynomial σ R ↦ p.coeff (Finsupp.single i 2)) h0
  have hne : Finsupp.single i 1 ≠ Finsupp.single i 2 := by
    intro h
    have hi := congrArg (fun d : σ →₀ ℕ ↦ d i) h
    simp only [Finsupp.single_eq_same] at hi
    omega
  rw [coeff_sub, X_pow_eq_monomial, coeff_monomial, ite_eq_left rfl, coeff_X,
    ite_eq_right hne, sub_zero] at hcoeff
  change (1 : R) = 0 at hcoeff
  exact one_ne_zero hcoeff

end IdealLiftAndBridge

/-! ### 2. Boolean Gröbner Basis Definition and Lifted Polynomial Equivalence -/

section BooleanGroebnerBasis

/-- A finite set `G` of multilinear polynomials in `MvPolynomial σ (ZMod 2)` is a *Boolean Gröbner
basis* of `I : Ideal (PaperLib.BooleanPolynomial σ (ZMod 2))` with respect to `m` if `mk g ∈ I` for
every `g ∈ G` and the leading monomial of every nonzero multilinear polynomial in `comapMk I` is
divisible by the leading monomial of some nonzero `g ∈ G`. -/
@[expose]
def IsBooleanGroebnerBasis {σ : Type*} (m : MonomialOrder σ)
    (G : Finset (MvPolynomial σ (ZMod 2))) (I : Ideal (BooleanPolynomial σ (ZMod 2))) : Prop :=
  (∀ g ∈ G, IsMultilinear g ∧ mk g ∈ I) ∧
    ∀ p ∈ comapMk I, IsMultilinear p → p ≠ 0 → ∃ g ∈ G, g ≠ 0 ∧ m.degree g ≤ m.degree p

/-- Definitional unfolding of `PaperLib.BooleanPolynomial.IsBooleanGroebnerBasis`. -/
theorem isBooleanGroebnerBasis_def {σ : Type*} (m : MonomialOrder σ)
    (G : Finset (MvPolynomial σ (ZMod 2))) (I : Ideal (BooleanPolynomial σ (ZMod 2))) :
    IsBooleanGroebnerBasis m G I =
      ((∀ g ∈ G, IsMultilinear g ∧ mk g ∈ I) ∧
        ∀ p ∈ comapMk I, IsMultilinear p → p ≠ 0 → ∃ g ∈ G, g ≠ 0 ∧ m.degree g ≤ m.degree p) :=
  rfl

/-- Characterization of `PaperLib.BooleanPolynomial.IsBooleanGroebnerBasis`. -/
theorem isBooleanGroebnerBasis_iff {σ : Type*} (m : MonomialOrder σ)
    (G : Finset (MvPolynomial σ (ZMod 2))) (I : Ideal (BooleanPolynomial σ (ZMod 2))) :
    IsBooleanGroebnerBasis m G I ↔
      (∀ g ∈ G, IsMultilinear g ∧ mk g ∈ I) ∧
        ∀ p ∈ comapMk I, IsMultilinear p → p ≠ 0 → ∃ g ∈ G, g ≠ 0 ∧ m.degree g ≤ m.degree p :=
  Iff.rfl

/-- Every element of a Boolean Gröbner basis is multilinear. -/
theorem IsBooleanGroebnerBasis.subset_isMultilinear {σ : Type*} {m : MonomialOrder σ}
    {G : Finset (MvPolynomial σ (ZMod 2))} {I : Ideal (BooleanPolynomial σ (ZMod 2))}
    (hG : IsBooleanGroebnerBasis m G I) {g : MvPolynomial σ (ZMod 2)} (hg : g ∈ G) :
    IsMultilinear g :=
  (hG.1 g hg).1

/-- The projection `mk g` of every element `g` of a Boolean Gröbner basis of `I` lies in `I`. -/
theorem IsBooleanGroebnerBasis.mk_mem {σ : Type*} {m : MonomialOrder σ}
    {G : Finset (MvPolynomial σ (ZMod 2))} {I : Ideal (BooleanPolynomial σ (ZMod 2))}
    (hG : IsBooleanGroebnerBasis m G I) {g : MvPolynomial σ (ZMod 2)} (hg : g ∈ G) :
    mk g ∈ I :=
  (hG.1 g hg).2

/-- Every element of a Boolean Gröbner basis of `I` lies in `comapMk I`. -/
theorem IsBooleanGroebnerBasis.mem_comapMk {σ : Type*} {m : MonomialOrder σ}
    {G : Finset (MvPolynomial σ (ZMod 2))} {I : Ideal (BooleanPolynomial σ (ZMod 2))}
    (hG : IsBooleanGroebnerBasis m G I) {g : MvPolynomial σ (ZMod 2)} (hg : g ∈ G) :
    g ∈ comapMk I :=
  hG.mk_mem hg

/-- The leading monomial of every nonzero multilinear polynomial in `comapMk I` is divisible by
the leading monomial of some nonzero element of a Boolean Gröbner basis of `I`. -/
theorem IsBooleanGroebnerBasis.exists_degree_le_degree {σ : Type*} {m : MonomialOrder σ}
    {G : Finset (MvPolynomial σ (ZMod 2))} {I : Ideal (BooleanPolynomial σ (ZMod 2))}
    (hG : IsBooleanGroebnerBasis m G I) {p : MvPolynomial σ (ZMod 2)} (hp : p ∈ comapMk I)
    (hpm : IsMultilinear p) (hp0 : p ≠ 0) :
    ∃ g ∈ G, g ≠ 0 ∧ m.degree g ≤ m.degree p :=
  hG.2 p hp hpm hp0

/-- The polynomial basis in `MvPolynomial σ (ZMod 2)` obtained by adjoining the idempotence
generators `X i ^ 2 - X i` to `G`. -/
@[expose]
noncomputable def liftedBasis (σ : Type*) (G : Finset (MvPolynomial σ (ZMod 2))) :
    Set (MvPolynomial σ (ZMod 2)) :=
  (G : Set (MvPolynomial σ (ZMod 2))) ∪ Set.range fun i : σ ↦ X i ^ 2 - X i

/-- Definitional unfolding of `PaperLib.BooleanPolynomial.liftedBasis`. -/
theorem liftedBasis_def (σ : Type*) (G : Finset (MvPolynomial σ (ZMod 2))) :
    liftedBasis σ G = (G : Set (MvPolynomial σ (ZMod 2))) ∪ Set.range fun i : σ ↦ X i ^ 2 - X i :=
  rfl

/-- Membership characterization for `PaperLib.BooleanPolynomial.liftedBasis`. -/
@[grind =]
theorem mem_liftedBasis_iff {σ : Type*} {G : Finset (MvPolynomial σ (ZMod 2))}
    {b : MvPolynomial σ (ZMod 2)} :
    b ∈ liftedBasis σ G ↔ b ∈ G ∨ ∃ i : σ, X i ^ 2 - X i = b :=
  Iff.rfl

/-- Equivalence between Boolean Gröbner bases of `I` and lifted polynomial Gröbner bases of
`comapMk I`. -/
theorem isBooleanGroebnerBasis_iff_isGroebnerBasis {σ : Type*} (m : MonomialOrder σ)
    (G : Finset (MvPolynomial σ (ZMod 2))) (I : Ideal (BooleanPolynomial σ (ZMod 2))) :
    IsBooleanGroebnerBasis m G I ↔
      (∀ g ∈ G, IsMultilinear g) ∧ m.IsGroebnerBasis (liftedBasis σ G) (comapMk I) := by
  have hunit : ∀ b ∈ liftedBasis σ G, b ≠ 0 → IsUnit (m.leadingCoeff b) :=
    fun b _ hb0 ↦ isUnit_leadingCoeff_zmodTwo m hb0
  rw [m.isGroebnerBasis_iff_forall_exists_degree_le_degree hunit]
  refine ⟨fun hG ↦ ⟨fun g hg ↦ hG.subset_isMultilinear hg, fun b hb ↦ ?_, fun p hp hp0 ↦ ?_⟩,
    fun ⟨hmul, hsub, hdeg⟩ ↦ ⟨fun g hg ↦ ⟨hmul g hg, ?_⟩, fun p hp hpm hp0 ↦ ?_⟩⟩
  · rcases hb with hg | ⟨i, rfl⟩
    · exact hG.mem_comapMk hg
    · exact booleanIdemIdeal_le_comapMk I (X_sq_sub_X_mem_booleanIdemIdeal i)
  · by_cases hge : ∃ i : σ, 2 ≤ m.degree p i
    · obtain ⟨i, hi⟩ := hge
      refine ⟨X i ^ 2 - X i, Or.inr ⟨i, rfl⟩, X_sq_sub_X_ne_zero i, ?_⟩
      rw [degree_X_sq_sub_X]
      intro j
      by_cases hj : j = i
      · subst hj; simpa using hi
      · simp [hj]
    · push Not at hge
      have hle1 : ∀ i : σ, m.degree p i ≤ 1 := fun i ↦ Nat.lt_succ_iff.mp (hge i)
      have hp'_mem : multilinearReduce p ∈ comapMk I :=
        (multilinearReduce_mem_comapMk_iff).mpr hp
      have hp'_mul : IsMultilinear (multilinearReduce p) := isMultilinear_multilinearReduce p
      have hp'_ne : multilinearReduce p ≠ 0 :=
        multilinearReduce_ne_zero_of_forall_degree_le_one m hp0 hle1
      obtain ⟨g, hgG, hg0, hgp'⟩ := hG.exists_degree_le_degree hp'_mem hp'_mul hp'_ne
      rw [degree_multilinearReduce_of_forall_degree_le_one m hp0 hle1] at hgp'
      exact ⟨g, Or.inl hgG, hg0, hgp'⟩
  · exact (mem_comapMk_iff).mp (hsub (Or.inl hg))
  · obtain ⟨b, hb, hb0, hbp⟩ := hdeg p hp hp0
    rcases hb with hgG | ⟨i, rfl⟩
    · exact ⟨b, hgG, hb0, hbp⟩
    · have hle2 : 2 ≤ m.degree p i := by
        have hbi := hbp i
        rw [degree_X_sq_sub_X, Finsupp.single_eq_same] at hbi
        exact hbi
      have hle1 : m.degree p i ≤ 1 := hpm (m.degree p) (m.degree_mem_support hp0) i
      omega

/-- A Boolean Gröbner basis of `I` generates `I` via `mk '' G`. -/
theorem IsBooleanGroebnerBasis.ideal_eq_span {σ : Type*} {m : MonomialOrder σ}
    {G : Finset (MvPolynomial σ (ZMod 2))} {I : Ideal (BooleanPolynomial σ (ZMod 2))}
    (hG : IsBooleanGroebnerBasis m G I) :
    I = Ideal.span ((mk : MvPolynomial σ (ZMod 2) →+* BooleanPolynomial σ (ZMod 2)) '' G) := by
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr ?_)
  · obtain ⟨p, rfl⟩ := mk_surjective f
    have hp : p ∈ comapMk I := hf
    have hGB := (isBooleanGroebnerBasis_iff_isGroebnerBasis m G I).mp hG |>.2
    rw [hGB.ideal_eq_span] at hp
    have hmap : mk p ∈ Ideal.map mk (Ideal.span (liftedBasis σ G)) :=
      Ideal.mem_map_of_mem mk hp
    rw [Ideal.map_span] at hmap
    refine (Ideal.span_le.mpr ?_) hmap
    rintro _ ⟨b, hb, rfl⟩
    rcases hb with hg | ⟨i, rfl⟩
    · exact Ideal.subset_span ⟨b, hg, rfl⟩
    · have h0 : mk ((X i : MvPolynomial σ (ZMod 2)) ^ 2 - X i) = 0 := by
        rw [mk_def, Ideal.Quotient.eq_zero_iff_mem]
        exact X_sq_sub_X_mem_booleanIdemIdeal i
      rw [h0]
      exact Ideal.zero_mem _
  · rintro _ ⟨g, hg, rfl⟩
    exact hG.mk_mem hg

/-- Every ideal of `PaperLib.BooleanPolynomial σ (ZMod 2)` over a finite variable type `σ` admits
a finite Boolean Gröbner basis with respect to any monomial order `m`. -/
theorem exists_isBooleanGroebnerBasis {σ : Type*} [Finite σ] (m : MonomialOrder σ)
    (I : Ideal (BooleanPolynomial σ (ZMod 2))) :
    ∃ G : Finset (MvPolynomial σ (ZMod 2)), IsBooleanGroebnerBasis m G I := by
  classical
  obtain ⟨B, hB⟩ := m.exists_finset_isGroebnerBasis (comapMk I)
  let G : Finset (MvPolynomial σ (ZMod 2)) := (B.image multilinearReduce).filter (· ≠ 0)
  refine ⟨G, ⟨fun g hg ↦ ?_, fun p hp hpm hp0 ↦ ?_⟩⟩
  · have hg' := (Finset.mem_filter.mp hg).1
    obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp hg'
    exact ⟨isMultilinear_multilinearReduce b,
      (multilinearReduce_mem_comapMk_iff).mpr (hB.subset hbB)⟩
  · obtain ⟨b, hbB, hb0, hbp⟩ := hB.exists_degree_le_degree hp hp0
    have hdeg_b : ∀ i : σ, m.degree b i ≤ 1 := fun i ↦
      (hbp i).trans (hpm (m.degree p) (m.degree_mem_support hp0) i)
    have hred_ne : multilinearReduce b ≠ 0 :=
      multilinearReduce_ne_zero_of_forall_degree_le_one m hb0 hdeg_b
    refine ⟨multilinearReduce b, Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨b, hbB, rfl⟩, hred_ne⟩, hred_ne, ?_⟩
    rw [degree_multilinearReduce_of_forall_degree_le_one m hb0 hdeg_b]
    exact hbp

end BooleanGroebnerBasis

/-! ### 3. Normal Forms, Uniqueness, and Finite Reduction Criterion -/

section NormalForm

/-- Any polynomial reduced with respect to `liftedBasis σ G` is automatically multilinear. -/
theorem isMultilinear_of_not_degree_le_liftedBasis {σ : Type*} {m : MonomialOrder σ}
    {G : Finset (MvPolynomial σ (ZMod 2))} {r : MvPolynomial σ (ZMod 2)}
    (hr : ∀ c ∈ r.support, ∀ b ∈ liftedBasis σ G, b ≠ 0 → ¬ m.degree b ≤ c) :
    IsMultilinear r := by
  intro c hc i
  by_contra hlt
  have hge2 : 2 ≤ c i := by omega
  have hle : m.degree ((X i : MvPolynomial σ (ZMod 2)) ^ 2 - X i) ≤ c := by
    rw [degree_X_sq_sub_X]
    intro j
    by_cases hj : j = i
    · subst hj; simpa using hge2
    · simp [hj]
  exact hr c hc (X i ^ 2 - X i) (Or.inr ⟨i, rfl⟩) (X_sq_sub_X_ne_zero i) hle

/-- A polynomial `r` is multilinear and reduced with respect to `G` iff it is reduced with respect
to `liftedBasis σ G`. -/
theorem isMultilinear_and_not_degree_le_iff_not_degree_le_liftedBasis {σ : Type*}
    (m : MonomialOrder σ) (G : Finset (MvPolynomial σ (ZMod 2)))
    (r : MvPolynomial σ (ZMod 2)) :
    (IsMultilinear r ∧ ∀ c ∈ r.support, ∀ g ∈ G, g ≠ 0 → ¬ m.degree g ≤ c) ↔
      ∀ c ∈ r.support, ∀ b ∈ liftedBasis σ G, b ≠ 0 → ¬ m.degree b ≤ c := by
  refine ⟨fun ⟨hrm, hred⟩ c hc b hb hb0 hle ↦ ?_,
    fun h ↦ ⟨isMultilinear_of_not_degree_le_liftedBasis h,
      fun c hc g hg hg0 ↦ h c hc g (Or.inl hg) hg0⟩⟩
  rcases hb with hgG | ⟨i, rfl⟩
  · exact hred c hc b hgG hb0 hle
  · have hle2 : 2 ≤ c i := by
      have hi := hle i
      rw [degree_X_sq_sub_X, Finsupp.single_eq_same] at hi
      exact hi
    have hle1 : c i ≤ 1 := hrm c hc i
    omega

/-- The canonical multilinear normal form of `f : PaperLib.BooleanPolynomial σ (ZMod 2)` with
respect to a Boolean Gröbner basis `G` of `I` for the monomial order `m`. -/
@[expose]
noncomputable def IsBooleanGroebnerBasis.normalForm {σ : Type*} {m : MonomialOrder σ}
    {G : Finset (MvPolynomial σ (ZMod 2))} {I : Ideal (BooleanPolynomial σ (ZMod 2))}
    (hG : IsBooleanGroebnerBasis m G I) (f : BooleanPolynomial σ (ZMod 2)) :
    MvPolynomial σ (ZMod 2) :=
  ((isBooleanGroebnerBasis_iff_isGroebnerBasis m G I).mp hG).2.normalForm
    (fun _ _ hb0 ↦ isUnit_leadingCoeff_zmodTwo m hb0) (multilinearRep f)

/-- Definitional unfolding of `PaperLib.BooleanPolynomial.IsBooleanGroebnerBasis.normalForm`. -/
theorem IsBooleanGroebnerBasis.normalForm_def {σ : Type*} {m : MonomialOrder σ}
    {G : Finset (MvPolynomial σ (ZMod 2))} {I : Ideal (BooleanPolynomial σ (ZMod 2))}
    (hG : IsBooleanGroebnerBasis m G I) (f : BooleanPolynomial σ (ZMod 2)) :
    hG.normalForm f =
      ((isBooleanGroebnerBasis_iff_isGroebnerBasis m G I).mp hG).2.normalForm
        (fun _ _ hb0 ↦ isUnit_leadingCoeff_zmodTwo m hb0) (multilinearRep f) :=
  rfl

private lemma IsBooleanGroebnerBasis.normalForm_mem_restrictSupport {σ : Type*}
    {m : MonomialOrder σ} {G : Finset (MvPolynomial σ (ZMod 2))}
    {I : Ideal (BooleanPolynomial σ (ZMod 2))} (hG : IsBooleanGroebnerBasis m G I)
    (f : BooleanPolynomial σ (ZMod 2)) :
    hG.normalForm f ∈ restrictSupport (ZMod 2) (m.standardMonomials (comapMk I)) :=
  ((isBooleanGroebnerBasis_iff_isGroebnerBasis m G I).mp hG).2.normalForm_mem_restrictSupport
    (fun _ _ hb0 ↦ isUnit_leadingCoeff_zmodTwo m hb0) (multilinearRep f)

/-- The normal form `hG.normalForm f` is always multilinear. -/
theorem IsBooleanGroebnerBasis.normalForm_isMultilinear {σ : Type*} {m : MonomialOrder σ}
    {G : Finset (MvPolynomial σ (ZMod 2))} {I : Ideal (BooleanPolynomial σ (ZMod 2))}
    (hG : IsBooleanGroebnerBasis m G I) (f : BooleanPolynomial σ (ZMod 2)) :
    IsMultilinear (hG.normalForm f) := by
  have hGB := ((isBooleanGroebnerBasis_iff_isGroebnerBasis m G I).mp hG).2
  have hsupp := (mem_restrictSupport_iff (R := ZMod 2)).mp (hG.normalForm_mem_restrictSupport f)
  refine (isMultilinear_and_not_degree_le_iff_not_degree_le_liftedBasis m G _).mpr
    (fun c hc ↦ ?_) |>.1
  exact (hGB.mem_standardMonomials_iff).mp (hsupp hc)

/-- Any Boolean polynomial `f` is congruent to `mk (hG.normalForm f)` modulo `I`. -/
theorem IsBooleanGroebnerBasis.sub_mk_normalForm_mem {σ : Type*} {m : MonomialOrder σ}
    {G : Finset (MvPolynomial σ (ZMod 2))} {I : Ideal (BooleanPolynomial σ (ZMod 2))}
    (hG : IsBooleanGroebnerBasis m G I) (f : BooleanPolynomial σ (ZMod 2)) :
    f - mk (hG.normalForm f) ∈ I := by
  have hGB := ((isBooleanGroebnerBasis_iff_isGroebnerBasis m G I).mp hG).2
  have hsub := hGB.sub_normalForm_mem (fun _ _ hb0 ↦ isUnit_leadingCoeff_zmodTwo m hb0)
    (multilinearRep f)
  change multilinearRep f - hG.normalForm f ∈ comapMk I at hsub
  rw [mem_comapMk_iff, map_sub, mk_multilinearRep] at hsub
  exact hsub

/-- No monomial of `hG.normalForm f` is divisible by the leading monomial of a nonzero element of
`G`. -/
theorem IsBooleanGroebnerBasis.normalForm_not_degree_le {σ : Type*} {m : MonomialOrder σ}
    {G : Finset (MvPolynomial σ (ZMod 2))} {I : Ideal (BooleanPolynomial σ (ZMod 2))}
    (hG : IsBooleanGroebnerBasis m G I) (f : BooleanPolynomial σ (ZMod 2)) :
    ∀ c ∈ (hG.normalForm f).support, ∀ g ∈ G, g ≠ 0 → ¬ m.degree g ≤ c := by
  have hGB := ((isBooleanGroebnerBasis_iff_isGroebnerBasis m G I).mp hG).2
  have hsupp := (mem_restrictSupport_iff (R := ZMod 2)).mp (hG.normalForm_mem_restrictSupport f)
  intro c hc g hg hg0
  exact (hGB.mem_standardMonomials_iff).mp (hsupp hc) g (Or.inl hg) hg0

/-- Characterization of `hG.normalForm f = r`: `r` is multilinear, congruent to `f` modulo `I`,
and reduced modulo `G`. -/
theorem IsBooleanGroebnerBasis.normalForm_eq_iff {σ : Type*} {m : MonomialOrder σ}
    {G : Finset (MvPolynomial σ (ZMod 2))} {I : Ideal (BooleanPolynomial σ (ZMod 2))}
    (hG : IsBooleanGroebnerBasis m G I) (f : BooleanPolynomial σ (ZMod 2))
    (r : MvPolynomial σ (ZMod 2)) :
    hG.normalForm f = r ↔
      IsMultilinear r ∧ f - mk r ∈ I ∧ ∀ c ∈ r.support, ∀ g ∈ G, g ≠ 0 → ¬ m.degree g ≤ c := by
  have hGB := ((isBooleanGroebnerBasis_iff_isGroebnerBasis m G I).mp hG).2
  have hchar := hGB.normalForm_eq_iff (fun _ _ hb0 ↦ isUnit_leadingCoeff_zmodTwo m hb0)
    (f := multilinearRep f) (r := r)
  change hG.normalForm f = r ↔ _ at hchar
  rw [hchar, mem_restrictSupport_iff, mem_comapMk_iff, map_sub, mk_multilinearRep]
  refine ⟨fun ⟨hstd, hmem⟩ ↦ ?_, fun ⟨hrm, hmem, hred⟩ ↦ ⟨?_, hmem⟩⟩
  · have hred_lifted : ∀ c ∈ r.support, ∀ b ∈ liftedBasis σ G, b ≠ 0 → ¬ m.degree b ≤ c :=
      fun c hc ↦ (hGB.mem_standardMonomials_iff).mp (hstd hc)
    have hpair := (isMultilinear_and_not_degree_le_iff_not_degree_le_liftedBasis m G r).mpr
      hred_lifted
    exact ⟨hpair.1, hmem, hpair.2⟩
  · intro c hc
    rw [hGB.mem_standardMonomials_iff]
    exact ((isMultilinear_and_not_degree_le_iff_not_degree_le_liftedBasis m G r).mp
      ⟨hrm, hred⟩) c hc

/-- Existence and uniqueness of the reduced multilinear normal form of any Boolean polynomial
modulo `I`. -/
theorem IsBooleanGroebnerBasis.existsUnique_normalForm {σ : Type*} {m : MonomialOrder σ}
    {G : Finset (MvPolynomial σ (ZMod 2))} {I : Ideal (BooleanPolynomial σ (ZMod 2))}
    (hG : IsBooleanGroebnerBasis m G I) (f : BooleanPolynomial σ (ZMod 2)) :
    ∃! r : MvPolynomial σ (ZMod 2),
      IsMultilinear r ∧ f - mk r ∈ I ∧ ∀ c ∈ r.support, ∀ g ∈ G, g ≠ 0 → ¬ m.degree g ≤ c :=
  ⟨hG.normalForm f, ⟨hG.normalForm_isMultilinear f, hG.sub_mk_normalForm_mem f,
    hG.normalForm_not_degree_le f⟩, fun r hr ↦ ((hG.normalForm_eq_iff f r).mpr hr).symm⟩

/-- Ideal membership test: `hG.normalForm f = 0 ↔ f ∈ I`. -/
@[simp]
theorem IsBooleanGroebnerBasis.normalForm_eq_zero_iff_mem {σ : Type*} {m : MonomialOrder σ}
    {G : Finset (MvPolynomial σ (ZMod 2))} {I : Ideal (BooleanPolynomial σ (ZMod 2))}
    (hG : IsBooleanGroebnerBasis m G I) (f : BooleanPolynomial σ (ZMod 2)) :
    hG.normalForm f = 0 ↔ f ∈ I := by
  have hGB := ((isBooleanGroebnerBasis_iff_isGroebnerBasis m G I).mp hG).2
  change hGB.normalForm (fun _ _ hb0 ↦ isUnit_leadingCoeff_zmodTwo m hb0)
    (multilinearRep f) = 0 ↔ f ∈ I
  rw [hGB.normalForm_eq_zero_iff, multilinearRep_mem_comapMk_iff]

/-- Two Boolean polynomials have the same normal form modulo `I` iff `f₁ - f₂ ∈ I`. -/
theorem IsBooleanGroebnerBasis.normalForm_eq_normalForm_iff {σ : Type*} {m : MonomialOrder σ}
    {G : Finset (MvPolynomial σ (ZMod 2))} {I : Ideal (BooleanPolynomial σ (ZMod 2))}
    (hG : IsBooleanGroebnerBasis m G I) (f₁ f₂ : BooleanPolynomial σ (ZMod 2)) :
    hG.normalForm f₁ = hG.normalForm f₂ ↔ f₁ - f₂ ∈ I := by
  have hGB := ((isBooleanGroebnerBasis_iff_isGroebnerBasis m G I).mp hG).2
  change hGB.normalForm (fun _ _ hb0 ↦ isUnit_leadingCoeff_zmodTwo m hb0) (multilinearRep f₁) =
    hGB.normalForm (fun _ _ hb0 ↦ isUnit_leadingCoeff_zmodTwo m hb0) (multilinearRep f₂) ↔
      f₁ - f₂ ∈ I
  rw [hGB.normalForm_eq_normalForm_iff, mem_comapMk_iff, map_sub, mk_multilinearRep,
    mk_multilinearRep]

/-- For a fixed monomial order `m` and ideal `I`, the normal form of `f` is independent of the
choice (or ordering) of Boolean Gröbner basis of `I`. -/
theorem IsBooleanGroebnerBasis.normalForm_eq_of_isBooleanGroebnerBasis {σ : Type*}
    {m : MonomialOrder σ} {G₁ G₂ : Finset (MvPolynomial σ (ZMod 2))}
    {I : Ideal (BooleanPolynomial σ (ZMod 2))} (hG₁ : IsBooleanGroebnerBasis m G₁ I)
    (hG₂ : IsBooleanGroebnerBasis m G₂ I) (f : BooleanPolynomial σ (ZMod 2)) :
    hG₁.normalForm f = hG₂.normalForm f := by
  have hGB₂ := ((isBooleanGroebnerBasis_iff_isGroebnerBasis m G₂ I).mp hG₂).2
  have hstd₁ : hG₁.normalForm f ∈ restrictSupport (ZMod 2) (m.standardMonomials (comapMk I)) :=
    hG₁.normalForm_mem_restrictSupport f
  have hsub₁ : multilinearRep f - hG₁.normalForm f ∈ comapMk I := by
    rw [mem_comapMk_iff, map_sub, mk_multilinearRep]
    exact hG₁.sub_mk_normalForm_mem f
  exact ((hGB₂.normalForm_eq_iff (fun _ _ hb0 ↦ isUnit_leadingCoeff_zmodTwo m hb0)
    (f := multilinearRep f) (r := hG₁.normalForm f)).mpr ⟨hstd₁, hsub₁⟩).symm

/-- Finite-table verification criterion for a Boolean Gröbner basis: if `G` is a finite set of
multilinear polynomials projecting into `I`, and a reduction table `red` reduces every reducible
multilinear exponent `c` strictly downward modulo `I` to a multilinear `G`-reduced polynomial
while fixing irreducible multilinear exponents, and no nonzero `G`-reduced multilinear polynomial
lies in `comapMk I`, then `G` is a Boolean Gröbner basis of `I`. -/
theorem isBooleanGroebnerBasis_of_reduction {σ : Type*} (m : MonomialOrder σ)
    (G : Finset (MvPolynomial σ (ZMod 2))) (I : Ideal (BooleanPolynomial σ (ZMod 2)))
    (hG : ∀ g ∈ G, IsMultilinear g ∧ mk g ∈ I)
    (red : (σ →₀ ℕ) → MvPolynomial σ (ZMod 2))
    (hred_red : ∀ c : σ →₀ ℕ, (∀ i : σ, c i ≤ 1) →
      (∃ g ∈ G, g ≠ 0 ∧ m.degree g ≤ c) →
      IsMultilinear (red c) ∧ mk (monomial c 1 - red c) ∈ I ∧
        ∀ d ∈ (red c).support, d ≺[m] c ∧ ∀ g ∈ G, g ≠ 0 → ¬ m.degree g ≤ d)
    (hred_irred : ∀ c : σ →₀ ℕ, (∀ i : σ, c i ≤ 1) →
      (∀ g ∈ G, g ≠ 0 → ¬ m.degree g ≤ c) → red c = monomial c 1)
    (hzero : ∀ q : MvPolynomial σ (ZMod 2), IsMultilinear q →
      (∀ c ∈ q.support, ∀ g ∈ G, g ≠ 0 → ¬ m.degree g ≤ c) → q ∈ comapMk I → q = 0) :
    IsBooleanGroebnerBasis m G I := by
  classical
  refine ⟨hG, fun p hpI hpm hp0 ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  let q : MvPolynomial σ (ZMod 2) := ∑ c ∈ p.support, red c
  have hterm : ∀ c ∈ p.support, IsMultilinear (red c) ∧
      monomial c (p.coeff c) - red c ∈ comapMk I ∧
      ∀ d ∈ (red c).support, d ≼[m] c ∧ ∀ g ∈ G, g ≠ 0 → ¬ m.degree g ≤ d := by
    intro c hc
    have hcm : ∀ i : σ, c i ≤ 1 := hpm c hc
    have hcoeff : p.coeff c = 1 := zmodTwo_eq_one_of_ne_zero (mem_support_iff.mp hc)
    rw [hcoeff]
    by_cases hred_c : ∃ g ∈ G, g ≠ 0 ∧ m.degree g ≤ c
    · obtain ⟨hrm, hmem, hsupp⟩ := hred_red c hcm hred_c
      exact ⟨hrm, hmem, fun d hd ↦ ⟨(hsupp d hd).1.le, (hsupp d hd).2⟩⟩
    · push Not at hred_c
      have hirred := hred_irred c hcm hred_c
      refine ⟨?_, ?_, fun d hd ↦ ?_⟩
      · rw [hirred]
        exact isMultilinear_monomial hcm 1
      · rw [hirred, sub_self]
        exact Ideal.zero_mem _
      · rw [hirred] at hd
        have hdc : d = c := Finset.mem_singleton.mp (support_monomial_subset hd)
        subst hdc
        exact ⟨le_rfl, hred_c⟩
  have hq_mul : IsMultilinear q :=
    isMultilinear_sum p.support red fun c hc ↦ (hterm c hc).1
  have hq_red : ∀ d ∈ q.support, ∀ g ∈ G, g ≠ 0 → ¬ m.degree g ≤ d := by
    intro d hd
    obtain ⟨c, hc, hdc⟩ := Finset.mem_biUnion.mp (support_sum hd)
    exact ((hterm c hc).2.2 d hdc).2
  have hp_sub_q : p - q ∈ comapMk I := by
    have heq : p - q = ∑ c ∈ p.support, (monomial c (p.coeff c) - red c) := by
      conv_lhs => rw [p.as_sum]
      rw [Finset.sum_sub_distrib]
    rw [heq]
    exact Submodule.sum_mem (comapMk I) fun c hc ↦ (hterm c hc).2.1
  have hqI : q ∈ comapMk I := by
    have hq_eq : q = p - (p - q) := by ring
    rw [hq_eq]
    exact Ideal.sub_mem (comapMk I) hpI hp_sub_q
  have hq0 : q = 0 := hzero q hq_mul hq_red hqI
  have hcoeff_q : q.coeff (m.degree p) = 0 := by simp [hq0]
  have hcoeff_sum : q.coeff (m.degree p) = 1 := by
    dsimp [q]
    rw [coeff_sum, Finset.sum_eq_single (m.degree p)]
    · have hirred := hred_irred (m.degree p) (hpm (m.degree p) (m.degree_mem_support hp0)) hnot
      rw [hirred, coeff_monomial, ite_eq_left rfl]
    · intro c hc hne
      by_cases hd_mem : m.degree p ∈ (red c).support
      · have hle_c : m.degree p ≼[m] c := ((hterm c hc).2.2 (m.degree p) hd_mem).1
        have hge_c : c ≼[m] m.degree p := m.le_degree hc
        exact absurd (m.toSyn.injective (le_antisymm hge_c hle_c)) hne
      · exact notMem_support_iff.mp hd_mem
    · intro hnot_mem
      exact absurd (m.degree_mem_support hp0) hnot_mem
  have h10 : (1 : ZMod 2) = 0 := hcoeff_sum.symm.trans hcoeff_q
  revert h10
  decide

end NormalForm

/-! ### 4. Weighted Lexicographic Order API and Non-Vacuity Witnesses -/

section WeightedLexAndWitnesses

/-- The weighted lexicographic monomial order on `σ →₀ ℕ`, comparing weights `Finsupp.weight w`
first and breaking ties by `MonomialOrder.lex`. -/
@[expose]
noncomputable def wlex {σ : Type*} [LinearOrder σ] [WellFoundedGT σ] (w : σ → ℕ) :
    MonomialOrder σ :=
  MonomialOrder.lex.weightRefinement w

/-- Definitional unfolding of `PaperLib.BooleanPolynomial.wlex`. -/
theorem wlex_def {σ : Type*} [LinearOrder σ] [WellFoundedGT σ] (w : σ → ℕ) :
    wlex w = MonomialOrder.lex.weightRefinement w :=
  rfl

/-- Strict comparison characterization for `PaperLib.BooleanPolynomial.wlex`. -/
theorem wlex_lt_iff {σ : Type*} [LinearOrder σ] [WellFoundedGT σ] (w : σ → ℕ)
    {a b : σ →₀ ℕ} :
    a ≺[wlex w] b ↔
      Finsupp.weight w a < Finsupp.weight w b ∨
        Finsupp.weight w a = Finsupp.weight w b ∧ a ≺[MonomialOrder.lex] b :=
  MonomialOrder.weightRefinement_lt_iff MonomialOrder.lex w

/-- Weak comparison characterization for `PaperLib.BooleanPolynomial.wlex`. -/
theorem wlex_le_iff {σ : Type*} [LinearOrder σ] [WellFoundedGT σ] (w : σ → ℕ)
    {a b : σ →₀ ℕ} :
    a ≼[wlex w] b ↔
      Finsupp.weight w a < Finsupp.weight w b ∨
        Finsupp.weight w a = Finsupp.weight w b ∧ a ≼[MonomialOrder.lex] b :=
  MonomialOrder.weightRefinement_le_iff MonomialOrder.lex w

/-- Strict comparison of single-variable monomials under `PaperLib.BooleanPolynomial.wlex`. -/
theorem wlex_single_lt_iff {σ : Type*} [LinearOrder σ] [WellFoundedGT σ] (w : σ → ℕ)
    {i j : σ} :
    Finsupp.single i 1 ≺[wlex w] Finsupp.single j 1 ↔
      w i < w j ∨ w i = w j ∧ Finsupp.single i 1 ≺[MonomialOrder.lex] Finsupp.single j 1 := by
  simp [wlex_lt_iff, Finsupp.weight_single]

/-- Weak comparison of single-variable monomials under `PaperLib.BooleanPolynomial.wlex`. -/
theorem wlex_single_le_iff {σ : Type*} [LinearOrder σ] [WellFoundedGT σ] (w : σ → ℕ)
    {i j : σ} :
    Finsupp.single i 1 ≼[wlex w] Finsupp.single j 1 ↔
      w i < w j ∨ w i = w j ∧ Finsupp.single i 1 ≼[MonomialOrder.lex] Finsupp.single j 1 := by
  simp [wlex_le_iff, Finsupp.weight_single]

private lemma fin2_single_zero_ne_one :
    Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
  intro h
  have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
  simp at h0

private lemma fin2_zero_ne_single (k : Fin 2) :
    (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single k 1 := by
  intro h
  have hk := congrArg (fun f : Fin 2 →₀ ℕ ↦ f k) h
  simp at hk

private lemma X_zero_add_X_one_ne_zero :
    (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) (ZMod 2)) ≠ 0 := by
  intro h0
  have h00 := congrArg (fun p : MvPolynomial (Fin 2) (ZMod 2) ↦ p.coeff (Finsupp.single 0 1)) h0
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X, coeff_X, ite_eq_left rfl,
    ite_eq_right fin2_single_zero_ne_one.symm, add_zero] at h00
  change (1 : ZMod 2) = 0 at h00
  revert h00
  decide

private lemma bool_sub_eq_add {α : Type*} [BooleanRing α] (a b : α) : a - b = a + b := by
  rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_right (BooleanRing.add_self b)]

private lemma lex_single_one_lt_single_zero :
    Finsupp.single (1 : Fin 2) 1 ≺[MonomialOrder.lex] Finsupp.single 0 1 := by
  rw [MonomialOrder.lex_lt_iff]
  use 0
  simp

private lemma degree_X_zero_add_X_one_lex :
    MonomialOrder.lex.degree (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) (ZMod 2)) =
      Finsupp.single 0 1 := by
  have hlt : MonomialOrder.lex.degree (X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) ≺[
      MonomialOrder.lex] MonomialOrder.lex.degree (X 0 : MvPolynomial (Fin 2) (ZMod 2)) := by
    rw [MonomialOrder.degree_X, MonomialOrder.degree_X]
    exact lex_single_one_lt_single_zero
  rw [MonomialOrder.degree_add_of_lt hlt, MonomialOrder.degree_X]

private lemma wlex_one_two_single_zero_lt_single_one :
    Finsupp.single (0 : Fin 2) 1 ≺[wlex ![1, 2]] Finsupp.single 1 1 := by
  rw [wlex_single_lt_iff]
  left
  decide

private lemma degree_X_zero_add_X_one_wlex :
    (wlex ![1, 2]).degree (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) (ZMod 2)) =
      Finsupp.single 1 1 := by
  have hlt : (wlex ![1, 2]).degree (X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) ≺[
      wlex ![1, 2]] (wlex ![1, 2]).degree (X 1 : MvPolynomial (Fin 2) (ZMod 2)) := by
    rw [MonomialOrder.degree_X, MonomialOrder.degree_X]
    exact wlex_one_two_single_zero_lt_single_one
  rw [add_comm, MonomialOrder.degree_add_of_lt hlt, MonomialOrder.degree_X]

private lemma eval_diag_eq_zero_of_mem_span {a : ZMod 2} {p : MvPolynomial (Fin 2) (ZMod 2)}
    (hp : mk p ∈ Ideal.span {var (0 : Fin 2) + var 1}) :
    _root_.MvPolynomial.eval (fun _ : Fin 2 ↦ a) p = 0 := by
  have hle : Ideal.span {var (0 : Fin 2) + var 1} ≤
      RingHom.ker (BooleanPolynomial.eval (fun _ : Fin 2 ↦ a)) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_add,
      eval_var, eval_var, BooleanRing.add_self]
  have hker := hle hp
  rw [RingHom.mem_ker, eval_mk] at hker
  exact hker

private lemma eq_zero_of_fin2_reduced_mem (k : Fin 2) {q : MvPolynomial (Fin 2) (ZMod 2)}
    (hqI : q ∈ comapMk (Ideal.span {var (0 : Fin 2) + var 1}))
    (hsupp : ∀ c ∈ q.support, c = 0 ∨ c = Finsupp.single k 1) : q = 0 := by
  have hsum : q = C (q.coeff 0) + C (q.coeff (Finsupp.single k 1)) * X k := by
    ext d
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    simp only [coeff_C, coeff_C_mul, coeff_X]
    by_cases hd0 : d = 0
    · subst hd0
      simp [(fin2_zero_ne_single k).symm]
    · by_cases hdk : d = Finsupp.single k 1
      · subst hdk
        simp [fin2_zero_ne_single k]
      · have hd_not : d ∉ q.support := fun hd ↦ (hsupp d hd).elim hd0 hdk
        have h0d : (0 : Fin 2 →₀ ℕ) ≠ d := fun h ↦ hd0 h.symm
        have hsingle : Finsupp.single k 1 ≠ d := fun h ↦ hdk h.symm
        simp [notMem_support_iff.mp hd_not, h0d, hsingle]
  have hev0 := eval_diag_eq_zero_of_mem_span (a := 0) hqI
  have hev1 := eval_diag_eq_zero_of_mem_span (a := 1) hqI
  rw [hsum, map_add, map_mul, eval_C, eval_C, eval_X, mul_zero, add_zero] at hev0
  rw [hsum, map_add, map_mul, eval_C, eval_C, eval_X, mul_one, hev0, zero_add] at hev1
  rw [hsum, hev0, hev1]
  simp

/-- On `Fin 2`, `{X 0 + X 1}` is a Boolean Gröbner basis of `⟨var 0 + var 1⟩` under
`MonomialOrder.lex`. -/
theorem isBooleanGroebnerBasis_lex_X_zero_add_X_one :
    IsBooleanGroebnerBasis MonomialOrder.lex {X (0 : Fin 2) + X 1}
      (Ideal.span {var 0 + var 1}) := by
  let I : Ideal (BooleanPolynomial (Fin 2) (ZMod 2)) := Ideal.span {var 0 + var 1}
  let G : Finset (MvPolynomial (Fin 2) (ZMod 2)) := {X 0 + X 1}
  let red : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) (ZMod 2) :=
    fun c ↦ if c 0 = 1 then X 1 else monomial c 1
  refine isBooleanGroebnerBasis_of_reduction MonomialOrder.lex G I ?_ red ?_ ?_ ?_
  · intro g hg
    rw [Finset.mem_singleton] at hg
    subst hg
    refine ⟨isMultilinear_add (isMultilinear_X 0) (isMultilinear_X 1), ?_⟩
    rw [map_add, ← var_def, ← var_def]
    exact Ideal.subset_span rfl
  · intro c hcm ⟨g, hg, _, hgc⟩
    rw [Finset.mem_singleton] at hg
    subst hg
    rw [degree_X_zero_add_X_one_lex] at hgc
    have hc0 : c 0 = 1 := le_antisymm (hcm 0) (by simpa using hgc 0)
    dsimp [red]
    rw [ite_eq_left hc0]
    refine ⟨isMultilinear_X 1, ?_, fun d hd ↦ ?_⟩
    · rw [map_sub, ← var_def]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hcm 1) with hc1 | hc1
      · have hceq : c = Finsupp.single 0 1 := by
          ext i; fin_cases i <;> simp [hc0, hc1]
        rw [hceq, show monomial (Finsupp.single (0 : Fin 2) 1) (1 : ZMod 2) = X 0 from rfl,
          ← var_def, bool_sub_eq_add]
        exact Ideal.subset_span rfl
      · have hceq : c = Finsupp.single 0 1 + Finsupp.single 1 1 := by
          ext i; fin_cases i <;> simp [hc0, hc1]
        have hmon : monomial c (1 : ZMod 2) = X 0 * X 1 := by
          rw [hceq, X, X, monomial_mul_monomial, one_mul]
        rw [hmon, map_mul, ← var_def, ← var_def]
        have heq : (var (0 : Fin 2) * var 1 - var 1 : BooleanPolynomial (Fin 2) (ZMod 2)) =
            (var 0 + var 1) * var 1 := by
          rw [add_mul, var_mul_self, bool_sub_eq_add]
        rw [heq]
        exact Ideal.mul_mem_right _ I (Ideal.subset_span rfl)
    · rw [support_X] at hd
      have hd_eq : d = Finsupp.single 1 1 := Finset.mem_singleton.mp hd
      subst hd_eq
      refine ⟨?_, fun g hg _ hgd ↦ ?_⟩
      · rw [MonomialOrder.lex_lt_iff]
        use 0
        simp [hc0]
      · rw [Finset.mem_singleton] at hg
        subst hg
        rw [degree_X_zero_add_X_one_lex] at hgd
        have h0 := hgd 0
        simp at h0
  · intro c _ hnot
    have hnot_le := hnot (X 0 + X 1) (Finset.mem_singleton_self _) X_zero_add_X_one_ne_zero
    rw [degree_X_zero_add_X_one_lex] at hnot_le
    have hc0 : c 0 ≠ 1 := by
      intro hc0
      apply hnot_le
      intro i
      fin_cases i
      · simp [hc0]
      · simp
    dsimp [red]
    rw [ite_eq_right hc0]
  · intro q hqm hq_red hqI
    refine eq_zero_of_fin2_reduced_mem 1 hqI fun c hc ↦ ?_
    have hnot_le := hq_red c hc (X 0 + X 1) (Finset.mem_singleton_self _) X_zero_add_X_one_ne_zero
    rw [degree_X_zero_add_X_one_lex] at hnot_le
    have hc0 : c 0 = 0 := by
      by_contra hc0
      apply hnot_le
      intro i
      rw [Finsupp.single_apply]
      split_ifs with hi
      · subst hi; exact Nat.one_le_iff_ne_zero.mpr hc0
      · exact Nat.zero_le _
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hqm c hc 1) with hc1 | hc1
    · left; ext i; fin_cases i <;> simp [hc0, hc1]
    · right; ext i; fin_cases i <;> simp [hc0, hc1]

/-- On `Fin 2`, `{X 0 + X 1}` is a Boolean Gröbner basis of `⟨var 0 + var 1⟩` under the
weighted lexicographic order `wlex ![1, 2]`. -/
theorem isBooleanGroebnerBasis_wlex_X_zero_add_X_one :
    IsBooleanGroebnerBasis (wlex ![1, 2]) {X (0 : Fin 2) + X 1}
      (Ideal.span {var 0 + var 1}) := by
  let I : Ideal (BooleanPolynomial (Fin 2) (ZMod 2)) := Ideal.span {var 0 + var 1}
  let G : Finset (MvPolynomial (Fin 2) (ZMod 2)) := {X 0 + X 1}
  let red : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) (ZMod 2) :=
    fun c ↦ if c 1 = 1 then X 0 else monomial c 1
  refine isBooleanGroebnerBasis_of_reduction (wlex ![1, 2]) G I ?_ red ?_ ?_ ?_
  · intro g hg
    rw [Finset.mem_singleton] at hg
    subst hg
    refine ⟨isMultilinear_add (isMultilinear_X 0) (isMultilinear_X 1), ?_⟩
    rw [map_add, ← var_def, ← var_def]
    exact Ideal.subset_span rfl
  · intro c hcm ⟨g, hg, _, hgc⟩
    rw [Finset.mem_singleton] at hg
    subst hg
    rw [degree_X_zero_add_X_one_wlex] at hgc
    have hc1 : c 1 = 1 := le_antisymm (hcm 1) (by simpa using hgc 1)
    dsimp [red]
    rw [ite_eq_left hc1]
    refine ⟨isMultilinear_X 0, ?_, fun d hd ↦ ?_⟩
    · rw [map_sub, ← var_def]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hcm 0) with hc0 | hc0
      · have hceq : c = Finsupp.single 1 1 := by
          ext i; fin_cases i <;> simp [hc0, hc1]
        rw [hceq, show monomial (Finsupp.single (1 : Fin 2) 1) (1 : ZMod 2) = X 1 from rfl,
          ← var_def, bool_sub_eq_add, add_comm]
        exact Ideal.subset_span rfl
      · have hceq : c = Finsupp.single 0 1 + Finsupp.single 1 1 := by
          ext i; fin_cases i <;> simp [hc0, hc1]
        have hmon : monomial c (1 : ZMod 2) = X 0 * X 1 := by
          rw [hceq, X, X, monomial_mul_monomial, one_mul]
        rw [hmon, map_mul, ← var_def, ← var_def]
        have heq : (var (0 : Fin 2) * var 1 - var 0 : BooleanPolynomial (Fin 2) (ZMod 2)) =
            var 0 * (var 0 + var 1) := by
          rw [mul_add, var_mul_self, bool_sub_eq_add, add_comm]
        rw [heq]
        exact Ideal.mul_mem_left I _ (Ideal.subset_span rfl)
    · rw [support_X] at hd
      have hd_eq : d = Finsupp.single 0 1 := Finset.mem_singleton.mp hd
      subst hd_eq
      refine ⟨?_, fun g hg _ hgd ↦ ?_⟩
      · rw [wlex_lt_iff]
        left
        rw [Finsupp.weight_single, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
          Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one, one_mul, hc1]
        omega
      · rw [Finset.mem_singleton] at hg
        subst hg
        rw [degree_X_zero_add_X_one_wlex] at hgd
        have h1 := hgd 1
        simp at h1
  · intro c _ hnot
    have hnot_le := hnot (X 0 + X 1) (Finset.mem_singleton_self _) X_zero_add_X_one_ne_zero
    rw [degree_X_zero_add_X_one_wlex] at hnot_le
    have hc1 : c 1 ≠ 1 := by
      intro hc1
      apply hnot_le
      intro i
      fin_cases i
      · simp
      · simp [hc1]
    dsimp [red]
    rw [ite_eq_right hc1]
  · intro q hqm hq_red hqI
    refine eq_zero_of_fin2_reduced_mem 0 hqI fun c hc ↦ ?_
    have hnot_le := hq_red c hc (X 0 + X 1) (Finset.mem_singleton_self _) X_zero_add_X_one_ne_zero
    rw [degree_X_zero_add_X_one_wlex] at hnot_le
    have hc1 : c 1 = 0 := by
      by_contra hc1
      apply hnot_le
      intro i
      rw [Finsupp.single_apply]
      split_ifs with hi
      · subst hi; exact Nat.one_le_iff_ne_zero.mpr hc1
      · exact Nat.zero_le _
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hqm c hc 0) with hc0 | hc0
    · left; ext i; fin_cases i <;> simp [hc0, hc1]
    · right; ext i; fin_cases i <;> simp [hc0, hc1]

/-- For the nontrivial proper ideal `I = Ideal.span {var 0 + var 1}`, the `MonomialOrder.lex`
normal form of `var 0` is `X 1`, whereas the `wlex ![1, 2]` normal form of `var 0` is `X 0`. -/
theorem normalForm_var_zero_lex_and_wlex :
    (Ideal.span {var (0 : Fin 2) + var 1} : Ideal (BooleanPolynomial (Fin 2) (ZMod 2))) ≠ ⊥ ∧
      (Ideal.span {var (0 : Fin 2) + var 1} : Ideal (BooleanPolynomial (Fin 2) (ZMod 2))) ≠ ⊤ ∧
      isBooleanGroebnerBasis_lex_X_zero_add_X_one.normalForm (var 0) = X 1 ∧
      isBooleanGroebnerBasis_wlex_X_zero_add_X_one.normalForm (var 0) = X 0 ∧
      (X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) ≠ X 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hbot
    have hmem : var (0 : Fin 2) + var 1 ∈
        (⊥ : Ideal (BooleanPolynomial (Fin 2) (ZMod 2))) :=
      hbot ▸ Ideal.subset_span rfl
    rw [Ideal.mem_bot] at hmem
    have hev := congrArg (BooleanPolynomial.eval ![1, 0]) hmem
    simp only [map_add, eval_var, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero,
      add_zero] at hev
    revert hev
    decide
  · intro htop
    have hmem : (1 : BooleanPolynomial (Fin 2) (ZMod 2)) ∈
        Ideal.span {var (0 : Fin 2) + var 1} :=
      htop ▸ Submodule.mem_top
    have h0 := eval_diag_eq_zero_of_mem_span (a := 0) (p := 1) (by simpa using hmem)
    rw [map_one] at h0
    revert h0
    decide
  · refine (isBooleanGroebnerBasis_lex_X_zero_add_X_one.normalForm_eq_iff (var 0) (X 1)).mpr
      ⟨isMultilinear_X 1, ?_, fun c hc g hg _ hgc ↦ ?_⟩
    · rw [← var_def, bool_sub_eq_add]
      exact Ideal.subset_span rfl
    · rw [Finset.mem_singleton] at hg
      subst hg
      rw [support_X] at hc
      have hc_eq : c = Finsupp.single 1 1 := Finset.mem_singleton.mp hc
      subst hc_eq
      rw [degree_X_zero_add_X_one_lex] at hgc
      have h0 := hgc 0
      simp at h0
  · refine (isBooleanGroebnerBasis_wlex_X_zero_add_X_one.normalForm_eq_iff (var 0) (X 0)).mpr
      ⟨isMultilinear_X 0, ?_, fun c hc g hg _ hgc ↦ ?_⟩
    · rw [← var_def, sub_self]
      exact Ideal.zero_mem _
    · rw [Finset.mem_singleton] at hg
      subst hg
      rw [support_X] at hc
      have hc_eq : c = Finsupp.single 0 1 := Finset.mem_singleton.mp hc
      subst hc_eq
      rw [degree_X_zero_add_X_one_wlex] at hgc
      have h1 := hgc 1
      simp at h1
  · intro h
    have h0 := congrArg (fun p : MvPolynomial (Fin 2) (ZMod 2) ↦ p.coeff (Finsupp.single 0 1)) h
    simp only [coeff_X, fin2_single_zero_ne_one.symm, ite_false, ite_true] at h0
    revert h0
    decide

/-- For the ideal `I = Ideal.span {var 0 + var 1}`, the `MonomialOrder.lex` normal form of
`var 1` is `X 1`, whereas the `wlex ![1, 2]` normal form of `var 1` is `X 0`. -/
theorem normalForm_var_one_lex_and_wlex :
    isBooleanGroebnerBasis_lex_X_zero_add_X_one.normalForm (var 1) = X 1 ∧
      isBooleanGroebnerBasis_wlex_X_zero_add_X_one.normalForm (var 1) = X 0 := by
  have hmem : (var (1 : Fin 2) - var 0 : BooleanPolynomial (Fin 2) (ZMod 2)) ∈
      Ideal.span {var (0 : Fin 2) + var 1} := by
    rw [bool_sub_eq_add, add_comm]
    exact Ideal.subset_span rfl
  refine ⟨?_, ?_⟩
  · rw [(isBooleanGroebnerBasis_lex_X_zero_add_X_one.normalForm_eq_normalForm_iff
      (var 1) (var 0)).mpr hmem]
    exact normalForm_var_zero_lex_and_wlex.2.2.1
  · rw [(isBooleanGroebnerBasis_wlex_X_zero_add_X_one.normalForm_eq_normalForm_iff
      (var 1) (var 0)).mpr hmem]
    exact normalForm_var_zero_lex_and_wlex.2.2.2.1

/-- Negative witness: for any monomial order `m` on `Fin 2`, the singleton `{X 0 * X 1}` is
multilinear and lies in `comapMk (Ideal.span {var 0 * var 1, var 0 + var 1})`, yet is not a
Boolean Gröbner basis of `Ideal.span {var 0 * var 1, var 0 + var 1}`. -/
theorem not_isBooleanGroebnerBasis_X_zero_mul_X_one (m : MonomialOrder (Fin 2)) :
    ¬ IsBooleanGroebnerBasis m {X (0 : Fin 2) * X 1}
      (Ideal.span {var 0 * var 1, var 0 + var 1}) := by
  intro hG
  have hp_mem : X (0 : Fin 2) + X 1 ∈
      comapMk (Ideal.span {var (0 : Fin 2) * var 1, var 0 + var 1}) := by
    rw [mem_comapMk_iff, map_add, ← var_def, ← var_def]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hp_mul : IsMultilinear (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) (ZMod 2)) :=
    isMultilinear_add (isMultilinear_X 0) (isMultilinear_X 1)
  obtain ⟨g, hg, _, hgp⟩ := hG.exists_degree_le_degree hp_mem hp_mul X_zero_add_X_one_ne_zero
  rw [Finset.mem_singleton] at hg
  subst hg
  have hprod : (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) (ZMod 2)) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [X, X, monomial_mul_monomial, one_mul]
  have hdeg_g : m.degree (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) (ZMod 2)) =
      Finsupp.single 0 1 + Finsupp.single 1 1 := by
    classical
    rw [hprod, m.degree_monomial, ite_eq_right one_ne_zero]
  rw [hdeg_g] at hgp
  have hsupp_deg : m.degree (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) (ZMod 2)) ∈
      (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) (ZMod 2)).support :=
    m.degree_mem_support X_zero_add_X_one_ne_zero
  have hle01 : ∀ c ∈ (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) (ZMod 2)).support,
      c 0 + c 1 ≤ 1 := by
    intro c hc
    rcases Finset.mem_union.mp (support_add hc) with hc0 | hc1
    · rw [support_X] at hc0
      have hceq : c = Finsupp.single 0 1 := Finset.mem_singleton.mp hc0
      subst hceq; simp
    · rw [support_X] at hc1
      have hceq : c = Finsupp.single 1 1 := Finset.mem_singleton.mp hc1
      subst hceq; simp
  have hsum_deg := hle01 _ hsupp_deg
  have h0 := hgp 0
  have h1 := hgp 1
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at h0 h1
  omega

end WeightedLexAndWitnesses

end BooleanPolynomial

end PaperLib
