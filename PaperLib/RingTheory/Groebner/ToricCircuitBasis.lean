module

public import PaperLib.Optimization.IntegerProgramming.GraverBasis
public import PaperLib.RingTheory.Groebner.BinomialIdeal
public import PaperLib.RingTheory.Groebner.UniversalBasis
public import TauCeti.RingTheory.MvPolynomial.ToricIdeal.Basic

import PaperLib.Optimization.IntegerProgramming.GraverEdges
import TauCeti.Data.Finsupp.MonomialOrder.Weight

/-!
# Toric Ideals of Integer Matrices, Circuits, and Universal Gröbner Bases

This module connects the toric ideal `PaperLib.Matrix.toricIdeal A R` of an integer matrix
`A : Matrix m n ℤ` to pure binomial ideals, matrix circuits (`PaperLib.Matrix.IsCircuit`,
`PaperLib.Matrix.circuits`), and Graver bases (`Matrix.graverBasis`), proving Sturmfels's
characterization of circuits of totally unimodular matrices as minimal universal Gröbner bases
under standard Lean axioms:

1. **Matrix toric ideals and vector splitting**: `PaperLib.Matrix.toricIdeal A R` equals
   `TauCeti.toricIdeal` applied to the column vectors of `A` and coincides with the pure binomial
   ideal of nonnegative pairs with equal `A`-image. Integer kernel vectors split into disjoint
   positive and negative exponents `PaperLib.Matrix.posExponent` and `PaperLib.Matrix.negExponent`,
   forming `PaperLib.Matrix.binomialOfVec`.
2. **Circuits and total unimodularity**: `PaperLib.Matrix.IsCircuit A c` characterizes primitive
   nonzero integer kernel vectors of inclusion-minimal support. When `A.IsTotallyUnimodular`, the
   Graver basis `A.graverBasis` coincides with `A.circuits` (and every circuit has entries in
   `{-1, 0, 1}`), and any kernel vector supported in the support of a circuit is an integer
   multiple of it.
3. **Minimal universal Gröbner bases**: When `A.IsTotallyUnimodular`, the circuit binomials
   `{A.binomialOfVec K c | c ∈ A.circuits}` form a universal Gröbner basis of `A.toricIdeal K`,
   every reduced Gröbner basis of `A.toricIdeal K` consists solely of circuit binomials, every
   positively oriented circuit binomial lies in the reduced Gröbner basis for an explicit weighted
   monomial order, and any universal Gröbner basis of `A.toricIdeal K` must contain elements
   realizing the positive leading exponent of every circuit.
4. **Non-vacuity and sharpness**: Concrete `Fin 1 × Fin 3` totally unimodular separation witness
   whose circuits equal its Graver basis and generate a minimal universal Gröbner basis,
   contrasted with a non-totally-unimodular `1 × 2` matrix whose Graver element `![1, 2]` fails
   `|g j| ≤ 1`.

## Main definitions

- `PaperLib.Matrix.toricIdeal`: toric ideal of an integer matrix `A : Matrix m n ℤ`.
- `PaperLib.Matrix.posExponent`, `PaperLib.Matrix.negExponent`, `PaperLib.Matrix.binomialOfVec`:
  nonnegative split of integer vectors and induced pure binomials.
- `PaperLib.Matrix.IsCircuit`, `PaperLib.Matrix.circuits`: primitive minimal-support kernel
  circuits of an integer matrix.

## Main results

- `PaperLib.Matrix.toricIdeal_eq_pureBinomialIdeal`,
  `PaperLib.Matrix.monomial_sub_monomial_mem_toricIdeal_iff`,
  `PaperLib.Matrix.binomialOfVec_mem_toricIdeal_iff`: pure-binomial characterization of matrix
  toric ideals.
- `PaperLib.Matrix.IsTotallyUnimodular.graverBasis_eq_circuits`,
  `PaperLib.Matrix.IsTotallyUnimodular.circuits_eq_graverBasis`,
  `PaperLib.Matrix.IsTotallyUnimodular.abs_le_one_of_mem_circuits`,
  `PaperLib.Matrix.IsTotallyUnimodular.exists_zsmul_eq_of_support_subset`: equality of circuits
  and the Graver basis under total unimodularity, and minimal-support proportionality.
- `PaperLib.Matrix.IsTotallyUnimodular.isUniversalGroebnerBasis_circuitBinomials`,
  `PaperLib.Matrix.IsTotallyUnimodular.isReducedGroebnerBasis_subset_circuitBinomials`,
  `PaperLib.Matrix.IsTotallyUnimodular.exists_monomialOrder_binomialOfVec_mem_reducedGroebnerBasis`,
  `PaperLib.Matrix.IsTotallyUnimodular.exists_degree_eq_of_isUniversalGroebnerBasis`: universal
  Gröbner basis and minimality theorem for totally unimodular matrices.
- `PaperLib.Matrix.exists_nontrivial_circuit_universalGroebner_separation`: concrete nontrivial
  separation witness.

## References

- Bernd Sturmfels, *Gröbner Bases and Convex Polytopes*, University Lecture Series, Vol. 8,
  American Mathematical Society, Providence, RI, 1995 (`doi:10.1090/ulect/008`).
- Jürgen Herzog, Takayuki Hibi, and Hidefumi Ohsugi, *Binomial Ideals*, Graduate Texts in
  Mathematics, Vol. 279, Springer, Cham, 2018 (`doi:10.1007/978-3-319-95349-6`).
-/

public section

open scoped Matrix MonomialOrder

namespace PaperLib

namespace Matrix

open MvPolynomial

/-! ### 1. Toric ideal of an integer matrix and positive/negative exponent split -/

section ToricIdeal

variable {m n R : Type*}

/-- The toric ideal of an integer matrix `A : Matrix m n ℤ` inside `MvPolynomial n R`, defined as
`TauCeti.toricIdeal R` of the columns of `A`. -/
@[expose] noncomputable def toricIdeal (A : Matrix m n ℤ) (R : Type*) [CommRing R] :
    Ideal (MvPolynomial n R) :=
  TauCeti.toricIdeal R fun j i ↦ A i j

/-- Definitional unfolding of `PaperLib.Matrix.toricIdeal`. -/
lemma toricIdeal_def (A : Matrix m n ℤ) (R : Type*) [CommRing R] :
    toricIdeal A R = TauCeti.toricIdeal R fun j i ↦ A i j :=
  rfl

private lemma linearCombination_col_eq_mulVec [Fintype n] (A : Matrix m n ℤ) (u : n →₀ ℕ) :
    Finsupp.linearCombination ℕ (fun j i ↦ A i j) u =
      A *ᵥ fun j ↦ (u j : ℤ) := by
  ext i
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, _root_.Matrix.mulVec_apply]
  change ∑ j ∈ u.support, u j • A i j = ∑ j : n, A i j * (u j : ℤ)
  rw [← Finset.sum_subset (Finset.subset_univ u.support)]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  · intro j _ hj
    rw [Finsupp.notMem_support_iff.1 hj]
    simp

/-- `PaperLib.Matrix.toricIdeal A R` coincides with `MvPolynomial.pureBinomialIdeal R` generated
by exponent pairs `(u, v)` having equal `A`-image. -/
theorem toricIdeal_eq_pureBinomialIdeal [Fintype n] (A : Matrix m n ℤ) (R : Type*) [CommRing R] :
    toricIdeal A R =
      MvPolynomial.pureBinomialIdeal R
        {p : (n →₀ ℕ) × (n →₀ ℕ) |
          A *ᵥ (fun j ↦ (p.1 j : ℤ)) = A *ᵥ (fun j ↦ (p.2 j : ℤ))} := by
  rw [toricIdeal_def, TauCeti.toricIdeal_eq_span, MvPolynomial.pureBinomialIdeal_def]
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists]
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    refine ⟨u, v, ?_, rfl⟩
    simpa only [linearCombination_col_eq_mulVec] using huv
  · rintro ⟨u, v, huv, rfl⟩
    refine ⟨u, v, ?_, rfl⟩
    simpa only [linearCombination_col_eq_mulVec] using huv

/-- Over a nontrivial commutative ring, `monomial u 1 - monomial v 1 ∈ toricIdeal A R` if and
only if `(fun j ↦ (u j : ℤ) - (v j : ℤ)) ∈ LinearMap.ker A.mulVecLin`. -/
theorem monomial_sub_monomial_mem_toricIdeal_iff [Fintype n] [CommRing R] [Nontrivial R]
    {A : Matrix m n ℤ} {u v : n →₀ ℕ} :
    monomial u (1 : R) - monomial v 1 ∈ toricIdeal A R ↔
      (fun j ↦ (u j : ℤ) - (v j : ℤ)) ∈ LinearMap.ker A.mulVecLin := by
  rw [toricIdeal_def, TauCeti.monomial_sub_monomial_mem_toricIdeal_iff,
    linearCombination_col_eq_mulVec, linearCombination_col_eq_mulVec,
    LinearMap.mem_ker, _root_.Matrix.mulVecLin_apply]
  have hsub : (fun j ↦ (u j : ℤ) - (v j : ℤ)) =
      (fun j ↦ (u j : ℤ)) - (fun j ↦ (v j : ℤ)) := rfl
  rw [hsub, _root_.Matrix.mulVec_sub, sub_eq_zero]

end ToricIdeal

section ExponentSplit

variable {n : Type*} [Fintype n]

/-- The positive-part monomial exponent `v⁺ : n →₀ ℕ` of an integer vector `v : n → ℤ`. -/
@[expose] noncomputable def posExponent (v : n → ℤ) : n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j ↦ (v j).toNat

/-- Definitional unfolding of `PaperLib.Matrix.posExponent`. -/
lemma posExponent_def (v : n → ℤ) :
    posExponent v = Finsupp.equivFunOnFinite.symm fun j ↦ (v j).toNat :=
  rfl

@[simp]
lemma posExponent_apply (v : n → ℤ) (j : n) : posExponent v j = (v j).toNat :=
  rfl

/-- The negative-part monomial exponent `v⁻ : n →₀ ℕ` of an integer vector `v : n → ℤ`. -/
@[expose] noncomputable def negExponent (v : n → ℤ) : n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j ↦ (-v j).toNat

/-- Definitional unfolding of `PaperLib.Matrix.negExponent`. -/
lemma negExponent_def (v : n → ℤ) :
    negExponent v = Finsupp.equivFunOnFinite.symm fun j ↦ (-v j).toNat :=
  rfl

@[simp]
lemma negExponent_apply (v : n → ℤ) (j : n) : negExponent v j = (-v j).toNat :=
  rfl

@[simp]
lemma posExponent_neg (v : n → ℤ) : posExponent (-v) = negExponent v :=
  rfl

@[simp]
lemma negExponent_neg (v : n → ℤ) : negExponent (-v) = posExponent v := by
  ext j
  simp

@[simp]
lemma posExponent_zero : posExponent (0 : n → ℤ) = 0 := by
  ext
  simp

@[simp]
lemma negExponent_zero : negExponent (0 : n → ℤ) = 0 := by
  ext
  simp

/-- The signed reconstruction identity `(posExponent v j : ℤ) - (negExponent v j : ℤ) = v j`. -/
lemma intCast_posExponent_sub_negExponent (v : n → ℤ) (j : n) :
    (posExponent v j : ℤ) - (negExponent v j : ℤ) = v j := by
  simp only [posExponent_apply, negExponent_apply]
  omega

/-- Positive and negative exponent parts have disjoint supports. -/
theorem disjoint_support_posExponent_negExponent (v : n → ℤ) :
    Disjoint (posExponent v).support (negExponent v).support := by
  classical
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  rw [Finsupp.mem_support_iff, posExponent_apply] at hj₁
  rw [Finsupp.mem_support_iff, negExponent_apply] at hj₂
  omega

/-- The union of the supports of `posExponent v` and `negExponent v` is the support of `v`. -/
lemma mem_support_pos_or_neg_iff {v : n → ℤ} {j : n} :
    j ∈ (posExponent v).support ∨ j ∈ (negExponent v).support ↔ v j ≠ 0 := by
  simp only [Finsupp.mem_support_iff, posExponent_apply, negExponent_apply]
  omega

/-- The pure binomial `monomial (posExponent v) 1 - monomial (negExponent v) 1` associated to
`v : n → ℤ`. -/
@[expose] noncomputable def binomialOfVec (R : Type*) [CommRing R] (v : n → ℤ) :
    MvPolynomial n R :=
  monomial (posExponent v) (1 : R) - monomial (negExponent v) 1

/-- Definitional unfolding of `PaperLib.Matrix.binomialOfVec`. -/
lemma binomialOfVec_def (R : Type*) [CommRing R] (v : n → ℤ) :
    binomialOfVec R v = monomial (posExponent v) (1 : R) - monomial (negExponent v) 1 :=
  rfl

@[simp]
lemma binomialOfVec_neg (R : Type*) [CommRing R] (v : n → ℤ) :
    binomialOfVec R (-v) = -binomialOfVec R v := by
  simp [binomialOfVec_def, neg_sub]

@[simp]
lemma binomialOfVec_zero (R : Type*) [CommRing R] :
    binomialOfVec R (0 : n → ℤ) = 0 := by
  simp [binomialOfVec_def]

/-- Over a nontrivial commutative ring, `binomialOfVec R v ∈ toricIdeal A R` if and only if
`v ∈ LinearMap.ker A.mulVecLin`. -/
theorem binomialOfVec_mem_toricIdeal_iff {m R : Type*} [CommRing R] [Nontrivial R]
    {A : Matrix m n ℤ} {v : n → ℤ} :
    binomialOfVec R v ∈ toricIdeal A R ↔ v ∈ LinearMap.ker A.mulVecLin := by
  rw [binomialOfVec_def, monomial_sub_monomial_mem_toricIdeal_iff]
  have heq : (fun j ↦ (posExponent v j : ℤ) - (negExponent v j : ℤ)) = v :=
    funext (intCast_posExponent_sub_negExponent v)
  rw [heq]

end ExponentSplit

/-! ### 2. Circuits of integer matrices and equality with the Graver basis under TU -/

section Circuits

variable {m n : Type*}

/-- A vector `c : n → ℤ` is a *circuit* of `A : Matrix m n ℤ` if `c ∈ LinearMap.ker A.mulVecLin`,
`c ≠ 0`, `c` is primitive (`gcd |c j| = 1`), and `c` has inclusion-minimal support among nonzero
elements of `LinearMap.ker A.mulVecLin`. -/
@[expose] def IsCircuit [Fintype n] (A : Matrix m n ℤ) (c : n → ℤ) : Prop :=
  c ∈ LinearMap.ker A.mulVecLin ∧ c ≠ 0 ∧
    (Finset.univ.gcd fun j ↦ (c j).natAbs) = 1 ∧
    ∀ h ∈ LinearMap.ker A.mulVecLin, h ≠ 0 →
      Function.support h ⊆ Function.support c → Function.support h = Function.support c

/-- Definitional unfolding of `PaperLib.Matrix.IsCircuit`. -/
lemma isCircuit_def [Fintype n] (A : Matrix m n ℤ) (c : n → ℤ) :
    IsCircuit A c =
      (c ∈ LinearMap.ker A.mulVecLin ∧ c ≠ 0 ∧
        (Finset.univ.gcd fun j ↦ (c j).natAbs) = 1 ∧
        ∀ h ∈ LinearMap.ker A.mulVecLin, h ≠ 0 →
          Function.support h ⊆ Function.support c → Function.support h = Function.support c) :=
  rfl

/-- Characterization of `PaperLib.Matrix.IsCircuit`. -/
@[grind =]
lemma isCircuit_iff [Fintype n] {A : Matrix m n ℤ} {c : n → ℤ} :
    IsCircuit A c ↔
      c ∈ LinearMap.ker A.mulVecLin ∧ c ≠ 0 ∧
        (Finset.univ.gcd fun j ↦ (c j).natAbs) = 1 ∧
        ∀ h ∈ LinearMap.ker A.mulVecLin, h ≠ 0 →
          Function.support h ⊆ Function.support c → Function.support h = Function.support c :=
  Iff.rfl

/-- A circuit lies in `LinearMap.ker A.mulVecLin`. -/
lemma IsCircuit.mem_ker [Fintype n] {A : Matrix m n ℤ} {c : n → ℤ} (hc : IsCircuit A c) :
    c ∈ LinearMap.ker A.mulVecLin :=
  hc.1

/-- A circuit is nonzero. -/
lemma IsCircuit.ne_zero [Fintype n] {A : Matrix m n ℤ} {c : n → ℤ} (hc : IsCircuit A c) :
    c ≠ 0 :=
  hc.2.1

/-- The absolute values of the entries of a circuit have GCD `1`. -/
lemma IsCircuit.gcd_natAbs [Fintype n] {A : Matrix m n ℤ} {c : n → ℤ} (hc : IsCircuit A c) :
    (Finset.univ.gcd fun j ↦ (c j).natAbs) = 1 :=
  hc.2.2.1

/-- Any nonzero kernel vector supported inside a circuit has the same support. -/
lemma IsCircuit.support_eq_of_subset [Fintype n] {A : Matrix m n ℤ} {c h : n → ℤ}
    (hc : IsCircuit A c) (hh : h ∈ LinearMap.ker A.mulVecLin) (hh0 : h ≠ 0)
    (hsub : Function.support h ⊆ Function.support c) :
    Function.support h = Function.support c :=
  hc.2.2.2 h hh hh0 hsub

/-- Negation preserves `PaperLib.Matrix.IsCircuit`. -/
theorem neg_isCircuit_iff [Fintype n] {A : Matrix m n ℤ} {c : n → ℤ} :
    IsCircuit A (-c) ↔ IsCircuit A c := by
  have aux : ∀ d : n → ℤ, IsCircuit A d → IsCircuit A (-d) := fun d ⟨hk, hd0, hgcd, hmin⟩ ↦ by
    refine ⟨Submodule.neg_mem _ hk, neg_ne_zero.mpr hd0, ?_, fun h hh hh0 hsub ↦ ?_⟩
    · simpa [Int.natAbs_neg] using hgcd
    · rw [Function.support_neg] at hsub ⊢
      exact hmin h hh hh0 hsub
  exact ⟨fun h ↦ neg_neg c ▸ aux (-c) h, aux c⟩

/-- The set of circuits of `A : Matrix m n ℤ`. -/
@[expose] def circuits [Fintype n] (A : Matrix m n ℤ) : Set (n → ℤ) :=
  {c | IsCircuit A c}

/-- Definitional unfolding of `PaperLib.Matrix.circuits`. -/
lemma circuits_def [Fintype n] (A : Matrix m n ℤ) : circuits A = {c | IsCircuit A c} :=
  rfl

/-- Membership characterization for `PaperLib.Matrix.circuits`. -/
@[simp, grind =]
lemma mem_circuits_iff [Fintype n] {A : Matrix m n ℤ} {c : n → ℤ} :
    c ∈ circuits A ↔ IsCircuit A c :=
  Iff.rfl

/-- Negation preserves `PaperLib.Matrix.circuits`. -/
theorem neg_mem_circuits_iff [Fintype n] {A : Matrix m n ℤ} {c : n → ℤ} :
    -c ∈ circuits A ↔ c ∈ circuits A :=
  neg_isCircuit_iff

section TotallyUnimodularCircuits

variable [Fintype n] {A : Matrix m n ℤ}

private lemma exists_mem_graverBasis_conformal_of_ne_zero
    {h : n → ℤ} (hh : h ∈ LinearMap.ker A.mulVecLin) (hh0 : h ≠ 0) :
    ∃ g ∈ A.graverBasis, ConformalLe g h := by
  obtain ⟨r, g, c, _, hgG, hconf, _, hsum⟩ := A.exists_conformal_graver_sum hh
  have hr : 0 < r := by
    by_contra hr0
    have hr' : r = 0 := Nat.eq_zero_of_not_pos hr0
    subst hr'
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    exact hh0 hsum
  exact ⟨g ⟨0, hr⟩, hgG ⟨0, hr⟩, hconf ⟨0, hr⟩⟩

omit [Fintype n] in
private lemma support_subset_of_conformalLe {x y : n → ℤ} (h : ConformalLe x y) :
    Function.support x ⊆ Function.support y := by
  intro j hj
  rw [Function.mem_support] at hj ⊢
  intro hy
  have habs := (h j).2
  rw [hy, abs_zero] at habs
  exact hj (abs_nonpos_iff.mp habs)

private lemma eq_or_eq_neg_of_mem_graverBasis_of_support_subset
    (hA : A.IsTotallyUnimodular) {g g'₀ : n → ℤ}
    (hg : g ∈ A.graverBasis) (hg'₀ : g'₀ ∈ A.graverBasis)
    (hsubg : Function.support g'₀ ⊆ Function.support g) :
    g'₀ = g ∨ g'₀ = -g := by
  classical
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 (A.mem_graverBasis_iff.1 hg'₀).2.1
  rw [Pi.zero_apply] at hj₀
  have hj₀g : g j₀ ≠ 0 := Function.mem_support.1 (hsubg (Function.mem_support.2 hj₀))
  have habs_g (j : n) : -1 ≤ g j ∧ g j ≤ 1 := abs_le.1 (hA.abs_le_one_of_mem_graverBasis hg j)
  have habs_g'₀ (j : n) : -1 ≤ g'₀ j ∧ g'₀ j ≤ 1 :=
    abs_le.1 (hA.abs_le_one_of_mem_graverBasis hg'₀ j)
  let g' : n → ℤ := if g'₀ j₀ = g j₀ then g'₀ else -g'₀
  have hg' : g' ∈ A.graverBasis := by
    dsimp [g']
    split_ifs
    · exact hg'₀
    · exact A.neg_mem_graverBasis_iff.2 hg'₀
  have hg'j₀ : g' j₀ = g j₀ := by
    dsimp [g']
    split_ifs with heq
    · exact heq
    · rw [Pi.neg_apply]
      have h1 := habs_g'₀ j₀
      have h2 := habs_g j₀
      omega
  have habs_g' (j : n) : -1 ≤ g' j ∧ g' j ≤ 1 :=
    abs_le.1 (hA.abs_le_one_of_mem_graverBasis hg' j)
  have hsum_ker : g + g' ∈ LinearMap.ker A.mulVecLin :=
    Submodule.add_mem _ (A.graverBasis_subset_ker hg) (A.graverBasis_subset_ker hg')
  obtain ⟨r, u, c, _, huG, hconf, _, hsum⟩ := A.exists_conformal_graver_sum hsum_ker
  have hu_eq (i : Fin r) : u i = g := by
    refine (A.mem_graverBasis_iff.1 hg).2.2 (u i) (A.graverBasis_subset_ker (huG i))
      (A.mem_graverBasis_iff.1 (huG i)).2.1 fun j ↦ ?_
    have hci1 := (hconf i j).1
    have hci2 := abs_le.1 (hconf i j).2
    rw [Pi.add_apply] at hci1 hci2
    have hg_le := habs_g j
    have hg'_le := habs_g' j
    have hu_le := abs_le.1 (hA.abs_le_one_of_mem_graverBasis (huG i) j)
    have hsub_gg' : Function.support g' ⊆ Function.support g := by
      dsimp [g']
      split_ifs <;> simp [hsubg]
    by_cases hj_supp : j ∈ Function.support g
    · have hgj_ne : g j ≠ 0 := Function.mem_support.1 hj_supp
      have hgj : g j = 1 ∨ g j = -1 := by omega
      have hci2' := (hconf i j).2
      rw [Pi.add_apply] at hci2'
      by_cases hsum0 : g j + g' j = 0
      · rw [hsum0, abs_zero, abs_nonpos_iff] at hci2'
        simp [hci2']
      · constructor
        · rcases hgj with hg1 | hg1
          · have hgp0 : 0 ≤ g' j := by omega
            have hpos : 0 < g j + g' j := by omega
            have hu0 : 0 ≤ u i j := nonneg_of_mul_nonneg_left hci1 hpos
            rw [hg1, mul_one]
            exact hu0
          · have hgp0 : g' j ≤ 0 := by omega
            have hneg : g j + g' j < 0 := by omega
            have hu0 : u i j ≤ 0 := nonpos_of_mul_nonneg_left hci1 hneg
            rw [hg1, mul_neg_one]
            exact neg_nonneg.mpr hu0
        · rw [abs_le]
          rcases hgj with hg1 | hg1 <;> rw [hg1] <;> simp <;> omega
    · have hgj0 : g j = 0 := Function.notMem_support.1 hj_supp
      have hg'j0 : g' j = 0 := Function.notMem_support.1 fun hj' ↦ hj_supp (hsub_gg' hj')
      have hu0 : u i j = 0 := by
        have := (hconf i j).2
        rw [Pi.add_apply, hgj0, hg'j0, add_zero, abs_zero] at this
        exact abs_nonpos_iff.mp this
      simp [hgj0, hu0]
  let N : ℤ := ∑ i : Fin r, (c i : ℤ)
  have hsum_eq : g + g' = N • g := by
    rw [hsum]
    calc ∑ i : Fin r, (c i : ℤ) • u i
        = ∑ i : Fin r, (c i : ℤ) • g := Finset.sum_congr rfl fun i _ ↦ by rw [hu_eq i]
      _ = N • g := by rw [← Finset.sum_smul]
  have hNj₀ := congrFun hsum_eq j₀
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hg'j₀] at hNj₀
  have hN2 : N = 2 := by
    have : 2 * g j₀ = N * g j₀ := by linarith
    exact (mul_right_cancel₀ hj₀g this).symm
  have hgg' : g' = g := by
    rw [hN2] at hsum_eq
    funext j
    have := congrFun hsum_eq j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  dsimp [g'] at hgg'
  split_ifs at hgg'
  · exact Or.inl hgg'
  · exact Or.inr (neg_eq_iff_eq_neg.1 hgg')

private lemma support_eq_of_mem_graverBasis (hA : A.IsTotallyUnimodular)
    {g h : n → ℤ} (hg : g ∈ A.graverBasis) (hh : h ∈ LinearMap.ker A.mulVecLin)
    (hh0 : h ≠ 0) (hsub : Function.support h ⊆ Function.support g) :
    Function.support h = Function.support g := by
  obtain ⟨g'₀, hg'₀, hconf⟩ := exists_mem_graverBasis_conformal_of_ne_zero hh hh0
  have hsub' := support_subset_of_conformalLe hconf
  rcases eq_or_eq_neg_of_mem_graverBasis_of_support_subset hA hg hg'₀ (hsub'.trans hsub) with
    rfl | rfl
  · exact Set.Subset.antisymm hsub hsub'
  · refine Set.Subset.antisymm hsub ?_
    rw [← Function.support_neg g]
    exact hsub'

/-- For a totally unimodular integer matrix `A`, every Graver basis element is a circuit. -/
theorem IsTotallyUnimodular.graverBasis_subset_circuits (hA : A.IsTotallyUnimodular) :
    A.graverBasis ⊆ circuits A := by
  intro g hg
  have hg_mem := A.mem_graverBasis_iff.1 hg
  exact ⟨hg_mem.1, hg_mem.2.1, A.gcd_natAbs_eq_one_of_mem_graverBasis hg,
    fun _ hh hh0 hsub ↦ support_eq_of_mem_graverBasis hA hg hh hh0 hsub⟩

/-- For a totally unimodular integer matrix `A`, every circuit belongs to the Graver basis (and
therefore has entries in `{-1, 0, 1}`). -/
theorem IsTotallyUnimodular.circuits_subset_graverBasis (hA : A.IsTotallyUnimodular) :
    circuits A ⊆ A.graverBasis := by
  classical
  intro c hc
  obtain ⟨hc_ker, hc0, hgcd, hmin⟩ := mem_circuits_iff.1 hc
  -- Step 1: pick a conformal Graver summand `g` of `c`; minimality forces `supp g = supp c`.
  obtain ⟨g, hg, hconf⟩ := exists_mem_graverBasis_conformal_of_ne_zero hc_ker hc0
  have hg_supp : Function.support g = Function.support c :=
    hmin g (A.graverBasis_subset_ker hg) (A.mem_graverBasis_iff.1 hg).2.1
      (support_subset_of_conformalLe hconf)
  -- Step 2: pick `j₀ ∈ supp c` minimizing `|c j|`; subtract `|c j₀| • g` to force `c = |c j₀| • g`.
  let suppFin : Finset n := Finset.univ.filter fun j ↦ c j ≠ 0
  have hsuppFin : suppFin.Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hc0
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, by simpa using hj⟩⟩
  obtain ⟨j₀, hj₀, _⟩ := Finset.exists_min_image suppFin (fun j ↦ (c j).natAbs) hsuppFin
  have hcj₀ : c j₀ ≠ 0 := (Finset.mem_filter.1 hj₀).2
  have hgj₀ : g j₀ ≠ 0 :=
    Function.mem_support.1 (hg_supp.symm ▸ Function.mem_support.2 hcj₀)
  have hgj₀_bounds := abs_le.1 (hA.abs_le_one_of_mem_graverBasis hg j₀)
  have hgj₀_cases : g j₀ = 1 ∨ g j₀ = -1 := by omega
  have hc_eq_k : ((c j₀).natAbs : ℤ) * g j₀ = c j₀ := by
    have hmul := (hconf j₀).1
    rcases hgj₀_cases with h1 | h1 <;> (rw [h1] at hmul ⊢; omega)
  let k : ℕ := (c j₀).natAbs
  have hdiff0 : c - (k : ℤ) • g = 0 := by
    by_contra hne
    have hdiff_ker : c - (k : ℤ) • g ∈ LinearMap.ker A.mulVecLin :=
      Submodule.sub_mem _ hc_ker (Submodule.smul_mem _ _ (A.graverBasis_subset_ker hg))
    have hdiff_sub : Function.support (c - (k : ℤ) • g) ⊆ Function.support c := by
      intro j hj
      rw [Function.mem_support] at hj ⊢
      intro hcj0
      have hgj0 : g j = 0 := by
        by_contra hgj_ne
        exact (hg_supp ▸ Function.mem_support.2 hgj_ne) hcj0
      simp [hcj0, hgj0] at hj
    have heq := hmin (c - (k : ℤ) • g) hdiff_ker hne hdiff_sub
    have hj₀_not : j₀ ∉ Function.support (c - (k : ℤ) • g) := by
      rw [Function.mem_support, not_not, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hc_eq_k,
        sub_self]
    exact hj₀_not (heq ▸ Function.mem_support.2 hcj₀)
  -- Step 3: primitivity of `c` forces `k = 1`, hence `c = g ∈ A.graverBasis`.
  have hckg : c = (k : ℤ) • g := sub_eq_zero.1 hdiff0
  have hdvd : ∀ j : n, k ∣ (c j).natAbs := by
    intro j
    have hj := congrFun hckg j
    simp only [Pi.smul_apply, smul_eq_mul] at hj
    have habs_g := abs_le.1 (hA.abs_le_one_of_mem_graverBasis hg j)
    by_cases hgj0 : g j = 0
    · simp [hj, hgj0]
    · have : (g j).natAbs = 1 := by omega
      rw [hj, Int.natAbs_mul, Int.natAbs_natCast, this, mul_one]
  have hk1 : k = 1 := Nat.eq_one_of_dvd_one (hgcd ▸ Finset.dvd_gcd fun j _ ↦ hdvd j)
  have hcg : c = g := by simpa [hk1] using hckg
  exact hcg ▸ hg

/-- For a totally unimodular integer matrix `A`, `A.graverBasis = circuits A`. -/
theorem IsTotallyUnimodular.graverBasis_eq_circuits (hA : A.IsTotallyUnimodular) :
    A.graverBasis = circuits A :=
  Set.Subset.antisymm (IsTotallyUnimodular.graverBasis_subset_circuits hA)
    (IsTotallyUnimodular.circuits_subset_graverBasis hA)

/-- Symmetric form: for a totally unimodular integer matrix `A`, `circuits A = A.graverBasis`. -/
theorem IsTotallyUnimodular.circuits_eq_graverBasis (hA : A.IsTotallyUnimodular) :
    circuits A = A.graverBasis :=
  (IsTotallyUnimodular.graverBasis_eq_circuits hA).symm

/-- For a totally unimodular integer matrix `A`, every circuit has entries in `{-1, 0, 1}`. -/
theorem IsTotallyUnimodular.abs_le_one_of_mem_circuits (hA : A.IsTotallyUnimodular)
    {c : n → ℤ} (hc : c ∈ circuits A) (j : n) : |c j| ≤ 1 :=
  hA.abs_le_one_of_mem_graverBasis (IsTotallyUnimodular.circuits_subset_graverBasis hA hc) j

/-- For a totally unimodular integer matrix `A`, any nonzero kernel vector whose support lies inside
that of a circuit `c` is a nonzero integer multiple of `c`. -/
theorem IsTotallyUnimodular.exists_zsmul_eq_of_support_subset (hA : A.IsTotallyUnimodular)
    {c h : n → ℤ} (hc : c ∈ circuits A) (hh : h ∈ LinearMap.ker A.mulVecLin) (hh0 : h ≠ 0)
    (hsub : Function.support h ⊆ Function.support c) :
    ∃ k : ℤ, k ≠ 0 ∧ h = k • c := by
  have hcG : c ∈ A.graverBasis := IsTotallyUnimodular.circuits_subset_graverBasis hA hc
  obtain ⟨r, u, coeff, _, huG, hconf, _, hsum⟩ := A.exists_conformal_graver_sum hh
  have hu_pm (i : Fin r) : u i = c ∨ u i = -c :=
    eq_or_eq_neg_of_mem_graverBasis_of_support_subset hA hcG (huG i)
      ((support_subset_of_conformalLe (hconf i)).trans hsub)
  let sgn : Fin r → ℤ := fun i ↦ if u i = c then 1 else -1
  let k : ℤ := ∑ i : Fin r, (coeff i : ℤ) * sgn i
  have huk (i : Fin r) : u i = sgn i • c := by
    dsimp [sgn]
    rcases hu_pm i with h1 | h2
    · rw [ite_eq_left h1, one_smul, h1]
    · have hne : u i ≠ c := fun heq ↦
        (A.mem_graverBasis_iff.1 hcG).2.1 (by
          have : c = -c := heq.symm.trans h2
          funext j
          have := congrFun this j
          simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢
          omega)
      rw [ite_eq_right hne, neg_one_smul, h2]
  have hhk : h = k • c := by
    rw [hsum]
    calc ∑ i : Fin r, (coeff i : ℤ) • u i
        = ∑ i : Fin r, ((coeff i : ℤ) * sgn i) • c := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [huk i, smul_smul]
      _ = k • c := by rw [← Finset.sum_smul]
  have hk0 : k ≠ 0 := by
    intro hk0
    rw [hk0, zero_smul] at hhk
    exact hh0 hhk
  exact ⟨k, hk0, hhk⟩

end TotallyUnimodularCircuits

end Circuits

/-! ### 3. Circuits as a minimal universal Gröbner basis for totally unimodular matrices -/

section UniversalBasis

universe u

variable {m : Type*} {n : Type u} {K : Type*} [Fintype n] [Field K] {A : Matrix m n ℤ}

private lemma posExponent_le_of_conformalLe {g : n → ℤ} {u v : n →₀ ℕ}
    (habs : ∀ j, |g j| ≤ 1) (hconf : ConformalLe g fun j ↦ (u j : ℤ) - (v j : ℤ)) :
    posExponent g ≤ u := by
  intro j
  rw [posExponent_apply]
  have h1 := (hconf j).1
  have h2 := (hconf j).2
  have hg := abs_le.1 (habs j)
  by_cases hgp : 0 < g j
  · have hdiff : 0 ≤ (u j : ℤ) - (v j : ℤ) := by nlinarith
    rw [abs_of_pos hgp, abs_of_nonneg hdiff] at h2
    omega
  · omega

private lemma negExponent_le_of_conformalLe {g : n → ℤ} {u v : n →₀ ℕ}
    (habs : ∀ j, |g j| ≤ 1) (hconf : ConformalLe g fun j ↦ (u j : ℤ) - (v j : ℤ)) :
    negExponent g ≤ v := by
  intro j
  rw [negExponent_apply]
  have h1 := (hconf j).1
  have h2 := (hconf j).2
  have hg := abs_le.1 (habs j)
  by_cases hgn : g j < 0
  · have hdiff : (u j : ℤ) - (v j : ℤ) ≤ 0 := by nlinarith
    rw [abs_of_neg hgn, abs_of_nonpos hdiff] at h2
    omega
  · omega

private lemma exists_mem_graverBasis_lt_of_lt (hA : A.IsTotallyUnimodular)
    (ord : MonomialOrder n) {u v : n →₀ ℕ}
    (hker : (fun j ↦ (u j : ℤ) - (v j : ℤ)) ∈ LinearMap.ker A.mulVecLin) (hvu : v ≺[ord] u) :
    ∃ g ∈ A.graverBasis,
      negExponent g ≺[ord] posExponent g ∧ posExponent g ≤ u ∧ negExponent g ≤ v := by
  obtain ⟨r, g, coeff, _, hgG, hconf, _, hsum⟩ := A.exists_conformal_graver_sum hker
  have hex : ∃ i : Fin r, negExponent (g i) ≺[ord] posExponent (g i) := by
    by_contra hnot
    push Not at hnot
    have heq_nat :
        u + ∑ i : Fin r, coeff i • negExponent (g i) =
          v + ∑ i : Fin r, coeff i • posExponent (g i) := by
      ext j
      have hj := congrFun hsum j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
      have heval (F : Fin r → (n →₀ ℕ)) :
          (∑ i : Fin r, coeff i • F i) j = ∑ i : Fin r, coeff i * F i j := by
        rw [← Finsupp.applyAddHom_apply, map_sum]
        simp [Finsupp.smul_apply, smul_eq_mul]
      rw [Finsupp.add_apply, Finsupp.add_apply, heval, heval]
      have heq_i : ∀ i : Fin r, (g i j : ℤ) = (posExponent (g i) j : ℤ) -
          (negExponent (g i) j : ℤ) := fun i ↦ (intCast_posExponent_sub_negExponent (g i) j).symm
      have hcast :
          (u j : ℤ) + ∑ i : Fin r, (coeff i : ℤ) * (negExponent (g i) j : ℤ) =
            (v j : ℤ) + ∑ i : Fin r, (coeff i : ℤ) * (posExponent (g i) j : ℤ) := by
        have hs : ∑ i : Fin r, (coeff i : ℤ) * (g i j) =
            ∑ i : Fin r, (coeff i : ℤ) *
              ((posExponent (g i) j : ℤ) - (negExponent (g i) j : ℤ)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [heq_i i]
        simp only [mul_sub, Finset.sum_sub_distrib] at hs
        linarith
      exact_mod_cast hcast
    have hlt_syn :
        ord.toSyn (v + ∑ i : Fin r, coeff i • posExponent (g i)) <
          ord.toSyn (u + ∑ i : Fin r, coeff i • negExponent (g i)) := by
      rw [map_add, map_add, map_sum, map_sum]
      refine add_lt_add_of_lt_of_le hvu (Finset.sum_le_sum fun i _ ↦ ?_)
      simp only [map_nsmul]
      exact nsmul_le_nsmul_right (hnot i) (coeff i)
    exact hlt_syn.ne (congrArg ord.toSyn heq_nat).symm
  obtain ⟨i₀, hi₀⟩ := hex
  have habs := hA.abs_le_one_of_mem_graverBasis (hgG i₀)
  exact ⟨g i₀, hgG i₀, hi₀, posExponent_le_of_conformalLe habs (hconf i₀),
    negExponent_le_of_conformalLe habs (hconf i₀)⟩

private lemma degree_binomialOfVec_of_lt (ord : MonomialOrder n) {v : n → ℤ}
    (hlt : negExponent v ≺[ord] posExponent v) :
    ord.degree (binomialOfVec K v) = posExponent v ∧ binomialOfVec K v ≠ 0 := by
  classical
  have hne : posExponent v ≠ negExponent v := fun h ↦ (lt_irrefl (ord.toSyn (posExponent v)))
    (h ▸ hlt)
  have hsupp : posExponent v ∈ (binomialOfVec K v).support := by
    rw [mem_support_iff, binomialOfVec_def, coeff_sub, coeff_monomial, coeff_monomial,
      ite_eq_left rfl, ite_eq_right hne.symm, sub_zero]
    exact one_ne_zero
  have hne0 : binomialOfVec K v ≠ 0 := fun h0 ↦ by simp [h0] at hsupp
  refine ⟨ord.toSyn.injective (le_antisymm (ord.degree_le_iff.2 fun c hc ↦ ?_)
    (ord.le_degree hsupp)), hne0⟩
  rw [binomialOfVec_def] at hc
  rcases Finset.mem_union.1 (support_sub n _ _ hc) with hc' | hc'
  · rw [Finset.mem_singleton.1 (support_monomial_subset hc')]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hc')]
    exact hlt.le

private lemma isReducedGroebnerBasis_pureBinomialIdeal_of_toric
    (ord : MonomialOrder n) {G : Set (MvPolynomial n K)}
    (hG : ord.IsReducedGroebnerBasis G (toricIdeal A K)) :
    ord.IsReducedGroebnerBasis G
      (MvPolynomial.pureBinomialIdeal K
        {q : (n →₀ ℕ) × (n →₀ ℕ) |
          A *ᵥ (fun j ↦ (q.1 j : ℤ)) = A *ᵥ (fun j ↦ (q.2 j : ℤ))}) := by
  rwa [← toricIdeal_eq_pureBinomialIdeal]

/-- **Universal Gröbner basis of a totally unimodular matrix.** When `A.IsTotallyUnimodular`, the
circuit binomials `{binomialOfVec K c | c ∈ circuits A}` form a universal Gröbner basis of
`toricIdeal A K`. -/
theorem IsTotallyUnimodular.isUniversalGroebnerBasis_circuitBinomials
    (hA : A.IsTotallyUnimodular) :
    MonomialOrder.IsUniversalGroebnerBasis
      (binomialOfVec K '' circuits A) (toricIdeal A K) := by
  rw [MonomialOrder.isUniversalGroebnerBasis_iff]
  intro ord
  refine (ord.isGroebnerBasis_iff_forall_exists_degree_le_degree
    fun _ _ h0 ↦ ord.isUnit_leadingCoeff.2 h0).2 ⟨?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact binomialOfVec_mem_toricIdeal_iff.2 hc.1
  · intro p hp hp0
    let u := ord.degree p
    let P : Set ((n →₀ ℕ) × (n →₀ ℕ)) :=
      {q | A *ᵥ (fun j ↦ (q.1 j : ℤ)) = A *ᵥ (fun j ↦ (q.2 j : ℤ))}
    have hp_pure : p ∈ MvPolynomial.pureBinomialIdeal K P := by
      rwa [← toricIdeal_eq_pureBinomialIdeal]
    have hu_not_std : u ∉ ord.standardMonomials (MvPolynomial.pureBinomialIdeal K P) :=
      fun hstd ↦ MonomialOrder.mem_standardMonomials_iff.1 hstd p hp_pure hp0 le_rfl
    rw [MonomialOrder.mem_standardMonomials_pureBinomialIdeal_iff] at hu_not_std
    push Not at hu_not_std
    obtain ⟨v, huv, hvu⟩ := hu_not_std
    have hmem_toric : monomial u (1 : K) - monomial v 1 ∈ toricIdeal A K := by
      rw [toricIdeal_eq_pureBinomialIdeal]
      exact huv.monomial_sub_monomial_mem
    have hker := monomial_sub_monomial_mem_toricIdeal_iff.1 hmem_toric
    obtain ⟨g, hgG, hlt, hle, _⟩ := exists_mem_graverBasis_lt_of_lt hA ord hker hvu
    obtain ⟨hdeg, hg0⟩ := degree_binomialOfVec_of_lt (K := K) ord hlt
    exact ⟨binomialOfVec K g,
      ⟨g, IsTotallyUnimodular.graverBasis_subset_circuits hA hgG, rfl⟩, hg0, hdeg.symm ▸ hle⟩

/-- **Reduced Gröbner bases of a totally unimodular toric ideal consist of circuit binomials.**
For any totally unimodular matrix `A` and any monomial order `ord`, every member of the reduced
monic Gröbner basis of `toricIdeal A K` is `binomialOfVec K c` for some circuit `c ∈ circuits A`. -/
theorem IsTotallyUnimodular.isReducedGroebnerBasis_subset_circuitBinomials
    (hA : A.IsTotallyUnimodular) (ord : MonomialOrder n) {G : Set (MvPolynomial n K)}
    (hG : ord.IsReducedGroebnerBasis G (toricIdeal A K)) :
    G ⊆ binomialOfVec K '' circuits A := by
  intro g hg
  have hG_pure := isReducedGroebnerBasis_pureBinomialIdeal_of_toric ord hG
  obtain ⟨b, hg_eq, hba, heq, hb_std⟩ :=
    hG_pure.exists_eq_monomial_sub_monomial_of_pureBinomialIdeal hg
  set a := ord.degree g
  have hmem_toric : monomial a (1 : K) - monomial b 1 ∈ toricIdeal A K := by
    rw [toricIdeal_eq_pureBinomialIdeal]
    exact heq.monomial_sub_monomial_mem
  have hker := monomial_sub_monomial_mem_toricIdeal_iff.1 hmem_toric
  obtain ⟨c, hcG, hlt, hca, hcb⟩ := exists_mem_graverBasis_lt_of_lt hA ord hker hba
  have hc_circ : c ∈ circuits A := IsTotallyUnimodular.graverBasis_subset_circuits hA hcG
  obtain ⟨hdeg_c, hc0⟩ := degree_binomialOfVec_of_lt (K := K) ord hlt
  have hc_mem_I : binomialOfVec K c ∈ toricIdeal A K :=
    binomialOfVec_mem_toricIdeal_iff.2 hc_circ.1
  obtain ⟨h, hhG, hh0, hhd⟩ := hG.isGroebnerBasis.exists_degree_le_degree hc_mem_I hc0
  rw [hdeg_c] at hhd
  have hhg : h = g := by
    by_contra hne
    exact hG.not_degree_le g hg a (ord.degree_mem_support (hG.ne_zero g hg)) h hhG hne
      (hhd.trans hca)
  subst hhg
  have ha_eq : a = posExponent c :=
    ord.toSyn.injective (le_antisymm (ord.toSyn_monotone hhd) (ord.toSyn_monotone hca))
  have hbc : b ≼[ord] negExponent c := by
    rw [MonomialOrder.mem_standardMonomials_pureBinomialIdeal_iff] at hb_std
    refine hb_std (negExponent c) (heq.symm.trans ?_)
    rw [ha_eq, ← MvPolynomial.monomial_sub_monomial_mem_pureBinomialIdeal_iff (R := K),
      ← toricIdeal_eq_pureBinomialIdeal, ← binomialOfVec_def]
    exact hc_mem_I
  have hb_eq : b = negExponent c :=
    ord.toSyn.injective (le_antisymm hbc (ord.toSyn_monotone hcb))
  refine ⟨c, hc_circ, ?_⟩
  rw [binomialOfVec_def, ← ha_eq, ← hb_eq, ← hg_eq]

omit [Fintype n] in
private lemma weightRefinement_lt_of_weight_lt (w : n → ℕ) (base : MonomialOrder.{u, u} n)
    {a b : n →₀ ℕ} (h : Finsupp.weight w a < Finsupp.weight w b) :
    a ≺[base.weightRefinement w] b :=
  (base.weightRefinement_lt_iff w).2 (Or.inl h)

private noncomputable def circuitWeight (c : n → ℤ) (j : n) : ℕ :=
  let N := Fintype.card n
  if 0 < c j then N + 1 else if c j < 0 then 1 else (N + 1) * N + 1

private lemma circuit_weight_bounds (hA : A.IsTotallyUnimodular) {c : n → ℤ} (hc : c ∈ circuits A)
    (hpos : posExponent c ≠ 0) :
    let N := Fintype.card n
    N + 1 ≤ Finsupp.weight (circuitWeight c) (posExponent c) ∧
      Finsupp.weight (circuitWeight c) (posExponent c) ≤ (N + 1) * N ∧
      Finsupp.weight (circuitWeight c) (negExponent c) ≤ N := by
  classical
  intro N
  have habs := IsTotallyUnimodular.abs_le_one_of_mem_circuits hA hc
  obtain ⟨j₀, hj₀⟩ := Finsupp.ne_iff.1 hpos
  rw [Finsupp.coe_zero, Pi.zero_apply, posExponent_apply] at hj₀
  have hcj₀ : 0 < c j₀ := by omega
  have hw_pos : N + 1 ≤ Finsupp.weight (circuitWeight c) (posExponent c) := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    refine le_trans ?_ (Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ j₀))
    have hc_le := abs_le.1 (habs j₀)
    have hc1 : posExponent c j₀ = 1 := by rw [posExponent_apply]; omega
    simp [circuitWeight, N, hcj₀, hc1]
  have hw_pos_le : Finsupp.weight (circuitWeight c) (posExponent c) ≤ (N + 1) * N := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    calc ∑ j : n, posExponent c j • circuitWeight c j
        ≤ ∑ _j : n, (N + 1) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [posExponent_apply]
          have hc_le := abs_le.1 (habs j)
          by_cases hj : 0 < c j
          · have h1 : (c j).toNat = 1 := by omega
            simp [circuitWeight, N, hj, h1]
          · have h0 : (c j).toNat = 0 := by omega
            simp [h0]
      _ = N * (N + 1) := by simp [N]
      _ = (N + 1) * N := mul_comm _ _
  have hw_neg : Finsupp.weight (circuitWeight c) (negExponent c) ≤ N := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    calc ∑ j : n, negExponent c j • circuitWeight c j
        ≤ ∑ _j : n, 1 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [negExponent_apply]
          have hc_le := abs_le.1 (habs j)
          by_cases hj : c j < 0
          · have h1 : (-c j).toNat = 1 := by omega
            have hnot : ¬ 0 < c j := by omega
            simp [circuitWeight, hj, hnot, h1]
          · have h0 : (-c j).toNat = 0 := by omega
            simp [h0]
      _ = N := by simp [N]
  exact ⟨hw_pos, hw_pos_le, hw_neg⟩

private lemma orient_reducedGroebner_circuit_binomial (ord : MonomialOrder.{u, u} n)
    {g : MvPolynomial n K} (hg0 : g ≠ 0) {b : n →₀ ℕ}
    (hbin_eq : g = monomial (ord.degree g) (1 : K) - monomial b 1)
    (hba : b ≺[ord] ord.degree g)
    {c'₀ : n → ℤ} (hc'₀_circ : c'₀ ∈ circuits A) (hg_eq : binomialOfVec K c'₀ = g) :
    ∃ c' ∈ circuits A, g = binomialOfVec K c' ∧ negExponent c' ≺[ord] posExponent c' := by
  classical
  by_cases hlt' : negExponent c'₀ ≺[ord] posExponent c'₀
  · exact ⟨c'₀, hc'₀_circ, hg_eq.symm, hlt'⟩
  · have hle' : posExponent c'₀ ≼[ord] negExponent c'₀ := le_of_not_gt hlt'
    have hne' : posExponent c'₀ ≠ negExponent c'₀ := by
      intro heq
      have : binomialOfVec K c'₀ = 0 := by rw [binomialOfVec_def, heq, sub_self]
      exact hg0 (hg_eq ▸ this)
    have hlt_neg : posExponent c'₀ ≺[ord] negExponent c'₀ := lt_of_le_of_ne hle' fun heq ↦
      hne' (ord.toSyn.injective heq)
    have hdeg_neg : ord.degree g = negExponent c'₀ := by
      have hg_neg : -g = binomialOfVec K (-c'₀) := by rw [← hg_eq, binomialOfVec_neg]
      have hlt_rev : negExponent (-c'₀) ≺[ord] posExponent (-c'₀) := by
        simpa [posExponent_neg, negExponent_neg] using hlt_neg
      have h1 := (degree_binomialOfVec_of_lt (K := K) ord hlt_rev).1
      rw [← hg_neg, ord.degree_neg] at h1
      simpa [posExponent_neg] using h1
    have hcoeff_neg : (-1 : K) = 1 := by
      have h1 := congrArg (fun p : MvPolynomial n K ↦ p.coeff (negExponent c'₀))
        (hg_eq.trans hbin_eq)
      have hne_b : negExponent c'₀ ≠ b := fun heq ↦ lt_irrefl _ (hdeg_neg ▸ heq ▸ hba)
      rw [binomialOfVec_def, coeff_sub, coeff_monomial, coeff_monomial,
        ite_eq_right hne', ite_eq_left rfl, zero_sub] at h1
      rw [hdeg_neg, coeff_sub, coeff_monomial, coeff_monomial,
        ite_eq_left rfl, ite_eq_right hne_b.symm, sub_zero] at h1
      exact h1
    have hg_flip : g = binomialOfVec K (-c'₀) := by
      rw [binomialOfVec_neg, hg_eq]
      calc g = (1 : K) • g := (one_smul K g).symm
        _ = (-1 : K) • g := by rw [hcoeff_neg]
        _ = -g := neg_one_smul K g
    exact ⟨-c'₀, neg_mem_circuits_iff.2 hc'₀_circ, hg_flip,
      by simpa [posExponent_neg, negExponent_neg] using hlt_neg⟩

private lemma exists_monomialOrder_lt_binomialOfVec_mem_reducedGroebnerBasis
    (hA : A.IsTotallyUnimodular) {c : n → ℤ} (hc : c ∈ circuits A) (hpos : posExponent c ≠ 0) :
    ∃ ord : MonomialOrder.{u, u} n,
      negExponent c ≺[ord] posExponent c ∧
      ∀ (G : Set (MvPolynomial n K)),
        ord.IsReducedGroebnerBasis G (toricIdeal A K) → binomialOfVec K c ∈ G := by
  classical
  -- Step 1: build the weighted refinement order favoring `posExponent c` over `negExponent c`.
  let ⟨base⟩ := (inferInstance : Nonempty (MonomialOrder.{u, u} n))
  let N : ℕ := Fintype.card n
  let ord : MonomialOrder.{u, u} n := base.weightRefinement (circuitWeight c)
  obtain ⟨hw_pos, hw_pos_le, hw_neg⟩ := circuit_weight_bounds hA hc hpos
  have hlt_c : negExponent c ≺[ord] posExponent c :=
    weightRefinement_lt_of_weight_lt (circuitWeight c) base (by omega)
  obtain ⟨hdeg_c, hc0⟩ := degree_binomialOfVec_of_lt (K := K) ord hlt_c
  -- Step 2: take a reduced Gröbner basis element `g` whose degree divides `posExponent c`.
  refine ⟨ord, hlt_c, fun G hG ↦ ?_⟩
  have hc_mem_I : binomialOfVec K c ∈ toricIdeal A K :=
    binomialOfVec_mem_toricIdeal_iff.2 hc.1
  obtain ⟨g, hgG, hg0, hgd⟩ := hG.isGroebnerBasis.exists_degree_le_degree hc_mem_I hc0
  rw [hdeg_c] at hgd
  obtain ⟨c'₀, hc'₀_circ, hg_eq⟩ :=
    IsTotallyUnimodular.isReducedGroebnerBasis_subset_circuitBinomials hA ord hG hgG
  have hG_pure := isReducedGroebnerBasis_pureBinomialIdeal_of_toric ord hG
  obtain ⟨b, hbin_eq, hba, _, _⟩ :=
    hG_pure.exists_eq_monomial_sub_monomial_of_pureBinomialIdeal hgG
  -- Step 3: orient the circuit `c'` representing `g` so `ord.degree g = posExponent c'`.
  obtain ⟨c', hc'_circ, hg_eq', hlt_c'⟩ :=
    orient_reducedGroebner_circuit_binomial ord hg0 hbin_eq hba hc'₀_circ hg_eq
  obtain ⟨hdeg_c', _⟩ := degree_binomialOfVec_of_lt (K := K) ord hlt_c'
  have hdeg_g : ord.degree g = posExponent c' := by rw [hg_eq', hdeg_c']
  rw [hdeg_g] at hgd
  have hb_eq_neg : b = negExponent c' := by
    have hsup_b : b ∈ g.support := by
      rw [hbin_eq, mem_support_iff, coeff_sub, coeff_monomial, coeff_monomial]
      have hne : ord.degree g ≠ b := fun h ↦ lt_irrefl _ (h ▸ hba)
      rw [ite_eq_right hne, ite_eq_left rfl, zero_sub]
      exact neg_ne_zero.mpr one_ne_zero
    rw [hg_eq', binomialOfVec_def] at hsup_b
    rcases Finset.mem_union.1 (support_sub n _ _ hsup_b) with h1 | h2
    · exact absurd (congrArg ord.toSyn
        (hdeg_g ▸ Finset.mem_singleton.1 (support_monomial_subset h1))) (ne_of_lt hba)
    · exact Finset.mem_singleton.1 (support_monomial_subset h2)
  -- Step 4: weight bounds force `supp c' ⊆ supp c`, hence `c' = c` and `binomialOfVec K c ∈ G`.
  have hu_le : posExponent c' ≤ posExponent c := hgd
  have hw_b_le : Finsupp.weight (circuitWeight c) b ≤ (N + 1) * N := by
    have hwb :
        Finsupp.weight (circuitWeight c) b ≤ Finsupp.weight (circuitWeight c) (ord.degree g) := by
      by_contra hgt
      push Not at hgt
      exact not_lt_of_gt hba (weightRefinement_lt_of_weight_lt (circuitWeight c) base hgt)
    have hwu :
        Finsupp.weight (circuitWeight c) (ord.degree g) ≤
          Finsupp.weight (circuitWeight c) (posExponent c) := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
        Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
      exact Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (hdeg_g ▸ hu_le j)
    exact hwb.trans (hwu.trans hw_pos_le)
  have hsupp_sub : Function.support c' ⊆ Function.support c := by
    intro j hj
    have hc'j : c' j ≠ 0 := Function.mem_support.1 hj
    by_contra hcj_not
    have hcj0 : c j = 0 := Function.notMem_support.1 hcj_not
    have hnot_pos : ¬ 0 < c j := by omega
    have hnot_neg : ¬ c j < 0 := by omega
    have hwj : circuitWeight c j = (N + 1) * N + 1 := by
      simp [circuitWeight, N, hnot_pos, hnot_neg]
    have hpos_j0 : posExponent c j = 0 := by simp [posExponent_apply, hcj0]
    have huj0 : posExponent c' j = 0 := Nat.eq_zero_of_le_zero (hpos_j0 ▸ hu_le j)
    have hbj_pos : 0 < b j := by
      rw [hb_eq_neg, negExponent_apply]
      rw [posExponent_apply] at huj0
      omega
    have hbig : (N + 1) * N + 1 ≤ Finsupp.weight (circuitWeight c) b := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
      calc (N + 1) * N + 1 = 1 * circuitWeight c j := by rw [hwj, one_mul]
        _ ≤ b j • circuitWeight c j := Nat.mul_le_mul_right _ hbj_pos
        _ ≤ ∑ i : n, b i • circuitWeight c i :=
            Finset.single_le_sum (fun (i : n) _ ↦ Nat.zero_le (b i • circuitWeight c i))
              (Finset.mem_univ j)
    omega
  have hc'G : c' ∈ A.graverBasis := IsTotallyUnimodular.circuits_subset_graverBasis hA hc'_circ
  have hcG : c ∈ A.graverBasis := IsTotallyUnimodular.circuits_subset_graverBasis hA hc
  rcases eq_or_eq_neg_of_mem_graverBasis_of_support_subset hA hcG hc'G hsupp_sub with rfl | rfl
  · exact hg_eq' ▸ hgG
  · exfalso
    have hlt_neg : posExponent c ≺[ord] negExponent c := by
      simpa [posExponent_neg, negExponent_neg] using hlt_c'
    exact lt_irrefl _ (hlt_c.trans hlt_neg)

/-- **Minimality of circuit binomials.** For any totally unimodular matrix `A` and any circuit
`c ∈ circuits A` having at least one positive entry (`posExponent c ≠ 0`), there exists a monomial
order on `n` for which `binomialOfVec K c` belongs to the reduced monic Gröbner basis of
`toricIdeal A K`. -/
theorem IsTotallyUnimodular.exists_monomialOrder_binomialOfVec_mem_reducedGroebnerBasis
    (hA : A.IsTotallyUnimodular) {c : n → ℤ} (hc : c ∈ circuits A) (hpos : posExponent c ≠ 0) :
    ∃ ord : MonomialOrder.{u, u} n, ∀ (G : Set (MvPolynomial n K)),
      ord.IsReducedGroebnerBasis G (toricIdeal A K) → binomialOfVec K c ∈ G :=
  let ⟨ord, _, hmem⟩ :=
    exists_monomialOrder_lt_binomialOfVec_mem_reducedGroebnerBasis (K := K) hA hc hpos
  ⟨ord, hmem⟩

/-- Every universal Gröbner basis `U` of `toricIdeal A K` (for `A` totally unimodular) must
realize the positive leading exponent `posExponent c` of every circuit `c ∈ circuits A` with
`posExponent c ≠ 0` under some monomial order. -/
theorem IsTotallyUnimodular.exists_degree_eq_of_isUniversalGroebnerBasis
    (hA : A.IsTotallyUnimodular) {U : Set (MvPolynomial n K)}
    (hU : MonomialOrder.IsUniversalGroebnerBasis U (toricIdeal A K))
    {c : n → ℤ} (hc : c ∈ circuits A) (hpos : posExponent c ≠ 0) :
    ∃ (ord : MonomialOrder.{u, u} n) (g : MvPolynomial n K),
      g ∈ U ∧ g ≠ 0 ∧ ord.degree g = posExponent c := by
  obtain ⟨ord, hlt, hmem⟩ :=
    exists_monomialOrder_lt_binomialOfVec_mem_reducedGroebnerBasis (K := K) hA hc hpos
  obtain ⟨G, hG⟩ := ord.exists_isReducedGroebnerBasis (toricIdeal A K)
  have hbc : binomialOfVec K c ∈ G := hmem G hG
  obtain ⟨g, hgU, hg0, hdeg⟩ := hG.exists_degree_eq (hU.isGroebnerBasis ord) hbc
  exact ⟨ord, g, hgU, hg0, hdeg.trans (degree_binomialOfVec_of_lt (K := K) ord hlt).1⟩

end UniversalBasis

/-! ### 4. Concrete nontrivial separation witness -/

section Witness

/-- Concrete nontrivial separation witness: a `1 × 3` totally unimodular matrix over `ℤ` whose
circuits coincide with its Graver basis and generate a universal Gröbner basis of its toric ideal
over `ℚ`, contrasted with a non-totally-unimodular `1 × 2` matrix admitting a Graver element with
coordinate outside `{-1, 0, 1}`. -/
theorem exists_nontrivial_circuit_universalGroebner_separation :
    ∃ (A : Matrix (Fin 1) (Fin 3) ℤ) (B : Matrix (Fin 1) (Fin 2) ℤ) (g : Fin 2 → ℤ),
      A.IsTotallyUnimodular ∧ circuits A = A.graverBasis ∧
      MonomialOrder.IsUniversalGroebnerBasis
        (binomialOfVec ℚ '' circuits A) (toricIdeal A ℚ) ∧
      ¬ B.IsTotallyUnimodular ∧ g ∈ B.graverBasis ∧ ¬ ∀ j : Fin 2, |g j| ≤ 1 := by
  let A : Matrix (Fin 1) (Fin 3) ℤ := _root_.Matrix.of fun (_ : Fin 1) (j : Fin 3) ↦
    ![1, -1, 1] j
  let B : Matrix (Fin 1) (Fin 2) ℤ := _root_.Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦
    if j = 0 then (2 : ℤ) else -1
  have hA : A.IsTotallyUnimodular := by
    intro k f g hf _
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨1, by simp⟩
    · have hk1 : k = 1 := by
        by_contra hne
        have hgt : 1 < k := lt_of_le_of_ne hk (Ne.symm hne)
        have heq : f ⟨0, hk⟩ = f ⟨1, hgt⟩ := Subsingleton.elim _ _
        exact Fin.ne_of_lt (by simp : (⟨0, hk⟩ : Fin k) < ⟨1, hgt⟩) (hf heq)
      subst hk1
      rw [_root_.Matrix.det_fin_one]
      have hdet : A (f 0) (g 0) ∈ Set.range SignType.cast := by
        have hf0 : f 0 = 0 := Subsingleton.elim _ _
        rw [hf0]
        generalize g 0 = j
        fin_cases j
        · exact ⟨1, rfl⟩
        · exact ⟨-1, rfl⟩
        · exact ⟨1, rfl⟩
      exact hdet
  exact ⟨A, B, ![1, 2], hA, IsTotallyUnimodular.circuits_eq_graverBasis hA,
    IsTotallyUnimodular.isUniversalGroebnerBasis_circuitBinomials hA,
    _root_.Matrix.not_isTotallyUnimodular_two_neg_one_fin_two,
    _root_.Matrix.mem_graverBasis_two_neg_one_fin_two,
    fun h ↦ by have := h 1; simp at this⟩

end Witness

end Matrix

end PaperLib
