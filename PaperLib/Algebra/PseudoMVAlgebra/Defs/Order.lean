module

public import PaperLib.Algebra.PseudoMVAlgebra.Defs.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.Order.Hom.Basic

/-!
# Order, Residuation, Lattice Structure, and Riesz Decomposition on Pseudo MV-Algebras

This module develops the natural partial order, residuation adjunctions, negation order duality,
bounded distributive lattice identities, implication prelinearity, Riesz decomposition,
interval-bridge associativity, multiplicative power laws, orthogonality, and degeneracy criteria
on Georgescu–Iorgulescu pseudo MV-algebras (`PseudoMVAlgebra`).

## Main declarations

- `PseudoMVAlgebra.le_tfae`, `PseudoMVAlgebra.le_iff_pImpL_eq_one`,
  `PseudoMVAlgebra.le_iff_add_pNegR_eq_one`, `PseudoMVAlgebra.le_iff_pMul_pNegL_eq_zero`,
  `PseudoMVAlgebra.le_iff_pNegR_pMul_eq_zero`, `PseudoMVAlgebra.le_iff_exists_add_right`,
  `PseudoMVAlgebra.le_iff_exists_add_left`: the 7-way `List.TFAE` equivalence characterizing the
  natural order $x \le y$ via left/right implications, truncated subtractions, and additive
  complements.
- `PseudoMVAlgebra.pNegOrderIso`, `PseudoMVAlgebra.pMul_le_iff_le_pImpL`,
  `PseudoMVAlgebra.pMul_le_iff_le_pImpR`: bundled order-reversing isomorphism
  $M \simeq_o M^{\mathrm{op}}$ and left/right residuation adjunctions between `pMul` and
  `pImpL`/`pImpR`.
- `PseudoMVAlgebra.sup_eq_add_pMul_pNegR`, `PseudoMVAlgebra.sup_eq_pMul_pNegL_add`,
  `PseudoMVAlgebra.inf_eq_pMul_pNegL_add`, `PseudoMVAlgebra.inf_eq_add_pNegR_pMul`,
  `PseudoMVAlgebra.pImpL_sup_pImpL`, `PseudoMVAlgebra.pImpR_sup_pImpR`: lattice join/meet
  formulas, distributivity of `⊕` and `⊙` over `⊔` and `⊓`, De Morgan lattice laws, and
  implication prelinearity.
- `PseudoMVAlgebra.exists_add_of_le_add`, `PseudoMVAlgebra.pMul_add_pNegR_eq_pMul_pNegL_add`,
  `PseudoMVAlgebra.pPow_add`, `PseudoMVAlgebra.pPow_mul`, `PseudoMVAlgebra.pNegL_nsmul`,
  `PseudoMVAlgebra.pNegR_nsmul`, `PseudoMVAlgebra.subsingleton_iff_one_eq_zero`,
  `PseudoMVAlgebra.nontrivial_iff_one_ne_zero`: Riesz decomposition for $x \le a \oplus b$, the
  interval-bridge identity $(x \oplus a^\sim) \odot y = x \odot (a^- \oplus y)$ for $x, y \le a$,
  power/scalar-multiple laws, orthogonality commutativity, and nontriviality criteria.
-/

@[expose] public section

section OrderResiduationAndLattice

variable {M : Type*} [PseudoMVAlgebra M]

namespace PseudoMVAlgebra

/-- First Łukasiewicz join symmetry in terms of `pMul`:
$x \oplus (x^\sim \odot y) = y \oplus (y^\sim \odot x)$. -/
theorem add_pMul_pNegR_comm (x y : M) :
    x + pMul (pNegR x) y = y + pMul (pNegR y) x :=
  PseudoMVAlgebra.lukasiewicz_sup_comm x y

/-- Łukasiewicz join bridge in terms of `pMul`:
$x \oplus (x^\sim \odot y) = (x \odot y^-) \oplus y$. -/
theorem add_pMul_pNegR_eq_pMul_pNegL_add (x y : M) :
    x + pMul (pNegR x) y = pMul x (pNegL y) + y :=
  PseudoMVAlgebra.lukasiewicz_sup_bridge x y

/-- Right Łukasiewicz join symmetry in terms of `pMul`:
$(x \odot y^-) \oplus y = (y \odot x^-) \oplus x$. -/
theorem pMul_pNegL_add_comm (x y : M) :
    pMul x (pNegL y) + y = pMul y (pNegL x) + x :=
  (add_pMul_pNegR_eq_pMul_pNegL_add x y).symm.trans
    ((add_pMul_pNegR_comm x y).trans (add_pMul_pNegR_eq_pMul_pNegL_add y x))

/-- Łukasiewicz meet symmetry in terms of `pMul`:
$x \odot (x^- \oplus y) = (x \oplus y^\sim) \odot y$. -/
theorem pMul_pNegL_add_eq_add_pNegR_pMul (x y : M) :
    pMul x (pNegL x + y) = pMul (x + pNegR y) y :=
  PseudoMVAlgebra.lukasiewicz_inf x y

/-- Natural order characterization via left implication: `x ≤ y ↔ pImpL x y = 1`. -/
theorem le_iff_pImpL_eq_one (x y : M) : x ≤ y ↔ pImpL x y = 1 :=
  PseudoMVAlgebra.le_iff_pNegL_add_eq_one x y

/-- Natural order characterization via right truncated subtraction: `x ≤ y ↔ y^~ ⊙ x = 0`. -/
theorem le_iff_pNegR_pMul_eq_zero (x y : M) : x ≤ y ↔ pMul (pNegR y) x = 0 := by
  rw [PseudoMVAlgebra.le_iff_pNegL_add_eq_one, ← pNegR_eq_zero_iff, pMul_def, pNegL_pNegR_eq]

/-- If `x ≤ y`, then `x + (x^~ ⊙ y) = y`. -/
theorem add_pMul_pNegR_of_le {x y : M} (h : x ≤ y) : x + pMul (pNegR x) y = y := by
  rw [add_pMul_pNegR_comm, (le_iff_pNegR_pMul_eq_zero x y).mp h, add_zero]

/-- Natural order characterization via right additive complement: `x ≤ y ↔ ∃ w, x + w = y`. -/
theorem le_iff_exists_add_right (x y : M) : x ≤ y ↔ ∃ w : M, x + w = y := by
  refine ⟨fun h ↦ ⟨pMul (pNegR x) y, add_pMul_pNegR_of_le h⟩, ?_⟩
  rintro ⟨w, rfl⟩
  rw [PseudoMVAlgebra.le_iff_pNegL_add_eq_one, ← add_assoc, pNegL_add_self, one_add_eq_one]

/-- Natural order characterization via right implication: `x ≤ y ↔ y + pNegR x = 1`. -/
theorem le_iff_add_pNegR_eq_one (x y : M) : x ≤ y ↔ y + pNegR x = 1 := by
  constructor <;> intro h
  · have hy : y = pMul y (pNegL x) + x :=
      (add_pMul_pNegR_of_le h).symm.trans
        ((add_pMul_pNegR_comm x y).trans (add_pMul_pNegR_eq_pMul_pNegL_add y x))
    rw [hy, add_assoc, add_pNegR_self, add_one_eq_one]
  · have hm : pMul x (pNegL y) = 0 := by
      rw [pMul_eq_pNegL_add_pNegR, pNegR_pNegL_eq, h, pNegL_one_eq_zero]
    have hl := pMul_pNegL_add_comm x y
    rw [hm, zero_add] at hl
    exact (le_iff_exists_add_right x y).mpr ⟨pMul (pNegR x) y,
      ((add_pMul_pNegR_comm x y).trans (add_pMul_pNegR_eq_pMul_pNegL_add y x)).trans hl.symm⟩

/-- Equivalently, `x ≤ y ↔ pImpR x y = 1`. -/
theorem le_iff_pImpR_eq_one (x y : M) : x ≤ y ↔ pImpR x y = 1 := le_iff_add_pNegR_eq_one x y

/-- Natural order characterization via left truncated subtraction: `x ≤ y ↔ x ⊙ y^- = 0`. -/
theorem le_iff_pMul_pNegL_eq_zero (x y : M) : x ≤ y ↔ pMul x (pNegL y) = 0 := by
  rw [le_iff_add_pNegR_eq_one, ← pNegL_eq_zero_iff, pMul_eq_pNegL_add_pNegR, pNegR_pNegL_eq]

/-- If `x ≤ y`, then `(y ⊙ x^-) + x = y`. -/
theorem pMul_pNegL_add_of_le {x y : M} (h : x ≤ y) : pMul y (pNegL x) + x = y := by
  rw [pMul_pNegL_add_comm, (le_iff_pMul_pNegL_eq_zero x y).mp h, zero_add]

/-- Natural order characterization via left additive complement: `x ≤ y ↔ ∃ w, w + x = y`. -/
theorem le_iff_exists_add_left (x y : M) : x ≤ y ↔ ∃ w : M, w + x = y := by
  refine ⟨fun h ↦ ⟨pMul y (pNegL x), pMul_pNegL_add_of_le h⟩, ?_⟩
  rintro ⟨w, rfl⟩
  rw [le_iff_add_pNegR_eq_one, add_assoc, add_pNegR_self, add_one_eq_one]

/-- Pairwise equivalence (`List.TFAE`) of the natural order `x ≤ y` and its six equational and
additive-complement characterizations in a pseudo MV-algebra `M`:
`x ≤ y`, `pNegL x + y = 1`, `y + pNegR x = 1`, `pMul x (pNegL y) = 0`, `pMul (pNegR y) x = 0`,
`∃ z : M, x + z = y`, and `∃ w : M, w + x = y`. -/
theorem le_tfae (x y : M) :
    List.TFAE
      [x ≤ y,
       pNegL x + y = 1,
       y + pNegR x = 1,
       pMul x (pNegL y) = 0,
       pMul (pNegR y) x = 0,
       ∃ z : M, x + z = y,
       ∃ w : M, w + x = y] := by
  refine List.tfae_of_forall (b := x ≤ y) ?_
  rintro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact (PseudoMVAlgebra.le_iff_pNegL_add_eq_one x y).symm
  · exact (le_iff_add_pNegR_eq_one x y).symm
  · exact (le_iff_pMul_pNegL_eq_zero x y).symm
  · exact (le_iff_pNegR_pMul_eq_zero x y).symm
  · exact (le_iff_exists_add_right x y).symm
  · exact (le_iff_exists_add_left x y).symm

/-- Left negation reverses the partial order (`pNegL y ≤ pNegL x ↔ x ≤ y`). -/
@[simp]
theorem pNegL_le_pNegL_iff (x y : M) : pNegL y ≤ pNegL x ↔ x ≤ y := by
  rw [le_iff_add_pNegR_eq_one (pNegL y) (pNegL x), pNegR_pNegL_eq,
    PseudoMVAlgebra.le_iff_pNegL_add_eq_one]

/-- Right negation reverses the partial order (`pNegR y ≤ pNegR x ↔ x ≤ y`). -/
@[simp]
theorem pNegR_le_pNegR_iff (x y : M) : pNegR y ≤ pNegR x ↔ x ≤ y := by
  rw [PseudoMVAlgebra.le_iff_pNegL_add_eq_one (pNegR y) (pNegR x), pNegL_pNegR_eq,
    le_iff_add_pNegR_eq_one]

variable (M) in
/-- Canonical order isomorphism `M ≃o Mᵒᵈ` induced by left negation `pNegL` with inverse
`pNegR`. -/
def pNegOrderIso : M ≃o Mᵒᵈ where
  toEquiv := (pNegEquiv M).trans OrderDual.toDual
  map_rel_iff' {x y} := pNegL_le_pNegL_iff x y

/-- Unwrapping `OrderDual.ofDual` after applying `pNegOrderIso M` gives `pNegL`. -/
@[simp, grind =]
lemma ofDual_pNegOrderIso_apply (x : M) :
    OrderDual.ofDual (pNegOrderIso M x) = pNegL x := rfl

/-- Applying `(pNegOrderIso M).symm` to `OrderDual.toDual x` gives `pNegR x`. -/
@[simp, grind =]
lemma pNegOrderIso_symm_toDual_apply (x : M) :
    (pNegOrderIso M).symm (OrderDual.toDual x) = pNegR x := rfl

/-- Definitional formula for `pNegOrderIso M` via `OrderDual.toDual` and `pNegL`. -/
lemma pNegOrderIso_def (x : M) :
    pNegOrderIso M x = OrderDual.toDual (pNegL x) := rfl

/-- `x ≤ pNegL y` iff `y ≤ pNegR x`. -/
theorem le_pNegL_iff_le_pNegR (x y : M) : x ≤ pNegL y ↔ y ≤ pNegR x := by
  rw [← pNegR_le_pNegR_iff, pNegR_pNegL_eq]

/-- `pNegL x ≤ y` iff `pNegR y ≤ x`. -/
theorem pNegL_le_iff_pNegR_le (x y : M) : pNegL x ≤ y ↔ pNegR y ≤ x := by
  rw [← pNegR_le_pNegR_iff, pNegR_pNegL_eq]

/-- Left residuation (adjunction) between `pMul` and `pImpL`:
`pMul x y ≤ z ↔ y ≤ pImpL x z`. -/
theorem pMul_le_iff_le_pImpL (x y z : M) : pMul x y ≤ z ↔ y ≤ pImpL x z := by
  rw [PseudoMVAlgebra.le_iff_pNegL_add_eq_one, PseudoMVAlgebra.le_iff_pNegL_add_eq_one,
    pNegL_pMul, pImpL_def, add_assoc]

/-- Right residuation (adjunction) between `pMul` and `pImpR`:
`pMul x y ≤ z ↔ x ≤ pImpR y z`. -/
theorem pMul_le_iff_le_pImpR (x y z : M) : pMul x y ≤ z ↔ x ≤ pImpR y z := by
  rw [le_iff_add_pNegR_eq_one, pNegR_pMul, ← add_assoc, ← le_iff_add_pNegR_eq_one, pImpR_def]

/-- `pMul x y = 0` iff `y ≤ pNegL x`. -/
theorem pMul_eq_zero_iff_le_pNegL (x y : M) : pMul x y = 0 ↔ y ≤ pNegL x := by
  rw [← le_zero_iff, pMul_le_iff_le_pImpL, pImpL_def, add_zero]

/-- `pMul x y = 0` iff `x ≤ pNegR y`. -/
theorem pMul_eq_zero_iff_le_pNegR (x y : M) : pMul x y = 0 ↔ x ≤ pNegR y := by
  rw [← le_zero_iff, pMul_le_iff_le_pImpR, pImpR_def, zero_add]

/-- Left addition is monotone (`y₁ ≤ y₂ → x + y₁ ≤ x + y₂`). -/
theorem add_le_add_left_pMV {y₁ y₂ : M} (h : y₁ ≤ y₂) (x : M) : x + y₁ ≤ x + y₂ := by
  rcases (le_iff_exists_add_right y₁ y₂).mp h with ⟨w, rfl⟩
  exact (le_iff_exists_add_right (x + y₁) _).mpr ⟨w, add_assoc x y₁ w⟩

/-- Right addition is monotone (`x₁ ≤ x₂ → x₁ + y ≤ x₂ + y`). -/
theorem add_le_add_right_pMV {x₁ x₂ : M} (h : x₁ ≤ x₂) (y : M) : x₁ + y ≤ x₂ + y := by
  rcases (le_iff_exists_add_left x₁ x₂).mp h with ⟨w, rfl⟩
  exact (le_iff_exists_add_left (x₁ + y) _).mpr ⟨w, (add_assoc w x₁ y).symm⟩

/-- Addition `⊕` is monotone in both arguments (`x₁ ≤ x₂ → y₁ ≤ y₂ → x₁ + y₁ ≤ x₂ + y₂`). -/
theorem add_mono {x₁ x₂ y₁ y₂ : M} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : x₁ + y₁ ≤ x₂ + y₂ :=
  (add_le_add_right_pMV hx y₁).trans (add_le_add_left_pMV hy x₂)

/-- `x ≤ x + y` for all `x, y : M`. -/
theorem le_add_right (x y : M) : x ≤ x + y := (le_iff_exists_add_right x (x + y)).mpr ⟨y, rfl⟩

/-- `y ≤ x + y` for all `x, y : M`. -/
theorem le_add_left (x y : M) : y ≤ x + y := (le_iff_exists_add_left y (x + y)).mpr ⟨x, rfl⟩

/-- Strong conjunction `pMul` is monotone in both arguments. -/
theorem pMul_mono {x₁ x₂ y₁ y₂ : M} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    pMul x₁ y₁ ≤ pMul x₂ y₂ := by
  rw [← pNegL_le_pNegL_iff, pNegL_pMul, pNegL_pMul]
  exact add_mono ((pNegL_le_pNegL_iff y₁ y₂).mpr hy) ((pNegL_le_pNegL_iff x₁ x₂).mpr hx)

/-- `pMul x y ≤ x` for all `x, y : M`. -/
theorem pMul_le_left (x y : M) : pMul x y ≤ x := by
  simpa using pMul_mono (le_rfl : x ≤ x) (le_one y)

/-- `pMul x y ≤ y` for all `x, y : M`. -/
theorem pMul_le_right (x y : M) : pMul x y ≤ y := by
  simpa using pMul_mono (le_one x) (le_rfl : y ≤ y)

/-- Lattice join formula (first form): $x \sqcup y = x \oplus (x^\sim \odot y)$. -/
theorem sup_eq_add_pMul_pNegR (x y : M) : x ⊔ y = x + pMul (pNegR x) y := by
  refine le_antisymm ?_ ?_
  · refine sup_le (le_add_right x _) ?_
    rw [add_pMul_pNegR_comm]
    exact le_add_right y _
  · rw [add_pMul_pNegR_eq_pMul_pNegL_add]
    have h1 : pMul x (pNegL y) ≤ pMul (x ⊔ y) (pNegL y) := pMul_mono le_sup_left le_rfl
    have h2 : pMul (x ⊔ y) (pNegL y) + y = x ⊔ y := pMul_pNegL_add_of_le le_sup_right
    exact (add_mono h1 le_rfl).trans_eq h2

/-- Lattice join formula (second form): $x \sqcup y = (x \odot y^-) \oplus y$. -/
theorem sup_eq_pMul_pNegL_add (x y : M) : x ⊔ y = pMul x (pNegL y) + y :=
  (sup_eq_add_pMul_pNegR x y).trans (add_pMul_pNegR_eq_pMul_pNegL_add x y)

/-- De Morgan law for left negation of join: $(x \sqcup y)^- = x^- \sqcap y^-$. -/
theorem pNegL_sup (x y : M) : pNegL (x ⊔ y) = pNegL x ⊓ pNegL y := by
  refine le_antisymm ?_ ?_
  · exact le_inf ((pNegL_le_pNegL_iff x _).mpr le_sup_left)
      ((pNegL_le_pNegL_iff y _).mpr le_sup_right)
  · rw [← pNegR_le_pNegR_iff, pNegR_pNegL_eq]
    exact sup_le ((le_pNegL_iff_le_pNegR (pNegL x ⊓ pNegL y) x).mp inf_le_left)
      ((le_pNegL_iff_le_pNegR (pNegL x ⊓ pNegL y) y).mp inf_le_right)

/-- De Morgan law for right negation of join: $(x \sqcup y)^\sim = x^\sim \sqcap y^\sim$. -/
theorem pNegR_sup (x y : M) : pNegR (x ⊔ y) = pNegR x ⊓ pNegR y := by
  refine le_antisymm ?_ ?_
  · exact le_inf ((pNegR_le_pNegR_iff x _).mpr le_sup_left)
      ((pNegR_le_pNegR_iff y _).mpr le_sup_right)
  · rw [← pNegL_le_pNegL_iff, pNegL_pNegR_eq]
    exact sup_le ((le_pNegL_iff_le_pNegR x _).mpr inf_le_left)
      ((le_pNegL_iff_le_pNegR y _).mpr inf_le_right)

/-- De Morgan law for left negation of meet: $(x \sqcap y)^- = x^- \sqcup y^-$. -/
theorem pNegL_inf (x y : M) : pNegL (x ⊓ y) = pNegL x ⊔ pNegL y := by
  rw [← pNegR_inj, pNegR_pNegL_eq, pNegR_sup, pNegR_pNegL_eq, pNegR_pNegL_eq]

/-- De Morgan law for right negation of meet: $(x \sqcap y)^\sim = x^\sim \sqcup y^\sim$. -/
theorem pNegR_inf (x y : M) : pNegR (x ⊓ y) = pNegR x ⊔ pNegR y := by
  rw [← pNegL_inj, pNegL_pNegR_eq, pNegL_sup, pNegL_pNegR_eq, pNegL_pNegR_eq]

/-- Lattice meet formula (first form): $x \sqcap y = x \odot (x^- \oplus y)$. -/
theorem inf_eq_pMul_pNegL_add (x y : M) : x ⊓ y = pMul x (pNegL x + y) := by
  rw [← pNegL_inj, pNegL_inf, sup_comm, sup_eq_add_pMul_pNegR (pNegL y) (pNegL x),
    pNegR_pNegL_eq, pMul_pNegL_add_eq_add_pNegR_pMul, pNegL_pMul, pNegL_add, pNegL_pNegR_eq]

/-- Lattice meet formula (second form): $x \sqcap y = (x \oplus y^\sim) \odot y$. -/
theorem inf_eq_add_pNegR_pMul (x y : M) : x ⊓ y = pMul (x + pNegR y) y :=
  (inf_eq_pMul_pNegL_add x y).trans (pMul_pNegL_add_eq_add_pNegR_pMul x y)

/-- Evaluation identity $x \odot (x \to y) = x \sqcap y$. -/
@[simp]
theorem pMul_pImpL (x y : M) : pMul x (pImpL x y) = x ⊓ y := (inf_eq_pMul_pNegL_add x y).symm

/-- Dual evaluation identity $(x \rightsquigarrow y) \odot x = x \sqcap y$. -/
@[simp]
theorem pImpR_pMul (x y : M) : pMul (pImpR x y) x = x ⊓ y := by
  rw [inf_comm, inf_eq_add_pNegR_pMul, pImpR_def]

/-- Left multiplication by `pMul x` distributes over finite joins:
$x \odot (y \sqcup z) = (x \odot y) \sqcup (x \odot z)$. -/
theorem pMul_sup (x y z : M) : pMul x (y ⊔ z) = pMul x y ⊔ pMul x z := by
  refine le_antisymm ?_ (sup_le (pMul_mono le_rfl le_sup_left) (pMul_mono le_rfl le_sup_right))
  rw [pMul_le_iff_le_pImpL]
  exact sup_le ((pMul_le_iff_le_pImpL x y _).mp le_sup_left)
    ((pMul_le_iff_le_pImpL x z _).mp le_sup_right)

/-- Right multiplication by `pMul · z` distributes over finite joins:
$(x \sqcup y) \odot z = (x \odot z) \sqcup (y \odot z)$. -/
theorem sup_pMul (x y z : M) : pMul (x ⊔ y) z = pMul x z ⊔ pMul y z := by
  refine le_antisymm ?_ (sup_le (pMul_mono le_sup_left le_rfl) (pMul_mono le_sup_right le_rfl))
  rw [pMul_le_iff_le_pImpR]
  exact sup_le ((pMul_le_iff_le_pImpR x z _).mp le_sup_left)
    ((pMul_le_iff_le_pImpR y z _).mp le_sup_right)

/-- Left addition `x + ·` distributes over finite meets:
$x \oplus (y \sqcap z) = (x \oplus y) \sqcap (x \oplus z)$. -/
theorem add_inf_pMV (x y z : M) : x + (y ⊓ z) = (x + y) ⊓ (x + z) := by
  rw [← pNegL_inj, pNegL_add, pNegL_inf, sup_pMul, pNegL_inf, pNegL_add, pNegL_add]

/-- Right addition `· + z` distributes over finite meets:
$(x \sqcap y) \oplus z = (x \oplus z) \sqcap (y \oplus z)$. -/
theorem inf_add_pMV (x y z : M) : (x ⊓ y) + z = (x + z) ⊓ (y + z) := by
  rw [← pNegL_inj, pNegL_add, pNegL_inf, pMul_sup, pNegL_inf, pNegL_add, pNegL_add]

/-- Left addition `x + ·` distributes over finite joins:
$x \oplus (y \sqcup z) = (x \oplus y) \sqcup (x \oplus z)$. -/
theorem add_sup_pMV (x y z : M) : x + (y ⊔ z) = (x + y) ⊔ (x + z) := by
  refine le_antisymm ?_ (sup_le (add_mono le_rfl le_sup_left) (add_mono le_rfl le_sup_right))
  let s := (x + y) ⊔ (x + z)
  have h1 : pNegR x ⊓ y = pMul (pNegR x) (x + y) := by
    simpa [pNegL_pNegR_eq] using inf_eq_pMul_pNegL_add (pNegR x) y
  have h2 : pNegR x ⊓ z = pMul (pNegR x) (x + z) := by
    simpa [pNegL_pNegR_eq] using inf_eq_pMul_pNegL_add (pNegR x) z
  have h3 : pNegR x ⊓ (y ⊔ z) = pMul (pNegR x) (x + (y ⊔ z)) := by
    simpa [pNegL_pNegR_eq] using inf_eq_pMul_pNegL_add (pNegR x) (y ⊔ z)
  have hle : pMul (pNegR x) (x + (y ⊔ z)) ≤ pMul (pNegR x) s := by
    rw [← h3, inf_sup_left, h1, h2]
    exact sup_le (pMul_mono le_rfl le_sup_left) (pMul_mono le_rfl le_sup_right)
  calc
    x + (y ⊔ z) = x + pMul (pNegR x) (x + (y ⊔ z)) :=
      (add_pMul_pNegR_of_le (le_add_right x (y ⊔ z))).symm
    _ ≤ x + pMul (pNegR x) s := add_mono le_rfl hle
    _ = s := add_pMul_pNegR_of_le ((le_add_right x y).trans le_sup_left)

/-- Right addition `· + z` distributes over finite joins:
$(x \sqcup y) \oplus z = (x \oplus z) \sqcup (y \oplus z)$. -/
theorem sup_add_pMV (x y z : M) : (x ⊔ y) + z = (x + z) ⊔ (y + z) := by
  refine le_antisymm ?_ (sup_le (add_mono le_sup_left le_rfl) (add_mono le_sup_right le_rfl))
  let s := (x + z) ⊔ (y + z)
  have h1 : x ⊓ pNegL z = pMul (x + z) (pNegL z) := by
    simpa [pNegR_pNegL_eq] using inf_eq_add_pNegR_pMul x (pNegL z)
  have h2 : y ⊓ pNegL z = pMul (y + z) (pNegL z) := by
    simpa [pNegR_pNegL_eq] using inf_eq_add_pNegR_pMul y (pNegL z)
  have h3 : (x ⊔ y) ⊓ pNegL z = pMul ((x ⊔ y) + z) (pNegL z) := by
    simpa [pNegR_pNegL_eq] using inf_eq_add_pNegR_pMul (x ⊔ y) (pNegL z)
  have hle : pMul ((x ⊔ y) + z) (pNegL z) ≤ pMul s (pNegL z) := by
    rw [← h3, inf_sup_right, h1, h2]
    exact sup_le (pMul_mono le_sup_left le_rfl) (pMul_mono le_sup_right le_rfl)
  calc
    (x ⊔ y) + z = pMul ((x ⊔ y) + z) (pNegL z) + z :=
      (pMul_pNegL_add_of_le (le_add_left (x ⊔ y) z)).symm
    _ ≤ pMul s (pNegL z) + z := add_mono hle le_rfl
    _ = s := pMul_pNegL_add_of_le ((le_add_left x z).trans le_sup_left)

/-- Left multiplication by `pMul x` distributes over finite meets:
$x \odot (y \sqcap z) = (x \odot y) \sqcap (x \odot z)$. -/
theorem pMul_inf (x y z : M) : pMul x (y ⊓ z) = pMul x y ⊓ pMul x z := by
  rw [← pNegL_inj, pNegL_pMul, pNegL_inf, sup_add_pMV, pNegL_inf, pNegL_pMul, pNegL_pMul]

/-- Right multiplication by `pMul · z` distributes over finite meets:
$(x \sqcap y) \odot z = (x \odot z) \sqcap (y \odot z)$. -/
theorem inf_pMul (x y z : M) : pMul (x ⊓ y) z = pMul x z ⊓ pMul y z := by
  rw [← pNegL_inj, pNegL_pMul, pNegL_inf, add_sup_pMV, pNegL_inf, pNegL_pMul, pNegL_pMul]

/-- Riesz-type left decomposition of any pair of elements:
$(x \sqcap y) \oplus (x^\sim \odot y) = y$. -/
theorem inf_add_pMul_pNegR (x y : M) : (x ⊓ y) + pMul (pNegR x) y = y := by
  have hle : pMul (pNegR x) y ≤ y := by
    rw [pMul_le_iff_le_pImpL, pImpL_def, pNegL_pNegR_eq]
    exact le_add_left x y
  have hc := pMul_pNegL_add_of_le hle
  rw [pNegL_pMul, pNegL_pNegR_eq, ← inf_eq_pMul_pNegL_add, inf_comm] at hc
  exact hc

/-- Riesz-type right decomposition of any pair of elements:
$(y \odot x^-) \oplus (x \sqcap y) = y$. -/
theorem pMul_pNegL_add_inf (x y : M) : pMul y (pNegL x) + (x ⊓ y) = y := by
  have hle : pMul y (pNegL x) ≤ y := pMul_le_left y (pNegL x)
  have hc := add_pMul_pNegR_of_le hle
  rw [pNegR_pMul, pNegR_pNegL_eq, ← inf_eq_add_pNegR_pMul] at hc
  exact hc

/-- Riesz decomposition property in a pseudo MV-algebra: if `x ≤ a + b`, then there exist `a' ≤ a`
and `b' ≤ b` such that `x = a' + b'`. -/
theorem exists_add_of_le_add {x a b : M} (h : x ≤ a + b) :
    ∃ a' b' : M, a' ≤ a ∧ b' ≤ b ∧ x = a' + b' := by
  refine ⟨a ⊓ x, pMul (pNegR a) x, inf_le_left, ?_, (inf_add_pMul_pNegR a x).symm⟩
  rw [pMul_le_iff_le_pImpL, pImpL_def, pNegL_pNegR_eq]
  exact h

/-- Interval-bridge associativity identity in a pseudo MV-algebra: for any `x, y, a : M` satisfying
`x ≤ a` and `y ≤ a`, one has `(x + pNegR a) ⊙ y = x ⊙ (pNegL a + y)`. -/
theorem pMul_add_pNegR_eq_pMul_pNegL_add {x y a : M} (hx : x ≤ a) (hy : y ≤ a) :
    pMul (x + pNegR a) y = pMul x (pNegL a + y) :=
  calc
    pMul (x + pNegR a) y = pMul (x + pNegR a) (pMul a (pNegL a + y)) := by
      rw [← inf_eq_pMul_pNegL_add a y, inf_eq_right.mpr hy]
    _ = pMul (pMul (x + pNegR a) a) (pNegL a + y) := (pMul_assoc _ _ _).symm
    _ = pMul x (pNegL a + y) := by
      rw [← inf_eq_add_pNegR_pMul x a, inf_eq_left.mpr hx]

/-- Orthogonality of left truncated differences:
$(x \odot y^-) \sqcap (y \odot x^-) = 0$. -/
theorem pMul_pNegL_inf_pMul_pNegL (x y : M) : pMul x (pNegL y) ⊓ pMul y (pNegL x) = 0 := by
  have h1 : pMul x (pNegL (x ⊓ y)) = pMul x (pNegL y) := by
    rw [pNegL_inf, pMul_sup, pMul_pNegL_self, sup_eq_right.mpr (zero_le _)]
  have h2 : pMul y (pNegL (x ⊓ y)) = pMul y (pNegL x) := by
    rw [pNegL_inf, pMul_sup, pMul_pNegL_self, sup_eq_left.mpr (zero_le _)]
  rw [← h1, ← h2, ← inf_pMul, pMul_pNegL_self]

/-- Orthogonality of right truncated differences:
$(y^\sim \odot x) \sqcap (x^\sim \odot y) = 0$. -/
theorem pMul_pNegR_inf_pMul_pNegR (x y : M) : pMul (pNegR y) x ⊓ pMul (pNegR x) y = 0 := by
  have h1 : pMul (pNegR (x ⊓ y)) x = pMul (pNegR y) x := by
    rw [pNegR_inf, sup_pMul, pNegR_pMul_self, sup_eq_right.mpr (zero_le _)]
  have h2 : pMul (pNegR (x ⊓ y)) y = pMul (pNegR x) y := by
    rw [pNegR_inf, sup_pMul, pNegR_pMul_self, sup_eq_left.mpr (zero_le _)]
  rw [← h1, ← h2, ← pMul_inf, pNegR_pMul_self]

/-- Prelinearity of left negation sums in a pseudo MV-algebra:
$(x^- \oplus y) \sqcup (y^- \oplus x) = 1$. -/
theorem pNegL_add_sup_pNegL_add (x y : M) : (pNegL x + y) ⊔ (pNegL y + x) = 1 := by
  rw [← pNegR_eq_zero_iff, pNegR_sup, pNegR_add, pNegR_add, pNegR_pNegL_eq, pNegR_pNegL_eq]
  exact pMul_pNegR_inf_pMul_pNegR x y

/-- Prelinearity of left implication in a pseudo MV-algebra:
$(x \to y) \sqcup (y \to x) = 1$. -/
theorem pImpL_sup_pImpL (x y : M) : pImpL x y ⊔ pImpL y x = 1 :=
  pNegL_add_sup_pNegL_add x y

/-- Prelinearity of right negation sums in a pseudo MV-algebra:
$(y \oplus x^\sim) \sqcup (x \oplus y^\sim) = 1$. -/
theorem add_pNegR_sup_add_pNegR (x y : M) : (y + pNegR x) ⊔ (x + pNegR y) = 1 := by
  rw [← pNegL_eq_zero_iff, pNegL_sup, pNegL_add, pNegL_add, pNegL_pNegR_eq, pNegL_pNegR_eq]
  exact pMul_pNegL_inf_pMul_pNegL x y

/-- Prelinearity of right implication in a pseudo MV-algebra:
$(x \rightsquigarrow y) \sqcup (y \rightsquigarrow x) = 1$. -/
theorem pImpR_sup_pImpR (x y : M) : pImpR x y ⊔ pImpR y x = 1 :=
  add_pNegR_sup_add_pNegR x y

/-- Left implication identity $(x \sqcup y) \to y = x \to y$. -/
theorem sup_pImpL_self (x y : M) : pImpL (x ⊔ y) y = pImpL x y := by
  rw [pImpL_def, pNegL_sup, inf_add_pMV, pNegL_add_self, inf_eq_left.mpr (le_one _), pImpL_def]

/-- Right implication identity $(x \sqcup y) \rightsquigarrow y = x \rightsquigarrow y$. -/
theorem sup_pImpR_self (x y : M) : pImpR (x ⊔ y) y = pImpR x y := by
  rw [pImpR_def, pNegR_sup, add_inf_pMV, add_pNegR_self, inf_eq_left.mpr (le_one _), pImpR_def]

/-- Left implication into a meet: $x \to (y \sqcap z) = (x \to y) \sqcap (x \to z)$. -/
theorem pImpL_inf (x y z : M) : pImpL x (y ⊓ z) = pImpL x y ⊓ pImpL x z :=
  add_inf_pMV (pNegL x) y z

/-- Right implication into a meet:
$x \rightsquigarrow (y \sqcap z) = (x \rightsquigarrow y) \sqcap (x \rightsquigarrow z)$. -/
theorem pImpR_inf (x y z : M) : pImpR x (y ⊓ z) = pImpR x y ⊓ pImpR x z :=
  inf_add_pMV y z (pNegR x)

/-- Left implication from a meet: $(x \sqcap y) \to z = (x \to z) \sqcup (y \to z)$. -/
theorem inf_pImpL (x y z : M) : pImpL (x ⊓ y) z = pImpL x z ⊔ pImpL y z := by
  rw [pImpL_def, pNegL_inf, sup_add_pMV, pImpL_def, pImpL_def]

/-- Right implication from a meet:
$(x \sqcap y) \rightsquigarrow z = (x \rightsquigarrow z) \sqcup (y \rightsquigarrow z)$. -/
theorem inf_pImpR (x y z : M) : pImpR (x ⊓ y) z = pImpR x z ⊔ pImpR y z := by
  rw [pImpR_def, pNegR_inf, add_sup_pMV, pImpR_def, pImpR_def]

/-- Left implication at zero: $x \to 0 = x^-$. -/
@[simp] theorem pImpL_zero (x : M) : pImpL x 0 = pNegL x := add_zero (pNegL x)

/-- Right implication at zero: $x \rightsquigarrow 0 = x^\sim$. -/
@[simp] theorem pImpR_zero (x : M) : pImpR x 0 = pNegR x := zero_add (pNegR x)

/-- Zero left-implies everything: $0 \to x = 1$. -/
@[simp]
theorem zero_pImpL (x : M) : pImpL 0 x = 1 := by
  rw [pImpL_def, pNegL_zero, one_add_eq_one]

/-- Zero right-implies everything: $0 \rightsquigarrow x = 1$. -/
@[simp]
theorem zero_pImpR (x : M) : pImpR 0 x = 1 := by
  rw [pImpR_def, pNegR_zero, add_one_eq_one]

/-- One left-implies identity: $1 \to x = x$. -/
@[simp]
theorem one_pImpL (x : M) : pImpL 1 x = x := by
  rw [pImpL_def, pNegL_one_eq_zero, zero_add]

/-- One right-implies identity: $1 \rightsquigarrow x = x$. -/
@[simp]
theorem one_pImpR (x : M) : pImpR 1 x = x := by
  rw [pImpR_def, pNegR_one_eq_zero, add_zero]

/-- Reflexivity of left implication: $x \to x = 1$. -/
@[simp] theorem pImpL_self (x : M) : pImpL x x = 1 := pNegL_add_self x

/-- Reflexivity of right implication: $x \rightsquigarrow x = 1$. -/
@[simp, grind =] theorem pImpR_self (x : M) : pImpR x x = 1 := add_pNegR_self x

/-- Every element left-implies `1`: $x \to 1 = 1$. -/
@[simp, grind =] theorem pImpL_one (x : M) : pImpL x 1 = 1 := add_one_eq_one (pNegL x)

/-- Every element right-implies `1`: $x \rightsquigarrow 1 = 1$. -/
@[simp, grind =] theorem pImpR_one (x : M) : pImpR x 1 = 1 := one_add_eq_one (pNegR x)

/-- `pImpL` is antitone in its first argument and monotone in its second argument. -/
theorem pImpL_mono {x₁ x₂ y₁ y₂ : M} (hx : x₂ ≤ x₁) (hy : y₁ ≤ y₂) :
    pImpL x₁ y₁ ≤ pImpL x₂ y₂ :=
  add_mono ((pNegL_le_pNegL_iff x₂ x₁).mpr hx) hy

/-- `pImpR` is antitone in its first argument and monotone in its second argument. -/
theorem pImpR_mono {x₁ x₂ y₁ y₂ : M} (hx : x₂ ≤ x₁) (hy : y₁ ≤ y₂) :
    pImpR x₁ y₁ ≤ pImpR x₂ y₂ :=
  add_mono hy ((pNegR_le_pNegR_iff x₂ x₁).mpr hx)

/-- Left truncated subtraction by `0` is the identity (`pSubL x 0 = x`). -/
@[simp, grind =]
theorem pSubL_zero (x : M) : pSubL x 0 = x := by
  rw [pSubL_def, pNegL_zero, pMul_one]

/-- Left truncated subtraction from `0` vanishes (`pSubL 0 x = 0`). -/
@[simp, grind =] theorem zero_pSubL (x : M) : pSubL 0 x = 0 := zero_pMul _

/-- Left truncated subtraction by `1` vanishes (`pSubL x 1 = 0`). -/
@[simp, grind =]
theorem pSubL_one (x : M) : pSubL x 1 = 0 := by
  rw [pSubL_def, pNegL_one_eq_zero, pMul_zero]

/-- Left truncated subtraction from `1` yields `pNegL x` (`pSubL 1 x = pNegL x`). -/
@[simp, grind =] theorem one_pSubL (x : M) : pSubL 1 x = pNegL x := one_pMul _

/-- Self left truncated subtraction vanishes (`pSubL x x = 0`). -/
@[simp, grind =] theorem pSubL_self (x : M) : pSubL x x = 0 := pMul_pNegL_self x

/-- Right truncated subtraction by `0` is the identity (`pSubR x 0 = x`). -/
@[simp, grind =]
theorem pSubR_zero (x : M) : pSubR x 0 = x := by
  rw [pSubR_def, pNegR_zero, one_pMul]

/-- Right truncated subtraction from `0` vanishes (`pSubR 0 x = 0`). -/
@[simp, grind =] theorem zero_pSubR (x : M) : pSubR 0 x = 0 := pMul_zero _

/-- Right truncated subtraction by `1` vanishes (`pSubR x 1 = 0`). -/
@[simp, grind =]
theorem pSubR_one (x : M) : pSubR x 1 = 0 := by
  rw [pSubR_def, pNegR_one_eq_zero, zero_pMul]

/-- Right truncated subtraction from `1` yields `pNegR x` (`pSubR 1 x = pNegR x`). -/
@[simp, grind =] theorem one_pSubR (x : M) : pSubR 1 x = pNegR x := pMul_one _

/-- Self right truncated subtraction vanishes (`pSubR x x = 0`). -/
@[simp, grind =] theorem pSubR_self (x : M) : pSubR x x = 0 := pNegR_pMul_self x

/-- If `x ≤ a`, then `a^- + (a ⊙ x^-) = x^-`. -/
theorem pNegL_add_pMul_pNegL_of_le {x a : M} (h : x ≤ a) :
    pNegL a + pMul a (pNegL x) = pNegL x := by
  have hs := sup_eq_add_pMul_pNegR (pNegL a) (pNegL x)
  rw [pNegR_pNegL_eq, sup_eq_right.mpr ((pNegL_le_pNegL_iff x a).mpr h)] at hs
  exact hs.symm

/-- If `x ≤ a`, then `(x^~ ⊙ a) + a^~ = x^~`. -/
theorem pMul_pNegR_add_pNegR_of_le {x a : M} (h : x ≤ a) :
    pMul (pNegR x) a + pNegR a = pNegR x := by
  have hs := sup_eq_pMul_pNegL_add (pNegR x) (pNegR a)
  rw [pNegL_pNegR_eq, sup_eq_left.mpr ((pNegR_le_pNegR_iff x a).mpr h)] at hs
  exact hs.symm

/-- Any element `b : M` central with respect to `pMul` satisfies `pNegL b = pNegR b`. -/
theorem pNegL_eq_pNegR_of_pMul_comm {b : M} (hb : ∀ x : M, pMul b x = pMul x b) :
    pNegL b = pNegR b := by
  refine le_antisymm ?_ ?_
  · rw [← pMul_eq_zero_iff_le_pNegR, ← hb (pNegL b)]
    exact pMul_pNegL_self b
  · rw [← pMul_eq_zero_iff_le_pNegL, hb (pNegR b)]
    exact pNegR_pMul_self b

/-- Any element `b : M` central with respect to `+` satisfies `pNegL b = pNegR b`. -/
theorem pNegL_eq_pNegR_of_add_comm {b : M} (hb : ∀ x : M, b + x = x + b) :
    pNegL b = pNegR b := by
  refine le_antisymm ?_ ?_
  · rw [le_iff_add_pNegR_eq_one, pNegR_pNegL_eq, ← hb (pNegR b), add_pNegR_self]
  · rw [PseudoMVAlgebra.le_iff_pNegL_add_eq_one, pNegL_pNegR_eq, hb (pNegL b), pNegL_add_self]

/-- Zero-th power `pPow x 0 = 1`. -/
@[simp, grind =] theorem pPow_zero (x : M) : pPow x 0 = 1 := rfl

/-- Successor power `pPow x (n + 1) = pMul (pPow x n) x`. -/
@[simp, grind =] theorem pPow_succ (x : M) (n : ℕ) : pPow x (n + 1) = pMul (pPow x n) x := rfl

/-- First power `pPow x 1 = x`. -/
theorem pPow_one (x : M) : pPow x 1 = x := one_pMul x

/-- Second power `pPow x 2 = pMul x x`. -/
theorem pPow_two (x : M) : pPow x 2 = pMul x x := by
  rw [pPow_succ, pPow_one]

/-- Power of `1` is `1` (`pPow 1 n = 1`). -/
@[simp]
theorem one_pPow (n : ℕ) : pPow (1 : M) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pPow_succ, ih, pMul_one]

/-- Positive power of `0` is `0` (`pPow 0 (n + 1) = 0`). -/
theorem zero_pPow_succ (n : ℕ) : pPow (0 : M) (n + 1) = 0 := pMul_zero _

/-- Left negation of `pPow x n` equals the `n`-fold scalar sum `n • pNegL x`. -/
theorem pNegL_pPow (x : M) (n : ℕ) : pNegL (pPow x n) = n • pNegL x := by
  induction n with
  | zero => rw [pPow_zero, pNegL_one_eq_zero, zero_nsmul]
  | succ n ih => rw [pPow_succ, pNegL_pMul, ih, succ_nsmul']

/-- Right negation of `pPow x n` equals the `n`-fold scalar sum `n • pNegR x`. -/
theorem pNegR_pPow (x : M) (n : ℕ) : pNegR (pPow x n) = n • pNegR x := by
  induction n with
  | zero => rw [pPow_zero, pNegR_one_eq_zero, zero_nsmul]
  | succ n ih => rw [pPow_succ, pNegR_pMul, ih, succ_nsmul']

/-- Addition law for multiplicative powers: `pPow x (m + n) = pMul (pPow x m) (pPow x n)`. -/
theorem pPow_add (x : M) (m n : ℕ) : pPow x (m + n) = pMul (pPow x m) (pPow x n) := by
  rw [← pNegL_inj, pNegL_pPow, pNegL_pMul, pNegL_pPow, pNegL_pPow, Nat.add_comm m n, add_nsmul]

/-- `pPow x` commutes with `x`: `pMul x (pPow x n) = pMul (pPow x n) x`. -/
theorem pMul_pPow_comm (x : M) (n : ℕ) : pMul x (pPow x n) = pMul (pPow x n) x := by
  have h1 := pPow_add x 1 n
  have h2 := pPow_add x n 1
  rw [pPow_one, Nat.add_comm 1 n] at h1
  rw [pPow_one] at h2
  exact h1.symm.trans h2

/-- Monotonicity of `pPow · n`: if `x ≤ y`, then `pPow x n ≤ pPow y n`. -/
theorem pPow_mono {x y : M} (h : x ≤ y) (n : ℕ) : pPow x n ≤ pPow y n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact pMul_mono ih h

/-- Antitonicity of `pPow x ·` in the exponent: if `m ≤ n`, then `pPow x n ≤ pPow x m`. -/
theorem pPow_anti (x : M) {m n : ℕ} (h : m ≤ n) : pPow x n ≤ pPow x m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pPow_add]
  exact pMul_le_left _ _

/-- Left negation of an `n`-fold truncated sum equals the `n`-th power of the left negation:
$(n \cdot x)^- = (x^-)^n$. -/
theorem pNegL_nsmul (x : M) (n : ℕ) : pNegL (n • x) = pPow (pNegL x) n := by
  rw [← pNegR_inj, pNegR_pNegL_eq, pNegR_pPow, pNegR_pNegL_eq]

/-- Right negation of an `n`-fold truncated sum equals the `n`-th power of the right negation:
$(n \cdot x)^\sim = (x^\sim)^n$. -/
theorem pNegR_nsmul (x : M) (n : ℕ) : pNegR (n • x) = pPow (pNegR x) n := by
  rw [← pNegL_inj, pNegL_pNegR_eq, pNegL_pPow, pNegL_pNegR_eq]

/-- Multiplication law for multiplicative powers: `pPow x (m * n) = pPow (pPow x m) n`. -/
theorem pPow_mul (x : M) (m n : ℕ) : pPow x (m * n) = pPow (pPow x m) n := by
  rw [← pNegL_inj, pNegL_pPow, pNegL_pPow, pNegL_pPow, Nat.mul_comm, mul_nsmul']

/-- Orthogonal elements satisfy `x + y = x ⊔ y`: if $x \sqcap y = 0$, then
$x \oplus y = x \sqcup y$. -/
theorem add_eq_sup_of_inf_eq_zero {x y : M} (h : x ⊓ y = 0) : x + y = x ⊔ y := by
  have hy : pMul (pNegR x) y = y := by
    have hr := inf_add_pMul_pNegR x y
    rwa [h, zero_add] at hr
  rw [sup_eq_add_pMul_pNegR, hy]

/-- Orthogonal elements commute under `⊕`: if $x \sqcap y = 0$, then $x \oplus y = y \oplus x$. -/
theorem add_comm_of_inf_eq_zero {x y : M} (h : x ⊓ y = 0) : x + y = y + x := by
  have h' : y ⊓ x = 0 := inf_comm x y ▸ h
  rw [add_eq_sup_of_inf_eq_zero h, add_eq_sup_of_inf_eq_zero h', sup_comm]

/-- Degeneracy criterion: `Subsingleton M` holds if and only if `(1 : M) = 0`. -/
theorem subsingleton_iff_one_eq_zero : Subsingleton M ↔ (1 : M) = 0 := by
  refine ⟨fun h ↦ Subsingleton.elim 1 0, fun h ↦ ⟨fun x y ↦ ?_⟩⟩
  have hx : x = 0 := le_antisymm ((le_one x).trans_eq h) (zero_le x)
  have hy : y = 0 := le_antisymm ((le_one y).trans_eq h) (zero_le y)
  exact hx.trans hy.symm

/-- Nontriviality criterion: `Nontrivial M` holds if and only if `(1 : M) ≠ 0`. -/
theorem nontrivial_iff_one_ne_zero : Nontrivial M ↔ (1 : M) ≠ 0 := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_iff_one_eq_zero]

end PseudoMVAlgebra

end OrderResiduationAndLattice
