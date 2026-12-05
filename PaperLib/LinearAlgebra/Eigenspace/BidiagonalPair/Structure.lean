module

public import PaperLib.LinearAlgebra.Eigenspace.BidiagonalPair.Defs
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Structure Theory of Bidiagonal Pairs and Bidiagonal Triples

Foundational structure theory for bidiagonal pairs and bidiagonal triples over an arbitrary
field $K$, establishing diameter equality, uniqueness of standard eigenspace orderings, equality
of upper filtrations and symmetry of eigenspace dimensions, the one-step commutator formula and
half-range injectivity/surjectivity, and the lower-filtration splitting decomposition.

## Main declarations

- `PaperLib.Module.End.IsBidiagonalPairOrdering.diam_eq`,
  `PaperLib.Module.End.IsBidiagonalTripleOrdering.diam_eq`: equality of diameters $d = D$ and
  $d = D = \delta$ without finite-dimensionality assumptions.
- `PaperLib.Module.End.IsBidiagonalPairOrdering.diam_eq_of_ordering`,
  `PaperLib.Module.End.IsBidiagonalPairOrdering.left_sub_eq_of_ordering`,
  `PaperLib.Module.End.IsBidiagonalPairOrdering.left_eigenval_eq_of_ordering`,
  `PaperLib.Module.End.IsBidiagonalPairOrdering.ordering_unique`,
  `PaperLib.Module.End.IsBidiagonalTripleOrdering.ordering_unique`: uniqueness of standard
  eigenspace orderings sharing the same operator pair or triple.
- `PaperLib.Module.End.upperFiltration`, `PaperLib.Module.End.lowerFiltration`:
  $\mathbb{Z}$-indexed upper and lower flag filtrations associated to an ordered family of
  submodules.
- `PaperLib.Module.End.IsBidiagonalPairOrdering.upperFiltration_eq`,
  `PaperLib.Module.End.IsBidiagonalPairOrdering.nonempty_linearEquiv_rev`,
  `PaperLib.Module.End.IsBidiagonalPairOrdering.nonempty_linearEquiv_right`,
  `PaperLib.Module.End.IsBidiagonalPairOrdering.finrank_eq_finrank_rev`,
  `PaperLib.Module.End.IsBidiagonalPairOrdering.finrank_eq_finrank_right`,
  `PaperLib.Module.End.IsBidiagonalPairOrdering.finrank_eq_finrank_right_rev`: equality of upper
  filtrations and eigenspace dimension symmetry.
- `PaperLib.Module.End.IsBidiagonalPairOrdering.sub_smul_mem_succ`,
  `PaperLib.Module.End.IsBidiagonalPairOrdering.mem_succ_of_sub_smul_eq`,
  `PaperLib.Module.End.IsBidiagonalPairOrdering.injOn_lie_of_two_mul_lt`,
  `PaperLib.Module.End.IsBidiagonalPairOrdering.surjOn_lie_of_le_two_mul`: one-step commutator
  formula and half-range injectivity/surjectivity of $[A', A]$.
- `PaperLib.Module.End.splitSubmodule`,
  `PaperLib.Module.End.IsBidiagonalPairOrdering.disjoint_lowerFiltration`,
  `PaperLib.Module.End.IsBidiagonalPairOrdering.isCompl_lowerFiltration`,
  `PaperLib.Module.End.IsBidiagonalPairOrdering.isDecomposition_splitSubmodule`,
  `PaperLib.Module.End.IsBidiagonalPairOrdering.finrank_splitSubmodule`,
  `PaperLib.Module.End.IsBidiagonalPairOrdering.lowerFiltration_eq_iSup_splitSubmodule`,
  `PaperLib.Module.End.IsBidiagonalPairOrdering.rev_lowerFiltration_eq_iSup_splitSubmodule`:
  opposite lower-filtration complementarity and the split subspace decomposition
  $W_i = L_i \cap L'_{d-i}$.
- `PaperLib.Module.End.exists_splitSubmodule_fin_two`: explicit $2 \times 2$ witness over
  $\mathbb{Q}$ instantiating filtration equality, split dimensions, and strict difference
  $W_1 \neq V_1$.

## References

- D. Funk-Neubauer, Bidiagonal pairs, the Lie algebra $\mathfrak{sl}_2$, and the quantum group
  $U_q(\mathfrak{sl}_2)$, J. Algebra Appl. 12 (2013), no. 5, 1250207, Section 2.
- D. Funk-Neubauer, Subspaces and decompositions associated with a bidiagonal pair, Linear
  Algebra Appl. 517 (2017), Section 2.
-/

public section

namespace PaperLib.Module.End

open _root_.Module (End)
open _root_.Module.End

section DiameterAndUniqueness

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- For a bidiagonal pair ordering of diameter `d`, `(A' * A - A * A') ^ (d + 1) = 0`
(without finite-dimensionality). -/
theorem IsBidiagonalPairOrdering.pow_lie_add_one_eq_zero {A A' : Module.End K V} {d D : ℕ}
    {W : Fin (d + 1) → Submodule K V} {W' : Fin (D + 1) → Submodule K V}
    {θ : Fin (d + 1) → K} {θ' : Fin (D + 1) → K} (h : IsBidiagonalPairOrdering A A' W W' θ θ') :
    (A' * A - A * A') ^ (d + 1) = 0 := by
  ext v; refine Submodule.iSup_induction (motive := fun x ↦
    ((A' * A - A * A') ^ (d + 1)) x = 0) W (h.1.2.2.2.symm ▸ Submodule.mem_top)
    (fun i x hx ↦ ?_) (by simp) fun _ _ hx hy ↦ by simp [map_add, hx, hy]
  have hle := (pow_lie_mem_subAt_add h.1 h.2.2.1 i (d + 1)) (Submodule.mem_map_of_mem hx)
  rwa [subAt_gt W (by omega), Submodule.mem_bot] at hle

/-- For a bidiagonal pair ordering of diameter `d`, `(A' * A - A * A') ^ d ≠ 0`. -/
theorem IsBidiagonalPairOrdering.pow_lie_ne_zero {A A' : Module.End K V} {d D : ℕ}
    {W : Fin (d + 1) → Submodule K V} {W' : Fin (D + 1) → Submodule K V}
    {θ : Fin (d + 1) → K} {θ' : Fin (D + 1) → K} (h : IsBidiagonalPairOrdering A A' W W' θ θ') :
    (A' * A - A * A') ^ d ≠ 0 := by
  have hbij := h.2.2.2.2.1 0 (by simp)
  simp only [Fin.val_zero, mul_zero, tsub_zero] at hbij
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h.1.2.2.1 ⟨d, by omega⟩)
  obtain ⟨v, _, rfl⟩ := hbij.surjOn hw
  intro hzero; rw [hzero, LinearMap.zero_apply] at hw0; exact hw0 rfl

private lemma neg_pow_eq_zero_iff (C : Module.End K V) (k : ℕ) : (-C) ^ k = 0 ↔ C ^ k = 0 := by
  rw [neg_pow]; exact (isUnit_one.neg.pow k).mul_right_eq_zero

private lemma eq_of_pow_add_one_eq_zero_of_pow_ne_zero (C : Module.End K V) {a b : ℕ}
    (ha0 : C ^ (a + 1) = 0) (ha1 : C ^ a ≠ 0) (hb0 : C ^ (b + 1) = 0) (hb1 : C ^ b ≠ 0) :
    a = b := by
  by_contra hne; rcases lt_or_gt_of_ne hne with hab | hba
  · exact hb1 <| by rw [← Nat.sub_add_cancel hab, pow_add, ha0, mul_zero]
  · exact ha1 <| by rw [← Nat.sub_add_cancel hba, pow_add, hb0, mul_zero]

/-- Diameter equality for bidiagonal pairs: `d = D` (without finite-dimensionality). -/
theorem IsBidiagonalPairOrdering.diam_eq {A A' : Module.End K V} {d D : ℕ}
    {W : Fin (d + 1) → Submodule K V} {W' : Fin (D + 1) → Submodule K V}
    {θ : Fin (d + 1) → K} {θ' : Fin (D + 1) → K} (h : IsBidiagonalPairOrdering A A' W W' θ θ') :
    d = D :=
  eq_of_pow_add_one_eq_zero_of_pow_ne_zero (A' * A - A * A')
    h.pow_lie_add_one_eq_zero h.pow_lie_ne_zero
    (by rw [← neg_pow_eq_zero_iff _ (D + 1), neg_sub]; exact h.symm.pow_lie_add_one_eq_zero)
    (by rw [ne_eq, ← neg_pow_eq_zero_iff _ D, neg_sub]; exact h.symm.pow_lie_ne_zero)

/-- Two bidiagonal pair orderings for `(A, A')` have the same left diameter. -/
theorem IsBidiagonalPairOrdering.diam_eq_of_ordering {A A' : Module.End K V} {d₁ D₁ d₂ D₂ : ℕ}
    {W₁ : Fin (d₁ + 1) → Submodule K V} {W₁' : Fin (D₁ + 1) → Submodule K V}
    {θ₁ : Fin (d₁ + 1) → K} {θ₁' : Fin (D₁ + 1) → K}
    {W₂ : Fin (d₂ + 1) → Submodule K V} {W₂' : Fin (D₂ + 1) → Submodule K V}
    {θ₂ : Fin (d₂ + 1) → K} {θ₂' : Fin (D₂ + 1) → K}
    (h₁ : IsBidiagonalPairOrdering A A' W₁ W₁' θ₁ θ₁')
    (h₂ : IsBidiagonalPairOrdering A A' W₂ W₂' θ₂ θ₂') : d₁ = d₂ :=
  eq_of_pow_add_one_eq_zero_of_pow_ne_zero (A' * A - A * A') h₁.pow_lie_add_one_eq_zero
    h₁.pow_lie_ne_zero h₂.pow_lie_add_one_eq_zero h₂.pow_lie_ne_zero

/-- Diameter equality for bidiagonal triples: `d = D ∧ D = δ`. -/
theorem IsBidiagonalTripleOrdering.diam_eq {A A' A'' : Module.End K V} {d D δ : ℕ}
    {W : Fin (d + 1) → Submodule K V} {W' : Fin (D + 1) → Submodule K V}
    {W'' : Fin (δ + 1) → Submodule K V} {θ : Fin (d + 1) → K} {θ' : Fin (D + 1) → K}
    {θ'' : Fin (δ + 1) → K} (h : IsBidiagonalTripleOrdering A A' A'' W W' W'' θ θ' θ'') :
    d = D ∧ D = δ :=
  ⟨h.toPair₁₂.diam_eq, h.toPair₂₃.diam_eq⟩

/-- Uniqueness of the left eigenspace sequence `W` in a bidiagonal pair ordering for `(A, A')`. -/
theorem IsBidiagonalPairOrdering.left_sub_eq_of_ordering {A A' : Module.End K V} {d D₁ D₂ : ℕ}
    {W₁ W₂ : Fin (d + 1) → Submodule K V}
    {W₁' : Fin (D₁ + 1) → Submodule K V} {W₂' : Fin (D₂ + 1) → Submodule K V}
    {θ₁ θ₂ : Fin (d + 1) → K} {θ₁' : Fin (D₁ + 1) → K} {θ₂' : Fin (D₂ + 1) → K}
    (h₁ : IsBidiagonalPairOrdering A A' W₁ W₁' θ₁ θ₁')
    (h₂ : IsBidiagonalPairOrdering A A' W₂ W₂' θ₂ θ₂') : W₁ = W₂ := by
  choose f hf using fun i : Fin (d + 1) ↦
    h₁.1.hasEigenvalue_iff.mp (h₂.1.hasEigenvalue_iff.mpr ⟨i, rfl⟩)
  let σ : Equiv.Perm (Fin (d + 1)) := Equiv.ofBijective f
    (Finite.injective_iff_bijective.mp fun i j hij ↦ h₂.1.1 (by rw [← hf i, ← hf j, hij]))
  have hσ : ∀ i, W₂ i = W₁ (σ i) := fun i ↦ by
    rw [h₂.1.2.1 i, ← hf i, show f i = σ i from rfl, ← h₁.1.2.1 (σ i)]
  have hfix : ∀ (i : ℕ) (hi : 2 * i ≤ d),
      σ ⟨i, by omega⟩ = ⟨i, by omega⟩ ∧ σ ⟨d - i, by omega⟩ = ⟨d - i, by omega⟩ := fun i ↦ by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      let a : ℕ := (σ ⟨i, by omega⟩ : ℕ); let b : ℕ := (σ ⟨d - i, by omega⟩ : ℕ)
      have ha_ge : i ≤ a := Classical.byContradiction fun hlt ↦ by
        have : a = i := congrArg Fin.val (σ.injective ((ih a (Nat.lt_of_not_le hlt)
          (by omega)).1.trans (Fin.ext rfl : (⟨a, by omega⟩ : Fin (d + 1)) = _)))
        omega
      have hb_le : b ≤ d - i := Classical.byContradiction fun hlt ↦ by
        have : d - (d - b) = d - i := congrArg Fin.val (σ.injective ((ih (d - b) (by omega)
          (by omega)).2.trans (Fin.ext (by simp; omega) :
            (⟨d - (d - b), by omega⟩ : Fin (d + 1)) = σ ⟨d - i, by omega⟩)))
        omega
      have hsurj : W₂ ⟨d - i, by omega⟩ ≤
          (W₂ ⟨i, by omega⟩).map ((A' * A - A * A') ^ (d - 2 * i)) := fun y hy ↦ by
        obtain ⟨x, hx, rfl⟩ := (h₂.2.2.2.2.1 ⟨i, by omega⟩ hi).surjOn hy; exact ⟨x, hx, rfl⟩
      rw [hσ ⟨i, by omega⟩, hσ ⟨d - i, by omega⟩] at hsurj
      have hle := hsurj.trans (pow_lie_mem_subAt_add h₁.1 h₁.2.2.1 (σ ⟨i, by omega⟩) (d - 2 * i))
      have had : a + (d - 2 * i) ≤ d := Classical.byContradiction fun hgt ↦ by
        rw [subAt_gt W₁ (by change (d : ℤ) < (a : ℤ) + ((d - 2 * i : ℕ) : ℤ); omega)] at hle
        exact h₁.1.2.2.1 (σ ⟨d - i, by omega⟩) (le_bot_iff.mp hle)
      have hle' : W₁ (σ ⟨d - i, by omega⟩) ≤ W₁ ⟨a + (d - 2 * i), Nat.lt_succ_of_le had⟩ := by
        simpa [a, Nat.cast_add] using subAt_natCast W₁ had ▸ hle
      have hidx : σ ⟨d - i, by omega⟩ = ⟨a + (d - 2 * i), Nat.lt_succ_of_le had⟩ :=
        Classical.byContradiction fun hne ↦ h₁.1.2.2.1 (σ ⟨d - i, by omega⟩) (disjoint_self.mp
          ((h₁.1.isDecomposition.iSupIndep.pairwiseDisjoint hne).mono_right hle'))
      have hbeqa : b = a + (d - 2 * i) := by simpa [b] using congrArg Fin.val hidx
      exact ⟨Fin.ext (by omega : a = i), Fin.ext (by omega : b = d - i)⟩
  funext j; by_cases hj : 2 * (j : ℕ) ≤ d
  · rw [hσ j, show σ j = σ ⟨(j : ℕ), j.isLt⟩ from rfl, (hfix (j : ℕ) hj).1]
  · have hval : (⟨d - (d - (j : ℕ)), by omega⟩ : Fin (d + 1)) = j := by ext; simp; omega
    rw [hσ j, ← hval, (hfix (d - (j : ℕ)) (by omega)).2]

/-- Uniqueness of the left eigenvalue sequence `θ` in a bidiagonal pair ordering for `(A, A')`. -/
theorem IsBidiagonalPairOrdering.left_eigenval_eq_of_ordering {A A' : Module.End K V}
    {d D₁ D₂ : ℕ} {W₁ W₂ : Fin (d + 1) → Submodule K V}
    {W₁' : Fin (D₁ + 1) → Submodule K V} {W₂' : Fin (D₂ + 1) → Submodule K V}
    {θ₁ θ₂ : Fin (d + 1) → K} {θ₁' : Fin (D₁ + 1) → K} {θ₂' : Fin (D₂ + 1) → K}
    (h₁ : IsBidiagonalPairOrdering A A' W₁ W₁' θ₁ θ₁')
    (h₂ : IsBidiagonalPairOrdering A A' W₂ W₂' θ₂ θ₂') : θ₁ = θ₂ := by
  obtain rfl := h₁.left_sub_eq_of_ordering h₂; exact h₁.1.eigenval_unique h₂.1

/-- Uniqueness of standard eigenspace orderings for a bidiagonal pair `(A, A')`. -/
theorem IsBidiagonalPairOrdering.ordering_unique {A A' : Module.End K V} {d D : ℕ}
    {W₁ W₂ : Fin (d + 1) → Submodule K V} {W₁' W₂' : Fin (D + 1) → Submodule K V}
    {θ₁ θ₂ : Fin (d + 1) → K} {θ₁' θ₂' : Fin (D + 1) → K}
    (h₁ : IsBidiagonalPairOrdering A A' W₁ W₁' θ₁ θ₁')
    (h₂ : IsBidiagonalPairOrdering A A' W₂ W₂' θ₂ θ₂') :
    W₁ = W₂ ∧ θ₁ = θ₂ ∧ W₁' = W₂' ∧ θ₁' = θ₂' :=
  ⟨h₁.left_sub_eq_of_ordering h₂, h₁.left_eigenval_eq_of_ordering h₂,
    h₁.symm.left_sub_eq_of_ordering h₂.symm, h₁.symm.left_eigenval_eq_of_ordering h₂.symm⟩

/-- Uniqueness of standard eigenspace orderings for a bidiagonal triple `(A, A', A'')`. -/
theorem IsBidiagonalTripleOrdering.ordering_unique {A A' A'' : Module.End K V} {d D δ : ℕ}
    {W₁ W₂ : Fin (d + 1) → Submodule K V}
    {W₁' W₂' : Fin (D + 1) → Submodule K V}
    {W₁'' W₂'' : Fin (δ + 1) → Submodule K V}
    {θ₁ θ₂ : Fin (d + 1) → K} {θ₁' θ₂' : Fin (D + 1) → K} {θ₁'' θ₂'' : Fin (δ + 1) → K}
    (h₁ : IsBidiagonalTripleOrdering A A' A'' W₁ W₁' W₁'' θ₁ θ₁' θ₁'')
    (h₂ : IsBidiagonalTripleOrdering A A' A'' W₂ W₂' W₂'' θ₂ θ₂' θ₂'') :
    W₁ = W₂ ∧ θ₁ = θ₂ ∧ W₁' = W₂' ∧ θ₁' = θ₂' ∧ W₁'' = W₂'' ∧ θ₁'' = θ₂'' := by
  have hp₁₂ := h₁.toPair₁₂.ordering_unique h₂.toPair₁₂
  have hp₂₃ := h₁.toPair₂₃.ordering_unique h₂.toPair₂₃
  refine ⟨hp₁₂.1, hp₁₂.2.1, ?_, ?_, ?_, ?_⟩ <;> funext i
  · simpa [Fin.rev_rev] using congrFun hp₁₂.2.2.1 (Fin.rev i)
  · simpa [Fin.rev_rev] using congrFun hp₁₂.2.2.2 (Fin.rev i)
  · simpa [Fin.rev_rev] using congrFun hp₂₃.2.2.1 (Fin.rev i)
  · simpa [Fin.rev_rev] using congrFun hp₂₃.2.2.2 (Fin.rev i)

end DiameterAndUniqueness

section Filtrations

section BasicFiltrations

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- Upper filtration `upperFiltration W k = ⨆ j ≥ k, W j`. -/
def upperFiltration {d : ℕ} (W : Fin (d + 1) → Submodule K V) (k : ℤ) : Submodule K V :=
  ⨆ (j : Fin (d + 1)) (_ : k ≤ (j : ℤ)), W j

/-- Definitional expansion of `PaperLib.Module.End.upperFiltration`. -/
theorem upperFiltration_def {d : ℕ} (W : Fin (d + 1) → Submodule K V) (k : ℤ) :
    upperFiltration W k = ⨆ (j : Fin (d + 1)) (_ : k ≤ (j : ℤ)), W j := by rfl

/-- Lower filtration `lowerFiltration W k = ⨆ j ≤ k, W j`. -/
def lowerFiltration {d : ℕ} (W : Fin (d + 1) → Submodule K V) (k : ℤ) : Submodule K V :=
  ⨆ (j : Fin (d + 1)) (_ : (j : ℤ) ≤ k), W j

/-- Definitional expansion of `PaperLib.Module.End.lowerFiltration`. -/
theorem lowerFiltration_def {d : ℕ} (W : Fin (d + 1) → Submodule K V) (k : ℤ) :
    lowerFiltration W k = ⨆ (j : Fin (d + 1)) (_ : (j : ℤ) ≤ k), W j := by rfl

/-- For `k ≤ 0`, `upperFiltration W k = ⨆ j, W j`. -/
@[simp]
theorem upperFiltration_le_zero {d : ℕ} (W : Fin (d + 1) → Submodule K V) {k : ℤ} (hk : k ≤ 0) :
    upperFiltration W k = ⨆ j : Fin (d + 1), W j :=
  upperFiltration_def W k ▸ le_antisymm (iSup₂_le fun j _ ↦ le_iSup W j) (iSup_le fun j ↦
    le_iSup₂ (f := fun (j : Fin (d + 1)) (_ : k ≤ (j : ℤ)) ↦ W j) j
      (le_trans hk (Int.natCast_nonneg j)))

/-- For `d < k`, `upperFiltration W k = ⊥`. -/
@[simp]
theorem upperFiltration_gt {d : ℕ} (W : Fin (d + 1) → Submodule K V) {k : ℤ}
    (hk : (d : ℤ) < k) : upperFiltration W k = ⊥ :=
  upperFiltration_def W k ▸ eq_bot_iff.mpr (iSup₂_le fun j hj ↦ by
    have : (j : ℤ) ≤ d := Int.ofNat_le.mpr (by omega); omega)

/-- `upperFiltration W` is antitone in `k`. -/
theorem upperFiltration_antitone {d : ℕ} (W : Fin (d + 1) → Submodule K V) :
    Antitone (upperFiltration W) := fun k₁ k₂ hk ↦ by
  rw [upperFiltration_def, upperFiltration_def]; exact iSup₂_le fun j hj ↦
    le_iSup₂ (f := fun (j : Fin (d + 1)) (_ : k₁ ≤ (j : ℤ)) ↦ W j) j (le_trans hk hj)

/-- Each `W j` with `k ≤ j` lies in `upperFiltration W k`. -/
theorem le_upperFiltration {d : ℕ} (W : Fin (d + 1) → Submodule K V) {k : ℤ}
    {j : Fin (d + 1)} (hj : k ≤ (j : ℤ)) : W j ≤ upperFiltration W k := by
  rw [upperFiltration_def]
  exact le_iSup₂ (f := fun (j : Fin (d + 1)) (_ : k ≤ (j : ℤ)) ↦ W j) j hj

/-- For `k ≤ m`, `subAt W m ≤ upperFiltration W k`. -/
theorem subAt_le_upperFiltration {d : ℕ} (W : Fin (d + 1) → Submodule K V) {k m : ℤ}
    (hkm : k ≤ m) : subAt W m ≤ upperFiltration W k := by
  rw [subAt_def]; split_ifs with hm
  exacts [le_upperFiltration W (by simpa [Int.toNat_of_nonneg hm.1] using hkm), bot_le]

/-- Peeling off `subAt W k` from `upperFiltration W k`. -/
@[simp]
theorem upperFiltration_succ_sup {d : ℕ} (W : Fin (d + 1) → Submodule K V) (k : ℤ) :
    upperFiltration W (k + 1) ⊔ subAt W k = upperFiltration W k := by
  refine le_antisymm (sup_le (upperFiltration_antitone W (by omega))
    (subAt_le_upperFiltration W le_rfl)) ?_
  rw [upperFiltration_def]
  exact iSup₂_le fun j hj ↦ if hjk : k = (j : ℤ)
    then le_sup_of_le_right (by rw [← subAt_fin W j, ← hjk])
    else le_sup_of_le_left (le_upperFiltration W (by omega))

/-- Peeling off `W i` on the left from `upperFiltration W i`. -/
@[simp]
theorem sup_upperFiltration_succ {d : ℕ} (W : Fin (d + 1) → Submodule K V) (i : Fin (d + 1)) :
    W i ⊔ upperFiltration W ((i : ℤ) + 1) = upperFiltration W (i : ℤ) := by
  rw [sup_comm, ← subAt_fin W i, upperFiltration_succ_sup]

/-- At the top index `d`, `upperFiltration W d = W ⟨d, _⟩`. -/
theorem upperFiltration_last {d : ℕ} (W : Fin (d + 1) → Submodule K V) :
    upperFiltration W (d : ℤ) = W ⟨d, Nat.lt_succ_self d⟩ := by
  rw [← upperFiltration_succ_sup W (d : ℤ), upperFiltration_gt W (by omega), bot_sup_eq]; simp

/-- Any supremum-independent family satisfies `W i ⊓ upperFiltration W (i + 1) = ⊥`. -/
theorem inf_upperFiltration_succ_of_iSupIndep {d : ℕ} {W : Fin (d + 1) → Submodule K V}
    (hW : iSupIndep W) (i : Fin (d + 1)) :
    W i ⊓ upperFiltration W ((i : ℤ) + 1) = ⊥ := by
  rw [← disjoint_iff, upperFiltration_def]; simpa only [Set.mem_ofPred_eq] using
    hW.disjoint_biSup (by simp : i ∉ {j : Fin (d + 1) | (i : ℤ) + 1 ≤ (j : ℤ)})

/-- For `k < 0`, `lowerFiltration W k = ⊥`. -/
@[simp]
theorem lowerFiltration_lt_zero {d : ℕ} (W : Fin (d + 1) → Submodule K V) {k : ℤ} (hk : k < 0) :
    lowerFiltration W k = ⊥ :=
  lowerFiltration_def W k ▸ eq_bot_iff.mpr (iSup₂_le fun j hj ↦ by
    have : (0 : ℤ) ≤ j := Int.natCast_nonneg j; omega)

/-- For `d ≤ k`, `lowerFiltration W k = ⨆ j, W j`. -/
@[simp]
theorem lowerFiltration_ge {d : ℕ} (W : Fin (d + 1) → Submodule K V) {k : ℤ}
    (hk : (d : ℤ) ≤ k) : lowerFiltration W k = ⨆ j : Fin (d + 1), W j :=
  lowerFiltration_def W k ▸ le_antisymm (iSup₂_le fun j _ ↦ le_iSup W j) (iSup_le fun j ↦
    le_iSup₂ (f := fun (j : Fin (d + 1)) (_ : (j : ℤ) ≤ k) ↦ W j) j
      (le_trans (Int.ofNat_le.mpr (Nat.le_of_lt_succ j.isLt)) hk))

/-- `lowerFiltration W` is monotone in `k`. -/
theorem lowerFiltration_monotone {d : ℕ} (W : Fin (d + 1) → Submodule K V) :
    Monotone (lowerFiltration W) := fun k₁ k₂ hk ↦ by
  rw [lowerFiltration_def, lowerFiltration_def]; exact iSup₂_le fun j hj ↦
    le_iSup₂ (f := fun (j : Fin (d + 1)) (_ : (j : ℤ) ≤ k₂) ↦ W j) j (le_trans hj hk)

/-- Each `W j` with `j ≤ k` lies in `lowerFiltration W k`. -/
theorem le_lowerFiltration {d : ℕ} (W : Fin (d + 1) → Submodule K V) {k : ℤ}
    {j : Fin (d + 1)} (hj : (j : ℤ) ≤ k) : W j ≤ lowerFiltration W k := by
  rw [lowerFiltration_def]
  exact le_iSup₂ (f := fun (j : Fin (d + 1)) (_ : (j : ℤ) ≤ k) ↦ W j) j hj

/-- For `m ≤ k`, `subAt W m ≤ lowerFiltration W k`. -/
theorem subAt_le_lowerFiltration {d : ℕ} (W : Fin (d + 1) → Submodule K V) {m k : ℤ}
    (hmk : m ≤ k) : subAt W m ≤ lowerFiltration W k := by
  rw [subAt_def]; split_ifs with hm
  exacts [le_lowerFiltration W (by simpa [Int.toNat_of_nonneg hm.1] using hmk), bot_le]

/-- Reversing `W` swaps `upperFiltration` and `lowerFiltration` across `d`. -/
theorem upperFiltration_comp_rev {d : ℕ} (W : Fin (d + 1) → Submodule K V) (k : ℤ) :
    upperFiltration (fun i ↦ W (Fin.rev i)) k = lowerFiltration W ((d : ℤ) - k) := by
  rw [upperFiltration_def, lowerFiltration_def]
  refine le_antisymm (iSup₂_le fun j hj ↦ le_iSup₂ (f := fun (m : Fin (d + 1))
    (_ : (m : ℤ) ≤ (d : ℤ) - k) ↦ W m) (Fin.rev j) (by simp only [Fin.val_rev]; omega))
    (iSup₂_le fun j hj ↦ ?_)
  rw [show W j = W (Fin.rev (Fin.rev j)) by rw [Fin.rev_rev]]
  exact le_iSup₂ (f := fun (m : Fin (d + 1)) (_ : k ≤ (m : ℤ)) ↦ W (Fin.rev m))
    (Fin.rev j) (by simp only [Fin.val_rev]; omega)

/-- Reversing `W` maps `lowerFiltration` to `upperFiltration` across `d`. -/
theorem lowerFiltration_comp_rev {d : ℕ} (W : Fin (d + 1) → Submodule K V) (k : ℤ) :
    lowerFiltration (fun i ↦ W (Fin.rev i)) k = upperFiltration W ((d : ℤ) - k) := by
  simpa only [Fin.rev_rev, sub_sub_cancel] using
    (upperFiltration_comp_rev (fun i ↦ W (Fin.rev i)) ((d : ℤ) - k)).symm

/-- Peeling off `subAt W k` from `lowerFiltration W k`. -/
@[simp]
theorem lowerFiltration_pred_sup {d : ℕ} (W : Fin (d + 1) → Submodule K V) (k : ℤ) :
    lowerFiltration W (k - 1) ⊔ subAt W k = lowerFiltration W k := by
  have h := upperFiltration_succ_sup (fun i ↦ W (Fin.rev i)) ((d : ℤ) - k)
  rw [upperFiltration_comp_rev, upperFiltration_comp_rev, subAt_comp_rev] at h
  simpa only [show (d : ℤ) - ((d : ℤ) - k + 1) = k - 1 by omega, sub_sub_cancel] using h

/-- Peeling off `W i` on the right from `lowerFiltration W i`. -/
@[simp]
theorem lowerFiltration_pred_sup_fin {d : ℕ} (W : Fin (d + 1) → Submodule K V) (i : Fin (d + 1)) :
    lowerFiltration W ((i : ℤ) - 1) ⊔ W i = lowerFiltration W (i : ℤ) := by
  rw [← subAt_fin W i, lowerFiltration_pred_sup]

/-- Any supremum-independent family satisfies `lowerFiltration W (i - 1) ⊓ W i = ⊥`. -/
theorem inf_lowerFiltration_pred_of_iSupIndep {d : ℕ} {W : Fin (d + 1) → Submodule K V}
    (hW : iSupIndep W) (i : Fin (d + 1)) :
    lowerFiltration W ((i : ℤ) - 1) ⊓ W i = ⊥ := by
  rw [inf_comm, ← disjoint_iff, lowerFiltration_def]; simpa only [Set.mem_ofPred_eq] using
    hW.disjoint_biSup (by simp : i ∉ {j : Fin (d + 1) | (j : ℤ) ≤ (i : ℤ) - 1})

private lemma upperFiltration_induction {d : ℕ} (W : Fin (d + 1) → Submodule K V) {k : ℤ}
    {motive : V → Prop} {x : V} (hx : x ∈ upperFiltration W k)
    (hmem : ∀ j : Fin (d + 1), k ≤ (j : ℤ) → ∀ y ∈ W j, motive y)
    (hzero : motive 0) (hadd : ∀ a b, motive a → motive b → motive (a + b)) : motive x := by
  rw [upperFiltration_def] at hx; refine Submodule.iSup_induction (motive := motive)
    (fun j : Fin (d + 1) ↦ ⨆ (_ : k ≤ (j : ℤ)), W j) hx (fun j y hy ↦ ?_) hzero hadd
  by_cases hj : k ≤ (j : ℤ)
  · simp only [hj, iSup_pos] at hy; exact hmem j hj y hy
  · simp only [hj, iSup_false, Submodule.mem_bot] at hy; simpa [hy] using hzero

private lemma lowerFiltration_induction {d : ℕ} (W : Fin (d + 1) → Submodule K V) {k : ℤ}
    {motive : V → Prop} {x : V} (hx : x ∈ lowerFiltration W k)
    (hmem : ∀ j : Fin (d + 1), (j : ℤ) ≤ k → ∀ y ∈ W j, motive y)
    (hzero : motive 0) (hadd : ∀ a b, motive a → motive b → motive (a + b)) : motive x := by
  rw [lowerFiltration_def] at hx; refine Submodule.iSup_induction (motive := motive)
    (fun j : Fin (d + 1) ↦ ⨆ (_ : (j : ℤ) ≤ k), W j) hx (fun j y hy ↦ ?_) hzero hadd
  by_cases hj : (j : ℤ) ≤ k
  · simp only [hj, iSup_pos] at hy; exact hmem j hj y hy
  · simp only [hj, iSup_false, Submodule.mem_bot] at hy; simpa [hy] using hzero

end BasicFiltrations

section EigenspaceFiltrations

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- For an eigenspace ordering `(W, θ)`, `upperFiltration W k = ⊤` when `k ≤ 0`. -/
theorem IsEigenspaceOrdering.upperFiltration_le_zero {A : Module.End K V} {d : ℕ}
    {W : Fin (d + 1) → Submodule K V} {θ : Fin (d + 1) → K}
    (h : IsEigenspaceOrdering A W θ) {k : ℤ} (hk : k ≤ 0) : upperFiltration W k = ⊤ :=
  (PaperLib.Module.End.upperFiltration_le_zero W hk).trans h.2.2.2

/-- For an eigenspace ordering `(W, θ)`, `W i ⊓ upperFiltration W (i + 1) = ⊥`. -/
theorem IsEigenspaceOrdering.inf_upperFiltration_succ {A : Module.End K V} {d : ℕ}
    {W : Fin (d + 1) → Submodule K V} {θ : Fin (d + 1) → K}
    (h : IsEigenspaceOrdering A W θ) (i : Fin (d + 1)) :
    W i ⊓ upperFiltration W ((i : ℤ) + 1) = ⊥ :=
  inf_upperFiltration_succ_of_iSupIndep h.isDecomposition.iSupIndep i

/-- For an eigenspace ordering `(W, θ)`, `lowerFiltration W k = ⊤` when `d ≤ k`. -/
theorem IsEigenspaceOrdering.lowerFiltration_ge {A : Module.End K V} {d : ℕ}
    {W : Fin (d + 1) → Submodule K V} {θ : Fin (d + 1) → K}
    (h : IsEigenspaceOrdering A W θ) {k : ℤ} (hk : (d : ℤ) ≤ k) : lowerFiltration W k = ⊤ :=
  (PaperLib.Module.End.lowerFiltration_ge W hk).trans h.2.2.2

/-- For an eigenspace ordering `(W, θ)`, `lowerFiltration W (i - 1) ⊓ W i = ⊥`. -/
theorem IsEigenspaceOrdering.inf_lowerFiltration_pred {A : Module.End K V} {d : ℕ}
    {W : Fin (d + 1) → Submodule K V} {θ : Fin (d + 1) → K}
    (h : IsEigenspaceOrdering A W θ) (i : Fin (d + 1)) :
    lowerFiltration W ((i : ℤ) - 1) ⊓ W i = ⊥ :=
  inf_lowerFiltration_pred_of_iSupIndep h.isDecomposition.iSupIndep i

/-- In an eigenspace ordering, `lowerFiltration W (k - 1)` and `upperFiltration W k` are
complements in `V`. -/
theorem IsEigenspaceOrdering.isCompl_lower_upper {A : Module.End K V} {d : ℕ}
    {W : Fin (d + 1) → Submodule K V} {θ : Fin (d + 1) → K}
    (h : IsEigenspaceOrdering A W θ) (k : ℤ) :
    IsCompl (lowerFiltration W (k - 1)) (upperFiltration W k) := by
  refine ⟨?_, codisjoint_iff.mpr <| eq_top_iff.mpr <| h.2.2.2 ▸ iSup_le fun j ↦ ?_⟩
  · have hdisj : Disjoint {j : Fin (d + 1) | (j : ℤ) ≤ k - 1} {j : Fin (d + 1) | k ≤ (j : ℤ)} :=
      Set.disjoint_left.mpr fun j hj₁ hj₂ ↦ by simp only [Set.mem_ofPred_eq] at hj₁ hj₂; omega
    simpa only [lowerFiltration_def, upperFiltration_def, Set.mem_ofPred_eq] using
      h.isDecomposition.iSupIndep.disjoint_biSup_biSup hdisj
  · exact if hj : k ≤ (j : ℤ) then le_sup_of_le_right (le_upperFiltration W hj)
      else le_sup_of_le_left (le_lowerFiltration W (by omega))

end EigenspaceFiltrations

section BidiagonalFiltrationAndSymmetry

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- For a bidiagonal pair ordering of diameter `d`, `range ((A' * A - A * A') ^ d) = W d`. -/
theorem IsBidiagonalPairOrdering.range_pow_lie_eq_last {A A' : Module.End K V} {d D : ℕ}
    {W : Fin (d + 1) → Submodule K V} {W' : Fin (D + 1) → Submodule K V}
    {θ : Fin (d + 1) → K} {θ' : Fin (D + 1) → K} (h : IsBidiagonalPairOrdering A A' W W' θ θ') :
    LinearMap.range ((A' * A - A * A') ^ d) = W ⟨d, Nat.lt_succ_self d⟩ := by
  let C : Module.End K V := A' * A - A * A'
  have hbij := h.2.2.2.2.1 0 (by simp)
  simp only [Fin.val_zero, mul_zero, tsub_zero] at hbij
  refine le_antisymm ?_ fun y hy ↦ let ⟨x, _, hxy⟩ := hbij.surjOn hy; ⟨x, hxy⟩
  rintro _ ⟨v, rfl⟩
  refine Submodule.iSup_induction (motive := fun x ↦ (C ^ d) x ∈ W ⟨d, Nat.lt_succ_self d⟩)
    W (h.1.2.2.2.symm ▸ Submodule.mem_top) (fun i x hx ↦ ?_) (by simp)
    fun _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | _
  · obtain rfl : i = 0 := Fin.ext hi0; exact hbij.mapsTo hx
  · have hmap := (pow_lie_mem_subAt_add h.1 h.2.2.1 i d) (Submodule.mem_map_of_mem hx)
    rw [subAt_gt W (by omega), Submodule.mem_bot] at hmap
    exact (show (C ^ d) x = 0 from hmap) ▸ Submodule.zero_mem _

/-- For a bidiagonal pair ordering of diameter `d`,
`ker ((A' * A - A * A') ^ d) = upperFiltration W 1`. -/
theorem IsBidiagonalPairOrdering.ker_pow_lie_eq_upperFiltration_one
    {A A' : Module.End K V} {d D : ℕ}
    {W : Fin (d + 1) → Submodule K V} {W' : Fin (D + 1) → Submodule K V}
    {θ : Fin (d + 1) → K} {θ' : Fin (D + 1) → K} (h : IsBidiagonalPairOrdering A A' W W' θ θ') :
    LinearMap.ker ((A' * A - A * A') ^ d) = upperFiltration W 1 := by
  let C : Module.End K V := A' * A - A * A'
  have hle_ker : upperFiltration W 1 ≤ LinearMap.ker (C ^ d) := iSup₂_le fun j hj x hx ↦ by
    have hmap := (pow_lie_mem_subAt_add h.1 h.2.2.1 j d) (Submodule.mem_map_of_mem hx)
    rwa [subAt_gt W (by omega), Submodule.mem_bot] at hmap
  have hdisj : Disjoint (W 0) (LinearMap.ker (C ^ d)) := disjoint_iff.mpr <| eq_bot_iff.mpr <| by
    rintro x ⟨hxW, hxker⟩
    have hbij := h.2.2.2.2.1 0 (by simp); simp only [Fin.val_zero, mul_zero, tsub_zero] at hbij
    exact hbij.injOn hxW (W 0).zero_mem ((hxker : (C ^ d) x = 0).trans (map_zero _).symm)
  refine le_antisymm (fun x hx ↦ ?_) hle_ker
  have hxtop : x ∈ W 0 ⊔ upperFiltration W (((0 : Fin (d + 1)) : ℤ) + 1) := by
    rw [sup_upperFiltration_succ, Fin.val_zero, Int.ofNat_zero,
      h.1.upperFiltration_le_zero le_rfl]; exact Submodule.mem_top
  rcases Submodule.mem_sup.mp hxtop with ⟨w, hw, u, hu, hwu⟩
  have hw0 : w = 0 := Submodule.disjoint_def.mp hdisj w hw <| LinearMap.mem_ker.mpr <| by
    rw [show w = x - u by rw [← hwu]; abel, map_sub, LinearMap.mem_ker.mp hx,
      LinearMap.mem_ker.mp (hle_ker (by simpa using hu)), sub_zero]
  rwa [← hwu, hw0, zero_add]

private lemma range_neg_pow_eq (C : Module.End K V) (d : ℕ) :
    LinearMap.range ((-C) ^ d) = LinearMap.range (C ^ d) := by
  rw [← neg_one_smul K C, smul_pow]; have hne : ((-1 : K) ^ d) ≠ 0 := by simp
  exact le_antisymm
    (fun _ ⟨x, hx⟩ ↦ ⟨((-1 : K) ^ d) • x, by simp [← hx, map_smul]⟩)
    fun _ ⟨x, hx⟩ ↦ ⟨((-1 : K) ^ d)⁻¹ • x, by simp [← hx, map_smul, smul_smul, hne]⟩

private lemma ker_neg_pow_eq (C : Module.End K V) (d : ℕ) :
    LinearMap.ker ((-C) ^ d) = LinearMap.ker (C ^ d) := by
  rw [← neg_one_smul K C, smul_pow]; ext x; simp [LinearMap.mem_ker]

private lemma upperFiltration_one_eq {A A' : Module.End K V} {d : ℕ}
    {W W' : Fin (d + 1) → Submodule K V} {θ θ' : Fin (d + 1) → K}
    (h : IsBidiagonalPairOrdering A A' W W' θ θ') :
    upperFiltration W 1 = upperFiltration W' 1 := by
  rw [← h.ker_pow_lie_eq_upperFiltration_one, ← h.symm.ker_pow_lie_eq_upperFiltration_one,
    ← neg_sub (A' * A) (A * A'), ker_neg_pow_eq]

private lemma last_sub_eq_aux {A A' : Module.End K V} {d : ℕ}
    {W W' : Fin (d + 1) → Submodule K V} {θ θ' : Fin (d + 1) → K}
    (h : IsBidiagonalPairOrdering A A' W W' θ θ') :
    W ⟨d, Nat.lt_succ_self d⟩ = W' ⟨d, Nat.lt_succ_self d⟩ := by
  rw [← h.range_pow_lie_eq_last, ← h.symm.range_pow_lie_eq_last,
    ← neg_sub (A' * A) (A * A'), range_neg_pow_eq]

private lemma eigenspaceOrdering_stabilizes_upper {A : Module.End K V} {d : ℕ}
    {W : Fin (d + 1) → Submodule K V} {θ : Fin (d + 1) → K}
    (h : IsEigenspaceOrdering A W θ) (k : ℤ) :
    ∀ u ∈ upperFiltration W k, A u ∈ upperFiltration W k := fun u hu ↦
  upperFiltration_induction (motive := fun z ↦ A z ∈ upperFiltration W k) W hu
    (fun _ hj _ hx ↦ by
      rw [h.apply_mem hx]; exact (upperFiltration W k).smul_mem _ (le_upperFiltration W hj hx))
    (by simp) fun _ _ hx hy ↦ by rw [map_add]; exact (upperFiltration W k).add_mem hx hy

private def quotEnd {U S : Submodule K V} (A : Module.End K V)
    (hAU : ∀ u ∈ U, A u ∈ U) (hAS : ∀ s ∈ S, A s ∈ S) : Module.End K (↥U ⧸ S.comap U.subtype) :=
  (S.comap U.subtype).mapQ (S.comap U.subtype) (A.restrict hAU) fun ⟨u, _⟩ hsu ↦ hAS u hsu

private lemma quotEnd_mkQ {U S : Submodule K V} (A : Module.End K V)
    (hAU : ∀ u ∈ U, A u ∈ U) (hAS : ∀ s ∈ S, A s ∈ S) (u : ↥U) :
    quotEnd A hAU hAS ((S.comap U.subtype).mkQ u) =
      (S.comap U.subtype).mkQ ⟨A u.1, hAU u.1 u.2⟩ := by
  change (S.comap U.subtype).mapQ _ _ _ (Submodule.Quotient.mk u) = _
  rw [Submodule.mapQ_apply]; rfl

private def quotSub {d' : ℕ} (U S : Submodule K V) (W : Fin (d' + 3) → Submodule K V)
    (i : Fin (d' + 1)) : Submodule K (↥U ⧸ S.comap U.subtype) :=
  ((W ⟨(i : ℕ) + 1, by omega⟩).comap U.subtype).map (S.comap U.subtype).mkQ

private lemma mem_upperFiltration_iff_mkQ {d' : ℕ} {U S : Submodule K V}
    {W₀ : Fin (d' + 3) → Submodule K V} (hU₀ : upperFiltration W₀ 1 = U)
    (hS₀ : W₀ ⟨d' + 2, Nat.lt_succ_self (d' + 2)⟩ = S) {k : ℤ} (hk1 : 1 ≤ k)
    (hkd : k ≤ d' + 2) (u : ↥U) :
    u.1 ∈ upperFiltration W₀ k ↔
      (S.comap U.subtype).mkQ u ∈ upperFiltration (quotSub U S W₀) (k - 1) := by
  let S_U := S.comap U.subtype; let q := S_U.mkQ; let W₀bar := quotSub U S W₀
  let M : Submodule K ↥U := ⨆ (i : Fin (d' + 1)) (_ : k - 1 ≤ (i : ℤ)),
    (W₀ ⟨(i : ℕ) + 1, by omega⟩).comap U.subtype
  have hMmap : M.map q = upperFiltration W₀bar (k - 1) := by
    simp only [M, W₀bar, quotSub, upperFiltration_def, Submodule.map_iSup, q, S_U]
  constructor
  · intro hu
    refine (upperFiltration_induction (motive := fun z ↦
      ∃ hv : z ∈ U, q ⟨z, hv⟩ ∈ upperFiltration W₀bar (k - 1)) W₀ hu (fun j hj y hy ↦ ?_)
      ⟨U.zero_mem, by change q 0 ∈ _; simp⟩ fun a b ⟨ha, hqa⟩ ⟨hb, hqb⟩ ↦ ⟨U.add_mem ha hb, by
        rw [show (⟨a + b, U.add_mem ha hb⟩ : ↥U) = ⟨a, ha⟩ + ⟨b, hb⟩ from rfl, map_add]
        exact Submodule.add_mem _ hqa hqb⟩).2
    have hyU : y ∈ U := hU₀ ▸ le_upperFiltration W₀ (by omega) hy
    by_cases hjd : (j : ℕ) = d' + 2
    · have hyS : y ∈ S := hS₀ ▸ ((Fin.ext hjd : j = ⟨d' + 2, _⟩) ▸ hy)
      have hq0 : q ⟨y, hyU⟩ = 0 := by rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact hyS
      exact ⟨hyU, hq0 ▸ Submodule.zero_mem _⟩
    · let i : Fin (d' + 1) := ⟨(j : ℕ) - 1, by omega⟩
      have hi_val : (i : ℕ) = (j : ℕ) - 1 := rfl
      refine ⟨hyU, le_upperFiltration W₀bar (j := i) (by rw [hi_val]; omega)
        (Submodule.mem_map.mpr ⟨⟨y, hyU⟩, (Fin.ext (by change (j : ℕ) = (i : ℕ) + 1; omega) :
          j = ⟨(i : ℕ) + 1, by omega⟩) ▸ hy, rfl⟩)⟩
  · intro hqu; rw [← hMmap] at hqu
    rcases Submodule.mem_map.mp hqu with ⟨z, hzM, hqz⟩
    have hMle : M ≤ (upperFiltration W₀ k).comap U.subtype :=
      iSup₂_le fun i hi y hy ↦ le_upperFiltration W₀ (by simp; omega) hy
    have hsubS : u.1 - z.1 ∈ S := by
      change u - z ∈ S_U; rw [← Submodule.ker_mkQ S_U, LinearMap.mem_ker, map_sub, hqz, sub_self]
    rw [show u.1 = (u.1 - z.1) + z.1 by abel]
    exact (upperFiltration W₀ k).add_mem ((hS₀ ▸ le_upperFiltration W₀ (by simp; omega)) hsubS)
      (hMle hzM)

private lemma quotient_isEigenspaceOrdering {A : Module.End K V} {d' : ℕ}
    {W : Fin (d' + 3) → Submodule K V} {θ : Fin (d' + 3) → K}
    (hA : IsEigenspaceOrdering A W θ) {U S : Submodule K V} (hU : U = upperFiltration W 1)
    (hS : S = W ⟨d' + 2, Nat.lt_succ_self (d' + 2)⟩)
    (hAU : ∀ u ∈ U, A u ∈ U) (hAS : ∀ s ∈ S, A s ∈ S) :
    IsEigenspaceOrdering (quotEnd (U := U) (S := S) A hAU hAS) (quotSub U S W)
      (fun i : Fin (d' + 1) ↦ θ ⟨(i : ℕ) + 1, by omega⟩) := by
  let S_U := S.comap U.subtype; let Ā := quotEnd (U := U) (S := S) A hAU hAS
  let Wbar := quotSub U S W; let θbar : Fin (d' + 1) → K := fun i ↦ θ ⟨(i : ℕ) + 1, by omega⟩
  have hW_le_U : ∀ i : Fin (d' + 1), W ⟨(i : ℕ) + 1, by omega⟩ ≤ U := fun i ↦
    hU ▸ le_upperFiltration W (by simp)
  have hθinj : Function.Injective θbar := fun i j hij ↦
    Fin.ext (by simpa [θbar] using congrArg Fin.val (hA.1 hij))
  have hne : ∀ i : Fin (d' + 1), Wbar i ≠ ⊥ := fun i hbot ↦ by
    obtain ⟨v, hv, hv0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (hA.2.2.1 ⟨(i : ℕ) + 1, by omega⟩)
    have hmem : S_U.mkQ ⟨v, hW_le_U i hv⟩ ∈ Wbar i := Submodule.mem_map.mpr ⟨⟨v, _⟩, hv, rfl⟩
    rw [hbot, Submodule.mem_bot, ← LinearMap.mem_ker, Submodule.ker_mkQ] at hmem
    have hdisj : Disjoint (W ⟨(i : ℕ) + 1, by omega⟩) (W ⟨d' + 2, Nat.lt_succ_self (d' + 2)⟩) :=
      hA.isDecomposition.iSupIndep.pairwiseDisjoint (by simp [Fin.ext_iff]; omega)
    exact hv0 (Submodule.disjoint_def.mp hdisj v hv (hS ▸ (hmem : v ∈ S)))
  have hsup : ⨆ i : Fin (d' + 1), Wbar i = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective S_U x
    have hm := (mem_upperFiltration_iff_mkQ hU.symm hS.symm (k := 1) le_rfl (by omega) u).mp
      (hU ▸ u.2)
    rwa [show (1 : ℤ) - 1 = 0 from rfl, upperFiltration_le_zero _ le_rfl] at hm
  have hle_eig : ∀ i : Fin (d' + 1), Wbar i ≤ Ā.eigenspace (θbar i) := fun i x hx ↦ by
    rcases Submodule.mem_map.mp hx with ⟨u, hu, rfl⟩
    rw [mem_eigenspace_iff, quotEnd_mkQ, show (⟨A u.1, hAU u.1 u.2⟩ : ↥U) = θbar i • u from
      Subtype.ext (hA.apply_mem hu), map_smul]
  refine ⟨hθinj, fun i ↦ le_antisymm (hle_eig i) fun x hx ↦ ?_, hne, hsup⟩
  have hsp : Wbar i ⊔ ⨆ k ∈ {k : Fin (d' + 1) | k ≠ i}, Wbar k = ⊤ :=
    le_antisymm le_top <| hsup ▸ iSup_le fun k ↦ if hki : k = i then hki ▸ le_sup_left
      else le_sup_of_le_right (le_iSup₂ (f := fun k (_ : k ≠ i) ↦ Wbar k) k hki)
  rcases Submodule.mem_sup.mp (hsp ▸ Submodule.mem_top : x ∈ _) with ⟨y, hy, z, hz, hyz⟩
  have hzeig : z ∈ Ā.eigenspace (θbar i) := by
    rw [show z = x - y by rw [← hyz]; abel]; exact Submodule.sub_mem _ hx (hle_eig i hy)
  have hzother : z ∈ ⨆ k ∈ {k : Fin (d' + 1) | k ≠ i}, Ā.eigenspace (θbar k) :=
    (iSup₂_le fun k hk ↦ (hle_eig k).trans
      (le_iSup₂ (f := fun k (_ : k ≠ i) ↦ Ā.eigenspace (θbar k)) k hk)) hz
  have hdisj : Disjoint (Ā.eigenspace (θbar i))
      (⨆ k ∈ {k : Fin (d' + 1) | k ≠ i}, Ā.eigenspace (θbar k)) :=
    (Ā.eigenspaces_iSupIndep.comp hθinj).disjoint_biSup (by simp)
  rwa [← hyz, Submodule.disjoint_def.mp hdisj z hzeig hzother, add_zero]

private lemma quotient_mapsTo_succ {A' : Module.End K V} {d' : ℕ}
    {W : Fin (d' + 3) → Submodule K V}
    (hmaps : ∀ j : Fin (d' + 3), (W j).map A' ≤ W j ⊔ subAt W ((j : ℤ) + 1))
    {U S : Submodule K V} (hU : U = upperFiltration W 1)
    (hS : S = W ⟨d' + 2, Nat.lt_succ_self (d' + 2)⟩)
    (hA'U : ∀ u ∈ U, A' u ∈ U) (hA'S : ∀ s ∈ S, A' s ∈ S) :
    ∀ i : Fin (d' + 1), (quotSub U S W i).map (quotEnd (U := U) (S := S) A' hA'U hA'S) ≤
      quotSub U S W i ⊔ subAt (quotSub U S W) ((i : ℤ) + 1) := by
  let q := (S.comap U.subtype).mkQ; let Wbar := quotSub U S W; intro i y hy
  rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
  rcases Submodule.mem_map.mp hx with ⟨u, hu, rfl⟩; rw [quotEnd_mkQ]
  have hmem : A' u.1 ∈ W ⟨(i : ℕ) + 1, by omega⟩ ⊔ subAt W (((i : ℕ) + 1 : ℤ) + 1) :=
    hmaps ⟨(i : ℕ) + 1, by omega⟩ (Submodule.mem_map_of_mem hu)
  rw [show (((i : ℕ) + 1 : ℤ) + 1) = (((i : ℕ) + 2 : ℕ) : ℤ) by omega,
    subAt_natCast W (show (i : ℕ) + 2 ≤ d' + 2 by omega)] at hmem
  rcases Submodule.mem_sup.mp hmem with ⟨w₀, hw₀, w₁, hw₁, hwsum⟩
  have hw₀U : w₀ ∈ U := hU ▸ le_upperFiltration W (by dsimp; omega) hw₀
  have hw₁U : w₁ ∈ U := hU ▸ le_upperFiltration W (by dsimp; omega) hw₁
  rw [show (⟨A' u.1, hA'U u.1 u.2⟩ : ↥U) = ⟨w₀, hw₀U⟩ + ⟨w₁, hw₁U⟩ from Subtype.ext hwsum.symm,
    map_add]
  have hq₀ : q ⟨w₀, hw₀U⟩ ∈ Wbar i := Submodule.mem_map.mpr ⟨⟨w₀, hw₀U⟩, hw₀, rfl⟩
  by_cases hi : (i : ℕ) < d'
  · have hsubbar : subAt Wbar ((i : ℤ) + 1) = Wbar ⟨(i : ℕ) + 1, by omega⟩ := by
      simpa [Nat.cast_add, Nat.cast_one] using subAt_natCast Wbar (show (i : ℕ) + 1 ≤ d' by omega)
    exact Submodule.add_mem _ (Submodule.mem_sup_left hq₀)
      (Submodule.mem_sup_right (hsubbar ▸ Submodule.mem_map.mpr ⟨⟨w₁, hw₁U⟩, hw₁, rfl⟩))
  · have hw₁S : w₁ ∈ S := hS ▸ ((Fin.ext (by dsimp; omega) :
      (⟨(i : ℕ) + 2, by omega⟩ : Fin (d' + 3)) = ⟨d' + 2, Nat.lt_succ_self (d' + 2)⟩) ▸ hw₁)
    have hq₁0 : q ⟨w₁, hw₁U⟩ = 0 := by rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact hw₁S
    rw [hq₁0, add_zero]; exact Submodule.mem_sup_left hq₀

private lemma quotient_bijOn_pow_lie {A A' : Module.End K V} {d' : ℕ}
    {W : Fin (d' + 3) → Submodule K V} {θ : Fin (d' + 3) → K}
    (hA : IsEigenspaceOrdering A W θ)
    (hbij : ∀ i : Fin (d' + 3), 2 * (i : ℕ) ≤ d' + 2 →
      Set.BijOn (⇑((A' * A - A * A') ^ (d' + 2 - 2 * (i : ℕ))))
        (W i : Set V) (W ⟨d' + 2 - i, by omega⟩ : Set V))
    {U S : Submodule K V} (hU : U = upperFiltration W 1)
    (hS : S = W ⟨d' + 2, Nat.lt_succ_self (d' + 2)⟩)
    (hAU : ∀ u ∈ U, A u ∈ U) (hA'U : ∀ u ∈ U, A' u ∈ U)
    (hAS : ∀ s ∈ S, A s ∈ S) (hA'S : ∀ s ∈ S, A' s ∈ S) :
    let Ā := quotEnd (U := U) (S := S) A hAU hAS
    let Ā' := quotEnd (U := U) (S := S) A' hA'U hA'S
    let Wbar := quotSub U S W
    ∀ i : Fin (d' + 1), 2 * (i : ℕ) ≤ d' →
      Set.BijOn (⇑((Ā' * Ā - Ā * Ā') ^ (d' - 2 * (i : ℕ))))
        (Wbar i : Set (↥U ⧸ S.comap U.subtype))
        (Wbar ⟨d' - i, by omega⟩ : Set (↥U ⧸ S.comap U.subtype)) := by
  intro Ā Ā' Wbar i hi; let q := (S.comap U.subtype).mkQ
  let C : Module.End K V := A' * A - A * A'; let Cbar := Ā' * Ā - Ā * Ā'
  have hCU : ∀ u ∈ U, C u ∈ U := fun u hu ↦ U.sub_mem (hA'U _ (hAU u hu)) (hAU _ (hA'U u hu))
  have hCpowU : ∀ k u, u ∈ U → (C ^ k) u ∈ U := Nat.rec (fun _ h ↦ by simpa using h)
    fun k ih u hu ↦ by rw [pow_succ', mul_apply_eq_comp]; exact hCU _ (ih u hu)
  have hCbar_mk : ∀ u : ↥U, Cbar (q u) = q ⟨C u.1, hCU u.1 u.2⟩ := fun u ↦ by
    change (Ā' * Ā - Ā * Ā') (q u) = _; rw [LinearMap.sub_apply, mul_apply_eq_comp,
      mul_apply_eq_comp, quotEnd_mkQ, quotEnd_mkQ, quotEnd_mkQ, quotEnd_mkQ, ← map_sub]; rfl
  have hCbar_pow_mk : ∀ (k : ℕ) (u : ↥U),
      (Cbar ^ k) (q u) = q ⟨(C ^ k) u.1, hCpowU k u.1 u.2⟩ := Nat.rec (fun u ↦ by simp)
    fun k ih u ↦ by
      rw [pow_succ', mul_apply_eq_comp, ih, hCbar_mk]
      exact congrArg q (Subtype.ext (show C ((C ^ k) u.1) = (C ^ (k + 1)) u.1 by
        rw [pow_succ', mul_apply_eq_comp]))
  let j : Fin (d' + 3) := ⟨(i : ℕ) + 1, by omega⟩
  have hbij_j := hbij j (by simp [j]; omega)
  rw [show d' + 2 - 2 * (j : ℕ) = d' - 2 * (i : ℕ) by simp [j]; omega,
    show (⟨d' + 2 - (j : ℕ), by omega⟩ : Fin (d' + 3)) =
      ⟨(⟨d' - (i : ℕ), by omega⟩ : Fin (d' + 1)).1 + 1, by omega⟩ by ext; simp [j]; omega]
    at hbij_j
  refine ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ heq ↦ ?_, fun y hy ↦ ?_⟩
  · rcases Submodule.mem_map.mp hx with ⟨u, hu, rfl⟩; rw [hCbar_pow_mk]
    exact Submodule.mem_map.mpr ⟨⟨_, hCpowU _ u.1 u.2⟩, hbij_j.mapsTo hu, rfl⟩
  · rcases Submodule.mem_map.mp ((Wbar i).sub_mem hx₁ hx₂) with ⟨u, hu, huq⟩
    have hzero : (Cbar ^ (d' - 2 * (i : ℕ))) (q u) = 0 := by rw [huq, map_sub, heq, sub_self]
    rw [hCbar_pow_mk, ← LinearMap.mem_ker, Submodule.ker_mkQ] at hzero
    have hC0 : (C ^ (d' - 2 * (i : ℕ))) u.1 = 0 := Submodule.disjoint_def.mp
      (hA.isDecomposition.iSupIndep.pairwiseDisjoint (by simp [Fin.ext_iff]; omega))
      _ (hbij_j.mapsTo hu) (hS ▸ hzero)
    have hu_sub : u = 0 :=
      Subtype.ext (hbij_j.injOn hu (W j).zero_mem (hC0.trans (map_zero _).symm))
    rw [hu_sub, map_zero] at huq; exact sub_eq_zero.mp huq.symm
  · rcases Submodule.mem_map.mp hy with ⟨v, hv, rfl⟩
    obtain ⟨w, hw, hCw⟩ := hbij_j.surjOn hv
    have hwU : w ∈ U := hU ▸ le_upperFiltration W (by simp [j]) hw
    exact ⟨q ⟨w, hwU⟩, Submodule.mem_map.mpr ⟨⟨w, hwU⟩, hw, rfl⟩,
      by rw [hCbar_pow_mk]; exact congrArg q (Subtype.ext hCw)⟩

private lemma upperFiltration_eq_aux :
    ∀ (d : ℕ) {V : Type*} [AddCommGroup V] [Module K V]
      (A A' : Module.End K V) (W W' : Fin (d + 1) → Submodule K V) (θ θ' : Fin (d + 1) → K),
      IsBidiagonalPairOrdering A A' W W' θ θ' →
      ∀ k : ℤ, upperFiltration W k = upperFiltration W' k
  | 0, V, _, _, A, A', W, W', θ, θ', h, k => by
    by_cases hk : k ≤ 0
    · rw [h.1.upperFiltration_le_zero hk, h.2.1.upperFiltration_le_zero hk]
    · rw [upperFiltration_gt W (by omega), upperFiltration_gt W' (by omega)]
  | 1, V, _, _, A, A', W, W', θ, θ', h, k => by
    rcases lt_trichotomy k 1 with hk | rfl | hk
    · rw [h.1.upperFiltration_le_zero (by omega), h.2.1.upperFiltration_le_zero (by omega)]
    · exact upperFiltration_one_eq h
    · exact (upperFiltration_gt W hk).trans (upperFiltration_gt W' hk).symm
  | d' + 2, V, _, _, A, A', W, W', θ, θ', h, k => by
    let U : Submodule K V := upperFiltration W 1
    let S : Submodule K V := W ⟨d' + 2, Nat.lt_succ_self (d' + 2)⟩
    have hUeq : U = upperFiltration W' 1 := upperFiltration_one_eq h
    have hSeq : S = W' ⟨d' + 2, Nat.lt_succ_self (d' + 2)⟩ := last_sub_eq_aux h
    have hAU : ∀ u ∈ U, A u ∈ U := eigenspaceOrdering_stabilizes_upper h.1 1
    have hA'U : ∀ u ∈ U, A' u ∈ U := fun u hu ↦
      hUeq.symm ▸ eigenspaceOrdering_stabilizes_upper h.2.1 1 u (hUeq ▸ hu)
    have hAS : ∀ s ∈ S, A s ∈ S := fun s hs ↦ by rw [h.1.apply_mem hs]; exact S.smul_mem _ hs
    have hA'S : ∀ s ∈ S, A' s ∈ S := fun s hs ↦ by
      rw [hSeq] at hs ⊢; rw [h.2.1.apply_mem hs]; exact (W' _).smul_mem _ hs
    have hIH := upperFiltration_eq_aux d' (quotEnd (U := U) (S := S) A hAU hAS)
      (quotEnd (U := U) (S := S) A' hA'U hA'S) (quotSub U S W) (quotSub U S W')
      (fun i ↦ θ ⟨(i : ℕ) + 1, by omega⟩) (fun i ↦ θ' ⟨(i : ℕ) + 1, by omega⟩)
      ⟨quotient_isEigenspaceOrdering h.1 rfl rfl hAU hAS,
        quotient_isEigenspaceOrdering h.2.1 hUeq hSeq hA'U hA'S,
        quotient_mapsTo_succ h.2.2.1 rfl rfl hA'U hA'S,
        quotient_mapsTo_succ h.2.2.2.1 hUeq hSeq hAU hAS,
        quotient_bijOn_pow_lie h.1 h.2.2.2.2.1 rfl rfl hAU hA'U hAS hA'S,
        quotient_bijOn_pow_lie h.2.1 h.2.2.2.2.2 hUeq hSeq hA'U hAU hA'S hAS⟩
    by_cases hk0 : k ≤ 0
    · rw [h.1.upperFiltration_le_zero hk0, h.2.1.upperFiltration_le_zero hk0]
    · by_cases hk1 : k = 1
      · subst hk1; exact hUeq
      · by_cases hkd : ((d' + 2 : ℕ) : ℤ) < k
        · rw [upperFiltration_gt W hkd, upperFiltration_gt W' hkd]
        · have hL : upperFiltration W k ≤ U := upperFiltration_antitone W (by omega)
          have hR : upperFiltration W' k ≤ U := hUeq ▸ upperFiltration_antitone W' (by omega)
          have hiff (x : ↥U) : x.1 ∈ upperFiltration W k ↔ x.1 ∈ upperFiltration W' k := by
            rw [mem_upperFiltration_iff_mkQ rfl rfl (by omega) (by omega) x, hIH (k - 1),
              ← mem_upperFiltration_iff_mkQ hUeq.symm hSeq.symm (by omega) (by omega) x]
          ext v; exact ⟨fun hv ↦ (hiff ⟨v, hL hv⟩).mp hv, fun hv ↦ (hiff ⟨v, hR hv⟩).mpr hv⟩

/-- Equality of upper filtrations `upperFiltration W k = upperFiltration W' k` (for arbitrary
`V`). -/
theorem IsBidiagonalPairOrdering.upperFiltration_eq {A A' : Module.End K V} {d D : ℕ}
    {W : Fin (d + 1) → Submodule K V} {W' : Fin (D + 1) → Submodule K V}
    {θ : Fin (d + 1) → K} {θ' : Fin (D + 1) → K}
    (h : IsBidiagonalPairOrdering A A' W W' θ θ') (k : ℤ) :
    upperFiltration W k = upperFiltration W' k := by
  obtain rfl := h.diam_eq; exact upperFiltration_eq_aux d A A' W W' θ θ' h k

private noncomputable def linearEquivOfBijOn (f : Module.End K V) {S T : Submodule K V}
    (hf : Set.BijOn (⇑f) (S : Set V) (T : Set V)) : ↥S ≃ₗ[K] ↥T :=
  LinearEquiv.ofBijective (f.restrict fun _ hx ↦ hf.mapsTo hx)
    ⟨fun ⟨_, _hx⟩ ⟨_, _hy⟩ hxy ↦ Subtype.ext (hf.injOn _hx _hy (congrArg Subtype.val hxy)),
      fun ⟨_, _hy⟩ ↦ let ⟨x, hx, hfx⟩ := hf.surjOn _hy; ⟨⟨x, hx⟩, Subtype.ext hfx⟩⟩

private noncomputable def eigenspaceEquivUpperQuot {A : Module.End K V} {d : ℕ}
    {W : Fin (d + 1) → Submodule K V} {θ : Fin (d + 1) → K}
    (h : IsEigenspaceOrdering A W θ) (i : Fin (d + 1)) :
    ↥(W i) ≃ₗ[K] ↥(upperFiltration W (i : ℤ)) ⧸
      (upperFiltration W ((i : ℤ) + 1)).comap (upperFiltration W (i : ℤ)).subtype := by
  let U := upperFiltration W (i : ℤ); let U' := upperFiltration W ((i : ℤ) + 1)
  let N := U'.comap U.subtype; have hWi : W i ≤ U := le_upperFiltration W le_rfl
  let φ : ↥(W i) →ₗ[K] (↥U ⧸ N) := N.mkQ.comp (Submodule.inclusion hWi)
  refine LinearEquiv.ofBijective φ ⟨fun x y hxy ↦ sub_eq_zero.mp ?_, fun q ↦ ?_⟩
  · have hx : φ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    exact Subtype.ext (Submodule.disjoint_def.mp
      (disjoint_iff.mpr (h.inf_upperFiltration_succ i)) _ (x - y).2 hx)
  · obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.mkQ_surjective N q
    rcases Submodule.mem_sup.mp (sup_upperFiltration_succ W i ▸ hu : u ∈ W i ⊔ U')
      with ⟨w, hw, u', hu', hwu⟩
    have hu'U : u' ∈ U := (show u' = u - w by rw [← hwu]; abel) ▸ U.sub_mem hu (hWi hw)
    refine ⟨⟨w, hw⟩, (sub_eq_zero.mp ?_).symm⟩
    change N.mkQ ⟨u, hu⟩ - N.mkQ ⟨w, hWi hw⟩ = 0
    rw [← map_sub, show (⟨u, hu⟩ : ↥U) - ⟨w, hWi hw⟩ = ⟨u', hu'U⟩ from
      Subtype.ext (by dsimp; rw [← hwu]; abel), ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact hu'

/-- Opposite eigenspaces `W i` and `W (Fin.rev i)` are linearly isomorphic (for arbitrary `V`). -/
theorem IsBidiagonalPairOrdering.nonempty_linearEquiv_rev {A A' : Module.End K V} {d D : ℕ}
    {W : Fin (d + 1) → Submodule K V} {W' : Fin (D + 1) → Submodule K V}
    {θ : Fin (d + 1) → K} {θ' : Fin (D + 1) → K}
    (h : IsBidiagonalPairOrdering A A' W W' θ θ') (i : Fin (d + 1)) :
    Nonempty (↥(W i) ≃ₗ[K] ↥(W (Fin.rev i))) := by
  by_cases hi : 2 * (i : ℕ) ≤ d
  · have hbij := h.2.2.2.2.1 i hi
    rw [show (⟨d - (i : ℕ), by omega⟩ : Fin (d + 1)) = Fin.rev i by ext; simp [Fin.val_rev]]
      at hbij
    exact ⟨linearEquivOfBijOn _ hbij⟩
  · have hbij := h.2.2.2.2.1 (Fin.rev i) (by simp only [Fin.val_rev]; omega)
    rw [show (⟨d - ((Fin.rev i : Fin (d + 1)) : ℕ), by omega⟩ : Fin (d + 1)) = i by
      ext; simp [Fin.val_rev]; omega] at hbij
    exact ⟨(linearEquivOfBijOn _ hbij).symm⟩

/-- Corresponding eigenspaces `W i` and `W' i` are linearly isomorphic (for arbitrary `V`). -/
theorem IsBidiagonalPairOrdering.nonempty_linearEquiv_right {A A' : Module.End K V} {d : ℕ}
    {W W' : Fin (d + 1) → Submodule K V} {θ θ' : Fin (d + 1) → K}
    (h : IsBidiagonalPairOrdering A A' W W' θ θ') (i : Fin (d + 1)) :
    Nonempty (↥(W i) ≃ₗ[K] ↥(W' i)) := by
  have h1 := h.upperFiltration_eq (i : ℤ); have h2 := h.upperFiltration_eq ((i : ℤ) + 1)
  let e1 := eigenspaceEquivUpperQuot h.1 i; let e2 := eigenspaceEquivUpperQuot h.2.1 i
  rw [h1, h2] at e1; exact ⟨e1.trans e2.symm⟩

/-- Dimension symmetry `finrank (W i) = finrank (W (Fin.rev i))` (Funk-Neubauer 2013, Lemma 2.7). -/
theorem IsBidiagonalPairOrdering.finrank_eq_finrank_rev {A A' : Module.End K V} {d D : ℕ}
    {W : Fin (d + 1) → Submodule K V} {W' : Fin (D + 1) → Submodule K V}
    {θ : Fin (d + 1) → K} {θ' : Fin (D + 1) → K}
    (h : IsBidiagonalPairOrdering A A' W W' θ θ') (i : Fin (d + 1)) :
    _root_.Module.finrank K ↥(W i) = _root_.Module.finrank K ↥(W (Fin.rev i)) :=
  let ⟨e⟩ := h.nonempty_linearEquiv_rev i; e.finrank_eq

/-- Corresponding eigenspace dimension equality `finrank (W i) = finrank (W' i)`
(Funk-Neubauer 2013, Lemma 2.7). -/
theorem IsBidiagonalPairOrdering.finrank_eq_finrank_right {A A' : Module.End K V} {d : ℕ}
    {W W' : Fin (d + 1) → Submodule K V} {θ θ' : Fin (d + 1) → K}
    (h : IsBidiagonalPairOrdering A A' W W' θ θ') (i : Fin (d + 1)) :
    _root_.Module.finrank K ↥(W i) = _root_.Module.finrank K ↥(W' i) :=
  let ⟨e⟩ := h.nonempty_linearEquiv_right i; e.finrank_eq

/-- Combined eigenspace dimension symmetry `finrank (W i) = finrank (W' (Fin.rev i))`
(Funk-Neubauer 2013, Lemma 2.7). -/
theorem IsBidiagonalPairOrdering.finrank_eq_finrank_right_rev {A A' : Module.End K V} {d : ℕ}
    {W W' : Fin (d + 1) → Submodule K V} {θ θ' : Fin (d + 1) → K}
    (h : IsBidiagonalPairOrdering A A' W W' θ θ') (i : Fin (d + 1)) :
    _root_.Module.finrank K ↥(W i) = _root_.Module.finrank K ↥(W' (Fin.rev i)) :=
  (h.finrank_eq_finrank_rev i).trans (h.finrank_eq_finrank_right (Fin.rev i))
end BidiagonalFiltrationAndSymmetry

end Filtrations

section OneStepAndLemmaTwoFive

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- One-step action and commutator identity: for `(i : ℕ) < d` and `v ∈ W i`,
`(A' - θ' i • 1) v ∈ W ⟨(i : ℕ) + 1, _⟩` and
`(A' * A - A * A') v = (θ i - θ ⟨(i : ℕ) + 1, _⟩) • (A' - θ' i • 1) v`. -/
theorem IsBidiagonalPairOrdering.sub_smul_mem_succ {A A' : Module.End K V} {d : ℕ}
    {W W' : Fin (d + 1) → Submodule K V} {θ θ' : Fin (d + 1) → K}
    (h : IsBidiagonalPairOrdering A A' W W' θ θ')
    {i : Fin (d + 1)} (hi : (i : ℕ) < d) {v : V} (hv : v ∈ W i) :
    (A' - θ' i • (1 : Module.End K V)) v ∈ W ⟨(i : ℕ) + 1, by omega⟩ ∧
      (A' * A - A * A') v =
        (θ i - θ ⟨(i : ℕ) + 1, by omega⟩) • (A' - θ' i • (1 : Module.End K V)) v := by
  let i₁ : Fin (d + 1) := ⟨(i : ℕ) + 1, by omega⟩
  have hvU' : v ∈ upperFiltration W' (i : ℤ) :=
    h.upperFiltration_eq (i : ℤ) ▸ le_upperFiltration W le_rfl hv
  rcases Submodule.mem_sup.mp (sup_upperFiltration_succ W' i ▸ hvU' :
      v ∈ W' i ⊔ upperFiltration W' ((i : ℤ) + 1)) with ⟨w', hw', u', hu', hwu'⟩
  have hact_U : (A' - θ' i • (1 : Module.End K V)) v ∈ upperFiltration W ((i : ℤ) + 1) := by
    rw [h.upperFiltration_eq ((i : ℤ) + 1), ← hwu', map_add,
      show (A' - θ' i • (1 : Module.End K V)) w' = 0 by simp [h.2.1.apply_mem hw'], zero_add]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
    exact (upperFiltration W' ((i : ℤ) + 1)).sub_mem
      (eigenspaceOrdering_stabilizes_upper h.2.1 ((i : ℤ) + 1) u' hu')
      ((upperFiltration W' ((i : ℤ) + 1)).smul_mem (θ' i) hu')
  have hact_bi : (A' - θ' i • (1 : Module.End K V)) v ∈ W i ⊔ W i₁ := by
    have hA'v := h.2.2.1 i (Submodule.mem_map_of_mem hv)
    have hsub : subAt W ((i : ℤ) + 1) = W i₁ := by
      simpa [i₁, Nat.cast_add, Nat.cast_one] using
        subAt_natCast W (show (i : ℕ) + 1 ≤ d by omega)
    rw [hsub] at hA'v
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
    exact (W i ⊔ W i₁).sub_mem hA'v (Submodule.mem_sup_left ((W i).smul_mem (θ' i) hv))
  rcases Submodule.mem_sup.mp hact_bi with ⟨x, hx, y, hy, hxy⟩
  have hxU : x ∈ upperFiltration W ((i : ℤ) + 1) := by
    rw [show x = (A' - θ' i • (1 : Module.End K V)) v - y by rw [← hxy]; abel]
    exact (upperFiltration W ((i : ℤ) + 1)).sub_mem hact_U
      (le_upperFiltration W (by simp [i₁]) hy)
  have hmem_succ : (A' - θ' i • (1 : Module.End K V)) v ∈ W i₁ := by
    have hx0 := Submodule.disjoint_def.mp
      (disjoint_iff.mpr (h.1.inf_upperFiltration_succ i)) x hx hxU
    rwa [← hxy, hx0, zero_add]
  refine ⟨hmem_succ, ?_⟩
  let w : V := (A' - θ' i • (1 : Module.End K V)) v
  have hA'v : A' v = θ' i • v + w := by
    simp only [w, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]; abel
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, h.1.apply_mem hv, map_smul,
    hA'v, map_add, map_smul, h.1.apply_mem hv, h.1.apply_mem hmem_succ, smul_add, smul_smul,
    smul_smul, mul_comm (θ i) (θ' i), sub_smul]
  abel

/-- Boundary one-step identity at `i = d`: `(A' - θ' ⟨d, _⟩ • 1) v = 0` for `v ∈ W ⟨d, _⟩`. -/
theorem IsBidiagonalPairOrdering.mem_succ_of_sub_smul_eq {A A' : Module.End K V} {d : ℕ}
    {W W' : Fin (d + 1) → Submodule K V} {θ θ' : Fin (d + 1) → K}
    (h : IsBidiagonalPairOrdering A A' W W' θ θ') {v : V}
    (hv : v ∈ W ⟨d, Nat.lt_succ_self d⟩) :
    (A' - θ' ⟨d, Nat.lt_succ_self d⟩ • (1 : Module.End K V)) v = 0 := by
  have hlast := h.upperFiltration_eq (d : ℤ)
  rw [upperFiltration_last W, upperFiltration_last W'] at hlast
  simp [h.2.1.apply_mem (hlast ▸ hv : v ∈ W' ⟨d, Nat.lt_succ_self d⟩)]

/-- The commutator `[A', A]` maps `W i` into `W ⟨(i : ℕ) + 1, _⟩` when `(i : ℕ) < d`. -/
theorem IsBidiagonalPairOrdering.mapsTo_lie_succ {A A' : Module.End K V} {d D : ℕ}
    {W : Fin (d + 1) → Submodule K V} {W' : Fin (D + 1) → Submodule K V}
    {θ : Fin (d + 1) → K} {θ' : Fin (D + 1) → K}
    (h : IsBidiagonalPairOrdering A A' W W' θ θ') {i : Fin (d + 1)} (hi : (i : ℕ) < d) :
    Set.MapsTo (⇑(A' * A - A * A')) (W i : Set V) (W ⟨(i : ℕ) + 1, by omega⟩ : Set V) :=
  fun _ hv ↦ (by simpa [Nat.cast_add, Nat.cast_one] using
    subAt_natCast W (show (i : ℕ) + 1 ≤ d by omega) :
      subAt W ((i : ℤ) + 1) = W ⟨(i : ℕ) + 1, by omega⟩) ▸
    lie_mem_subAt_succ_of_mapsTo h.1 h.2.2.1 i (Submodule.mem_map_of_mem hv)

/-- Funk-Neubauer 2013 Lemma 2.5 (injective half): if `2 * (i : ℕ) < d`, then `[A', A]` is
injective on `W i`. -/
theorem IsBidiagonalPairOrdering.injOn_lie_of_two_mul_lt {A A' : Module.End K V} {d D : ℕ}
    {W : Fin (d + 1) → Submodule K V} {W' : Fin (D + 1) → Submodule K V}
    {θ : Fin (d + 1) → K} {θ' : Fin (D + 1) → K}
    (h : IsBidiagonalPairOrdering A A' W W' θ θ') {i : Fin (d + 1)} (hi : 2 * (i : ℕ) < d) :
    Set.InjOn (⇑(A' * A - A * A')) (W i : Set V) := fun x hx y hy hxy ↦ by
  let C : Module.End K V := A' * A - A * A'
  refine (h.2.2.2.2.1 i (Nat.le_of_lt hi)).injOn hx hy ?_
  change (C ^ (d - 2 * (i : ℕ))) x = (C ^ (d - 2 * (i : ℕ))) y
  rw [show d - 2 * (i : ℕ) = (d - 2 * (i : ℕ) - 1) + 1 by omega, pow_succ, mul_apply_eq_comp]
  exact congrArg (⇑(C ^ (d - 2 * (i : ℕ) - 1))) hxy

/-- Funk-Neubauer 2013 Lemma 2.5 (surjective half): if `d ≤ 2 * (i : ℕ)` and `(i : ℕ) < d`, then
`[A', A]` maps `W i` surjectively onto `W ⟨(i : ℕ) + 1, _⟩`. -/
theorem IsBidiagonalPairOrdering.surjOn_lie_of_le_two_mul {A A' : Module.End K V} {d D : ℕ}
    {W : Fin (d + 1) → Submodule K V} {W' : Fin (D + 1) → Submodule K V}
    {θ : Fin (d + 1) → K} {θ' : Fin (D + 1) → K}
    (h : IsBidiagonalPairOrdering A A' W W' θ θ') {i : Fin (d + 1)}
    (hle : d ≤ 2 * (i : ℕ)) (hlt : (i : ℕ) < d) :
    Set.SurjOn (⇑(A' * A - A * A')) (W i : Set V) (W ⟨(i : ℕ) + 1, by omega⟩ : Set V) := by
  let C : Module.End K V := A' * A - A * A'
  let j : Fin (d + 1) := ⟨d - (i : ℕ) - 1, by omega⟩
  have hbij := h.2.2.2.2.1 j (by simp [j]; omega)
  rw [show (⟨d - (j : ℕ), by omega⟩ : Fin (d + 1)) = ⟨(i : ℕ) + 1, by omega⟩ by
    ext; simp [j]; omega] at hbij
  intro y hy; obtain ⟨z, hz, hCzy⟩ := hbij.surjOn hy
  change (C ^ (d - 2 * (j : ℕ))) z = y at hCzy
  rw [show d - 2 * (j : ℕ) = (d - 2 * (j : ℕ) - 1) + 1 by simp [j]; omega, pow_succ',
    mul_apply_eq_comp] at hCzy
  have hzmem := (pow_lie_mem_subAt_add h.1 h.2.2.1 j (d - 2 * (j : ℕ) - 1))
    (Submodule.mem_map_of_mem hz)
  rw [show (j : ℤ) + ((d - 2 * (j : ℕ) - 1 : ℕ) : ℤ) = (i : ℤ) by simp [j]; omega, subAt_fin]
    at hzmem
  exact ⟨(C ^ (d - 2 * (j : ℕ) - 1)) z, hzmem, hCzy⟩

end OneStepAndLemmaTwoFive

section SplittingDecomposition

variable {K V : Type*}

/-- Split subspace `splitSubmodule W W' i = lowerFiltration W i ⊓ lowerFiltration W' (d - i)`. -/
def splitSubmodule [CommRing K] [AddCommGroup V] [Module K V] {d : ℕ}
    (W W' : Fin (d + 1) → Submodule K V) (i : Fin (d + 1)) : Submodule K V :=
  lowerFiltration W (i : ℤ) ⊓ lowerFiltration W' ((d : ℤ) - (i : ℤ))

/-- Definitional expansion of `PaperLib.Module.End.splitSubmodule`. -/
theorem splitSubmodule_def [CommRing K] [AddCommGroup V] [Module K V] {d : ℕ}
    (W W' : Fin (d + 1) → Submodule K V) (i : Fin (d + 1)) :
    splitSubmodule W W' i =
      lowerFiltration W (i : ℤ) ⊓ lowerFiltration W' ((d : ℤ) - (i : ℤ)) := by rfl

/-- Swapping `W` and `W'` reverses the indexing of `splitSubmodule`. -/
theorem splitSubmodule_swap [CommRing K] [AddCommGroup V] [Module K V] {d : ℕ}
    (W W' : Fin (d + 1) → Submodule K V) (i : Fin (d + 1)) :
    splitSubmodule W' W i = splitSubmodule W W' (Fin.rev i) := by
  rw [splitSubmodule_def, splitSubmodule_def, inf_comm,
    show ((Fin.rev i : Fin (d + 1)) : ℤ) = (d : ℤ) - (i : ℤ) by simp [Fin.val_rev]; omega,
    sub_sub_cancel]

section SplittingProofs

variable [Field K] [AddCommGroup V] [Module K V]

private def shiftSig {d : ℕ} (θ' : Fin (d + 1) → K) (m : ℕ) : K :=
  if hm : m < d + 1 then θ' ⟨m, hm⟩ else 0

private lemma shiftSig_eq {d : ℕ} (θ' : Fin (d + 1) → K) {m : ℕ} (hm : m < d + 1) :
    shiftSig θ' m = θ' ⟨m, hm⟩ := by simp [shiftSig, hm]

private def shiftProd (X : Module.End K V) (σ : ℕ → K) (a : ℕ) : ℕ → Module.End K V
  | 0 => 1
  | n + 1 => (X - σ (a + n) • (1 : Module.End K V)) * shiftProd X σ a n

private lemma commute_sub_smul_shiftProd (X : Module.End K V) (σ : ℕ → K)
    (c : K) (a n : ℕ) : Commute (X - c • (1 : Module.End K V)) (shiftProd X σ a n) :=
  Nat.rec (Commute.one_right _) (fun _ ih ↦ by
    have h1 : Commute X (1 : Module.End K V) := Commute.one_right X
    exact (((Commute.refl X).sub_right (h1.smul_right _)).sub_left
      ((h1.symm.sub_right ((Commute.one_right 1).smul_right _)).smul_left _)).mul_right ih) n

private lemma commute_shiftProd (X : Module.End K V) (σ : ℕ → K) (a n b k : ℕ) :
    Commute (shiftProd X σ a n) (shiftProd X σ b k) :=
  Nat.rec (Commute.one_left _)
    (fun _ ih ↦ (commute_sub_smul_shiftProd X σ _ b k).mul_left ih) n

private lemma shiftProd_add (X : Module.End K V) (σ : ℕ → K) (a n : ℕ) :
    shiftProd X σ 0 (a + n) = shiftProd X σ a n * shiftProd X σ 0 a := by
  induction n with
  | zero => simp [shiftProd]
  | succ n ih => rw [← add_assoc, shiftProd, shiftProd, ih, mul_assoc, zero_add]

private lemma shiftProd_mem_upper {A' : Module.End K V} {d : ℕ}
    {W' : Fin (d + 1) → Submodule K V} {θ' : Fin (d + 1) → K}
    (hA' : IsEigenspaceOrdering A' W' θ') (σ : ℕ → K) (k : ℤ) (a n : ℕ)
    {y : V} (hy : y ∈ upperFiltration W' k) : (shiftProd A' σ a n) y ∈ upperFiltration W' k := by
  induction n with
  | zero => simpa [shiftProd] using hy
  | succ n ih =>
    rw [shiftProd, mul_apply_eq_comp]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
    exact (upperFiltration W' k).sub_mem (eigenspaceOrdering_stabilizes_upper hA' k _ ih)
      ((upperFiltration W' k).smul_mem _ ih)

private lemma shiftProd_annihilates_lower {A' : Module.End K V} {d : ℕ}
    {W' : Fin (d + 1) → Submodule K V} {θ' : Fin (d + 1) → K}
    (hA' : IsEigenspaceOrdering A' W' θ') (k : ℕ) (hk : k ≤ d + 1) :
    ∀ x ∈ lowerFiltration W' ((k : ℤ) - 1), (shiftProd A' (shiftSig θ') 0 k) x = 0 := by
  have hW : ∀ (m : ℕ), m ≤ d + 1 → ∀ (j : Fin (d + 1)), (j : ℕ) < m →
      ∀ v ∈ W' j, (shiftProd A' (shiftSig θ') 0 m) v = 0 := fun m ↦ by
    induction m with
    | zero => intro _ _ hj; omega
    | succ m ih =>
      intro hm j hj v hv
      rw [shiftProd, zero_add]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · rw [mul_apply_eq_comp, ih (by omega) j hlt v hv, map_zero]
      · obtain rfl : j = ⟨m, hm⟩ := Fin.ext heq
        rw [(commute_sub_smul_shiftProd A' (shiftSig θ') _ 0 m).eq, mul_apply_eq_comp,
          show (A' - shiftSig θ' m • (1 : Module.End K V)) v = 0 by
            simp [shiftSig_eq θ' hm, hA'.apply_mem hv], map_zero]
  exact fun x hx ↦ lowerFiltration_induction (motive := fun z ↦
    (shiftProd A' (shiftSig θ') 0 k) z = 0) W' hx (fun j hj y hy ↦ hW k hk j (by omega) y hy)
    (map_zero _) fun _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero]

private lemma shiftProd_injective_on_upper {A' : Module.End K V} {d : ℕ}
    {W' : Fin (d + 1) → Submodule K V} {θ' : Fin (d + 1) → K}
    (hA' : IsEigenspaceOrdering A' W' θ') (i n : ℕ) (hn : n ≤ i) (hi : i ≤ d)
    {y : V} (hyU : y ∈ upperFiltration W' (i : ℤ))
    (hy0 : (shiftProd A' (shiftSig θ') 0 n) y = 0) : y = 0 := by
  induction n generalizing y with
  | zero => simpa [shiftProd] using hy0
  | succ n ih =>
    rw [shiftProd, zero_add, mul_apply_eq_comp] at hy0
    have hmem_eig : (shiftProd A' (shiftSig θ') 0 n) y ∈ W' ⟨n, by omega⟩ := by
      rw [hA'.2.1 ⟨n, by omega⟩, mem_eigenspace_iff]
      change (A' - shiftSig θ' n • (1 : Module.End K V))
        ((shiftProd A' (shiftSig θ') 0 n) y) = 0 at hy0
      rw [shiftSig_eq θ' (by omega)] at hy0
      exact sub_eq_zero.mp (by simpa only [LinearMap.sub_apply, LinearMap.smul_apply,
        one_apply_eq_self] using hy0)
    have hdisj : Disjoint (W' ⟨n, by omega⟩) (upperFiltration W' (i : ℤ)) := by
      simpa only [upperFiltration_def, Set.mem_ofPred_eq] using
        hA'.isDecomposition.iSupIndep.disjoint_biSup (show (⟨n, by omega⟩ : Fin (d + 1)) ∉
          {j : Fin (d + 1) | (i : ℤ) ≤ (j : ℤ)} by simp; omega)
    exact ih (by omega) hyU (Submodule.disjoint_def.mp hdisj _ hmem_eig
      (shiftProd_mem_upper hA' (shiftSig θ') (i : ℤ) 0 n hyU))

private lemma shiftProd_action_on_W {A A' : Module.End K V} {d : ℕ}
    {W W' : Fin (d + 1) → Submodule K V} {θ θ' : Fin (d + 1) → K}
    (h : IsBidiagonalPairOrdering A A' W W' θ θ') (i n : ℕ) (hin : i + n ≤ d)
    {v : V} (hv : v ∈ W ⟨i, by omega⟩) :
    (shiftProd A' (shiftSig θ') i n) v ∈ W ⟨i + n, by omega⟩ ∧
      ∃ c : K, c ≠ 0 ∧ ((A' * A - A * A') ^ n) v =
        c • (shiftProd A' (shiftSig θ') i n) v := by
  induction n with
  | zero => exact ⟨by simpa [shiftProd] using hv, 1, one_ne_zero, by simp [shiftProd]⟩
  | succ n ih =>
    obtain ⟨hwmem, c, hc, hCpow⟩ := ih (by omega) hv
    have hstep := h.sub_smul_mem_succ (i := ⟨i + n, by omega⟩) (by simp; omega) hwmem
    have hmem' : (shiftProd A' (shiftSig θ') i (n + 1)) v ∈ W ⟨i + (n + 1), by omega⟩ := by
      rw [shiftProd, mul_apply_eq_comp, shiftSig_eq θ' (by omega)]
      exact (Fin.ext rfl : (⟨(⟨i + n, by omega⟩ : Fin (d + 1)).1 + 1,
        Nat.lt_succ_of_le hin⟩ : Fin (d + 1)) = ⟨i + (n + 1), by omega⟩) ▸ hstep.1
    refine ⟨hmem', c * (θ ⟨i + n, by omega⟩ - θ ⟨i + n + 1, by omega⟩),
      mul_ne_zero hc (sub_ne_zero.mpr (h.1.1.ne (by simp [Fin.ext_iff]))), ?_⟩
    rw [pow_succ', mul_apply_eq_comp, hCpow, map_smul, hstep.2, smul_smul, shiftProd,
      mul_apply_eq_comp, shiftSig_eq θ' (by omega)]

/-- Opposite lower-filtration disjointness (Funk-Neubauer 2017, Lemma 2.6): for `(i : ℕ) < d`,
`Disjoint (lowerFiltration W (i : ℤ)) (lowerFiltration W' ((d : ℤ) - i - 1))`. -/
theorem IsBidiagonalPairOrdering.disjoint_lowerFiltration {A A' : Module.End K V} {d : ℕ}
    {W W' : Fin (d + 1) → Submodule K V} {θ θ' : Fin (d + 1) → K}
    (h : IsBidiagonalPairOrdering A A' W W' θ θ') {i : ℕ} (hi : i < d) :
    Disjoint (lowerFiltration W (i : ℤ)) (lowerFiltration W' ((d : ℤ) - i - 1)) := by
  have hmain : ∀ (A₀ A₀' : Module.End K V) (W₀ W₀' : Fin (d + 1) → Submodule K V)
      (θ₀ θ₀' : Fin (d + 1) → K), IsBidiagonalPairOrdering A₀ A₀' W₀ W₀' θ₀ θ₀' →
      ∀ m : ℕ, 2 * m < d →
        Disjoint (lowerFiltration W₀ (m : ℤ)) (lowerFiltration W₀' ((d : ℤ) - m - 1)) := by
    intro A₀ A₀' W₀ W₀' θ₀ θ₀' h₀ m
    induction m with
    | zero =>
      intro _; rw [disjoint_iff, eq_bot_iff]; rintro x ⟨hxL, hxL'⟩
      have hxW : x ∈ W₀ 0 := by
        have hx' : x ∈ lowerFiltration W₀ ((0 : Fin (d + 1)) : ℤ) := by simpa using hxL
        rwa [← lowerFiltration_pred_sup_fin, show ((0 : Fin (d + 1)) : ℤ) - 1 = -1 from rfl,
          lowerFiltration_lt_zero W₀ (by omega), bot_sup_eq] at hx'
      obtain ⟨_, c, _, hCpow⟩ := shiftProd_action_on_W h₀ 0 d (by omega) hxW
      rw [shiftProd_annihilates_lower h₀.2.1 d (by omega) x (by simpa using hxL'),
        smul_zero] at hCpow
      have hbij := h₀.2.2.2.2.1 0 (by simp)
      simp only [Fin.val_zero, mul_zero, tsub_zero] at hbij
      exact hbij.injOn hxW (W₀ 0).zero_mem (hCpow.trans (map_zero _).symm)
    | succ m ih =>
      intro hm; have hprev := ih (by omega)
      rw [disjoint_iff, eq_bot_iff]; rintro x ⟨hxL, hxL'⟩
      let i' : Fin (d + 1) := ⟨m + 1, by omega⟩
      have hxW : x ∈ W₀ i' := by
        have hAxL : (A₀ - θ₀ i' • (1 : Module.End K V)) x ∈ lowerFiltration W₀ (m : ℤ) := by
          refine lowerFiltration_induction W₀ (motive := fun z ↦
            (A₀ - θ₀ i' • (1 : Module.End K V)) z ∈ lowerFiltration W₀ (m : ℤ)) hxL
            (fun j hj y hy ↦ ?_) (by simp) fun _ _ ha hb ↦ by
              rw [map_add]; exact (lowerFiltration W₀ _).add_mem ha hb
          by_cases hji : j = i'
          · subst hji; simp [h₀.1.apply_mem hy]
          · simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
              h₀.1.apply_mem hy, ← sub_smul]
            have hne : (j : ℕ) ≠ m + 1 := fun hv ↦ hji (Fin.ext (by simp [i', hv]))
            exact (lowerFiltration W₀ _).smul_mem _ (le_lowerFiltration W₀ (by omega) hy)
        have hAxL' : (A₀ - θ₀ i' • (1 : Module.End K V)) x ∈
            lowerFiltration W₀' ((d : ℤ) - m - 1) := by
          refine lowerFiltration_induction W₀' (motive := fun z ↦
            (A₀ - θ₀ i' • (1 : Module.End K V)) z ∈ lowerFiltration W₀' ((d : ℤ) - m - 1)) hxL'
            (fun j hj y hy ↦ ?_) (by simp) fun _ _ ha hb ↦ by
              rw [map_add]; exact (lowerFiltration W₀' _).add_mem ha hb
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
          exact (lowerFiltration W₀' _).sub_mem ((sup_le (le_lowerFiltration W₀' (by omega))
            (subAt_le_lowerFiltration W₀' (by omega))) (h₀.2.2.2.1 j
              (Submodule.mem_map_of_mem hy))) ((lowerFiltration W₀' _).smul_mem _
                (le_lowerFiltration W₀' (by omega) hy))
        have h0 := Submodule.disjoint_def.mp hprev _ hAxL hAxL'
        rw [h₀.1.2.1 i', mem_eigenspace_iff]
        exact sub_eq_zero.mp (by simpa only [LinearMap.sub_apply, LinearMap.smul_apply,
          one_apply_eq_self] using h0)
      obtain ⟨hyW, c, _, hCpow⟩ :=
        shiftProd_action_on_W h₀ (m + 1) (d - 2 * (m + 1)) (by omega) hxW
      let y := (shiftProd A₀' (shiftSig θ₀') (m + 1) (d - 2 * (m + 1))) x
      have hyU' : y ∈ upperFiltration W₀' ((m + 1 : ℕ) : ℤ) := by
        rw [← h₀.upperFiltration_eq]; exact le_upperFiltration W₀ (by dsimp; omega) hyW
      have hy0_prod : (shiftProd A₀' (shiftSig θ₀') 0 (m + 1)) y = 0 := by
        have h1 := shiftProd_add A₀' (shiftSig θ₀') (m + 1) (d - 2 * (m + 1))
        rw [show (m + 1) + (d - 2 * (m + 1)) = d - (m + 1) by omega,
          (commute_shiftProd A₀' (shiftSig θ₀') (m + 1) (d - 2 * (m + 1)) 0 (m + 1)).eq] at h1
        change (shiftProd A₀' (shiftSig θ₀') 0 (m + 1) *
          shiftProd A₀' (shiftSig θ₀') (m + 1) (d - 2 * (m + 1))) x = 0
        rw [← h1]; refine shiftProd_annihilates_lower h₀.2.1 (d - (m + 1)) (by omega) x ?_
        rwa [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      have hy0 := shiftProd_injective_on_upper h₀.2.1 (m + 1) (m + 1)
        le_rfl (by omega) hyU' hy0_prod
      change ((A₀' * A₀ - A₀ * A₀') ^ (d - 2 * (m + 1))) x = c • y at hCpow
      rw [hy0, smul_zero] at hCpow
      exact (h₀.2.2.2.2.1 i' (by simp [i']; omega)).injOn hxW (W₀ i').zero_mem
        (by simpa [i', map_zero] using hCpow)
  by_cases h2 : 2 * i < d
  · exact hmain A A' W W' θ θ' h i h2
  · have hd' := hmain A' A W' W θ' θ h.symm (d - i - 1) (by omega)
    rw [disjoint_comm]; rwa [show (d : ℤ) - ((d - i - 1 : ℕ) : ℤ) - 1 = (i : ℤ) by omega,
      show ((d - i - 1 : ℕ) : ℤ) = (d : ℤ) - (i : ℤ) - 1 by omega] at hd'

private lemma finrank_lowerFiltration [FiniteDimensional K V] {A : Module.End K V} {d : ℕ}
    {W : Fin (d + 1) → Submodule K V} {θ : Fin (d + 1) → K} (h : IsEigenspaceOrdering A W θ)
    (k : ℤ) : _root_.Module.finrank K ↥(lowerFiltration W k) =
      ∑ j : Fin (d + 1), if (j : ℤ) ≤ k then _root_.Module.finrank K ↥(W j) else 0 := by
  let S : Finset (Fin (d + 1)) := Finset.univ.filter fun j : Fin (d + 1) ↦ (j : ℤ) ≤ k
  have hsup : lowerFiltration W k = ⨆ j : S, W j.1 := by
    rw [lowerFiltration_def]; exact le_antisymm (iSup₂_le fun j hj ↦
      le_iSup (fun j : S ↦ W j.1) ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
      (iSup_le fun j ↦ le_iSup₂ (f := fun (m : Fin (d + 1)) (_ : (m : ℤ) ≤ k) ↦ W m) j.1
        (Finset.mem_filter.mp j.2).2)
  have hindep : iSupIndep (fun j : S ↦ W j.1) :=
    h.isDecomposition.iSupIndep.comp Subtype.coe_injective
  rw [hsup, TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hindep,
    Finset.sum_coe_sort S (fun j ↦ _root_.Module.finrank K ↥(W j)), Finset.sum_filter]

/-- Opposite lower-filtration complementarity (Funk-Neubauer 2017, Lemma 2.6): under
`[FiniteDimensional K V]`, for `(i : ℕ) < d`, `lowerFiltration W i` and
`lowerFiltration W' (d - i - 1)` are complements in `V`. -/
theorem IsBidiagonalPairOrdering.isCompl_lowerFiltration [FiniteDimensional K V]
    {A A' : Module.End K V} {d : ℕ} {W W' : Fin (d + 1) → Submodule K V}
    {θ θ' : Fin (d + 1) → K} (h : IsBidiagonalPairOrdering A A' W W' θ θ') {i : ℕ}
    (hi : i < d) :
    IsCompl (lowerFiltration W (i : ℤ)) (lowerFiltration W' ((d : ℤ) - i - 1)) := by
  have hdisj := h.disjoint_lowerFiltration hi
  refine ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (lowerFiltration W (i : ℤ)) (lowerFiltration W' ((d : ℤ) - i - 1))
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hsum
  rw [hsum, finrank_lowerFiltration h.1, finrank_lowerFiltration h.2.1]
  let revEquiv : Fin (d + 1) ≃ Fin (d + 1) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  have hrev_sum : (∑ j : Fin (d + 1), if (j : ℤ) ≤ (d : ℤ) - i - 1 then
      _root_.Module.finrank K ↥(W' j) else 0) =
      ∑ j : Fin (d + 1), if (i : ℤ) < (j : ℤ) then _root_.Module.finrank K ↥(W j) else 0 := by
    rw [← Equiv.sum_comp revEquiv]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hval : ((revEquiv j : Fin (d + 1)) : ℤ) = (d : ℤ) - (j : ℤ) := by
      change ((Fin.rev j : Fin (d + 1)) : ℤ) = _; simp only [Fin.val_rev]; omega
    simp only [show ((revEquiv j : Fin (d + 1)) : ℤ) ≤ (d : ℤ) - i - 1 ↔ (i : ℤ) < (j : ℤ) by
      rw [hval]; omega]
    split_ifs <;> [exact (h.finrank_eq_finrank_right_rev j).symm; rfl]
  rw [hrev_sum, ← Finset.sum_add_distrib, show (∑ j : Fin (d + 1),
    ((if (j : ℤ) ≤ (i : ℤ) then _root_.Module.finrank K ↥(W j) else 0) +
      (if (i : ℤ) < (j : ℤ) then _root_.Module.finrank K ↥(W j) else 0))) =
    ∑ j : Fin (d + 1), _root_.Module.finrank K ↥(W j) from
      Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> omega,
    ← TauCeti.finrank_eq_sum_finrank_of_isInternal h.1.isDecomposition.isInternal]

private lemma lowerFiltration_pred_sup_split [FiniteDimensional K V]
    {A A' : Module.End K V} {d : ℕ} {W W' : Fin (d + 1) → Submodule K V}
    {θ θ' : Fin (d + 1) → K} (h : IsBidiagonalPairOrdering A A' W W' θ θ') (i : Fin (d + 1)) :
    lowerFiltration W ((i : ℤ) - 1) ⊔ splitSubmodule W W' i = lowerFiltration W (i : ℤ) ∧
      Disjoint (lowerFiltration W ((i : ℤ) - 1)) (splitSubmodule W W' i) := by
  have hc : IsCompl (lowerFiltration W ((i : ℤ) - 1))
      (lowerFiltration W' ((d : ℤ) - (i : ℤ))) := by
    rcases eq_or_lt_of_le (show 0 ≤ (i : ℕ) from Nat.zero_le _) with hi0 | hi0
    · rw [← hi0, Nat.cast_zero, zero_sub, lowerFiltration_lt_zero W (by omega), sub_zero,
        h.2.1.lowerFiltration_ge le_rfl]; exact isCompl_bot_top
    · rw [show (i : ℤ) - 1 = (((i : ℕ) - 1 : ℕ) : ℤ) by omega,
        show (d : ℤ) - (i : ℤ) = (d : ℤ) - (((i : ℕ) - 1 : ℕ) : ℤ) - 1 by omega]
      exact h.isCompl_lowerFiltration (by omega)
  refine ⟨?_, hc.disjoint.mono_right inf_le_right⟩
  rw [splitSubmodule_def, inf_comm,
    ← sup_inf_assoc_of_le _ (lowerFiltration_monotone W (by omega)), inf_comm,
    codisjoint_iff.mp hc.codisjoint, inf_top_eq]

/-- Each lower filtration subspace `lowerFiltration W i` is the supremum of
`splitSubmodule W W' j` for `j ≤ i`. -/
theorem IsBidiagonalPairOrdering.lowerFiltration_eq_iSup_splitSubmodule [FiniteDimensional K V]
    {A A' : Module.End K V} {d : ℕ} {W W' : Fin (d + 1) → Submodule K V}
    {θ θ' : Fin (d + 1) → K} (h : IsBidiagonalPairOrdering A A' W W' θ θ') (i : Fin (d + 1)) :
    lowerFiltration W (i : ℤ) = ⨆ (j : Fin (d + 1)) (_ : j ≤ i), splitSubmodule W W' j := by
  have hle : ∀ (n : ℕ) (hn : n ≤ d), lowerFiltration W (n : ℤ) ≤
      ⨆ (j : Fin (d + 1)) (_ : j ≤ ⟨n, Nat.lt_succ_of_le hn⟩), splitSubmodule W W' j := by
    intro n; induction n with
    | zero =>
      intro _; have h0 := (lowerFiltration_pred_sup_split h ⟨0, Nat.succ_pos d⟩).1
      rw [show ((⟨0, Nat.succ_pos d⟩ : Fin (d + 1)) : ℤ) - 1 = -1 from rfl,
        lowerFiltration_lt_zero W (by omega), bot_sup_eq] at h0
      rw [← h0]; exact le_iSup₂ (f := fun j (_ : j ≤ _) ↦ splitSubmodule W W' j) _ le_rfl
    | succ n ih =>
      intro hn; have hstep := (lowerFiltration_pred_sup_split h ⟨n + 1, Nat.lt_succ_of_le hn⟩).1
      rw [Fin.val_mk, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega] at hstep; rw [← hstep]
      exact sup_le ((ih (by omega)).trans (iSup₂_le fun j hj ↦ le_iSup₂ (f := fun j (_ : j ≤ _) ↦
        splitSubmodule W W' j) j (Fin.le_def.mpr (Nat.le_succ_of_le hj))))
        (le_iSup₂ (f := fun j (_ : j ≤ _) ↦ splitSubmodule W W' j) _ le_rfl)
  exact le_antisymm (by simpa using hle (i : ℕ) (Nat.le_of_lt_succ i.isLt))
    (iSup₂_le fun j hj ↦ inf_le_left.trans (lowerFiltration_monotone W (Int.ofNat_le.mpr hj)))

/-- Each lower filtration subspace `lowerFiltration W' i` is the supremum of
`splitSubmodule W W' (Fin.rev j)` for `j ≤ i`. -/
theorem IsBidiagonalPairOrdering.rev_lowerFiltration_eq_iSup_splitSubmodule
    [FiniteDimensional K V] {A A' : Module.End K V} {d : ℕ} {W W' : Fin (d + 1) → Submodule K V}
    {θ θ' : Fin (d + 1) → K} (h : IsBidiagonalPairOrdering A A' W W' θ θ') (i : Fin (d + 1)) :
    lowerFiltration W' (i : ℤ) =
      ⨆ (j : Fin (d + 1)) (_ : j ≤ i), splitSubmodule W W' (Fin.rev j) := by
  rw [h.symm.lowerFiltration_eq_iSup_splitSubmodule i]
  exact iSup_congr fun j ↦ iSup_congr fun _ ↦ splitSubmodule_swap W W' j

private lemma iSup_splitSubmodule_eq_top [FiniteDimensional K V]
    {A A' : Module.End K V} {d : ℕ} {W W' : Fin (d + 1) → Submodule K V}
    {θ θ' : Fin (d + 1) → K} (h : IsBidiagonalPairOrdering A A' W W' θ θ') :
    ⨆ j : Fin (d + 1), splitSubmodule W W' j = ⊤ := by
  have htop := h.lowerFiltration_eq_iSup_splitSubmodule ⟨d, Nat.lt_succ_self d⟩
  rw [Fin.val_mk, h.1.lowerFiltration_ge le_rfl] at htop
  exact le_antisymm le_top (htop.le.trans (iSup₂_le fun j _ ↦ le_iSup (splitSubmodule W W') j))

/-- For all `k : ℤ`, `lowerFiltration (splitSubmodule W W') k = lowerFiltration W k`. -/
theorem IsBidiagonalPairOrdering.lowerFiltration_splitSubmodule_eq [FiniteDimensional K V]
    {A A' : Module.End K V} {d : ℕ} {W W' : Fin (d + 1) → Submodule K V}
    {θ θ' : Fin (d + 1) → K} (h : IsBidiagonalPairOrdering A A' W W' θ θ') (k : ℤ) :
    lowerFiltration (splitSubmodule W W') k = lowerFiltration W k := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [lowerFiltration_lt_zero _ hk, lowerFiltration_lt_zero _ hk]
  · rcases le_or_gt (d : ℤ) k with hkd | hkd
    · rw [lowerFiltration_ge _ hkd, iSup_splitSubmodule_eq_top h, h.1.lowerFiltration_ge hkd]
    · let i : Fin (d + 1) := ⟨k.toNat, by omega⟩
      rw [← Int.toNat_of_nonneg hk, show (k.toNat : ℤ) = (i : ℤ) from rfl,
        h.lowerFiltration_eq_iSup_splitSubmodule i, lowerFiltration_def]
      exact le_antisymm (iSup₂_le fun j hj ↦ le_iSup₂ (f := fun (j : Fin (d + 1)) (_ : j ≤ i) ↦
          splitSubmodule W W' j) j (Fin.le_def.mpr (Int.ofNat_le.mp hj)))
        (iSup₂_le fun j hj ↦ le_iSup₂ (f := fun (j : Fin (d + 1)) (_ : (j : ℤ) ≤ (i : ℤ)) ↦
          splitSubmodule W W' j) j (Int.ofNat_le.mpr (Fin.le_def.mp hj)))

/-- For all `k : ℤ`,
`upperFiltration (splitSubmodule W W') k = lowerFiltration W' ((d : ℤ) - k)`. -/
theorem IsBidiagonalPairOrdering.upperFiltration_splitSubmodule_eq [FiniteDimensional K V]
    {A A' : Module.End K V} {d : ℕ} {W W' : Fin (d + 1) → Submodule K V}
    {θ θ' : Fin (d + 1) → K} (h : IsBidiagonalPairOrdering A A' W W' θ θ') (k : ℤ) :
    upperFiltration (splitSubmodule W W') k = lowerFiltration W' ((d : ℤ) - k) := by
  have h1 := h.symm.lowerFiltration_splitSubmodule_eq ((d : ℤ) - k)
  rw [show splitSubmodule W' W = fun i ↦ splitSubmodule W W' (Fin.rev i) from
    funext (splitSubmodule_swap W W'), lowerFiltration_comp_rev] at h1
  simpa only [sub_sub_cancel] using h1

/-- Dimension equality `finrank (splitSubmodule W W' i) = finrank (W i)`
(Funk-Neubauer 2017, Lemma 2.6). -/
theorem IsBidiagonalPairOrdering.finrank_splitSubmodule [FiniteDimensional K V]
    {A A' : Module.End K V} {d : ℕ} {W W' : Fin (d + 1) → Submodule K V}
    {θ θ' : Fin (d + 1) → K} (h : IsBidiagonalPairOrdering A A' W W' θ θ') (i : Fin (d + 1)) :
    _root_.Module.finrank K ↥(splitSubmodule W W' i) = _root_.Module.finrank K ↥(W i) := by
  obtain ⟨hsup, hdisj⟩ := lowerFiltration_pred_sup_split h i
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq
    (lowerFiltration W ((i : ℤ) - 1)) (splitSubmodule W W' i)
  rw [hsup, disjoint_iff.mp hdisj, finrank_bot, add_zero] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (lowerFiltration W ((i : ℤ) - 1)) (W i)
  rw [lowerFiltration_pred_sup_fin, h.1.inf_lowerFiltration_pred i, finrank_bot, add_zero] at h2
  omega

/-- The split subspaces `splitSubmodule W W'` form a direct-sum decomposition of `V`
(Funk-Neubauer 2017, Lemma 2.6). -/
theorem IsBidiagonalPairOrdering.isDecomposition_splitSubmodule [FiniteDimensional K V]
    {A A' : Module.End K V} {d : ℕ} {W W' : Fin (d + 1) → Submodule K V}
    {θ θ' : Fin (d + 1) → K} (h : IsBidiagonalPairOrdering A A' W W' θ θ') :
    IsDecomposition (splitSubmodule W W') := by
  have hne : ∀ i : Fin (d + 1), splitSubmodule W W' i ≠ ⊥ := fun i hbot ↦ by
    have hfin := h.finrank_splitSubmodule i; rw [hbot, finrank_bot] at hfin
    have : Nontrivial ↥(W i) := Submodule.nontrivial_iff_ne_bot.mpr (h.1.2.2.1 i)
    exact absurd hfin.symm _root_.Module.finrank_pos.ne'
  have hindep : iSupIndep (splitSubmodule W W') := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]; intro s v hv hsum
    induction s using Finset.strongInduction with
    | H s ih =>
      by_cases hne_s : s.Nonempty
      · let m := s.max' hne_s; have hm := Finset.max'_mem s hne_s
        have hsum_erase : v m ∈ lowerFiltration W ((m : ℤ) - 1) := by
          rw [show v m = -∑ j ∈ s.erase m, v j from
            eq_neg_of_add_eq_zero_left ((Finset.add_sum_erase s v hm).trans hsum)]
          exact (lowerFiltration W ((m : ℤ) - 1)).neg_mem (Submodule.sum_mem _ fun j hj ↦
            lowerFiltration_monotone W (by have := lt_of_le_of_ne (Finset.le_max' s j
              (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj); omega)
              ((inf_le_left : splitSubmodule W W' j ≤ _) (hv j (Finset.mem_of_mem_erase hj))))
        have hvm0 := Submodule.disjoint_def.mp (lowerFiltration_pred_sup_split h m).2 _
          hsum_erase (hv m hm)
        have hrest := ih (s.erase m) (Finset.erase_ssubset hm)
          (fun j hj ↦ hv j (Finset.mem_of_mem_erase hj))
          (by have := Finset.add_sum_erase s v hm; rwa [hvm0, zero_add, hsum] at this)
        intro j hj; by_cases hjm : j = m <;>
          [rwa [hjm]; exact hrest j (Finset.mem_erase.mpr ⟨hjm, hj⟩)]
      · simp [Finset.not_nonempty_iff_eq_empty.mp hne_s]
  exact ⟨hne, DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    hindep (iSup_splitSubmodule_eq_top h)⟩

end SplittingProofs

end SplittingDecomposition

section Witnesses

private lemma eigenspaceOrdering_fin_two {A : Module.End ℚ (Fin 2 → ℚ)}
    (v₀ v₁ : Fin 2 → ℚ) (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ≠ 0) (θ₀ θ₁ : ℚ) (hθ : θ₀ ≠ θ₁)
    (hAv₀ : A v₀ = θ₀ • v₀) (hAv₁ : A v₁ = θ₁ • v₁)
    (hspan : Submodule.span ℚ {v₀} ⊔ Submodule.span ℚ {v₁} = ⊤) :
    IsEigenspaceOrdering A ![Submodule.span ℚ {v₀}, Submodule.span ℚ {v₁}] ![θ₀, θ₁] := by
  have heig : ∀ (u₀ u₁ : Fin 2 → ℚ) (μ₀ μ₁ : ℚ), μ₀ ≠ μ₁ → A u₀ = μ₀ • u₀ → A u₁ = μ₁ • u₁ →
      Submodule.span ℚ {u₀} ⊔ Submodule.span ℚ {u₁} = ⊤ →
      Submodule.span ℚ {u₀} = A.eigenspace μ₀ := fun u₀ u₁ μ₀ μ₁ hneμ hAu₀ hAu₁ hsp ↦ by
    have hm0 : Submodule.span ℚ {u₀} ≤ A.eigenspace μ₀ :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_eigenspace_iff.mpr hAu₀))
    have hm1 : Submodule.span ℚ {u₁} ≤ A.eigenspace μ₁ :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_eigenspace_iff.mpr hAu₁))
    refine le_antisymm hm0 fun w hw ↦ ?_
    rcases Submodule.mem_sup.mp (hsp ▸ Submodule.mem_top : w ∈ _) with ⟨x, hx, y, hy, hxy⟩
    have hy0 := Submodule.disjoint_def.mp (A.eigenspaces_iSupIndep.pairwiseDisjoint hneμ) y
      (by rw [show y = w - x by rw [← hxy]; abel]; exact Submodule.sub_mem _ hw (hm0 hx))
      (hm1 hy)
    rwa [← hxy, hy0, add_zero]
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i ↦ by
      fin_cases i
      · exact heig v₀ v₁ θ₀ θ₁ hθ hAv₀ hAv₁ hspan
      · exact heig v₁ v₀ θ₁ θ₀ hθ.symm hAv₁ hAv₀
          (sup_comm (Submodule.span ℚ {v₀}) (Submodule.span ℚ {v₁}) ▸ hspan),
    fun i hbot ↦ by
      fin_cases i
      · change Submodule.span ℚ {v₀} = ⊥ at hbot
        exact hv₀ (show v₀ ∈ (⊥ : Submodule ℚ (Fin 2 → ℚ)) from hbot ▸ Submodule.subset_span rfl)
      · change Submodule.span ℚ {v₁} = ⊥ at hbot
        exact hv₁ (show v₁ ∈ (⊥ : Submodule ℚ (Fin 2 → ℚ)) from hbot ▸ Submodule.subset_span rfl),
    le_antisymm le_top (hspan ▸ sup_le
      (le_iSup (fun i ↦ ![Submodule.span ℚ {v₀}, Submodule.span ℚ {v₁}] i) 0)
      (le_iSup (fun i ↦ ![Submodule.span ℚ {v₀}, Submodule.span ℚ {v₁}] i) 1))⟩

private lemma bijOn_fin_two_pair {C : Module.End ℚ (Fin 2 → ℚ)} {v₀ v₁ : Fin 2 → ℚ}
    (hv₁ : v₁ ≠ 0) {c : ℚ} (hc : c ≠ 0) (hC : C v₀ = c • v₁) (i : Fin 2)
    (hi : 2 * (i : ℕ) ≤ 1) : Set.BijOn (⇑(C ^ (1 - 2 * (i : ℕ))))
      (![Submodule.span ℚ {v₀}, Submodule.span ℚ {v₁}] i : Set (Fin 2 → ℚ))
      (![Submodule.span ℚ {v₀}, Submodule.span ℚ {v₁}] ⟨1 - i, by omega⟩ :
        Set (Fin 2 → ℚ)) := by
  obtain rfl : i = 0 := Fin.ext (by omega)
  change Set.BijOn (⇑(C ^ 1)) (Submodule.span ℚ {v₀} : Set (Fin 2 → ℚ))
    (Submodule.span ℚ {v₁} : Set (Fin 2 → ℚ))
  rw [pow_one]; refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, hC, smul_smul]; exact Submodule.mem_span_singleton.mpr ⟨a * c, rfl⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul, map_smul, hC, smul_smul, smul_smul] at hxy
    have h0 : (a * c - b * c) • v₁ = 0 := by rw [sub_smul, hxy, sub_self]
    rw [mul_right_cancel₀ hc (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv₁))]
  · obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨(b * c⁻¹) • v₀, Submodule.mem_span_singleton.mpr ⟨b * c⁻¹, rfl⟩,
      by rw [map_smul, hC, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]⟩

private lemma map_pair_succ_fin_two {C : Module.End ℚ (Fin 2 → ℚ)} {v₀ v₁ : Fin 2 → ℚ}
    (hspan : Submodule.span ℚ {v₀} ⊔ Submodule.span ℚ {v₁} = ⊤)
    {c : ℚ} (hCv₁ : C v₁ = c • v₁) (i : Fin 2) :
    (![Submodule.span ℚ {v₀}, Submodule.span ℚ {v₁}] i).map C ≤
      ![Submodule.span ℚ {v₀}, Submodule.span ℚ {v₁}] i ⊔
        subAt ![Submodule.span ℚ {v₀}, Submodule.span ℚ {v₁}] ((i : ℤ) + 1) := by
  fin_cases i <;> dsimp
  · rw [show subAt ![Submodule.span ℚ {v₀}, Submodule.span ℚ {v₁}] (1 : ℤ) =
      Submodule.span ℚ {v₁} from subAt_natCast _ (by decide : 1 ≤ 1), hspan]; exact le_top
  · rw [subAt_gt _ (by decide : (1 : ℤ) < 2), sup_bot_eq, Submodule.map_span,
      Set.image_singleton, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, hCv₁]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- Positive non-vacuity and sharpness witness on `Fin 2 → ℚ`: explicit non-commuting
`2 × 2` bidiagonal pair `(A, A')` of diameter `1` satisfying `upperFiltration_eq`,
`finrank (splitSubmodule W W' i) = 1`, `IsDecomposition (splitSubmodule W W')`, and
`splitSubmodule W W' 1 ≠ W 1`. -/
theorem exists_splitSubmodule_fin_two :
    ∃ (A A' : Module.End ℚ (Fin 2 → ℚ))
      (W W' : Fin 2 → Submodule ℚ (Fin 2 → ℚ)) (θ θ' : Fin 2 → ℚ),
      IsBidiagonalPairOrdering A A' W W' θ θ' ∧
        (∀ k : ℤ, upperFiltration W k = upperFiltration W' k) ∧
        IsDecomposition (splitSubmodule W W') ∧
        (∀ i : Fin 2, _root_.Module.finrank ℚ ↥(splitSubmodule W W' i) = 1) ∧
        splitSubmodule W W' 1 ≠ W 1 := by
  let A : Module.End ℚ (Fin 2 → ℚ) :=
    { toFun := fun v ↦ ![v 0, -v 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [neg_add_rev, add_comm]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  let A' : Module.End ℚ (Fin 2 → ℚ) :=
    { toFun := fun v ↦ ![-v 0 - 2 * v 1, v 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp; ring }
  let e₀ : Fin 2 → ℚ := ![1, 0]; let e₁ : Fin 2 → ℚ := ![0, 1]; let u : Fin 2 → ℚ := ![1, -1]
  have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congr_fun h 0
  have he₁ : e₁ ≠ 0 := fun h ↦ by simpa [e₁] using congr_fun h 1
  have hu : u ≠ 0 := fun h ↦ by simpa [u] using congr_fun h 0
  have mkSpan : ∀ (a b : Fin 2 → ℚ), (∀ v : Fin 2 → ℚ, ∃ c₁ c₂ : ℚ, v = c₁ • a + c₂ • b) →
      Submodule.span ℚ {a} ⊔ Submodule.span ℚ {b} = ⊤ := fun a b h ↦ eq_top_iff.mpr fun v _ ↦ by
    obtain ⟨c₁, c₂, rfl⟩ := h v
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩))
  have htop_e := mkSpan e₁ e₀ fun v ↦ ⟨v 1, v 0, by ext i; fin_cases i <;> simp [e₀, e₁]⟩
  have htop_ue := mkSpan u e₀ fun v ↦ ⟨-v 1, v 0 + v 1, by ext i; fin_cases i <;> simp [u, e₀]⟩
  let W : Fin 2 → Submodule ℚ (Fin 2 → ℚ) := ![Submodule.span ℚ {e₁}, Submodule.span ℚ {e₀}]
  let W' : Fin 2 → Submodule ℚ (Fin 2 → ℚ) := ![Submodule.span ℚ {u}, Submodule.span ℚ {e₀}]
  have hAe₁ : A e₁ = (-1 : ℚ) • e₁ := by ext i; fin_cases i <;> simp [A, e₁]
  have hAe₀ : A e₀ = (1 : ℚ) • e₀ := by ext i; fin_cases i <;> simp [A, e₀]
  have hA'u : A' u = (1 : ℚ) • u := by ext i; fin_cases i <;> simp [A', u]; norm_num
  have hA'e₀ : A' e₀ = (-1 : ℚ) • e₀ := by ext i; fin_cases i <;> simp [A', e₀]
  have hW := eigenspaceOrdering_fin_two e₁ e₀ he₁ he₀ (-1) 1 (by norm_num) hAe₁ hAe₀ htop_e
  have hW' := eigenspaceOrdering_fin_two u e₀ hu he₀ 1 (-1) (by norm_num) hA'u hA'e₀ htop_ue
  have hC1 : (A' * A - A * A') e₁ = (4 : ℚ) • e₀ := by
    ext i; fin_cases i <;> simp [A, A', e₀, e₁]; norm_num
  have hC2 : (A * A' - A' * A) u = (4 : ℚ) • e₀ := by
    ext i; fin_cases i <;> simp [A, A', e₀, u]; norm_num
  have hord : IsBidiagonalPairOrdering A A' W W' ![-1, 1] ![1, -1] :=
    ⟨hW, hW', map_pair_succ_fin_two htop_e hA'e₀, map_pair_succ_fin_two htop_ue hAe₀,
      bijOn_fin_two_pair he₀ (by norm_num) hC1, bijOn_fin_two_pair he₀ (by norm_num) hC2⟩
  have hfin : ∀ i : Fin 2, _root_.Module.finrank ℚ ↥(splitSubmodule W W' i) = 1 := fun i ↦ by
    rw [hord.finrank_splitSubmodule i]
    fin_cases i <;> [exact finrank_span_singleton he₁; exact finrank_span_singleton he₀]
  have hne : splitSubmodule W W' 1 ≠ W 1 := fun heq ↦ by
    have hu_mem : u ∈ splitSubmodule W W' 1 := by
      rw [splitSubmodule_def]
      exact ⟨(show lowerFiltration W 1 = ⊤ from hW.lowerFiltration_ge le_rfl) ▸ Submodule.mem_top,
        le_lowerFiltration W' (j := 0) (by decide) (Submodule.subset_span rfl)⟩
    rw [heq] at hu_mem; obtain ⟨_, hc⟩ := Submodule.mem_span_singleton.mp hu_mem
    have h1 := congr_fun hc 1; simp [e₀, u] at h1
  exact ⟨A, A', W, W', ![-1, 1], ![1, -1], hord, hord.upperFiltration_eq,
    hord.isDecomposition_splitSubmodule, hfin, hne⟩

end Witnesses

end PaperLib.Module.End
