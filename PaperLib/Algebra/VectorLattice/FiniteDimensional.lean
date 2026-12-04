module

public import PaperLib.Algebra.VectorLattice.OrderBounded
public import PaperLib.Algebra.VectorLattice.Fragment
public import PaperLib.Algebra.VectorLattice.OrderConvergence
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import PaperLib.Algebra.VectorLattice.Band
import PaperLib.Algebra.VectorLattice.LateralBoundedness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Strong Order Units, Judin's Theorem, and Tail Bounds in Finite-Dimensional Vector Lattices

Reusable structure and convergence theory for strong order units and finite-dimensional real vector
lattices (Riesz spaces), separating results valid in arbitrary finite-dimensional real vector
lattices from Judin's coordinate isomorphism for Archimedean spaces:

1. **Strong order units and truncation (`VectorLattice.IsStrongOrderUnit`)**: real-scalar strong
   order units (`0 ≤ w` and `∀ y, ∃ c ≥ 0, |y| ≤ c • w`), equivalence with
   `Order.IsStrongOrderUnit`, stability under positive scaling, dominance, finite products, and
   linear order isomorphisms, and the general non-Archimedean truncation inequality
   (`z ⊓ w ≤ θ • w → z ≤ w` for `0 ≤ z` and `θ < 1`, yielding
   `IsStrongOrderUnit.le_of_inf_le_of_le_half_smul`).
2. **Atomicity of finite-dimensional vector lattices (`isAtomic_of_finiteDimensional`)**: scalar
   stability of atoms (`IsAtom.smul`), atomicity of every finite-dimensional real vector lattice
   without any Archimedean assumption, and existence of maximal finite families of pairwise
   disjoint positive atoms with trivial disjoint complement
   (`exists_maximal_disjoint_atoms_of_finiteDimensional`).
3. **Judin's theorem (`exists_atom_basis_of_finiteDimensional`, `judinLinearEquiv`,
   `judinOrderIso`)**: every finite-dimensional Archimedean real vector lattice `F` admits a basis
   of pairwise disjoint positive atoms and is linearly and lattice-isomorphic to
   `Fin (Module.finrank ℝ F) → ℝ` with the coordinatewise order.
4. **Strong-unit existence and decreasing-net tail bounds without Archimedeanness**: every
   finite-dimensional real vector lattice `F` (Archimedean or not) admits a strong order unit
   (`exists_isStrongOrderUnit_of_finiteDimensional`), and for every strong order unit `w`, real
   `ε > 0`, and decreasing net `g_β ↓ 0` on a nonempty directed set, `g_β ≤ ε • w` eventually
   (`IsStrongOrderUnit.exists_le_smul_of_tendstoDown`), yielding eventual truncation elimination
   (`exists_isStrongOrderUnit_and_tendstoDown_imp_le`) and eventual `ε • w` control of arbitrary
   order-convergent nets (`IsStrongOrderUnit.exists_abs_sub_le_smul_of_orderTendsto`).
5. **Non-vacuity and sharpness witnesses**: positive witnesses on `ℝ`, `ℝ × ℝ`, `Fin d → ℝ`, and
   the non-Archimedean lexicographic plane `ℝ ×ₗ ℝ`; failure of Judin's theorem on `ℝ ×ₗ ℝ`
   (`isEmpty_realLexProd_orderIso_fin_two`); and failure of decreasing-net strong-unit tail bounds
   on the infinite-dimensional Archimedean Riesz space `EventuallyConstSeq`.

## Main declarations

- `VectorLattice.IsStrongOrderUnit`, `VectorLattice.isStrongOrderUnit_iff`,
  `VectorLattice.isStrongOrderUnit_iff_orderIsStrongOrderUnit`,
  `VectorLattice.IsStrongOrderUnit.le_self_of_inf_le_smul_of_lt_one`,
  `VectorLattice.IsStrongOrderUnit.le_of_inf_le_of_le_half_smul`
- `VectorLattice.IsAtom.smul`, `VectorLattice.isAtomic_of_finiteDimensional`,
  `VectorLattice.exists_maximal_disjoint_atoms_of_finiteDimensional`
- `VectorLattice.exists_atom_basis_of_finiteDimensional`, `VectorLattice.judinAtomBasis`,
  `VectorLattice.judinLinearEquiv`, `VectorLattice.judinOrderIso`
- `VectorLattice.exists_isStrongOrderUnit_of_finiteDimensional`,
  `VectorLattice.IsStrongOrderUnit.exists_le_smul_of_tendstoDown`,
  `VectorLattice.IsStrongOrderUnit.exists_tendstoDown_imp_le`,
  `VectorLattice.exists_isStrongOrderUnit_and_tendstoDown_imp_le`,
  `VectorLattice.IsStrongOrderUnit.exists_abs_sub_le_smul_of_orderTendsto`,
  `VectorLattice.IsStrongOrderUnit.orderTendsto_iff_forall_pos_smul`
- `VectorLattice.finrank_realLexProd`, `VectorLattice.isEmpty_realLexProd_orderIso_fin_two`,
  `VectorLattice.isStrongOrderUnit_fst_realLexProd`,
  `VectorLattice.isStrongOrderUnit_one_eventuallyConstSeq`,
  `VectorLattice.exists_tendstoDown_not_le_half_smul_eventuallyConstSeq`
-/

@[expose] public section

namespace VectorLattice

open PaperLib.VectorLattice

private lemma abs_eq_zero' {F : Type*} [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
    {x : F} : |x| = 0 ↔ x = 0 :=
  ⟨fun h ↦ le_antisymm ((le_abs_self x).trans_eq h)
    (neg_nonpos.mp ((neg_le_abs x).trans_eq h)), by rintro rfl; exact abs_zero⟩

private lemma smul_le_smul_of_nonneg_right' {F : Type*} [AddCommGroup F] [PartialOrder F]
    [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F] {r s : ℝ} {u : F}
    (hrs : r ≤ s) (hu : 0 ≤ u) : r • u ≤ s • u := by
  have h := smul_nonneg (sub_nonneg.mpr hrs) hu; rwa [sub_smul, sub_nonneg] at h

private lemma smul_pos_of_pos_of_pos {F : Type*} [AddCommGroup F] [PartialOrder F]
    [Module ℝ F] [PosSMulMono ℝ F] {r : ℝ} {u : F} (hr : 0 < r) (hu : 0 < u) :
    0 < r • u :=
  lt_of_le_of_ne (smul_nonneg hr.le hu.le) fun h ↦
    hu.ne' (by simpa [inv_smul_smul₀ hr.ne'] using congrArg (r⁻¹ • ·) h.symm)

/-! ### Section 1: Strong Order Units and Truncation Inequality -/

section StrongOrderUnits

section Defs
variable {F : Type*} [AddCommGroup F] [Lattice F] [Module ℝ F]

/-- An element `w : F` of a real vector lattice is a *strong order unit* (or *order unit*) if
`0 ≤ w` and every `y : F` satisfies `|y| ≤ c • w` for some nonnegative real scalar `c ≥ 0`. -/
def IsStrongOrderUnit (w : F) : Prop := 0 ≤ w ∧ ∀ y : F, ∃ c : ℝ, 0 ≤ c ∧ |y| ≤ c • w

/-- Definitional unfolding of `VectorLattice.IsStrongOrderUnit`. -/
lemma isStrongOrderUnit_def (w : F) :
    IsStrongOrderUnit w = (0 ≤ w ∧ ∀ y : F, ∃ c : ℝ, 0 ≤ c ∧ |y| ≤ c • w) := rfl

/-- Unfolding characterization of `VectorLattice.IsStrongOrderUnit`. -/
@[simp, grind =] lemma isStrongOrderUnit_iff {w : F} :
    IsStrongOrderUnit w ↔ 0 ≤ w ∧ ∀ y : F, ∃ c : ℝ, 0 ≤ c ∧ |y| ≤ c • w := Iff.rfl

/-- Every strong order unit lies in the positive cone (`0 ≤ w`). -/
theorem IsStrongOrderUnit.nonneg {w : F} (hw : IsStrongOrderUnit w) : 0 ≤ w := hw.1

/-- Every element is bounded in modulus by a nonnegative real multiple of a strong order unit. -/
theorem IsStrongOrderUnit.exists_abs_le {w : F} (hw : IsStrongOrderUnit w) (y : F) :
    ∃ c : ℝ, 0 ≤ c ∧ |y| ≤ c • w := hw.2 y

/-- Every element is bounded above by a nonnegative real multiple of a strong order unit. -/
theorem IsStrongOrderUnit.exists_le {w : F} (hw : IsStrongOrderUnit w) (y : F) :
    ∃ c : ℝ, 0 ≤ c ∧ y ≤ c • w :=
  let ⟨c, hc0, hcy⟩ := hw.exists_abs_le y; ⟨c, hc0, (le_abs_self y).trans hcy⟩

/-- Any order isomorphism respecting `0`, negation, and real scalar multiplication transports
strong order units. -/
theorem IsStrongOrderUnit.map_orderIso {G : Type*} [AddCommGroup G] [Lattice G] [Module ℝ G]
    (e : F ≃o G) (hsmul : ∀ (c : ℝ) (x : F), e (c • x) = c • e x) (h0 : e 0 = 0)
    (hneg : ∀ x : F, e (-x) = -e x) {w : F} (hw : IsStrongOrderUnit w) :
    IsStrongOrderUnit (e w) := by
  refine ⟨h0 ▸ e.monotone hw.nonneg, fun y ↦ ?_⟩
  obtain ⟨c, hc0, hcy⟩ := hw.exists_abs_le (e.symm y)
  have habs : e |e.symm y| = |y| := by rw [abs, e.map_sup, hneg, e.apply_symm_apply, abs]
  exact ⟨c, hc0, habs ▸ hsmul c w ▸ e.monotone hcy⟩

end Defs

section BasicCalculus
variable {F : Type*} [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
  [Module ℝ F] [PosSMulMono ℝ F]

omit [PosSMulMono ℝ F] in
/-- Positive-cone criterion: `w` is a strong order unit if and only if `0 ≤ w` and every `y ≥ 0`
is bounded above by `c • w` for some `c ≥ 0`. -/
theorem isStrongOrderUnit_iff_nonneg_le {w : F} :
    IsStrongOrderUnit w ↔ 0 ≤ w ∧ ∀ y : F, 0 ≤ y → ∃ c : ℝ, 0 ≤ c ∧ y ≤ c • w :=
  ⟨fun hw ↦ ⟨hw.nonneg, fun y _ ↦ hw.exists_le y⟩,
   fun ⟨hw0, h⟩ ↦ ⟨hw0, fun y ↦ h |y| (abs_nonneg y)⟩⟩

/-- Every element is bounded in modulus by a strictly positive real multiple of a strong order
unit. -/
theorem IsStrongOrderUnit.exists_pos_abs_le {w : F} (hw : IsStrongOrderUnit w) (y : F) :
    ∃ c : ℝ, 0 < c ∧ |y| ≤ c • w := by
  obtain ⟨c, _, hcy⟩ := hw.exists_abs_le y
  exact ⟨max c 1, lt_of_lt_of_le zero_lt_one (le_max_right c 1),
    hcy.trans (smul_le_smul_of_nonneg_right' (le_max_left c 1) hw.nonneg)⟩

/-- Bridge between `VectorLattice.IsStrongOrderUnit` (real scalars) and `Order.IsStrongOrderUnit`
(natural-number scalars) on any real vector lattice. -/
theorem isStrongOrderUnit_iff_orderIsStrongOrderUnit {w : F} :
    IsStrongOrderUnit w ↔ Order.IsStrongOrderUnit w := by
  refine ⟨fun ⟨hw0, h⟩ ↦ ⟨hw0, fun y ↦ ?_⟩, fun ⟨hw0, h⟩ ↦ ⟨hw0, fun y ↦ ?_⟩⟩
  · obtain ⟨c, _, hcy⟩ := h y; obtain ⟨n, hcn⟩ := exists_nat_ge c
    refine ⟨n, hcy.trans ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ]; exact smul_le_smul_of_nonneg_right' hcn hw0
  · obtain ⟨n, hny⟩ := h y; exact ⟨n, Nat.cast_nonneg n, by rwa [Nat.cast_smul_eq_nsmul]⟩

/-- In a nontrivial real vector lattice, `0` is never a strong order unit. -/
theorem not_isStrongOrderUnit_zero [Nontrivial F] : ¬ IsStrongOrderUnit (0 : F) :=
  fun h ↦ Order.not_isStrongOrderUnit_zero (isStrongOrderUnit_iff_orderIsStrongOrderUnit.mp h)

/-- In a nontrivial real vector lattice, every strong order unit is strictly positive (`0 < w`). -/
theorem IsStrongOrderUnit.pos [Nontrivial F] {w : F} (hw : IsStrongOrderUnit w) : 0 < w :=
  (isStrongOrderUnit_iff_orderIsStrongOrderUnit.mp hw).pos

omit [IsOrderedAddMonoid F] in
/-- Scaling a strong order unit by a positive real scalar preserves `IsStrongOrderUnit`. -/
theorem IsStrongOrderUnit.smul {w : F} (hw : IsStrongOrderUnit w) {r : ℝ} (hr : 0 < r) :
    IsStrongOrderUnit (r • w) := by
  refine ⟨smul_nonneg hr.le hw.nonneg, fun y ↦ ?_⟩
  obtain ⟨c, hc0, hcy⟩ := hw.exists_abs_le y
  refine ⟨c * r⁻¹, mul_nonneg hc0 (inv_nonneg.mpr hr.le), ?_⟩
  rwa [smul_smul, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

omit [IsOrderedAddMonoid F] in
/-- Positive scalar invariance: for `0 < r`, `IsStrongOrderUnit (r • w) ↔ IsStrongOrderUnit w`. -/
theorem isStrongOrderUnit_smul_iff {w : F} {r : ℝ} (hr : 0 < r) :
    IsStrongOrderUnit (r • w) ↔ IsStrongOrderUnit w :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ hr.ne'] using h.smul (inv_pos.mpr hr), fun h ↦ h.smul hr⟩

omit [IsOrderedAddMonoid F] in
/-- Upward heredity: any element dominating a strong order unit is a strong order unit. -/
theorem IsStrongOrderUnit.mono {w w' : F} (hw : IsStrongOrderUnit w) (hle : w ≤ w') :
    IsStrongOrderUnit w' :=
  ⟨hw.nonneg.trans hle, fun y ↦
    let ⟨c, hc0, hcy⟩ := hw.exists_abs_le y
    ⟨c, hc0, hcy.trans (smul_le_smul_of_nonneg_left hle hc0)⟩⟩

/-- Product of two strong order units in `F × G` is a strong order unit. -/
theorem IsStrongOrderUnit.prod {G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    [Module ℝ G] [PosSMulMono ℝ G] {u : F} {v : G}
    (hu : IsStrongOrderUnit u) (hv : IsStrongOrderUnit v) : IsStrongOrderUnit (u, v) :=
  isStrongOrderUnit_iff_orderIsStrongOrderUnit.mpr
    ((isStrongOrderUnit_iff_orderIsStrongOrderUnit.mp hu).prod
      (isStrongOrderUnit_iff_orderIsStrongOrderUnit.mp hv))

/-- Finite coordinatewise product of strong order units is a strong order unit. -/
theorem IsStrongOrderUnit.pi_of_finite {ι : Type*} [Finite ι] {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, Lattice (G i)] [∀ i, IsOrderedAddMonoid (G i)]
    [∀ i, Module ℝ (G i)] [∀ i, PosSMulMono ℝ (G i)] {u : ∀ i, G i}
    (hu : ∀ i, IsStrongOrderUnit (u i)) : IsStrongOrderUnit u :=
  isStrongOrderUnit_iff_orderIsStrongOrderUnit.mpr
    (Order.IsStrongOrderUnit.pi_of_finite fun i ↦
      isStrongOrderUnit_iff_orderIsStrongOrderUnit.mp (hu i))

/-- **General strong-unit truncation lemma**: in any real vector lattice (without assuming the
Archimedean property), if `w` is a strong order unit, `0 ≤ z`, `θ < 1`, and `z ⊓ w ≤ θ • w`, then
`z ≤ w` (and hence `z = z ⊓ w`). -/
theorem IsStrongOrderUnit.le_self_of_inf_le_smul_of_lt_one {w z : F}
    (hw : IsStrongOrderUnit w) (hz : 0 ≤ z) {θ : ℝ} (hθ : θ < 1) (hzw : z ⊓ w ≤ θ • w) :
    z ≤ w := by
  obtain ⟨c, hc0, hcz⟩ := hw.exists_abs_le z
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  have hnegPart_ge : (1 - θ) • w ≤ (z - w)⁻ := by
    calc (1 - θ) • w = w - θ • w := by rw [sub_smul, one_smul]
      _ ≤ w - z ⊓ w := sub_le_sub_left hzw w
      _ = w + (-z ⊔ -w) := by rw [sub_eq_add_neg, neg_inf]
      _ = (w - z) ⊔ 0 := by rw [add_sup, ← sub_eq_add_neg, add_neg_cancel]
      _ = (z - w)⁻ := by rw [← posPart_neg (z - w), neg_sub]; rfl
  have hposPart_le : (z - w)⁺ ≤ (c * (1 - θ)⁻¹) • (z - w)⁻ := by
    have hp_le_cw : (z - w)⁺ ≤ c • w :=
      (sup_le (sub_le_self z hw.nonneg) hz).trans ((le_abs_self z).trans hcz)
    have hcw_eq : c • w = (c * (1 - θ)⁻¹) • ((1 - θ) • w) := by
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ h1θ.ne', mul_one]
    exact hp_le_cw.trans <| hcw_eq.trans_le <|
      smul_le_smul_of_nonneg_left hnegPart_ge (mul_nonneg hc0 (inv_nonneg.mpr h1θ.le))
  have hdisj : Disjoint (z - w)⁺ (z - w)⁺ := by
    refine disjoint_of_abs_le_right ?_
      (disjoint_smul_right (c * (1 - θ)⁻¹) (disjoint_posPart_negPart (z - w)))
    rw [abs_of_nonneg (posPart_nonneg _),
      abs_of_nonneg (smul_nonneg (mul_nonneg hc0 (inv_nonneg.mpr h1θ.le)) (negPart_nonneg _))]
    exact hposPart_le
  exact sub_nonpos.mp (posPart_eq_zero.mp (disjoint_self_iff.mp hdisj))

/-- **Strong-unit truncation inequality**: in any real vector lattice (without assuming the
Archimedean property), if `w` is a strong order unit, `0 ≤ z`, `g ≤ (1 / 2 : ℝ) • w`, and
`z ⊓ w ≤ g`, then `z ≤ g`. -/
theorem IsStrongOrderUnit.le_of_inf_le_of_le_half_smul {w z g : F}
    (hw : IsStrongOrderUnit w) (hz : 0 ≤ z) (hg : g ≤ (1 / 2 : ℝ) • w) (hzw : z ⊓ w ≤ g) :
    z ≤ g := by
  have hzw_le : z ≤ w :=
    hw.le_self_of_inf_le_smul_of_lt_one hz (by norm_num : (1 / 2 : ℝ) < 1) (hzw.trans hg)
  rwa [inf_eq_left.mpr hzw_le] at hzw

end BasicCalculus

end StrongOrderUnits

/-! ### Section 2: Scalar Stability of Atoms and Atomicity of Finite-Dimensional Vector Lattices -/

section FiniteDimensionalAtomicity
variable {F : Type*} [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
  [Module ℝ F] [PosSMulMono ℝ F]

omit [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F] in
/-- Negating an atom produces an atom. -/
theorem IsAtom.neg {u : F} (hu : IsAtom u) : IsAtom (-u) :=
  ⟨neg_ne_zero.mpr hu.ne_zero, fun _ _ hx hxu hy hyu hxy ↦
    hu.2 hx (by rwa [abs_neg] at hxu) hy (by rwa [abs_neg] at hyu) hxy⟩

omit [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F] in
/-- `-u` is an atom if and only if `u` is an atom. -/
theorem isAtom_neg_iff {u : F} : IsAtom (-u) ↔ IsAtom u :=
  ⟨fun h ↦ neg_neg u ▸ h.neg, IsAtom.neg⟩

/-- Scaling an atom by any nonzero real scalar produces an atom (without assuming the Archimedean
property). -/
theorem IsAtom.smul {r : ℝ} (hr : r ≠ 0) {u : F} (hu : IsAtom u) : IsAtom (r • u) := by
  have hrpos : 0 < |r| := abs_pos.mpr hr
  have hinv_nn : 0 ≤ |r|⁻¹ := inv_nonneg.mpr hrpos.le
  refine ⟨fun h0 ↦ hu.ne_zero (by simpa [inv_smul_smul₀ hr] using congrArg (r⁻¹ • ·) h0),
    fun x y hx hxu hy hyu hxy ↦ ?_⟩
  rw [abs_smul] at hxu hyu
  have hx' : |r|⁻¹ • x ≤ |u| := by
    simpa [inv_smul_smul₀ hrpos.ne'] using smul_le_smul_of_nonneg_left hxu hinv_nn
  have hy' : |r|⁻¹ • y ≤ |u| := by
    simpa [inv_smul_smul₀ hrpos.ne'] using smul_le_smul_of_nonneg_left hyu hinv_nn
  rcases hu.2 (smul_nonneg hinv_nn hx) hx' (smul_nonneg hinv_nn hy) hy'
      (disjoint_smul_left |r|⁻¹ (disjoint_smul_right |r|⁻¹ hxy)) with hx0 | hy0
  · exact Or.inl (by simpa [smul_inv_smul₀ hrpos.ne'] using congrArg (|r| • ·) hx0)
  · exact Or.inr (by simpa [smul_inv_smul₀ hrpos.ne'] using congrArg (|r| • ·) hy0)

/-- Nonzero scalar invariance of `VectorLattice.IsAtom`. -/
theorem isAtom_smul_iff {r : ℝ} (hr : r ≠ 0) {u : F} : IsAtom (r • u) ↔ IsAtom u :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ hr] using h.smul (inv_ne_zero hr), IsAtom.smul hr⟩

omit [Module ℝ F] [PosSMulMono ℝ F] in
private lemma exists_disjoint_pos_pair_of_not_isAtom {v : F} (hv : 0 < v) (hnot : ¬ IsAtom v) :
    ∃ a b : F, 0 < a ∧ a ≤ v ∧ 0 < b ∧ b ≤ v ∧ Disjoint a b := by
  rw [isAtom_iff, abs_of_pos hv] at hnot; push Not at hnot
  obtain ⟨a, b, ha0, hav, hb0, hbv, hab, hane, hbne⟩ := hnot hv.ne'
  exact ⟨a, b, lt_of_le_of_ne ha0 hane.symm, hav, lt_of_le_of_ne hb0 hbne.symm, hbv, hab⟩

/-- **Atomicity of finite-dimensional vector lattices**: every finite-dimensional real vector
lattice `F` (without assuming `IsArchimedeanLatticeGroup F`) is atomic. -/
theorem isAtomic_of_finiteDimensional [FiniteDimensional ℝ F] : IsAtomic F := by
  by_contra hnot_at; rw [isAtomic_iff] at hnot_at; push Not at hnot_at
  obtain ⟨x, hx0, hno_atom⟩ := hnot_at
  let Sub := {v : F // 0 < v ∧ v ≤ x}
  have hsplit : ∀ v : Sub, ∃ p : F × Sub,
      0 < p.1 ∧ p.1 ≤ v.1 ∧ p.2.1 ≤ v.1 ∧ Disjoint p.1 p.2.1 := fun v ↦ by
    obtain ⟨a, b, ha0, hav, hb0, hbv, hab⟩ :=
      exists_disjoint_pos_pair_of_not_isAtom v.2.1 (hno_atom v.1 v.2.1 v.2.2)
    exact ⟨(a, ⟨b, hb0, hbv.trans v.2.2⟩), ha0, hav, hbv, hab⟩
  let bSeq : ℕ → Sub := Nat.rec ⟨x, hx0, le_rfl⟩ fun _ prev ↦ (hsplit prev).choose.2
  let aSeq : ℕ → F := fun n ↦ (hsplit (bSeq n)).choose.1
  have hb_dec : ∀ m d : ℕ, (bSeq (m + d)).1 ≤ (bSeq m).1 := fun m d ↦ by
    induction d with
    | zero => simp
    | succ d ih => exact ((hsplit (bSeq (m + d))).choose_spec.2.2.1).trans ih
  have ha_pos : ∀ n : ℕ, 0 < aSeq n := fun n ↦ (hsplit (bSeq n)).choose_spec.1
  have hlt_disj : ∀ m n : ℕ, m < n → Disjoint (aSeq m) (aSeq n) := fun m n hmn ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    have han_le : aSeq (m + d + 1) ≤ (bSeq (m + 1)).1 := by
      have h1 : aSeq (m + d + 1) ≤ (bSeq (m + d + 1)).1 :=
        (hsplit (bSeq (m + d + 1))).choose_spec.2.1
      have h2 : (bSeq (m + 1 + d)).1 ≤ (bSeq (m + 1)).1 := hb_dec (m + 1) d
      have heq : m + d + 1 = m + 1 + d := by omega
      exact h1.trans (heq ▸ h2)
    refine disjoint_of_abs_le_right ?_ ((hsplit (bSeq m)).choose_spec.2.2.2)
    have ha_eq : |aSeq (m + d + 1)| = aSeq (m + d + 1) := abs_of_pos (ha_pos (m + d + 1))
    have hb_eq : |(bSeq (m + 1)).1| = (bSeq (m + 1)).1 := abs_of_pos (bSeq (m + 1)).2.1
    rwa [ha_eq, hb_eq]
  have hdisj_all : Pairwise fun m n ↦ Disjoint (aSeq m) (aSeq n) := fun m n hmn ↦
    (lt_or_gt_of_ne hmn).elim (hlt_disj m n) fun hgt ↦ (hlt_disj n m hgt).symm
  have hind : LinearIndependent ℝ (fun i : Fin (Module.finrank ℝ F + 1) ↦ aSeq i) :=
    linearIndependent_of_pairwise_disjoint (fun i ↦ (ha_pos i).ne')
      fun i j hij ↦ hdisj_all (Fin.val_ne_of_ne hij)
  have hcard := hind.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard; omega

/-- **Maximal finite disjoint atom family**: in any finite-dimensional real vector lattice `F`
(without assuming `IsArchimedeanLatticeGroup F`), there exist `m ≤ Module.finrank ℝ F` and a family
`e : Fin m → F` of pairwise disjoint strictly positive atoms whose disjoint complement is `{0}`. -/
theorem exists_maximal_disjoint_atoms_of_finiteDimensional [FiniteDimensional ℝ F] :
    ∃ (m : ℕ) (_ : m ≤ Module.finrank ℝ F) (e : Fin m → F),
      (∀ i, 0 < e i) ∧ (∀ i, IsAtom (e i)) ∧
      (Pairwise fun i j ↦ Disjoint (e i) (e j)) ∧
      disjointComplement (Set.range e) = {0} := by
  classical
  let P : ℕ → Prop := fun m ↦
    ∃ e : Fin m → F, (∀ i, 0 < e i ∧ IsAtom (e i)) ∧ Pairwise fun i j ↦ Disjoint (e i) (e j)
  have hP0 : P 0 := ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  have hP_le : ∀ k : ℕ, P k → k ≤ Module.finrank ℝ F := fun k ⟨e, he, hdisj⟩ ↦ by
    have hind := linearIndependent_of_pairwise_disjoint (fun i ↦ (he i).1.ne') hdisj
    simpa [Fintype.card_fin] using hind.fintype_card_le_finrank
  let m : ℕ := Nat.findGreatest P (Module.finrank ℝ F)
  have hm_le : m ≤ Module.finrank ℝ F := Nat.findGreatest_le (Module.finrank ℝ F)
  have hPm : P m := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hnot_succ : ¬ P (m + 1) := fun hsucc ↦
    Nat.findGreatest_is_greatest (Nat.lt_succ_self m) (hP_le (m + 1) hsucc) hsucc
  obtain ⟨e, he, hdisj⟩ := hPm
  refine ⟨m, hm_le, e, fun i ↦ (he i).1, fun i ↦ (he i).2, hdisj,
    Set.Subset.antisymm (fun z hz ↦ ?_)
      (Set.singleton_subset_iff.mpr fun _ _ ↦ disjoint_zero_left _)⟩
  by_contra hzne
  have hz_pos : 0 < |z| := lt_of_le_of_ne (abs_nonneg z) fun h ↦ hzne (abs_eq_zero'.mp h.symm)
  obtain ⟨u, hu_pos, huz, hu_atom⟩ := isAtomic_of_finiteDimensional |z| hz_pos
  have hu_disj : ∀ i : Fin m, Disjoint u (e i) := fun i ↦
    disjoint_of_abs_le_left (by rwa [abs_of_pos hu_pos]) (hz (e i) ⟨i, rfl⟩)
  refine hnot_succ ⟨Fin.snoc e u, Fin.lastCases (by simpa using ⟨hu_pos, hu_atom⟩)
    (fun i ↦ by simpa using he i), fun i j hij ↦ ?_⟩
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => exact (hij rfl).elim
    | cast j => simpa using hu_disj j
  | cast i =>
    induction j using Fin.lastCases with
    | last => simpa using (hu_disj i).symm
    | cast j => exact (by simpa using hdisj fun h ↦ hij (congrArg Fin.castSucc h))

end FiniteDimensionalAtomicity

/-! ### Section 3: Judin's Structure Theorem for Finite-Dimensional Archimedean Vector Lattices -/

section JudinTheorem
variable {F : Type*} [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
  [Module ℝ F] [PosSMulMono ℝ F]

omit [Module ℝ F] [PosSMulMono ℝ F] in
private lemma disjoint_finset_sum_left {ι : Type*} (s : Finset ι) (f : ι → F) (z : F)
    (h : ∀ i ∈ s, Disjoint (f i) z) : Disjoint (∑ i ∈ s, f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact disjoint_zero_left z
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact disjoint_add_left (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

omit [Module ℝ F] [PosSMulMono ℝ F] in
private lemma negPart_finset_sum_of_pairwise_disjoint {ι : Type*} (s : Finset ι) (f : ι → F)
    (hp : (s : Set ι).Pairwise fun i j ↦ Disjoint (f i) (f j)) :
    (∑ i ∈ s, f i)⁻ = ∑ i ∈ s, (f i)⁻ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hd : Disjoint (f a) (∑ i ∈ s, f i) :=
      (disjoint_finset_sum_left s f (f a) fun i hi ↦
        hp (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a s)
          (fun h ↦ ha (h.symm ▸ hi))).symm
    rw [negPart_add_eq_of_disjoint hd,
      ih (hp.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))]

/-- For any finite basis `b : Module.Basis ι ℝ F` (`[Finite ι]`) consisting of pairwise disjoint
strictly positive vectors, `0 ≤ x` if and only if all coordinates `b.repr x i` are nonnegative. -/
theorem nonneg_iff_repr_nonneg_of_pairwise_disjoint {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ F) (hb_pos : ∀ i, 0 < b i)
    (hb_disj : Pairwise fun i j ↦ Disjoint (b i) (b j)) {x : F} :
    0 ≤ x ↔ ∀ i : ι, 0 ≤ b.repr x i := by
  cases nonempty_fintype ι
  refine ⟨fun hx i ↦ ?_, fun h ↦ ?_⟩
  · have hp : (↑(Finset.univ : Finset ι) : Set ι).Pairwise
        fun j k ↦ Disjoint (b.repr x j • b j) (b.repr x k • b k) :=
      fun j _ k _ hjk ↦ disjoint_smul_left _ (disjoint_smul_right _ (hb_disj hjk))
    have hneg_zero : ∑ j : ι, (b.repr x j • b j)⁻ = 0 := by
      rw [← negPart_finset_sum_of_pairwise_disjoint Finset.univ _ hp, b.sum_repr x]
      exact negPart_eq_zero.mpr hx
    have hi_le : (b.repr x i • b i)⁻ ≤ 0 :=
      (Finset.single_le_sum (fun j _ ↦ negPart_nonneg _) (Finset.mem_univ i)).trans_eq hneg_zero
    have hi_nn : 0 ≤ b.repr x i • b i :=
      negPart_eq_zero.mp (le_antisymm hi_le (negPart_nonneg _))
    by_contra hlt; push Not at hlt
    have hpos : 0 < (-b.repr x i) • b i := smul_pos_of_pos_of_pos (neg_pos.mpr hlt) (hb_pos i)
    rw [neg_smul] at hpos; exact (neg_pos.mp hpos).not_ge hi_nn
  · rw [← b.sum_repr x]; exact Finset.sum_nonneg fun i _ ↦ smul_nonneg (h i) (hb_pos i).le

/-- Coordinatewise order characterization for any finite basis of pairwise disjoint strictly
positive vectors: `x ≤ y ↔ ∀ i, b.repr x i ≤ b.repr y i`. -/
theorem le_iff_repr_le_of_pairwise_disjoint {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ F) (hb_pos : ∀ i, 0 < b i)
    (hb_disj : Pairwise fun i j ↦ Disjoint (b i) (b j)) {x y : F} :
    x ≤ y ↔ ∀ i : ι, b.repr x i ≤ b.repr y i := by
  rw [← sub_nonneg, nonneg_iff_repr_nonneg_of_pairwise_disjoint b hb_pos hb_disj]
  exact forall_congr' fun i ↦ by rw [map_sub, Finsupp.sub_apply, sub_nonneg]

/-- **Judin's atom-basis theorem**: every finite-dimensional Archimedean real vector lattice `F`
admits a linear basis `b : Module.Basis (Fin (Module.finrank ℝ F)) ℝ F` consisting of pairwise
disjoint strictly positive atoms. -/
theorem exists_atom_basis_of_finiteDimensional [IsArchimedeanLatticeGroup F]
    [FiniteDimensional ℝ F] :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ F)) ℝ F,
      (∀ i, 0 < b i) ∧ (∀ i, IsAtom (b i)) ∧ Pairwise fun i j ↦ Disjoint (b i) (b j) := by
  classical
  obtain ⟨m, _, e, he_pos, he_atom, he_disj, he_compl⟩ :=
    exists_maximal_disjoint_atoms_of_finiteDimensional (F := F)
  have hproj : ∀ i : Fin m, IsProjectionBand (principalBand (e i)) := fun i ↦
    isProjectionBand_principalBand_of_isAtom (he_atom i)
  have hspan_i : ∀ i : Fin m, principalBand (e i) = Submodule.span ℝ {e i} := fun i ↦
    principalBand_eq_span_of_isAtom (he_atom i)
  let P : Fin m → (F →ₗ[ℝ] F) := fun i ↦ bandProj (principalBand (e i)) (hproj i)
  have hdecomp : ∀ x : F, x = ∑ i : Fin m, P i x := fun x ↦ by
    have hmem_compl : x - ∑ i : Fin m, P i x ∈ disjointComplement (Set.range e) := by
      rintro _ ⟨j, rfl⟩
      have hsplit_sum : ∑ i : Fin m, P i x = P j x + ∑ i ∈ Finset.univ.erase j, P i x :=
        (Finset.add_sum_erase Finset.univ (fun i ↦ P i x) (Finset.mem_univ j)).symm
      rw [show x - ∑ i : Fin m, P i x = (x - P j x) + -(∑ i ∈ Finset.univ.erase j, P i x) by
        rw [hsplit_sum]; abel]
      have h1 : Disjoint (x - P j x) (e j) :=
        sub_bandProj_mem_disjointComplement (principalBand (e j)) (hproj j) x (e j)
          (mem_principalBand_self (e j))
      have h2 : Disjoint (∑ i ∈ Finset.univ.erase j, P i x) (e j) := by
        refine disjoint_finset_sum_left _ _ _ fun i hi ↦ ?_
        have hPi_mem : P i x ∈ Submodule.span ℝ {e i} :=
          hspan_i i ▸ bandProj_mem (principalBand (e i)) (hproj i) x
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hPi_mem
        exact hr ▸ disjoint_smul_left r (he_disj (Finset.ne_of_mem_erase hi))
      exact disjoint_add_left h1 (disjoint_neg_left.mpr h2)
    rw [he_compl, Set.mem_singleton_iff] at hmem_compl
    exact sub_eq_zero.mp hmem_compl
  have htop_le : (⊤ : Submodule ℝ F) ≤ Submodule.span ℝ (Set.range e) := fun x _ ↦ by
    rw [hdecomp x]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self i))
      (hspan_i i ▸ bandProj_mem (principalBand (e i)) (hproj i) x)
  let b₀ : Module.Basis (Fin m) ℝ F :=
    Module.Basis.mk (linearIndependent_of_pairwise_disjoint (fun i ↦ (he_pos i).ne') he_disj)
      htop_le
  have hcard : Module.finrank ℝ F = m := by
    simpa [Fintype.card_fin] using Module.finrank_eq_card_basis b₀
  let σ : Fin m ≃ Fin (Module.finrank ℝ F) := finCongr hcard.symm
  let b : Module.Basis (Fin (Module.finrank ℝ F)) ℝ F := b₀.reindex σ
  have hb_apply : ∀ i : Fin (Module.finrank ℝ F), b i = e (σ.symm i) := fun i ↦ by simp [b, b₀]
  refine ⟨b, fun i ↦ hb_apply i ▸ he_pos (σ.symm i),
    fun i ↦ hb_apply i ▸ he_atom (σ.symm i), fun i j hij ↦ ?_⟩
  dsimp only; rw [hb_apply i, hb_apply j]; exact he_disj (σ.symm.injective.ne hij)

section JudinEquiv
variable (F) [IsArchimedeanLatticeGroup F] [FiniteDimensional ℝ F]

/-- Canonical chosen basis of pairwise disjoint positive atoms on a finite-dimensional Archimedean
real vector lattice `F`. -/
noncomputable def judinAtomBasis : Module.Basis (Fin (Module.finrank ℝ F)) ℝ F :=
  (exists_atom_basis_of_finiteDimensional (F := F)).choose

/-- Every vector in `judinAtomBasis F` is strictly positive. -/
theorem judinAtomBasis_pos (i : Fin (Module.finrank ℝ F)) : 0 < judinAtomBasis F i :=
  (exists_atom_basis_of_finiteDimensional (F := F)).choose_spec.1 i

/-- Every vector in `judinAtomBasis F` is an atom. -/
theorem judinAtomBasis_isAtom (i : Fin (Module.finrank ℝ F)) : IsAtom (judinAtomBasis F i) :=
  (exists_atom_basis_of_finiteDimensional (F := F)).choose_spec.2.1 i

/-- Distinct vectors in `judinAtomBasis F` are disjoint. -/
theorem judinAtomBasis_pairwise_disjoint :
    Pairwise fun i j ↦ Disjoint (judinAtomBasis F i) (judinAtomBasis F j) :=
  (exists_atom_basis_of_finiteDimensional (F := F)).choose_spec.2.2

/-- **Judin's linear isomorphism** `F ≃ₗ[ℝ] (Fin (Module.finrank ℝ F) → ℝ)` sending each element to
its coordinates in `judinAtomBasis F`. -/
noncomputable def judinLinearEquiv : F ≃ₗ[ℝ] (Fin (Module.finrank ℝ F) → ℝ) :=
  (judinAtomBasis F).equivFun

/-- Definitional unfolding of `VectorLattice.judinLinearEquiv`. -/
lemma judinLinearEquiv_def : judinLinearEquiv F = (judinAtomBasis F).equivFun := rfl

/-- Evaluating `judinLinearEquiv F x` at coordinate `i` gives `(judinAtomBasis F).repr x i`. -/
lemma judinLinearEquiv_apply (x : F) (i : Fin (Module.finrank ℝ F)) :
    judinLinearEquiv F x i = (judinAtomBasis F).repr x i := rfl

/-- Inverse formula for `judinLinearEquiv F`: linear combination of `judinAtomBasis F`. -/
@[simp, grind =] theorem judinLinearEquiv_symm_apply (c : Fin (Module.finrank ℝ F) → ℝ) :
    (judinLinearEquiv F).symm c = ∑ i, c i • judinAtomBasis F i :=
  (judinAtomBasis F).equivFun_symm_apply c

/-- `judinLinearEquiv F` preserves and reflects the lattice partial order. -/
@[simp] theorem judinLinearEquiv_le_iff {x y : F} :
    judinLinearEquiv F x ≤ judinLinearEquiv F y ↔ x ≤ y :=
  (le_iff_repr_le_of_pairwise_disjoint (judinAtomBasis F)
    (judinAtomBasis_pos F) (judinAtomBasis_pairwise_disjoint F)).symm

/-- `judinLinearEquiv F` preserves and reflects nonnegativity. -/
@[simp] theorem judinLinearEquiv_nonneg_iff {x : F} :
    0 ≤ judinLinearEquiv F x ↔ 0 ≤ x := by
  simpa using judinLinearEquiv_le_iff F (x := 0) (y := x)

/-- **Judin's order isomorphism** `F ≃o (Fin (Module.finrank ℝ F) → ℝ)` onto Euclidean coordinate
space with the coordinatewise order, sharing the underlying map of `judinLinearEquiv F`. -/
noncomputable def judinOrderIso : F ≃o (Fin (Module.finrank ℝ F) → ℝ) where
  toEquiv := (judinLinearEquiv F).toEquiv
  map_rel_iff' := judinLinearEquiv_le_iff F

/-- Coercing `judinOrderIso F` to a function yields `judinLinearEquiv F`. -/
@[simp, grind =] lemma coe_judinOrderIso : ⇑(judinOrderIso F) = judinLinearEquiv F := rfl

/-- Coercing `(judinOrderIso F).symm` to a function yields `(judinLinearEquiv F).symm`. -/
@[simp, grind =]
lemma coe_judinOrderIso_symm : ⇑(judinOrderIso F).symm = (judinLinearEquiv F).symm := rfl

/-- Pointwise agreement of `judinOrderIso F` and `judinLinearEquiv F`. -/
lemma judinOrderIso_apply (x : F) : judinOrderIso F x = judinLinearEquiv F x := rfl

/-- Pointwise agreement of `(judinOrderIso F).symm` and `(judinLinearEquiv F).symm`. -/
lemma judinOrderIso_symm_apply (c : Fin (Module.finrank ℝ F) → ℝ) :
    (judinOrderIso F).symm c = (judinLinearEquiv F).symm c := rfl

/-- `judinLinearEquiv F` preserves binary suprema `⊔`. -/
@[simp] theorem judinLinearEquiv_map_sup (x y : F) :
    judinLinearEquiv F (x ⊔ y) = judinLinearEquiv F x ⊔ judinLinearEquiv F y :=
  (judinOrderIso F).map_sup x y

/-- `judinLinearEquiv F` preserves binary infima `⊓`. -/
@[simp] theorem judinLinearEquiv_map_inf (x y : F) :
    judinLinearEquiv F (x ⊓ y) = judinLinearEquiv F x ⊓ judinLinearEquiv F y :=
  (judinOrderIso F).map_inf x y

/-- `judinLinearEquiv F` preserves positive parts `x⁺`. -/
@[simp] theorem judinLinearEquiv_map_posPart (x : F) :
    judinLinearEquiv F x⁺ = (judinLinearEquiv F x)⁺ := by
  rw [posPart_def, judinLinearEquiv_map_sup, map_zero, posPart_def]

/-- `judinLinearEquiv F` preserves negative parts `x⁻`. -/
@[simp] theorem judinLinearEquiv_map_negPart (x : F) :
    judinLinearEquiv F x⁻ = (judinLinearEquiv F x)⁻ := by
  rw [negPart_def, judinLinearEquiv_map_sup, map_neg, map_zero, negPart_def]

/-- `judinLinearEquiv F` preserves lattice moduli `|x|`. -/
@[simp] theorem judinLinearEquiv_map_abs (x : F) :
    judinLinearEquiv F |x| = |judinLinearEquiv F x| := by
  rw [abs, judinLinearEquiv_map_sup, map_neg, abs]

end JudinEquiv

end JudinTheorem

/-! ### Section 4: Strong Order Units and Tail Bounds Without Archimedeanness -/

section TailBoundsWithoutArchimedean
variable {F : Type*} [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
  [Module ℝ F] [PosSMulMono ℝ F]

omit [Module ℝ F] [PosSMulMono ℝ F] in
private lemma abs_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → F) :
    |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (abs_add_le _ _).trans (add_le_add_right ih _)

private lemma exists_upper_bound_fin {Λ : Type*} [Preorder Λ] [Nonempty Λ] [IsDirectedOrder Λ] :
    ∀ {m : ℕ} (b : Fin m → Λ), ∃ β_star : Λ, ∀ i : Fin m, b i ≤ β_star
  | 0, _ => ⟨Classical.arbitrary Λ, fun i ↦ i.elim0⟩
  | m + 1, b => by
    obtain ⟨β₁, hβ₁⟩ := exists_upper_bound_fin (fun i : Fin m ↦ b i.castSucc)
    obtain ⟨β₂, h₁, h₂⟩ := exists_ge_ge β₁ (b (Fin.last m))
    exact ⟨β₂, Fin.lastCases h₂ fun i ↦ (hβ₁ i).trans h₁⟩

/-- For any finite `ℝ`-basis `b : Module.Basis ι ℝ F` (`[Fintype ι]`), the sum of moduli
`∑ i, |b i|` is a strong order unit of `F` (without assuming `IsArchimedeanLatticeGroup F`). -/
theorem isStrongOrderUnit_sum_abs_basis {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ F) :
    IsStrongOrderUnit (∑ i : ι, |b i|) := by
  set w : F := ∑ i : ι, |b i|
  refine ⟨Finset.sum_nonneg fun i _ ↦ abs_nonneg (b i), fun y ↦ ?_⟩
  refine ⟨∑ i : ι, |b.repr y i|, Finset.sum_nonneg fun i _ ↦ abs_nonneg _, ?_⟩
  calc |y| = |∑ i : ι, b.repr y i • b i| := by rw [b.sum_repr y]
    _ ≤ ∑ i : ι, |b.repr y i • b i| := abs_finset_sum_le Finset.univ _
    _ = ∑ i : ι, |b.repr y i| • |b i| := Finset.sum_congr rfl fun i _ ↦ abs_smul _ _
    _ ≤ ∑ i : ι, |b.repr y i| • w := Finset.sum_le_sum fun i _ ↦
        smul_le_smul_of_nonneg_left
          (Finset.single_le_sum (fun j _ ↦ abs_nonneg (b j)) (Finset.mem_univ i)) (abs_nonneg _)
    _ = (∑ i : ι, |b.repr y i|) • w := Finset.sum_smul.symm

/-- **Existence of strong order units in finite-dimensional vector lattices**: every
finite-dimensional real vector lattice `F` (Archimedean or not) admits a strong order unit. -/
theorem exists_isStrongOrderUnit_of_finiteDimensional [FiniteDimensional ℝ F] :
    ∃ w : F, IsStrongOrderUnit w :=
  ⟨∑ i, |Module.finBasis ℝ F i|, isStrongOrderUnit_sum_abs_basis (Module.finBasis ℝ F)⟩

/-- **Strong-unit decreasing-net tail bound (without Archimedeanness)**: in any finite-dimensional
real vector lattice `F` (without assuming `IsArchimedeanLatticeGroup F`), for every strong order
unit `w`, real `ε > 0`, and net `g : Λ → F` on a nonempty directed set decreasing to `0`
(`TendstoDown g 0`), there exists `β₀ : Λ` such that `g β ≤ ε • w` for all `β ≥ β₀`. -/
theorem IsStrongOrderUnit.exists_le_smul_of_tendstoDown [FiniteDimensional ℝ F]
    {Λ : Type*} [Preorder Λ] [Nonempty Λ] [IsDirectedOrder Λ]
    {w : F} (hw : IsStrongOrderUnit w) {ε : ℝ} (hε : 0 < ε)
    {g : Λ → F} (hg : TendstoDown g 0) :
    ∃ β₀ : Λ, ∀ β ≥ β₀, g β ≤ ε • w := by
  by_contra hnot; push Not at hnot
  have hall_not_le : ∀ β : Λ, ¬ g β ≤ ε • w := fun β hle ↦ by
    obtain ⟨γ, hβγ, hnotγ⟩ := hnot β; exact hnotγ ((hg.antitone hβγ).trans hle)
  let h : Λ → F := fun β ↦ (g β - ε • w)⁺
  have hh_pos : ∀ β : Λ, 0 < h β := fun β ↦
    lt_of_le_of_ne (posPart_nonneg _) fun h0 ↦
      hall_not_le β (sub_nonpos.mp (posPart_eq_zero.mp h0.symm))
  have hh_anti : Antitone h := fun _ _ hle ↦
    sup_le_sup_right (sub_le_sub_right (hg.antitone hle) (ε • w)) 0
  obtain ⟨m, _, e, he_pos, he_atom, _, he_compl⟩ :=
    exists_maximal_disjoint_atoms_of_finiteDimensional (F := F)
  have hex_atom : ∃ i₀ : Fin m, ∀ β : Λ, 0 < h β ⊓ e i₀ := by
    by_contra hnone; push Not at hnone
    have hzero : ∀ i : Fin m, ∃ β : Λ, h β ⊓ e i = 0 := fun i ↦ by
      obtain ⟨β, hnot_pos⟩ := hnone i
      refine ⟨β, ?_⟩
      by_contra hne
      exact hnot_pos (lt_of_le_of_ne (le_inf (hh_pos β).le (he_pos i).le) (Ne.symm hne))
    obtain ⟨β_star, hβ_star⟩ := exists_upper_bound_fin (fun i : Fin m ↦ (hzero i).choose)
    have hmem_compl : h β_star ∈ disjointComplement (Set.range e) := by
      rintro _ ⟨i, rfl⟩
      rw [disjoint_iff_of_nonneg (hh_pos β_star).le (he_pos i).le]
      exact le_antisymm
        ((inf_le_inf_right (e i) (hh_anti (hβ_star i))).trans_eq (hzero i).choose_spec)
        (le_inf (hh_pos β_star).le (he_pos i).le)
    rw [he_compl, Set.mem_singleton_iff] at hmem_compl
    exact (hh_pos β_star).ne' hmem_compl
  obtain ⟨i₀, hi₀⟩ := hex_atom
  obtain ⟨lam, _, hlam⟩ := hw.exists_abs_le (e i₀)
  have hei₀_le : e i₀ ≤ max lam 1 • w := by
    rw [abs_of_pos (he_pos i₀)] at hlam
    exact hlam.trans (smul_le_smul_of_nonneg_right' (le_max_left lam 1) hw.nonneg)
  have hmax_pos : 0 < max lam 1 := lt_of_lt_of_le zero_lt_one (le_max_right lam 1)
  let c : ℝ := ε * (max lam 1)⁻¹
  have hc_pos : 0 < c := mul_pos hε (inv_pos.mpr hmax_pos)
  let a : F := c • e i₀
  have ha_pos : 0 < a := smul_pos_of_pos_of_pos hc_pos (he_pos i₀)
  have ha_atom : IsAtom a := (he_atom i₀).smul hc_pos.ne'
  have ha_le_εw : a ≤ ε • w :=
    (smul_le_smul_of_nonneg_left hei₀_le hc_pos.le).trans_eq <| by
      rw [smul_smul, show c * max lam 1 = ε by
        dsimp [c]; rw [mul_assoc, inv_mul_cancel₀ hmax_pos.ne', mul_one]]
  let δ : ℝ := min c 1
  have hδ_pos : 0 < δ := lt_min hc_pos zero_lt_one
  have hha_pos : ∀ β : Λ, 0 < h β ⊓ a := fun β ↦ by
    have hδ_le : δ • (h β ⊓ e i₀) ≤ h β ⊓ a := by
      rw [smul_inf_of_nonneg hδ_pos.le]
      refine inf_le_inf ?_ (smul_le_smul_of_nonneg_right' (min_le_left c 1) (he_pos i₀).le)
      simpa using smul_le_smul_of_nonneg_right' (min_le_right c 1) (hh_pos β).le
    exact (smul_pos_of_pos_of_pos hδ_pos (hi₀ β)).trans_le hδ_le
  have ha_le_g : ∀ β : Λ, a ≤ g β := fun β ↦ by
    let uβ : F := (g β - ε • w)⁺ ⊓ a
    let vβ : F := (g β - ε • w)⁻ ⊓ a
    have huβ_pos : 0 < uβ := hha_pos β
    have hvβ_nn : 0 ≤ vβ := le_inf (negPart_nonneg _) ha_pos.le
    have huv_disj : Disjoint uβ vβ := by
      refine disjoint_of_abs_le_left ?_ (disjoint_of_abs_le_right ?_
        (disjoint_posPart_negPart (g β - ε • w)))
      · rw [abs_of_pos huβ_pos, abs_of_nonneg (posPart_nonneg _)]; exact inf_le_left
      · rw [abs_of_nonneg hvβ_nn, abs_of_nonneg (negPart_nonneg _)]; exact inf_le_left
    have hvβ_zero : vβ = 0 :=
      (ha_atom.2 huβ_pos.le (by rw [abs_of_pos ha_pos]; exact inf_le_right)
        hvβ_nn (by rw [abs_of_pos ha_pos]; exact inf_le_right) huv_disj).resolve_left huβ_pos.ne'
    have hpos_le_neg : (a - g β)⁺ ≤ (g β - ε • w)⁻ :=
      (sup_le_sup_right ((sub_le_sub_right ha_le_εw (g β)).trans_eq
        (neg_sub (g β) (ε • w)).symm) 0).trans_eq (posPart_neg (g β - ε • w))
    have hpos_zero : (a - g β)⁺ = 0 :=
      le_antisymm ((le_inf hpos_le_neg (sup_le (sub_le_self a (hg.nonneg β)) ha_pos.le)).trans_eq
        hvβ_zero) (posPart_nonneg _)
    exact sub_nonpos.mp (posPart_eq_zero.mp hpos_zero)
  exact ha_pos.not_ge (hg.isGLB.2 (by rintro _ ⟨β, rfl⟩; exact ha_le_g β))

/-- **Eventual truncation elimination along decreasing nets**: in any finite-dimensional real vector
lattice `F` (without assuming `IsArchimedeanLatticeGroup F`), for every strong order unit `w` and
every net `g : Λ → F` on a nonempty directed set with `TendstoDown g 0`, there exists `β₀ : Λ` such
that for all `β ≥ β₀` and all `z ≥ 0`, `z ⊓ w ≤ g β` implies `z ≤ g β`. -/
theorem IsStrongOrderUnit.exists_tendstoDown_imp_le [FiniteDimensional ℝ F]
    {Λ : Type*} [Preorder Λ] [Nonempty Λ] [IsDirectedOrder Λ]
    {w : F} (hw : IsStrongOrderUnit w) {g : Λ → F} (hg : TendstoDown g 0) :
    ∃ β₀ : Λ, ∀ β ≥ β₀, ∀ z : F, 0 ≤ z → z ⊓ w ≤ g β → z ≤ g β := by
  obtain ⟨β₀, hβ₀⟩ := hw.exists_le_smul_of_tendstoDown (by norm_num : (0 : ℝ) < 1 / 2) hg
  exact ⟨β₀, fun β hβ z hz hzw ↦ hw.le_of_inf_le_of_le_half_smul hz (hβ₀ β hβ) hzw⟩

/-- In any finite-dimensional real vector lattice `F` (without assuming
`IsArchimedeanLatticeGroup`), every order-convergent net `OrderTendsto x a` satisfies
`|x α - a| ≤ ε • w` eventually for every strong order unit `w` and every `ε > 0`. -/
theorem IsStrongOrderUnit.exists_abs_sub_le_smul_of_orderTendsto [FiniteDimensional ℝ F]
    {Γ : Type*} [Preorder Γ] {w : F} (hw : IsStrongOrderUnit w) {ε : ℝ} (hε : 0 < ε)
    {x : Γ → F} {a : F} (hx : OrderTendsto x a) :
    ∃ α₀ : Γ, ∀ α ≥ α₀, |x α - a| ≤ ε • w := by
  obtain ⟨Λ, _, _, _, z, hz, hbound⟩ := hx.exists_net
  obtain ⟨β₀, hβ₀⟩ := hw.exists_le_smul_of_tendstoDown hε hz
  obtain ⟨α₀, hα₀⟩ := hbound β₀
  exact ⟨α₀, fun α hα ↦ (hα₀ α hα).trans (hβ₀ β₀ le_rfl)⟩

/-- In a finite-dimensional Archimedean real vector lattice `F` with strong order unit `w`, order
convergence `OrderTendsto x a` coincides with order-unit norm convergence
`∀ ε > 0, ∃ α₀, ∀ α ≥ α₀, |x α - a| ≤ ε • w`. -/
theorem IsStrongOrderUnit.orderTendsto_iff_forall_pos_smul
    [IsArchimedeanLatticeGroup F] [FiniteDimensional ℝ F]
    {Γ : Type*} [Preorder Γ] {w : F} (hw : IsStrongOrderUnit w) {x : Γ → F} {a : F} :
    OrderTendsto x a ↔ ∀ ε : ℝ, 0 < ε → ∃ α₀ : Γ, ∀ α ≥ α₀, |x α - a| ≤ ε • w :=
  ⟨fun hx _ hε ↦ hw.exists_abs_sub_le_smul_of_orderTendsto hε hx,
   fun h ↦ OrderTendsto.of_forall_pos_nat_inv_smul hw.nonneg
     fun n hn ↦ h (n : ℝ)⁻¹ (inv_pos.mpr (Nat.cast_pos.mpr hn))⟩

end TailBoundsWithoutArchimedean

/-- **Existence of a strong order unit with eventual truncation elimination**: every
finite-dimensional real vector lattice `F` (without assuming `IsArchimedeanLatticeGroup F`) admits
a strong order unit `w` such that along every directed net `g : Λ → F` decreasing to `0`, there is
a threshold `β₀` beyond which `0 ≤ z` and `z ⊓ w ≤ g β` imply `z ≤ g β`. -/
theorem exists_isStrongOrderUnit_and_tendstoDown_imp_le.{u, v}
    {F : Type u} [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
    [Module ℝ F] [PosSMulMono ℝ F] [FiniteDimensional ℝ F] :
    ∃ w : F, IsStrongOrderUnit w ∧
      ∀ ⦃Λ : Type v⦄ [Preorder Λ] [Nonempty Λ] [IsDirectedOrder Λ] (g : Λ → F),
        TendstoDown g 0 → ∃ β₀ : Λ, ∀ β ≥ β₀, ∀ z : F, 0 ≤ z → z ⊓ w ≤ g β → z ≤ g β := by
  obtain ⟨w, hw⟩ := exists_isStrongOrderUnit_of_finiteDimensional (F := F)
  exact ⟨w, hw, fun _ _ _ _ _ hg ↦ hw.exists_tendstoDown_imp_le hg⟩

/-! ### Section 5: Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-! #### Finite-Dimensional Positive and Negative Witnesses on `ℝ`, `ℝ × ℝ`, and `Fin d → ℝ` -/

/-- Positive witness: `1 : ℝ` is a strong order unit of `ℝ`. -/
theorem isStrongOrderUnit_one_real : IsStrongOrderUnit (1 : ℝ) :=
  ⟨zero_le_one, fun y ↦ ⟨|y|, abs_nonneg y, by simp⟩⟩

/-- Negative witness: `0 : ℝ` is not a strong order unit of `ℝ`. -/
theorem not_isStrongOrderUnit_zero_real : ¬ IsStrongOrderUnit (0 : ℝ) :=
  not_isStrongOrderUnit_zero

/-- Positive witness: `(1, 1)` is a strong order unit of `ℝ × ℝ`. -/
theorem isStrongOrderUnit_one_one_real_prod : IsStrongOrderUnit ((1, 1) : ℝ × ℝ) :=
  isStrongOrderUnit_one_real.prod isStrongOrderUnit_one_real

/-- Negative witness: `(1, 0)` is strictly positive in `ℝ × ℝ` yet is not a strong order unit. -/
theorem not_isStrongOrderUnit_fst_real_prod : ¬ IsStrongOrderUnit ((1, 0) : ℝ × ℝ) := by
  intro hw; obtain ⟨c, _, hle⟩ := hw.exists_abs_le (0, 1)
  have h2 : |(1 : ℝ)| ≤ c * 0 := hle.2; norm_num at h2

/-- Positive witness: the constant-`1` vector is a strong order unit of `Fin d → ℝ`. -/
theorem isStrongOrderUnit_pi_one (d : ℕ) : IsStrongOrderUnit (fun _ : Fin d ↦ (1 : ℝ)) :=
  IsStrongOrderUnit.pi_of_finite fun _ ↦ isStrongOrderUnit_one_real

/-! #### Non-Archimedean Sharpness of Judin's Theorem and Generality of Strong-Unit Tail Bounds -/

private def realLexProdLinearEquiv : (ℝ ×ₗ ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun := ofLex; invFun := toLex
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv _ := rfl; right_inv _ := rfl

private lemma posSMulMono_realLexProd : PosSMulMono ℝ (ℝ ×ₗ ℝ) where
  smul_le_smul_of_nonneg_left r hr _ _ hxy := by
    rcases hr.eq_or_lt with rfl | hpos
    · simp
    · rcases Prod.Lex.le_iff.mp hxy with hlt | ⟨heq, hle⟩
      · exact Prod.Lex.le_iff.mpr (Or.inl (mul_lt_mul_of_pos_left hlt hpos))
      · exact Prod.Lex.le_iff.mpr (Or.inr ⟨congrArg (r * ·) heq, mul_le_mul_of_nonneg_left hle hr⟩)

private lemma finiteDimensional_realLexProd : FiniteDimensional ℝ (ℝ ×ₗ ℝ) :=
  Module.Finite.equiv realLexProdLinearEquiv.symm

/-- The lexicographic real plane `ℝ ×ₗ ℝ` has real dimension `2`. -/
theorem finrank_realLexProd : Module.finrank ℝ (ℝ ×ₗ ℝ) = 2 := by
  rw [realLexProdLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- **Sharpness of the Archimedean hypothesis in Judin's theorem**: although `ℝ ×ₗ ℝ` is a
2-dimensional real vector lattice, there is no order isomorphism `(ℝ ×ₗ ℝ) ≃o (Fin 2 → ℝ)`. -/
theorem isEmpty_realLexProd_orderIso_fin_two : IsEmpty ((ℝ ×ₗ ℝ) ≃o (Fin 2 → ℝ)) := by
  refine ⟨fun φ ↦ ?_⟩
  let u : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  rcases le_total (φ.symm u) (φ.symm v) with hle | hle
  · have h0 : (1 : ℝ) ≤ 0 := by simpa [u, v] using (show u ≤ v by simpa using φ.monotone hle) 0
    linarith
  · have h1 : (1 : ℝ) ≤ 0 := by simpa [u, v] using (show v ≤ u by simpa using φ.monotone hle) 1
    linarith

/-- Dimension-matched form of non-Archimedean sharpness on `ℝ ×ₗ ℝ`: there is no order isomorphism
`(ℝ ×ₗ ℝ) ≃o (Fin (Module.finrank ℝ (ℝ ×ₗ ℝ)) → ℝ)`. -/
theorem isEmpty_realLexProd_orderIso_fin_finrank :
    IsEmpty ((ℝ ×ₗ ℝ) ≃o (Fin (Module.finrank ℝ (ℝ ×ₗ ℝ)) → ℝ)) := by
  refine ⟨fun φ ↦ isEmpty_realLexProd_orderIso_fin_two.false ?_⟩
  let σ : Fin (Module.finrank ℝ (ℝ ×ₗ ℝ)) ≃ Fin 2 := finCongr finrank_realLexProd
  refine φ.trans { toEquiv := Equiv.arrowCongr σ (Equiv.refl ℝ), map_rel_iff' := fun {f g} ↦ ?_ }
  exact ⟨fun h i ↦ by simpa [σ] using h (σ i), fun h j ↦ h (σ.symm j)⟩

/-- **Non-Archimedean positive witness for strong order units and tail bounds**: on the
non-Archimedean 2-dimensional plane `ℝ ×ₗ ℝ`, `toLex (1, 0)` is a strong order unit (in contrast to
`(1, 0)` in `ℝ × ℝ`) and satisfies decreasing-net tail bounds without
`IsArchimedeanLatticeGroup`. -/
theorem isStrongOrderUnit_fst_realLexProd :
    IsStrongOrderUnit (toLex ((1 : ℝ), (0 : ℝ))) := by
  refine ⟨Prod.Lex.toLex_le_toLex.mpr (Or.inl zero_lt_one), fun y ↦ ?_⟩
  have hfst : (ofLex |y|).1 = |(ofLex y).1| := by
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
      exact (abs_of_nonneg
        ((Prod.Lex.le_iff.mp hy).elim le_of_lt fun h ↦ by simpa using h.1.le)).symm
    · rw [abs_of_nonpos hy]; change -(ofLex y).1 = |(ofLex y).1|
      exact (abs_of_nonpos
        ((Prod.Lex.le_iff.mp hy).elim le_of_lt fun h ↦ by simpa using h.1.le)).symm
  refine ⟨|(ofLex y).1| + 1, add_nonneg (abs_nonneg _) zero_le_one, Prod.Lex.le_iff.mpr (Or.inl ?_)⟩
  change (ofLex |y|).1 < (|(ofLex y).1| + 1) * 1
  rw [hfst, mul_one]; linarith

/-- Non-Archimedean instantiation of `IsStrongOrderUnit.exists_le_smul_of_tendstoDown` on
`ℝ ×ₗ ℝ`. -/
theorem exists_le_smul_fst_realLexProd_of_tendstoDown
    {Λ : Type*} [Preorder Λ] [Nonempty Λ] [IsDirectedOrder Λ]
    {ε : ℝ} (hε : 0 < ε) {g : Λ → ℝ ×ₗ ℝ} (hg : TendstoDown g 0) :
    ∃ β₀ : Λ, ∀ β ≥ β₀, g β ≤ ε • toLex ((1 : ℝ), (0 : ℝ)) := by
  let _ : PosSMulMono ℝ (ℝ ×ₗ ℝ) := posSMulMono_realLexProd
  let _ : FiniteDimensional ℝ (ℝ ×ₗ ℝ) := finiteDimensional_realLexProd
  exact isStrongOrderUnit_fst_realLexProd.exists_le_smul_of_tendstoDown hε hg

/-! #### Infinite-Dimensional Sharpness on `EventuallyConstSeq` -/

section EventuallyConstSeqWitness

open PaperLib

private lemma isArchimedean_eventuallyConstSeq :
    IsArchimedeanLatticeGroup EventuallyConstSeq := by
  rw [isArchimedeanLatticeGroup_iff]; intro f g hf hg hbound; ext n
  exact IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le (hf n) (hg n) fun k ↦ hbound k n

/-- `EventuallyConstSeq` is not finite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_eventuallyConstSeq :
    ¬ FiniteDimensional ℝ EventuallyConstSeq := by
  intro hfin
  let u : ℕ → EventuallyConstSeq := fun k ↦ EventuallyConstSeq.ofFinsupp (Finsupp.single k 1)
  have hu_pos : ∀ k : ℕ, (u k : EventuallyConstSeq) ≠ 0 := fun k h0 ↦ by
    have h1 : (u k).1 k = 0 := congrFun (congrArg Subtype.val h0) k; simp [u] at h1
  have hu_disj : Pairwise fun j k ↦ Disjoint (u j) (u k) := fun j k hjk ↦ by
    dsimp only; rw [disjoint_iff]; ext n; change min |(u j).1 n| |(u k).1 n| = 0
    by_cases hnj : n = j
    · subst hnj; simp [u, Finsupp.single_eq_of_ne hjk]
    · simp [u, Finsupp.single_eq_of_ne hnj]
  have hind : LinearIndependent ℝ
      (fun i : Fin (Module.finrank ℝ EventuallyConstSeq + 1) ↦ u i) :=
    linearIndependent_of_pairwise_disjoint (fun i ↦ hu_pos i)
      fun i j hij ↦ hu_disj (Fin.val_ne_of_ne hij)
  have hcard := hind.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard; omega

/-- The constant-`1` sequence `1 : EventuallyConstSeq` is a strong order unit of
`EventuallyConstSeq`. -/
theorem isStrongOrderUnit_one_eventuallyConstSeq :
    IsStrongOrderUnit (1 : EventuallyConstSeq) := by
  refine ⟨fun _ ↦ zero_le_one, fun f ↦ ?_⟩
  let c : ℝ := |f.eventualLimit| + ∑ k ∈ f.residualFinsupp.support, |f.residualFinsupp k|
  have hc0 : 0 ≤ c :=
    add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun k _ ↦ abs_nonneg (f.residualFinsupp k))
  refine ⟨c, hc0, fun n ↦ ?_⟩
  have habs_f : (|f| : EventuallyConstSeq).1 n = |f.1 n| := rfl
  rw [habs_f]; change |f.1 n| ≤ c * 1; rw [mul_one]
  have hdecomp : f.1 n = f.eventualLimit + f.residualFinsupp n := by
    rw [EventuallyConstSeq.residualFinsupp_apply]; ring
  have hres_le : |f.residualFinsupp n| ≤
      ∑ k ∈ f.residualFinsupp.support, |f.residualFinsupp k| := by
    by_cases hmem : n ∈ f.residualFinsupp.support
    · exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (f.residualFinsupp k)) hmem
    · rw [Finsupp.notMem_support_iff.mp hmem, abs_zero]
      exact Finset.sum_nonneg fun k _ ↦ abs_nonneg (f.residualFinsupp k)
  exact (congrArg abs hdecomp).trans_le ((abs_add_le _ _).trans (add_le_add le_rfl hres_le))

private def strongUnitTailSeq (k : ℕ) : EventuallyConstSeq :=
  ⟨fun n ↦ if k ≤ n then 1 else 0, 1,
    (Set.finite_lt_nat k).subset fun n hn ↦ by
      simp only [Set.mem_ofPred_eq] at hn ⊢
      by_contra hge; exact hn (by simp [not_lt.mp hge])⟩

private lemma tendstoDown_strongUnitTailSeq :
    TendstoDown strongUnitTailSeq (0 : EventuallyConstSeq) := by
  refine ⟨fun j k hjk n ↦ ?_, ?_, ?_⟩
  · change (if k ≤ n then (1 : ℝ) else 0) ≤ if j ≤ n then 1 else 0
    split_ifs with hkn hjn
    · exact le_rfl
    · exact (hjn (hjk.trans hkn)).elim
    · exact zero_le_one
    · exact le_rfl
  · rintro _ ⟨k, rfl⟩ n; change (0 : ℝ) ≤ if k ≤ n then 1 else 0; split_ifs <;> norm_num
  · intro w hw n
    simpa [strongUnitTailSeq] using (hw ⟨n + 1, rfl⟩ n : w.1 n ≤ (strongUnitTailSeq (n + 1)).1 n)

/-- **Infinite-dimensional sharpness of `IsStrongOrderUnit.exists_le_smul_of_tendstoDown` and
`exists_isStrongOrderUnit_and_tendstoDown_imp_le`**: `EventuallyConstSeq` is an Archimedean
infinite-dimensional real vector lattice with strong order unit `1`, and the tail-indicator
sequence `u_k = 1_{[k, ∞)}` satisfies `TendstoDown u 0`, yet for every `k : ℕ`, `u k` fails
`u k ≤ (1 / 2) • 1` and fails truncation elimination (`∃ z ≥ 0, z ⊓ 1 ≤ u k ∧ ¬ z ≤ u k`). -/
theorem exists_tendstoDown_not_le_half_smul_eventuallyConstSeq :
    IsArchimedeanLatticeGroup EventuallyConstSeq ∧
      ¬ FiniteDimensional ℝ EventuallyConstSeq ∧
      IsStrongOrderUnit (1 : EventuallyConstSeq) ∧
      ∃ u : ℕ → EventuallyConstSeq,
        TendstoDown u 0 ∧
        (∀ k : ℕ, ¬ u k ≤ (1 / 2 : ℝ) • (1 : EventuallyConstSeq)) ∧
        (∀ k : ℕ, ∃ z : EventuallyConstSeq, 0 ≤ z ∧ z ⊓ 1 ≤ u k ∧ ¬ z ≤ u k) := by
  refine ⟨isArchimedean_eventuallyConstSeq, not_finiteDimensional_eventuallyConstSeq,
    isStrongOrderUnit_one_eventuallyConstSeq, strongUnitTailSeq,
    tendstoDown_strongUnitTailSeq, fun k hle ↦ ?_, fun k ↦ ?_⟩
  · have hk := hle k
    change (if k ≤ k then (1 : ℝ) else 0) ≤ (1 / 2 : ℝ) * 1 at hk
    simp only [le_refl, ite_true, mul_one] at hk; linarith
  · refine ⟨(2 : ℝ) • strongUnitTailSeq k,
      smul_nonneg zero_le_two (tendstoDown_strongUnitTailSeq.nonneg k), fun n ↦ ?_, fun hle ↦ ?_⟩
    · change min ((2 : ℝ) * if k ≤ n then 1 else 0) 1 ≤ if k ≤ n then 1 else 0
      split_ifs <;> norm_num
    · have hk := hle k
      change (2 : ℝ) * (if k ≤ k then 1 else 0) ≤ if k ≤ k then 1 else 0 at hk
      simp only [le_refl, ite_true, mul_one] at hk; linarith

end EventuallyConstSeqWitness

end Witnesses

end VectorLattice
