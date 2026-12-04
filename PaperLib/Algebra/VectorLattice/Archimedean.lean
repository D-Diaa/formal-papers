module

public import PaperLib.Algebra.Order.ArchimedeanLatticeGroup

import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Archimedean Vector Lattices, Existence-Guarded Extrema, and Riesz Identities

Foundational real vector-lattice (Riesz-space) infrastructure built on
`PaperLib.Algebra.Order.ArchimedeanLatticeGroup`:

1. **Positive cone**: `VectorLattice.positiveCone F = {x : F | 0 ≤ x}` and its closure laws.
2. **Archimedean characterization**: equivalence of `IsArchimedeanLatticeGroup F` with
   $\inf \{n^{-1} u \mid n \in \mathbb{N},\, n > 0\} = 0$ for every $u \ge 0$, plus
   $\varepsilon$-perturbation comparison criteria.
3. **Existence-guarded extrema**: `VectorLattice.latticeInf` and `VectorLattice.latticeSup`
   (defaulting to `0` when absent) with translation, scaling, negation, and `sInf`/`sSup` APIs.
4. **Riesz identities**: nonnegative scaling of `⊔`/`⊓`, `posPart`, `negPart`, and `|·|`,
   subadditivity of `posPart`, $|w| = w + 2 w^-$, and a finite uniform partition infimum identity.
5. **Non-vacuity and separation witnesses**: positive witnesses on `ℝ` and `ℝ × ℝ`, and the
   non-Archimedean witness on `ℝ ×ₗ ℝ`.

## Main declarations

- `VectorLattice.positiveCone`, `VectorLattice.isArchimedeanLatticeGroup_iff_isGLB_nat_inv_smul`,
  `IsArchimedeanLatticeGroup.le_zero_of_forall_pos_smul`,
  `IsArchimedeanLatticeGroup.le_of_forall_add_pos_smul`,
  `IsArchimedeanLatticeGroup.eq_of_abs_le_forall_pos_smul`
- `VectorLattice.latticeInf`, `VectorLattice.latticeSup`, `VectorLattice.isGLB_latticeInf`,
  `VectorLattice.isLUB_latticeSup`, `VectorLattice.isGLB_image_smul_of_pos`,
  `VectorLattice.isLUB_image_smul_of_pos`, `VectorLattice.isGLB_neg_iff_isLUB`
- `VectorLattice.smul_sup_of_nonneg`, `VectorLattice.smul_inf_of_nonneg`,
  `VectorLattice.posPart_smul_of_nonneg`, `VectorLattice.negPart_smul_of_nonneg`,
  `VectorLattice.abs_smul`, `VectorLattice.posPart_add_le`,
  `VectorLattice.abs_eq_add_two_smul_negPart`, `VectorLattice.finset_inf_partition_eq_zero`
- `VectorLattice.not_isArchimedeanLatticeGroup_realLexProd`,
  `VectorLattice.exists_nonneg_not_isGLB_nat_inv_smul_realLexProd`
-/

@[expose] public section

namespace VectorLattice

/-! ### Positive Cone -/

section PositiveCone

/-- The positive cone $F^+ = \{x \in F \mid 0 \le x\}$ of an ordered type with zero. -/
def positiveCone (F : Type*) [Zero F] [LE F] : Set F := {x : F | 0 ≤ x}

/-- Definitional unfolding of `VectorLattice.positiveCone`. -/
lemma positiveCone_def (F : Type*) [Zero F] [LE F] : positiveCone F = {x : F | 0 ≤ x} := rfl

/-- Membership in `VectorLattice.positiveCone F` is equivalent to `0 ≤ x`. -/
@[simp, grind =]
lemma mem_positiveCone {F : Type*} [Zero F] [LE F] {x : F} :
    x ∈ positiveCone F ↔ 0 ≤ x := Iff.rfl

/-- `0` belongs to the positive cone of any preordered type with zero. -/
lemma zero_mem_positiveCone (F : Type*) [Zero F] [Preorder F] : (0 : F) ∈ positiveCone F := le_rfl

/-- The positive cone is closed under addition. -/
lemma add_mem_positiveCone {F : Type*} [AddZeroClass F] [Preorder F] [AddLeftMono F]
    {x y : F} (hx : x ∈ positiveCone F) (hy : y ∈ positiveCone F) :
    x + y ∈ positiveCone F := add_nonneg hx hy

/-- The positive cone is closed under nonnegative scalar multiplication. -/
lemma smul_mem_positiveCone {R F : Type*} [Zero R] [Preorder R] [Zero F] [Preorder F]
    [SMulZeroClass R F] [PosSMulMono R F] {r : R} {x : F} (hr : 0 ≤ r)
    (hx : x ∈ positiveCone F) : r • x ∈ positiveCone F := smul_nonneg hr hx

end PositiveCone

/-! ### Archimedean Characterization in Real Vector Lattices -/

section Archimedean

variable {F : Type*} [AddCommGroup F] [Lattice F] [Module ℝ F] [PosSMulMono ℝ F]

/-- A real vector lattice satisfies `IsArchimedeanLatticeGroup F` if and only if
$\inf \{n^{-1} u \mid n \in \mathbb{N},\, n > 0\} = 0$ for every $u \ge 0$. -/
theorem isArchimedeanLatticeGroup_iff_isGLB_nat_inv_smul :
    IsArchimedeanLatticeGroup F ↔
      ∀ u : F, 0 ≤ u → IsGLB {x : F | ∃ n : ℕ, 0 < n ∧ x = (n : ℝ)⁻¹ • u} 0 := by
  rw [isArchimedeanLatticeGroup_iff]
  refine ⟨fun hArch u hu ↦ ⟨fun _ ⟨n, _, h⟩ ↦ ?_, fun y hy ↦ ?_⟩,
    fun hGLB x y hx hy hb ↦ ?_⟩
  · exact h ▸ smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) hu
  · refine posPart_eq_zero.mp (hArch (posPart_nonneg y) hu fun n ↦ ?_)
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using hu
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hyp_le : y⁺ ≤ (n : ℝ)⁻¹ • u :=
        sup_le (hy ⟨n, Nat.pos_of_ne_zero hn, rfl⟩)
          (smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) hu)
      simpa [Nat.cast_smul_eq_nsmul] using (le_inv_smul_iff_of_pos hn_pos).mp hyp_le
  · refine le_antisymm ((hGLB y hy).2 ?_) hx
    rintro _ ⟨n, hn, rfl⟩
    exact (le_inv_smul_iff_of_pos (Nat.cast_pos.mpr hn)).mpr
      (by simpa [Nat.cast_smul_eq_nsmul] using hb n)

/-- In an Archimedean real vector lattice, `0 ≤ u` and `∀ ε > 0, x ≤ ε • u`
imply `x ≤ 0`. -/
theorem _root_.IsArchimedeanLatticeGroup.le_zero_of_forall_pos_smul [IsArchimedeanLatticeGroup F]
    {x u : F} (hu : 0 ≤ u) (h : ∀ ε : ℝ, 0 < ε → x ≤ ε • u) : x ≤ 0 :=
  (isArchimedeanLatticeGroup_iff_isGLB_nat_inv_smul.mp ‹_› u hu).2 fun _ ⟨n, hn, hEq⟩ ↦
    hEq ▸ h (n : ℝ)⁻¹ (inv_pos.mpr (Nat.cast_pos.mpr hn))

variable [IsOrderedAddMonoid F] [IsArchimedeanLatticeGroup F]

/-- In an Archimedean real vector lattice, `0 ≤ u` and `∀ ε > 0, x ≤ y + ε • u`
imply `x ≤ y`. -/
theorem _root_.IsArchimedeanLatticeGroup.le_of_forall_add_pos_smul {x y u : F} (hu : 0 ≤ u)
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + ε • u) : x ≤ y :=
  sub_nonpos.mp <| IsArchimedeanLatticeGroup.le_zero_of_forall_pos_smul hu fun ε hε ↦
    sub_le_iff_le_add'.mpr (h ε hε)

/-- In an Archimedean real vector lattice, `0 ≤ u` and `∀ ε > 0, |x - y| ≤ ε • u`
imply `x = y`. -/
theorem _root_.IsArchimedeanLatticeGroup.eq_of_abs_le_forall_pos_smul {x y u : F} (hu : 0 ≤ u)
    (h : ∀ ε : ℝ, 0 < ε → |x - y| ≤ ε • u) : x = y := by
  have hle : |x - y| ≤ 0 := IsArchimedeanLatticeGroup.le_zero_of_forall_pos_smul hu h
  exact le_antisymm (sub_nonpos.mp ((le_abs_self (x - y)).trans hle))
    (sub_nonpos.mp (by simpa [neg_sub] using (neg_le_abs (x - y)).trans hle))

end Archimedean

/-! ### Existence-Guarded Lattice Infima and Suprema -/

section LatticeInfSup

section Basic

variable {F : Type*} [PartialOrder F] [Zero F]

/-- Existence-guarded infimum of `s : Set F`: returns the greatest lower bound of `s` when it
exists, and `0` otherwise. -/
noncomputable def latticeInf (s : Set F) : F := by
  classical exact if h : ∃ a : F, IsGLB s a then h.choose else 0

/-- Definitional unfolding of `VectorLattice.latticeInf`. -/
lemma latticeInf_def (s : Set F) :
    latticeInf s = @dite F (∃ a : F, IsGLB s a) (Classical.propDecidable _)
      (fun h ↦ h.choose) (fun _ ↦ 0) := by classical simp [latticeInf]

/-- Existence-guarded supremum of `s : Set F`: returns the least upper bound of `s` when it
exists, and `0` otherwise. -/
noncomputable def latticeSup (s : Set F) : F := by
  classical exact if h : ∃ a : F, IsLUB s a then h.choose else 0

/-- Definitional unfolding of `VectorLattice.latticeSup`. -/
lemma latticeSup_def (s : Set F) :
    latticeSup s = @dite F (∃ a : F, IsLUB s a) (Classical.propDecidable _)
      (fun h ↦ h.choose) (fun _ ↦ 0) := by classical simp [latticeSup]

/-- When `s` admits a greatest lower bound, `latticeInf s` is that greatest lower bound. -/
theorem isGLB_latticeInf {s : Set F} (h : ∃ a : F, IsGLB s a) : IsGLB s (latticeInf s) := by
  classical simpa [latticeInf, h] using h.choose_spec

/-- If `a` is a greatest lower bound of `s`, then `latticeInf s = a`. -/
theorem latticeInf_eq_of_isGLB {s : Set F} {a : F} (ha : IsGLB s a) : latticeInf s = a :=
  (isGLB_latticeInf ⟨a, ha⟩).unique ha

/-- Dot-notation form of `latticeInf_eq_of_isGLB`. -/
theorem _root_.IsGLB.latticeInf_eq {s : Set F} {a : F} (ha : IsGLB s a) : latticeInf s = a :=
  latticeInf_eq_of_isGLB ha

/-- When `s` has a greatest lower bound, `latticeInf s ≤ x` for every `x ∈ s`. -/
theorem latticeInf_le {s : Set F} (h : ∃ a : F, IsGLB s a) {x : F} (hx : x ∈ s) :
    latticeInf s ≤ x := (isGLB_latticeInf h).1 hx

/-- When `s` has a greatest lower bound, every lower bound of `s` is at most `latticeInf s`. -/
theorem le_latticeInf {s : Set F} (h : ∃ a : F, IsGLB s a) {b : F} (hb : ∀ x ∈ s, b ≤ x) :
    b ≤ latticeInf s := (isGLB_latticeInf h).2 hb

/-- If every element of `s` is nonnegative and `s` has a GLB, then `0 ≤ latticeInf s`. -/
theorem latticeInf_nonneg {s : Set F} (h : ∃ a : F, IsGLB s a) (hs : ∀ x ∈ s, 0 ≤ x) :
    0 ≤ latticeInf s := le_latticeInf h hs

/-- When `s` admits a least upper bound, `latticeSup s` is that least upper bound. -/
theorem isLUB_latticeSup {s : Set F} (h : ∃ a : F, IsLUB s a) : IsLUB s (latticeSup s) := by
  classical simpa [latticeSup, h] using h.choose_spec

/-- If `a` is a least upper bound of `s`, then `latticeSup s = a`. -/
theorem latticeSup_eq_of_isLUB {s : Set F} {a : F} (ha : IsLUB s a) : latticeSup s = a :=
  (isLUB_latticeSup ⟨a, ha⟩).unique ha

/-- Dot-notation form of `latticeSup_eq_of_isLUB`. -/
theorem _root_.IsLUB.latticeSup_eq {s : Set F} {a : F} (ha : IsLUB s a) : latticeSup s = a :=
  latticeSup_eq_of_isLUB ha

/-- When `s` has a least upper bound, `x ≤ latticeSup s` for every `x ∈ s`. -/
theorem le_latticeSup {s : Set F} (h : ∃ a : F, IsLUB s a) {x : F} (hx : x ∈ s) :
    x ≤ latticeSup s := (isLUB_latticeSup h).1 hx

/-- When `s` has a least upper bound, `latticeSup s` is at most every upper bound of `s`. -/
theorem latticeSup_le {s : Set F} (h : ∃ a : F, IsLUB s a) {b : F} (hb : ∀ x ∈ s, x ≤ b) :
    latticeSup s ≤ b := (isLUB_latticeSup h).2 hb

/-- If some element of `s` is nonnegative and `s` has an LUB, then `0 ≤ latticeSup s`. -/
theorem latticeSup_nonneg {s : Set F} (h : ∃ a : F, IsLUB s a) {x : F} (hx : x ∈ s)
    (hx0 : 0 ≤ x) : 0 ≤ latticeSup s := hx0.trans (le_latticeSup h hx)

end Basic

section TranslationAndNegation

open scoped Pointwise

variable {F : Type*} [AddGroup F] [PartialOrder F] {s : Set F} {a : F}

/-- Left translation `x ↦ c + x` preserves greatest lower bounds in an ordered additive group. -/
theorem isGLB_image_add_left [AddLeftMono F] (h : IsGLB s a) (c : F) :
    IsGLB ((c + ·) '' s) (c + a) := ((OrderIso.addLeft c).isGLB_image').mpr h

/-- Right translation `x ↦ x + c` preserves greatest lower bounds in an ordered additive group. -/
theorem isGLB_image_add_right [AddRightMono F] (h : IsGLB s a) (c : F) :
    IsGLB ((· + c) '' s) (a + c) := ((OrderIso.addRight c).isGLB_image').mpr h

/-- Left translation `x ↦ c + x` preserves least upper bounds in an ordered additive group. -/
theorem isLUB_image_add_left [AddLeftMono F] (h : IsLUB s a) (c : F) :
    IsLUB ((c + ·) '' s) (c + a) := ((OrderIso.addLeft c).isLUB_image').mpr h

/-- Right translation `x ↦ x + c` preserves least upper bounds in an ordered additive group. -/
theorem isLUB_image_add_right [AddRightMono F] (h : IsLUB s a) (c : F) :
    IsLUB ((· + c) '' s) (a + c) := ((OrderIso.addRight c).isLUB_image').mpr h

/-- Negation exchanges greatest lower bounds and least upper bounds in an ordered additive group. -/
theorem isGLB_neg_iff_isLUB [AddLeftMono F] [AddRightMono F] :
    IsGLB (Neg.neg '' s) (-a) ↔ IsLUB s a := by
  have hEq : Neg.neg '' s = (-s : Set F) := by ext x; simp [Set.mem_neg]
  rw [hEq, isGLB_neg']

/-- Negation exchanges least upper bounds and greatest lower bounds in an ordered additive group. -/
theorem isLUB_neg_iff_isGLB [AddLeftMono F] [AddRightMono F] :
    IsLUB (Neg.neg '' s) (-a) ↔ IsGLB s a := by
  have hEq : Neg.neg '' s = (-s : Set F) := by ext x; simp [Set.mem_neg]
  rw [hEq, isLUB_neg']

end TranslationAndNegation

private lemma image_zero_smul_eq_singleton {𝕜 F : Type*} [Zero 𝕜] [Zero F]
    [SMulWithZero 𝕜 F] {s : Set F} (hs : s.Nonempty) :
    ((0 : 𝕜) • ·) '' s = ({0} : Set F) := by
  ext y
  simp only [Set.mem_image, zero_smul, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ let ⟨x, hx⟩ := hs; ⟨x, hx, hy.symm⟩⟩

section ScalingBounds

variable {𝕜 F : Type*} [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup F] [PartialOrder F] [Module 𝕜 F] [PosSMulMono 𝕜 F]
  {s : Set F} {a : F} {r : 𝕜}

/-- Positive scalar multiplication preserves greatest lower bounds. -/
theorem isGLB_image_smul_of_pos (hr : 0 < r) (h : IsGLB s a) :
    IsGLB ((r • ·) '' s) (r • a) := ((OrderIso.smulRight hr).isGLB_image').mpr h

/-- Positive scalar multiplication preserves least upper bounds. -/
theorem isLUB_image_smul_of_pos (hr : 0 < r) (h : IsLUB s a) :
    IsLUB ((r • ·) '' s) (r • a) := ((OrderIso.smulRight hr).isLUB_image').mpr h

/-- Nonnegative scalar multiplication preserves greatest lower bounds of nonempty sets. -/
theorem isGLB_image_smul_of_nonneg (hr : 0 ≤ r) (hs : s.Nonempty) (h : IsGLB s a) :
    IsGLB ((r • ·) '' s) (r • a) := by
  rcases hr.eq_or_lt with rfl | hpos
  · rw [zero_smul, image_zero_smul_eq_singleton hs]; exact isGLB_singleton
  · exact isGLB_image_smul_of_pos hpos h

/-- Nonnegative scalar multiplication preserves least upper bounds of nonempty sets. -/
theorem isLUB_image_smul_of_nonneg (hr : 0 ≤ r) (hs : s.Nonempty) (h : IsLUB s a) :
    IsLUB ((r • ·) '' s) (r • a) := by
  rcases hr.eq_or_lt with rfl | hpos
  · rw [zero_smul, image_zero_smul_eq_singleton hs]; exact isLUB_singleton
  · exact isLUB_image_smul_of_pos hpos h

end ScalingBounds

section ConditionallyComplete

variable {F : Type*} [ConditionallyCompleteLattice F] [Zero F] {s : Set F}

/-- On a `ConditionallyCompleteLattice`, `latticeInf s = sInf s` when `s` is nonempty and
bounded below. -/
theorem latticeInf_eq_sInf (hne : s.Nonempty) (hbdd : BddBelow s) : latticeInf s = sInf s :=
  latticeInf_eq_of_isGLB (isGLB_csInf hne hbdd)

/-- On a `ConditionallyCompleteLattice`, `latticeSup s = sSup s` when `s` is nonempty and
bounded above. -/
theorem latticeSup_eq_sSup (hne : s.Nonempty) (hbdd : BddAbove s) : latticeSup s = sSup s :=
  latticeSup_eq_of_isLUB (isLUB_csSup hne hbdd)

end ConditionallyComplete

end LatticeInfSup

/-! ### Vector-Lattice Scalar and Partition Identities -/

section Identities

section OrderedSemifield

variable {𝕜 F : Type*} [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup F] [Lattice F] [Module 𝕜 F] [PosSMulMono 𝕜 F]

/-- Nonnegative scalars distribute over binary suprema in a vector lattice. -/
theorem smul_sup_of_nonneg {r : 𝕜} (hr : 0 ≤ r) (x y : F) :
    r • (x ⊔ y) = r • x ⊔ r • y := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp
  · exact (OrderIso.smulRight hpos).map_sup x y

/-- Nonnegative scalars distribute over binary infima in a vector lattice. -/
theorem smul_inf_of_nonneg {r : 𝕜} (hr : 0 ≤ r) (x y : F) :
    r • (x ⊓ y) = r • x ⊓ r • y := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp
  · exact (OrderIso.smulRight hpos).map_inf x y

/-- Positive homogeneity of the positive part `x⁺`. -/
theorem posPart_smul_of_nonneg {r : 𝕜} (hr : 0 ≤ r) (x : F) : (r • x)⁺ = r • x⁺ := by
  rw [posPart_def, posPart_def, smul_sup_of_nonneg hr, smul_zero]

/-- Positive homogeneity of the negative part `x⁻`. -/
theorem negPart_smul_of_nonneg {r : 𝕜} (hr : 0 ≤ r) (x : F) : (r • x)⁻ = r • x⁻ := by
  rw [negPart_def, negPart_def, smul_sup_of_nonneg hr, smul_neg, smul_zero]

end OrderedSemifield

section OrderedField

variable {𝕜 F : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup F] [Lattice F] [Module 𝕜 F] [PosSMulMono 𝕜 F]

/-- Absolute homogeneity of the lattice modulus `|r • x| = |r| • |x|` in a vector lattice. -/
theorem abs_smul (r : 𝕜) (x : F) : |r • x| = |r| • |x| := by
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr, abs, abs, smul_sup_of_nonneg hr, smul_neg]
  · have hnr : 0 ≤ -r := neg_nonneg.mpr hr
    rw [abs_of_nonpos hr, abs, abs, smul_sup_of_nonneg hnr, smul_neg, neg_smul, neg_neg, sup_comm]

end OrderedField

section LatticeGroupIdentities

variable {F : Type*} [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]

/-- Subadditivity of the positive part: `(x + y)⁺ ≤ x⁺ + y⁺`. -/
theorem posPart_add_le (x y : F) : (x + y)⁺ ≤ x⁺ + y⁺ :=
  sup_le (add_le_add (le_posPart x) (le_posPart y))
    (add_nonneg (posPart_nonneg x) (posPart_nonneg y))

/-- Identity $|w| = w + 2 w^-$ with real scalar multiplication in a real vector lattice. -/
theorem abs_eq_add_two_smul_negPart [Module ℝ F] (w : F) : |w| = w + (2 : ℝ) • w⁻ := by
  have h : |w| - w = 2 • w⁻ := abs_sub_eq_two_nsmul_negPart w
  rw [show (2 : ℝ) • w⁻ = 2 • w⁻ by simpa using (Nat.cast_smul_eq_nsmul ℝ 2 w⁻)]
  exact eq_add_of_sub_eq' (by simpa [sub_eq_add_neg, add_comm] using h)

private lemma inf_partition_step_le_posPart [Module ℝ F] (w a : F) (k N : ℕ) :
    (((((k : ℝ) / N) • w - a)⁺ ⊔ (a - (((k + 1 : ℝ) / N) • w))⁺) ⊓
      (a - (((k : ℝ) / N) • w))⁺) ≤ (a - (((k + 1 : ℝ) / N) • w))⁺ := by
  let _ : DistribLattice F := AddCommGroup.toDistribLattice F
  rw [inf_sup_right]
  refine sup_le ?_ inf_le_left
  have hneg : (((k : ℝ) / N) • w - a) = -(a - ((k : ℝ) / N) • w) := by abel
  rw [hneg, posPart_neg, inf_comm, posPart_inf_negPart_eq_zero]
  exact posPart_nonneg _

/-- **Finite Uniform Partition Infimum Identity**: for `0 ≤ a ≤ w` in a real vector lattice and
any `N ≥ 1`, the finite infimum over `k ∈ Finset.range N` of
`(((k : ℝ) / N) • w - a)⁺ ⊔ (a - (((k + 1 : ℝ) / N) • w))⁺` equals `0`. -/
theorem finset_inf_partition_eq_zero [Module ℝ F] {a w : F} (ha : 0 ≤ a) (haw : a ≤ w)
    {N : ℕ} (hN : 0 < N) :
    (Finset.range N).inf' (Finset.nonempty_range_iff.mpr hN.ne')
      (fun k ↦ (((k : ℝ) / N) • w - a)⁺ ⊔ (a - (((k + 1 : ℝ) / N) • w))⁺) = 0 := by
  set p : ℕ → F :=
    fun k ↦ (((k : ℝ) / N) • w - a)⁺ ⊔ (a - (((k + 1 : ℝ) / N) • w))⁺
  have h0 : 0 ≤ (Finset.range N).inf' (Finset.nonempty_range_iff.mpr hN.ne') p :=
    Finset.le_inf' _ _ fun k _ ↦ le_sup_of_le_left (posPart_nonneg _)
  have hind : ∀ m : ℕ, (hm : 0 < m) →
      (Finset.range m).inf' (Finset.nonempty_range_iff.mpr hm.ne') p ≤
        (a - (((m : ℝ) / N) • w))⁺ := by
    intro m hm
    induction m with
    | zero => exact (Nat.lt_irrefl 0 hm).elim
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk
      · refine (Finset.inf'_le p (Finset.mem_range.mpr Nat.zero_lt_one)).trans ?_
        refine sup_le ?_ (by simp)
        have h0' : (((0 : ℕ) : ℝ) / N) • w - a ≤ 0 := by
          rw [Nat.cast_zero, zero_div, zero_smul, zero_sub]; exact neg_nonpos.mpr ha
        exact (posPart_eq_zero.mpr h0').trans_le (posPart_nonneg _)
      · have hle_split :
            (Finset.range (k + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k)) p ≤
              p k ⊓ (Finset.range k).inf' (Finset.nonempty_range_iff.mpr hk) p :=
          le_inf (Finset.inf'_le p (Finset.mem_range.mpr (Nat.lt_succ_self k)))
            (Finset.le_inf' _ _ fun j hj ↦
              Finset.inf'_le p
                (Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans (Nat.lt_succ_self k))))
        simpa [p, Nat.cast_add, Nat.cast_one] using
          (hle_split.trans (inf_le_inf_left (p k) (ih (Nat.pos_of_ne_zero hk)))).trans
            (inf_partition_step_le_posPart w a k N)
  have hN_zero : (a - (((N : ℝ) / N) • w))⁺ = 0 := by
    rw [div_self (Nat.cast_ne_zero.mpr hN.ne'), one_smul, posPart_eq_zero]
    exact sub_nonpos.mpr haw
  exact le_antisymm ((hind N hN).trans_eq hN_zero) h0

end LatticeGroupIdentities

end Identities

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive witness: `ℝ` is a nontrivial Archimedean vector lattice. -/
theorem isArchimedeanLatticeGroup_real : IsArchimedeanLatticeGroup ℝ := inferInstance

/-- Positive witness: `ℝ × ℝ` is a nontrivial Archimedean vector lattice. -/
theorem isArchimedeanLatticeGroup_real_prod :
    IsArchimedeanLatticeGroup (ℝ × ℝ) := inferInstance

/-- Negative witness: the lexicographic real plane `ℝ ×ₗ ℝ` is a nontrivial linearly ordered
real vector space that is not Archimedean. -/
theorem not_isArchimedeanLatticeGroup_realLexProd :
    ¬ IsArchimedeanLatticeGroup (ℝ ×ₗ ℝ) := by
  intro hArch
  let x : ℝ ×ₗ ℝ := toLex (0, 1)
  let y : ℝ ×ₗ ℝ := toLex (1, 0)
  have hx : 0 ≤ x := Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, zero_le_one⟩)
  have hy : 0 ≤ y := Prod.Lex.toLex_le_toLex.mpr (Or.inl zero_lt_one)
  have hbound : ∀ n : ℕ, n • x ≤ y := fun n ↦ by
    have hsmul : n • x = toLex (0, (n : ℝ)) := by
      change toLex (n • (0 : ℝ), n • (1 : ℝ)) = _; simp
    rw [hsmul]; exact Prod.Lex.toLex_le_toLex.mpr (Or.inl zero_lt_one)
  exact one_ne_zero (congrArg (fun p : ℝ ×ₗ ℝ ↦ (ofLex p).2)
    (hArch.eq_zero_of_forall_nsmul_le hx hy hbound))

/-- Negative witness for the infimum criterion: in `ℝ ×ₗ ℝ`, there exists `u ≥ 0` such that
`0` is not the greatest lower bound of `{n⁻¹ • u | n > 0}`. -/
theorem exists_nonneg_not_isGLB_nat_inv_smul_realLexProd :
    ∃ u : ℝ ×ₗ ℝ, 0 ≤ u ∧
      ¬ IsGLB {x : ℝ ×ₗ ℝ | ∃ n : ℕ, 0 < n ∧ x = (n : ℝ)⁻¹ • u} 0 := by
  refine ⟨toLex (1, 0), Prod.Lex.toLex_le_toLex.mpr (Or.inl zero_lt_one), fun hGLB ↦ ?_⟩
  let b : ℝ ×ₗ ℝ := toLex (0, 1)
  have hb_lb : b ∈ lowerBounds
      {x : ℝ ×ₗ ℝ | ∃ n : ℕ, 0 < n ∧ x = (n : ℝ)⁻¹ • toLex (1, 0)} := by
    rintro _ ⟨n, hn, rfl⟩
    have hsmul : (n : ℝ)⁻¹ • toLex ((1 : ℝ), (0 : ℝ)) = toLex ((n : ℝ)⁻¹, 0) := by
      change toLex ((n : ℝ)⁻¹ • (1 : ℝ), (n : ℝ)⁻¹ • (0 : ℝ)) = _; simp
    rw [hsmul]
    exact Prod.Lex.toLex_le_toLex.mpr (Or.inl (inv_pos.mpr (Nat.cast_pos.mpr hn)))
  rcases Prod.Lex.toLex_le_toLex.mp (hGLB.2 hb_lb) with hlt | ⟨_, hle⟩
  · exact lt_irrefl (0 : ℝ) hlt
  · linarith

end Witnesses

end VectorLattice
