module

public import PaperLib.Algebra.Order.ArchimedeanLatticeGroup

import PaperLib.Algebra.VectorLattice.Archimedean

/-!
# Truncations on Vector Lattices

Foundational theory of truncations on lattice-ordered abelian groups and vector lattices (Riesz
spaces) in `PaperLib.Algebra.VectorLattice.Truncation`, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), following Ball and Schaefer:

1. **Truncations (`PaperLib.VectorLattice.Truncation`)**: bundled operations `t : E → E` on `E⁺`
   (normalized to `0` outside `E⁺`) satisfying $(\tau_1)$ (`a ⊓ t b ≤ t a ≤ a`) and
   $(\tau_2)$ (`t a = 0 → a = 0`), with `@[ext]`, `FunLike`, and `Truncation.ofPos`.
2. **Preliminary calculus**: symmetric characterization $a \wedge \bar{b} = \bar{a} \wedge b$,
   monotonicity, idempotency, fixed-point set
   $\bar{E} = \{x \mid \overline{\lvert x\rvert} = \lvert x\rvert\}$, solidity, join-closure and
   convexity of $\bar{E} \cap E^+$, Birkhoff's truncation inequality
   $\lvert \bar{x} - \bar{y}\rvert \le \overline{\lvert x - y\rvert}$, and determination of a
   truncation by its fixed points.
3. **Archimedean and unital truncations**: `PaperLib.VectorLattice.Truncation.IsArchimedean`
   ($(\tau_3)$), `PaperLib.VectorLattice.Truncation.IsUnital`, and the unital truncation
   `PaperLib.VectorLattice.Truncation.unital` associated to any weak order unit.
4. **Non-vacuity and separation witnesses**: `PaperLib.VectorLattice.Truncation.unitalReal` on
   `ℝ`, the Archimedean truncation `PaperLib.VectorLattice.Truncation.lexPlane` on the
   non-Archimedean space `ℝ ×ₗ ℝ`, and the non-Archimedean identity truncation on `ℝ`.

## Main definitions

- `PaperLib.VectorLattice.Truncation`: bundled truncation `t : E → E` on `E⁺` satisfying
  $(\tau_1)$ and $(\tau_2)$, normalized to `0` outside `E⁺`.
- `PaperLib.VectorLattice.Truncation.ofPos`: constructor from a map on `E⁺` satisfying $(\tau_1)$
  and $(\tau_2)$.
- `PaperLib.VectorLattice.Truncation.fixedPoints`: fixed-point set
  $\bar{E} = \{x \in E \mid t(\lvert x\rvert) = \lvert x\rvert\}$.
- `PaperLib.VectorLattice.Truncation.IsArchimedean`: axiom $(\tau_3)$ for truncations.
- `PaperLib.VectorLattice.Truncation.IsUnital`: unital truncations `x ↦ x ⊓ u` on `E⁺`.
- `PaperLib.VectorLattice.Truncation.unital`: unital truncation induced by a weak order unit.
- `PaperLib.VectorLattice.Truncation.identity`: identity truncation `x ↦ x` on `E⁺`.

## Main results

- `PaperLib.VectorLattice.tau1_iff_inf_comm`: equivalence of $(\tau_1)$ with symmetry
  `a ⊓ f b = f a ⊓ b` on `E⁺`.
- `PaperLib.VectorLattice.Truncation.inf_apply_comm`, `PaperLib.VectorLattice.Truncation.mono`,
  `PaperLib.VectorLattice.Truncation.idem`: symmetry, monotonicity, and idempotency on `E⁺`.
- `PaperLib.VectorLattice.Truncation.mem_fixedPoints_iff_exists_eq`,
  `PaperLib.VectorLattice.Truncation.mem_fixedPoints_of_abs_le`,
  `PaperLib.VectorLattice.Truncation.sup_mem_fixedPoints`,
  `PaperLib.VectorLattice.Truncation.convex_mem_fixedPoints`: fixed-point structure.
- `PaperLib.VectorLattice.Truncation.abs_sub_le_trunc_abs_sub`: Birkhoff's truncation inequality
  `|t x - t y| ≤ t |x - y|`.
- `PaperLib.VectorLattice.Truncation.eq_iff_fixedPoints_eq`: determination by fixed points.
- `PaperLib.VectorLattice.Truncation.IsUnital.isArchimedean`: every unital truncation on an
  Archimedean lattice-ordered group is Archimedean.
- `PaperLib.VectorLattice.Truncation.lexPlane_isArchimedean`,
  `PaperLib.VectorLattice.Truncation.not_isArchimedean_identity_real`: separation witnesses.

## References

- R. N. Ball, *Truncated abelian lattice-ordered groups I: The pointed (Yosida) representation*,
  Topology and its Applications (2013) (`doi:10.1016/j.topol.2013.11.007`).
- H. H. Schaefer, *Banach Lattices and Positive Operators*, Grundlehren der mathematischen
  Wissenschaften, Vol. 215, Springer-Verlag, Berlin, 1974 (`doi:10.1007/978-3-642-65970-6`).

## Tags

vector lattice, Riesz space, truncation, weak order unit, Archimedean truncation,
unital truncation
-/

public section

namespace PaperLib.VectorLattice

/-! ### Symmetric $(\tau_1)$ Criterion -/

section Tau1Equiv

variable {E : Type*} [AddCommGroup E] [Lattice E]

/-- Equivalence between the $(\tau_1)$ axiom `a ⊓ f b ≤ f a ≤ a` and symmetry
`a ⊓ f b = f a ⊓ b` for a map `f : E → E` preserving `E⁺`. -/
theorem tau1_iff_inf_comm {f : E → E} (hf : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ f x) :
    (∀ ⦃a b : E⦄, 0 ≤ a → 0 ≤ b → a ⊓ f b ≤ f a ∧ f a ≤ a) ↔
      (∀ ⦃a b : E⦄, 0 ≤ a → 0 ≤ b → a ⊓ f b = f a ⊓ b) := by
  refine ⟨fun h a b ha hb ↦ ?_, fun h a b ha hb ↦ ?_⟩
  · refine le_antisymm ?_ ?_
    · exact le_inf (h ha hb).1 (inf_le_right.trans (h hb ha).2)
    · exact le_inf (inf_le_left.trans (h ha hb).2) (by rw [inf_comm]; exact (h hb ha).1)
  · have h1 : a ⊓ f b ≤ f a := (h ha hb).trans_le inf_le_left
    have h2 : f a ≤ a := by
      have hcomm : f a ⊓ f a = a ⊓ f (f a) := (h ha (hf ha)).symm
      rw [← inf_idem (f a), hcomm]
      exact inf_le_left
    exact ⟨h1, h2⟩

end Tau1Equiv

/-! ### Truncations on Ordered Vector Lattices -/

section TruncationDef

/-- A *truncation* on a lattice-ordered abelian group `E` is an operation `E⁺ → E⁺`
(extended by `0` outside `E⁺`) satisfying $(\tau_1)$ (`a ⊓ t b ≤ t a ≤ a`) and
$(\tau_2)$ (`t a = 0 → a = 0`). -/
@[ext]
structure Truncation (E : Type*) [AddCommGroup E] [Lattice E] where
  /-- Underlying function `E → E`. -/
  toFun : E → E
  /-- Nonnegativity on `E⁺`. -/
  nonneg_of_nonneg' : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ toFun x
  /-- Lower bound in $(\tau_1)$: `a ⊓ t b ≤ t a` for `a, b ∈ E⁺`. -/
  inf_trunc_le' : ∀ ⦃a b : E⦄, 0 ≤ a → 0 ≤ b → a ⊓ toFun b ≤ toFun a
  /-- Upper bound in $(\tau_1)$: `t a ≤ a` for `a ∈ E⁺`. -/
  trunc_le' : ∀ ⦃a : E⦄, 0 ≤ a → toFun a ≤ a
  /-- Axiom $(\tau_2)$: `t a = 0 → a = 0` for `a ∈ E⁺`. -/
  eq_zero_of_trunc_eq_zero' : ∀ ⦃a : E⦄, 0 ≤ a → toFun a = 0 → a = 0
  /-- Normalization outside `E⁺`. -/
  map_not_nonneg' : ∀ ⦃x : E⦄, ¬ 0 ≤ x → toFun x = 0

namespace Truncation

section CoreAPI
variable {E : Type*} [AddCommGroup E] [Lattice E]

instance instFunLike : FunLike (Truncation E) E E where
  coe t := t.toFun
  coe_injective t₁ t₂ h := by cases t₁; cases t₂; congr

@[simp]
lemma toFun_eq_coe (t : Truncation E) : t.toFun = t := rfl

lemma nonneg_of_nonneg (t : Truncation E) {x : E} (hx : 0 ≤ x) : 0 ≤ t x :=
  t.nonneg_of_nonneg' hx

lemma nonneg (t : Truncation E) (x : E) : 0 ≤ t x := by
  by_cases hx : 0 ≤ x
  · exact t.nonneg_of_nonneg' hx
  · rw [show t x = 0 from t.map_not_nonneg' hx]

lemma inf_apply_le (t : Truncation E) {a b : E} (ha : 0 ≤ a) (hb : 0 ≤ b) : a ⊓ t b ≤ t a :=
  t.inf_trunc_le' ha hb

lemma apply_le (t : Truncation E) {a : E} (ha : 0 ≤ a) : t a ≤ a :=
  t.trunc_le' ha

lemma eq_zero_of_apply_eq_zero (t : Truncation E) {a : E} (ha : 0 ≤ a) (hta : t a = 0) :
    a = 0 :=
  t.eq_zero_of_trunc_eq_zero' ha hta

lemma apply_of_not_nonneg (t : Truncation E) {x : E} (hx : ¬ 0 ≤ x) : t x = 0 :=
  t.map_not_nonneg' hx

@[simp]
lemma apply_zero (t : Truncation E) : t 0 = 0 :=
  le_antisymm (t.apply_le le_rfl) (t.nonneg_of_nonneg le_rfl)

/-- Constructs a `Truncation E` from a map `f : E → E` on `E⁺`, normalizing outside `E⁺` to
`0`. -/
noncomputable def ofPos (f : E → E)
    (hf0 : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ f x)
    (hfinf : ∀ ⦃a b : E⦄, 0 ≤ a → 0 ≤ b → a ⊓ f b ≤ f a)
    (hfle : ∀ ⦃a : E⦄, 0 ≤ a → f a ≤ a)
    (hfzero : ∀ ⦃a : E⦄, 0 ≤ a → f a = 0 → a = 0) : Truncation E where
  toFun x := by classical exact if 0 ≤ x then f x else 0
  nonneg_of_nonneg' x hx := by classical simp [hx, hf0 hx]
  inf_trunc_le' a b ha hb := by classical simp [ha, hb, hfinf ha hb]
  trunc_le' a ha := by classical simp [ha, hfle ha]
  eq_zero_of_trunc_eq_zero' a ha h := by
    classical
    simp only [ha, ↓reduceIte] at h
    exact hfzero ha h
  map_not_nonneg' x hx := by classical simp [hx]

lemma ofPos_def (f : E → E) (hf0 : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ f x)
    (hfinf : ∀ ⦃a b : E⦄, 0 ≤ a → 0 ≤ b → a ⊓ f b ≤ f a)
    (hfle : ∀ ⦃a : E⦄, 0 ≤ a → f a ≤ a)
    (hfzero : ∀ ⦃a : E⦄, 0 ≤ a → f a = 0 → a = 0) (x : E) :
    ofPos f hf0 hfinf hfle hfzero x = @ite E (0 ≤ x) (Classical.propDecidable _) (f x) 0 := by
  classical rfl

@[simp]
lemma ofPos_apply_of_nonneg (f : E → E) (hf0 : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ f x)
    (hfinf : ∀ ⦃a b : E⦄, 0 ≤ a → 0 ≤ b → a ⊓ f b ≤ f a)
    (hfle : ∀ ⦃a : E⦄, 0 ≤ a → f a ≤ a)
    (hfzero : ∀ ⦃a : E⦄, 0 ≤ a → f a = 0 → a = 0) {x : E} (hx : 0 ≤ x) :
    ofPos f hf0 hfinf hfle hfzero x = f x := by
  classical
  change (if 0 ≤ x then f x else 0) = f x
  exact ite_eq_left_iff.mpr fun h ↦ (h hx).elim

@[simp]
lemma ofPos_apply_of_not_nonneg (f : E → E) (hf0 : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ f x)
    (hfinf : ∀ ⦃a b : E⦄, 0 ≤ a → 0 ≤ b → a ⊓ f b ≤ f a)
    (hfle : ∀ ⦃a : E⦄, 0 ≤ a → f a ≤ a)
    (hfzero : ∀ ⦃a : E⦄, 0 ≤ a → f a = 0 → a = 0) {x : E} (hx : ¬ 0 ≤ x) :
    ofPos f hf0 hfinf hfle hfzero x = 0 := by
  classical
  change (if 0 ≤ x then f x else 0) = 0
  exact ite_eq_right_iff.mpr fun h ↦ (hx h).elim

/-- Extensionality on the positive cone: two truncations coincide iff they agree on `E⁺`. -/
theorem ext_nonneg {t₁ t₂ : Truncation E} (h : ∀ x : E, 0 ≤ x → t₁ x = t₂ x) : t₁ = t₂ := by
  ext x
  change t₁ x = t₂ x
  by_cases hx : 0 ≤ x
  · exact h x hx
  · rw [t₁.apply_of_not_nonneg hx, t₂.apply_of_not_nonneg hx]

/-- Symmetry law `a ⊓ t b = t a ⊓ b` for `a, b ∈ E⁺`. -/
theorem inf_apply_comm (t : Truncation E) {a b : E} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ⊓ t b = t a ⊓ b :=
  (tau1_iff_inf_comm t.nonneg_of_nonneg').mp
    (fun _ _ ha' hb' ↦ ⟨t.inf_apply_le ha' hb', t.apply_le ha'⟩) ha hb

/-- Monotonicity of a truncation on `E⁺`. -/
theorem mono (t : Truncation E) {x y : E} (hx : 0 ≤ x) (hxy : x ≤ y) : t x ≤ t y := by
  have hy : 0 ≤ y := hx.trans hxy
  calc t x = t x ⊓ x := (inf_eq_left.mpr (t.apply_le hx)).symm
    _ ≤ t x ⊓ y := inf_le_inf_left (t x) hxy
    _ = x ⊓ t y := (t.inf_apply_comm hx hy).symm
    _ ≤ t y := inf_le_right

/-- Idempotence of a truncation on `E⁺`. -/
@[simp]
theorem idem (t : Truncation E) {x : E} (hx : 0 ≤ x) : t (t x) = t x := by
  refine le_antisymm (t.apply_le (t.nonneg_of_nonneg hx)) ?_
  calc t x = t x ⊓ t x := (inf_idem _).symm
    _ = x ⊓ t (t x) := (t.inf_apply_comm hx (t.nonneg_of_nonneg hx)).symm
    _ ≤ t (t x) := inf_le_right

/-- The fixed-point set $\bar{E} = \{x \in E \mid t(\lvert x\rvert) = \lvert x\rvert\}$. -/
@[expose] def fixedPoints (t : Truncation E) : Set E := {x : E | t |x| = |x|}

lemma fixedPoints_def (t : Truncation E) : t.fixedPoints = {x : E | t |x| = |x|} := rfl

@[simp, grind =]
lemma mem_fixedPoints_iff {t : Truncation E} {x : E} :
    x ∈ t.fixedPoints ↔ t |x| = |x| := Iff.rfl

lemma neg_mem_fixedPoints_iff (t : Truncation E) {x : E} :
    -x ∈ t.fixedPoints ↔ x ∈ t.fixedPoints := by
  simp only [mem_fixedPoints_iff, abs_neg]

section OrderedProps
variable [IsOrderedAddMonoid E]

lemma zero_mem_fixedPoints (t : Truncation E) : (0 : E) ∈ t.fixedPoints := by
  rw [mem_fixedPoints_iff, abs_zero, apply_zero]

lemma abs_mem_fixedPoints_iff (t : Truncation E) {x : E} :
    |x| ∈ t.fixedPoints ↔ x ∈ t.fixedPoints := by
  rw [mem_fixedPoints_iff, mem_fixedPoints_iff, abs_abs]

/-- For `x ∈ E⁺`, `x ∈ t.fixedPoints ↔ t x = x`. -/
theorem mem_fixedPoints_iff_of_nonneg (t : Truncation E) {x : E} (hx : 0 ≤ x) :
    x ∈ t.fixedPoints ↔ t x = x := by
  rw [mem_fixedPoints_iff, abs_of_nonneg hx]

/-- For `x ∈ E⁺`, `x ∈ t.fixedPoints ↔ ∃ y ≥ 0, x = t y`. -/
theorem mem_fixedPoints_iff_exists_eq (t : Truncation E) {x : E} (hx : 0 ≤ x) :
    x ∈ t.fixedPoints ↔ ∃ y : E, 0 ≤ y ∧ x = t y :=
  ⟨fun h ↦ ⟨x, hx, ((t.mem_fixedPoints_iff_of_nonneg hx).mp h).symm⟩,
   fun ⟨_, hy, hxy⟩ ↦ (t.mem_fixedPoints_iff_of_nonneg hx).mpr (hxy ▸ t.idem hy)⟩

/-- For `x ∈ E⁺`, `t x ∈ t.fixedPoints`. -/
theorem apply_mem_fixedPoints (t : Truncation E) {x : E} (hx : 0 ≤ x) :
    t x ∈ t.fixedPoints :=
  (t.mem_fixedPoints_iff_exists_eq (t.nonneg_of_nonneg hx)).mpr ⟨x, hx, rfl⟩

/-- Downward order closure (solidity) of `t.fixedPoints`. -/
theorem mem_fixedPoints_of_abs_le (t : Truncation E) {x y : E} (hxy : |x| ≤ |y|)
    (hy : y ∈ t.fixedPoints) : x ∈ t.fixedPoints := by
  rw [mem_fixedPoints_iff] at hy ⊢
  refine le_antisymm (t.apply_le (abs_nonneg x)) ?_
  calc |x| = |x| ⊓ |y| := (inf_eq_left.mpr hxy).symm
    _ = |x| ⊓ t |y| := by rw [hy]
    _ ≤ t |x| := t.inf_apply_le (abs_nonneg x) (abs_nonneg y)

/-- Nonnegative downward closure of `t.fixedPoints`:
`0 ≤ x ≤ y → y ∈ t.fixedPoints → x ∈ t.fixedPoints`. -/
theorem mem_fixedPoints_of_le (t : Truncation E) {x y : E} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ∈ t.fixedPoints) : x ∈ t.fixedPoints :=
  t.mem_fixedPoints_of_abs_le (by
    rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]; exact hxy) hy

/-- Binary joins of nonnegative fixed points remain fixed points. -/
theorem sup_mem_fixedPoints (t : Truncation E) {x y : E} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ∈ t.fixedPoints) (hy : y ∈ t.fixedPoints) : x ⊔ y ∈ t.fixedPoints := by
  have hsup0 : 0 ≤ x ⊔ y := le_sup_of_le_left hx0
  rw [t.mem_fixedPoints_iff_of_nonneg hsup0]
  refine le_antisymm (t.apply_le hsup0) (sup_le ?_ ?_)
  · calc x = (x ⊔ y) ⊓ x := (inf_eq_right.mpr le_sup_left).symm
      _ = (x ⊔ y) ⊓ t x := by rw [(t.mem_fixedPoints_iff_of_nonneg hx0).mp hx]
      _ ≤ t (x ⊔ y) := t.inf_apply_le hsup0 hx0
  · calc y = (x ⊔ y) ⊓ y := (inf_eq_right.mpr le_sup_right).symm
      _ = (x ⊔ y) ⊓ t y := by rw [(t.mem_fixedPoints_iff_of_nonneg hy0).mp hy]
      _ ≤ t (x ⊔ y) := t.inf_apply_le hsup0 hy0

/-- Convexity of `t.fixedPoints` on `E⁺` (and on all of `E`). -/
theorem convex_mem_fixedPoints [Module ℝ E] [PosSMulMono ℝ E] (t : Truncation E)
    {x y : E} (hx : x ∈ t.fixedPoints) (hy : y ∈ t.fixedPoints)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • x + b • y ∈ t.fixedPoints := by
  have hle : |a • x + b • y| ≤ |x| ⊔ |y| := by
    calc |a • x + b • y| ≤ |a • x| + |b • y| := abs_add_le _ _
      _ = a • |x| + b • |y| := by
        rw [_root_.VectorLattice.abs_smul, _root_.VectorLattice.abs_smul, abs_of_nonneg ha,
          abs_of_nonneg hb]
      _ ≤ a • (|x| ⊔ |y|) + b • (|x| ⊔ |y|) := add_le_add
        (smul_le_smul_of_nonneg_left le_sup_left ha) (smul_le_smul_of_nonneg_left le_sup_right hb)
      _ = (a + b) • (|x| ⊔ |y|) := (add_smul a b _).symm
      _ = |x| ⊔ |y| := by rw [hab, one_smul]
  have hsup : |x| ⊔ |y| ∈ t.fixedPoints :=
    t.sup_mem_fixedPoints (abs_nonneg x) (abs_nonneg y)
      ((t.abs_mem_fixedPoints_iff).mpr hx) ((t.abs_mem_fixedPoints_iff).mpr hy)
  exact t.mem_fixedPoints_of_abs_le (hle.trans_eq (abs_of_nonneg (le_sup_of_le_left
    (abs_nonneg x))).symm) hsup

/-- **Birkhoff's inequality for truncations**: `|t x - t y| ≤ t |x - y|` for all `x, y ∈ E⁺`. -/
theorem abs_sub_le_trunc_abs_sub (t : Truncation E) {x y : E} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |t x - t y| ≤ t |x - y| := by
  have hxy0 : 0 ≤ x ⊔ y := le_sup_of_le_left hx
  have h1 : |t x - t y| ≤ |x - y| := by
    have hx' : t x = x ⊓ t (x ⊔ y) := by
      rw [← inf_eq_left.mpr ((t.apply_le hx).trans le_sup_left), ← t.inf_apply_comm hx hxy0]
    have hy' : t y = y ⊓ t (x ⊔ y) := by
      rw [← inf_eq_left.mpr ((t.apply_le hy).trans le_sup_right), ← t.inf_apply_comm hy hxy0]
    rw [hx', hy']
    exact abs_inf_sub_inf_le_abs x y (t (x ⊔ y))
  have h2 : |t x - t y| ≤ t (x + y) := by
    refine abs_le'.mpr ⟨?_, ?_⟩
    · calc t x - t y ≤ t x := sub_le_self _ (t.nonneg_of_nonneg hy)
        _ ≤ t (x + y) := t.mono hx (le_add_of_nonneg_right hy)
    · rw [neg_sub]
      calc t y - t x ≤ t y := sub_le_self _ (t.nonneg_of_nonneg hx)
        _ ≤ t (x + y) := t.mono hy (le_add_of_nonneg_left hx)
  calc |t x - t y| ≤ t (x + y) ⊓ |x - y| := le_inf h2 h1
    _ = (x + y) ⊓ t |x - y| := (t.inf_apply_comm (add_nonneg hx hy) (abs_nonneg (x - y))).symm
    _ ≤ t |x - y| := inf_le_right

/-- Two truncations on `E` coincide if and only if they have the same fixed-point set. -/
theorem eq_iff_fixedPoints_eq (t₁ t₂ : Truncation E) :
    t₁ = t₂ ↔ t₁.fixedPoints = t₂.fixedPoints := by
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ ext_nonneg fun x hx ↦ ?_⟩
  have h12 : t₁ x ≤ t₂ x := by
    have hmem : t₁ x ∈ t₂.fixedPoints := h ▸ t₁.apply_mem_fixedPoints hx
    have heq := (t₂.mem_fixedPoints_iff_of_nonneg (t₁.nonneg_of_nonneg hx)).mp hmem
    exact heq.symm ▸ t₂.mono (t₁.nonneg_of_nonneg hx) (t₁.apply_le hx)
  have h21 : t₂ x ≤ t₁ x := by
    have hmem : t₂ x ∈ t₁.fixedPoints := h.symm ▸ t₂.apply_mem_fixedPoints hx
    have heq := (t₁.mem_fixedPoints_iff_of_nonneg (t₂.nonneg_of_nonneg hx)).mp hmem
    exact heq.symm ▸ t₁.mono (t₂.nonneg_of_nonneg hx) (t₂.apply_le hx)
  exact le_antisymm h12 h21

end OrderedProps

/-! ### Archimedean and Unital Truncations -/

section ArchimedeanAndUnital

/-- Axiom $(\tau_3)$: a truncation `t` is *Archimedean* if `t (n • a) = n • a` for all `n : ℕ`
implies `a = 0` (for `a ∈ E⁺`). -/
@[expose] def IsArchimedean (t : Truncation E) : Prop :=
  ∀ a : E, 0 ≤ a → (∀ n : ℕ, t (n • a) = n • a) → a = 0

lemma isArchimedean_def (t : Truncation E) :
    t.IsArchimedean = (∀ a : E, 0 ≤ a → (∀ n : ℕ, t (n • a) = n • a) → a = 0) := rfl

lemma isArchimedean_iff {t : Truncation E} :
    t.IsArchimedean ↔ ∀ a : E, 0 ≤ a → (∀ n : ℕ, t (n • a) = n • a) → a = 0 := Iff.rfl

/-- `IsArchimedean` is equivalent to quantifying over strictly positive `n ≥ 1`. -/
theorem isArchimedean_iff_pos (t : Truncation E) :
    t.IsArchimedean ↔ ∀ a : E, 0 ≤ a → (∀ n : ℕ, 0 < n → t (n • a) = n • a) → a = 0 := by
  refine ⟨fun h a ha hpos ↦ h a ha fun n ↦ ?_, fun h a ha hall ↦ h a ha fun n _ ↦ hall n⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [zero_nsmul, apply_zero]
  · exact hpos n (Nat.pos_of_ne_zero hn)

/-- A truncation `t` is *unital* if there exists `u ∈ E⁺` (necessarily unique and a weak order
unit) such that `t x = x ⊓ u` for all `x ∈ E⁺`. -/
@[expose] def IsUnital (t : Truncation E) : Prop :=
  ∃ u : E, 0 ≤ u ∧ ∀ x : E, 0 ≤ x → t x = x ⊓ u

lemma isUnital_def (t : Truncation E) :
    t.IsUnital = (∃ u : E, 0 ≤ u ∧ ∀ x : E, 0 ≤ x → t x = x ⊓ u) := rfl

lemma isUnital_iff {t : Truncation E} :
    t.IsUnital ↔ ∃ u : E, 0 ≤ u ∧ ∀ x : E, 0 ≤ x → t x = x ⊓ u := Iff.rfl

/-- Uniqueness of the truncation unit. -/
theorem eq_of_isUnital_unit {t : Truncation E} {u₁ u₂ : E}
    (hu₁ : 0 ≤ u₁) (ht₁ : ∀ x : E, 0 ≤ x → t x = x ⊓ u₁)
    (hu₂ : 0 ≤ u₂) (ht₂ : ∀ x : E, 0 ≤ x → t x = x ⊓ u₂) : u₁ = u₂ := by
  have h1 : u₁ ≤ u₂ := by
    have h := (ht₁ u₁ hu₁).symm.trans (ht₂ u₁ hu₁)
    rw [inf_idem] at h
    exact inf_eq_left.mp h.symm
  have h2 : u₂ ≤ u₁ := by
    have h := (ht₂ u₂ hu₂).symm.trans (ht₁ u₂ hu₂)
    rw [inf_idem] at h
    exact inf_eq_left.mp h.symm
  exact le_antisymm h1 h2

/-- Any truncation unit is a weak order unit. -/
theorem weakUnit_of_isUnital {t : Truncation E} {u : E}
    (ht : ∀ x : E, 0 ≤ x → t x = x ⊓ u) {x : E} (hx : 0 ≤ x)
    (hxinf : x ⊓ u = 0) : x = 0 :=
  t.eq_zero_of_apply_eq_zero hx ((ht x hx).trans hxinf)

/-- The unital truncation `x ↦ x ⊓ u` induced by a nonnegative weak order unit `u`. -/
noncomputable def unital (u : E) (hu : 0 ≤ u)
    (hweak : ∀ x : E, 0 ≤ x → x ⊓ u = 0 → x = 0) : Truncation E :=
  ofPos (fun x ↦ x ⊓ u)
    (fun _ hx ↦ le_inf hx hu)
    (fun _ _ _ _ ↦ le_inf inf_le_left (inf_le_right.trans inf_le_right))
    (fun _ _ ↦ inf_le_left)
    (fun a ha h ↦ hweak a ha h)

lemma unital_def (u : E) (hu : 0 ≤ u)
    (hweak : ∀ x : E, 0 ≤ x → x ⊓ u = 0 → x = 0) (x : E) :
    unital u hu hweak x = @ite E (0 ≤ x) (Classical.propDecidable _) (x ⊓ u) 0 :=
  ofPos_def _ _ _ _ _ x

@[simp]
lemma unital_apply_of_nonneg (u : E) (hu : 0 ≤ u)
    (hweak : ∀ x : E, 0 ≤ x → x ⊓ u = 0 → x = 0) {x : E} (hx : 0 ≤ x) :
    unital u hu hweak x = x ⊓ u :=
  ofPos_apply_of_nonneg _ _ _ _ _ hx

@[simp]
lemma unital_apply_of_not_nonneg (u : E) (hu : 0 ≤ u)
    (hweak : ∀ x : E, 0 ≤ x → x ⊓ u = 0 → x = 0) {x : E} (hx : ¬ 0 ≤ x) :
    unital u hu hweak x = 0 :=
  ofPos_apply_of_not_nonneg _ _ _ _ _ hx

theorem isUnital_unital (u : E) (hu : 0 ≤ u)
    (hweak : ∀ x : E, 0 ≤ x → x ⊓ u = 0 → x = 0) :
    (unital u hu hweak).IsUnital :=
  ⟨u, hu, fun _ hx ↦ unital_apply_of_nonneg u hu hweak hx⟩

/-- In an Archimedean Riesz space, every unital truncation is Archimedean. -/
theorem IsUnital.isArchimedean [IsOrderedAddMonoid E] [IsArchimedeanLatticeGroup E]
    {t : Truncation E} (ht : t.IsUnital) : t.IsArchimedean := by
  obtain ⟨u, hu, htu⟩ := ht
  intro a ha hall
  exact IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le ha hu fun n ↦ by
    have h := hall n
    rw [htu (n • a) (nsmul_nonneg ha n)] at h
    exact h.symm.le.trans inf_le_right

end ArchimedeanAndUnital

end CoreAPI

/-- The identity truncation `x ↦ x` on `E⁺`. -/
noncomputable def identity (E : Type*) [AddCommGroup E] [Lattice E] : Truncation E :=
  ofPos id (fun _ hx ↦ hx) (fun _ _ _ _ ↦ inf_le_left) (fun _ _ ↦ le_rfl) fun _ _ h ↦ h

lemma identity_def {E : Type*} [AddCommGroup E] [Lattice E] (x : E) :
    identity E x = @ite E (0 ≤ x) (Classical.propDecidable _) x 0 :=
  ofPos_def _ _ _ _ _ x

@[simp]
lemma identity_apply_of_nonneg {E : Type*} [AddCommGroup E] [Lattice E] {x : E} (hx : 0 ≤ x) :
    identity E x = x :=
  ofPos_apply_of_nonneg _ _ _ _ _ hx

@[simp]
lemma identity_apply_of_not_nonneg {E : Type*} [AddCommGroup E] [Lattice E] {x : E} (hx : ¬ 0 ≤ x) :
    identity E x = 0 :=
  ofPos_apply_of_not_nonneg _ _ _ _ _ hx

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive witness: standard unit truncation `x ↦ x ⊓ 1` on `ℝ`. -/
@[expose] noncomputable def unitalReal : Truncation ℝ :=
  unital (1 : ℝ) zero_le_one fun x _ hinf ↦ by
    rcases min_choice x 1 with h | h
    · exact h.symm.trans hinf
    · exact (one_ne_zero (h.symm.trans hinf)).elim

theorem unitalReal_isUnital : unitalReal.IsUnital :=
  isUnital_unital (1 : ℝ) zero_le_one _

theorem unitalReal_isArchimedean : unitalReal.IsArchimedean :=
  unitalReal_isUnital.isArchimedean

/-- Positive witness: `x ↦ x ⊓ (0, 1)` on the non-Archimedean plane `ℝ ×ₗ ℝ` is an
Archimedean truncation. -/
noncomputable def lexPlane : Truncation (ℝ ×ₗ ℝ) :=
  unital (toLex ((0 : ℝ), (1 : ℝ))) (Prod.Lex.le_iff.mpr (Or.inr ⟨rfl, zero_le_one⟩))
    fun x _ hinf ↦ by
      have hpos : (0 : ℝ ×ₗ ℝ) < toLex (0, 1) :=
        Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, zero_lt_one⟩)
      rcases min_choice x (toLex ((0 : ℝ), (1 : ℝ))) with h | h
      · exact h.symm.trans hinf
      · exact (hpos.ne' (h.symm.trans hinf)).elim

theorem lexPlane_isArchimedean : lexPlane.IsArchimedean := by
  intro a ha hall
  rcases Prod.Lex.le_iff.mp ha with h1 | ⟨h1, h2⟩
  · have h := hall 1
    rw [one_nsmul, lexPlane, unital_apply_of_nonneg _ _ _ ha] at h
    have hlt : toLex ((0 : ℝ), (1 : ℝ)) < a := Prod.Lex.lt_iff.mpr (Or.inl h1)
    have hmin : a ⊓ toLex ((0 : ℝ), (1 : ℝ)) = toLex ((0 : ℝ), (1 : ℝ)) := inf_of_le_right hlt.le
    rw [hmin] at h
    exact False.elim (hlt.ne h)
  · rcases h2.eq_or_lt with h20 | h2pos
    · exact ofLex.injective (Prod.ext h1.symm h20.symm)
    · obtain ⟨n, hn⟩ := exists_nat_gt ((ofLex a).2⁻¹)
      have hns : toLex ((0 : ℝ), (1 : ℝ)) < n • a := by
        refine Prod.Lex.lt_iff.mpr (Or.inr ⟨?_, ?_⟩)
        · change (0 : ℝ) = n • (ofLex a).1
          change (0 : ℝ) = (ofLex a).1 at h1
          rw [← h1, nsmul_zero]
        · change (1 : ℝ) < n • (ofLex a).2
          rw [nsmul_eq_mul]
          exact (inv_lt_iff_one_lt_mul₀ h2pos).mp hn
      have hn0 : 0 ≤ n • a := nsmul_nonneg ha n
      have h := hall n
      rw [lexPlane, unital_apply_of_nonneg _ _ _ hn0, inf_of_le_right hns.le] at h
      exact False.elim (hns.ne h)

/-- Negative witness: the identity truncation on the Archimedean space `ℝ` fails $(\tau_3)$. -/
theorem not_isArchimedean_identity_real : ¬ (identity ℝ).IsArchimedean := fun h ↦
  one_ne_zero (h 1 zero_le_one fun n ↦
    identity_apply_of_nonneg (nsmul_nonneg zero_le_one n))

end Witnesses

end Truncation

end TruncationDef

end PaperLib.VectorLattice
