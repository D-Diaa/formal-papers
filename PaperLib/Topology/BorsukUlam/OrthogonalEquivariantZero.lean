module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Topology.Order.IntermediateValue

/-!
# Equivariant Zeros of Hyperoctahedral Maps on Orthonormal Frames

This module introduces ordered orthonormal frames `EquivariantTopology.OrthonormalFrame k` in
$\mathbb{R}^k$, the left action of the hyperoctahedral group $B_k = (\mathbb{Z}/2\mathbb{Z})^k
\rtimes S_k$ by coordinate sign flips and index permutations, the $\binom{k}{2}$-dimensional real
pair-sign representation `EquivariantTopology.PairSignRep k`, the equivariance predicate
`EquivariantTopology.IsHyperoctahedralEquivariant`, and the canonical hypothesis
`EquivariantTopology.MusinOrthogonalZeroHypothesis k` for Musin's equivariant zero theorem on the
orthogonal group $O(k)$.

We also prove the low-dimensional base cases $k = 0$, $k = 1$, and $k = 2$ unconditionally under
standard Lean axioms: for $k < 2$ the representation space `PairSignRep k` is trivial, while for
$k = 2$ the continuous planar rotation path $\theta \mapsto R(\theta)$ from $0$ to $\pi/2$
reverses the sign of the unique pair coordinate by equivariance, yielding a zero by the
intermediate value theorem.

## Main declarations

* `EquivariantTopology.OrthonormalFrame`, `EquivariantTopology.stdOrthonormalFrame`: ordered
  orthonormal $k$-frames in $\mathbb{R}^k$ with the subspace topology.
* `EquivariantTopology.signFlipFrame`, `EquivariantTopology.permFrame`: continuous left actions of
  sign-flip vectors and permutations on `OrthonormalFrame k`, satisfying semidirect commutation.
* `EquivariantTopology.PairSignRep`, `EquivariantTopology.signFlipRep`,
  `EquivariantTopology.permRep`: the $\binom{k}{2}$-dimensional real $B_k$-representation indexed
  by $2$-element subsets of `Fin k`.
* `EquivariantTopology.IsHyperoctahedralEquivariant`: $B_k$-equivariance predicate for maps
  `OrthonormalFrame k → PairSignRep k`.
* `EquivariantTopology.MusinOrthogonalZeroHypothesis`: canonical `Prop` statement of Musin's
  equivariant zero theorem on $O(k)$ (O. R. Musin, 2026, preprint, *Borsuk–Ulam type theorem for
  the orthogonal group and orthogonal four-partitions*, Theorem 1.1).
* `EquivariantTopology.musinOrthogonalZeroHypothesis_zero`,
  `EquivariantTopology.musinOrthogonalZeroHypothesis_one`,
  `EquivariantTopology.musinOrthogonalZeroHypothesis_two`: unconditional proofs for $k = 0, 1, 2$
  under standard Lean axioms.
-/

@[expose] public section

namespace EquivariantTopology

open scoped RealInnerProductSpace

/-- An ordered orthonormal frame in $\mathbb{R}^k$, represented as an orthonormal family
`Fin k → EuclideanSpace ℝ (Fin k)` carrying the subspace topology. -/
abbrev OrthonormalFrame (k : ℕ) : Type :=
  { e : Fin k → EuclideanSpace ℝ (Fin k) // Orthonormal ℝ e }

/-- Extensionality for ordered orthonormal frames. -/
lemma OrthonormalFrame.ext {k : ℕ} {e₁ e₂ : OrthonormalFrame k}
    (h : ∀ i, e₁.1 i = e₂.1 i) : e₁ = e₂ :=
  Subtype.ext (funext h)

/-- The standard orthonormal frame in $\mathbb{R}^k$. -/
noncomputable def stdOrthonormalFrame (k : ℕ) : OrthonormalFrame k :=
  ⟨fun i ↦ EuclideanSpace.basisFun (Fin k) ℝ i,
    (EuclideanSpace.basisFun (Fin k) ℝ).orthonormal⟩

/-- Definitional formula for `stdOrthonormalFrame`. -/
lemma stdOrthonormalFrame_def (k : ℕ) :
    (stdOrthonormalFrame k).1 = fun i ↦ EuclideanSpace.basisFun (Fin k) ℝ i := rfl

/-- Evaluating the `i`-th vector of `stdOrthonormalFrame k`. -/
@[simp, grind =]
lemma stdOrthonormalFrame_apply (k : ℕ) (i : Fin k) :
    (stdOrthonormalFrame k).1 i = EuclideanSpace.basisFun (Fin k) ℝ i := rfl

/-- For every `k : ℕ`, the space of ordered orthonormal `k`-frames is nonempty. -/
theorem nonempty_orthonormalFrame (k : ℕ) : Nonempty (OrthonormalFrame k) :=
  ⟨stdOrthonormalFrame k⟩

section FrameAction

/-- Sign-flip action of `ε : Fin k → Bool` on `OrthonormalFrame k`, negating the `i`-th basis
vector whenever `ε i = true`. -/
def signFlipFrame {k : ℕ} (ε : Fin k → Bool) (e : OrthonormalFrame k) : OrthonormalFrame k :=
  ⟨fun i ↦ (if ε i then (-1 : ℝ) else 1) • e.1 i, by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.mp e.2) i j]
    simp only [starRingEnd_apply, star_trivial]
    by_cases hij : i = j
    · subst hij
      cases ε i <;> simp
    · simp [hij]⟩

/-- Definitional formula for `signFlipFrame`. -/
lemma signFlipFrame_def {k : ℕ} (ε : Fin k → Bool) (e : OrthonormalFrame k) :
    (signFlipFrame ε e).1 = fun i ↦ (if ε i then (-1 : ℝ) else 1) • e.1 i := rfl

/-- The `i`-th vector of `signFlipFrame ε e`. -/
@[simp, grind =]
lemma signFlipFrame_apply {k : ℕ} (ε : Fin k → Bool) (e : OrthonormalFrame k) (i : Fin k) :
    (signFlipFrame ε e).1 i = (if ε i then (-1 : ℝ) else 1) • e.1 i := rfl

/-- For fixed `ε`, `signFlipFrame ε` is continuous on `OrthonormalFrame k`. -/
lemma continuous_signFlipFrame {k : ℕ} (ε : Fin k → Bool) :
    Continuous (signFlipFrame ε : OrthonormalFrame k → OrthonormalFrame k) := by
  refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
  exact Continuous.const_smul
    ((continuous_apply (A := fun _ : Fin k ↦ EuclideanSpace ℝ (Fin k)) i).comp
      continuous_subtype_val) (if ε i then (-1 : ℝ) else 1)

/-- Flipping no signs acts as the identity on `OrthonormalFrame k`. -/
@[simp, grind =]
lemma signFlipFrame_false {k : ℕ} (e : OrthonormalFrame k) :
    signFlipFrame (fun _ ↦ false) e = e := by
  refine OrthonormalFrame.ext fun i ↦ ?_
  simp

/-- Composition of two sign flips on `OrthonormalFrame k` corresponds to pointwise `xor`. -/
lemma signFlipFrame_signFlipFrame {k : ℕ} (ε₁ ε₂ : Fin k → Bool) (e : OrthonormalFrame k) :
    signFlipFrame ε₁ (signFlipFrame ε₂ e) = signFlipFrame (fun i ↦ xor (ε₁ i) (ε₂ i)) e := by
  refine OrthonormalFrame.ext fun i ↦ ?_
  simp only [signFlipFrame_apply, smul_smul]
  cases ε₁ i <;> cases ε₂ i <;> simp

/-- Every sign flip `signFlipFrame ε` is an involution on `OrthonormalFrame k`. -/
@[simp, grind =]
lemma signFlipFrame_involutive {k : ℕ} (ε : Fin k → Bool) (e : OrthonormalFrame k) :
    signFlipFrame ε (signFlipFrame ε e) = e := by
  rw [signFlipFrame_signFlipFrame]
  simp

/-- Left permutation action of `σ : Equiv.Perm (Fin k)` on `OrthonormalFrame k`, sending vector
index `i` to `e (σ⁻¹ i)`. -/
def permFrame {k : ℕ} (σ : Equiv.Perm (Fin k)) (e : OrthonormalFrame k) : OrthonormalFrame k :=
  ⟨fun i ↦ e.1 (σ⁻¹ i), e.2.comp _ (Equiv.injective σ⁻¹)⟩

/-- Definitional formula for `permFrame`. -/
lemma permFrame_def {k : ℕ} (σ : Equiv.Perm (Fin k)) (e : OrthonormalFrame k) :
    (permFrame σ e).1 = fun i ↦ e.1 (σ⁻¹ i) := rfl

/-- The `i`-th vector of `permFrame σ e`. -/
@[simp, grind =]
lemma permFrame_apply {k : ℕ} (σ : Equiv.Perm (Fin k)) (e : OrthonormalFrame k) (i : Fin k) :
    (permFrame σ e).1 i = e.1 (σ⁻¹ i) := rfl

/-- For fixed `σ`, `permFrame σ` is continuous on `OrthonormalFrame k`. -/
lemma continuous_permFrame {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Continuous (permFrame σ : OrthonormalFrame k → OrthonormalFrame k) := by
  refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
  exact (continuous_apply (σ⁻¹ i)).comp continuous_subtype_val

/-- The identity permutation fixes every orthonormal frame. -/
@[simp, grind =]
lemma permFrame_one {k : ℕ} (e : OrthonormalFrame k) :
    permFrame 1 e = e := by
  ext i
  simp

/-- `permFrame` is a left action of `Equiv.Perm (Fin k)` on `OrthonormalFrame k`. -/
lemma permFrame_mul {k : ℕ} (σ τ : Equiv.Perm (Fin k)) (e : OrthonormalFrame k) :
    permFrame (σ * τ) e = permFrame σ (permFrame τ e) := by
  ext i
  simp [mul_inv_rev]

/-- Applying `permFrame σ⁻¹` cancels `permFrame σ`. -/
@[simp, grind =]
lemma permFrame_inv_cancel {k : ℕ} (σ : Equiv.Perm (Fin k)) (e : OrthonormalFrame k) :
    permFrame σ⁻¹ (permFrame σ e) = e := by
  rw [← permFrame_mul, inv_mul_cancel, permFrame_one]

/-- Semidirect commutation between `permFrame` and `signFlipFrame`. -/
lemma permFrame_signFlipFrame {k : ℕ} (σ : Equiv.Perm (Fin k)) (ε : Fin k → Bool)
    (e : OrthonormalFrame k) :
    permFrame σ (signFlipFrame ε e) = signFlipFrame (fun i ↦ ε (σ⁻¹ i)) (permFrame σ e) :=
  OrthonormalFrame.ext fun _ ↦ rfl

end FrameAction

section PairSignRepresentation

/-- The $\binom{k}{2}$-dimensional real vector space indexed by $2$-element subsets of `Fin k`,
carrying the hyperoctahedral pair-sign representation. -/
abbrev PairSignRep (k : ℕ) : Type :=
  { s : Finset (Fin k) // s.card = 2 } → ℝ

/-- Sign-flip action of `ε : Fin k → Bool` on `PairSignRep k`, multiplying the coordinate at a
$2$-element subset `s` by the product of the signs of its two elements. -/
def signFlipRep {k : ℕ} (ε : Fin k → Bool) (v : PairSignRep k) : PairSignRep k :=
  fun s ↦ (∏ i ∈ s.1, if ε i then (-1 : ℝ) else 1) * v s

/-- Definitional formula for `signFlipRep`. -/
lemma signFlipRep_def {k : ℕ} (ε : Fin k → Bool) (v : PairSignRep k) :
    signFlipRep ε v = fun s ↦ (∏ i ∈ s.1, if ε i then (-1 : ℝ) else 1) * v s := rfl

/-- Evaluating `signFlipRep ε v` at a $2$-element subset `s`. -/
@[simp, grind =]
lemma signFlipRep_apply {k : ℕ} (ε : Fin k → Bool) (v : PairSignRep k)
    (s : { s : Finset (Fin k) // s.card = 2 }) :
    signFlipRep ε v s = (∏ i ∈ s.1, if ε i then (-1 : ℝ) else 1) * v s := rfl

/-- `signFlipRep ε` is continuous on `PairSignRep k`. -/
lemma continuous_signFlipRep {k : ℕ} (ε : Fin k → Bool) :
    Continuous (signFlipRep ε : PairSignRep k → PairSignRep k) :=
  continuous_pi fun s ↦ continuous_const.mul (continuous_apply s)

/-- `signFlipRep ε` preserves `0`. -/
@[simp, grind =]
lemma signFlipRep_zero {k : ℕ} (ε : Fin k → Bool) :
    signFlipRep ε (0 : PairSignRep k) = 0 := by
  ext s
  simp

/-- `signFlipRep ε` is additive. -/
lemma signFlipRep_add {k : ℕ} (ε : Fin k → Bool) (v w : PairSignRep k) :
    signFlipRep ε (v + w) = signFlipRep ε v + signFlipRep ε w := by
  ext s
  simp [mul_add]

/-- `signFlipRep ε` commutes with scalar multiplication. -/
lemma signFlipRep_smul {k : ℕ} (ε : Fin k → Bool) (c : ℝ) (v : PairSignRep k) :
    signFlipRep ε (c • v) = c • signFlipRep ε v := by
  ext s
  simp [mul_left_comm]

/-- `signFlipRep ε` preserves negation. -/
@[simp, grind =]
lemma signFlipRep_neg {k : ℕ} (ε : Fin k → Bool) (v : PairSignRep k) :
    signFlipRep ε (-v) = -signFlipRep ε v := by
  ext s
  simp

/-- Flipping no signs acts as the identity on `PairSignRep k`. -/
@[simp, grind =]
lemma signFlipRep_false {k : ℕ} (v : PairSignRep k) :
    signFlipRep (fun _ ↦ false) v = v := by
  ext s
  simp

/-- Composition of two sign-flip actions on `PairSignRep k` corresponds to pointwise `xor`. -/
lemma signFlipRep_signFlipRep {k : ℕ} (ε₁ ε₂ : Fin k → Bool) (v : PairSignRep k) :
    signFlipRep ε₁ (signFlipRep ε₂ v) = signFlipRep (fun i ↦ xor (ε₁ i) (ε₂ i)) v := by
  ext s
  simp only [signFlipRep_apply, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases ε₁ i <;> cases ε₂ i <;> norm_num

/-- Every `signFlipRep ε` is an involution on `PairSignRep k`. -/
@[simp, grind =]
lemma signFlipRep_involutive {k : ℕ} (ε : Fin k → Bool) (v : PairSignRep k) :
    signFlipRep ε (signFlipRep ε v) = v := by
  rw [signFlipRep_signFlipRep]
  simp

/-- Left permutation action of `σ : Equiv.Perm (Fin k)` on `PairSignRep k`. -/
def permRep {k : ℕ} (σ : Equiv.Perm (Fin k)) (v : PairSignRep k) : PairSignRep k :=
  fun s ↦ v ⟨s.1.map σ.symm.toEmbedding, by simp [s.2]⟩

/-- Definitional formula for `permRep`. -/
lemma permRep_def {k : ℕ} (σ : Equiv.Perm (Fin k)) (v : PairSignRep k) :
    permRep σ v = fun s ↦ v ⟨s.1.map σ.symm.toEmbedding, by simp [s.2]⟩ := rfl

/-- Evaluating `permRep σ v` at a $2$-element subset `s`. -/
@[simp, grind =]
lemma permRep_apply {k : ℕ} (σ : Equiv.Perm (Fin k)) (v : PairSignRep k)
    (s : { s : Finset (Fin k) // s.card = 2 }) :
    permRep σ v s = v ⟨s.1.map σ.symm.toEmbedding, by simp [s.2]⟩ := rfl

/-- `permRep σ` is continuous on `PairSignRep k`. -/
lemma continuous_permRep {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Continuous (permRep σ : PairSignRep k → PairSignRep k) :=
  continuous_pi fun s ↦
    continuous_apply (⟨s.1.map σ.symm.toEmbedding, by simp [s.2]⟩ :
      { s : Finset (Fin k) // s.card = 2 })

/-- `permRep σ` preserves `0`. -/
@[simp, grind =]
lemma permRep_zero {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    permRep σ (0 : PairSignRep k) = 0 := rfl

/-- `permRep σ` is additive. -/
lemma permRep_add {k : ℕ} (σ : Equiv.Perm (Fin k)) (v w : PairSignRep k) :
    permRep σ (v + w) = permRep σ v + permRep σ w := rfl

/-- `permRep σ` commutes with scalar multiplication. -/
lemma permRep_smul {k : ℕ} (σ : Equiv.Perm (Fin k)) (c : ℝ) (v : PairSignRep k) :
    permRep σ (c • v) = c • permRep σ v := rfl

/-- `permRep σ` preserves negation. -/
@[simp, grind =]
lemma permRep_neg {k : ℕ} (σ : Equiv.Perm (Fin k)) (v : PairSignRep k) :
    permRep σ (-v) = -permRep σ v := rfl

/-- The identity permutation acts as the identity on `PairSignRep k`. -/
@[simp, grind =]
lemma permRep_one {k : ℕ} (v : PairSignRep k) :
    permRep 1 v = v := by
  ext s
  simp only [permRep_apply]
  congr 1
  ext x
  simp

/-- `permRep` is a left action of `Equiv.Perm (Fin k)` on `PairSignRep k`. -/
lemma permRep_mul {k : ℕ} (σ τ : Equiv.Perm (Fin k)) (v : PairSignRep k) :
    permRep (σ * τ) v = permRep σ (permRep τ v) := by
  ext s
  simp only [permRep_apply]
  congr 1
  ext x
  simp [Equiv.Perm.mul_apply]

/-- Applying `permRep σ⁻¹` cancels `permRep σ`. -/
@[simp, grind =]
lemma permRep_inv_cancel {k : ℕ} (σ : Equiv.Perm (Fin k)) (v : PairSignRep k) :
    permRep σ⁻¹ (permRep σ v) = v := by
  rw [← permRep_mul, inv_mul_cancel, permRep_one]

/-- Semidirect commutation between `permRep` and `signFlipRep`. -/
lemma permRep_signFlipRep {k : ℕ} (σ : Equiv.Perm (Fin k)) (ε : Fin k → Bool)
    (v : PairSignRep k) :
    permRep σ (signFlipRep ε v) = signFlipRep (fun i ↦ ε (σ⁻¹ i)) (permRep σ v) := by
  ext s
  simp [Finset.prod_map]

/-- Equivariance of a map `f : OrthonormalFrame k → PairSignRep k` under the hyperoctahedral
group $B_k$ generated by coordinate sign flips and permutations. -/
def IsHyperoctahedralEquivariant {k : ℕ} (f : OrthonormalFrame k → PairSignRep k) : Prop :=
  (∀ (ε : Fin k → Bool) (e : OrthonormalFrame k), f (signFlipFrame ε e) = signFlipRep ε (f e)) ∧
  (∀ (σ : Equiv.Perm (Fin k)) (e : OrthonormalFrame k), f (permFrame σ e) = permRep σ (f e))

/-- Definitional formula for `IsHyperoctahedralEquivariant`. -/
lemma isHyperoctahedralEquivariant_def {k : ℕ} (f : OrthonormalFrame k → PairSignRep k) :
    IsHyperoctahedralEquivariant f =
      ((∀ (ε : Fin k → Bool) (e : OrthonormalFrame k),
          f (signFlipFrame ε e) = signFlipRep ε (f e)) ∧
       (∀ (σ : Equiv.Perm (Fin k)) (e : OrthonormalFrame k),
          f (permFrame σ e) = permRep σ (f e))) := rfl

/-- Characterization of `IsHyperoctahedralEquivariant` as sign-flip and permutation
equivariance. -/
lemma isHyperoctahedralEquivariant_iff {k : ℕ} (f : OrthonormalFrame k → PairSignRep k) :
    IsHyperoctahedralEquivariant f ↔
      (∀ (ε : Fin k → Bool) (e : OrthonormalFrame k),
        f (signFlipFrame ε e) = signFlipRep ε (f e)) ∧
      (∀ (σ : Equiv.Perm (Fin k)) (e : OrthonormalFrame k),
        f (permFrame σ e) = permRep σ (f e)) := Iff.rfl

/-- Sign-flip equivariance extracted from `IsHyperoctahedralEquivariant`. -/
lemma IsHyperoctahedralEquivariant.signFlip {k : ℕ} {f : OrthonormalFrame k → PairSignRep k}
    (hf : IsHyperoctahedralEquivariant f) (ε : Fin k → Bool) (e : OrthonormalFrame k) :
    f (signFlipFrame ε e) = signFlipRep ε (f e) :=
  hf.1 ε e

/-- Permutation equivariance extracted from `IsHyperoctahedralEquivariant`. -/
lemma IsHyperoctahedralEquivariant.perm {k : ℕ} {f : OrthonormalFrame k → PairSignRep k}
    (hf : IsHyperoctahedralEquivariant f) (σ : Equiv.Perm (Fin k)) (e : OrthonormalFrame k) :
    f (permFrame σ e) = permRep σ (f e) :=
  hf.2 σ e

end PairSignRepresentation

section MusinHypothesis

/-- Canonical `Prop` hypothesis for Musin's equivariant zero theorem on the orthogonal group
$O(k)$: every continuous $B_k$-equivariant map `OrthonormalFrame k → PairSignRep k` attains
`0` at some orthonormal frame (O. R. Musin, 2026, preprint, *Borsuk–Ulam type theorem for the
orthogonal group and orthogonal four-partitions*, Theorem 1.1). -/
def MusinOrthogonalZeroHypothesis (k : ℕ) : Prop :=
  ∀ f : OrthonormalFrame k → PairSignRep k,
    Continuous f → IsHyperoctahedralEquivariant f → ∃ e : OrthonormalFrame k, f e = 0

/-- Definitional formula for `MusinOrthogonalZeroHypothesis`. -/
lemma musinOrthogonalZeroHypothesis_def (k : ℕ) :
    MusinOrthogonalZeroHypothesis k =
      (∀ f : OrthonormalFrame k → PairSignRep k,
        Continuous f → IsHyperoctahedralEquivariant f → ∃ e : OrthonormalFrame k, f e = 0) :=
  rfl

/-- Characterization of `MusinOrthogonalZeroHypothesis k`. -/
lemma musinOrthogonalZeroHypothesis_iff (k : ℕ) :
    MusinOrthogonalZeroHypothesis k ↔
      ∀ f : OrthonormalFrame k → PairSignRep k,
        Continuous f → IsHyperoctahedralEquivariant f → ∃ e : OrthonormalFrame k, f e = 0 :=
  Iff.rfl

/-- For `k < 2`, `PairSignRep k` is a subsingleton, so `MusinOrthogonalZeroHypothesis k` holds
trivially at the standard orthonormal frame. -/
theorem musinOrthogonalZeroHypothesis_of_lt_two {k : ℕ} (hk : k < 2) :
    MusinOrthogonalZeroHypothesis k := by
  intro f _ _
  refine ⟨stdOrthonormalFrame k, funext fun s ↦ ?_⟩
  have hle : s.1.card ≤ k := by simpa using s.1.card_le_univ
  omega

/-- Unconditional $k = 0$ case of `MusinOrthogonalZeroHypothesis` under standard Lean axioms. -/
theorem musinOrthogonalZeroHypothesis_zero : MusinOrthogonalZeroHypothesis 0 :=
  musinOrthogonalZeroHypothesis_of_lt_two (by decide)

/-- Unconditional $k = 1$ case of `MusinOrthogonalZeroHypothesis` under standard Lean axioms. -/
theorem musinOrthogonalZeroHypothesis_one : MusinOrthogonalZeroHypothesis 1 :=
  musinOrthogonalZeroHypothesis_of_lt_two (by decide)

/-- Planar rotation frame in $\mathbb{R}^2$ at angle $\theta$, with columns
$(\cos\theta, \sin\theta)$ and $(-\sin\theta, \cos\theta)$. -/
noncomputable def rotFrame (θ : ℝ) : OrthonormalFrame 2 :=
  ⟨fun i ↦ WithLp.toLp 2 fun j : Fin 2 ↦
      if i = 0 then (if j = 0 then Real.cos θ else Real.sin θ)
      else (if j = 0 then -Real.sin θ else Real.cos θ), by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> rw [PiLp.inner_apply]
    · simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
    · simp [Fin.sum_univ_two]
      ring
    · simp [Fin.sum_univ_two]
      ring
    · simp [Fin.sum_univ_two, Real.sin_sq_add_cos_sq]⟩

/-- First vector of `rotFrame θ`. -/
@[simp, grind =]
lemma rotFrame_apply_zero (θ : ℝ) :
    (rotFrame θ).1 0 = WithLp.toLp 2 (fun j : Fin 2 ↦
      if j = 0 then Real.cos θ else Real.sin θ) := rfl

/-- Second vector of `rotFrame θ`. -/
@[simp, grind =]
lemma rotFrame_apply_one (θ : ℝ) :
    (rotFrame θ).1 1 = WithLp.toLp 2 (fun j : Fin 2 ↦
      if j = 0 then -Real.sin θ else Real.cos θ) := rfl

/-- `rotFrame` is continuous in the angle parameter $\theta \in \mathbb{R}$. -/
lemma continuous_rotFrame : Continuous rotFrame := by
  refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
  fin_cases i <;> fin_cases j <;> dsimp
  · exact Real.continuous_cos
  · exact Real.continuous_sin
  · exact Real.continuous_sin.neg
  · exact Real.continuous_cos

/-- Rotating by $\pi / 2$ from `rotFrame 0` equals swapping the two frame vectors and negating the
second vector. -/
lemma rotFrame_pi_div_two :
    rotFrame (Real.pi / 2) =
      signFlipFrame (fun i : Fin 2 ↦ decide (i = 1))
        (permFrame (Equiv.swap (0 : Fin 2) 1) (rotFrame 0)) := by
  refine OrthonormalFrame.ext fun i ↦ PiLp.ext fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- Unconditional $k = 2$ case of `MusinOrthogonalZeroHypothesis` under standard Lean axioms,
proved via the intermediate value theorem along the planar rotation path `[0, π / 2]`. -/
theorem musinOrthogonalZeroHypothesis_two : MusinOrthogonalZeroHypothesis 2 := by
  intro f hf_cont hf_eq
  let s0 : { s : Finset (Fin 2) // s.card = 2 } := ⟨Finset.univ, by decide⟩
  have hs_uniq : ∀ s : { s : Finset (Fin 2) // s.card = 2 }, s = s0 := by
    intro s
    ext x
    have hsub : s.1 ⊆ Finset.univ := Finset.subset_univ s.1
    have heq : s.1 = Finset.univ :=
      Finset.eq_of_subset_of_card_le hsub (by simp [s.2])
    simp [s0, heq]
  let g : ℝ → ℝ := fun θ ↦ f (rotFrame θ) s0
  have hg_cont : Continuous g :=
    (continuous_apply s0).comp (hf_cont.comp continuous_rotFrame)
  have hg_half : g (Real.pi / 2) = -g 0 := by
    dsimp [g]
    rw [rotFrame_pi_div_two, hf_eq.signFlip, hf_eq.perm]
    have hmap : s0.1.map (Equiv.swap (0 : Fin 2) 1).symm.toEmbedding = s0.1 := by
      ext x
      simp [s0]
    have hprod :
        (∏ i ∈ s0.1, if decide (i = (1 : Fin 2)) then (-1 : ℝ) else 1) = -1 := by
      simp [s0]
    simp only [signFlipRep_apply, permRep_apply, hprod]
    have hs_eq :
        (⟨s0.1.map (Equiv.swap (0 : Fin 2) 1).symm.toEmbedding, by simp [s0.2]⟩ :
          { s : Finset (Fin 2) // s.card = 2 }) = s0 := Subtype.ext hmap
    rw [hs_eq]
    ring
  have hpi_nonneg : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hzero : ∃ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), g θ = 0 := by
    by_cases h0 : g 0 ≤ 0
    · refine intermediate_value_Icc hpi_nonneg hg_cont.continuousOn ?_
      rw [hg_half]
      exact ⟨h0, neg_nonneg.mpr h0⟩
    · have h0' : 0 ≤ g 0 := le_of_not_ge h0
      refine intermediate_value_Icc' hpi_nonneg hg_cont.continuousOn ?_
      rw [hg_half]
      exact ⟨neg_nonpos.mpr h0', h0'⟩
  rcases hzero with ⟨θ, _, hθ⟩
  refine ⟨rotFrame θ, funext fun s ↦ ?_⟩
  rw [hs_uniq s]
  exact hθ

end MusinHypothesis

end EquivariantTopology
