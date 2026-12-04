/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Sofic.Ultraproduct

/-!
# Continuous First-Order Logic and Metric Theory of Universal Sofic Groups

This module develops continuous first-order model theory for metric groups with bi-invariant
diameter-`≤ 1` metrics, specializing to finite symmetric groups equipped with normalized Hamming
distance (`Group.HammingPerm`) and universal sofic metric ultraproducts (`UniversalSoficGroup ω n`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Bi-invariant bounded metric groups and Hamming symmetric groups**: the typeclass
   `Group.IsBiInvariantBoundedMetric`, its instance on `UniversalSoficGroup ω n`, and the
   wrapper `Group.HammingPerm` carrying `Equiv.Perm.normHammingDist` without an orphan metric
   instance on `Equiv.Perm`.
2. **Continuous first-order syntax, uniform continuity, and isometry invariance**: de Bruijn group
   terms (`Group.MetricGroupTerm`), continuous formulas (`Group.MetricGroupFormula`) and sentences
   (`Group.MetricGroupSentence`), uniform evaluation bounds, modulus-independent uniform continuity,
   and invariance under isometric group isomorphisms.
3. **Łoś's theorem and elementary equivalence**: convergence and ultralimit evaluation of continuous
   formulas and sentences in `UniversalSoficGroup ω n`, metric-group elementary equivalence
   (`Group.MetricGroupElemEquiv`), finite symmetric separation, and asymptotic sentence oscillation
   under the Alekseev–Thom non-elementary-equivalence predicate
   `UniversalSoficGroup.HasNonElemEquivUltraproducts`.

## Main definitions

- `Group.IsBiInvariantBoundedMetric`: typeclass for metric groups of diameter `≤ 1` with left- and
  right-translation-invariant distance.
- `Group.HammingPerm`, `Group.HammingPerm.ofPerm`, `Group.HammingPerm.permCongr`: wrapper type for
  `Equiv.Perm α` equipped with the normalized Hamming metric and group-isometric transport along
  bijections.
- `Group.MetricGroupTerm`, `Group.MetricGroupTerm.eval`, `Group.MetricGroupTerm.lipConst`:
  `n`-ary de Bruijn group terms, term evaluation, and word-length Lipschitz constants.
- `Group.MetricGroupFormula`, `Group.MetricGroupSentence`, `Group.MetricGroupFormula.eval`,
  `Group.MetricGroupSentence.eval`, `Group.MetricGroupFormula.evalBound`: continuous first-order
  formulas and sentences, group evaluations, and uniform evaluation bounds.
- `Group.MetricGroupElemEquiv`: elementary equivalence of metric groups with respect to continuous
  metric-group sentences.
- `UniversalSoficGroup.HasNonElemEquivUltraproducts`: Alekseev–Thom non-elementary-equivalence
  predicate asserting the existence of free ultrafilters on `ℕ` with distinct continuous theories
  for `UniversalSoficGroup ω (fun m ↦ m + 1)`.

## Main results

- `Group.IsBiInvariantBoundedMetric.dist_inv`, `Group.IsBiInvariantBoundedMetric.dist_conj`,
  `Group.IsBiInvariantBoundedMetric.dist_mul_le_add`,
  `Group.HammingPerm.instIsBiInvariantBoundedMetric`,
  `UniversalSoficGroup.instIsBiInvariantBoundedMetric`,
  `Group.HammingPerm.isometry_permCongr`, `Group.HammingPerm.dist_one_swap_finTwo`:
  bi-invariant metric calculus, instances for finite Hamming symmetric groups and universal sofic
  ultraproducts, isometric conjugation, and separation witness on `Fin 2`.
- `Group.MetricGroupTerm.map_eval`, `Group.MetricGroupTerm.equiv_eval`,
  `Group.MetricGroupTerm.dist_eval_eval_le`, `Group.MetricGroupFormula.evalBound_nonneg`,
  `Group.MetricGroupFormula.abs_eval_le_evalBound`,
  `Group.MetricGroupFormula.exists_delta_eval_sub_lt`,
  `Group.MetricGroupFormula.exists_delta_eval_sub_le`,
  `Group.MetricGroupFormula.uniformContinuous_eval`,
  `Group.MetricGroupFormula.eval_mulEquiv_isometry`,
  `Group.MetricGroupSentence.eval_mulEquiv_isometry`:
  homomorphism preservation, term Lipschitz bounds, uniform formula bounds, uniform continuity,
  and isometric isomorphism invariance.
- `Group.MetricGroupFormula.tendsto_eval_universalSoficGroup`,
  `Group.MetricGroupFormula.eval_universalSoficGroup`,
  `Group.MetricGroupSentence.tendsto_eval_universalSoficGroup`,
  `Group.MetricGroupSentence.eval_universalSoficGroup`:
  **Łoś's theorem** for `UniversalSoficGroup ω n`.
- `UniversalSoficGroup.elemEquiv_pure`, `Group.not_metricGroupElemEquiv_hammingPerm_fin_one_two`,
  `UniversalSoficGroup.exists_sentence_oscillation_of_hasNonElemEquivUltraproducts`:
  principal ultraproduct elementary equivalence, non-equivalence of `HammingPerm (Fin 1)` and
  `HammingPerm (Fin 2)`, and asymptotic finite-symmetric sentence oscillation from
  `UniversalSoficGroup.HasNonElemEquivUltraproducts`.

## References

* [H. Wielandt, *Finite Permutation Groups*][Wielandt-1964] (1964), Academic Press, New York, Ch. I,
  ISBN 978-0-12-749650-4.
* W. Hodges, *Model Theory* (1993), Cambridge University Press, Ch. 2 & Ch. 9 (§§9.1–9.5),
  doi:10.1017/cbo9780511551574, ISBN 978-0-521-30442-9.
* [K. Tent and M. Ziegler, *A Course in Model Theory*][Tent_Ziegler] (2012), Lecture Notes in Logic,
  Ch. 1 & Ch. 2 (§2.3), doi:10.1017/cbo9781139015417.
* I. Ben Yaacov, A. Berenstein, C. W. Henson, and A. Usvyatsov, *Model theory for metric
  structures*, in *Model Theory with Applications to Algebra and Analysis, Vol. II*, London Math.
  Soc. Lecture Note Ser. 350 (2008), 315–427.
* V. G. Pestov, *Hyperlinear and sofic groups: a brief guide*, Bull. Symbolic Logic 14 (2008),
  449–480.
* V. Alekseev and A. Thom, *On non-isomorphic universal sofic groups*, unpublished preprint,
  arXiv:2406.06741 (2024), Theorem 5.5.

## Tags

sofic groups, universal sofic group, continuous logic, metric groups, ultraproduct, Los theorem
-/

public section

namespace Group

section BiInvariantBoundedMetric

/-- A metric group `(G, dist)` has a *bi-invariant bounded metric* if `dist` has diameter at most
`1` and is both left- and right-translation invariant. -/
class IsBiInvariantBoundedMetric (G : Type*) [Group G] [MetricSpace G] : Prop where
  /-- Diameter bound `dist x y ≤ 1`. -/
  dist_le_one : ∀ x y : G, dist x y ≤ 1
  /-- Left-translation invariance `dist (z * x) (z * y) = dist x y`. -/
  dist_mul_left : ∀ z x y : G, dist (z * x) (z * y) = dist x y
  /-- Right-translation invariance `dist (x * z) (y * z) = dist x y`. -/
  dist_mul_right : ∀ x y z : G, dist (x * z) (y * z) = dist x y

/-- Logical characterization of `IsBiInvariantBoundedMetric`. -/
theorem isBiInvariantBoundedMetric_iff (G : Type*) [Group G] [MetricSpace G] :
    IsBiInvariantBoundedMetric G ↔
      (∀ x y : G, dist x y ≤ 1) ∧ (∀ z x y : G, dist (z * x) (z * y) = dist x y) ∧
        (∀ x y z : G, dist (x * z) (y * z) = dist x y) :=
  ⟨fun h ↦ ⟨h.dist_le_one, h.dist_mul_left, h.dist_mul_right⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Definitional unfolding of `IsBiInvariantBoundedMetric`. -/
theorem isBiInvariantBoundedMetric_def (G : Type*) [Group G] [MetricSpace G] :
    IsBiInvariantBoundedMetric G =
      ((∀ x y : G, dist x y ≤ 1) ∧ (∀ z x y : G, dist (z * x) (z * y) = dist x y) ∧
        (∀ x y z : G, dist (x * z) (y * z) = dist x y)) :=
  propext (isBiInvariantBoundedMetric_iff G)

namespace IsBiInvariantBoundedMetric
variable {G : Type*} [Group G] [MetricSpace G] [IsBiInvariantBoundedMetric G]

/-- Inversion invariance `dist x⁻¹ y⁻¹ = dist x y` in any bi-invariant bounded metric group. -/
theorem dist_inv (x y : G) : dist x⁻¹ y⁻¹ = dist x y := by
  rw [← dist_mul_left x x⁻¹ y⁻¹, mul_inv_cancel, ← dist_mul_right _ _ y, one_mul, mul_assoc,
    inv_mul_cancel, mul_one, dist_comm]

/-- Conjugation invariance `dist (z * x * z⁻¹) (z * y * z⁻¹) = dist x y`. -/
theorem dist_conj (z x y : G) : dist (z * x * z⁻¹) (z * y * z⁻¹) = dist x y := by
  rw [dist_mul_right, dist_mul_left]

/-- Product subadditivity `dist (x₁ * x₂) (y₁ * y₂) ≤ dist x₁ y₁ + dist x₂ y₂`. -/
theorem dist_mul_le_add (x₁ x₂ y₁ y₂ : G) :
    dist (x₁ * x₂) (y₁ * y₂) ≤ dist x₁ y₁ + dist x₂ y₂ :=
  (dist_triangle _ (x₁ * y₂) _).trans_eq (by rw [dist_mul_left, dist_mul_right, add_comm])

end IsBiInvariantBoundedMetric

end BiInvariantBoundedMetric

end Group

/-- Every universal sofic group `UniversalSoficGroup ω n` carries a bi-invariant bounded metric. -/
instance UniversalSoficGroup.instIsBiInvariantBoundedMetric {ι : Type*} (ω : Ultrafilter ι)
    (n : ι → ℕ) : Group.IsBiInvariantBoundedMetric (UniversalSoficGroup ω n) where
  dist_le_one := UniversalSoficGroup.dist_le_one
  dist_mul_left := UniversalSoficGroup.dist_mul_left
  dist_mul_right := UniversalSoficGroup.dist_mul_right

namespace Group

/-- Wrapper around `Equiv.Perm α` carrying the normalized Hamming metric when `α` is finite,
avoiding an orphan global `MetricSpace (Equiv.Perm α)` instance. -/
@[ext]
structure HammingPerm (α : Type*) where
  /-- Underlying permutation in `Equiv.Perm α`. -/
  toPerm : Equiv.Perm α

namespace HammingPerm

/-- Wrap a permutation `σ : Equiv.Perm α` as a `HammingPerm α`. -/
@[expose] def ofPerm {α : Type*} (σ : Equiv.Perm α) : HammingPerm α := ⟨σ⟩

/-- Definitional unfolding of `HammingPerm.ofPerm`. -/
theorem ofPerm_def {α : Type*} (σ : Equiv.Perm α) : ofPerm σ = ⟨σ⟩ := rfl

/-- Underlying permutation of `HammingPerm.ofPerm σ`. -/
@[simp, grind =] lemma toPerm_ofPerm {α : Type*} (σ : Equiv.Perm α) :
    (ofPerm σ).toPerm = σ := rfl

/-- Wrapping the underlying permutation `σ.toPerm` recovers `σ`. -/
@[simp, grind =] lemma ofPerm_toPerm {α : Type*} (σ : HammingPerm α) :
    ofPerm σ.toPerm = σ := rfl

/-- Identity element `1` on `HammingPerm α` inherited from `Equiv.Perm α`. -/
instance instOne {α : Type*} : One (HammingPerm α) := ⟨⟨1⟩⟩

/-- Multiplication on `HammingPerm α` inherited from `Equiv.Perm α`. -/
instance instMul {α : Type*} : Mul (HammingPerm α) := ⟨fun σ τ ↦ ⟨σ.toPerm * τ.toPerm⟩⟩

/-- Inversion on `HammingPerm α` inherited from `Equiv.Perm α`. -/
instance instInv {α : Type*} : Inv (HammingPerm α) := ⟨fun σ ↦ ⟨σ.toPerm⁻¹⟩⟩

/-- Group structure on `HammingPerm α` inherited from `Equiv.Perm α`. -/
instance instGroup {α : Type*} : Group (HammingPerm α) where
  mul_assoc a b c := HammingPerm.ext (mul_assoc a.toPerm b.toPerm c.toPerm)
  one_mul a := HammingPerm.ext (one_mul a.toPerm)
  mul_one a := HammingPerm.ext (mul_one a.toPerm)
  inv_mul_cancel a := HammingPerm.ext (inv_mul_cancel a.toPerm)

/-- Underlying permutation of `1 : HammingPerm α`. -/
@[simp, grind =] lemma toPerm_one {α : Type*} : (1 : HammingPerm α).toPerm = 1 := rfl

/-- Underlying permutation of a product in `HammingPerm α`. -/
@[simp, grind =] lemma toPerm_mul {α : Type*} (σ τ : HammingPerm α) :
    (σ * τ).toPerm = σ.toPerm * τ.toPerm := rfl

/-- Underlying permutation of an inverse in `HammingPerm α`. -/
@[simp, grind =] lemma toPerm_inv {α : Type*} (σ : HammingPerm α) :
    σ⁻¹.toPerm = σ.toPerm⁻¹ := rfl

/-- `ofPerm 1` equals `1 : HammingPerm α`. -/
@[simp, grind =] lemma ofPerm_one {α : Type*} : ofPerm (1 : Equiv.Perm α) = 1 := rfl

/-- `ofPerm` preserves multiplication. -/
@[simp, grind =] lemma ofPerm_mul {α : Type*} (σ τ : Equiv.Perm α) :
    ofPerm (σ * τ) = ofPerm σ * ofPerm τ := rfl

/-- `ofPerm` preserves inversion. -/
@[simp, grind =] lemma ofPerm_inv {α : Type*} (σ : Equiv.Perm α) :
    ofPerm σ⁻¹ = (ofPerm σ)⁻¹ := rfl

/-- Bi-invariant normalized Hamming metric on `HammingPerm α` for any finite type `α`. -/
noncomputable instance instMetricSpace {α : Type*} [Fintype α] : MetricSpace (HammingPerm α) where
  dist σ τ := σ.toPerm.normHammingDist τ.toPerm
  dist_self σ := Equiv.Perm.normHammingDist_self _
  dist_comm σ τ := Equiv.Perm.normHammingDist_comm _ _
  dist_triangle σ τ ρ := Equiv.Perm.normHammingDist_triangle _ _ _
  eq_of_dist_eq_zero {σ τ} h := HammingPerm.ext (Equiv.Perm.normHammingDist_eq_zero_iff.mp h)

/-- Distance formula on `HammingPerm α` in terms of `Equiv.Perm.normHammingDist`. -/
@[simp, grind =] theorem dist_eq {α : Type*} [Fintype α] (σ τ : HammingPerm α) :
    dist σ τ = σ.toPerm.normHammingDist τ.toPerm := rfl

/-- `HammingPerm α` satisfies `IsBiInvariantBoundedMetric` for every finite type `α`. -/
instance instIsBiInvariantBoundedMetric {α : Type*} [Fintype α] :
    IsBiInvariantBoundedMetric (HammingPerm α) where
  dist_le_one σ τ := Equiv.Perm.normHammingDist_le_one _ _
  dist_mul_left γ σ τ := by simp [Equiv.Perm.normHammingDist_mul_left]
  dist_mul_right σ τ γ := by simp [Equiv.Perm.normHammingDist_mul_right]

/-- Transporting `HammingPerm α` along an equivalence `e : α ≃ β` as a group isomorphism. -/
@[expose] def permCongr {α β : Type*} (e : α ≃ β) : HammingPerm α ≃* HammingPerm β where
  toFun σ := ofPerm (e.permCongr σ.toPerm)
  invFun τ := ofPerm (e.symm.permCongr τ.toPerm)
  left_inv σ := HammingPerm.ext (Equiv.ext fun x ↦ by simp)
  right_inv τ := HammingPerm.ext (Equiv.ext fun x ↦ by simp)
  map_mul' σ τ := HammingPerm.ext (Equiv.permCongr_mul e σ.toPerm τ.toPerm)

/-- Application formula for `HammingPerm.permCongr`. -/
@[simp, grind =] theorem permCongr_apply {α β : Type*} (e : α ≃ β) (σ : HammingPerm α) :
    permCongr e σ = ofPerm (e.permCongr σ.toPerm) := rfl

/-- Transporting `HammingPerm` along a bijection between finite types is an isometry. -/
theorem isometry_permCongr {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    Isometry (permCongr e) :=
  Isometry.of_dist_eq fun σ τ ↦ by simp [Equiv.Perm.normHammingDist_permCongr]

/-- Concrete witness on `HammingPerm (Fin 2)`: `Equiv.swap 0 1` lies at distance `1` from `1`. -/
theorem dist_one_swap_finTwo :
    dist (1 : HammingPerm (Fin 2)) (ofPerm (Equiv.swap 0 1)) = 1 := by
  have hswap : Equiv.swap (0 : Fin 2) 1 = finRotate 2 := by decide
  rw [dist_eq, toPerm_one, toPerm_ofPerm, hswap, Equiv.Perm.normHammingDist_one_finRotate le_rfl]

end HammingPerm

section ContinuousSyntax

/-- A group term in `n` de Bruijn variables. -/
inductive MetricGroupTerm (n : ℕ) : Type
  /-- The `k`-th free variable. -/
  | var (k : Fin n) : MetricGroupTerm n
  /-- The group identity `1`. -/
  | one : MetricGroupTerm n
  /-- Group multiplication `t₁ * t₂`. -/
  | mul (t₁ t₂ : MetricGroupTerm n) : MetricGroupTerm n
  /-- Group inversion `t⁻¹`. -/
  | inv (t : MetricGroupTerm n) : MetricGroupTerm n

/-- A continuous first-order formula for metric groups with `n` de Bruijn free variables.
Quantifiers range over the entire group `G` and bind variable `0 : Fin (n + 1)` via `Fin.cons`. -/
inductive MetricGroupFormula : ℕ → Type
  /-- Atomic distance formula `dist (t₁.eval G ρ) (t₂.eval G ρ)`. -/
  | dist {n : ℕ} (t₁ t₂ : MetricGroupTerm n) : MetricGroupFormula n
  /-- Application of a continuous `m`-ary connective `f : (Fin m → ℝ) → ℝ`. -/
  | connective {n m : ℕ} (f : (Fin m → ℝ) → ℝ) (hf : Continuous f)
      (φ : Fin m → MetricGroupFormula n) : MetricGroupFormula n
  /-- Supremum quantifier $\sup_{a \in G} \varphi(a, \bar{x})$. -/
  | sSup {n : ℕ} (φ : MetricGroupFormula (n + 1)) : MetricGroupFormula n
  /-- Infimum quantifier $\inf_{a \in G} \varphi(a, \bar{x})$. -/
  | sInf {n : ℕ} (φ : MetricGroupFormula (n + 1)) : MetricGroupFormula n

/-- A continuous first-order sentence for metric groups (`MetricGroupFormula 0`). -/
abbrev MetricGroupSentence : Type := MetricGroupFormula 0

namespace MetricGroupTerm

/-- Evaluate a group term `t : MetricGroupTerm n` in `G` under `ρ : Fin n → G`. -/
@[expose] def eval (G : Type*) [Group G] {n : ℕ} (ρ : Fin n → G) : MetricGroupTerm n → G
  | var k => ρ k
  | one => 1
  | mul t₁ t₂ => t₁.eval G ρ * t₂.eval G ρ
  | inv t => (t.eval G ρ)⁻¹

/-- Evaluation of a variable term `var k`. -/
@[simp] lemma eval_var (G : Type*) [Group G] {n : ℕ} (ρ : Fin n → G) (k : Fin n) :
    (var k).eval G ρ = ρ k := rfl

/-- Evaluation of the identity term `one`. -/
@[simp] lemma eval_one (G : Type*) [Group G] {n : ℕ} (ρ : Fin n → G) :
    (one : MetricGroupTerm n).eval G ρ = 1 := rfl

/-- Evaluation of a product term `mul t₁ t₂`. -/
@[simp] lemma eval_mul (G : Type*) [Group G] {n : ℕ} (ρ : Fin n → G)
    (t₁ t₂ : MetricGroupTerm n) : (mul t₁ t₂).eval G ρ = t₁.eval G ρ * t₂.eval G ρ := rfl

/-- Evaluation of an inverse term `inv t`. -/
@[simp] lemma eval_inv (G : Type*) [Group G] {n : ℕ} (ρ : Fin n → G) (t : MetricGroupTerm n) :
    (inv t).eval G ρ = (t.eval G ρ)⁻¹ := rfl

/-- Every group homomorphism commutes with term evaluation. -/
theorem map_eval {G H : Type*} [Group G] [Group H] (Φ : G →* H) {n : ℕ}
    (ρ : Fin n → G) (t : MetricGroupTerm n) : Φ (t.eval G ρ) = t.eval H (Φ ∘ ρ) := by
  induction t with
  | var _ => rfl
  | one => exact map_one Φ
  | mul _ _ ih₁ ih₂ => rw [eval_mul, eval_mul, map_mul, ih₁, ih₂]
  | inv _ ih => rw [eval_inv, eval_inv, map_inv, ih]

/-- Every group isomorphism commutes with term evaluation. -/
theorem equiv_eval {G H : Type*} [Group G] [Group H] (Φ : G ≃* H) {n : ℕ}
    (ρ : Fin n → G) (t : MetricGroupTerm n) : Φ (t.eval G ρ) = t.eval H (Φ ∘ ρ) :=
  map_eval Φ.toMonoidHom ρ t

/-- Uniform Lipschitz constant (word length) of a group term `t : MetricGroupTerm n`. -/
@[expose] def lipConst {n : ℕ} : MetricGroupTerm n → ℕ
  | var _ => 1
  | one => 0
  | mul t₁ t₂ => t₁.lipConst + t₂.lipConst
  | inv t => t.lipConst

/-- Term evaluation is uniformly Lipschitz across all bi-invariant bounded metric groups. -/
theorem dist_eval_eval_le (G : Type*) [Group G] [MetricSpace G] [IsBiInvariantBoundedMetric G]
    {n : ℕ} {ρ₁ ρ₂ : Fin n → G} {δ : ℝ} (hδ : ∀ k, dist (ρ₁ k) (ρ₂ k) ≤ δ)
    (t : MetricGroupTerm n) : Dist.dist (t.eval G ρ₁) (t.eval G ρ₂) ≤ (t.lipConst : ℝ) * δ := by
  induction t with
  | var k => simpa [lipConst] using hδ k
  | one => simp [lipConst]
  | mul _ _ ih₁ ih₂ =>
    rw [eval_mul, eval_mul, lipConst, Nat.cast_add, add_mul]
    exact (IsBiInvariantBoundedMetric.dist_mul_le_add _ _ _ _).trans (add_le_add ih₁ ih₂)
  | inv _ ih => rw [eval_inv, eval_inv, lipConst, IsBiInvariantBoundedMetric.dist_inv]; exact ih

end MetricGroupTerm

namespace MetricGroupFormula

/-- Evaluate a continuous logic formula `φ : MetricGroupFormula n` in `G` under `ρ : Fin n → G`. -/
@[expose] noncomputable def eval (G : Type*) [Group G] [MetricSpace G] :
    ∀ {n : ℕ}, (Fin n → G) → MetricGroupFormula n → ℝ
  | _, ρ, dist t₁ t₂ => Dist.dist (t₁.eval G ρ) (t₂.eval G ρ)
  | _, ρ, connective f _ φ => f (fun i ↦ (φ i).eval G ρ)
  | _, ρ, sSup φ => SupSet.sSup (Set.range fun a : G ↦ φ.eval G (Fin.cons a ρ))
  | _, ρ, sInf φ => InfSet.sInf (Set.range fun a : G ↦ φ.eval G (Fin.cons a ρ))

/-- Evaluation of an atomic distance formula `dist t₁ t₂`. -/
@[simp] lemma eval_dist (G : Type*) [Group G] [MetricSpace G] {n : ℕ} (ρ : Fin n → G)
    (t₁ t₂ : MetricGroupTerm n) :
    (dist t₁ t₂).eval G ρ = Dist.dist (t₁.eval G ρ) (t₂.eval G ρ) := rfl

/-- Evaluation of a continuous connective formula `connective f hf φ`. -/
@[simp] lemma eval_connective (G : Type*) [Group G] [MetricSpace G] {n m : ℕ} (ρ : Fin n → G)
    (f : (Fin m → ℝ) → ℝ) (hf : Continuous f) (φ : Fin m → MetricGroupFormula n) :
    (connective f hf φ).eval G ρ = f (fun i ↦ (φ i).eval G ρ) := rfl

/-- Evaluation of a supremum-quantified formula `sSup φ`. -/
@[simp] lemma eval_sSup (G : Type*) [Group G] [MetricSpace G] {n : ℕ} (ρ : Fin n → G)
    (φ : MetricGroupFormula (n + 1)) :
    (sSup φ).eval G ρ = SupSet.sSup (Set.range fun a : G ↦ φ.eval G (Fin.cons a ρ)) := rfl

/-- Evaluation of an infimum-quantified formula `sInf φ`. -/
@[simp] lemma eval_sInf (G : Type*) [Group G] [MetricSpace G] {n : ℕ} (ρ : Fin n → G)
    (φ : MetricGroupFormula (n + 1)) :
    (sInf φ).eval G ρ = InfSet.sInf (Set.range fun a : G ↦ φ.eval G (Fin.cons a ρ)) := rfl

/-- Uniform bound on `|φ.eval G ρ|` across all bi-invariant bounded metric groups `G` and
assignments `ρ : Fin n → G`. -/
@[expose] noncomputable def evalBound : ∀ {n : ℕ}, MetricGroupFormula n → ℝ
  | _, dist _ _ => 1
  | _, connective f _ φ =>
    max (SupSet.sSup ((fun x ↦ |f x|) ''
      Set.pi Set.univ (fun i ↦ Set.Icc (-(φ i).evalBound) (φ i).evalBound))) 0
  | _, sSup φ => φ.evalBound
  | _, sInf φ => φ.evalBound

/-- Nonnegativity of `MetricGroupFormula.evalBound`. -/
theorem evalBound_nonneg {n : ℕ} (φ : MetricGroupFormula n) : 0 ≤ φ.evalBound := by
  induction φ with
  | dist _ _ => exact zero_le_one
  | connective _ _ _ => exact le_max_right _ 0
  | sSup _ ih => exact ih
  | sInf _ ih => exact ih

private lemma abs_sSup_range_le {G : Type*} [Group G] {g : G → ℝ} {C : ℝ}
    (hg : ∀ a : G, |g a| ≤ C) : |SupSet.sSup (Set.range g)| ≤ C := by
  have hbdd : BddAbove (Set.range g) := ⟨C, by rintro _ ⟨a, rfl⟩; exact (abs_le.mp (hg a)).2⟩
  exact abs_le.mpr ⟨(abs_le.mp (hg 1)).1.trans (le_csSup hbdd (Set.mem_range_self 1)),
    csSup_le (Set.range_nonempty g) fun _ ⟨a, ha⟩ ↦ ha ▸ (abs_le.mp (hg a)).2⟩

private lemma abs_sInf_range_le {G : Type*} [Group G] {g : G → ℝ} {C : ℝ}
    (hg : ∀ a : G, |g a| ≤ C) : |InfSet.sInf (Set.range g)| ≤ C := by
  have hbdd : BddBelow (Set.range g) := ⟨-C, by rintro _ ⟨a, rfl⟩; exact (abs_le.mp (hg a)).1⟩
  exact abs_le.mpr ⟨le_csInf (Set.range_nonempty g) fun _ ⟨a, ha⟩ ↦ ha ▸ (abs_le.mp (hg a)).1,
    (csInf_le hbdd (Set.mem_range_self 1)).trans (abs_le.mp (hg 1)).2⟩

/-- For every bi-invariant bounded metric group `G` and assignment `ρ : Fin n → G`,
`|φ.eval G ρ| ≤ φ.evalBound`. -/
theorem abs_eval_le_evalBound (G : Type*) [Group G] [MetricSpace G] [IsBiInvariantBoundedMetric G]
    {n : ℕ} (φ : MetricGroupFormula n) (ρ : Fin n → G) : |φ.eval G ρ| ≤ φ.evalBound := by
  induction φ with
  | dist _ _ =>
    rw [eval_dist, evalBound, abs_of_nonneg dist_nonneg]
    exact IsBiInvariantBoundedMetric.dist_le_one _ _
  | connective f hf φ ih =>
    rw [eval_connective, evalBound]
    let K : Set (Fin _ → ℝ) := Set.pi Set.univ fun i ↦ Set.Icc (-(φ i).evalBound) (φ i).evalBound
    have hbdd : BddAbove ((fun x ↦ |f x|) '' K) :=
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image (continuous_abs.comp hf)).bddAbove
    exact (le_csSup hbdd (Set.mem_image_of_mem _ fun i _ ↦ abs_le.mp (ih i ρ))).trans
      (le_max_left _ 0)
  | sSup _ ih => exact abs_sSup_range_le fun a ↦ ih (Fin.cons a ρ)
  | sInf _ ih => exact abs_sInf_range_le fun a ↦ ih (Fin.cons a ρ)

/-- For any bi-invariant bounded metric group `G`, `{φ.eval G (Fin.cons a ρ) | a : G}` is
bounded above. -/
lemma bddAbove_range_eval (G : Type*) [Group G] [MetricSpace G] [IsBiInvariantBoundedMetric G]
    {n : ℕ} (φ : MetricGroupFormula (n + 1)) (ρ : Fin n → G) :
    BddAbove (Set.range fun a : G ↦ φ.eval G (Fin.cons a ρ)) :=
  ⟨φ.evalBound, by rintro _ ⟨a, rfl⟩; exact (abs_le.mp (φ.abs_eval_le_evalBound G _)).2⟩

/-- For any bi-invariant bounded metric group `G`, `{φ.eval G (Fin.cons a ρ) | a : G}` is
bounded below. -/
lemma bddBelow_range_eval (G : Type*) [Group G] [MetricSpace G] [IsBiInvariantBoundedMetric G]
    {n : ℕ} (φ : MetricGroupFormula (n + 1)) (ρ : Fin n → G) :
    BddBelow (Set.range fun a : G ↦ φ.eval G (Fin.cons a ρ)) :=
  ⟨-φ.evalBound, by rintro _ ⟨a, rfl⟩; exact (abs_le.mp (φ.abs_eval_le_evalBound G _)).1⟩

private lemma sSup_range_sub_le {G : Type*} [Group G] {g₁ g₂ : G → ℝ} {η : ℝ}
    (h₂ : BddAbove (Set.range g₂)) (h : ∀ a : G, g₁ a - g₂ a ≤ η) :
    SupSet.sSup (Set.range g₁) - SupSet.sSup (Set.range g₂) ≤ η :=
  sub_le_iff_le_add.mpr (csSup_le (Set.range_nonempty g₁) fun _ ⟨a, ha⟩ ↦ by
    rw [← ha]; linarith [h a, le_csSup h₂ (Set.mem_range_self a)])

private lemma sInf_range_sub_le {G : Type*} [Group G] {g₁ g₂ : G → ℝ} {η : ℝ}
    (h₁ : BddBelow (Set.range g₁)) (h : ∀ a : G, g₁ a - g₂ a ≤ η) :
    InfSet.sInf (Set.range g₁) - InfSet.sInf (Set.range g₂) ≤ η :=
  sub_le_comm.mp (le_csInf (Set.range_nonempty g₂) fun _ ⟨a, ha⟩ ↦ by
    rw [← ha]; linarith [h a, csInf_le h₁ (Set.mem_range_self a)])

/-- **Uniform Continuity of Metric-Group Formulas (strict form)**: for every formula
`φ : MetricGroupFormula n` and `ε > 0`, there exists `δ > 0` independent of `G : Type u` such
that assignments within `δ` evaluate `φ` strictly within `ε`. -/
theorem exists_delta_eval_sub_lt.{u} {n : ℕ} (φ : MetricGroupFormula n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (G : Type u) [Group G] [MetricSpace G] [IsBiInvariantBoundedMetric G]
      {ρ₁ ρ₂ : Fin n → G}, (∀ k, Dist.dist (ρ₁ k) (ρ₂ k) < δ) →
      |φ.eval G ρ₁ - φ.eval G ρ₂| < ε := by
  induction φ generalizing ε with
  | dist t₁ t₂ =>
    let L : ℕ := t₁.lipConst + t₂.lipConst
    have hden : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have hδ : 0 < ε / ((L : ℝ) + 1) := div_pos hε hden
    refine ⟨ε / ((L : ℝ) + 1), hδ, fun G _ _ _ ρ₁ ρ₂ hclose ↦ ?_⟩
    rw [eval_dist, eval_dist]
    have h1 := t₁.dist_eval_eval_le G (fun k ↦ (hclose k).le)
    have h2 := t₂.dist_eval_eval_le G (fun k ↦ (hclose k).le)
    have hR := dist_triangle4_right (t₁.eval G ρ₁) (t₂.eval G ρ₁) (t₁.eval G ρ₂) (t₂.eval G ρ₂)
    have hL := dist_triangle4_left (t₁.eval G ρ₁) (t₂.eval G ρ₁) (t₁.eval G ρ₂) (t₂.eval G ρ₂)
    have hlt : (L : ℝ) * (ε / ((L : ℝ) + 1)) < ε := by
      have hm := mul_lt_mul_of_pos_right (lt_add_one (L : ℝ)) hδ
      rwa [mul_div_cancel₀ _ hden.ne'] at hm
    have hsum : (t₁.lipConst : ℝ) * (ε / ((L : ℝ) + 1)) +
        (t₂.lipConst : ℝ) * (ε / ((L : ℝ) + 1)) = (L : ℝ) * (ε / ((L : ℝ) + 1)) := by
      simp [L, add_mul]
    have habs : |Dist.dist (t₁.eval G ρ₁) (t₂.eval G ρ₁) -
        Dist.dist (t₁.eval G ρ₂) (t₂.eval G ρ₂)| ≤ (L : ℝ) * (ε / ((L : ℝ) + 1)) :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    exact habs.trans_lt hlt
  | @connective n m f hf φ ih =>
    by_cases hm : m = 0
    · subst hm; refine ⟨1, zero_lt_one, fun G _ _ _ ρ₁ ρ₂ _ ↦ ?_⟩
      have heq : (fun i : Fin 0 ↦ (φ i).eval G ρ₁) = fun i : Fin 0 ↦ (φ i).eval G ρ₂ :=
        Subsingleton.elim _ _
      simp [heq, hε]
    · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
      let K : Set (Fin m → ℝ) := Set.pi Set.univ fun i ↦ Set.Icc (-(φ i).evalBound) (φ i).evalBound
      have huc : UniformContinuousOn f K :=
        (isCompact_univ_pi fun _ ↦ isCompact_Icc).uniformContinuousOn_of_continuous hf.continuousOn
      obtain ⟨η, hη, hη_spec⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
      choose δ_i hδ_pos hδ_spec using fun i : Fin m ↦ ih i hη
      refine ⟨Finset.univ.inf' hne δ_i, (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hδ_pos i,
        fun G _ _ _ ρ₁ ρ₂ hclose ↦ ?_⟩
      rw [eval_connective, eval_connective, ← Real.dist_eq]
      refine hη_spec _ (fun i _ ↦ abs_le.mp ((φ i).abs_eval_le_evalBound G ρ₁))
        _ (fun i _ ↦ abs_le.mp ((φ i).abs_eval_le_evalBound G ρ₂)) ((dist_pi_lt_iff hη).mpr ?_)
      intro i; rw [Real.dist_eq]
      exact hδ_spec i G fun k ↦ (hclose k).trans_le (Finset.inf'_le δ_i (Finset.mem_univ i))
  | sSup φ ih =>
    obtain ⟨δ, hδ, hspec⟩ := ih (half_pos hε)
    refine ⟨δ, hδ, fun G _ _ _ ρ₁ ρ₂ hclose ↦ ?_⟩
    have hpt : ∀ a : G, |φ.eval G (Fin.cons a ρ₁) - φ.eval G (Fin.cons a ρ₂)| ≤ ε / 2 :=
      fun a ↦ (hspec G (Fin.cases (by simpa using hδ) hclose)).le
    exact (abs_sub_le_iff.mpr
      ⟨sSup_range_sub_le (φ.bddAbove_range_eval G ρ₂) fun a ↦ (abs_sub_le_iff.mp (hpt a)).1,
       sSup_range_sub_le (φ.bddAbove_range_eval G ρ₁) fun a ↦ (abs_sub_le_iff.mp (hpt a)).2⟩
      ).trans_lt (half_lt_self hε)
  | sInf φ ih =>
    obtain ⟨δ, hδ, hspec⟩ := ih (half_pos hε)
    refine ⟨δ, hδ, fun G _ _ _ ρ₁ ρ₂ hclose ↦ ?_⟩
    have hpt : ∀ a : G, |φ.eval G (Fin.cons a ρ₁) - φ.eval G (Fin.cons a ρ₂)| ≤ ε / 2 :=
      fun a ↦ (hspec G (Fin.cases (by simpa using hδ) hclose)).le
    exact (abs_sub_le_iff.mpr
      ⟨sInf_range_sub_le (φ.bddBelow_range_eval G ρ₁) fun a ↦ (abs_sub_le_iff.mp (hpt a)).1,
       sInf_range_sub_le (φ.bddBelow_range_eval G ρ₂) fun a ↦ (abs_sub_le_iff.mp (hpt a)).2⟩
      ).trans_lt (half_lt_self hε)

/-- **Uniform Continuity of Metric-Group Formulas (non-strict form)**: assignments within `δ`
evaluate `φ` within `ε` uniformly across all bi-invariant bounded metric groups `G : Type u`. -/
theorem exists_delta_eval_sub_le.{u} {n : ℕ} (φ : MetricGroupFormula n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (G : Type u) [Group G] [MetricSpace G] [IsBiInvariantBoundedMetric G]
      {ρ₁ ρ₂ : Fin n → G}, (∀ k, Dist.dist (ρ₁ k) (ρ₂ k) < δ) →
      |φ.eval G ρ₁ - φ.eval G ρ₂| ≤ ε :=
  let ⟨δ, hδ, hspec⟩ := φ.exists_delta_eval_sub_lt.{u} hε
  ⟨δ, hδ, fun G _ _ _ _ _ hclose ↦ (hspec G hclose).le⟩

/-- For any fixed bi-invariant bounded metric group `G`, formula evaluation is uniformly continuous
on `Fin n → G`. -/
theorem uniformContinuous_eval (G : Type*) [Group G] [MetricSpace G] [IsBiInvariantBoundedMetric G]
    {n : ℕ} (φ : MetricGroupFormula n) : UniformContinuous (fun ρ : Fin n → G ↦ φ.eval G ρ) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε; obtain ⟨δ, hδ, hspec⟩ := φ.exists_delta_eval_sub_lt hε
  exact ⟨δ, hδ, fun ρ₁ ρ₂ hdist ↦ Real.dist_eq _ _ ▸
    hspec G fun k ↦ (dist_le_pi_dist ρ₁ ρ₂ k).trans_lt hdist⟩

private lemma range_finCons_eq_of_mulEquiv {G H : Type*} [Group G] [MetricSpace G]
    [Group H] [MetricSpace H] (Φ : G ≃* H) {n : ℕ} {φ : MetricGroupFormula (n + 1)}
    {ρ : Fin n → G} (ih : ∀ ρ' : Fin (n + 1) → G, φ.eval H (Φ ∘ ρ') = φ.eval G ρ') :
    (Set.range fun b : H ↦ φ.eval H (Fin.cons b (Φ ∘ ρ))) =
      Set.range fun a : G ↦ φ.eval G (Fin.cons a ρ) := by
  ext r; simp only [Set.mem_range]; constructor
  · rintro ⟨b, rfl⟩; refine ⟨Φ.symm b, ?_⟩
    have h : Φ ∘ Fin.cons (Φ.symm b) ρ = Fin.cons b (Φ ∘ ρ) := by
      ext k; refine Fin.cases ?_ (fun _ ↦ rfl) k; simp
    rw [← ih (Fin.cons (Φ.symm b) ρ), h]
  · rintro ⟨a, rfl⟩; refine ⟨Φ a, ?_⟩
    have h : Fin.cons (Φ a) (Φ ∘ ρ) = Φ ∘ Fin.cons a ρ := by
      ext k; exact Fin.cases rfl (fun _ ↦ rfl) k
    rw [h, ih (Fin.cons a ρ)]

/-- Every isometric group isomorphism preserves evaluation of continuous metric-group formulas. -/
theorem eval_mulEquiv_isometry {G H : Type*} [Group G] [MetricSpace G] [Group H] [MetricSpace H]
    (Φ : G ≃* H) (hΦ : Isometry Φ) {n : ℕ} (φ : MetricGroupFormula n) (ρ : Fin n → G) :
    φ.eval H (Φ ∘ ρ) = φ.eval G ρ := by
  induction φ with
  | dist t₁ t₂ => simp only [eval_dist, ← t₁.equiv_eval Φ ρ, ← t₂.equiv_eval Φ ρ, hΦ.dist_eq]
  | connective _ _ _ ih => simp only [eval_connective, ih]
  | sSup _ ih => rw [eval_sSup, eval_sSup, range_finCons_eq_of_mulEquiv Φ ih]
  | sInf _ ih => rw [eval_sInf, eval_sInf, range_finCons_eq_of_mulEquiv Φ ih]

end MetricGroupFormula

namespace MetricGroupSentence

/-- Evaluate a continuous metric-group sentence `σ : MetricGroupSentence` in `G`. -/
@[expose] noncomputable def eval (G : Type*) [Group G] [MetricSpace G]
    (σ : MetricGroupSentence) : ℝ :=
  MetricGroupFormula.eval G Fin.elim0 σ

/-- Definitional unfolding of `MetricGroupSentence.eval`. -/
theorem eval_def (G : Type*) [Group G] [MetricSpace G] (σ : MetricGroupSentence) :
    σ.eval G = MetricGroupFormula.eval G Fin.elim0 σ := rfl

/-- Every isometric group isomorphism preserves evaluation of continuous metric-group sentences. -/
theorem eval_mulEquiv_isometry {G H : Type*} [Group G] [MetricSpace G] [Group H] [MetricSpace H]
    (Φ : G ≃* H) (hΦ : Isometry Φ) (σ : MetricGroupSentence) : σ.eval H = σ.eval G := by
  have h : (Φ ∘ Fin.elim0) = Fin.elim0 := Subsingleton.elim _ _
  simpa only [eval, h] using MetricGroupFormula.eval_mulEquiv_isometry Φ hΦ σ Fin.elim0

end MetricGroupSentence
end ContinuousSyntax

section LosTheorem
open MetricGroupFormula

section Helpers

private def permProjHom {ι : Type*} (n : ι → ℕ) (i : ι) :
    PermSeq n →* HammingPerm (Fin (n i)) where
  toFun a := HammingPerm.ofPerm (a i)
  map_one' := rfl
  map_mul' _ _ := rfl

private noncomputable def universalMkHom {ι : Type*} (ω : Ultrafilter ι) (n : ι → ℕ) :
    PermSeq n →* UniversalSoficGroup ω n where
  toFun := UniversalSoficGroup.mk
  map_one' := UniversalSoficGroup.mk_one
  map_mul' := UniversalSoficGroup.mk_mul

private lemma tendsto_limUnder_eval {ι : Type*} (ω : Ultrafilter ι) (n : ι → ℕ) {k : ℕ}
    (φ : MetricGroupFormula k) (x : Fin k → PermSeq n) :
    Filter.Tendsto
      (fun i ↦ φ.eval (HammingPerm (Fin (n i))) (fun j ↦ HammingPerm.ofPerm (x j i)))
      (ω : Filter ι)
      (nhds ((ω : Filter ι).limUnder
        (fun i ↦ φ.eval (HammingPerm (Fin (n i))) (fun j ↦ HammingPerm.ofPerm (x j i))))) :=
  Ultrafilter.tendsto_limUnder_of_eventually_mem_Icc ω
    (Filter.Eventually.of_forall fun _ ↦ abs_le.mp (φ.abs_eval_le_evalBound _ _))

private lemma finCons_mk {ι : Type*} (ω : Ultrafilter ι) {n : ι → ℕ} {k : ℕ}
    (y : PermSeq n) (x : Fin k → PermSeq n) :
    Fin.cons (UniversalSoficGroup.mk (ω := ω) y)
        (fun j ↦ UniversalSoficGroup.mk (ω := ω) (x j)) =
      fun j ↦ UniversalSoficGroup.mk (ω := ω) ((Fin.cons y x : Fin (k + 1) → PermSeq n) j) := by
  ext j; exact Fin.cases rfl (fun _ ↦ rfl) j

private lemma finCons_coord {ι : Type*} {n : ι → ℕ} {k : ℕ}
    (y : PermSeq n) (x : Fin k → PermSeq n) (i : ι) :
    (fun j ↦ HammingPerm.ofPerm ((Fin.cons y x : Fin (k + 1) → PermSeq n) j i)) =
      Fin.cons (HammingPerm.ofPerm (y i)) (fun j ↦ HammingPerm.ofPerm (x j i)) := by
  ext j; exact Fin.cases rfl (fun _ ↦ rfl) j

private lemma tendsto_eval_finCons {ι : Type*} (ω : Ultrafilter ι) (n : ι → ℕ) {k : ℕ}
    (φ : MetricGroupFormula (k + 1)) (x : Fin k → PermSeq n) (y : PermSeq n)
    (ih : ∀ x' : Fin (k + 1) → PermSeq n, Filter.Tendsto
      (fun i ↦ φ.eval (HammingPerm (Fin (n i))) (fun j ↦ HammingPerm.ofPerm (x' j i)))
      (ω : Filter ι)
      (nhds (φ.eval (UniversalSoficGroup ω n) (fun j ↦ UniversalSoficGroup.mk (x' j))))) :
    Filter.Tendsto
      (fun i ↦ φ.eval (HammingPerm (Fin (n i)))
        (Fin.cons (HammingPerm.ofPerm (y i)) (fun j ↦ HammingPerm.ofPerm (x j i))))
      (ω : Filter ι)
      (nhds (φ.eval (UniversalSoficGroup ω n)
        (Fin.cons (UniversalSoficGroup.mk y) (fun j ↦ UniversalSoficGroup.mk (x j))))) := by
  simpa only [finCons_mk, finCons_coord] using ih (Fin.cons y x)

private lemma eval_sSup_le_limUnder {ι : Type*} (ω : Ultrafilter ι) (n : ι → ℕ) {k : ℕ}
    (φ : MetricGroupFormula (k + 1)) (x : Fin k → PermSeq n)
    (ih : ∀ x' : Fin (k + 1) → PermSeq n, Filter.Tendsto
      (fun i ↦ φ.eval (HammingPerm (Fin (n i))) (fun j ↦ HammingPerm.ofPerm (x' j i)))
      (ω : Filter ι)
      (nhds (φ.eval (UniversalSoficGroup ω n) (fun j ↦ UniversalSoficGroup.mk (x' j))))) :
    (sSup φ).eval (UniversalSoficGroup ω n) (fun j ↦ UniversalSoficGroup.mk (x j)) ≤
      (ω : Filter ι).limUnder
        (fun i ↦ (sSup φ).eval (HammingPerm (Fin (n i))) (fun j ↦ HammingPerm.ofPerm (x j i))) := by
  refine csSup_le (Set.range_nonempty _) fun _ ⟨q, hq⟩ ↦ ?_
  induction q using UniversalSoficGroup.ind with | _ y =>
  rw [← hq]
  exact le_of_tendsto_of_tendsto (tendsto_eval_finCons ω n φ x y ih)
    (tendsto_limUnder_eval ω n (sSup φ) x)
    (Filter.Eventually.of_forall fun i ↦ le_csSup (φ.bddAbove_range_eval _ _) ⟨_, rfl⟩)

private lemma limUnder_le_eval_sSup {ι : Type*} (ω : Ultrafilter ι) (n : ι → ℕ) {k : ℕ}
    (φ : MetricGroupFormula (k + 1)) (x : Fin k → PermSeq n)
    (ih : ∀ x' : Fin (k + 1) → PermSeq n, Filter.Tendsto
      (fun i ↦ φ.eval (HammingPerm (Fin (n i))) (fun j ↦ HammingPerm.ofPerm (x' j i)))
      (ω : Filter ι)
      (nhds (φ.eval (UniversalSoficGroup ω n) (fun j ↦ UniversalSoficGroup.mk (x' j))))) :
    (ω : Filter ι).limUnder
        (fun i ↦ (sSup φ).eval (HammingPerm (Fin (n i))) (fun j ↦ HammingPerm.ofPerm (x j i))) ≤
      (sSup φ).eval (UniversalSoficGroup ω n) (fun j ↦ UniversalSoficGroup.mk (x j)) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hex : ∀ i : ι, ∃ a : HammingPerm (Fin (n i)),
      (sSup φ).eval (HammingPerm (Fin (n i))) (fun j ↦ HammingPerm.ofPerm (x j i)) - ε <
        φ.eval (HammingPerm (Fin (n i))) (Fin.cons a (fun j ↦ HammingPerm.ofPerm (x j i))) := by
    intro i
    obtain ⟨_, ⟨a, rfl⟩, h⟩ := exists_lt_of_lt_csSup
      (Set.range_nonempty fun a : HammingPerm (Fin (n i)) ↦
        φ.eval (HammingPerm (Fin (n i))) (Fin.cons a (fun j ↦ HammingPerm.ofPerm (x j i))))
      (sub_lt_self _ hε)
    exact ⟨a, h⟩
  choose a ha using hex
  have h1 := le_of_tendsto_of_tendsto
    ((tendsto_limUnder_eval ω n (sSup φ) x).sub tendsto_const_nhds)
    (tendsto_eval_finCons ω n φ x (fun i ↦ (a i).toPerm) ih)
    (Filter.Eventually.of_forall fun i ↦ (ha i).le)
  exact sub_le_iff_le_add.mp (h1.trans (le_csSup (φ.bddAbove_range_eval _ _) ⟨_, rfl⟩))

private lemma limUnder_le_eval_sInf {ι : Type*} (ω : Ultrafilter ι) (n : ι → ℕ) {k : ℕ}
    (φ : MetricGroupFormula (k + 1)) (x : Fin k → PermSeq n)
    (ih : ∀ x' : Fin (k + 1) → PermSeq n, Filter.Tendsto
      (fun i ↦ φ.eval (HammingPerm (Fin (n i))) (fun j ↦ HammingPerm.ofPerm (x' j i)))
      (ω : Filter ι)
      (nhds (φ.eval (UniversalSoficGroup ω n) (fun j ↦ UniversalSoficGroup.mk (x' j))))) :
    (ω : Filter ι).limUnder
        (fun i ↦ (sInf φ).eval (HammingPerm (Fin (n i))) (fun j ↦ HammingPerm.ofPerm (x j i))) ≤
      (sInf φ).eval (UniversalSoficGroup ω n) (fun j ↦ UniversalSoficGroup.mk (x j)) := by
  refine le_csInf (Set.range_nonempty _) fun _ ⟨q, hq⟩ ↦ ?_
  induction q using UniversalSoficGroup.ind with | _ y =>
  rw [← hq]
  exact le_of_tendsto_of_tendsto (tendsto_limUnder_eval ω n (sInf φ) x)
    (tendsto_eval_finCons ω n φ x y ih)
    (Filter.Eventually.of_forall fun i ↦ csInf_le (φ.bddBelow_range_eval _ _) ⟨_, rfl⟩)

private lemma eval_sInf_le_limUnder {ι : Type*} (ω : Ultrafilter ι) (n : ι → ℕ) {k : ℕ}
    (φ : MetricGroupFormula (k + 1)) (x : Fin k → PermSeq n)
    (ih : ∀ x' : Fin (k + 1) → PermSeq n, Filter.Tendsto
      (fun i ↦ φ.eval (HammingPerm (Fin (n i))) (fun j ↦ HammingPerm.ofPerm (x' j i)))
      (ω : Filter ι)
      (nhds (φ.eval (UniversalSoficGroup ω n) (fun j ↦ UniversalSoficGroup.mk (x' j))))) :
    (sInf φ).eval (UniversalSoficGroup ω n) (fun j ↦ UniversalSoficGroup.mk (x j)) ≤
      (ω : Filter ι).limUnder
        (fun i ↦ (sInf φ).eval (HammingPerm (Fin (n i))) (fun j ↦ HammingPerm.ofPerm (x j i))) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hex : ∀ i : ι, ∃ a : HammingPerm (Fin (n i)),
      φ.eval (HammingPerm (Fin (n i))) (Fin.cons a (fun j ↦ HammingPerm.ofPerm (x j i))) <
        (sInf φ).eval (HammingPerm (Fin (n i))) (fun j ↦ HammingPerm.ofPerm (x j i)) + ε := by
    intro i
    obtain ⟨_, ⟨a, rfl⟩, h⟩ := exists_lt_of_csInf_lt
      (Set.range_nonempty fun a : HammingPerm (Fin (n i)) ↦
        φ.eval (HammingPerm (Fin (n i))) (Fin.cons a (fun j ↦ HammingPerm.ofPerm (x j i))))
      (lt_add_of_pos_right _ hε)
    exact ⟨a, h⟩
  choose a ha using hex
  have h1 := le_of_tendsto_of_tendsto (tendsto_eval_finCons ω n φ x (fun i ↦ (a i).toPerm) ih)
    ((tendsto_limUnder_eval ω n (sInf φ) x).add tendsto_const_nhds)
    (Filter.Eventually.of_forall fun i ↦ (ha i).le)
  exact (csInf_le (φ.bddBelow_range_eval _ _) ⟨_, rfl⟩).trans h1

end Helpers

/-- **Łoś's Theorem for Universal Sofic Groups (`Tendsto` form)**: coordinate evaluations of `φ`
in `HammingPerm (Fin (n i))` converge along `ω` to the evaluation in `UniversalSoficGroup ω n`. -/
theorem MetricGroupFormula.tendsto_eval_universalSoficGroup {ι : Type*} (ω : Ultrafilter ι)
    (n : ι → ℕ) {k : ℕ} (φ : MetricGroupFormula k) (x : Fin k → PermSeq n) :
    Filter.Tendsto
      (fun i ↦ φ.eval (HammingPerm (Fin (n i))) (fun j ↦ HammingPerm.ofPerm (x j i)))
      (ω : Filter ι)
      (nhds (φ.eval (UniversalSoficGroup ω n) (fun j ↦ UniversalSoficGroup.mk (x j)))) := by
  induction φ with
  | @dist m t₁ t₂ =>
    have hcoord (t : MetricGroupTerm m) (i : ι) :
        (t.eval (PermSeq n) x) i =
          (t.eval (HammingPerm (Fin (n i))) (fun j ↦ HammingPerm.ofPerm (x j i))).toPerm := by
      have hm := t.map_eval (permProjHom n i) x
      have hfn : (⇑(permProjHom n i) ∘ x) = fun j ↦ HammingPerm.ofPerm (x j i) := rfl
      rw [hfn] at hm; exact congrArg HammingPerm.toPerm hm
    have hmk₁ : t₁.eval (UniversalSoficGroup ω n) (fun j ↦ UniversalSoficGroup.mk (x j)) =
        UniversalSoficGroup.mk (t₁.eval (PermSeq n) x) :=
      (t₁.map_eval (universalMkHom ω n) x).symm
    have hmk₂ : t₂.eval (UniversalSoficGroup ω n) (fun j ↦ UniversalSoficGroup.mk (x j)) =
        UniversalSoficGroup.mk (t₂.eval (PermSeq n) x) :=
      (t₂.map_eval (universalMkHom ω n) x).symm
    simp only [eval_dist, hmk₁, hmk₂, UniversalSoficGroup.dist_mk, HammingPerm.dist_eq,
      ← hcoord t₁, ← hcoord t₂]
    exact UniversalSoficGroup.tendsto_seqDist ω (t₁.eval (PermSeq n) x) (t₂.eval (PermSeq n) x)
  | connective _ hf _ ih =>
    simp only [eval_connective]
    exact (hf.tendsto _).comp (tendsto_pi_nhds.mpr fun j ↦ ih j x)
  | sSup φ ih =>
    rw [le_antisymm (eval_sSup_le_limUnder ω n φ x ih) (limUnder_le_eval_sSup ω n φ x ih)]
    exact tendsto_limUnder_eval ω n (sSup φ) x
  | sInf φ ih =>
    rw [le_antisymm (eval_sInf_le_limUnder ω n φ x ih) (limUnder_le_eval_sInf ω n φ x ih)]
    exact tendsto_limUnder_eval ω n (sInf φ) x

/-- **Łoś's Theorem for Universal Sofic Groups**: evaluating `φ` in `UniversalSoficGroup ω n`
equals the ultralimit along `ω` of coordinate evaluations in `HammingPerm (Fin (n i))`. -/
theorem MetricGroupFormula.eval_universalSoficGroup {ι : Type*} (ω : Ultrafilter ι) (n : ι → ℕ)
    {k : ℕ} (φ : MetricGroupFormula k) (x : Fin k → PermSeq n) :
    φ.eval (UniversalSoficGroup ω n) (fun j ↦ UniversalSoficGroup.mk (x j)) =
      (ω : Filter ι).limUnder
        (fun i ↦ φ.eval (HammingPerm (Fin (n i))) (fun j ↦ HammingPerm.ofPerm (x j i))) :=
  (φ.tendsto_eval_universalSoficGroup ω n x).limUnder_eq.symm

/-- **Łoś's Theorem for Sentences (`Tendsto` form)**: coordinate evaluations of `σ` in
`HammingPerm (Fin (n i))` converge along `ω` to `σ.eval (UniversalSoficGroup ω n)`. -/
theorem MetricGroupSentence.tendsto_eval_universalSoficGroup {ι : Type*} (ω : Ultrafilter ι)
    (n : ι → ℕ) (σ : MetricGroupSentence) :
    Filter.Tendsto (fun i ↦ σ.eval (HammingPerm (Fin (n i)))) (ω : Filter ι)
      (nhds (σ.eval (UniversalSoficGroup ω n))) := by
  let x₀ : Fin 0 → PermSeq n := Fin.elim0
  have h₁ : (fun j : Fin 0 ↦ UniversalSoficGroup.mk (ω := ω) (x₀ j)) = Fin.elim0 :=
    Subsingleton.elim _ _
  have h₂ : (fun i : ι ↦
      MetricGroupFormula.eval (HammingPerm (Fin (n i)))
        (fun j : Fin 0 ↦ HammingPerm.ofPerm (x₀ j i)) σ) =
      fun i : ι ↦ σ.eval (HammingPerm (Fin (n i))) := by
    ext i; exact congr_arg (fun ρ ↦ MetricGroupFormula.eval _ ρ σ) (Subsingleton.elim _ _)
  have h := MetricGroupFormula.tendsto_eval_universalSoficGroup ω n σ x₀
  rwa [h₁, h₂] at h

/-- **Łoś's Theorem for Sentences**: `σ.eval (UniversalSoficGroup ω n)` equals the ultralimit
`(ω : Filter ι).limUnder (fun i ↦ σ.eval (HammingPerm (Fin (n i))))`. -/
theorem MetricGroupSentence.eval_universalSoficGroup {ι : Type*} (ω : Ultrafilter ι) (n : ι → ℕ)
    (σ : MetricGroupSentence) :
    σ.eval (UniversalSoficGroup ω n) =
      (ω : Filter ι).limUnder (fun i ↦ σ.eval (HammingPerm (Fin (n i)))) :=
  (σ.tendsto_eval_universalSoficGroup ω n).limUnder_eq.symm

end LosTheorem

section ElementaryEquivalence

/-- Two metric groups `G` and `H` are *elementarily equivalent* (`MetricGroupElemEquiv G H`) if
every continuous metric-group sentence evaluates identically in `G` and `H`. -/
@[expose] def MetricGroupElemEquiv (G : Type*) (H : Type*) [Group G] [MetricSpace G]
    [Group H] [MetricSpace H] : Prop :=
  ∀ σ : MetricGroupSentence, σ.eval G = σ.eval H

/-- Definitional unfolding of `MetricGroupElemEquiv`. -/
theorem metricGroupElemEquiv_def (G : Type*) (H : Type*) [Group G] [MetricSpace G]
    [Group H] [MetricSpace H] :
    MetricGroupElemEquiv G H = (∀ σ : MetricGroupSentence, σ.eval G = σ.eval H) := rfl

/-- Logical characterization of `MetricGroupElemEquiv`. -/
theorem metricGroupElemEquiv_iff (G : Type*) (H : Type*) [Group G] [MetricSpace G]
    [Group H] [MetricSpace H] :
    MetricGroupElemEquiv G H ↔ ∀ σ : MetricGroupSentence, σ.eval G = σ.eval H := Iff.rfl

namespace MetricGroupElemEquiv

/-- Elementary equivalence is reflexive. -/
lemma refl (G : Type*) [Group G] [MetricSpace G] : MetricGroupElemEquiv G G := fun _ ↦ rfl

/-- Elementary equivalence is symmetric. -/
lemma symm {G H : Type*} [Group G] [MetricSpace G] [Group H] [MetricSpace H]
    (h : MetricGroupElemEquiv G H) : MetricGroupElemEquiv H G := fun σ ↦ (h σ).symm

/-- Elementary equivalence is transitive. -/
lemma trans {G H K : Type*} [Group G] [MetricSpace G] [Group H] [MetricSpace H]
    [Group K] [MetricSpace K] (hGH : MetricGroupElemEquiv G H) (hHK : MetricGroupElemEquiv H K) :
    MetricGroupElemEquiv G K := fun σ ↦ (hGH σ).trans (hHK σ)

/-- Isometric group isomorphisms induce elementary equivalence of metric groups. -/
theorem of_mulEquiv_isometry {G H : Type*} [Group G] [MetricSpace G] [Group H] [MetricSpace H]
    (Φ : G ≃* H) (hΦ : Isometry Φ) : MetricGroupElemEquiv G H :=
  fun σ ↦ (σ.eval_mulEquiv_isometry Φ hΦ).symm

end MetricGroupElemEquiv

/-- Concrete non-tautology witness: `HammingPerm (Fin 1)` and `HammingPerm (Fin 2)` are not
elementarily equivalent. -/
theorem not_metricGroupElemEquiv_hammingPerm_fin_one_two :
    ¬ MetricGroupElemEquiv (HammingPerm (Fin 1)) (HammingPerm (Fin 2)) := by
  let σ : MetricGroupSentence :=
    MetricGroupFormula.sSup (MetricGroupFormula.dist (MetricGroupTerm.var 0) MetricGroupTerm.one)
  intro h
  have h1 : σ.eval (HammingPerm (Fin 1)) = 0 := by
    have h0 : ∀ a : HammingPerm (Fin 1), dist a 1 = 0 := fun a ↦ by
      rw [HammingPerm.dist_eq, HammingPerm.toPerm_one, Subsingleton.elim a.toPerm 1,
        Equiv.Perm.normHammingDist_self]
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
      (le_csSup (MetricGroupFormula.bddAbove_range_eval _ _ _) ⟨1, ?_⟩)
    · rintro _ ⟨a, rfl⟩; simp [h0 a]
    · simp
  have h2 : 1 ≤ σ.eval (HammingPerm (Fin 2)) := by
    refine le_csSup (MetricGroupFormula.bddAbove_range_eval _ _ _)
      ⟨HammingPerm.ofPerm (Equiv.swap 0 1), ?_⟩
    have hd : dist (HammingPerm.ofPerm (Equiv.swap (0 : Fin 2) 1)) 1 = 1 := by
      rw [dist_comm, HammingPerm.dist_one_swap_finTwo]
    simpa [σ, MetricGroupSentence.eval] using hd
  linarith [h σ]

end ElementaryEquivalence

end Group

open Group in
/-- Every principal universal sofic group `UniversalSoficGroup (pure i₀) n` is elementarily
equivalent to `Group.HammingPerm (Fin (n i₀))`. -/
theorem UniversalSoficGroup.elemEquiv_pure {ι : Type*} (n : ι → ℕ) (i₀ : ι) :
    Group.MetricGroupElemEquiv (UniversalSoficGroup (pure i₀) n)
      (Group.HammingPerm (Fin (n i₀))) := by
  intro σ; rw [σ.eval_universalSoficGroup (pure i₀) n]
  exact (tendsto_pure_nhds (fun i ↦ σ.eval (HammingPerm (Fin (n i)))) i₀).limUnder_eq

namespace UniversalSoficGroup

open Group

/-- **Alekseev–Thom Continuous-Theory Non-Equivalence Hypothesis** (V. Alekseev and A. Thom,
*On non-isomorphic universal sofic groups*, unpublished preprint, arXiv:2406.06741, 2024,
Theorem 5.5): there exist free (nonprincipal) ultrafilters `ω₁, ω₂ : Ultrafilter ℕ` such that
the universal sofic groups `UniversalSoficGroup ω₁ (fun m ↦ m + 1)` and
`UniversalSoficGroup ω₂ (fun m ↦ m + 1)` have distinct continuous first-order theories (are not
`MetricGroupElemEquiv`). -/
@[expose] def HasNonElemEquivUltraproducts : Prop :=
  ∃ ω₁ ω₂ : Ultrafilter ℕ, ω₁.IsFree ∧ ω₂.IsFree ∧
    ¬ MetricGroupElemEquiv
      (UniversalSoficGroup ω₁ (fun m ↦ m + 1))
      (UniversalSoficGroup ω₂ (fun m ↦ m + 1))

/-- Definitional unfolding of `UniversalSoficGroup.HasNonElemEquivUltraproducts`. -/
theorem hasNonElemEquivUltraproducts_def :
    HasNonElemEquivUltraproducts =
      (∃ ω₁ ω₂ : Ultrafilter ℕ, ω₁.IsFree ∧ ω₂.IsFree ∧
        ¬ MetricGroupElemEquiv
          (UniversalSoficGroup ω₁ (fun m ↦ m + 1))
          (UniversalSoficGroup ω₂ (fun m ↦ m + 1))) := rfl

/-- Logical characterization of `UniversalSoficGroup.HasNonElemEquivUltraproducts`. -/
theorem hasNonElemEquivUltraproducts_iff :
    HasNonElemEquivUltraproducts ↔
      ∃ ω₁ ω₂ : Ultrafilter ℕ, ω₁.IsFree ∧ ω₂.IsFree ∧
        ¬ MetricGroupElemEquiv
          (UniversalSoficGroup ω₁ (fun m ↦ m + 1))
          (UniversalSoficGroup ω₂ (fun m ↦ m + 1)) := Iff.rfl

/-- Assuming `UniversalSoficGroup.HasNonElemEquivUltraproducts`, there exist a continuous
metric-group sentence `σ` and `δ > 0` whose finite symmetric group evaluations
`σ.eval (HammingPerm (Fin (m + 1)))` oscillate by more than `δ` in every tail `m, l ≥ N`. -/
theorem exists_sentence_oscillation_of_hasNonElemEquivUltraproducts
    (h : HasNonElemEquivUltraproducts) :
    ∃ (σ : MetricGroupSentence) (δ : ℝ), 0 < δ ∧
      ∀ N : ℕ, ∃ m ≥ N, ∃ l ≥ N,
        δ < |σ.eval (HammingPerm (Fin (m + 1))) - σ.eval (HammingPerm (Fin (l + 1)))| := by
  obtain ⟨ω₁, ω₂, hω₁, hω₂, hne⟩ := h
  have hσ_ex : ∃ σ : MetricGroupSentence,
      σ.eval (UniversalSoficGroup ω₁ (fun m ↦ m + 1)) ≠
        σ.eval (UniversalSoficGroup ω₂ (fun m ↦ m + 1)) := by
    by_contra hc; push Not at hc; exact hne hc
  obtain ⟨σ, hσ⟩ := hσ_ex
  let L₁ : ℝ := σ.eval (UniversalSoficGroup ω₁ (fun m ↦ m + 1))
  let L₂ : ℝ := σ.eval (UniversalSoficGroup ω₂ (fun m ↦ m + 1))
  have hgap : 0 < |L₁ - L₂| := abs_sub_pos.mpr hσ
  let δ : ℝ := |L₁ - L₂| / 2
  let ε : ℝ := |L₁ - L₂| / 4
  have hε : 0 < ε := by positivity
  have ht₁ :=
    (Metric.tendsto_nhds.mp (σ.tendsto_eval_universalSoficGroup ω₁ (fun m ↦ m + 1))) ε hε
  have ht₂ :=
    (Metric.tendsto_nhds.mp (σ.tendsto_eval_universalSoficGroup ω₂ (fun m ↦ m + 1))) ε hε
  refine ⟨σ, δ, half_pos hgap, fun N ↦ ?_⟩
  have hN₁ : ∀ᶠ m in (ω₁ : Filter ℕ), N ≤ m := hω₁.le_atTop (Filter.eventually_ge_atTop N)
  have hN₂ : ∀ᶠ l in (ω₂ : Filter ℕ), N ≤ l := hω₂.le_atTop (Filter.eventually_ge_atTop N)
  obtain ⟨m, hmN, hm⟩ := (hN₁.and ht₁).exists
  obtain ⟨l, hlN, hl⟩ := (hN₂.and ht₂).exists
  rw [Real.dist_eq] at hm hl
  change |σ.eval (HammingPerm (Fin (m + 1))) - L₁| < ε at hm
  change |σ.eval (HammingPerm (Fin (l + 1))) - L₂| < ε at hl
  have htri₁ := abs_sub_le L₁ (σ.eval (HammingPerm (Fin (m + 1)))) L₂
  have htri₂ :=
    abs_sub_le (σ.eval (HammingPerm (Fin (m + 1)))) (σ.eval (HammingPerm (Fin (l + 1)))) L₂
  rw [abs_sub_comm L₁ (σ.eval (HammingPerm (Fin (m + 1))))] at htri₁
  dsimp only [δ, ε] at *
  exact ⟨m, hmN, l, hlN, by linarith⟩

end UniversalSoficGroup
