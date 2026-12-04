/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Manifold.FourManifoldBounds
public import TauCeti.LinearAlgebra.BilinearForm.Characteristic

import PaperLib.Meta.Megatheorem

/-!
# Four-Manifold Irreducibility Obstructions and Hyperbolic–Diagonal Lattices

This module develops rational inertia and signature bounds under standard Lean axioms for
integral bilinear forms and closed oriented `4`-manifolds, derives Furuta's spin obstruction for
`b₂⁺ = 1 < b₂⁻`, formalizes orthogonal splittings along `(-1)`-classes and blowup-pair criteria,
and builds the negative-diagonal (`-I_k`) and hyperbolic–diagonal (`H^m ⊕ (-I_k)`) unimodular
lattice infrastructure.

## Main definitions

- `PaperLib.LinearMap.BilinForm.SplitsNegUnitSummand`: predicate expressing that an integral
  bilinear form represents `-1` on some vector.
- `PaperLib.LowDimTopology.FourManifold.negDiagForm`: the standard negative-diagonal integral
  bilinear form `-I_k` on `Fin k → ℤ`.
- `PaperLib.LowDimTopology.FourManifold.hyperbolicNegDiagForm`,
  `PaperLib.LowDimTopology.FourManifold.hypBaseX`,
  `PaperLib.LowDimTopology.FourManifold.hypBaseY`,
  `PaperLib.LowDimTopology.FourManifold.negDiagBaseQ`: the unimodular lattice `H^m ⊕ (-I_k)` on
  `(Fin m → ℤ × ℤ) × (Fin k → ℤ)` together with its standard hyperbolic and diagonal generators.

## Main results

- **Signature-inertia bounds** (`PaperLib.LinearMap.BilinForm`):
  `sigPosInt_add_sigNegInt_le_rankInt`, `signatureInt_abs_le_rankInt`,
  `sigPosInt_add_sigNegInt_eq_rankInt_of_nondegenerate`.
- **Orthogonal splittings, blowup pairs & characteristic inequalities**
  (`PaperLib.LinearMap.BilinForm`): `splitsNegUnitSummand_iff`,
  `IsometryEquiv.splitsNegUnitSummand_iff`, `orthogonal_splitting_of_apply_self_eq_neg_one`,
  `isCompl_span_orthogonal_of_apply_self_eq_neg_one`, `no_blowup_pair_of_diff_self_ne_neg_four`,
  `apply_self_reflection_neg_unit`, `diff_reflection_neg_unit_self`,
  `forall_diff_self_ne_neg_four_of_pair_neg`, `odd_apply_of_isCharacteristic_of_odd_self`,
  `mul_apply_self_le_two_mul_of_ortho_nonpos`.
- **4-manifold Betti bounds & Furuta spin obstruction** (`PaperLib.HomologicalOrientation`):
  `b2Pos_add_b2Neg_le_b2`, `abs_signature_le_b2`, `b2Pos_add_b2Neg_eq_b2`,
  `not_isEvenInt_of_b2Pos_eq_one_of_one_lt_b2Neg`.
- **Negative-diagonal forms `-I_k`** (`PaperLib.LowDimTopology.FourManifold`):
  `negDiagForm_apply`, `negDiagForm_isSymm`, `negDiagForm_isNegDefOnInt`,
  `negDiagForm_odd_of_isCharacteristic`, `negDiagForm_isCharacteristic_iff`,
  `negDiagForm_apply_self_le_neg_of_isCharacteristic`,
  `negDiagForm_apply_self_eq_neg_of_abs_eq_one`,
  `negDiagForm_scaled_apply_self_le_of_isCharacteristic`.
- **Hyperbolic–diagonal lattices `H^m ⊕ (-I_k)`** (`PaperLib.LowDimTopology.FourManifold`):
  basis pairings, `hyperbolicNegDiagForm_isSymm`, `hyperbolicNegDiagForm_bijective`,
  `hyperbolicNegDiagForm_baseChange_nondegenerate`, `hyperbolicNegDiagForm_sigPosInt`,
  `hyperbolicNegDiagForm_rankInt`, `hyperbolicNegDiagForm_sigNegInt`,
  `hyperbolicNegDiagForm_signatureInt`, `hyperbolicNegDiagForm_apply_self`,
  `hyperbolicNegDiagForm_odd_negDiagBaseQ_of_isCharacteristic`,
  `hyperbolicNegDiagForm_isCharacteristic_iff`, `hyperbolicNegDiagForm_isEvenInt_iff`,
  `hyperbolicNegDiagForm_splitsNegUnitSummand_iff`, `hyperbolicNegDiagForm_isNegDefOnInt_iff`,
  `hyperbolicNegDiagForm_apply_self_le_of_vanish_pairs`,
  `hyperbolicNegDiagForm_apply_self_le_zero_of_vanish_y`,
  `hyperbolicNegDiagForm_apply_self_le_of_isotropic_pair`,
  `hyperbolicNegDiagForm_apply_self_le_of_vanish_pairs_of_isCharacteristic`.

## Implementation notes

- Coordinates on `H^m ⊕ (-I_k)` are modeled directly on `(Fin m → ℤ × ℤ) × (Fin k → ℤ)` so that
  `Finset` summation, characteristic parity, and complement-vanishing bounds reduce to elementary
  coordinate arithmetic under standard Lean axioms.
- Only `PaperLib.HomologicalOrientation.not_isEvenInt_of_b2Pos_eq_one_of_one_lt_b2Neg` depends on
  `PaperLib.Topology.Manifold.furuta_ten_eighths_bound` (tagged `@[megatheorem_corollary]`); all
  other declarations are proved under standard Lean axioms.

## References

- M. Furuta, *Monopole equation and the 11/8-conjecture*, Math. Res. Lett. **8** (2001), no. 3,
  279–291. DOI: `10.4310/mrl.2001.v8.n3.a5`.
- S. K. Donaldson, *The orientation of Yang–Mills moduli spaces and 4-manifold topology*,
  J. Differential Geom. **26** (1987), no. 3, 397–428. DOI: `10.4310/jdg/1214441485`.
- R. E. Gompf and A. I. Stipsicz, *4-Manifolds and Kirby Calculus*, Graduate Studies in
  Mathematics **20**, American Mathematical Society, Providence, RI, 1999.
  ISBN: `0-8218-0994-6`, DOI: `10.1090/gsm/020`.
- A. Scorpan, *The Wild World of 4-Manifolds*, American Mathematical Society, Providence, RI, 2005.
-/

public section

open Module
open scoped Manifold ContDiff TensorProduct

namespace PaperLib

/-! ## Signature-Inertia Bounds for Integral Bilinear Forms -/

namespace LinearMap.BilinForm

open _root_.LinearMap (BilinForm)
open _root_.LinearMap.BilinForm

section InertiaBounds

variable {A : Type*} [AddCommGroup A] [Module ℤ A]

/-- The sum of the positive and negative inertia indices of an integral form is at most its rank. -/
theorem sigPosInt_add_sigNegInt_le_rankInt (B : BilinForm ℤ A) :
    sigPosInt B + sigNegInt B ≤ rankInt B := by
  rw [sigPosInt_def, sigNegInt_def, rankInt_def]
  by_cases hfin : Module.Finite ℚ (ℚ ⊗[ℤ] A)
  · have hsum := _root_.QuadraticForm.sigPos_add_sigNeg_add_radical
      (Q := (B.baseChange ℚ).toQuadraticMap); omega
  · rw [QuadraticForm.sigPos_eq_zero_of_not_finite _ hfin,
      QuadraticForm.sigNeg_eq_zero_of_not_finite _ hfin, Module.finrank_of_not_finite hfin]

/-- The absolute value of the integer signature of an integral form is at most its rank. -/
theorem signatureInt_abs_le_rankInt (B : BilinForm ℤ A) :
    |signatureInt B| ≤ (rankInt B : ℤ) := by
  have hle := sigPosInt_add_sigNegInt_le_rankInt B
  rw [signatureInt_def, abs_le]; constructor <;> omega

/-- For a symmetric integral bilinear form whose rational base change is nondegenerate, the
positive and negative indices of inertia sum to the rational rank. -/
theorem sigPosInt_add_sigNegInt_eq_rankInt_of_nondegenerate (B : BilinForm ℤ A)
    (hSymm : B.IsSymm) (hnd : (B.baseChange ℚ).Nondegenerate) :
    sigPosInt B + sigNegInt B = rankInt B := by
  have hflip : _root_.LinearMap.flip (B.baseChange ℚ) = B.baseChange ℚ := by
    refine _root_.LinearMap.ext fun x ↦ _root_.LinearMap.ext fun y ↦ ?_
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [map_add, _root_.LinearMap.add_apply, _root_.LinearMap.flip_apply] at hx₁ hx₂ ⊢
      rw [hx₁, hx₂]
    | tmul q₁ a₁ =>
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
      | tmul q₂ a₂ =>
        simp only [_root_.LinearMap.flip_apply, baseChange_tmul]
        rw [hSymm.eq a₂ a₁, mul_comm q₁ q₂]
  rw [sigPosInt_def, sigNegInt_def, rankInt_def]
  exact QuadraticForm.sigPos_add_sigNeg_of_nondegenerate (B.baseChange ℚ).toQuadraticMap
    (Nondegenerate.toQuadraticMap hnd hflip)

end InertiaBounds

/-! ## Orthogonal Splittings, Blowup Pairs, and Characteristic Elements -/

section NegUnitAndCharacteristic

variable {A : Type*} [AddCommGroup A] [Module ℤ A]

private lemma bilin_zsmul_left (B : BilinForm ℤ A) (c : ℤ) (x y : A) :
    B (c • x) y = c * B x y := by simp

private lemma bilin_zsmul_right (B : BilinForm ℤ A) (c : ℤ) (x y : A) :
    B x (c • y) = c * B x y := by simp

/-- An integral bilinear form splits off a `(-1)`-summand if it represents `-1` on some class. -/
def SplitsNegUnitSummand (B : BilinForm ℤ A) : Prop := ∃ e : A, B e e = -1

/-- Definitional characterization of `SplitsNegUnitSummand`. -/
@[grind =]
theorem splitsNegUnitSummand_iff (B : BilinForm ℤ A) :
    SplitsNegUnitSummand B ↔ ∃ e : A, B e e = -1 := Iff.rfl

/-- Splitting off a `(-1)`-summand is invariant under bilinear-form isometry. -/
theorem IsometryEquiv.splitsNegUnitSummand_iff
    {A₁ A₂ : Type*} [AddCommGroup A₁] [Module ℤ A₁] [AddCommGroup A₂] [Module ℤ A₂]
    {B₁ : BilinForm ℤ A₁} {B₂ : BilinForm ℤ A₂} (e : B₁.IsometryEquiv B₂) :
    SplitsNegUnitSummand B₁ ↔ SplitsNegUnitSummand B₂ :=
  ⟨fun ⟨v, hv⟩ ↦ ⟨e v, by simpa [e.map_app v v] using hv⟩,
    fun ⟨w, hw⟩ ↦ ⟨e.symm w, by simpa [e.map_app (e.symm w) (e.symm w)] using hw⟩⟩

/-- Every class `e` with `B e e = -1` for a symmetric form `B` splits every vector `x`
orthogonally as `x = k • e + y` with `B e y = 0` and `B x x = -k^2 + B y y`. -/
theorem orthogonal_splitting_of_apply_self_eq_neg_one {B : BilinForm ℤ A}
    (hB : B.IsSymm) {e : A} (he : B e e = -1) (x : A) :
    ∃ (k : ℤ) (y : A), x = k • e + y ∧ B e y = 0 ∧ B x x = -k ^ 2 + B y y := by
  let k : ℤ := -B e x; let y : A := x - k • e
  have hey : B e y = 0 := by simp only [y, k, map_sub, bilin_zsmul_right, he]; ring
  have hye : B y e = 0 := by rw [hB.eq]; exact hey
  refine ⟨k, y, by simp [y], hey, ?_⟩
  conv_lhs => rw [show x = k • e + y by simp [y]]
  simp only [map_add, _root_.LinearMap.add_apply, bilin_zsmul_left, bilin_zsmul_right,
    he, hey, hye]
  ring

/-- For a symmetric integral bilinear form `B` and `e` with `B e e = -1`, `ℤ ∙ e` and its
`B`-orthogonal complement are complementary submodules of `A`. -/
theorem isCompl_span_orthogonal_of_apply_self_eq_neg_one {B : BilinForm ℤ A}
    (hB : B.IsSymm) {e : A} (he : B e e = -1) :
    IsCompl (Submodule.span ℤ {e}) (B.orthogonal (Submodule.span ℤ {e})) := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro z ⟨hz1, hz2⟩; obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hz1
    have h0 := (B.mem_orthogonal_iff.mp hz2) e (Submodule.subset_span rfl)
    simp only [map_smul, smul_eq_mul, he] at h0
    have hk : k = 0 := by omega
    have h0e := add_smul (0 : ℤ) 0 e; rw [add_zero, left_eq_add] at h0e; rwa [hk]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro x; obtain ⟨k, y, hxy, hey, _⟩ := orthogonal_splitting_of_apply_self_eq_neg_one hB he x
    rw [hxy, ← int_smul_eq_zsmul ‹Module ℤ A› k e]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ k (Submodule.subset_span rfl)) ?_
    intro z hz; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    simp only [map_smul, _root_.LinearMap.smul_apply, smul_eq_mul, hey, mul_zero]

/-- If no difference `K₁ - K₂` in `S` has self-pairing `-4`, then `S` contains no blowup pair
`K + e, K - e` with `B e e = -1`. -/
theorem no_blowup_pair_of_diff_self_ne_neg_four (B : BilinForm ℤ A) (S : Set A)
    (hS : ∀ K₁ ∈ S, ∀ K₂ ∈ S, B (K₁ - K₂) (K₁ - K₂) ≠ -4) (K e : A)
    (he : B e e = -1) :
    ¬ (K + e ∈ S ∧ K - e ∈ S) := by
  rintro ⟨h1, h2⟩; apply hS (K + e) h1 (K - e) h2
  have hdiff : (K + e) - (K - e) = (2 : ℤ) • e := by rw [two_zsmul]; abel
  rw [hdiff, bilin_zsmul_left, bilin_zsmul_right, he]; norm_num

/-- Reflection `K ↦ K + (2 * B K e) • e` across a `(-1)`-class `e` preserves `B K K`. -/
theorem apply_self_reflection_neg_unit {B : BilinForm ℤ A} (hB : B.IsSymm)
    {e : A} (he : B e e = -1) (K : A) :
    B (K + (2 * B K e) • e) (K + (2 * B K e) • e) = B K K := by
  have heK : B e K = B K e := hB.eq e K
  simp only [map_add, _root_.LinearMap.add_apply, bilin_zsmul_left, bilin_zsmul_right,
    he, heK]
  ring

/-- If `|B K e| = 1` and `B e e = -1`, then `(K + (2 * B K e) • e) - K` has square `-4`. -/
theorem diff_reflection_neg_unit_self (B : BilinForm ℤ A) {e : A} (he : B e e = -1)
    (K : A) (hKe : |B K e| = 1) :
    B ((K + (2 * B K e) • e) - K) ((K + (2 * B K e) • e) - K) = -4 := by
  rw [add_sub_cancel_left, bilin_zsmul_left, bilin_zsmul_right, he]
  rcases abs_eq (zero_le_one' ℤ) |>.mp hKe with h1 | h1 <;> rw [h1] <;> norm_num

/-- If `S ⊆ {K₀, -K₀}` and `B K₀ K₀ ≠ -1`, then no difference in `S` has square `-4`. -/
theorem forall_diff_self_ne_neg_four_of_pair_neg (B : BilinForm ℤ A) (S : Set A)
    (K₀ : A) (hS : ∀ K ∈ S, K = K₀ ∨ K = -K₀) (hK₀ : B K₀ K₀ ≠ -1) :
    ∀ K₁ ∈ S, ∀ K₂ ∈ S, B (K₁ - K₂) (K₁ - K₂) ≠ -4 := by
  intro K₁ h1 K₂ h2
  rcases hS K₁ h1 with hK1 | hK1 <;> rcases hS K₂ h2 with hK2 | hK2 <;> rw [hK1, hK2]
  · simp
  · have h2K : K₀ - -K₀ = (2 : ℤ) • K₀ := by rw [two_zsmul]; abel
    rw [h2K, bilin_zsmul_left, bilin_zsmul_right]; intro h; apply hK₀; omega
  · have h2K : -K₀ - K₀ = (-2 : ℤ) • K₀ := by rw [neg_zsmul, two_zsmul]; abel
    rw [h2K, bilin_zsmul_left, bilin_zsmul_right]; intro h; apply hK₀; omega
  · simp

/-- A characteristic vector pairs oddly with every vector of odd self-pairing. -/
theorem odd_apply_of_isCharacteristic_of_odd_self {B : BilinForm ℤ A} {K v : A}
    (hK : B.IsCharacteristic K) (hv : Odd (B v v)) : Odd (B K v) := by
  obtain ⟨m, hm⟩ := isCharacteristic_iff.mp hK v
  obtain ⟨r, hr⟩ := hv; exact ⟨r + m, by omega⟩

/-- General isotropic-pair square upper bound for symmetric integral bilinear forms. -/
theorem mul_apply_self_le_two_mul_of_ortho_nonpos {B : BilinForm ℤ A} (hB : B.IsSymm)
    {x y K : A} (hx : B x x = 0) (hy : B y y = 0) (hd : 0 < B x y)
    (hw : B (B x y • K - B K y • x - B K x • y)
      (B x y • K - B K y • x - B K x • y) ≤ 0) :
    B x y * B K K ≤ 2 * B K x * B K y := by
  have hyx := hB.eq y x; have hxK := hB.eq x K; have hyK := hB.eq y K
  have hid : B (B x y • K - B K y • x - B K x • y) (B x y • K - B K y • x - B K x • y) =
      B x y * (B x y * B K K - 2 * B K x * B K y) := by
    simp only [map_sub, _root_.LinearMap.sub_apply, bilin_zsmul_left, bilin_zsmul_right,
      hx, hy, hyx, hxK, hyK]
    ring
  rw [hid] at hw; have hle : B x y * B K K - 2 * B K x * B K y ≤ 0 := by nlinarith
  linarith

end NegUnitAndCharacteristic

end LinearMap.BilinForm

/-! ## Homological Orientation Betti Bounds and Furuta Spin Obstruction -/

namespace HomologicalOrientation

open TauCeti
open scoped Manifold

section FourManifoldBettiBounds

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- For every closed oriented `4`-manifold `(M, o)`, `b2Pos o + b2Neg o ≤ b2 o`. -/
theorem b2Pos_add_b2Neg_le_b2
    (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4) :
    b2Pos o + b2Neg o ≤ b2 o := by
  rw [b2Pos_def, b2Neg_def, b2_def]
  exact PaperLib.LinearMap.BilinForm.sigPosInt_add_sigNegInt_le_rankInt (intersectionForm o)

/-- For every closed oriented `4`-manifold `(M, o)`, `|signature o| ≤ b2 o`. -/
theorem abs_signature_le_b2
    (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4) :
    |signature o| ≤ (b2 o : ℤ) := by
  rw [signature_def, b2_def]
  exact PaperLib.LinearMap.BilinForm.signatureInt_abs_le_rankInt (intersectionForm o)

/-- When the rational intersection form is nondegenerate, `b2Pos o + b2Neg o = b2 o`. -/
theorem b2Pos_add_b2Neg_eq_b2
    (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4)
    (hnd : ((intersectionForm o).baseChange ℚ).Nondegenerate) :
    b2Pos o + b2Neg o = b2 o := by
  rw [b2Pos_def, b2Neg_def, b2_def]
  exact PaperLib.LinearMap.BilinForm.sigPosInt_add_sigNegInt_eq_rankInt_of_nondegenerate
    (intersectionForm o) (intersectionForm_isSymm o) hnd

/-- **Furuta's spin obstruction for `b₂⁺ = 1 < b₂⁻`.**
No closed simply connected oriented smooth `4`-manifold `(M, o)` with `b2 o = b2Pos o + b2Neg o`,
`b2Pos o = 1`, and `1 < b2Neg o` can have an even intersection form. -/
@[megatheorem_corollary]
theorem not_isEvenInt_of_b2Pos_eq_one_of_one_lt_b2Neg
    [SimplyConnectedSpace M] [IsManifold (𝓡 4) ∞ M]
    (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4)
    (hb2 : b2 o = b2Pos o + b2Neg o)
    (hpos : b2Pos o = 1)
    (hneg : 1 < b2Neg o) :
    ¬ PaperLib.LinearMap.BilinForm.IsEvenInt (intersectionForm o) := by
  intro heven
  have hfur := PaperLib.Topology.Manifold.furuta_ten_eighths_bound o heven
    (by omega) (by omega)
  have hsig := signature_eq_b2Pos_sub_b2Neg o
  rw [hpos] at hsig hb2
  have habs : |signature o| = (b2Neg o : ℤ) - 1 := by
    rw [hsig, abs_of_nonpos (by omega)]; ring
  rw [habs, hb2] at hfur; omega

end FourManifoldBettiBounds

end HomologicalOrientation

/-! ## Standard Negative-Diagonal Forms `-I_k` -/

namespace LowDimTopology.FourManifold

section NegDiagForm

/-- The standard negative diagonal integral bilinear form `-I_k` on `Fin k → ℤ`. -/
def negDiagForm (k : ℕ) : _root_.LinearMap.BilinForm ℤ (Fin k → ℤ) :=
  _root_.LinearMap.mk₂ ℤ (fun u v ↦ -∑ j : Fin k, u j * v j)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, neg_add])
    (fun _ _ _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_neg])
    (fun _ _ _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, neg_add])
    (fun _ _ _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum, mul_neg])

/-- Coordinate formula for `negDiagForm k`. -/
@[simp, grind =] theorem negDiagForm_apply (k : ℕ) (u v : Fin k → ℤ) :
    negDiagForm k u v = -∑ j : Fin k, u j * v j := (rfl)

/-- The standard negative diagonal form `-I_k` is symmetric. -/
theorem negDiagForm_isSymm (k : ℕ) : (negDiagForm k).IsSymm :=
  ⟨fun _ _ ↦ by simp [mul_comm]⟩

/-- The standard negative diagonal form `-I_k` is negative definite on `Fin k → ℤ`. -/
theorem negDiagForm_isNegDefOnInt (k : ℕ) :
    PaperLib.LinearMap.BilinForm.IsNegDefOnInt (negDiagForm k) := by
  rw [PaperLib.LinearMap.BilinForm.isNegDefOnInt_iff]
  intro u hu
  rw [negDiagForm_apply, neg_lt_zero]
  obtain ⟨j, hj⟩ : ∃ j : Fin k, u j ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  have hterm : 0 < u j * u j := mul_self_pos.mpr hj
  have hle : u j * u j ≤ ∑ i : Fin k, u i * u i :=
    Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (u i)) (Finset.mem_univ j)
  linarith

/-- Every coordinate of a characteristic vector for `-I_k` is odd. -/
theorem negDiagForm_odd_of_isCharacteristic {k : ℕ} {K : Fin k → ℤ}
    (hK : (negDiagForm k).IsCharacteristic K) (j : Fin k) : Odd (K j) := by
  let e : Fin k → ℤ := Pi.single j 1
  have h := PaperLib.LinearMap.BilinForm.odd_apply_of_isCharacteristic_of_odd_self hK (v := e)
  simp only [negDiagForm_apply] at h
  have hsum : ∀ x : Fin k → ℤ, ∑ i : Fin k, x i * e i = x j := fun x ↦
    (Finset.sum_eq_single j (fun i _ hi ↦ by simp [e, hi])
      (fun hm ↦ absurd (Finset.mem_univ j) hm)).trans (by simp [e])
  rw [hsum K, hsum e] at h
  obtain ⟨r, hr⟩ := h ⟨-1, by simp [e]⟩; exact ⟨-r - 1, by omega⟩

/-- Characterization of characteristic vectors for `-I_k`: `K` is characteristic if and only if
every coordinate `K j` is odd. -/
theorem negDiagForm_isCharacteristic_iff {k : ℕ} {K : Fin k → ℤ} :
    (negDiagForm k).IsCharacteristic K ↔ ∀ j : Fin k, Odd (K j) := by
  refine ⟨negDiagForm_odd_of_isCharacteristic, fun hK ↦ ?_⟩
  rw [_root_.LinearMap.BilinForm.isCharacteristic_iff]
  intro v
  rw [negDiagForm_apply, negDiagForm_apply, neg_sub_neg, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ ↦ ?_
  obtain ⟨r, hr⟩ := hK j
  obtain ⟨a, ha⟩ := (Int.even_mul_succ_self (v j)).two_dvd
  refine ⟨a - (r + 1) * v j, ?_⟩
  rw [hr]
  linear_combination ha

/-- For `-I_k`, every characteristic vector `K` satisfies `(-I_k)(K, K) ≤ -k`. -/
theorem negDiagForm_apply_self_le_neg_of_isCharacteristic {k : ℕ} {K : Fin k → ℤ}
    (hK : (negDiagForm k).IsCharacteristic K) : negDiagForm k K K ≤ -(k : ℤ) := by
  rw [negDiagForm_apply]
  have hge : (k : ℤ) ≤ ∑ j : Fin k, K j * K j := by
    calc (k : ℤ) = ∑ _j : Fin k, (1 : ℤ) := by simp
      _ ≤ ∑ j : Fin k, K j * K j := Finset.sum_le_sum fun j _ ↦ by
        obtain ⟨r, hr⟩ := negDiagForm_odd_of_isCharacteristic hK j
        have hsq : K j * K j = 4 * r * (r + 1) + 1 := by rw [hr]; ring
        have hrr : 0 ≤ r * (r + 1) := by
          rcases le_or_gt 0 r with hr0 | hr0
          · exact mul_nonneg hr0 (by omega)
          · exact mul_nonneg_of_nonpos_of_nonpos hr0.le (by omega)
        linarith
  omega

/-- For `-I_k`, any vector `K` with `|K j| = 1` for every `j` satisfies `(-I_k)(K, K) = -k`. -/
theorem negDiagForm_apply_self_eq_neg_of_abs_eq_one {k : ℕ} {K : Fin k → ℤ}
    (hK : ∀ j : Fin k, |K j| = 1) : negDiagForm k K K = -(k : ℤ) := by
  rw [negDiagForm_apply]
  have hsum : ∑ j : Fin k, K j * K j = (k : ℤ) := by
    calc ∑ j : Fin k, K j * K j
        = ∑ _j : Fin k, (1 : ℤ) := Finset.sum_congr rfl fun j _ ↦ by
          rcases abs_eq (zero_le_one' ℤ) |>.mp (hK j) with h | h <;> rw [h] <;> norm_num
      _ = (k : ℤ) := by simp
  rw [hsum]

/-- If `f` scales `-I_k` by `d ≥ 0` into an integral bilinear form `B`, then every characteristic
class `K` of `-I_k` satisfies `B (f K) (f K) ≤ -(d * k)`. -/
theorem negDiagForm_scaled_apply_self_le_of_isCharacteristic {A : Type*} [AddCommGroup A]
    [Module ℤ A] {k : ℕ} {d : ℤ} (hd : 0 ≤ d) (B : _root_.LinearMap.BilinForm ℤ A)
    (f : (Fin k → ℤ) →ₗ[ℤ] A) (hf : ∀ u v, B (f u) (f v) = d * negDiagForm k u v)
    {K : Fin k → ℤ} (hK : (negDiagForm k).IsCharacteristic K) :
    B (f K) (f K) ≤ -(d * (k : ℤ)) := by
  rw [hf K K]
  have hle := negDiagForm_apply_self_le_neg_of_isCharacteristic hK
  nlinarith

end NegDiagForm

/-! ## Hyperbolic + Negative-Diagonal Lattice `H^m ⊕ (-I_k)` -/

section HyperbolicNegDiagForm

/-- The unimodular integral bilinear form `H^m ⊕ (-I_k)` on
`(Fin m → ℤ × ℤ) × (Fin k → ℤ)`. -/
def hyperbolicNegDiagForm (m k : ℕ) :
    _root_.LinearMap.BilinForm ℤ ((Fin m → ℤ × ℤ) × (Fin k → ℤ)) :=
  _root_.LinearMap.mk₂ ℤ
    (fun u v ↦ (∑ i : Fin m, ((u.1 i).1 * (v.1 i).2 + (u.1 i).2 * (v.1 i).1)) -
      ∑ j : Fin k, u.2 j * v.2 j)
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_sub]
      congr 1 <;> rw [Finset.mul_sum] <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_sub]
      congr 1 <;> rw [Finset.mul_sum] <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Coordinate formula for `hyperbolicNegDiagForm m k`. -/
@[grind =] theorem hyperbolicNegDiagForm_apply (m k : ℕ)
    (u v : (Fin m → ℤ × ℤ) × (Fin k → ℤ)) :
    hyperbolicNegDiagForm m k u v =
      (∑ i : Fin m, ((u.1 i).1 * (v.1 i).2 + (u.1 i).2 * (v.1 i).1)) -
        ∑ j : Fin k, u.2 j * v.2 j := (rfl)

/-- Generator `xᵢ` of the `i`-th hyperbolic summand of `hyperbolicNegDiagForm m k`. -/
def hypBaseX (m k : ℕ) (i : Fin m) : (Fin m → ℤ × ℤ) × (Fin k → ℤ) :=
  (Pi.single i (1, 0), 0)

/-- Definitional unfolding of `hypBaseX m k i`. -/
theorem hypBaseX_def (m k : ℕ) (i : Fin m) :
    hypBaseX m k i = (Pi.single i (1, 0), 0) := (rfl)

/-- Generator `yᵢ` of the `i`-th hyperbolic summand of `hyperbolicNegDiagForm m k`. -/
def hypBaseY (m k : ℕ) (i : Fin m) : (Fin m → ℤ × ℤ) × (Fin k → ℤ) :=
  (Pi.single i (0, 1), 0)

/-- Definitional unfolding of `hypBaseY m k i`. -/
theorem hypBaseY_def (m k : ℕ) (i : Fin m) :
    hypBaseY m k i = (Pi.single i (0, 1), 0) := (rfl)

/-- Generator `vⱼ` of the `j`-th `(-1)`-summand of `hyperbolicNegDiagForm m k`. -/
def negDiagBaseQ (m k : ℕ) (j : Fin k) : (Fin m → ℤ × ℤ) × (Fin k → ℤ) :=
  (0, Pi.single j 1)

/-- Definitional unfolding of `negDiagBaseQ m k j`. -/
theorem negDiagBaseQ_def (m k : ℕ) (j : Fin k) :
    negDiagBaseQ m k j = (0, Pi.single j 1) := (rfl)

/-- Pairing any vector on the left with `hypBaseX m k i`. -/
theorem hyperbolicNegDiagForm_left_hypBaseX (m k : ℕ)
    (u : (Fin m → ℤ × ℤ) × (Fin k → ℤ)) (i : Fin m) :
    hyperbolicNegDiagForm m k u (hypBaseX m k i) = (u.1 i).2 := by
  rw [hyperbolicNegDiagForm_apply, Finset.sum_eq_single i (fun _ _ hi ↦ by simp [hypBaseX_def, hi])
    (fun hm ↦ absurd (Finset.mem_univ i) hm)]
  simp [hypBaseX_def]

/-- Pairing any vector on the left with `hypBaseY m k i`. -/
theorem hyperbolicNegDiagForm_left_hypBaseY (m k : ℕ)
    (u : (Fin m → ℤ × ℤ) × (Fin k → ℤ)) (i : Fin m) :
    hyperbolicNegDiagForm m k u (hypBaseY m k i) = (u.1 i).1 := by
  rw [hyperbolicNegDiagForm_apply, Finset.sum_eq_single i (fun _ _ hi ↦ by simp [hypBaseY_def, hi])
    (fun hm ↦ absurd (Finset.mem_univ i) hm)]
  simp [hypBaseY_def]

/-- Pairing any vector on the left with `negDiagBaseQ m k j`. -/
theorem hyperbolicNegDiagForm_left_negDiagBaseQ (m k : ℕ)
    (u : (Fin m → ℤ × ℤ) × (Fin k → ℤ)) (j : Fin k) :
    hyperbolicNegDiagForm m k u (negDiagBaseQ m k j) = -u.2 j := by
  rw [hyperbolicNegDiagForm_apply, Finset.sum_eq_zero (fun _ _ ↦ by simp [negDiagBaseQ_def]),
    Finset.sum_eq_single j (fun _ _ hj ↦ by simp [negDiagBaseQ_def, hj])
      (fun hm ↦ absurd (Finset.mem_univ j) hm)]
  simp [negDiagBaseQ_def]

@[simp] theorem hyperbolicNegDiagForm_hypBaseX_hypBaseX (m k : ℕ) (i i' : Fin m) :
    hyperbolicNegDiagForm m k (hypBaseX m k i) (hypBaseX m k i') = 0 := by
  rw [hyperbolicNegDiagForm_left_hypBaseX]; by_cases h : i' = i <;> simp [hypBaseX_def, h]

@[simp] theorem hyperbolicNegDiagForm_hypBaseY_hypBaseY (m k : ℕ) (i i' : Fin m) :
    hyperbolicNegDiagForm m k (hypBaseY m k i) (hypBaseY m k i') = 0 := by
  rw [hyperbolicNegDiagForm_left_hypBaseY]; by_cases h : i' = i <;> simp [hypBaseY_def, h]

@[simp] theorem hyperbolicNegDiagForm_hypBaseX_hypBaseY (m k : ℕ) (i i' : Fin m) :
    hyperbolicNegDiagForm m k (hypBaseX m k i) (hypBaseY m k i') = if i = i' then 1 else 0 := by
  rw [hyperbolicNegDiagForm_left_hypBaseY]
  by_cases h : i = i' <;> simp [hypBaseX_def, h, eq_comm]

@[simp] theorem hyperbolicNegDiagForm_hypBaseY_hypBaseX (m k : ℕ) (i i' : Fin m) :
    hyperbolicNegDiagForm m k (hypBaseY m k i) (hypBaseX m k i') = if i = i' then 1 else 0 := by
  rw [hyperbolicNegDiagForm_left_hypBaseX]
  by_cases h : i = i' <;> simp [hypBaseY_def, h, eq_comm]

@[simp] theorem hyperbolicNegDiagForm_hypBaseX_negDiagBaseQ (m k : ℕ) (i : Fin m) (j : Fin k) :
    hyperbolicNegDiagForm m k (hypBaseX m k i) (negDiagBaseQ m k j) = 0 := by
  rw [hyperbolicNegDiagForm_left_negDiagBaseQ]; simp [hypBaseX_def]

@[simp] theorem hyperbolicNegDiagForm_hypBaseY_negDiagBaseQ (m k : ℕ) (i : Fin m) (j : Fin k) :
    hyperbolicNegDiagForm m k (hypBaseY m k i) (negDiagBaseQ m k j) = 0 := by
  rw [hyperbolicNegDiagForm_left_negDiagBaseQ]; simp [hypBaseY_def]

@[simp] theorem hyperbolicNegDiagForm_negDiagBaseQ_hypBaseX (m k : ℕ) (j : Fin k) (i : Fin m) :
    hyperbolicNegDiagForm m k (negDiagBaseQ m k j) (hypBaseX m k i) = 0 := by
  rw [hyperbolicNegDiagForm_left_hypBaseX]; simp [negDiagBaseQ_def]

@[simp] theorem hyperbolicNegDiagForm_negDiagBaseQ_hypBaseY (m k : ℕ) (j : Fin k) (i : Fin m) :
    hyperbolicNegDiagForm m k (negDiagBaseQ m k j) (hypBaseY m k i) = 0 := by
  rw [hyperbolicNegDiagForm_left_hypBaseY]; simp [negDiagBaseQ_def]

@[simp] theorem hyperbolicNegDiagForm_negDiagBaseQ_negDiagBaseQ (m k : ℕ) (j j' : Fin k) :
    hyperbolicNegDiagForm m k (negDiagBaseQ m k j) (negDiagBaseQ m k j') =
      if j = j' then -1 else 0 := by
  rw [hyperbolicNegDiagForm_left_negDiagBaseQ]
  by_cases h : j = j' <;> simp [negDiagBaseQ_def, h, eq_comm]

/-- `hyperbolicNegDiagForm m k` is symmetric. -/
theorem hyperbolicNegDiagForm_isSymm (m k : ℕ) : (hyperbolicNegDiagForm m k).IsSymm :=
  ⟨fun _ _ ↦ by simp only [hyperbolicNegDiagForm_apply]; congr 1 <;>
    refine Finset.sum_congr rfl fun _ _ ↦ by ring⟩

private theorem hyperbolicNegDiagForm_coord_repr (m k : ℕ)
    (w : (Fin m → ℤ × ℤ) × (Fin k → ℤ)) :
    w = (∑ i : Fin m, (w.1 i).1 • hypBaseX m k i +
        ∑ i : Fin m, (w.1 i).2 • hypBaseY m k i) +
      ∑ j : Fin k, w.2 j • negDiagBaseQ m k j := by
  ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, hypBaseX_def, hypBaseY_def,
    negDiagBaseQ_def, Pi.single_apply]

/-- `hyperbolicNegDiagForm m k` is unimodular. -/
theorem hyperbolicNegDiagForm_bijective (m k : ℕ) :
    Function.Bijective (hyperbolicNegDiagForm m k) := by
  refine ⟨fun u v huv ↦ ?_, fun f ↦ ?_⟩
  · ext i
    · simpa only [hyperbolicNegDiagForm_left_hypBaseY] using
        _root_.LinearMap.congr_fun huv (hypBaseY m k i)
    · simpa only [hyperbolicNegDiagForm_left_hypBaseX] using
        _root_.LinearMap.congr_fun huv (hypBaseX m k i)
    · have h := _root_.LinearMap.congr_fun huv (negDiagBaseQ m k i)
      simp only [hyperbolicNegDiagForm_left_negDiagBaseQ] at h; omega
  · refine ⟨(fun i ↦ (f (hypBaseY m k i), f (hypBaseX m k i)),
        fun j ↦ -f (negDiagBaseQ m k j)), _root_.LinearMap.ext fun w ↦ ?_⟩
    have hR : f w = ∑ i : Fin m, (w.1 i).1 * f (hypBaseX m k i) +
        ∑ i : Fin m, (w.1 i).2 * f (hypBaseY m k i) +
        ∑ j : Fin k, w.2 j * f (negDiagBaseQ m k j) := by
      conv_lhs => rw [hyperbolicNegDiagForm_coord_repr m k w]
      simp only [map_add, map_sum, map_smul, smul_eq_mul]
    rw [hyperbolicNegDiagForm_apply, hR]
    simp only [neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add, Finset.sum_add_distrib]
    simp_rw [mul_comm (f _)]; abel

private noncomputable def hyperbolicNegDiagRatEquiv (m k : ℕ) :
    (ℚ ⊗[ℤ] ((Fin m → ℤ × ℤ) × (Fin k → ℤ))) ≃ₗ[ℚ]
      (Fin m → ℚ) × (Fin m → ℚ) × (Fin k → ℚ) :=
  let fwdBil : ℚ →ₗ[ℚ] ((Fin m → ℤ × ℤ) × (Fin k → ℤ)) →ₗ[ℤ]
      (Fin m → ℚ) × (Fin m → ℚ) × (Fin k → ℚ) :=
    { toFun := fun q ↦
        { toFun := fun u ↦
            (fun i ↦ q * (((u.1 i).1 : ℚ) + ((u.1 i).2 : ℚ)) / 2,
             fun i ↦ q * (((u.1 i).1 : ℚ) - ((u.1 i).2 : ℚ)) / 2, fun j ↦ q * (u.2 j : ℚ))
          map_add' := fun _ _ ↦ by
            ext _ <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add] <;> ring
          map_smul' := fun _ _ ↦ by
            ext _ <;>
            · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
              simp only [smul_eq_mul, zsmul_eq_mul, Int.cast_mul]; ring }
      map_add' := fun _ _ ↦ by ext _ _ <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext _ _ <;> simp <;> ring }
  let fwd := TensorProduct.AlgebraTensorModule.lift fwdBil
  let inv : ((Fin m → ℚ) × (Fin m → ℚ) × (Fin k → ℚ)) →ₗ[ℚ]
      ℚ ⊗[ℤ] ((Fin m → ℤ × ℤ) × (Fin k → ℤ)) :=
    { toFun := fun p ↦
        (∑ i : Fin m, (p.1 i + p.2.1 i) ⊗ₜ[ℤ] hypBaseX m k i +
          ∑ i : Fin m, (p.1 i - p.2.1 i) ⊗ₜ[ℤ] hypBaseY m k i) +
        ∑ j : Fin k, p.2.2 j ⊗ₜ[ℤ] negDiagBaseQ m k j
      map_add' := fun _ _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
        simp_rw [add_sub_add_comm, add_assoc, TensorProduct.add_tmul, Finset.sum_add_distrib]; abel
      map_smul' := fun _ _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [smul_add, Finset.smul_sum, TensorProduct.smul_tmul',
          smul_eq_mul, mul_add, mul_sub] }
  { toFun := fwd, invFun := inv, map_add' := fwd.map_add, map_smul' := fwd.map_smul
    left_inv := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂]
      | tmul q u =>
        have h1 : ∀ i, q * (((u.1 i).1 : ℚ) + ((u.1 i).2 : ℚ)) / 2 +
            q * (((u.1 i).1 : ℚ) - ((u.1 i).2 : ℚ)) / 2 = (u.1 i).1 • q :=
          fun i ↦ by rw [zsmul_eq_mul]; ring
        have h2 : ∀ i, q * (((u.1 i).1 : ℚ) + ((u.1 i).2 : ℚ)) / 2 -
            q * (((u.1 i).1 : ℚ) - ((u.1 i).2 : ℚ)) / 2 = (u.1 i).2 • q :=
          fun i ↦ by rw [zsmul_eq_mul]; ring
        have h3 : ∀ j, q * (u.2 j : ℚ) = u.2 j • q := fun j ↦ by rw [zsmul_eq_mul]; ring
        change inv (fwd (q ⊗ₜ[ℤ] u)) = q ⊗ₜ[ℤ] u
        dsimp only [fwd, inv]; rw [TensorProduct.AlgebraTensorModule.lift_tmul]
        simp only [fwdBil, _root_.LinearMap.coe_mk, AddHom.coe_mk, h1, h2, h3,
          TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, ← TensorProduct.tmul_add]
        rw [← hyperbolicNegDiagForm_coord_repr m k u]
    right_inv := fun ⟨a, b, c⟩ ↦ by
      dsimp only [fwd, inv]
      simp only [map_add, map_sum, TensorProduct.AlgebraTensorModule.lift_tmul, fwdBil,
        _root_.LinearMap.coe_mk, AddHom.coe_mk]
      ext i
      · simp only [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply, hypBaseX_def,
          hypBaseY_def, negDiagBaseQ_def, Pi.zero_apply, Int.cast_zero, mul_zero]
        rw [Finset.sum_eq_single i (fun _ _ hx ↦ by simp [hx.symm])
              (fun h ↦ absurd (Finset.mem_univ i) h),
          Finset.sum_eq_single i (fun _ _ hx ↦ by simp [hx.symm])
              (fun h ↦ absurd (Finset.mem_univ i) h)]
        simp only [_root_.LinearMap.add_apply, _root_.LinearMap.coe_mk, AddHom.coe_mk,
          Pi.zero_apply, Int.cast_zero, mul_zero, Prod.mk_add_mk, Pi.add_apply, Pi.single_eq_same,
          Int.cast_one, add_zero, mul_one, zero_add, Prod.fst_zero, Prod.snd_zero, zero_div,
          Finset.sum_const_zero]
        ring
      · simp only [Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.fst_sum, Pi.add_apply,
          Finset.sum_apply, hypBaseX_def, hypBaseY_def, negDiagBaseQ_def, Pi.zero_apply,
          Int.cast_zero, mul_zero]
        rw [Finset.sum_eq_single i (fun _ _ hx ↦ by simp [hx.symm])
              (fun h ↦ absurd (Finset.mem_univ i) h),
          Finset.sum_eq_single i (fun _ _ hx ↦ by simp [hx.symm])
              (fun h ↦ absurd (Finset.mem_univ i) h)]
        simp only [_root_.LinearMap.add_apply, _root_.LinearMap.coe_mk, AddHom.coe_mk,
          Pi.zero_apply, Int.cast_zero, mul_zero, Prod.mk_add_mk, Pi.add_apply, Pi.single_eq_same,
          Int.cast_one, sub_zero, mul_one, zero_sub, mul_neg, neg_sub, Prod.fst_zero,
          Prod.snd_zero, sub_self, zero_div, Finset.sum_const_zero, add_zero]
        ring
      · simp only [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply, hypBaseX_def,
          hypBaseY_def, negDiagBaseQ_def, Pi.zero_apply, Int.cast_zero, mul_zero,
          Finset.sum_const_zero]
        rw [Finset.sum_eq_single i (fun _ _ hx ↦ by simp [hx.symm])
              (fun h ↦ absurd (Finset.mem_univ i) h)]
        simp }

private theorem hyperbolicNegDiagRatEquiv_bilin (m k : ℕ)
    (z₁ z₂ : ℚ ⊗[ℤ] ((Fin m → ℤ × ℤ) × (Fin k → ℤ))) :
    (hyperbolicNegDiagForm m k).baseChange ℚ z₁ z₂ =
      2 * (∑ i : Fin m, (hyperbolicNegDiagRatEquiv m k z₁).1 i *
          (hyperbolicNegDiagRatEquiv m k z₂).1 i) -
        2 * (∑ i : Fin m, (hyperbolicNegDiagRatEquiv m k z₁).2.1 i *
          (hyperbolicNegDiagRatEquiv m k z₂).2.1 i) -
        ∑ j : Fin k, (hyperbolicNegDiagRatEquiv m k z₁).2.2 j *
          (hyperbolicNegDiagRatEquiv m k z₂).2.2 j := by
  induction z₁ using TensorProduct.inductionOn with
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, _root_.LinearMap.add_apply, Prod.fst_add, Prod.snd_add,
      Pi.add_apply, hx₁, hx₂]
    simp_rw [add_mul, Finset.sum_add_distrib]; ring
  | tmul q₁ u₁ =>
    induction z₂ using TensorProduct.inductionOn with
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, hy₁, hy₂]
      simp_rw [mul_add, Finset.sum_add_distrib]; ring
    | tmul q₂ u₂ =>
      rw [_root_.LinearMap.BilinForm.baseChange_tmul, zsmul_eq_mul, mul_comm _ (q₁ * q₂)]
      simp only [hyperbolicNegDiagRatEquiv, LinearEquiv.coe_mk, _root_.LinearMap.coe_mk,
        AddHom.coe_mk, TensorProduct.AlgebraTensorModule.lift_tmul, hyperbolicNegDiagForm_apply,
        Int.cast_sub, Int.cast_sum, Int.cast_add, Int.cast_mul, mul_sub]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The rational base change of `hyperbolicNegDiagForm m k` is nondegenerate. -/
theorem hyperbolicNegDiagForm_baseChange_nondegenerate (m k : ℕ) :
    ((hyperbolicNegDiagForm m k).baseChange ℚ).Nondegenerate := by
  have hsep : ((hyperbolicNegDiagForm m k).baseChange ℚ).SeparatingLeft := by
    intro z hz; apply (hyperbolicNegDiagRatEquiv m k).injective; rw [map_zero]
    have hsum_s : ∀ {n : ℕ} (f : Fin n → ℚ) (i : Fin n),
        ∑ x : Fin n, f x * (Pi.single i 1 : Fin n → ℚ) x = f i := fun f i ↦
      (Finset.sum_eq_single i (fun _ _ hx ↦ by simp [hx])
        (fun hm ↦ absurd (Finset.mem_univ i) hm)).trans (by simp)
    ext i
    · have h0 := hz ((hyperbolicNegDiagRatEquiv m k).symm (Pi.single i 1, 0, 0))
      rw [hyperbolicNegDiagRatEquiv_bilin] at h0
      simp only [LinearEquiv.apply_symm_apply, hsum_s, Prod.fst_zero,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h0 ⊢; linarith
    · have h0 := hz ((hyperbolicNegDiagRatEquiv m k).symm (0, Pi.single i 1, 0))
      rw [hyperbolicNegDiagRatEquiv_bilin] at h0
      simp only [LinearEquiv.apply_symm_apply, hsum_s, Prod.fst_zero, Prod.snd_zero,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h0 ⊢; linarith
    · have h0 := hz ((hyperbolicNegDiagRatEquiv m k).symm (0, 0, Pi.single i 1))
      rw [hyperbolicNegDiagRatEquiv_bilin] at h0
      simp only [LinearEquiv.apply_symm_apply, hsum_s, Prod.snd_zero,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h0 ⊢; linarith
  refine ⟨hsep, fun z hz ↦ hsep z fun w ↦ ?_⟩
  have hsym := hyperbolicNegDiagForm_isSymm m k
  have hcomm : ∀ x y : ℚ ⊗[ℤ] ((Fin m → ℤ × ℤ) × (Fin k → ℤ)),
      (hyperbolicNegDiagForm m k).baseChange ℚ x y =
        (hyperbolicNegDiagForm m k).baseChange ℚ y x := fun x y ↦ by
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ hx₁ hx₂ => simp only [map_add, _root_.LinearMap.add_apply, hx₁, hx₂]
    | tmul q₁ a₁ =>
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ hy₁ hy₂ => simp only [map_add, _root_.LinearMap.add_apply, hy₁, hy₂]
      | tmul q₂ a₂ =>
        simp only [_root_.LinearMap.BilinForm.baseChange_tmul, zsmul_eq_mul]
        rw [hsym.eq a₁ a₂]; ring
  rw [hcomm z w]; exact hz w

private noncomputable def hyperbolicNegDiagDiagQuad (m k : ℕ) :
    _root_.QuadraticForm ℚ ((Fin m → ℚ) × (Fin m → ℚ) × (Fin k → ℚ)) :=
  (QuadraticMap.weightedSumSquares ℚ (fun _ : Fin m ↦ (2 : ℚ))).prod
    ((QuadraticMap.weightedSumSquares ℚ (fun _ : Fin m ↦ (-2 : ℚ))).prod
      (QuadraticMap.weightedSumSquares ℚ (fun _ : Fin k ↦ (-1 : ℚ))))

private noncomputable def hyperbolicNegDiagQuadIsom (m k : ℕ) :
    ((hyperbolicNegDiagForm m k).baseChange ℚ).toQuadraticMap.IsometryEquiv
      (hyperbolicNegDiagDiagQuad m k) where
  toLinearEquiv := hyperbolicNegDiagRatEquiv m k
  map_app' z := by
    rw [_root_.LinearMap.BilinMap.toQuadraticMap_apply, hyperbolicNegDiagRatEquiv_bilin]
    simp only [hyperbolicNegDiagDiagQuad, QuadraticMap.prod_apply,
      QuadraticMap.weightedSumSquares_apply, smul_eq_mul, Finset.mul_sum, neg_mul, one_mul]
    rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib]; dsimp; ring

/-- The positive index of inertia of `hyperbolicNegDiagForm m k` is `m`. -/
@[simp] theorem hyperbolicNegDiagForm_sigPosInt (m k : ℕ) :
    PaperLib.LinearMap.BilinForm.sigPosInt (hyperbolicNegDiagForm m k) = m := by
  rw [PaperLib.LinearMap.BilinForm.sigPosInt_def,
    (QuadraticMap.Equivalent.sigPos_eq ⟨hyperbolicNegDiagQuadIsom m k⟩),
    hyperbolicNegDiagDiagQuad, QuadraticForm.sigPos_prod, QuadraticForm.sigPos_prod]
  have h1 :
      _root_.sigPos (QuadraticMap.weightedSumSquares ℚ fun _ : Fin m ↦ (2 : ℚ)) = m := by
    have hpos : (QuadraticMap.weightedSumSquares ℚ fun _ : Fin m ↦ (2 : ℚ)).PosDef :=
      (QuadraticMap.posDef_weightedSumSquares_iff _).2 fun _ ↦ by norm_num
    rw [QuadraticForm.sigPos_eq_finrank_of_isCompl_of_posDef _ isCompl_top_bot
      (fun x hx ↦ hpos x.1 (by simpa using hx))
      (fun x hx ↦ by simp only [Submodule.mem_bot] at hx; rw [hx, map_zero]),
      finrank_top, Module.finrank_fin_fun]
  have hneg : ∀ {n : ℕ} (c : ℚ), c ≤ 0 →
      _root_.sigPos (QuadraticMap.weightedSumSquares ℚ fun _ : Fin n ↦ c) = 0 := fun c hc ↦
    (QuadraticForm.forall_nonpos_iff_sigPos_eq_zero _).1 fun _ ↦ by
      simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
      exact Finset.sum_nonpos fun _ _ ↦ mul_nonpos_of_nonpos_of_nonneg hc (mul_self_nonneg _)
  rw [h1, hneg (-2) (by norm_num), hneg (-1) (by norm_num)]; ring

/-- The rational rank of `hyperbolicNegDiagForm m k` is `2 * m + k`. -/
@[simp] theorem hyperbolicNegDiagForm_rankInt (m k : ℕ) :
    PaperLib.LinearMap.BilinForm.rankInt (hyperbolicNegDiagForm m k) = 2 * m + k := by
  rw [PaperLib.LinearMap.BilinForm.rankInt_def,
    LinearEquiv.finrank_eq (hyperbolicNegDiagRatEquiv m k),
    Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]; ring

/-- The negative index of inertia of `hyperbolicNegDiagForm m k` is `m + k`. -/
@[simp] theorem hyperbolicNegDiagForm_sigNegInt (m k : ℕ) :
    PaperLib.LinearMap.BilinForm.sigNegInt (hyperbolicNegDiagForm m k) = m + k := by
  have hsum := PaperLib.LinearMap.BilinForm.sigPosInt_add_sigNegInt_eq_rankInt_of_nondegenerate
    (hyperbolicNegDiagForm m k) (hyperbolicNegDiagForm_isSymm m k)
    (hyperbolicNegDiagForm_baseChange_nondegenerate m k)
  rw [hyperbolicNegDiagForm_sigPosInt, hyperbolicNegDiagForm_rankInt] at hsum; omega

/-- The integer signature of `hyperbolicNegDiagForm m k` is `-k`. -/
@[simp] theorem hyperbolicNegDiagForm_signatureInt (m k : ℕ) :
    PaperLib.LinearMap.BilinForm.signatureInt (hyperbolicNegDiagForm m k) = -(k : ℤ) := by
  rw [PaperLib.LinearMap.BilinForm.signatureInt_def, hyperbolicNegDiagForm_sigPosInt,
    hyperbolicNegDiagForm_sigNegInt]; omega

/-- Expansion of `hyperbolicNegDiagForm m k K K` in the hyperbolic and diagonal basis. -/
theorem hyperbolicNegDiagForm_apply_self (m k : ℕ)
    (K : (Fin m → ℤ × ℤ) × (Fin k → ℤ)) :
    hyperbolicNegDiagForm m k K K =
      2 * (∑ i : Fin m,
        hyperbolicNegDiagForm m k K (hypBaseX m k i) *
          hyperbolicNegDiagForm m k K (hypBaseY m k i)) -
        ∑ j : Fin k, (hyperbolicNegDiagForm m k K (negDiagBaseQ m k j)) ^ 2 := by
  simp only [hyperbolicNegDiagForm_left_hypBaseX, hyperbolicNegDiagForm_left_hypBaseY,
    hyperbolicNegDiagForm_left_negDiagBaseQ]
  rw [hyperbolicNegDiagForm_apply, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Every characteristic class of `hyperbolicNegDiagForm m k` pairs oddly with each
`negDiagBaseQ`. -/
theorem hyperbolicNegDiagForm_odd_negDiagBaseQ_of_isCharacteristic {m k : ℕ}
    {K : (Fin m → ℤ × ℤ) × (Fin k → ℤ)}
    (hK : (hyperbolicNegDiagForm m k).IsCharacteristic K) (j : Fin k) :
    Odd (hyperbolicNegDiagForm m k K (negDiagBaseQ m k j)) := by
  apply PaperLib.LinearMap.BilinForm.odd_apply_of_isCharacteristic_of_odd_self hK
  simp only [hyperbolicNegDiagForm_negDiagBaseQ_negDiagBaseQ, ↓reduceIte]
  exact ⟨-1, by norm_num⟩

/-- Characterization of characteristic vectors for `hyperbolicNegDiagForm m k`: a class `K` is
characteristic iff it pairs evenly with `hypBaseX m k i` and `hypBaseY m k i` for all `i` and
oddly with `negDiagBaseQ m k j` for all `j`. -/
theorem hyperbolicNegDiagForm_isCharacteristic_iff {m k : ℕ}
    {K : (Fin m → ℤ × ℤ) × (Fin k → ℤ)} :
    (hyperbolicNegDiagForm m k).IsCharacteristic K ↔
      (∀ i : Fin m,
        Even (hyperbolicNegDiagForm m k K (hypBaseX m k i)) ∧
          Even (hyperbolicNegDiagForm m k K (hypBaseY m k i))) ∧
        ∀ j : Fin k, Odd (hyperbolicNegDiagForm m k K (negDiagBaseQ m k j)) := by
  constructor
  · intro hK
    have hch := _root_.LinearMap.BilinForm.isCharacteristic_iff.mp hK
    refine ⟨fun i ↦ ⟨even_iff_two_dvd.mpr ?_, even_iff_two_dvd.mpr ?_⟩,
      hyperbolicNegDiagForm_odd_negDiagBaseQ_of_isCharacteristic hK⟩
    · have hxi := hch (hypBaseX m k i)
      rwa [hyperbolicNegDiagForm_hypBaseX_hypBaseX, sub_zero] at hxi
    · have hyi := hch (hypBaseY m k i)
      rwa [hyperbolicNegDiagForm_hypBaseY_hypBaseY, sub_zero] at hyi
  · rintro ⟨hxy, hq⟩
    rw [_root_.LinearMap.BilinForm.isCharacteristic_iff]
    intro v
    have hK_hyp : ∀ i : Fin m, (2 : ℤ) ∣
        ((K.1 i).1 * (v.1 i).2 + (K.1 i).2 * (v.1 i).1 -
          ((v.1 i).1 * (v.1 i).2 + (v.1 i).2 * (v.1 i).1)) := fun i ↦ by
      have hx : Even ((K.1 i).2) := by
        simpa only [hyperbolicNegDiagForm_left_hypBaseX] using (hxy i).1
      have hy : Even ((K.1 i).1) := by
        simpa only [hyperbolicNegDiagForm_left_hypBaseY] using (hxy i).2
      obtain ⟨ax, hax⟩ := even_iff_two_dvd.mp hx
      obtain ⟨ay, hay⟩ := even_iff_two_dvd.mp hy
      refine ⟨ay * (v.1 i).2 + ax * (v.1 i).1 - (v.1 i).1 * (v.1 i).2, ?_⟩
      rw [hax, hay]; ring
    have hK_diag : ∀ j : Fin k, (2 : ℤ) ∣ (v.2 j * v.2 j - K.2 j * v.2 j) := fun j ↦ by
      have hqj : Odd (-K.2 j) := by
        simpa only [hyperbolicNegDiagForm_left_negDiagBaseQ] using hq j
      obtain ⟨r, hr⟩ := hqj
      obtain ⟨a, ha⟩ := (Int.even_mul_succ_self (v.2 j)).two_dvd
      refine ⟨a + r * v.2 j, ?_⟩
      have hKr : K.2 j = -(2 * r + 1) := by linarith
      rw [hKr]; linear_combination ha
    rw [hyperbolicNegDiagForm_apply, hyperbolicNegDiagForm_apply]
    have hdiff :
        ((∑ i : Fin m, ((K.1 i).1 * (v.1 i).2 + (K.1 i).2 * (v.1 i).1)) -
            ∑ j : Fin k, K.2 j * v.2 j) -
          ((∑ i : Fin m, ((v.1 i).1 * (v.1 i).2 + (v.1 i).2 * (v.1 i).1)) -
            ∑ j : Fin k, v.2 j * v.2 j) =
        (∑ i : Fin m, ((K.1 i).1 * (v.1 i).2 + (K.1 i).2 * (v.1 i).1 -
          ((v.1 i).1 * (v.1 i).2 + (v.1 i).2 * (v.1 i).1))) +
          ∑ j : Fin k, (v.2 j * v.2 j - K.2 j * v.2 j) := by
      simp only [Finset.sum_sub_distrib]; abel
    rw [hdiff]
    exact dvd_add (Finset.dvd_sum fun i _ ↦ hK_hyp i) (Finset.dvd_sum fun j _ ↦ hK_diag j)

/-- `hyperbolicNegDiagForm m k` is even if and only if `k = 0`. -/
theorem hyperbolicNegDiagForm_isEvenInt_iff (m k : ℕ) :
    PaperLib.LinearMap.BilinForm.IsEvenInt (hyperbolicNegDiagForm m k) ↔ k = 0 := by
  rw [PaperLib.LinearMap.BilinForm.isEvenInt_iff]
  constructor
  · intro heven
    by_contra hk
    have hpos : 0 < k := Nat.pos_of_ne_zero hk
    have hev := heven (negDiagBaseQ m k ⟨0, hpos⟩)
    simp only [hyperbolicNegDiagForm_negDiagBaseQ_negDiagBaseQ, ↓reduceIte] at hev
    obtain ⟨r, hr⟩ := hev
    omega
  · rintro rfl u
    rw [hyperbolicNegDiagForm_apply]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    refine ⟨∑ i : Fin m, (u.1 i).1 * (u.1 i).2, ?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `hyperbolicNegDiagForm m k` splits off a `(-1)`-summand if and only if `0 < k`. -/
theorem hyperbolicNegDiagForm_splitsNegUnitSummand_iff (m k : ℕ) :
    PaperLib.LinearMap.BilinForm.SplitsNegUnitSummand (hyperbolicNegDiagForm m k) ↔ 0 < k := by
  rw [PaperLib.LinearMap.BilinForm.splitsNegUnitSummand_iff]
  constructor
  · rintro ⟨e, he⟩
    by_contra hle
    have hk : k = 0 := Nat.eq_zero_of_not_pos hle
    subst hk
    have heven := (PaperLib.LinearMap.BilinForm.isEvenInt_iff _).mp
      ((hyperbolicNegDiagForm_isEvenInt_iff m 0).mpr rfl) e
    obtain ⟨r, hr⟩ := heven
    omega
  · intro hk
    exact ⟨negDiagBaseQ m k ⟨0, hk⟩, by simp⟩

/-- `hyperbolicNegDiagForm m k` is negative definite if and only if `m = 0`. -/
theorem hyperbolicNegDiagForm_isNegDefOnInt_iff (m k : ℕ) :
    PaperLib.LinearMap.BilinForm.IsNegDefOnInt (hyperbolicNegDiagForm m k) ↔ m = 0 := by
  rw [PaperLib.LinearMap.BilinForm.isNegDefOnInt_iff]
  constructor
  · intro hnd
    by_contra hm
    have hpos : 0 < m := Nat.pos_of_ne_zero hm
    have hx0 : hypBaseX m k ⟨0, hpos⟩ ≠ 0 := by
      intro hzero
      have hc := congrArg (fun u ↦ (u.1 ⟨0, hpos⟩).1) hzero
      simp [hypBaseX_def] at hc
    have hlt := hnd (hypBaseX m k ⟨0, hpos⟩) hx0
    simp only [hyperbolicNegDiagForm_hypBaseX_hypBaseX] at hlt
    exact lt_irrefl 0 hlt
  · rintro rfl u hu
    rw [hyperbolicNegDiagForm_apply]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_sub, neg_lt_zero]
    obtain ⟨j, hj⟩ : ∃ j : Fin k, u.2 j ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (Prod.ext (funext fun i ↦ Fin.elim0 i) (funext h))
    have hterm : 0 < u.2 j * u.2 j := mul_self_pos.mpr hj
    have hle : u.2 j * u.2 j ≤ ∑ j' : Fin k, u.2 j' * u.2 j' :=
      Finset.single_le_sum (fun j' _ ↦ mul_self_nonneg (u.2 j')) (Finset.mem_univ j)
    linarith

/-- Complement-vanishing square upper bound for `hyperbolicNegDiagForm m k`. -/
theorem hyperbolicNegDiagForm_apply_self_le_of_vanish_pairs {m k : ℕ} (i₀ : Fin m)
    {K : (Fin m → ℤ × ℤ) × (Fin k → ℤ)} {a b : ℤ} (ha : 0 ≤ a)
    (hvan : ∀ i ≠ i₀,
      hyperbolicNegDiagForm m k K (hypBaseX m k i) = 0 ∨
        hyperbolicNegDiagForm m k K (hypBaseY m k i) = 0)
    (hx₀ : |hyperbolicNegDiagForm m k K (hypBaseX m k i₀)| ≤ a)
    (hy₀ : |hyperbolicNegDiagForm m k K (hypBaseY m k i₀)| ≤ b) :
    hyperbolicNegDiagForm m k K K ≤ 2 * a * b := by
  rw [hyperbolicNegDiagForm_apply_self]
  have hsum : ∑ i : Fin m, hyperbolicNegDiagForm m k K (hypBaseX m k i) *
        hyperbolicNegDiagForm m k K (hypBaseY m k i) =
      hyperbolicNegDiagForm m k K (hypBaseX m k i₀) *
        hyperbolicNegDiagForm m k K (hypBaseY m k i₀) :=
    Finset.sum_eq_single i₀ (fun i _ hi ↦ by rcases hvan i hi with h | h <;> simp [h])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)
  have hsq : 0 ≤ ∑ j : Fin k, (hyperbolicNegDiagForm m k K (negDiagBaseQ m k j)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hmul : hyperbolicNegDiagForm m k K (hypBaseX m k i₀) *
      hyperbolicNegDiagForm m k K (hypBaseY m k i₀) ≤ a * b :=
    (le_abs_self _).trans <| by rw [abs_mul]; exact mul_le_mul hx₀ hy₀ (abs_nonneg _) ha
  linarith

/-- If `K` vanishes on `m - 1` hyperbolic pairs and on `hypBaseY m k i₀`, then `B K K ≤ 0`. -/
theorem hyperbolicNegDiagForm_apply_self_le_zero_of_vanish_y {m k : ℕ} (i₀ : Fin m)
    {K : (Fin m → ℤ × ℤ) × (Fin k → ℤ)}
    (hvan : ∀ i ≠ i₀,
      hyperbolicNegDiagForm m k K (hypBaseX m k i) = 0 ∨
        hyperbolicNegDiagForm m k K (hypBaseY m k i) = 0)
    (hy₀ : hyperbolicNegDiagForm m k K (hypBaseY m k i₀) = 0) :
    hyperbolicNegDiagForm m k K K ≤ 0 := by
  simpa using hyperbolicNegDiagForm_apply_self_le_of_vanish_pairs i₀ (b := 0)
    (abs_nonneg (hyperbolicNegDiagForm m k K (hypBaseX m k i₀))) hvan le_rfl (by simp [hy₀])

/-- Complement-vanishing bound for an isotropic pair `(x₀, y₁)` supported on the `i₀`-th
hyperbolic and negative-diagonal summands. -/
theorem hyperbolicNegDiagForm_apply_self_le_of_isotropic_pair {m k : ℕ} (i₀ : Fin m)
    {K y₁ : (Fin m → ℤ × ℤ) × (Fin k → ℤ)} {a b : ℤ} (ha : 0 ≤ a)
    (hvanK : ∀ i ≠ i₀,
      hyperbolicNegDiagForm m k K (hypBaseX m k i) = 0 ∧
        hyperbolicNegDiagForm m k K (hypBaseY m k i) = 0)
    (hvany : ∀ i ≠ i₀, y₁.1 i = (0, 0)) (hy₁_sq : hyperbolicNegDiagForm m k y₁ y₁ = 0)
    (hd : 0 < hyperbolicNegDiagForm m k (hypBaseX m k i₀) y₁)
    (hx₀ : |hyperbolicNegDiagForm m k K (hypBaseX m k i₀)| ≤ a)
    (hy₁ : |hyperbolicNegDiagForm m k K y₁| ≤ b) :
    hyperbolicNegDiagForm m k (hypBaseX m k i₀) y₁ * hyperbolicNegDiagForm m k K K ≤
      2 * a * b := by
  let x₀ := hypBaseX m k i₀; let B := hyperbolicNegDiagForm m k; let d := B x₀ y₁
  let w := d • K - B K y₁ • x₀ - B K x₀ • y₁
  have hw0 : ∀ i ≠ i₀, w.1 i = (0, 0) := fun i hi ↦ by
    have hK1 : (K.1 i).1 = 0 := by
      simpa only [hyperbolicNegDiagForm_left_hypBaseY] using (hvanK i hi).2
    have hK2 : (K.1 i).2 = 0 := by
      simpa only [hyperbolicNegDiagForm_left_hypBaseX] using (hvanK i hi).1
    have hyi := hvany i hi; ext <;> simp [w, x₀, hypBaseX_def, hi, hK1, hK2, hyi]
  have hwx : B w x₀ = 0 := by
    have hsymm := (hyperbolicNegDiagForm_isSymm m k).eq
    simp only [w, B, map_sub, map_smul, _root_.LinearMap.sub_apply, _root_.LinearMap.smul_apply,
      smul_eq_mul]
    rw [hsymm y₁ x₀, hyperbolicNegDiagForm_hypBaseX_hypBaseX]
    change d * B K x₀ - B K y₁ * 0 - B K x₀ * d = 0; ring
  have hwi₀ : (w.1 i₀).2 = 0 := by
    simpa only [B, x₀, hyperbolicNegDiagForm_left_hypBaseX] using hwx
  have hw_nonpos : B w w ≤ 0 := by
    change (∑ i : Fin m, ((w.1 i).1 * (w.1 i).2 + (w.1 i).2 * (w.1 i).1)) -
        ∑ j : Fin k, w.2 j * w.2 j ≤ 0
    have hsum0 : ∑ i : Fin m, ((w.1 i).1 * (w.1 i).2 + (w.1 i).2 * (w.1 i).1) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        by_cases hi : i = i₀
        · subst hi; simp [hwi₀]
        · simp [hw0 i hi]
    rw [hsum0, zero_sub, neg_nonpos]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hbound := PaperLib.LinearMap.BilinForm.mul_apply_self_le_two_mul_of_ortho_nonpos
    (hyperbolicNegDiagForm_isSymm m k) (hyperbolicNegDiagForm_hypBaseX_hypBaseX m k i₀ i₀)
    hy₁_sq hd hw_nonpos
  have hmul : B K x₀ * B K y₁ ≤ a * b :=
    (le_abs_self _).trans <| by rw [abs_mul]; exact mul_le_mul hx₀ hy₁ (abs_nonneg _) ha
  linarith

/-- Sharper complement-vanishing upper bound for a characteristic class `K` of
`hyperbolicNegDiagForm m k`: `B K K ≤ 2 * a * b - k`. -/
theorem hyperbolicNegDiagForm_apply_self_le_of_vanish_pairs_of_isCharacteristic {m k : ℕ}
    (i₀ : Fin m) {K : (Fin m → ℤ × ℤ) × (Fin k → ℤ)} {a b : ℤ} (ha : 0 ≤ a)
    (hK : (hyperbolicNegDiagForm m k).IsCharacteristic K)
    (hvan : ∀ i ≠ i₀,
      hyperbolicNegDiagForm m k K (hypBaseX m k i) = 0 ∨
        hyperbolicNegDiagForm m k K (hypBaseY m k i) = 0)
    (hx₀ : |hyperbolicNegDiagForm m k K (hypBaseX m k i₀)| ≤ a)
    (hy₀ : |hyperbolicNegDiagForm m k K (hypBaseY m k i₀)| ≤ b) :
    hyperbolicNegDiagForm m k K K ≤ 2 * a * b - (k : ℤ) := by
  rw [hyperbolicNegDiagForm_apply_self]
  have hsum : ∑ i : Fin m, hyperbolicNegDiagForm m k K (hypBaseX m k i) *
        hyperbolicNegDiagForm m k K (hypBaseY m k i) =
      hyperbolicNegDiagForm m k K (hypBaseX m k i₀) *
        hyperbolicNegDiagForm m k K (hypBaseY m k i₀) :=
    Finset.sum_eq_single i₀ (fun i _ hi ↦ by rcases hvan i hi with h | h <;> simp [h])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)
  have hsq : (k : ℤ) ≤ ∑ j : Fin k, (hyperbolicNegDiagForm m k K (negDiagBaseQ m k j)) ^ 2 := by
    calc (k : ℤ) = ∑ _j : Fin k, (1 : ℤ) := by simp
      _ ≤ ∑ j : Fin k, (hyperbolicNegDiagForm m k K (negDiagBaseQ m k j)) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ by
          obtain ⟨r, hr⟩ := hyperbolicNegDiagForm_odd_negDiagBaseQ_of_isCharacteristic hK j
          have hsqj : (hyperbolicNegDiagForm m k K (negDiagBaseQ m k j)) ^ 2 =
              4 * r * (r + 1) + 1 := by rw [hr]; ring
          have hrr : 0 ≤ r * (r + 1) := by
            rcases le_or_gt 0 r with hr0 | hr0
            · exact mul_nonneg hr0 (by omega)
            · exact mul_nonneg_of_nonpos_of_nonpos hr0.le (by omega)
          linarith
  have hmul : hyperbolicNegDiagForm m k K (hypBaseX m k i₀) *
      hyperbolicNegDiagForm m k K (hypBaseY m k i₀) ≤ a * b :=
    (le_abs_self _).trans <| by rw [abs_mul]; exact mul_le_mul hx₀ hy₀ (abs_nonneg _) ha
  linarith

end HyperbolicNegDiagForm

section LatticeExamples

-- Concrete `(1, 0)` check (`H¹`): even, no `(-1)`-summand, and inertia `(1, 1, 2, 0)` showing
-- sharpness of `1 < b2Neg` in `not_isEvenInt_of_b2Pos_eq_one_of_one_lt_b2Neg`.
example :
    PaperLib.LinearMap.BilinForm.IsEvenInt (hyperbolicNegDiagForm 1 0) ∧
      ¬ PaperLib.LinearMap.BilinForm.SplitsNegUnitSummand (hyperbolicNegDiagForm 1 0) ∧
      PaperLib.LinearMap.BilinForm.sigPosInt (hyperbolicNegDiagForm 1 0) = 1 ∧
      PaperLib.LinearMap.BilinForm.sigNegInt (hyperbolicNegDiagForm 1 0) = 1 ∧
      PaperLib.LinearMap.BilinForm.rankInt (hyperbolicNegDiagForm 1 0) = 2 ∧
      PaperLib.LinearMap.BilinForm.signatureInt (hyperbolicNegDiagForm 1 0) = 0 ∧
      PaperLib.LinearMap.BilinForm.rankInt (hyperbolicNegDiagForm 1 0) =
        PaperLib.LinearMap.BilinForm.sigPosInt (hyperbolicNegDiagForm 1 0) +
          PaperLib.LinearMap.BilinForm.sigNegInt (hyperbolicNegDiagForm 1 0) := by
  simp only [hyperbolicNegDiagForm_isEvenInt_iff,
    hyperbolicNegDiagForm_splitsNegUnitSummand_iff,
    hyperbolicNegDiagForm_sigPosInt, hyperbolicNegDiagForm_sigNegInt,
    hyperbolicNegDiagForm_rankInt, hyperbolicNegDiagForm_signatureInt]
  norm_num

-- Concrete `(1, 1)` check (`H¹ ⊕ (-I₁)`): non-even, splits off a `(-1)`-summand, and inertia
-- `(1, 2, 3, -1)`.
example :
    ¬ PaperLib.LinearMap.BilinForm.IsEvenInt (hyperbolicNegDiagForm 1 1) ∧
      PaperLib.LinearMap.BilinForm.SplitsNegUnitSummand (hyperbolicNegDiagForm 1 1) ∧
      PaperLib.LinearMap.BilinForm.sigPosInt (hyperbolicNegDiagForm 1 1) = 1 ∧
      PaperLib.LinearMap.BilinForm.sigNegInt (hyperbolicNegDiagForm 1 1) = 2 ∧
      PaperLib.LinearMap.BilinForm.rankInt (hyperbolicNegDiagForm 1 1) = 3 ∧
      PaperLib.LinearMap.BilinForm.signatureInt (hyperbolicNegDiagForm 1 1) = -1 := by
  simp only [hyperbolicNegDiagForm_isEvenInt_iff,
    hyperbolicNegDiagForm_splitsNegUnitSummand_iff,
    hyperbolicNegDiagForm_sigPosInt, hyperbolicNegDiagForm_sigNegInt,
    hyperbolicNegDiagForm_rankInt, hyperbolicNegDiagForm_signatureInt]
  norm_num

-- Concrete `(0, 2)` check (`-I₂`): negative definite with inertia `(0, 2, 2, -2)`.
example :
    PaperLib.LinearMap.BilinForm.IsNegDefOnInt (hyperbolicNegDiagForm 0 2) ∧
      PaperLib.LinearMap.BilinForm.sigPosInt (hyperbolicNegDiagForm 0 2) = 0 ∧
      PaperLib.LinearMap.BilinForm.sigNegInt (hyperbolicNegDiagForm 0 2) = 2 ∧
      PaperLib.LinearMap.BilinForm.rankInt (hyperbolicNegDiagForm 0 2) = 2 ∧
      PaperLib.LinearMap.BilinForm.signatureInt (hyperbolicNegDiagForm 0 2) = -2 := by
  simp only [hyperbolicNegDiagForm_isNegDefOnInt_iff,
    hyperbolicNegDiagForm_sigPosInt, hyperbolicNegDiagForm_sigNegInt,
    hyperbolicNegDiagForm_rankInt, hyperbolicNegDiagForm_signatureInt]
  norm_num

-- Degree-`2` pullback on `-I₂`: every characteristic class `K` of `-I₂` satisfies
-- `B (f K) (f K) ≤ -4`.
example {A : Type*} [AddCommGroup A] [Module ℤ A]
    (B : _root_.LinearMap.BilinForm ℤ A) (f : (Fin 2 → ℤ) →ₗ[ℤ] A)
    (hf : ∀ u v, B (f u) (f v) = 2 * negDiagForm 2 u v)
    {K : Fin 2 → ℤ} (hK : (negDiagForm 2).IsCharacteristic K) :
    B (f K) (f K) ≤ -4 :=
  (negDiagForm_scaled_apply_self_le_of_isCharacteristic (by norm_num) B f hf hK).trans
    (by norm_num)

end LatticeExamples

end LowDimTopology.FourManifold

end PaperLib
