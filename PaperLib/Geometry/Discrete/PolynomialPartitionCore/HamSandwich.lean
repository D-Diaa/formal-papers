/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Connected.Basic

import PaperLib.Geometry.Discrete.PolynomialPartitionCore.VarietyPartitioning
import PaperLib.Geometry.RealAlgebraic.Dimension
import PaperLib.Topology.BorsukUlam.KuhnParity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Sequences

/-!
# Stone–Tukey Polynomial Ham-Sandwich Theorem and Polynomial Partitioning

Formalizes the Stone–Tukey polynomial ham-sandwich theorem in $\mathbb{R}^d$, low-dimensional and
Euclidean specializations, iterated dyadic polynomial cell partitioning, Guth variety polynomial
partitioning specializations for points in $\mathbb{R}^d$ and lines in $\mathbb{R}^3$, and
non-degenerate witnesses and sharpness counterexamples under standard Lean axioms.

## Main declarations

- `PaperLib.PlanarIncidence.PolynomialPartitionCore.BisectsFiniteSet` and its `_def`, `_iff`,
  `_zero`, `_neg`, `_smul`, and `_image_withLp` API lemmas.
- `PaperLib.PlanarIncidence.PolynomialPartitionCore.stoneTukey_polynomial_hamSandwich` and its
  planar, three-dimensional, and Euclidean specializations (`_fin_two`, `_fin_three`, `_euclidean`,
  `_euclidean_fin_two`, `_euclidean_fin_three`).
- `PaperLib.PlanarIncidence.PolynomialPartitionCore.dyadic_polynomial_cell_partition` and
  low-dimensional degree-scale specializations (`_fin_two`, `_fin_two_of_pow_le`, `_fin_three`,
  `_fin_three_of_pow_le`).
- `PaperLib.PlanarIncidence.PolynomialPartitionCore.guth_point_polynomial_partitioning` and
  `PaperLib.PlanarIncidence.PolynomialPartitionCore.guth_line_polynomial_partitioning_fin_three`.
- `PaperLib.PlanarIncidence.PolynomialPartitionCore.not_stoneTukey_hamSandwich_too_many_sets`.
-/

public section

open Filter Finset MvPolynomial Set Topology

namespace PaperLib.PlanarIncidence.PolynomialPartitionCore

/-! ### 1. Bisection Predicate and Basic API -/

/-- A polynomial `P : MvPolynomial (Fin d) ℝ` bisects `S : Finset (Fin d → ℝ)` if at most half
of the points of `S` lie in `{x | 0 < eval x P}` and at most half lie in `{x | eval x P < 0}`. -/
@[expose]
def BisectsFiniteSet {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (S : Finset (Fin d → ℝ)) : Prop :=
  2 * (S.filter fun x ↦ 0 < MvPolynomial.eval x P).card ≤ S.card ∧
    2 * (S.filter fun x ↦ MvPolynomial.eval x P < 0).card ≤ S.card

/-- Definitional equality for `BisectsFiniteSet`. -/
theorem bisectsFiniteSet_def {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (S : Finset (Fin d → ℝ)) :
    BisectsFiniteSet P S =
      (2 * (S.filter fun x ↦ 0 < MvPolynomial.eval x P).card ≤ S.card ∧
        2 * (S.filter fun x ↦ MvPolynomial.eval x P < 0).card ≤ S.card) :=
  rfl

/-- Characterization of `BisectsFiniteSet` via positive and negative filter cardinalities. -/
theorem bisectsFiniteSet_iff {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (S : Finset (Fin d → ℝ)) :
    BisectsFiniteSet P S ↔
      2 * (S.filter fun x ↦ 0 < MvPolynomial.eval x P).card ≤ S.card ∧
        2 * (S.filter fun x ↦ MvPolynomial.eval x P < 0).card ≤ S.card :=
  Iff.rfl

/-- The zero polynomial trivially bisects every finite set. -/
theorem bisectsFiniteSet_zero {d : ℕ} (S : Finset (Fin d → ℝ)) :
    BisectsFiniteSet (0 : MvPolynomial (Fin d) ℝ) S := by simp [bisectsFiniteSet_iff]

/-- Negating a polynomial preserves the bisection property on every finite set. -/
theorem bisectsFiniteSet_neg {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (S : Finset (Fin d → ℝ)) :
    BisectsFiniteSet (-P) S ↔ BisectsFiniteSet P S := by
  simp only [bisectsFiniteSet_iff, map_neg, Left.neg_pos_iff, neg_lt_zero]; exact and_comm

/-- Scaling a polynomial by any nonzero real scalar preserves the bisection property. -/
theorem bisectsFiniteSet_smul {d : ℕ} {c : ℝ} (hc : c ≠ 0)
    (P : MvPolynomial (Fin d) ℝ) (S : Finset (Fin d → ℝ)) :
    BisectsFiniteSet (c • P) S ↔ BisectsFiniteSet P S := by
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · have hpos : ∀ x : Fin d → ℝ, 0 < c * eval x P ↔ eval x P < 0 := fun x ↦
      ⟨fun h ↦ by nlinarith, fun h ↦ mul_pos_of_neg_of_neg hc_neg h⟩
    have hneg : ∀ x : Fin d → ℝ, c * eval x P < 0 ↔ 0 < eval x P := fun x ↦
      ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_neg_of_pos hc_neg h⟩
    simp only [bisectsFiniteSet_iff, smul_eq_C_mul, map_mul, eval_C, hpos, hneg]; exact and_comm
  · exact (hc rfl).elim
  · have hpos : ∀ x : Fin d → ℝ, 0 < c * eval x P ↔ 0 < eval x P := fun x ↦
      mul_pos_iff_of_pos_left hc_pos
    have hneg : ∀ x : Fin d → ℝ, c * eval x P < 0 ↔ eval x P < 0 := fun x ↦
      ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hc_pos h⟩
    simp only [bisectsFiniteSet_iff, smul_eq_C_mul, map_mul, eval_C, hpos, hneg]

/-- Equivalence between `BisectsFiniteSet` on the coordinate image of a finite subset of
`EuclideanSpace ℝ (Fin d)` and direct coordinate evaluation filters. -/
theorem bisectsFiniteSet_image_withLp {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (S : Finset (EuclideanSpace ℝ (Fin d))) :
    BisectsFiniteSet P (S.image (WithLp.equiv 2 (Fin d → ℝ))) ↔
      2 * (S.filter fun x ↦
          0 < MvPolynomial.eval (WithLp.equiv 2 (Fin d → ℝ) x) P).card ≤ S.card ∧
        2 * (S.filter fun x ↦
          MvPolynomial.eval (WithLp.equiv 2 (Fin d → ℝ) x) P < 0).card ≤ S.card := by
  have hinj := (WithLp.equiv 2 (Fin d → ℝ)).injective
  rw [bisectsFiniteSet_iff, Finset.card_image_of_injective S hinj, Finset.filter_image,
    Finset.card_image_of_injective _ hinj, Finset.filter_image,
    Finset.card_image_of_injective _ hinj]

/-! ### 2. Stone–Tukey Polynomial Ham-Sandwich Theorem in ℝ^d -/

section HamSandwichHelpers

private instance instFirstCountableAntipodalSphere (n : ℕ) :
    FirstCountableTopology (AntipodalSphere n) :=
  inferInstanceAs (FirstCountableTopology (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))

private lemma exists_boundedDegMonomialEmb :
    ∀ d D : ℕ, ∃ emb : Fin ((D + d).choose d) ↪ (Fin d →₀ ℕ),
      ∀ c, (emb c).sum (fun _ k ↦ k) ≤ D
  | 0, D => ⟨⟨fun _ ↦ 0, fun _ _ _ ↦ (finCongr (by simp) : Fin ((D + 0).choose 0) ≃ Fin 1).injective
      (Subsingleton.elim _ _)⟩, fun _ ↦ by change (0 : Fin 0 →₀ ℕ).sum (fun _ k ↦ k) ≤ D; simp⟩
  | k + 1, 0 => ⟨⟨fun _ ↦ 0, fun _ _ _ ↦
      (finCongr (by simp) : Fin ((0 + (k + 1)).choose (k + 1)) ≃ Fin 1).injective
        (Subsingleton.elim _ _)⟩, fun _ ↦ by
      change (0 : Fin (k + 1) →₀ ℕ).sum (fun _ k ↦ k) ≤ 0; simp⟩
  | k + 1, D + 1 => by
      obtain ⟨embD, hD⟩ := exists_boundedDegMonomialEmb (k + 1) D
      obtain ⟨embk, hk⟩ := exists_boundedDegMonomialEmb k (D + 1)
      have hcard : ((D + 1) + (k + 1)).choose (k + 1) =
          (D + (k + 1)).choose (k + 1) + (D + 1 + k).choose k := by
        rw [show (D + 1) + (k + 1) = (D + k + 1) + 1 by omega,
          Nat.choose_succ_succ (D + k + 1) k, show D + k + 1 = D + (k + 1) by omega,
          show D + (k + 1) = D + 1 + k by omega, Nat.add_comm]
      let eSum := (finCongr hcard).trans finSumFinEquiv.symm
      let stepFun : Fin ((D + (k + 1)).choose (k + 1)) ⊕ Fin ((D + 1 + k).choose k) →
          (Fin (k + 1) →₀ ℕ) := Sum.elim (fun a ↦ embD a + Finsupp.single 0 1)
        (fun b ↦ Finsupp.equivFunOnFinite.symm (Fin.cons 0 (embk b)))
      have hstep_inj : Function.Injective stepFun := by
        rintro (a₁ | b₁) (a₂ | b₂) hEq
        · exact congrArg Sum.inl (embD.injective (add_right_cancel hEq))
        · have h0 := DFunLike.congr_fun hEq 0; simp [stepFun] at h0
        · have h0 := DFunLike.congr_fun hEq 0; simp [stepFun] at h0
        · exact congrArg Sum.inr (embk.injective (Finsupp.ext fun i ↦ by
            simpa [stepFun] using DFunLike.congr_fun hEq i.succ))
      refine ⟨⟨stepFun ∘ eSum, hstep_inj.comp eSum.injective⟩, fun c ↦ ?_⟩
      obtain ⟨x, rfl⟩ := eSum.symm.surjective c
      change (stepFun (eSum (eSum.symm x))).sum (fun _ m ↦ m) ≤ D + 1; rw [Equiv.apply_symm_apply]
      rcases x with a | b
      · dsimp only [stepFun, Sum.elim_inl]
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
        exact Nat.add_le_add_right (hD a) 1
      · dsimp only [stepFun, Sum.elim_inr]
        rw [Finsupp.equivFunOnFinite_symm_sum, Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ, zero_add]
        rw [← Finsupp.sum_fintype (embk b) (fun _ m ↦ m) (fun _ ↦ rfl)]; exact hk b

private lemma totalDegree_finset_sum_le {α R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial α R) (B : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ B) : (∑ i ∈ s, f i).totalDegree ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]; exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (hf a (Finset.mem_insert_self _ _))
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]; exact (hf a (Finset.mem_insert_self _ _)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma eventually_clampOne_div_eq_one {u δ : ℕ → ℝ} {L : ℝ}
    (hu : Tendsto u atTop (𝓝 L)) (hL : 0 < L)
    (hδ_tend : Tendsto δ atTop (𝓝 0)) (hδ_pos : ∀ᶠ k in atTop, 0 < δ k) :
    ∀ᶠ k in atTop, AntipodalSphere.clampOne (u k / δ k) = 1 := by
  filter_upwards [hu.eventually (lt_mem_nhds (half_lt_self hL)),
    hδ_tend.eventually (gt_mem_nhds (half_pos hL)), hδ_pos] with k huk hδk hδk_pos
  have h1 : 1 ≤ u k / δ k := (one_le_div hδk_pos).mpr (by linarith)
  rw [AntipodalSphere.clampOne_def, min_eq_left h1, max_eq_right (by norm_num)]

private lemma card_le_half_of_sum_eq_zero {α : Type*}
    (S T : Finset α) (hTS : T ⊆ S) (c : α → ℝ) (hc_ge : ∀ x ∈ S, -1 ≤ c x)
    (hsum : ∑ x ∈ S, c x = 0) (hc_one : ∀ x ∈ T, c x = 1) : 2 * T.card ≤ S.card := by
  classical
  have hsplit : ∑ x ∈ S, c x = (∑ x ∈ T, c x) + ∑ x ∈ S \ T, c x :=
    (Finset.sum_sdiff hTS).symm.trans (add_comm _ _)
  have hT_sum : ∑ x ∈ T, c x = (T.card : ℝ) := by
    rw [Finset.sum_congr rfl hc_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hrem_ge : -((S \ T).card : ℝ) ≤ ∑ x ∈ S \ T, c x :=
    (by simp [Finset.sum_const] : -((S \ T).card : ℝ) = ∑ _ ∈ S \ T, (-1 : ℝ)).trans_le
      (Finset.sum_le_sum fun x hx ↦ hc_ge x (Finset.mem_sdiff.mp hx).1)
  have hcard_sdiff : ((S \ T).card : ℝ) = (S.card : ℝ) - (T.card : ℝ) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTS, Nat.cast_sub (Finset.card_le_card hTS)]
  exact_mod_cast (show 2 * (T.card : ℝ) ≤ (S.card : ℝ) by linarith)

end HamSandwichHelpers

/-- **Stone–Tukey Polynomial Ham-Sandwich Theorem**: for any `d, D, M : ℕ` with `1 ≤ D` and
`M + 1 ≤ (D + d).choose d`, and any family `S : Fin M → Finset (Fin d → ℝ)`, there exists a
nonzero polynomial `P : MvPolynomial (Fin d) ℝ` of total degree at most `D` that bisects every
`S i`. -/
theorem stoneTukey_polynomial_hamSandwich (d D M : ℕ) (_hD : 1 ≤ D)
    (hM : M + 1 ≤ (D + d).choose d) (S : Fin M → Finset (Fin d → ℝ)) :
    ∃ P : MvPolynomial (Fin d) ℝ,
      P ≠ 0 ∧ P.totalDegree ≤ D ∧ ∀ i : Fin M, BisectsFiniteSet P (S i) := by
  classical
  obtain ⟨emb0, hemb0⟩ := exists_boundedDegMonomialEmb d D
  let ι : Fin (M + 1) ↪ (Fin d →₀ ℕ) := (Fin.castLEEmb hM).trans emb0
  let polyOf : AntipodalSphere (M + 1) → MvPolynomial (Fin d) ℝ :=
    fun v ↦ ∑ c : Fin (M + 1), MvPolynomial.monomial (ι c) (v.1 c)
  have hcoeff : ∀ (v : AntipodalSphere (M + 1)) (c : Fin (M + 1)),
      (polyOf v).coeff (ι c) = v.1 c := fun v c ↦ by
    dsimp only [polyOf]; rw [MvPolynomial.coeff_sum]; simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single c (fun c' _ hc' ↦ by simp [ι.injective.ne hc'])
      (fun hc ↦ (hc (Finset.mem_univ c)).elim)]; simp
  have hpoly_ne : ∀ v : AntipodalSphere (M + 1), polyOf v ≠ 0 := fun v h0 ↦ by
    have hv0 : ∀ c : Fin (M + 1), v.1 c = 0 := fun c ↦ by
      simpa [hcoeff v c] using congrArg (fun p : MvPolynomial (Fin d) ℝ ↦ p.coeff (ι c)) h0
    have hsum := AntipodalSphere.sum_sq_val v
    simp only [hv0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at hsum; norm_num at hsum
  have hpoly_deg : ∀ v : AntipodalSphere (M + 1), (polyOf v).totalDegree ≤ D := fun v ↦
    totalDegree_finset_sum_le Finset.univ _ _ fun c _ ↦
      (MvPolynomial.totalDegree_monomial_le _ _).trans (hemb0 (Fin.castLE hM c))
  have hpoly_cont : ∀ x : Fin d → ℝ,
      Continuous (fun v : AntipodalSphere (M + 1) ↦ MvPolynomial.eval x (polyOf v)) := fun x ↦ by
    rw [show (fun v : AntipodalSphere (M + 1) ↦ MvPolynomial.eval x (polyOf v)) = fun v ↦
        ∑ c : Fin (M + 1), v.1 c * MvPolynomial.eval x (monomial (ι c) (1 : ℝ)) from
      funext fun v ↦ by simp only [polyOf, map_sum, eval_monomial, one_mul]]
    exact continuous_sum_finset Finset.univ _ fun c _ ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin (M + 1) ↦ ℝ) c).comp
        AntipodalSphere.continuous_val).mul continuous_const
  have hpoly_anti : ∀ (v : AntipodalSphere (M + 1)) (x : Fin d → ℝ),
      MvPolynomial.eval x (polyOf (Multiplicative.ofAdd (1 : ZMod 2) • v)) =
        -MvPolynomial.eval x (polyOf v) := fun v x ↦ by
    simp only [polyOf, map_sum, eval_monomial, AntipodalSphere.val_smul_apply]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [_root_.zmod2Sign_gen]; ring
  have hex_zero : ∀ n : ℕ, ∃ v : AntipodalSphere (M + 1), ∀ i : Fin M,
      ∑ x ∈ S i, AntipodalSphere.clampOne
        (MvPolynomial.eval x (polyOf v) / (1 / ((n : ℝ) + 1))) = 0 := by
    intro n; let δ : ℝ := 1 / ((n : ℝ) + 1)
    let F : AntipodalSphere (M + 1) → (Fin M → ℝ) := fun v i ↦
      ∑ x ∈ S i, AntipodalSphere.clampOne (MvPolynomial.eval x (polyOf v) / δ)
    by_contra hno; push Not at hno
    have hF_ne : ∀ v, F v ≠ 0 := fun v hv ↦ let ⟨i, hi⟩ := hno v; hi (congrFun hv i)
    have hF_cont : Continuous F := continuous_pi fun i ↦ continuous_sum_finset (S i) _ fun x _ ↦
      AntipodalSphere.continuous_clampOne.comp ((hpoly_cont x).div_const δ)
    let G : AntipodalSphere (M + 1) → EuclideanSpace ℝ (Fin M) :=
      fun v ↦ (EuclideanSpace.equiv (Fin M) ℝ).symm (F v)
    have hG_cont : Continuous G := (EuclideanSpace.equiv (Fin M) ℝ).symm.continuous.comp hF_cont
    have hG_ne : ∀ v, G v ≠ 0 := fun v hv ↦ hF_ne v (by
      ext i; exact congrFun (congrArg (EuclideanSpace.equiv (Fin M) ℝ) hv) i)
    let Φ : AntipodalSphere (M + 1) → AntipodalSphere M := fun v ↦
      ⟨(‖G v‖)⁻¹ • G v, mem_sphere_zero_iff_norm.mpr (by
        have hn0 : ‖G v‖ ≠ 0 := norm_ne_zero_iff.mpr (hG_ne v)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn0])⟩
    have hΦ_cont : Continuous Φ := Continuous.subtype_mk
      ((hG_cont.norm.inv₀ fun v ↦ norm_ne_zero_iff.mpr (hG_ne v)).smul hG_cont) _
    have hΦ_anti : ∀ (g : Multiplicative (ZMod 2)) (v : AntipodalSphere (M + 1)),
        Φ (g • v) = g • Φ v := fun g v ↦ by
      rcases (by revert g; decide : g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2)) with rfl | rfl
      · simp
      · have hF_neg : F (Multiplicative.ofAdd (1 : ZMod 2) • v) = -F v := by
          ext i; simp only [F, Pi.neg_apply, hpoly_anti v, neg_div, AntipodalSphere.clampOne_neg,
            Finset.sum_neg_distrib]
        have hG_neg : G (Multiplicative.ofAdd (1 : ZMod 2) • v) = -G v := by
          dsimp only [G]; rw [hF_neg, map_neg]
        apply AntipodalSphere.ext; intro i
        rw [AntipodalSphere.val_smul_apply, _root_.zmod2Sign_gen, neg_one_mul]
        simp only [Φ, hG_neg, norm_neg, smul_neg, PiLp.neg_apply]
    exact _root_.no_antipodal_map_sphere_succ M Φ hΦ_cont hΦ_anti
  choose v_seq hv_seq using hex_zero
  obtain ⟨v_lim, φ, hφ_mono, hφ_tend⟩ := CompactSpace.tendsto_subseq v_seq
  let P : MvPolynomial (Fin d) ℝ := polyOf v_lim
  refine ⟨P, hpoly_ne v_lim, hpoly_deg v_lim, fun i ↦ ?_⟩; rw [bisectsFiniteSet_iff]
  let δ_seq : ℕ → ℝ := fun k ↦ 1 / ((φ k : ℝ) + 1)
  have hδ_tend : Tendsto δ_seq atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
  have hδ_pos : ∀ᶠ k in atTop, 0 < δ_seq k := Filter.Eventually.of_forall fun k ↦ by positivity
  let c_seq : ℕ → (Fin d → ℝ) → ℝ := fun k x ↦
    AntipodalSphere.clampOne (MvPolynomial.eval x (polyOf (v_seq (φ k))) / δ_seq k)
  have hc_bounds : ∀ k (x : Fin d → ℝ), -1 ≤ c_seq k x ∧ c_seq k x ≤ 1 := fun k x ↦ by
    dsimp only [c_seq]; rw [AntipodalSphere.clampOne_def]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hc_sum : ∀ k : ℕ, ∑ x ∈ S i, c_seq k x = 0 := fun k ↦ hv_seq (φ k) i
  constructor
  · let T_pos := (S i).filter fun x ↦ 0 < MvPolynomial.eval x P
    obtain ⟨k, hk⟩ := ((Finset.eventually_all T_pos).2 fun x hx ↦
      eventually_clampOne_div_eq_one (((hpoly_cont x).tendsto v_lim).comp hφ_tend)
        (Finset.mem_filter.mp hx).2 hδ_tend hδ_pos).exists
    exact card_le_half_of_sum_eq_zero (S i) T_pos (Finset.filter_subset _ _) (c_seq k)
      (fun x _ ↦ (hc_bounds k x).1) (hc_sum k) hk
  · let T_neg := (S i).filter fun x ↦ MvPolynomial.eval x P < 0
    obtain ⟨k, hk⟩ := ((Finset.eventually_all T_neg).2 fun x hx ↦ by
      have h1 := eventually_clampOne_div_eq_one (((hpoly_cont x).tendsto v_lim).comp hφ_tend).neg
        (neg_pos.mpr (Finset.mem_filter.mp hx).2) hδ_tend hδ_pos
      filter_upwards [h1] with k hk
      simpa [c_seq, neg_div, AntipodalSphere.clampOne_neg] using hk).exists
    exact card_le_half_of_sum_eq_zero (S i) T_neg (Finset.filter_subset _ _)
      (fun x ↦ -c_seq k x) (fun x _ ↦ neg_le_neg (hc_bounds k x).2)
      (by rw [Finset.sum_neg_distrib, hc_sum k, neg_zero]) hk

/-! ### 3. Specialized ℝ², ℝ³, and EuclideanSpace Ham-Sandwich Theorems -/

private lemma six_mul_choose_three (D : ℕ) :
    6 * (D + 3).choose 3 = (D + 3) * (D + 2) * (D + 1) := by
  induction D with
  | zero => decide
  | succ D ih =>
      rw [show (D + 1) + 3 = (D + 3) + 1 by omega, Nat.choose_succ_succ (D + 3) 2]
      have h2 : 2 * (D + 3).choose 2 = (D + 3) * (D + 2) := by
        rw [Nat.choose_two_right, show D + 3 - 1 = D + 2 by omega, mul_comm (D + 3) (D + 2)]
        exact Nat.mul_div_cancel' (Nat.even_mul_succ_self (D + 2)).two_dvd
      linarith

/-- Planar Stone–Tukey polynomial ham-sandwich theorem in `ℝ²`. -/
theorem stoneTukey_polynomial_hamSandwich_fin_two (D M : ℕ) (hD : 1 ≤ D)
    (hM : 2 * M + 2 ≤ (D + 2) * (D + 1)) (S : Fin M → Finset (Fin 2 → ℝ)) :
    ∃ P : MvPolynomial (Fin 2) ℝ,
      P ≠ 0 ∧ P.totalDegree ≤ D ∧ ∀ i : Fin M, BisectsFiniteSet P (S i) :=
  stoneTukey_polynomial_hamSandwich 2 D M hD (by
    rw [Nat.choose_two_right, show D + 2 - 1 = D + 1 by omega, Nat.le_div_iff_mul_le (by norm_num)]
    linarith) S

/-- Three-dimensional Stone–Tukey polynomial ham-sandwich theorem in `ℝ³`. -/
theorem stoneTukey_polynomial_hamSandwich_fin_three (D M : ℕ) (hD : 1 ≤ D)
    (hM : 6 * M + 6 ≤ (D + 3) * (D + 2) * (D + 1)) (S : Fin M → Finset (Fin 3 → ℝ)) :
    ∃ P : MvPolynomial (Fin 3) ℝ,
      P ≠ 0 ∧ P.totalDegree ≤ D ∧ ∀ i : Fin M, BisectsFiniteSet P (S i) :=
  stoneTukey_polynomial_hamSandwich 3 D M hD (by
    refine Nat.le_of_mul_le_mul_left ?_ (by norm_num : 0 < 6)
    rw [six_mul_choose_three D]; linarith) S

/-- Euclidean-space Stone–Tukey polynomial ham-sandwich theorem in `EuclideanSpace ℝ (Fin d)`. -/
theorem stoneTukey_polynomial_hamSandwich_euclidean (d D M : ℕ) (hD : 1 ≤ D)
    (hM : M + 1 ≤ (D + d).choose d) (S : Fin M → Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ P : MvPolynomial (Fin d) ℝ, P ≠ 0 ∧ P.totalDegree ≤ D ∧
      ∀ i : Fin M, BisectsFiniteSet P ((S i).image (WithLp.equiv 2 (Fin d → ℝ))) :=
  stoneTukey_polynomial_hamSandwich d D M hD hM (fun i ↦ (S i).image (WithLp.equiv 2 (Fin d → ℝ)))

/-- Planar Euclidean-space Stone–Tukey polynomial ham-sandwich theorem. -/
theorem stoneTukey_polynomial_hamSandwich_euclidean_fin_two (D M : ℕ) (hD : 1 ≤ D)
    (hM : 2 * M + 2 ≤ (D + 2) * (D + 1)) (S : Fin M → Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ D ∧
      ∀ i : Fin M, BisectsFiniteSet P ((S i).image (WithLp.equiv 2 (Fin 2 → ℝ))) :=
  stoneTukey_polynomial_hamSandwich_fin_two D M hD hM
    (fun i ↦ (S i).image (WithLp.equiv 2 (Fin 2 → ℝ)))

/-- Three-dimensional Euclidean-space Stone–Tukey polynomial ham-sandwich theorem. -/
theorem stoneTukey_polynomial_hamSandwich_euclidean_fin_three (D M : ℕ) (hD : 1 ≤ D)
    (hM : 6 * M + 6 ≤ (D + 3) * (D + 2) * (D + 1))
    (S : Fin M → Finset (EuclideanSpace ℝ (Fin 3))) :
    ∃ P : MvPolynomial (Fin 3) ℝ, P ≠ 0 ∧ P.totalDegree ≤ D ∧
      ∀ i : Fin M, BisectsFiniteSet P ((S i).image (WithLp.equiv 2 (Fin 3 → ℝ))) :=
  stoneTukey_polynomial_hamSandwich_fin_three D M hD hM
    (fun i ↦ (S i).image (WithLp.equiv 2 (Fin 3 → ℝ)))

/-! ### 4. Iterated Dyadic Polynomial Cell Partitioning -/

section DyadicPartitionHelpers

private noncomputable def signCellFinset {d s : ℕ} (A : Finset (Fin d → ℝ))
    (P : Fin s → MvPolynomial (Fin d) ℝ) (σ : Fin s → Bool) : Finset (Fin d → ℝ) :=
  A.filter fun x ↦ ∀ j : Fin s,
    if σ j then 0 < MvPolynomial.eval x (P j) else MvPolynomial.eval x (P j) < 0

private lemma fin_forall_snoc {n : ℕ} (Q : Fin (n + 1) → Prop) :
    (∀ j : Fin (n + 1), Q j) ↔ (∀ j : Fin n, Q j.castSucc) ∧ Q (Fin.last n) :=
  ⟨fun h ↦ ⟨fun j ↦ h j.castSucc, h (Fin.last n)⟩, fun ⟨h1, h2⟩ ↦ Fin.lastCases h2 h1⟩

private lemma exists_dyadic_partition_step {d : ℕ} (D_step : ℕ → ℕ)
    (hD_pos : ∀ j, 1 ≤ D_step j)
    (hD_choose : ∀ j, 2 ^ j + 1 ≤ (D_step j + d).choose d) :
    ∀ (s : ℕ) (A : Finset (Fin d → ℝ)),
      ∃ P : Fin s → MvPolynomial (Fin d) ℝ,
        (∀ j, P j ≠ 0) ∧ (∀ j : Fin s, (P j).totalDegree ≤ D_step j.1) ∧
        ∀ σ : Fin s → Bool, 2 ^ s * (signCellFinset A P σ).card ≤ A.card
  | 0, A => ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun _ ↦ by
      simp only [pow_zero, one_mul]; exact Finset.card_filter_le A _⟩
  | s + 1, A => by
      classical
      obtain ⟨P_prev, hP_ne, hP_deg, hP_cell⟩ :=
        exists_dyadic_partition_step D_step hD_pos hD_choose s A
      let e : Fin (2 ^ s) ≃ (Fin s → Bool) := (Fintype.equivFinOfCardEq (by simp)).symm
      let S : Fin (2 ^ s) → Finset (Fin d → ℝ) := fun m ↦ signCellFinset A P_prev (e m)
      obtain ⟨Q, hQ_ne, hQ_deg, hQ_bis⟩ :=
        stoneTukey_polynomial_hamSandwich d (D_step s) (2 ^ s) (hD_pos s) (hD_choose s) S
      let P : Fin (s + 1) → MvPolynomial (Fin d) ℝ := Fin.snoc P_prev Q
      refine ⟨P, Fin.lastCases (by simpa [P] using hQ_ne) (fun k ↦ by simpa [P] using hP_ne k),
        Fin.lastCases (by simpa [P] using hQ_deg) (fun k ↦ by simpa [P] using hP_deg k), fun σ ↦ ?_⟩
      let σ_init : Fin s → Bool := Fin.init σ; let b : Bool := σ (Fin.last s)
      have hcell_eq : signCellFinset A P σ = (signCellFinset A P_prev σ_init).filter
          (fun x ↦ if b then 0 < MvPolynomial.eval x Q else MvPolynomial.eval x Q < 0) := by
        ext x
        rw [signCellFinset, Finset.mem_filter, Finset.mem_filter, signCellFinset, Finset.mem_filter]
        simp only [fin_forall_snoc, Fin.init_def, Fin.snoc_castSucc, Fin.snoc_last, P, σ_init, b]
        tauto
      rw [hcell_eq]
      let m : Fin (2 ^ s) := e.symm σ_init
      have hm_eq : S m = signCellFinset A P_prev σ_init := by simp [S, m]
      have hbis_m := (bisectsFiniteSet_iff Q (S m)).mp (hQ_bis m)
      have hhalf : 2 * ((signCellFinset A P_prev σ_init).filter
          (fun x ↦ if b then 0 < MvPolynomial.eval x Q else MvPolynomial.eval x Q < 0)).card ≤
          (signCellFinset A P_prev σ_init).card := by
        rw [← hm_eq]; cases hb : b <;> simp [hbis_m.1, hbis_m.2]
      calc 2 ^ (s + 1) * ((signCellFinset A P_prev σ_init).filter _).card
          = 2 ^ s * (2 * ((signCellFinset A P_prev σ_init).filter _).card) := by ring
        _ ≤ 2 ^ s * (signCellFinset A P_prev σ_init).card := Nat.mul_le_mul_left (2 ^ s) hhalf
        _ ≤ A.card := hP_cell σ_init

private lemma totalDegree_finset_prod_le {α R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial α R) (δ : ι → ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ δ i) : (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, δ i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add
        (hf a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma prod_range_sub_eq_factorial (d : ℕ) :
    ∏ i ∈ Finset.range d, (d - i) = Nat.factorial d := by
  induction d with | zero => simp | succ d ih =>
    rw [Finset.prod_range_succ', Nat.factorial_succ]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, ih, mul_comm]

private lemma pow_le_choose_mul_add (q d : ℕ) : (q + 1) ^ d ≤ (q * d + d).choose d := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.factorial_pos d)
  have hconst : (q + 1) ^ d = ∏ _ ∈ Finset.range d, (q + 1) := by simp
  rw [mul_comm ((q * d + d).choose d), ← Nat.descFactorial_eq_factorial_mul_choose (q * d + d) d,
    Nat.descFactorial_eq_prod_range, ← prod_range_sub_eq_factorial d, hconst,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun i hi ↦ ?_
  have hi_lt : i < d := Finset.mem_range.mp hi
  have h1 : (q + 1) * (d - i) = q * (d - i) + (d - i) := by ring
  have h2 : q * (d - i) ≤ q * d := Nat.mul_le_mul_left q (Nat.sub_le d i); omega

private lemma sum_pow_div_block_le (d c n : ℕ) (hd : 0 < d) :
    ∑ j ∈ Finset.range n, c * 2 ^ (j / d) ≤ c * (2 * d - 1) * 2 ^ (n / d) := by
  have hblk : ∀ K : ℕ, ∑ j ∈ Finset.range (K * d), 2 ^ (j / d) = d * ∑ m ∈ Finset.range K, 2 ^ m :=
    fun K ↦ by
      induction K with | zero => simp | succ K ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
        congr 1
        have hconst : ∀ x ∈ Finset.range d, 2 ^ ((K * d + x) / d) = 2 ^ K := fun x hx ↦ by
          rw [add_comm, Nat.add_mul_div_right _ _ hd,
            Nat.div_eq_of_lt (Finset.mem_range.mp hx), zero_add]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul]
  let k := n / d; have hk_le : k * d ≤ n := Nat.div_mul_le_self n d
  have hn_lt : n < (k + 1) * d := by rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hd
  rw [← Finset.union_sdiff_of_subset (Finset.range_mono hk_le),
    Finset.sum_union disjoint_sdiff_self_right]
  have h1 : ∑ j ∈ Finset.range (k * d), c * 2 ^ (j / d) ≤ c * d * 2 ^ k := by
    rw [← Finset.mul_sum, hblk k]
    have hgeom : ∑ m ∈ Finset.range k, 2 ^ m < 2 ^ k := by
      induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega
    calc c * (d * ∑ m ∈ Finset.range k, 2 ^ m) = c * d * ∑ m ∈ Finset.range k, 2 ^ m := by ring
      _ ≤ c * d * 2 ^ k := Nat.mul_le_mul_left (c * d) hgeom.le
  have h2 : ∑ j ∈ Finset.range n \ Finset.range (k * d), c * 2 ^ (j / d) ≤
      (d - 1) * c * 2 ^ k := by
    have hcard : (Finset.range n \ Finset.range (k * d)).card ≤ d - 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.range_mono hk_le),
        Finset.card_range, Finset.card_range]
      have hmul : (k + 1) * d = k * d + d := by ring
      omega
    calc ∑ j ∈ Finset.range n \ Finset.range (k * d), c * 2 ^ (j / d)
        ≤ ∑ _ ∈ Finset.range n \ Finset.range (k * d), c * 2 ^ k := Finset.sum_le_sum fun j hj ↦
            Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by norm_num)
              (Nat.div_le_div_right (Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1).le))
      _ = (Finset.range n \ Finset.range (k * d)).card * (c * 2 ^ k) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (d - 1) * c * 2 ^ k := by rw [mul_assoc (d - 1)]; exact Nat.mul_le_mul_right _ hcard
  have hcomb : c * d * 2 ^ k + (d - 1) * c * 2 ^ k = c * (2 * d - 1) * 2 ^ k := by
    have hd1 : d + (d - 1) = 2 * d - 1 := by omega
    calc c * d * 2 ^ k + (d - 1) * c * 2 ^ k = c * (d + (d - 1)) * 2 ^ k := by ring
      _ = c * (2 * d - 1) * 2 ^ k := by rw [hd1]
  exact (Nat.add_le_add h1 h2).trans_eq hcomb

private lemma exists_dyadic_partition_pow (d c : ℕ) (hd : 1 ≤ d) (hc : 1 ≤ c)
    (hchoose : ∀ j, 2 ^ j + 1 ≤ (c * 2 ^ (j / d) + d).choose d)
    (s : ℕ) (A : Finset (Fin d → ℝ)) :
    ∃ P : Fin s → MvPolynomial (Fin d) ℝ,
      (∀ j : Fin s, P j ≠ 0) ∧ (∏ j : Fin s, P j) ≠ 0 ∧
      (∏ j : Fin s, P j).totalDegree ≤ c * (2 * d - 1) * 2 ^ (s / d) ∧
      (∏ j : Fin s, P j).totalDegree ^ d ≤ (c * (2 * d - 1)) ^ d * 2 ^ s ∧
      ∀ σ : Fin s → Bool,
        (A.filter fun x ↦ ∀ j : Fin s,
          if σ j then 0 < MvPolynomial.eval x (P j)
          else MvPolynomial.eval x (P j) < 0).card ≤ A.card / 2 ^ s := by
  let D_step : ℕ → ℕ := fun j ↦ c * 2 ^ (j / d)
  obtain ⟨P, hP_ne, hP_deg, hP_cell⟩ := exists_dyadic_partition_step D_step
    (fun j ↦ Nat.mul_pos hc (Nat.two_pow_pos (j / d))) hchoose s A
  have hdeg_le : (∏ j : Fin s, P j).totalDegree ≤ c * (2 * d - 1) * 2 ^ (s / d) :=
    (totalDegree_finset_prod_le Finset.univ P (fun j : Fin s ↦ D_step j.1)
      (fun j _ ↦ hP_deg j)).trans ((Fin.sum_univ_eq_sum_range D_step s).le.trans
        (sum_pow_div_block_le d c s hd))
  have hpow_d : (∏ j : Fin s, P j).totalDegree ^ d ≤ (c * (2 * d - 1)) ^ d * 2 ^ s := by
    have h2 : (2 ^ (s / d)) ^ d ≤ 2 ^ s := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self s d)
    calc (∏ j : Fin s, P j).totalDegree ^ d
        ≤ (c * (2 * d - 1) * 2 ^ (s / d)) ^ d := Nat.pow_le_pow_left hdeg_le d
      _ = (c * (2 * d - 1)) ^ d * (2 ^ (s / d)) ^ d := by rw [mul_pow]
      _ ≤ (c * (2 * d - 1)) ^ d * 2 ^ s := Nat.mul_le_mul_left _ h2
  refine ⟨P, hP_ne, Finset.prod_ne_zero_iff.mpr fun j _ ↦ hP_ne j, hdeg_le, hpow_d, fun σ ↦ ?_⟩
  rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos s), mul_comm]; exact hP_cell σ

end DyadicPartitionHelpers

/-- **Iterated Dyadic Polynomial Cell Partitioning in $\mathbb{R}^d$**. -/
theorem dyadic_polynomial_cell_partition {d : ℕ} (hd : 1 ≤ d) (s : ℕ)
    (A : Finset (Fin d → ℝ)) :
    ∃ P : Fin s → MvPolynomial (Fin d) ℝ,
      (∀ j : Fin s, P j ≠ 0) ∧ (∏ j : Fin s, P j) ≠ 0 ∧
      ((∏ j : Fin s, P j).totalDegree : ℝ) ≤
        4 * (d : ℝ) ^ 2 * (2 : ℝ) ^ ((s : ℝ) / (d : ℝ)) ∧
      ∀ σ : Fin s → Bool,
        (A.filter fun x ↦ ∀ j : Fin s,
          if σ j then 0 < MvPolynomial.eval x (P j)
          else MvPolynomial.eval x (P j) < 0).card ≤ A.card / 2 ^ s := by
  classical
  have hchoose : ∀ j, 2 ^ j + 1 ≤ (2 * d * 2 ^ (j / d) + d).choose d := fun j ↦ by
    let q := 2 * 2 ^ (j / d)
    have hpow_le : (2 * 2 ^ (j / d)) ^ d ≤ (q + 1) ^ d := Nat.pow_le_pow_left (by omega) d
    have hmul_pow : (2 * 2 ^ (j / d)) ^ d = 2 ^ ((j / d + 1) * d) := by
      rw [mul_pow, ← pow_mul, ← pow_add, add_comm d, add_mul, one_mul]
    have hexp_ge : j + 1 ≤ (j / d + 1) * d := by
      have hdm := Nat.div_add_mod j d; have hml := Nat.mod_lt j hd
      have hmul : (j / d + 1) * d = d * (j / d) + d := by ring
      omega
    have h2j : 2 ^ j + 1 ≤ 2 ^ (j + 1) := by
      rw [pow_succ]; have : 1 ≤ 2 ^ j := Nat.one_le_two_pow; omega
    have hchoose_ge : (q + 1) ^ d ≤ (q * d + d).choose d := pow_le_choose_mul_add q d
    rw [show q * d + d = 2 * d * 2 ^ (j / d) + d by dsimp [q]; ring] at hchoose_ge
    exact h2j.trans ((Nat.pow_le_pow_right (by norm_num) hexp_ge).trans
      (hmul_pow ▸ (hpow_le.trans hchoose_ge)))
  obtain ⟨P, hP_ne, hprod_ne, hdeg_nat, _, hcell⟩ :=
    exists_dyadic_partition_pow d (2 * d) hd (by omega) hchoose s A
  refine ⟨P, hP_ne, hprod_ne, ?_, hcell⟩
  have h2d : 2 * d * (2 * d - 1) ≤ 4 * d ^ 2 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le _ 1)).trans_eq (by ring)
  have hdeg_real : ((∏ j : Fin s, P j).totalDegree : ℝ) ≤
      4 * (d : ℝ) ^ 2 * (2 : ℝ) ^ (s / d) := by
    exact_mod_cast (hdeg_nat.trans (Nat.mul_le_mul_right (2 ^ (s / d)) h2d))
  have hexp_real : ((s / d : ℕ) : ℝ) ≤ (s : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hd)]; exact_mod_cast Nat.div_mul_le_self s d
  have hrpow : (2 : ℝ) ^ (s / d) ≤ (2 : ℝ) ^ ((s : ℝ) / (d : ℝ)) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_real
  exact hdeg_real.trans (mul_le_mul_of_nonneg_left hrpow (by positivity))

/-- Planar iterated dyadic polynomial cell partitioning in `ℝ²`. -/
theorem dyadic_polynomial_cell_partition_fin_two (s : ℕ) (A : Finset (Fin 2 → ℝ)) :
    ∃ P : Fin s → MvPolynomial (Fin 2) ℝ,
      (∀ j : Fin s, P j ≠ 0) ∧ (∏ j : Fin s, P j) ≠ 0 ∧
      (∏ j : Fin s, P j).totalDegree ^ 2 ≤ 36 * 2 ^ s ∧
      ∀ σ : Fin s → Bool,
        (A.filter fun x ↦ ∀ j : Fin s,
          if σ j then 0 < MvPolynomial.eval x (P j)
          else MvPolynomial.eval x (P j) < 0).card ≤ A.card / 2 ^ s := by
  classical
  have hchoose : ∀ j, 2 ^ j + 1 ≤ (2 * 2 ^ (j / 2) + 2).choose 2 := fun j ↦ by
    rw [Nat.choose_two_right, show 2 * 2 ^ (j / 2) + 2 - 1 = 2 * 2 ^ (j / 2) + 1 by omega,
      Nat.le_div_iff_mul_le (by norm_num)]
    have hj_le : 2 ^ j ≤ 2 * (2 ^ (j / 2)) ^ 2 := by
      rw [← pow_mul, mul_comm (j / 2) 2, ← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith [Nat.one_le_two_pow (n := j / 2)]
  obtain ⟨P, hP_ne, hprod_ne, _, hdeg_pow, hcell⟩ :=
    exists_dyadic_partition_pow 2 2 (by norm_num) (by norm_num) hchoose s A
  exact ⟨P, hP_ne, hprod_ne, by simpa using hdeg_pow, hcell⟩

/-- Planar iterated dyadic polynomial cell partitioning at degree scale `D` (`2 ^ s ≤ D ^ 2`). -/
theorem dyadic_polynomial_cell_partition_fin_two_of_pow_le {s D : ℕ}
    (hsD : 2 ^ s ≤ D ^ 2) (A : Finset (Fin 2 → ℝ)) :
    ∃ P : Fin s → MvPolynomial (Fin 2) ℝ,
      (∀ j : Fin s, P j ≠ 0) ∧ (∏ j : Fin s, P j) ≠ 0 ∧
      (∏ j : Fin s, P j).totalDegree ≤ 6 * D ∧
      ∀ σ : Fin s → Bool,
        (A.filter fun x ↦ ∀ j : Fin s,
          if σ j then 0 < MvPolynomial.eval x (P j)
          else MvPolynomial.eval x (P j) < 0).card ≤ A.card / 2 ^ s := by
  classical
  obtain ⟨P, hP_ne, hprod_ne, hdeg_sq, hcell⟩ := dyadic_polynomial_cell_partition_fin_two s A
  have hsq : (∏ j : Fin s, P j).totalDegree ^ 2 ≤ (6 * D) ^ 2 :=
    hdeg_sq.trans ((Nat.mul_le_mul_left 36 hsD).trans_eq (by ring))
  exact ⟨P, hP_ne, hprod_ne, (Nat.pow_le_pow_iff_left (by norm_num)).mp hsq, hcell⟩

/-- Three-dimensional iterated dyadic polynomial cell partitioning in `ℝ³`. -/
theorem dyadic_polynomial_cell_partition_fin_three (s : ℕ) (A : Finset (Fin 3 → ℝ)) :
    ∃ P : Fin s → MvPolynomial (Fin 3) ℝ,
      (∀ j : Fin s, P j ≠ 0) ∧ (∏ j : Fin s, P j) ≠ 0 ∧
      (∏ j : Fin s, P j).totalDegree ^ 3 ≤ 3375 * 2 ^ s ∧
      ∀ σ : Fin s → Bool,
        (A.filter fun x ↦ ∀ j : Fin s,
          if σ j then 0 < MvPolynomial.eval x (P j)
          else MvPolynomial.eval x (P j) < 0).card ≤ A.card / 2 ^ s := by
  classical
  have hchoose : ∀ j, 2 ^ j + 1 ≤ (3 * 2 ^ (j / 3) + 3).choose 3 := fun j ↦ by
    refine Nat.le_of_mul_le_mul_left ?_ (by norm_num : 0 < 6)
    rw [six_mul_choose_three (3 * 2 ^ (j / 3))]
    have hj_le : 2 ^ j ≤ 4 * (2 ^ (j / 3)) ^ 3 := by
      rw [← pow_mul, mul_comm (j / 3) 3, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    let q := 2 ^ (j / 3); have hq1 : 1 ≤ q := Nat.one_le_two_pow
    have hpoly : 6 * (4 * q ^ 3 + 1) ≤ (3 * q + 3) * (3 * q + 2) * (3 * q + 1) := by
      nlinarith [sq_nonneg q]
    exact (Nat.mul_le_mul_left 6 (Nat.add_le_add_right hj_le 1)).trans hpoly
  obtain ⟨P, hP_ne, hprod_ne, _, hdeg_cube, hcell⟩ :=
    exists_dyadic_partition_pow 3 3 (by norm_num) (by norm_num) hchoose s A
  exact ⟨P, hP_ne, hprod_ne, by simpa using hdeg_cube, hcell⟩

/-- Three-dimensional iterated dyadic polynomial cell partitioning at degree scale `D`
(`2 ^ s ≤ D ^ 3`). -/
theorem dyadic_polynomial_cell_partition_fin_three_of_pow_le {s D : ℕ}
    (hsD : 2 ^ s ≤ D ^ 3) (A : Finset (Fin 3 → ℝ)) :
    ∃ P : Fin s → MvPolynomial (Fin 3) ℝ,
      (∀ j : Fin s, P j ≠ 0) ∧ (∏ j : Fin s, P j) ≠ 0 ∧
      (∏ j : Fin s, P j).totalDegree ≤ 15 * D ∧
      ∀ σ : Fin s → Bool,
        (A.filter fun x ↦ ∀ j : Fin s,
          if σ j then 0 < MvPolynomial.eval x (P j)
          else MvPolynomial.eval x (P j) < 0).card ≤ A.card / 2 ^ s := by
  classical
  obtain ⟨P, hP_ne, hprod_ne, hdeg_cube, hcell⟩ := dyadic_polynomial_cell_partition_fin_three s A
  have hcube : (∏ j : Fin s, P j).totalDegree ^ 3 ≤ (15 * D) ^ 3 :=
    hdeg_cube.trans ((Nat.mul_le_mul_left 3375 hsD).trans_eq (by ring))
  exact ⟨P, hP_ne, hprod_ne, (Nat.pow_le_pow_iff_left (by norm_num)).mp hcube, hcell⟩

/-! ### 5. Guth Variety Partitioning Specializations for Points and Lines -/

section VarietyPartitionHelpers

private noncomputable def pointVariety {d : ℕ} (p : Fin d → ℝ) : Set (Fin d → ℝ) :=
  TauCeti.affineZeroLocus (fun i : Fin d ↦ X i - C (p i))

private lemma pointVariety_eq_singleton {d : ℕ} (p : Fin d → ℝ) : pointVariety p = {p} := by
  ext y; rw [pointVariety, TauCeti.mem_affineZeroLocus]
  simp only [map_sub, eval_X, eval_C, sub_eq_zero, Set.mem_singleton_iff]
  exact funext_iff.symm

private lemma pointVariety_injective {d : ℕ} :
    Function.Injective (pointVariety (d := d)) := fun p₁ p₂ h ↦ by
  rw [pointVariety_eq_singleton, pointVariety_eq_singleton, Set.singleton_eq_singleton_iff] at h
  exact h

private lemma filter_card_le_ncard_image {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) (hf : Function.Injective f)
    (p : α → Prop) [DecidablePred p] (q : β → Prop)
    (hpq : ∀ a ∈ s, p a → q (f a)) :
    (s.filter p).card ≤ ({b ∈ (s.image f : Set β) | q b}).ncard := by
  have hsub : ((s.filter p).image f : Set β) ⊆ {b ∈ (s.image f : Set β) | q b} := by
    intro b hb; rw [Finset.mem_coe, Finset.mem_image] at hb
    obtain ⟨a, ha_filt, rfl⟩ := hb; obtain ⟨ha_s, ha_p⟩ := Finset.mem_filter.mp ha_filt
    exact ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem f ha_s), hpq a ha_s ha_p⟩
  rw [← Finset.card_image_of_injective (s.filter p) hf, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hsub ((Finset.finite_toSet (s.image f)).subset (Set.sep_subset _ _))

private lemma exists_line_equations_and_dim (ℓ : AffineSubspace ℝ (Fin 3 → ℝ))
    (hdim : Module.finrank ℝ ℓ.direction = 1) :
    TauCeti.semialgebraicDim (ℓ : Set (Fin 3 → ℝ)) ≤ (1 : WithBot ℕ∞) ∧
      ∃ f : Fin 2 → MvPolynomial (Fin 3) ℝ, (∀ i : Fin 2, (f i).totalDegree ≤ 1) ∧
        (ℓ : Set (Fin 3 → ℝ)) = TauCeti.affineZeroLocus f := by
  have hne : (ℓ : Set (Fin 3 → ℝ)).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hbot : ℓ = ⊥ := SetLike.coe_injective (by simp [hempty])
    rw [hbot, AffineSubspace.direction_bot, finrank_bot] at hdim; omega
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨⟨v, hv_mem⟩, hv_ne_sub, hv_span⟩ := finrank_eq_one_iff'.mp hdim
  have hv_ne : v ≠ 0 := fun hv0 ↦ hv_ne_sub (Subtype.ext hv0)
  have h_range : (ℓ : Set (Fin 3 → ℝ)) = Set.range (fun t : ℝ ↦ p₀ + t • v) := by
    ext y; constructor
    · intro hy; obtain ⟨t, ht⟩ := hv_span ⟨y -ᵥ p₀, AffineSubspace.vsub_mem_direction hy hp₀⟩
      have ht' : t • v = y - p₀ := by simpa [vsub_eq_sub] using congrArg Subtype.val ht
      exact ⟨t, by dsimp only; rw [ht', add_sub_cancel]⟩
    · rintro ⟨t, rfl⟩; simpa [vadd_eq_add, add_comm] using
        AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t hv_mem) hp₀
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
  have hsemidim : TauCeti.semialgebraicDim (ℓ : Set (Fin 3 → ℝ)) ≤ (1 : WithBot ℕ∞) := by
    let γ : (Fin 1 → ℝ) → (Fin 3 → ℝ) := fun u ↦ p₀ + u 0 • v
    let π : (Fin 3 → ℝ) → (Fin 1 → ℝ) := fun y _ ↦ (y i₀ - p₀ i₀) / v i₀
    have hleft : Function.LeftInverse π γ := fun u ↦ by
      ext k; obtain rfl : k = 0 := Subsingleton.elim k 0; dsimp only [π, γ]
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left,
        mul_div_cancel_right₀ _ hi₀]
    have hγ_emb : Topology.IsEmbedding γ := hleft.isEmbedding
      (continuous_pi fun _ ↦ (((continuous_apply i₀).sub continuous_const).div_const _))
      (continuous_const.add ((continuous_apply 0).smul continuous_const))
    have himg : (ℓ : Set (Fin 3 → ℝ)) = γ '' Set.univ := by
      rw [h_range]; ext y; simp only [Set.mem_range, Set.mem_image, Set.mem_univ, true_and, γ]
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨fun _ ↦ t, ht⟩, fun ⟨u, hu⟩ ↦ ⟨u 0, hu⟩⟩
    rw [himg, TauCeti.semialgebraicDim_image_of_isEmbedding hγ_emb Set.univ]
    exact TauCeti.semialgebraicDim_le Set.univ
  let f : Fin 2 → MvPolynomial (Fin 3) ℝ := fun m ↦
    C (v i₀) * (X (i₀.succAbove m) - C (p₀ (i₀.succAbove m))) -
      C (v (i₀.succAbove m)) * (X i₀ - C (p₀ i₀))
  refine ⟨hsemidim, f, fun m ↦ ?_, ?_⟩
  · have hlin : ∀ k : Fin 3, (X k - C (p₀ k) : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := fun k ↦
      (MvPolynomial.totalDegree_sub _ _).trans (max_le (MvPolynomial.totalDegree_X _).le (by simp))
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le
      ((MvPolynomial.totalDegree_mul _ _).trans (by simpa using hlin _))
      ((MvPolynomial.totalDegree_mul _ _).trans (by simpa using hlin _)))
  · rw [h_range]; ext y; rw [TauCeti.mem_affineZeroLocus]
    simp only [f, map_sub, map_mul, eval_C, eval_X, sub_eq_zero, Set.mem_range]
    constructor
    · rintro ⟨t, rfl⟩ m
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]; ring
    · intro hy; refine ⟨(y i₀ - p₀ i₀) / v i₀, funext fun k ↦ ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_ne k i₀ with rfl | hk_ne
      · rw [div_mul_cancel₀ _ hi₀, add_sub_cancel]
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hk_ne
        have hdiv : y (i₀.succAbove m) - p₀ (i₀.succAbove m) =
            (y i₀ - p₀ i₀) / v i₀ * v (i₀.succAbove m) := by
          rw [div_mul_eq_mul_div, eq_div_iff hi₀]; have hm := hy m; linarith
        linarith

end VarietyPartitionHelpers

/-- **Guth Polynomial Partitioning for Points in $\mathbb{R}^d$**. -/
theorem guth_point_polynomial_partitioning (d : ℕ) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧
      ∀ (P₀ : Finset (Fin d → ℝ)) (D : ℕ), 1 ≤ D →
        ∃ Q : MvPolynomial (Fin d) ℝ, Q ≠ 0 ∧ Q.totalDegree ≤ D ∧
          Nat.card (ConnectedComponents {y : Fin d → ℝ | MvPolynomial.eval y Q ≠ 0}) ≤
            2 * 3 ^ d * D ^ d ∧
          ∀ c : ConnectedComponents {y : Fin d → ℝ | MvPolynomial.eval y Q ≠ 0},
            let _ := Classical.decPred fun p : Fin d → ℝ ↦
              ∃ hp : MvPolynomial.eval p Q ≠ 0, ConnectedComponents.mk ⟨p, hp⟩ = c
            ((P₀.filter fun p ↦ ∃ hp : MvPolynomial.eval p Q ≠ 0,
              ConnectedComponents.mk ⟨p, hp⟩ = c).card : ℝ) ≤
              C₁ * (P₀.card : ℝ) / (D : ℝ) ^ d := by
  obtain ⟨C₁, hC₁, hpart⟩ :=
    PaperLib.MvPolynomial.guth_variety_polynomial_partitioning_with_component_bound d d 1
  refine ⟨C₁, hC₁, fun P₀ D hD ↦ ?_⟩
  let Γ : Finset (Set (Fin d → ℝ)) := P₀.image pointVariety
  have hΓ : ∀ V ∈ Γ, TauCeti.semialgebraicDim V ≤ ((0 : ℕ) : WithBot ℕ∞) ∧
      ∃ (r : ℕ) (f : Fin r → MvPolynomial (Fin d) ℝ),
        r ≤ d ∧ (∀ i, (f i).totalDegree ≤ 1) ∧ V = TauCeti.affineZeroLocus f := by
    intro V hV; obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hV
    exact ⟨by rw [pointVariety_eq_singleton, TauCeti.semialgebraicDim_singleton]; exact le_rfl,
      d, fun i ↦ X i - C (p i), le_rfl, fun i ↦
        (MvPolynomial.totalDegree_sub _ _).trans (max_le (MvPolynomial.totalDegree_X i).le
          (by simp)), rfl⟩
  obtain ⟨Q, hQ_ne, hQ_deg, _, hQ_comp, hQ_inc⟩ := hpart 0 (Nat.zero_le d) Γ hΓ D hD
  refine ⟨Q, hQ_ne, hQ_deg, hQ_comp, fun c ↦ ?_⟩
  let _ := Classical.decPred fun p : Fin d → ℝ ↦
    ∃ hp : MvPolynomial.eval p Q ≠ 0, ConnectedComponents.mk ⟨p, hp⟩ = c
  have hcard_le : ((P₀.filter fun p ↦ ∃ hp : MvPolynomial.eval p Q ≠ 0,
      ConnectedComponents.mk ⟨p, hp⟩ = c).card : ℝ) ≤
      (({V ∈ (Γ : Set (Set (Fin d → ℝ))) | ∃ (y : Fin d → ℝ) (hy : MvPolynomial.eval y Q ≠ 0),
        y ∈ V ∧ ConnectedComponents.mk ⟨y, hy⟩ = c}).ncard : ℝ) := by
    exact_mod_cast filter_card_le_ncard_image P₀ pointVariety pointVariety_injective
      (fun p ↦ ∃ hp : MvPolynomial.eval p Q ≠ 0, ConnectedComponents.mk ⟨p, hp⟩ = c)
      (fun V ↦ ∃ (y : Fin d → ℝ) (hy : MvPolynomial.eval y Q ≠ 0),
        y ∈ V ∧ ConnectedComponents.mk ⟨y, hy⟩ = c)
      fun p _ ⟨hp_ne, hp_c⟩ ↦ ⟨p, hp_ne, pointVariety_eq_singleton p ▸ Set.mem_singleton p, hp_c⟩
  have hinc := hQ_inc c
  rw [Finset.card_image_of_injective P₀ pointVariety_injective, Nat.sub_zero] at hinc
  exact hcard_le.trans hinc

/-- **Guth Polynomial Partitioning for Lines in $\mathbb{R}^3$**. -/
theorem guth_line_polynomial_partitioning_fin_three :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧
      ∀ (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))),
        (∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) →
        ∀ (D : ℕ), 1 ≤ D →
          ∃ Q : MvPolynomial (Fin 3) ℝ, Q ≠ 0 ∧ Q.totalDegree ≤ D ∧
            Nat.card (ConnectedComponents {y : Fin 3 → ℝ | MvPolynomial.eval y Q ≠ 0}) ≤
              54 * D ^ 3 ∧
            ∀ c : ConnectedComponents {y : Fin 3 → ℝ | MvPolynomial.eval y Q ≠ 0},
              let _ := Classical.decPred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
                ∃ y ∈ ℓ, ∃ hy : MvPolynomial.eval y Q ≠ 0, ConnectedComponents.mk ⟨y, hy⟩ = c
              ((L.filter fun ℓ ↦ ∃ y ∈ ℓ, ∃ hy : MvPolynomial.eval y Q ≠ 0,
                ConnectedComponents.mk ⟨y, hy⟩ = c).card : ℝ) ≤
                C₁ * (L.card : ℝ) / (D : ℝ) ^ 2 := by
  obtain ⟨C₁, hC₁, hpart⟩ :=
    PaperLib.MvPolynomial.guth_variety_polynomial_partitioning_with_component_bound 3 2 1
  refine ⟨C₁, hC₁, fun L hL D hD ↦ ?_⟩
  let toSet : AffineSubspace ℝ (Fin 3 → ℝ) → Set (Fin 3 → ℝ) := fun ℓ ↦ (ℓ : Set (Fin 3 → ℝ))
  let Γ : Finset (Set (Fin 3 → ℝ)) := L.image toSet
  have hΓ : ∀ V ∈ Γ, TauCeti.semialgebraicDim V ≤ ((1 : ℕ) : WithBot ℕ∞) ∧
      ∃ (r : ℕ) (f : Fin r → MvPolynomial (Fin 3) ℝ),
        r ≤ 2 ∧ (∀ i, (f i).totalDegree ≤ 1) ∧ V = TauCeti.affineZeroLocus f := by
    intro V hV; obtain ⟨ℓ, hℓ_mem, rfl⟩ := Finset.mem_image.mp hV
    obtain ⟨hdim_ℓ, f, hf_deg, hf_eq⟩ := exists_line_equations_and_dim ℓ (hL ℓ hℓ_mem)
    exact ⟨hdim_ℓ, 2, f, le_rfl, hf_deg, hf_eq⟩
  obtain ⟨Q, hQ_ne, hQ_deg, _, hQ_comp, hQ_inc⟩ := hpart 1 (by omega : 1 ≤ 3) Γ hΓ D hD
  refine ⟨Q, hQ_ne, hQ_deg, by simpa only [show 2 * 3 ^ 3 = 54 by norm_num] using hQ_comp,
    fun c ↦ ?_⟩
  let _ := Classical.decPred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
    ∃ y ∈ ℓ, ∃ hy : MvPolynomial.eval y Q ≠ 0, ConnectedComponents.mk ⟨y, hy⟩ = c
  have hcard_le : ((L.filter fun ℓ ↦ ∃ y ∈ ℓ, ∃ hy : MvPolynomial.eval y Q ≠ 0,
      ConnectedComponents.mk ⟨y, hy⟩ = c).card : ℝ) ≤
      (({V ∈ (Γ : Set (Set (Fin 3 → ℝ))) | ∃ (y : Fin 3 → ℝ) (hy : MvPolynomial.eval y Q ≠ 0),
        y ∈ V ∧ ConnectedComponents.mk ⟨y, hy⟩ = c}).ncard : ℝ) := by
    exact_mod_cast filter_card_le_ncard_image L toSet SetLike.coe_injective
      (fun ℓ ↦ ∃ y ∈ ℓ, ∃ hy : MvPolynomial.eval y Q ≠ 0, ConnectedComponents.mk ⟨y, hy⟩ = c)
      (fun V ↦ ∃ (y : Fin 3 → ℝ) (hy : MvPolynomial.eval y Q ≠ 0),
        y ∈ V ∧ ConnectedComponents.mk ⟨y, hy⟩ = c)
      fun _ _ ⟨y, hyℓ, hy_ne, hy_c⟩ ↦ ⟨y, hy_ne, hyℓ, hy_c⟩
  have hinc := hQ_inc c
  rw [Finset.card_image_of_injective L SetLike.coe_injective, show 3 - 1 = 2 by rfl] at hinc
  exact hcard_le.trans hinc

/-! ### 6. Non-Degenerate Witnesses and Sharpness Counterexamples -/

section WitnessHelpers

private lemma bisectsFiniteSet_pair_of_neg_pos {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    {p q : Fin d → ℝ} (hp : MvPolynomial.eval p P < 0) (hq : 0 < MvPolynomial.eval q P) :
    BisectsFiniteSet P ({p, q} : Finset (Fin d → ℝ)) := by
  have hpq : p ≠ q := fun h ↦ lt_asymm (h ▸ hp) hq
  rw [bisectsFiniteSet_iff, Finset.card_pair hpq]
  have hpos : ({p, q} : Finset (Fin d → ℝ)).filter (fun x ↦ 0 < MvPolynomial.eval x P) = {q} :=
    by simp only [Finset.filter_insert, Finset.filter_singleton, not_lt.mpr hp.le, hq, ↓reduceIte]
  have hneg : ({p, q} : Finset (Fin d → ℝ)).filter (fun x ↦ MvPolynomial.eval x P < 0) = {p} :=
    by simp only [Finset.filter_insert, Finset.filter_singleton, hp, not_lt.mpr hq.le,
      ↓reduceIte]; rfl
  rw [hpos, hneg, Finset.card_singleton, Finset.card_singleton]; omega

private lemma eval_eq_zero_of_bisectsFiniteSet_singleton {d : ℕ}
    {P : MvPolynomial (Fin d) ℝ} {p : Fin d → ℝ} (h : BisectsFiniteSet P {p}) :
    MvPolynomial.eval p P = 0 := by
  rw [bisectsFiniteSet_iff, Finset.card_singleton] at h; by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hfilt : ({p} : Finset (Fin d → ℝ)).filter (fun x ↦ MvPolynomial.eval x P < 0) = {p} :=
      by simp only [Finset.filter_singleton, hneg, ↓reduceIte]
    have h2 := h.2; rw [hfilt, Finset.card_singleton] at h2; omega
  · have hfilt : ({p} : Finset (Fin d → ℝ)).filter (fun x ↦ 0 < MvPolynomial.eval x P) = {p} :=
      by simp only [Finset.filter_singleton, hpos, ↓reduceIte]
    have h1 := h.1; rw [hfilt, Finset.card_singleton] at h1; omega

private lemma totalDegree_linear_sum_eq_one {d : ℕ} [NeZero d] (P : MvPolynomial (Fin d) ℝ)
    (hle : P.totalDegree ≤ 1) (hmem : (Finsupp.single 0 1 : Fin d →₀ ℕ) ∈ P.support) :
    P.totalDegree = 1 := le_antisymm hle
  ((show (Finsupp.single (0 : Fin d) 1).sum (fun _ k ↦ k) = 1 by simp) ▸
    MvPolynomial.le_totalDegree hmem)

private lemma single_ne_single_of_ne {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    (Finsupp.single i 1 : Fin d →₀ ℕ) ≠ Finsupp.single j 1 := fun h ↦
  absurd (by simpa using DFunLike.congr_fun h i) (by simp [hij.symm])

private lemma two_le_card_pair_of_ne {d : ℕ} {p q : Fin d → ℝ} {k : Fin d} (hk : p k ≠ q k) :
    2 ≤ ({p, q} : Finset (Fin d → ℝ)).card := by rw [Finset.card_pair fun h ↦ hk (congrFun h k)]

end WitnessHelpers

example :
    ∃ (S : Fin 2 → Finset (Fin 2 → ℝ)) (P : MvPolynomial (Fin 2) ℝ),
      (∀ i : Fin 2, 2 ≤ (S i).card) ∧
      P ≠ 0 ∧ P.totalDegree = 1 ∧ ∀ i : Fin 2, BisectsFiniteSet P (S i) := by
  let S : Fin 2 → Finset (Fin 2 → ℝ) := ![{![-1, 0], ![1, 0]}, {![0, -1], ![0, 1]}]
  let P : MvPolynomial (Fin 2) ℝ := X 0 + X 1
  refine ⟨S, P, fun i ↦ by fin_cases i <;>
      [exact two_le_card_pair_of_ne (k := 0) (by norm_num);
       exact two_le_card_pair_of_ne (k := 1) (by norm_num)],
    fun h0 ↦ by simpa [P] using congrArg (MvPolynomial.eval ![1, 0]) h0,
    totalDegree_linear_sum_eq_one P ((MvPolynomial.totalDegree_add _ _).trans
      (max_le (MvPolynomial.totalDegree_X 0).le (MvPolynomial.totalDegree_X 1).le)) (by
      rw [MvPolynomial.mem_support_iff]
      simp [P, MvPolynomial.coeff_X, single_ne_single_of_ne (by decide : (1 : Fin 2) ≠ 0)]),
    fun i ↦ by fin_cases i <;> exact bisectsFiniteSet_pair_of_neg_pos P (by simp [P]) (by simp [P])⟩

example :
    ∃ (S : Fin 3 → Finset (Fin 3 → ℝ)) (P : MvPolynomial (Fin 3) ℝ),
      (∀ i : Fin 3, 2 ≤ (S i).card) ∧
      P ≠ 0 ∧ P.totalDegree = 1 ∧ ∀ i : Fin 3, BisectsFiniteSet P (S i) := by
  let S : Fin 3 → Finset (Fin 3 → ℝ) :=
    ![{![-1, 0, 0], ![1, 0, 0]}, {![0, -1, 0], ![0, 1, 0]}, {![0, 0, -1], ![0, 0, 1]}]
  let P : MvPolynomial (Fin 3) ℝ := X 0 + X 1 + X 2
  refine ⟨S, P, fun i ↦ by fin_cases i <;>
      [exact two_le_card_pair_of_ne (k := 0) (by norm_num);
       exact two_le_card_pair_of_ne (k := 1) (by norm_num);
       exact two_le_card_pair_of_ne (k := 2) (by norm_num)],
    fun h0 ↦ by simpa [P] using congrArg (MvPolynomial.eval ![1, 0, 0]) h0,
    totalDegree_linear_sum_eq_one P ((MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_add _ _).trans
        (max_le (MvPolynomial.totalDegree_X 0).le (MvPolynomial.totalDegree_X 1).le))
      (MvPolynomial.totalDegree_X 2).le)) (by
      rw [MvPolynomial.mem_support_iff]
      simp [P, MvPolynomial.coeff_X, single_ne_single_of_ne (by decide : (1 : Fin 3) ≠ 0),
        single_ne_single_of_ne (by decide : (2 : Fin 3) ≠ 0)]),
    fun i ↦ by fin_cases i <;> exact bisectsFiniteSet_pair_of_neg_pos P (by simp [P]) (by simp [P])⟩

/-- Sharpness counterexample: three sets in `ℝ²` cannot always be bisected by a nonzero
polynomial of total degree at most `1`. -/
theorem not_stoneTukey_hamSandwich_too_many_sets :
    ¬ (∀ S : Fin 3 → Finset (Fin 2 → ℝ),
      ∃ P : MvPolynomial (Fin 2) ℝ,
        P ≠ 0 ∧ P.totalDegree ≤ 1 ∧ ∀ i : Fin 3, BisectsFiniteSet P (S i)) := by
  intro hall
  let S : Fin 3 → Finset (Fin 2 → ℝ) := ![{![0, 0]}, {![1, 0]}, {![0, 1]}]
  obtain ⟨P, hP_ne, hP_deg, hP_bis⟩ := hall S
  have hp0 := eval_eq_zero_of_bisectsFiniteSet_singleton (by simpa [S] using hP_bis 0)
  have hp1 := eval_eq_zero_of_bisectsFiniteSet_singleton (by simpa [S] using hP_bis 1)
  have hp2 := eval_eq_zero_of_bisectsFiniteSet_singleton (by simpa [S] using hP_bis 2)
  let Q : MvPolynomial (Fin 2) ℝ := C (P.coeff 0) +
    C (P.coeff (Finsupp.single 0 1)) * X 0 + C (P.coeff (Finsupp.single 1 1)) * X 1
  have hQ_deg : Q.totalDegree ≤ 1 := (MvPolynomial.totalDegree_add _ _).trans (max_le
    ((MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
      ((MvPolynomial.totalDegree_mul _ _).trans (by simp))))
    ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
  have hcoeff_deg : ∀ {R : MvPolynomial (Fin 2) ℝ} {m : Fin 2 →₀ ℕ},
      R.totalDegree ≤ 1 → 1 < m.sum (fun _ k ↦ k) → R.coeff m = 0 := fun {R m} hR hm ↦ by
    by_contra hne; have hle :=
      (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)).trans hR; omega
  have h01 := single_ne_single_of_ne (by decide : (0 : Fin 2) ≠ 1)
  have h0_0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
    have := DFunLike.congr_fun h 0; simp at this
  have h0_1 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
    have := DFunLike.congr_fun h 1; simp at this
  have hPQ : P = Q := by
    ext m; by_cases hm_deg : m.sum (fun _ k ↦ k) ≤ 1
    · have hsum_m : m 0 + m 1 ≤ 1 := by simpa [Finsupp.sum_fintype] using hm_deg
      rcases (by omega : m 0 = 0 ∨ m 0 = 1) with h0 | h0 <;>
        rcases (by omega : m 1 = 0 ∨ m 1 = 1) with h1 | h1
      · have : m = 0 := Finsupp.ext fun i ↦ by fin_cases i <;> simp [h0, h1]
        subst this; simp [Q, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, h0_0.symm, h0_1.symm]
      · have : m = Finsupp.single 1 1 := Finsupp.ext fun i ↦ by fin_cases i <;> simp [h0, h1]
        subst this; simp [Q, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, h01, h0_1]
      · have : m = Finsupp.single 0 1 := Finsupp.ext fun i ↦ by fin_cases i <;> simp [h0, h1]
        subst this; simp [Q, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, h01.symm, h0_0]
      · omega
    · rw [hcoeff_deg hP_deg (lt_of_not_ge hm_deg), hcoeff_deg hQ_deg (lt_of_not_ge hm_deg)]
  have ha0 : P.coeff 0 = 0 := by
    have h := congrArg (MvPolynomial.eval ![0, 0]) hPQ; simp [Q, hp0] at h; exact h.symm
  have ha1 : P.coeff (Finsupp.single 0 1) = 0 := by
    have h := congrArg (MvPolynomial.eval ![1, 0]) hPQ; simp [Q, hp1, ha0] at h; exact h.symm
  have ha2 : P.coeff (Finsupp.single 1 1) = 0 := by
    have h := congrArg (MvPolynomial.eval ![0, 1]) hPQ; simp [Q, hp2, ha0] at h; exact h.symm
  apply hP_ne; rw [hPQ]; simp [Q, ha0, ha1, ha2]

end PaperLib.PlanarIncidence.PolynomialPartitionCore
