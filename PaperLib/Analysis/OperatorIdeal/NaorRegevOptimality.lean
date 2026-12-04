module

public import PaperLib.Probability.Gaussian.KrivineScheme

import CslibFrontier.Foundations.Probability.Gaussian.Hermite
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Naor–Regev Optimality of Mixed Krivine Schemes and Grothendieck Lower Bounds

This module proves the Naor–Regev theorem that convex mixtures of finite-dimensional Krivine
Gaussian rounding schemes achieve the exact real Grothendieck constant `grothendieckConstant`,
deduces Grothendieck's classical lower bound `π / 2 ≤ grothendieckConstant`, and establishes the
general reduction from any universal affine `(b_1, b_3)` inequality across Krivine schemes to an
unconditional lower bound on `grothendieckConstant`.

## Main results

* `PaperLib.Grothendieck.pi_div_two_le_grothendieckConstant`: Grothendieck's classical lower
  bound `π / 2 ≤ grothendieckConstant`.
* `PaperLib.Grothendieck.hasSum_mixed_gaussianCorrCoeff`: Maclaurin expansion of a finite convex
  mixture of Gaussian correlation functions.
* `PaperLib.Grothendieck.exists_mixed_krivine_admissible_of_lt`: for every
  `0 < γ < π / (2 * grothendieckConstant)`, there exists a finite convex mixture of odd Gaussian
  sign schemes in a single dimension `k ≥ 1` that is strictly inverse-majorant admissible at `γ`.
* `PaperLib.Grothendieck.sInf_mixed_krivine_eq_grothendieckConstant`: the infimum of `π / (2 * γ)`
  over all finite mixed Krivine schemes equals `grothendieckConstant`.
* `PaperLib.Grothendieck.grothendieckConstant_ge_of_affine_coeff_bound`: if `λ ≥ 1 / 2` and every
  finite-dimensional Krivine scheme satisfies `b_3 ≥ (1 + λ) * b_1 - (λ + 5 / 6)`, then
  `π * (1 + λ) / (2 * (λ + 5 / 6)) ≤ grothendieckConstant`.

## References

* A. Grothendieck, *Résumé de la théorie métrique des produits tensoriels topologiques*,
  Bol. Soc. Mat. São Paulo 8 (1953), 1–79.
* A. Naor and O. Regev, *Krivine schemes are optimal*, Proc. Amer. Math. Soc. 142 (2014), no. 12,
  4315–4320.

## Tags

Grothendieck constant, Naor-Regev theorem, mixed Krivine scheme, Hahn-Banach separation
-/

public section

namespace PaperLib.Grothendieck

open MeasureTheory ProbabilityTheory Real Filter
open scoped Real InnerProductSpace Topology NNReal

/-! ### Naor–Regev optimality of mixed Krivine rounding and Grothendieck's `π / 2` bound -/

private def isLexPos {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) : Prop :=
  ∃ i : Fin k, 0 < x i ∧ ∀ j : Fin k, j < i → x j = 0

private lemma measurableSet_isLexPos (k : ℕ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin k) | isLexPos x} := by
  have heq : {x : EuclideanSpace ℝ (Fin k) | isLexPos x} =
      ⋃ i : Fin k, {x | 0 < x i} ∩ ⋂ j : {j : Fin k // j < i}, {x | x j.1 = 0} := by
    ext x; simp [isLexPos]
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦
    (measurableSet_lt measurable_const (EuclideanSpace.proj i).continuous.measurable).inter
      (MeasurableSet.iInter fun j ↦
        measurableSet_eq_fun (EuclideanSpace.proj j.1).continuous.measurable measurable_const)

private lemma isLexPos_trichotomy {k : ℕ} {x : EuclideanSpace ℝ (Fin k)} (hx : x ≠ 0) :
    (isLexPos x ∨ isLexPos (-x)) ∧ ¬ (isLexPos x ∧ isLexPos (-x)) := by
  constructor
  · classical
    have hne : (Finset.univ.filter fun i : Fin k ↦ x i ≠ 0).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hx; ext i
      by_contra hi
      have : i ∈ (∅ : Finset (Fin k)) := hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      exact Finset.notMem_empty i this
    let i₀ := Finset.min' _ hne
    have hi₀ : x i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have hmin : ∀ j < i₀, x j = 0 := fun j hj ↦ by
      by_contra hne_j
      exact not_le.mpr hj (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩))
    rcases hi₀.lt_or_gt with hneg | hpos
    · exact Or.inr ⟨i₀, by simp [hneg], fun j hj ↦ by simp [hmin j hj]⟩
    · exact Or.inl ⟨i₀, hpos, hmin⟩
  · rintro ⟨⟨i, hi, hmini⟩, ⟨j, hj, hminj⟩⟩
    simp only [PiLp.neg_apply, Left.neg_pos_iff, neg_eq_zero] at hj hminj
    rcases lt_trichotomy i j with hij | rfl | hji
    · linarith [hminj i hij]
    · linarith
    · linarith [hmini j hji]

private lemma exists_antipodal_sphere_partition (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r : ℕ) (rep : Fin r ⊕ Fin r → EuclideanSpace ℝ (Fin k))
      (D : Fin r ⊕ Fin r → Set (EuclideanSpace ℝ (Fin k))),
      let flip : Fin r ⊕ Fin r → Fin r ⊕ Fin r := Sum.elim Sum.inr Sum.inl
      (∀ a, MeasurableSet (D a)) ∧
      (∀ a, ‖rep a‖ = 1) ∧
      (∀ a, rep (flip a) = -rep a) ∧
      (∀ a x, -x ∈ D a ↔ x ∈ D (flip a)) ∧
      (∀ a x, x ∈ D a → ‖x - rep a‖ < 2 * δ) ∧
      (Pairwise fun a b ↦ Disjoint (D a) (D b)) ∧
      (∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ = 1 → ∃ a, x ∈ D a) := by
  classical
  let S : Set (EuclideanSpace ℝ (Fin k)) := Metric.sphere 0 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  obtain ⟨t, -, hcover⟩ := hS_comp.elim_nhds_subcover (fun x ↦ Metric.ball x δ)
    fun x _ ↦ Metric.ball_mem_nhds x hδ
  let M := t.card
  let pts : Fin M → EuclideanSpace ℝ (Fin k) := fun m ↦ (t.equivFin.symm m).1
  have hcover' : ∀ x ∈ S, ∃ m : Fin M, dist x (pts m) < δ := fun x hx ↦ by
    have hmem := hcover hx
    simp only [Set.mem_iUnion, Metric.mem_ball] at hmem
    rcases hmem with ⟨y, hy, hdist⟩
    exact ⟨t.equivFin ⟨y, hy⟩, by simp [pts, hdist]⟩
  let raw : Fin M → Set (EuclideanSpace ℝ (Fin k)) := fun m ↦
    {x | ‖x‖ = 1 ∧ isLexPos x ∧ dist x (pts m) < δ ∧ ∀ m' < m, ¬ dist x (pts m') < δ}
  have hraw_meas : ∀ m, MeasurableSet (raw m) := fun m ↦ by
    have heq : raw m = {x | ‖x‖ = 1} ∩ {x | isLexPos x} ∩ Metric.ball (pts m) δ ∩
        ⋂ m' : {m' : Fin M // m' < m}, (Metric.ball (pts m'.1) δ)ᶜ := by
      ext x; simp [raw, Metric.mem_ball, and_assoc]
    rw [heq]
    exact (((measurableSet_eq_fun continuous_norm.measurable measurable_const).inter
      (measurableSet_isLexPos k)).inter measurableSet_ball).inter
      (MeasurableSet.iInter fun _ ↦ measurableSet_ball.compl)
  let good : Finset (Fin M) := Finset.univ.filter fun m ↦ (raw m).Nonempty
  let r := good.card
  let idx : Fin r → Fin M := fun j ↦ (good.equivFin.symm j).1
  have hnonempty : ∀ j : Fin r, (raw (idx j)).Nonempty := fun j ↦
    (Finset.mem_filter.mp (good.equivFin.symm j).2).2
  let rep₀ : Fin r → EuclideanSpace ℝ (Fin k) := fun j ↦ (hnonempty j).some
  have hrep₀_mem : ∀ j, rep₀ j ∈ raw (idx j) := fun j ↦ (hnonempty j).some_mem
  let rep : Fin r ⊕ Fin r → EuclideanSpace ℝ (Fin k) := Sum.elim rep₀ (fun j ↦ -rep₀ j)
  let D : Fin r ⊕ Fin r → Set (EuclideanSpace ℝ (Fin k)) :=
    Sum.elim (fun j ↦ raw (idx j)) (fun j ↦ {x | -x ∈ raw (idx j)})
  have hidx_inj : Function.Injective idx := fun j₁ j₂ h ↦
    good.equivFin.symm.injective (Subtype.ext h)
  have hraw_disj : ∀ {m₁ m₂}, m₁ ≠ m₂ → Disjoint (raw m₁) (raw m₂) := fun {m₁ m₂} hne ↦ by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hx2.2.2.2 m₁ hlt hx1.2.2.1
    · exact hx1.2.2.2 m₂ hgt hx2.2.2.1
  have hpos_cover : ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ = 1 → isLexPos x →
      ∃ j : Fin r, x ∈ raw (idx j) := fun x hx hlex ↦ by
    have hne : (Finset.univ.filter fun m : Fin M ↦ dist x (pts m) < δ).Nonempty := by
      obtain ⟨m, hm⟩ := hcover' x (by simp [S, hx])
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩
    let m₀ := Finset.min' _ hne
    have hm₀_mem : x ∈ raw m₀ := ⟨hx, hlex,
      (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2,
      fun m' hm' hlt ↦ not_le.mpr hm'
        (Finset.min'_le _ m' (Finset.mem_filter.mpr ⟨Finset.mem_univ m', hlt⟩))⟩
    have hm₀_good : m₀ ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, ⟨x, hm₀_mem⟩⟩
    refine ⟨good.equivFin ⟨m₀, hm₀_good⟩, ?_⟩
    simpa [idx] using hm₀_mem
  refine ⟨r, rep, D, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (j | j)
    · exact hraw_meas (idx j)
    · exact measurable_neg (hraw_meas (idx j))
  · rintro (j | j)
    · exact (hrep₀_mem j).1
    · dsimp [rep]; rw [norm_neg]; exact (hrep₀_mem j).1
  · rintro (j | j) <;> simp [rep, neg_neg]
  · rintro (j | j) x
    · change -x ∈ raw (idx j) ↔ -x ∈ raw (idx j); rfl
    · change - -x ∈ raw (idx j) ↔ x ∈ raw (idx j); rw [neg_neg]
  · rintro (j | j) x hx
    · rw [← dist_eq_norm]
      calc dist x (rep₀ j) ≤ dist x (pts (idx j)) + dist (pts (idx j)) (rep₀ j) :=
            dist_triangle _ _ _
        _ < δ + δ := add_lt_add hx.2.2.1 (by rw [dist_comm]; exact (hrep₀_mem j).2.2.1)
        _ = 2 * δ := by ring
    · have h1 : ‖-x - rep₀ j‖ < 2 * δ := by
        rw [← dist_eq_norm]
        calc dist (-x) (rep₀ j) ≤ dist (-x) (pts (idx j)) + dist (pts (idx j)) (rep₀ j) :=
              dist_triangle _ _ _
          _ < δ + δ := add_lt_add hx.2.2.1 (by rw [dist_comm]; exact (hrep₀_mem j).2.2.1)
          _ = 2 * δ := by ring
      have heq : x - -rep₀ j = -(-x - rep₀ j) := by abel
      dsimp [rep]; rwa [heq, norm_neg]
  · intro a b hab
    rw [Set.disjoint_left]
    intro x hxa hxb
    have hxne : x ≠ 0 := by
      rintro rfl
      rcases a with j | j
      · have := hxa.1; norm_num at this
      · have := hxa.1; norm_num at this
    rcases a with j₁ | j₁ <;> rcases b with j₂ | j₂
    · have hne : j₁ ≠ j₂ := fun h ↦ hab (congrArg Sum.inl h)
      exact Set.disjoint_left.mp (hraw_disj (hidx_inj.ne hne)) hxa hxb
    · exact (isLexPos_trichotomy hxne).2 ⟨hxa.2.1, hxb.2.1⟩
    · exact (isLexPos_trichotomy hxne).2 ⟨hxb.2.1, hxa.2.1⟩
    · have hne : j₁ ≠ j₂ := fun h ↦ hab (congrArg Sum.inr h)
      exact Set.disjoint_left.mp (hraw_disj (hidx_inj.ne hne)) hxa hxb
  · intro x hx
    have hxne : x ≠ 0 := by rintro rfl; norm_num at hx
    rcases (isLexPos_trichotomy hxne).1 with hpos | hneg
    · obtain ⟨j, hj⟩ := hpos_cover x hx hpos
      exact ⟨Sum.inl j, hj⟩
    · obtain ⟨j, hj⟩ := hpos_cover (-x) (by simp [hx]) hneg
      exact ⟨Sum.inr j, hj⟩

private def oddSignOfBool {r : ℕ} (b : Fin r → Bool) : Fin r ⊕ Fin r → ℝ
  | Sum.inl j => if b j then 1 else -1
  | Sum.inr j => -(if b j then 1 else -1)

private lemma oddSignOfBool_isSignVec {r : ℕ} (b : Fin r → Bool) :
    IsSignVec (oddSignOfBool b) := fun a ↦ by
  rcases a with j | j <;> (dsimp [oddSignOfBool]; cases b j <;> simp)

private lemma oddSignOfBool_flip {r : ℕ} (b : Fin r → Bool) (a : Fin r ⊕ Fin r) :
    oddSignOfBool b (Sum.elim Sum.inr Sum.inl a) = -oddSignOfBool b a := by
  rcases a with j | j <;> simp [oddSignOfBool]

private lemma exists_odd_sign_mixture_eq_gram {k r : ℕ}
    (rep : Fin r ⊕ Fin r → EuclideanSpace ℝ (Fin k))
    (hnorm : ∀ a, ‖rep a‖ = 1)
    (hodd : ∀ a, rep (Sum.elim Sum.inr Sum.inl a) = -rep a) :
    ∃ (L : ℕ) (ε η : Fin L → Fin r ⊕ Fin r → ℝ) (w : Fin L → ℝ),
      (∀ ℓ, IsSignVec (ε ℓ)) ∧
      (∀ ℓ, IsSignVec (η ℓ)) ∧
      (∀ ℓ a, ε ℓ (Sum.elim Sum.inr Sum.inl a) = -ε ℓ a) ∧
      (∀ ℓ a, η ℓ (Sum.elim Sum.inr Sum.inl a) = -η ℓ a) ∧
      (∀ ℓ, 0 ≤ w ℓ) ∧
      (∑ ℓ, w ℓ = 1) ∧
      (∀ a₁ a₂, ∑ ℓ, w ℓ * (ε ℓ a₁ * η ℓ a₂) =
        grothendieckConstant⁻¹ * ⟪rep a₁, rep a₂⟫_ℝ) := by
  classical
  let I := Fin r ⊕ Fin r
  let flip : I → I := Sum.elim Sum.inr Sum.inl
  let E := EuclideanSpace ℝ (I × I)
  let rk : (Fin r → Bool) × (Fin r → Bool) → E := fun p ↦
    WithLp.toLp 2 fun q : I × I ↦ oddSignOfBool p.1 q.1 * oddSignOfBool p.2 q.2
  let S : Set E := Set.range rk
  have hS_fin : S.Finite := Set.finite_range rk
  let B : E := WithLp.toLp 2 fun q : I × I ↦ grothendieckConstant⁻¹ * ⟪rep q.1, rep q.2⟫_ℝ
  have hB_mem : B ∈ convexHull ℝ S := by
    by_contra hnot
    obtain ⟨φ, u, hlt, hgt⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ S) (hS_fin.isCompact_convexHull (𝕜 := ℝ)).isClosed hnot
    let eBasis : I × I → E :=
      fun q ↦ WithLp.toLp 2 fun q' : I × I ↦ if q' = q then (1 : ℝ) else 0
    let A : Matrix I I ℝ := Matrix.of fun a₁ a₂ ↦ φ (eBasis (a₁, a₂))
    have hφ_apply : ∀ M : E, φ M = ∑ a₁ : I, ∑ a₂ : I, A a₁ a₂ * M (a₁, a₂) := fun M ↦ by
      have hM : M = ∑ q : I × I, M.ofLp q • eBasis q := by
        apply PiLp.ext; intro q
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        change M.ofLp q = ∑ q' : I × I, M.ofLp q' * (if q = q' then (1 : ℝ) else 0)
        simp
      conv_lhs => rw [hM]
      rw [map_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]; rfl
    have hzero_mem : (0 : E) ∈ convexHull ℝ S := by
      let b₀ : Fin r → Bool := fun _ ↦ true
      let b₁ : Fin r → Bool := fun _ ↦ false
      have hneg : oddSignOfBool b₁ = -oddSignOfBool b₀ := by
        ext (j | j) <;> simp [oddSignOfBool, b₀, b₁]
      have hmid : (1 / 2 : ℝ) • rk (b₀, b₀) + (1 / 2 : ℝ) • rk (b₀, b₁) = 0 := by
        apply PiLp.ext; intro q
        change (1 / 2 : ℝ) * (oddSignOfBool b₀ q.1 * oddSignOfBool b₀ q.2) +
          (1 / 2 : ℝ) * (oddSignOfBool b₀ q.1 * oddSignOfBool b₁ q.2) = 0
        rw [hneg, Pi.neg_apply]; ring
      rw [← hmid]
      exact (convex_convexHull ℝ S) (subset_convexHull ℝ S ⟨(b₀, b₀), rfl⟩)
        (subset_convexHull ℝ S ⟨(b₀, b₁), rfl⟩) (by norm_num) (by norm_num) (by norm_num)
    have : 0 < u := by simpa using hlt 0 hzero_mem
    let Asym : Matrix I I ℝ := Matrix.of fun a₁ a₂ ↦
      (A a₁ a₂ - A (flip a₁) a₂ - A a₁ (flip a₂) + A (flip a₁) (flip a₂)) / 4
    have hflip_inv : Function.Involutive flip := by rintro (j | j) <;> rfl
    have hflip_sum : ∀ g : I → ℝ, ∑ a : I, g (flip a) = ∑ a : I, g a :=
      fun g ↦ Equiv.sum_comp (Function.Involutive.toPerm flip hflip_inv) g
    -- Every odd `[-1, 1]` vector is a convex combination of `oddSignOfBool b`.
    have hodd_conv : ∀ x : I → ℝ, (∀ a, |x a| ≤ 1) → (∀ a, x (flip a) = -x a) →
        ∃ wx : (Fin r → Bool) → ℝ, (∀ b, 0 ≤ wx b) ∧ ∑ b, wx b = 1 ∧
          ∀ a, ∑ b, wx b * oddSignOfBool b a = x a := fun x hx hxo ↦ by
      let p : Fin r → Bool → ℝ := fun j b ↦
        if b then (1 + x (Sum.inl j)) / 2 else (1 - x (Sum.inl j)) / 2
      have hp_nn : ∀ j b, 0 ≤ p j b := fun j b ↦ by
        have := abs_le.mp (hx (Sum.inl j)); cases b <;> dsimp [p] <;> linarith
      have hp_sum : ∀ j, p j true + p j false = 1 := fun j ↦ by dsimp [p]; ring
      refine ⟨fun b ↦ ∏ j, p j (b j), fun b ↦ Finset.prod_nonneg fun j _ ↦ hp_nn j (b j), ?_, ?_⟩
      · rw [← Fintype.prod_sum p]; simp_rw [Fintype.sum_bool, hp_sum]; simp
      · have hinl : ∀ j : Fin r,
            ∑ b : Fin r → Bool, (∏ j', p j' (b j')) * (if b j then (1 : ℝ) else -1) =
              x (Sum.inl j) := fun j ↦ by
          let q : Fin r → Bool → ℝ := fun j' bv ↦
            if j' = j then p j' bv * (if bv then 1 else -1) else p j' bv
          have hrew : ∀ b : Fin r → Bool,
              (∏ j', p j' (b j')) * (if b j then (1 : ℝ) else -1) = ∏ j', q j' (b j') := fun b ↦ by
            rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
              ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
            have hr : ∏ j' ∈ Finset.univ.erase j, q j' (b j') =
                ∏ j' ∈ Finset.univ.erase j, p j' (b j') :=
              Finset.prod_congr rfl fun j' hj' ↦ by simp [q, Finset.ne_of_mem_erase hj']
            rw [hr, mul_assoc]; simp [q]
          simp_rw [hrew]
          rw [← Fintype.prod_sum q, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
          have hr : ∏ j' ∈ Finset.univ.erase j, ∑ bv : Bool, q j' bv = 1 :=
            Finset.prod_eq_one fun j' hj' ↦ by
              rw [Fintype.sum_bool]; simp [q, Finset.ne_of_mem_erase hj', hp_sum j']
          rw [hr, one_mul, Fintype.sum_bool]; dsimp [q, p]; simp; ring
        rintro (j | j)
        · exact hinl j
        · simp_rw [oddSignOfBool, mul_neg, Finset.sum_neg_distrib, hinl j]
          exact (hxo (Sum.inl j)).symm
    have hsign_le : signOpt Asym ≤ u := by
      rw [signOpt_le_iff]
      intro x y hx hy
      have hsigned : ∀ y' : I → ℝ, IsSignVec y' →
          ∑ a₁, ∑ a₂, Asym a₁ a₂ * (x a₁ * y' a₂) ≤ u := fun y' hy' ↦ by
        let xo : I → ℝ := fun a ↦ (x a - x (flip a)) / 2
        let yo : I → ℝ := fun a ↦ (y' a - y' (flip a)) / 2
        have hxo_le : ∀ a, |xo a| ≤ 1 := fun a ↦ by
          have h1 := abs_le.mp (hx.abs_eq_one a).le
          have h2 := abs_le.mp (hx.abs_eq_one (flip a)).le
          exact abs_le.mpr ⟨by dsimp [xo]; linarith, by dsimp [xo]; linarith⟩
        have hyo_le : ∀ a, |yo a| ≤ 1 := fun a ↦ by
          have h1 := abs_le.mp (hy'.abs_eq_one a).le
          have h2 := abs_le.mp (hy'.abs_eq_one (flip a)).le
          exact abs_le.mpr ⟨by dsimp [yo]; linarith, by dsimp [yo]; linarith⟩
        obtain ⟨wx, hwx_nn, hwx_sum, hwx_eq⟩ :=
          hodd_conv xo hxo_le fun a ↦ by dsimp [xo]; rw [hflip_inv a]; ring
        obtain ⟨wy, hwy_nn, hwy_sum, hwy_eq⟩ :=
          hodd_conv yo hyo_le fun a ↦ by dsimp [yo]; rw [hflip_inv a]; ring
        have hsym_eq : ∑ a₁, ∑ a₂, Asym a₁ a₂ * (x a₁ * y' a₂) =
            ∑ a₁, ∑ a₂, A a₁ a₂ * (xo a₁ * yo a₂) := by
          have h1 : ∑ a₁, ∑ a₂, A (flip a₁) a₂ * (x a₁ * y' a₂) =
              ∑ a₁, ∑ a₂, A a₁ a₂ * (x (flip a₁) * y' a₂) := by
            rw [← hflip_sum]; exact Finset.sum_congr rfl fun a₁ _ ↦ by
              simp_rw [hflip_inv a₁]
          have h2 : ∑ a₁, ∑ a₂, A a₁ (flip a₂) * (x a₁ * y' a₂) =
              ∑ a₁, ∑ a₂, A a₁ a₂ * (x a₁ * y' (flip a₂)) :=
            Finset.sum_congr rfl fun a₁ _ ↦ by
              rw [← hflip_sum]; exact Finset.sum_congr rfl fun a₂ _ ↦ by simp_rw [hflip_inv a₂]
          have h3 : ∑ a₁, ∑ a₂, A (flip a₁) (flip a₂) * (x a₁ * y' a₂) =
              ∑ a₁, ∑ a₂, A a₁ a₂ * (x (flip a₁) * y' (flip a₂)) := by
            rw [← hflip_sum]; refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
            rw [← hflip_sum]; exact Finset.sum_congr rfl fun a₂ _ ↦ by
              simp_rw [hflip_inv a₁, hflip_inv a₂]
          have hexpL : ∑ a₁, ∑ a₂, Asym a₁ a₂ * (x a₁ * y' a₂) =
              ((∑ a₁, ∑ a₂, A a₁ a₂ * (x a₁ * y' a₂)) -
                (∑ a₁, ∑ a₂, A (flip a₁) a₂ * (x a₁ * y' a₂)) -
                (∑ a₁, ∑ a₂, A a₁ (flip a₂) * (x a₁ * y' a₂)) +
                (∑ a₁, ∑ a₂, A (flip a₁) (flip a₂) * (x a₁ * y' a₂))) / 4 := by
            simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
            exact Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ by
              dsimp [Asym]; ring
          rw [hexpL, h1, h2, h3]
          simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ by
            dsimp [xo, yo]; ring
        let M : E := ∑ p : (Fin r → Bool) × (Fin r → Bool), (wx p.1 * wy p.2) • rk p
        have hM_coord : ∀ a₁ a₂, M (a₁, a₂) = xo a₁ * yo a₂ := fun a₁ a₂ ↦ by
          have hsum_ap : M.ofLp (a₁, a₂) = ∑ p : (Fin r → Bool) × (Fin r → Bool),
              (wx p.1 * wy p.2) * (oddSignOfBool p.1 a₁ * oddSignOfBool p.2 a₂) := by
            dsimp [M]; rw [WithLp.ofLp_sum, Finset.sum_apply]; rfl
          rw [hsum_ap]
          rw [Fintype.sum_prod_type, ← hwx_eq a₁, ← hwy_eq a₂, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b₁ _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b₂ _ ↦ by ring
        have hM_mem : M ∈ convexHull ℝ S := by
          refine (convex_convexHull ℝ S).sum_mem
            (fun p _ ↦ mul_nonneg (hwx_nn p.1) (hwy_nn p.2)) ?_
            (fun p _ ↦ subset_convexHull ℝ S ⟨p, rfl⟩)
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, hwy_sum, mul_one, hwx_sum]
        rw [hsym_eq]
        have hφM : φ M = ∑ a₁, ∑ a₂, A a₁ a₂ * (xo a₁ * yo a₂) := by
          rw [hφ_apply]; simp_rw [hM_coord]
        exact (hφM ▸ hlt M hM_mem).le
      rcases le_total 0 (∑ a₁, ∑ a₂, Asym a₁ a₂ * (x a₁ * y a₂)) with hp | hn
      · rw [abs_of_nonneg hp]; exact hsigned y hy
      · rw [abs_of_nonpos hn]
        simpa [mul_neg, Finset.sum_neg_distrib] using hsigned (-y) hy.neg
    have hB_eq : φ B = grothendieckConstant⁻¹ * ∑ a₁, ∑ a₂, Asym a₁ a₂ * ⟪rep a₁, rep a₂⟫_ℝ := by
      rw [hφ_apply]
      have hBodd1 : ∀ a₁ a₂, B (flip a₁, a₂) = -B (a₁, a₂) := fun a₁ a₂ ↦ by
        change grothendieckConstant⁻¹ * ⟪rep (flip a₁), rep a₂⟫_ℝ = _
        rw [hodd a₁, inner_neg_left, mul_neg]
      have hBodd2 : ∀ a₁ a₂, B (a₁, flip a₂) = -B (a₁, a₂) := fun a₁ a₂ ↦ by
        change grothendieckConstant⁻¹ * ⟪rep a₁, rep (flip a₂)⟫_ℝ = _
        rw [hodd a₂, inner_neg_right, mul_neg]
      have h1 : ∑ a₁, ∑ a₂, A (flip a₁) a₂ * B (a₁, a₂) = -∑ a₁, ∑ a₂, A a₁ a₂ * B (a₁, a₂) := by
        rw [← hflip_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun a₁ _ ↦ by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun a₂ _ ↦ by rw [hflip_inv a₁, hBodd1, mul_neg]
      have h2 : ∑ a₁, ∑ a₂, A a₁ (flip a₂) * B (a₁, a₂) = -∑ a₁, ∑ a₂, A a₁ a₂ * B (a₁, a₂) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun a₁ _ ↦ by
          rw [← hflip_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun a₂ _ ↦ by rw [hflip_inv a₂, hBodd2, mul_neg]
      have h3 : ∑ a₁, ∑ a₂, A (flip a₁) (flip a₂) * B (a₁, a₂) =
          ∑ a₁, ∑ a₂, A a₁ a₂ * B (a₁, a₂) := by
        rw [← hflip_sum]; refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
        rw [← hflip_sum]; refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
        rw [hflip_inv a₁, hflip_inv a₂, hBodd1, hBodd2, neg_neg]
      have hsym : ∑ a₁, ∑ a₂, Asym a₁ a₂ * B (a₁, a₂) = ∑ a₁, ∑ a₂, A a₁ a₂ * B (a₁, a₂) := by
        have hexp : ∑ a₁, ∑ a₂, Asym a₁ a₂ * B (a₁, a₂) =
            ((∑ a₁, ∑ a₂, A a₁ a₂ * B (a₁, a₂)) -
              (∑ a₁, ∑ a₂, A (flip a₁) a₂ * B (a₁, a₂)) -
              (∑ a₁, ∑ a₂, A a₁ (flip a₂) * B (a₁, a₂)) +
              (∑ a₁, ∑ a₂, A (flip a₁) (flip a₂) * B (a₁, a₂))) / 4 := by
          simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ by
            dsimp [Asym]; ring
        rw [hexp, h1, h2, h3]; ring
      rw [← hsym, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a₁ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a₂ _ ↦ by
          change Asym a₁ a₂ * (grothendieckConstant⁻¹ * ⟪rep a₁, rep a₂⟫_ℝ) = _; ring
    have hhilb : u < grothendieckConstant⁻¹ * hilbertOpt Asym := by
      refine hgt.trans_le ?_
      rw [hB_eq]
      exact mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (abs_sum_inner_euclidean_le_hilbertOpt Asym hnorm hnorm))
        (inv_nonneg.mpr grothendieckConstant_pos.le)
    have hcontra : grothendieckConstant * signOpt Asym < hilbertOpt Asym := by
      have h1 : grothendieckConstant * u < hilbertOpt Asym := by
        have := mul_lt_mul_of_pos_left hhilb grothendieckConstant_pos
        rwa [mul_inv_cancel_left₀ grothendieckConstant_pos.ne'] at this
      exact (mul_le_mul_of_nonneg_left hsign_le grothendieckConstant_pos.le).trans_lt h1
    exact not_le.mpr hcontra (hilbertOpt_le_grothendieckConstant_mul_signOpt Asym)
  -- Unpack `B ∈ convexHull ℝ S` into an explicit finite convex combination.
  rw [hS_fin.convexHull_eq] at hB_mem
  rcases hB_mem with ⟨wS, hwS_nn, hwS_sum, hwS_cm⟩
  rw [Finset.centerMass_eq_of_sum_1 _ id hwS_sum] at hwS_cm
  let L := hS_fin.toFinset.card
  let eL : Fin L ≃ {y // y ∈ hS_fin.toFinset} := hS_fin.toFinset.equivFin.symm
  have hmemS : ∀ ℓ : Fin L, ∃ p : (Fin r → Bool) × (Fin r → Bool), rk p = (eL ℓ).1 := fun ℓ ↦
    hS_fin.mem_toFinset.mp (eL ℓ).2
  let pick : Fin L → (Fin r → Bool) × (Fin r → Bool) := fun ℓ ↦ Classical.choose (hmemS ℓ)
  have hpick : ∀ ℓ, rk (pick ℓ) = (eL ℓ).1 := fun ℓ ↦ Classical.choose_spec (hmemS ℓ)
  refine ⟨L, fun ℓ ↦ oddSignOfBool (pick ℓ).1, fun ℓ ↦ oddSignOfBool (pick ℓ).2,
    fun ℓ ↦ wS (eL ℓ).1,
    fun ℓ ↦ oddSignOfBool_isSignVec _, fun ℓ ↦ oddSignOfBool_isSignVec _,
    fun ℓ ↦ oddSignOfBool_flip _, fun ℓ ↦ oddSignOfBool_flip _,
    fun ℓ ↦ hwS_nn _ (hS_fin.mem_toFinset.mp (eL ℓ).2), ?_, fun a₁ a₂ ↦ ?_⟩
  · rw [← hwS_sum, ← Finset.sum_attach hS_fin.toFinset]
    exact eL.sum_comp (fun y : {y // y ∈ hS_fin.toFinset} ↦ wS y.1)
  · have hcoord : (∑ y ∈ hS_fin.toFinset, wS y * y.ofLp (a₁, a₂)) =
        grothendieckConstant⁻¹ * ⟪rep a₁, rep a₂⟫_ℝ := by
      have h1 := congr_fun (congrArg WithLp.ofLp hwS_cm) (a₁, a₂)
      rw [WithLp.ofLp_sum, Finset.sum_apply] at h1
      exact h1
    rw [← hcoord, ← Finset.sum_attach hS_fin.toFinset]
    refine (Finset.sum_congr rfl fun ℓ _ ↦ show wS (eL ℓ).1 * (oddSignOfBool (pick ℓ).1 a₁ *
        oddSignOfBool (pick ℓ).2 a₂) = wS (eL ℓ).1 * (eL ℓ).1.ofLp (a₁, a₂) by
      rw [← hpick ℓ]).trans
      (eL.sum_comp fun y : {y // y ∈ hS_fin.toFinset} ↦ wS y.1 * y.1.ofLp (a₁, a₂))

private lemma gaussian_norm_first_moment_sq_ge (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) ^ 2 / ((k : ℝ) + 2) ≤
      (∫ x : Fin k → ℝ, ‖WithLp.toLp 2 x‖ ∂stdGaussianPi k) ^ 2 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hcoord_mp : ∀ i : Fin k, MeasurePreserving (fun x : Fin k → ℝ ↦ x i)
      (stdGaussianPi k) (gaussianReal 0 1) :=
    fun i ↦ measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1) i
  have hcoord_lp : ∀ i : Fin k, MemLp (fun x : Fin k → ℝ ↦ x i) 2 (stdGaussianPi k) := fun i ↦
    (memLp_multiHermite (Pi.single i (1 : ℕ))).ae_eq
      (Eventually.of_forall (multiHermite_single_one i))
  have hcoord_sq_int : ∀ i : Fin k, Integrable (fun x : Fin k → ℝ ↦ x i ^ 2) (stdGaussianPi k) :=
    fun i ↦ (hcoord_lp i).integrable_sq
  have hcoord_4_int : ∀ i : Fin k, Integrable (fun x : Fin k → ℝ ↦ x i ^ 4) (stdGaussianPi k) :=
    fun i ↦ by
      have hdom1 : Integrable (fun s : ℝ ↦ 2 + 4 * normalizedHermite 2 s ^ 2) (gaussianReal 0 1) :=
        (integrable_const 2).add (((memLp_normalizedHermite 2).integrable_sq).const_mul 4)
      have h4_1 : Integrable (fun s : ℝ ↦ s ^ 4) (gaussianReal 0 1) :=
        hdom1.mono' (continuous_pow 4).aestronglyMeasurable (Eventually.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), normalizedHermite_two,
            div_pow, Real.sq_sqrt two_pos.le]
          linarith [sq_nonneg (s ^ 2 - 2)])
      rw [← (hcoord_mp i).map_eq] at h4_1
      exact h4_1.comp_measurable (measurable_pi_apply i)
  have hcoord_sq : ∀ i : Fin k, ∫ x : Fin k → ℝ, x i ^ 2 ∂stdGaussianPi k = 1 := fun i ↦
    (integral_map (measurable_pi_apply i).aemeasurable
      (continuous_pow 2).aestronglyMeasurable).symm.trans
      (by rw [(hcoord_mp i).map_eq, integral_sq_gaussianReal])
  have hcoord_4 : ∀ i : Fin k, ∫ x : Fin k → ℝ, x i ^ 4 ∂stdGaussianPi k = 3 := fun i ↦
    (integral_map (measurable_pi_apply i).aemeasurable
      (continuous_pow 4).aestronglyMeasurable).symm.trans
      (by rw [(hcoord_mp i).map_eq, integral_pow_four_gaussianReal])
  have hpair_sq : ∀ i j : Fin k, i ≠ j →
      ∫ x : Fin k → ℝ, x i ^ 2 * x j ^ 2 ∂stdGaussianPi k = 1 := fun i j hij ↦ by
    have hlaw : (stdGaussianPi k).map (fun x : Fin k → ℝ ↦ (x i, x j)) =
        (gaussianReal 0 1).prod (gaussianReal 0 1) := by
      have hmp := measurePreserving_toLp_pi_gaussianReal (Fin k)
      let ei : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single i 1
      let ej : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single j 1
      have horth : ⟪ei, ej⟫_ℝ = 0 := by simp [ei, ej, hij]
      have h := stdGaussian_map_inner_prod horth
      have hei : ‖ei‖₊ ^ 2 = (1 : ℝ≥0) := by ext; simp [ei]
      have hej : ‖ej‖₊ ^ 2 = (1 : ℝ≥0) := by ext; simp [ej]
      rw [hei, hej] at h
      have hfn : (fun x : Fin k → ℝ ↦ (x i, x j)) =
          (fun y : EuclideanSpace ℝ (Fin k) ↦ (⟪ei, y⟫_ℝ, ⟪ej, y⟫_ℝ)) ∘ WithLp.toLp 2 := by
        ext x <;> simp [ei, ej]
      rw [hfn, ← Measure.map_map (μ := stdGaussianPi k)
        (g := fun y : EuclideanSpace ℝ (Fin k) ↦ (⟪ei, y⟫_ℝ, ⟪ej, y⟫_ℝ)) (f := WithLp.toLp 2)
        ((continuous_const.inner continuous_id).prodMk
          (continuous_const.inner continuous_id)).measurable
        (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin k ↦ ℝ)).measurable, hmp.map_eq, h]
    calc ∫ x : Fin k → ℝ, x i ^ 2 * x j ^ 2 ∂stdGaussianPi k
        = ∫ p : ℝ × ℝ, p.1 ^ 2 * p.2 ^ 2 ∂((stdGaussianPi k).map fun x ↦ (x i, x j)) :=
          (integral_map (μ := stdGaussianPi k) (φ := fun x : Fin k → ℝ ↦ (x i, x j))
            (f := fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2 ^ 2)
            ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable
            ((continuous_fst.pow 2).mul (continuous_snd.pow 2)).aestronglyMeasurable).symm
      _ = (∫ s : ℝ, s ^ 2 ∂gaussianReal 0 1) * (∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1) := by
          rw [hlaw]; exact integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
            (fun s : ℝ ↦ s ^ 2) (fun t : ℝ ↦ t ^ 2)
      _ = 1 := by
          rw [integral_sq_gaussianReal, mul_one]
  have hpair_int : ∀ i j : Fin k,
      Integrable (fun x : Fin k → ℝ ↦ x i ^ 2 * x j ^ 2) (stdGaussianPi k) := fun i j ↦
    ((hcoord_4_int i).add (hcoord_4_int j)).mono'
      (((continuous_apply i).pow 2).mul ((continuous_apply j).pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        change ‖x i ^ 2 * x j ^ 2‖ ≤ x i ^ 4 + x j ^ 4
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        nlinarith [sq_nonneg (x i ^ 2 - x j ^ 2)])
  let R : (Fin k → ℝ) → ℝ := fun x ↦ ‖WithLp.toLp 2 x‖
  have hR_cont : Continuous R :=
    continuous_norm.comp (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin k ↦ ℝ))
  have hR2_eq : ∀ x, R x ^ 2 = ∑ i : Fin k, x i ^ 2 := fun x ↦ by
    simp [R, EuclideanSpace.norm_sq_eq]
  have hR4_eq : ∀ x, R x ^ 4 = ∑ i : Fin k, ∑ j : Fin k, x i ^ 2 * x j ^ 2 := fun x ↦ by
    calc R x ^ 4 = (R x ^ 2) ^ 2 := by ring
      _ = (∑ i : Fin k, x i ^ 2) * (∑ j : Fin k, x j ^ 2) := by rw [hR2_eq, sq]
      _ = _ := by simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hR2_int : Integrable (fun x ↦ R x ^ 2) (stdGaussianPi k) := by
    simp_rw [hR2_eq]; exact integrable_finsetSum _ fun i _ ↦ hcoord_sq_int i
  have hR4_int : Integrable (fun x ↦ R x ^ 4) (stdGaussianPi k) := by
    simp_rw [hR4_eq]
    exact integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hpair_int i j
  have hR1_int : Integrable R (stdGaussianPi k) :=
    ((integrable_const (1 : ℝ)).add hR2_int).mono' hR_cont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        change ‖R x‖ ≤ 1 + R x ^ 2
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        nlinarith [sq_nonneg (R x - 1)])
  have hER2 : ∫ x, R x ^ 2 ∂stdGaussianPi k = k := by
    simp_rw [hR2_eq]
    rw [integral_finsetSum _ fun i _ ↦ hcoord_sq_int i]
    simp [hcoord_sq]
  have hER4 : ∫ x, R x ^ 4 ∂stdGaussianPi k = (k : ℝ) * ((k : ℝ) + 2) := by
    classical
    simp_rw [hR4_eq]
    rw [integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hpair_int i j]
    have hrow : ∀ i : Fin k, ∫ x, (∑ j : Fin k, x i ^ 2 * x j ^ 2) ∂stdGaussianPi k =
        (k : ℝ) + 2 := fun i ↦ by
      rw [integral_finsetSum _ fun j _ ↦ hpair_int i j,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag : ∫ x, x i ^ 2 * x i ^ 2 ∂stdGaussianPi k = 3 := by
        simpa [show ∀ x : Fin k → ℝ, x i ^ 2 * x i ^ 2 = x i ^ 4 from fun _ ↦ by ring]
          using hcoord_4 i
      have hoff : ∑ j ∈ Finset.univ.erase i, ∫ x, x i ^ 2 * x j ^ 2 ∂stdGaussianPi k =
          (k : ℝ) - 1 := by
        have hc : ∀ j ∈ Finset.univ.erase i, ∫ x, x i ^ 2 * x j ^ 2 ∂stdGaussianPi k = 1 :=
          fun j hj ↦ hpair_sq i j (Finset.ne_of_mem_erase hj).symm
        rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hk, Nat.cast_one]
      linarith
    simp_rw [hrow]; simp; ring
  have hER1_pos : 0 < ∫ x, R x ∂stdGaussianPi k := by
    let i₀ : Fin k := ⟨0, by omega⟩
    have hcoord_le : ∀ x : Fin k → ℝ, |x i₀| ≤ R x := fun x ↦ by
      rw [← Real.sqrt_sq_eq_abs]
      refine (Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j))
        (Finset.mem_univ i₀))).trans_eq ?_
      rw [← hR2_eq, Real.sqrt_sq (norm_nonneg _)]
    have hle : ∫ x, |x i₀| ∂stdGaussianPi k ≤ ∫ x, R x ∂stdGaussianPi k :=
      integral_mono (hR1_int.mono' (continuous_abs.comp (continuous_apply i₀)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hcoord_le x))
        hR1_int hcoord_le
    have hval : ∫ x, |x i₀| ∂stdGaussianPi k = √(2 / Real.pi) :=
      (integral_map (measurable_pi_apply i₀).aemeasurable
        continuous_abs.aestronglyMeasurable).symm.trans
        (by rw [(hcoord_mp i₀).map_eq, integral_abs_stdGaussian])
    linarith [show 0 < √(2 / Real.pi) by positivity]
  -- Pointwise polynomial Young inequality: `3 * a^2 * t^2 ≤ 2 * a^3 * t + t^4` for all `a, t ≥ 0`.
  set m₁ := ∫ x, R x ∂stdGaussianPi k
  set m₄ := (k : ℝ) * ((k : ℝ) + 2)
  have hm₄_pos : 0 < m₄ := by positivity
  let a : ℝ := (m₄ / m₁) ^ ((1 : ℝ) / 3)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (div_pos hm₄_pos hER1_pos) _
  have ha_cube : a ^ 3 = m₄ / m₁ := by
    rw [← Real.rpow_natCast a 3, ← Real.rpow_mul (div_pos hm₄_pos hER1_pos).le]
    norm_num
  have hyoung : 3 * a ^ 2 * (k : ℝ) ≤ 2 * a ^ 3 * m₁ + m₄ := by
    rw [← hER2, ← hER4]
    have hle : ∫ x, 3 * a ^ 2 * R x ^ 2 ∂stdGaussianPi k ≤
        ∫ x, (2 * a ^ 3 * R x + R x ^ 4) ∂stdGaussianPi k :=
      integral_mono (hR2_int.const_mul _) ((hR1_int.const_mul _).add hR4_int) fun x ↦ by
        have ht : 0 ≤ R x := norm_nonneg _
        have hfac : 2 * a ^ 3 * R x + R x ^ 4 - 3 * a ^ 2 * R x ^ 2 =
            R x * (R x - a) ^ 2 * (R x + 2 * a) := by ring
        have hnn : 0 ≤ R x * (R x - a) ^ 2 * (R x + 2 * a) :=
          mul_nonneg (mul_nonneg ht (sq_nonneg _)) (by linarith)
        linarith [hfac, hnn]
    rwa [integral_const_mul, integral_add (hR1_int.const_mul _) hR4_int, integral_const_mul] at hle
  have hrhs : 2 * a ^ 3 * m₁ + m₄ = 3 * m₄ := by
    rw [ha_cube, mul_assoc, div_mul_cancel₀ _ hER1_pos.ne']; ring
  have hk_le : (k : ℝ) ≤ m₄ / a ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos ha_pos)]; linarith
  have hcube : (k : ℝ) ^ 3 ≤ m₄ * m₁ ^ 2 := by
    calc (k : ℝ) ^ 3 ≤ (m₄ / a ^ 2) ^ 3 := pow_le_pow_left₀ hk_pos.le hk_le 3
      _ = m₄ ^ 3 / (a ^ 3) ^ 2 := by rw [div_pow]; congr 1; ring
      _ = m₄ * m₁ ^ 2 := by
          rw [ha_cube]; have := hm₄_pos.ne'; have := hER1_pos.ne'; field_simp
  rw [div_le_iff₀ (by positivity)]
  dsimp [m₄] at hcube
  nlinarith

private lemma exists_mixed_krivine_sphere_approx (k : ℕ) (hk : 1 ≤ k) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_small : 2 * δ ^ 2 < 1) :
    ∃ (L : ℕ) (f g : Fin L → (Fin k → ℝ) → ℝ) (w : Fin L → ℝ),
      (∀ ℓ, IsOddSignFun (f ℓ)) ∧
      (∀ ℓ, IsOddSignFun (g ℓ)) ∧
      (∀ ℓ, 0 ≤ w ℓ) ∧
      (∑ ℓ, w ℓ = 1) ∧
      (∀ m, 0 ≤ ∑ ℓ, w ℓ * gaussianCorrCoeff (f ℓ) (g ℓ) m) ∧
      (HasSum (fun m ↦ ∑ ℓ, w ℓ * gaussianCorrCoeff (f ℓ) (g ℓ) m)
        (Real.pi / (2 * grothendieckConstant))) ∧
      ((Real.pi / (2 * grothendieckConstant)) *
          ((1 - 2 * δ ^ 2) ^ 2 * ((k : ℝ) / ((k : ℝ) + 2))) ≤
        ∑ ℓ, w ℓ * gaussianCorrCoeff (f ℓ) (g ℓ) 1) := by
  classical
  obtain ⟨r, rep, D, hD_meas, hrep_norm, hrep_flip, hD_flip, hD_dist, hD_disj, hD_cov⟩ :=
    exists_antipodal_sphere_partition k hδ_pos
  obtain ⟨L, ε, η, w, hε_sgn, hη_sgn, hε_flip, hη_flip, hw_nn, hw_sum, hgram⟩ :=
    exists_odd_sign_mixture_eq_gram rep hrep_norm hrep_flip
  let I := Fin r ⊕ Fin r
  let flip : I → I := Sum.elim Sum.inr Sum.inl
  have hflip_inv : Function.Involutive flip := by rintro (j | j) <;> rfl
  let unitDir : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k) := fun x ↦
    ‖WithLp.toLp 2 x‖⁻¹ • WithLp.toLp 2 x
  have hunit_meas : Measurable unitDir :=
    (measurable_inv.comp (continuous_norm.comp
      (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin k ↦ ℝ))).measurable).smul
      (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin k ↦ ℝ)).measurable
  have hunit_neg : ∀ x, unitDir (-x) = -unitDir x := fun x ↦ by
    change ‖-WithLp.toLp 2 x‖⁻¹ • (-WithLp.toLp 2 x) = -(‖WithLp.toLp 2 x‖⁻¹ • WithLp.toLp 2 x)
    rw [norm_neg, smul_neg]
  have hunit_norm : ∀ {x}, x ≠ 0 → ‖unitDir x‖ = 1 := fun {x} hx ↦ by
    have hne : ‖WithLp.toLp 2 x‖ ≠ 0 :=
      norm_ne_zero_iff.mpr fun h ↦ hx (by ext i; exact congr_fun (congrArg WithLp.ofLp h) i)
    simp [unitDir, norm_smul, inv_mul_cancel₀ hne]
  have hzero_null : stdGaussianPi k ({0} : Set (Fin k → ℝ)) = 0 := by
    let i₀ : Fin k := ⟨0, by omega⟩
    have hmp := measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1) i₀
    have hpre : stdGaussianPi k (Function.eval i₀ ⁻¹' ({0} : Set ℝ)) = 0 := by
      rw [hmp.measure_preimage (measurableSet_singleton 0).nullMeasurableSet,
        gaussianReal_singleton_zero]
    exact measure_mono_null (fun x hx ↦ by
      change x i₀ = 0; rw [Set.mem_singleton_iff.mp hx]; rfl) hpre
  have hae_ne : ∀ᵐ x ∂stdGaussianPi k, x ≠ 0 := by
    rw [ae_iff]; simpa using hzero_null
  let radSign : (I → ℝ) → (Fin k → ℝ) → ℝ := fun s x ↦
    if x = 0 then 0 else ∑ a : I, (D a).indicator (fun _ ↦ s a) (unitDir x)
  have hrad_odd : ∀ s : I → ℝ, IsSignVec s → (∀ a, s (flip a) = -s a) →
      IsOddSignFun (radSign s) := fun s hs hsf ↦ by
    refine ⟨Measurable.ite (measurableSet_singleton 0) measurable_const
      (Finset.measurable_sum _ fun a _ ↦
        (measurable_const.indicator (hD_meas a)).comp hunit_meas), fun x ↦ ?_, ?_⟩
    · by_cases hx : x = 0
      · simp [radSign, hx]
      · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
        simp only [radSign, hx, hnx, ↓reduceIte, hunit_neg]
        have hind : ∀ a : I, (D a).indicator (fun _ ↦ s a) (-unitDir x) =
            -(D (flip a)).indicator (fun _ ↦ s (flip a)) (unitDir x) := fun a ↦ by
          by_cases hm : unitDir x ∈ D (flip a)
          · have hm' : -unitDir x ∈ D a := (hD_flip a (unitDir x)).mpr hm
            simp [Set.indicator_of_mem hm, Set.indicator_of_mem hm', hsf a]
          · have hm' : -unitDir x ∉ D a := fun h ↦ hm ((hD_flip a (unitDir x)).mp h)
            simp [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm']
        simp_rw [hind, Finset.sum_neg_distrib]
        congr 1
        exact Equiv.sum_comp (Function.Involutive.toPerm flip hflip_inv)
          (fun a ↦ (D a).indicator (fun _ ↦ s a) (unitDir x))
    · filter_upwards [hae_ne] with x hx
      obtain ⟨a₀, ha₀⟩ := hD_cov (unitDir x) (hunit_norm hx)
      have hval : radSign s x = s a₀ := by
        simp only [radSign, hx, ↓reduceIte]
        rw [Finset.sum_eq_single a₀ (fun a _ hne ↦ Set.indicator_of_notMem
          (Set.disjoint_left.mp (hD_disj hne.symm) ha₀) _) (by simp),
          Set.indicator_of_mem ha₀]
      rw [hval]; exact hs a₀
  let f : Fin L → (Fin k → ℝ) → ℝ := fun ℓ ↦ radSign (ε ℓ)
  let g : Fin L → (Fin k → ℝ) → ℝ := fun ℓ ↦ radSign (η ℓ)
  have hf : ∀ ℓ, IsOddSignFun (f ℓ) := fun ℓ ↦ hrad_odd (ε ℓ) (hε_sgn ℓ) (hε_flip ℓ)
  have hg : ∀ ℓ, IsOddSignFun (g ℓ) := fun ℓ ↦ hrad_odd (η ℓ) (hη_sgn ℓ) (hη_flip ℓ)
  -- Quantized sphere map `Q : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)`.
  let Qcoord : Fin k → (Fin k → ℝ) → ℝ := fun i x ↦
    if x = 0 then 0 else ∑ a : I, (D a).indicator (fun _ ↦ rep a i) (unitDir x)
  have hQ_meas : ∀ i, Measurable (Qcoord i) := fun i ↦
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (Finset.measurable_sum _ fun a _ ↦
        (measurable_const.indicator (hD_meas a)).comp hunit_meas)
  have hQ_cell : ∀ {x : Fin k → ℝ} {a₀ : I}, x ≠ 0 → unitDir x ∈ D a₀ →
      (∀ i, Qcoord i x = rep a₀ i) ∧
      (∀ ℓ, f ℓ x = ε ℓ a₀) ∧ (∀ ℓ, g ℓ x = η ℓ a₀) := fun {x a₀} hx ha₀ ↦ by
    have huniq : ∀ (val : I → ℝ),
        ∑ a : I, (D a).indicator (fun _ ↦ val a) (unitDir x) = val a₀ := fun val ↦ by
      rw [Finset.sum_eq_single a₀ (fun a _ hne ↦ Set.indicator_of_notMem
        (Set.disjoint_left.mp (hD_disj hne.symm) ha₀) _) (by simp),
        Set.indicator_of_mem ha₀]
    exact ⟨fun i ↦ by simp [Qcoord, hx, huniq],
      fun ℓ ↦ by simp [f, radSign, hx, huniq],
      fun ℓ ↦ by simp [g, radSign, hx, huniq]⟩
  have hQ_norm_sq : ∀ {x : Fin k → ℝ}, x ≠ 0 → ∑ i : Fin k, Qcoord i x ^ 2 = 1 := fun {x} hx ↦ by
    obtain ⟨a₀, ha₀⟩ := hD_cov (unitDir x) (hunit_norm hx)
    obtain ⟨hQi, -, -⟩ := hQ_cell hx ha₀
    simp_rw [hQi]
    have := hrep_norm a₀
    have hsq : ‖rep a₀‖ ^ 2 = 1 := by rw [this, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa only [Real.norm_eq_abs, sq_abs] using hsq
  have hQ_lp : ∀ i, MemLp (Qcoord i) 2 (stdGaussianPi k) := fun i ↦
    MemLp.of_bound (hQ_meas i).aestronglyMeasurable 1 (hae_ne.mono fun x hx ↦ by
      rw [Real.norm_eq_abs]
      have hle : Qcoord i x ^ 2 ≤ 1 :=
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (Qcoord j x)) (Finset.mem_univ i)).trans
          (hQ_norm_sq hx).le
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
  -- Key factorization: `∑ ℓ, w ℓ * hermiteCoeff (f ℓ) α * hermiteCoeff (g ℓ) α =
  --   K_G⁻¹ * ∑ i, hermiteCoeff (Qcoord i) α ^ 2` for every multi-index `α`!
  have hcoeff_fac : ∀ α : Fin k → ℕ,
      ∑ ℓ, w ℓ * (hermiteCoeff (f ℓ) α * hermiteCoeff (g ℓ) α) =
        grothendieckConstant⁻¹ * ∑ i : Fin k, hermiteCoeff (Qcoord i) α ^ 2 := fun α ↦ by
    have hkern : ∀ {x y : Fin k → ℝ}, x ≠ 0 → y ≠ 0 →
        ∑ ℓ, w ℓ * (f ℓ x * g ℓ y) =
          grothendieckConstant⁻¹ * ∑ i : Fin k, Qcoord i x * Qcoord i y := fun {x y} hx hy ↦ by
      obtain ⟨a₁, ha₁⟩ := hD_cov (unitDir x) (hunit_norm hx)
      obtain ⟨a₂, ha₂⟩ := hD_cov (unitDir y) (hunit_norm hy)
      obtain ⟨hQx, hfx, -⟩ := hQ_cell hx ha₁
      obtain ⟨hQy, -, hgy⟩ := hQ_cell hy ha₂
      simp_rw [hfx, hgy, hQx, hQy, hgram a₁ a₂, PiLp.inner_apply]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    have hH_lp : MemLp (multiHermite α) 2 (stdGaussianPi k) := memLp_multiHermite α
    have hf_int : ∀ ℓ, Integrable (fun x ↦ f ℓ x * multiHermite α x) (stdGaussianPi k) :=
      fun ℓ ↦ (hf ℓ).memLp_two.integrable_mul hH_lp
    have hg_int : ∀ ℓ, Integrable (fun y ↦ g ℓ y * multiHermite α y) (stdGaussianPi k) :=
      fun ℓ ↦ (hg ℓ).memLp_two.integrable_mul hH_lp
    have hQ_int : ∀ i, Integrable (fun x ↦ Qcoord i x * multiHermite α x) (stdGaussianPi k) :=
      fun i ↦ (hQ_lp i).integrable_mul hH_lp
    calc ∑ ℓ, w ℓ * (hermiteCoeff (f ℓ) α * hermiteCoeff (g ℓ) α)
        = ∑ ℓ, ∫ x, (∫ y, w ℓ * (f ℓ x * g ℓ y) * (multiHermite α x * multiHermite α y)
            ∂stdGaussianPi k) ∂stdGaussianPi k := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          have hrew : ∀ x, (∫ y, w ℓ * (f ℓ x * g ℓ y) * (multiHermite α x * multiHermite α y)
              ∂stdGaussianPi k) =
              (w ℓ * hermiteCoeff (g ℓ) α) * (f ℓ x * multiHermite α x) := fun x ↦ by
            have : (fun y ↦ w ℓ * (f ℓ x * g ℓ y) * (multiHermite α x * multiHermite α y)) =
                fun y ↦ (w ℓ * (f ℓ x * multiHermite α x)) * (g ℓ y * multiHermite α y) := by
              ext y; ring
            rw [this, integral_const_mul, ← hermiteCoeff_def]; ring
          simp_rw [hrew]
          rw [integral_const_mul, ← hermiteCoeff_def]; ring
      _ = ∫ x, (∫ y, (∑ ℓ, w ℓ * (f ℓ x * g ℓ y)) * (multiHermite α x * multiHermite α y)
            ∂stdGaussianPi k) ∂stdGaussianPi k := by
          rw [← integral_finsetSum _ fun ℓ _ ↦ by
            have : (fun x ↦ ∫ y, w ℓ * (f ℓ x * g ℓ y) * (multiHermite α x * multiHermite α y)
                ∂stdGaussianPi k) =
                fun x ↦ (w ℓ * hermiteCoeff (g ℓ) α) * (f ℓ x * multiHermite α x) := by
              ext x
              have : (fun y ↦ w ℓ * (f ℓ x * g ℓ y) * (multiHermite α x * multiHermite α y)) =
                  fun y ↦ (w ℓ * (f ℓ x * multiHermite α x)) * (g ℓ y * multiHermite α y) := by
                ext y; ring
              rw [this, integral_const_mul, ← hermiteCoeff_def]; ring
            rw [this]; exact (hf_int ℓ).const_mul _]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          simp_rw [Finset.sum_mul]
          exact (integral_finsetSum Finset.univ fun ℓ _ ↦ by
            have : (fun y ↦ w ℓ * (f ℓ x * g ℓ y) * (multiHermite α x * multiHermite α y)) =
                fun y ↦ (w ℓ * (f ℓ x * multiHermite α x)) * (g ℓ y * multiHermite α y) := by
              ext y; ring
            rw [this]; exact (hg_int ℓ).const_mul _).symm
      _ = ∫ x, (∫ y, (grothendieckConstant⁻¹ * ∑ i, Qcoord i x * Qcoord i y) *
            (multiHermite α x * multiHermite α y) ∂stdGaussianPi k) ∂stdGaussianPi k := by
          refine integral_congr_ae (hae_ne.mono fun x hx ↦
            integral_congr_ae (hae_ne.mono fun y hy ↦ ?_))
          dsimp only; rw [hkern hx hy]
      _ = grothendieckConstant⁻¹ * ∑ i : Fin k, hermiteCoeff (Qcoord i) α ^ 2 := by
          have hinner : ∀ x,
              (∫ y, (grothendieckConstant⁻¹ * ∑ i, Qcoord i x * Qcoord i y) *
                (multiHermite α x * multiHermite α y) ∂stdGaussianPi k) =
                ∑ i, (grothendieckConstant⁻¹ * hermiteCoeff (Qcoord i) α) *
                  (Qcoord i x * multiHermite α x) := fun x ↦ by
            have hfn : (fun y ↦ (grothendieckConstant⁻¹ * ∑ i, Qcoord i x * Qcoord i y) *
                (multiHermite α x * multiHermite α y)) =
                fun y ↦ ∑ i, (grothendieckConstant⁻¹ * (Qcoord i x * multiHermite α x)) *
                  (Qcoord i y * multiHermite α y) := by
              ext y; simp_rw [Finset.mul_sum, Finset.sum_mul]; congr 1
              ext i; ring
            rw [hfn, integral_finsetSum _ fun i _ ↦ (hQ_int i).const_mul _]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [integral_const_mul, ← hermiteCoeff_def]; ring
          simp_rw [hinner]
          rw [integral_finsetSum _ fun i _ ↦ (hQ_int i).const_mul _, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [integral_const_mul, ← hermiteCoeff_def]; ring
  let cK : ℝ := Real.pi / (2 * grothendieckConstant)
  have hcK_pos : 0 < cK := div_pos Real.pi_pos (mul_pos two_pos grothendieckConstant_pos)
  have hbm_eq : ∀ m : ℕ, ∑ ℓ, w ℓ * gaussianCorrCoeff (f ℓ) (g ℓ) m =
      cK * ∑ i : Fin k, ∫ x, hermiteProj m (Qcoord i) x ^ 2 ∂stdGaussianPi k := fun m ↦ by
    have h1 : ∑ ℓ, w ℓ * gaussianCorrCoeff (f ℓ) (g ℓ) m =
        (Real.pi / 2) * ∑ α ∈ hermiteDegFinset k m,
          ∑ ℓ, w ℓ * (hermiteCoeff (f ℓ) α * hermiteCoeff (g ℓ) α) := by
      rw [Finset.sum_comm]
      simp_rw [gaussianCorrCoeff_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring
    rw [h1]
    simp_rw [hcoeff_fac, ← Finset.mul_sum, integral_hermiteProj_sq]
    rw [Finset.sum_comm, ← mul_assoc]
    congr 1; dsimp [cK]; ring
  refine ⟨L, f, g, w, hf, hg, hw_nn, hw_sum, fun m ↦ ?_, ?_, ?_⟩
  · rw [hbm_eq m]
    exact mul_nonneg hcK_pos.le
      (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun x ↦ sq_nonneg _)
  · simp_rw [hbm_eq]
    have hsum_i : HasSum
        (fun m : ℕ ↦ ∑ i : Fin k, ∫ x, hermiteProj m (Qcoord i) x ^ 2 ∂stdGaussianPi k)
        (∑ i : Fin k, ∫ x, Qcoord i x ^ 2 ∂stdGaussianPi k) := by
      have hind : ∀ (s : Finset (Fin k)),
          HasSum (fun m : ℕ ↦ ∑ i ∈ s, ∫ x, hermiteProj m (Qcoord i) x ^ 2 ∂stdGaussianPi k)
            (∑ i ∈ s, ∫ x, Qcoord i x ^ 2 ∂stdGaussianPi k) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hasSum_integral_hermiteProj_sq (hQ_lp a)).add ih
      exact hind Finset.univ
    have htot1 : ∑ i : Fin k, ∫ x, Qcoord i x ^ 2 ∂stdGaussianPi k = 1 := by
      rw [← integral_finsetSum _ fun i _ ↦ (hQ_lp i).integrable_sq,
        integral_congr_ae (hae_ne.mono fun x hx ↦ hQ_norm_sq hx)]
      simp
    rw [htot1] at hsum_i
    simpa [cK] using hsum_i.mul_left cK
  · rw [hbm_eq 1]
    refine mul_le_mul_of_nonneg_left ?_ hcK_pos.le
    simp_rw [integral_hermiteProj_one_sq]
    have hdiag : ∑ i : Fin k, (∫ x, Qcoord i x * x i ∂stdGaussianPi k) ^ 2 ≤
        ∑ i : Fin k, ∑ j : Fin k, (∫ x, Qcoord i x * x j ∂stdGaussianPi k) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum
        (f := fun j ↦ (∫ x, Qcoord i x * x j ∂stdGaussianPi k) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    -- Cauchy–Schwarz: `(∑ i, d_i)^2 ≤ k * ∑ i, d_i^2`.
    let d : Fin k → ℝ := fun i ↦ ∫ x, Qcoord i x * x i ∂stdGaussianPi k
    have hcs : (∑ i : Fin k, d i) ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, d i ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k)) (fun _ ↦ (1 : ℝ)) d
      simpa using h
    have hpoint : ∀ {x : Fin k → ℝ}, x ≠ 0 →
        (1 - 2 * δ ^ 2) * ‖WithLp.toLp 2 x‖ ≤ ∑ i : Fin k, Qcoord i x * x i := fun {x} hx ↦ by
      obtain ⟨a₀, ha₀⟩ := hD_cov (unitDir x) (hunit_norm hx)
      obtain ⟨hQi, -, -⟩ := hQ_cell hx ha₀
      have hdist : ‖unitDir x - rep a₀‖ < 2 * δ := hD_dist a₀ _ ha₀
      have hinner_ge : 1 - 2 * δ ^ 2 ≤ ⟪rep a₀, unitDir x⟫_ℝ := by
        have hexp : ‖unitDir x - rep a₀‖ ^ 2 =
            ‖unitDir x‖ ^ 2 + ‖rep a₀‖ ^ 2 - 2 * ⟪rep a₀, unitDir x⟫_ℝ := by
          rw [norm_sub_sq_real, real_inner_comm]; ring
        rw [hunit_norm hx, hrep_norm a₀] at hexp
        have hsq : ‖unitDir x - rep a₀‖ ^ 2 ≤ 4 * δ ^ 2 := by
          nlinarith [norm_nonneg (unitDir x - rep a₀)]
        linarith
      have hscale : ∑ i : Fin k, Qcoord i x * x i =
          ‖WithLp.toLp 2 x‖ * ⟪rep a₀, unitDir x⟫_ℝ := by
        simp_rw [hQi]
        have hne : ‖WithLp.toLp 2 x‖ ≠ 0 :=
          norm_ne_zero_iff.mpr fun h ↦ hx (by ext i; exact congr_fun (congrArg WithLp.ofLp h) i)
        dsimp [unitDir]
        rw [inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, PiLp.inner_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
      rw [hscale, mul_comm (1 - 2 * δ ^ 2)]
      exact mul_le_mul_of_nonneg_left hinner_ge (norm_nonneg _)
    have hR_int : Integrable (fun x : Fin k → ℝ ↦ ‖WithLp.toLp 2 x‖) (stdGaussianPi k) := by
      have h2 : Integrable (fun x : Fin k → ℝ ↦ ∑ i : Fin k, x i ^ 2) (stdGaussianPi k) :=
        integrable_finsetSum _ fun i _ ↦
          ((memLp_multiHermite (Pi.single i (1 : ℕ))).ae_eq
            (Eventually.of_forall (multiHermite_single_one i))).integrable_sq
      exact ((integrable_const (1 : ℝ)).add h2).mono'
        (continuous_norm.comp
          (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin k ↦ ℝ))).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          change ‖‖WithLp.toLp 2 x‖‖ ≤ 1 + ∑ i, x i ^ 2
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          have hsq : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : Fin k, x i ^ 2 := by
            simp [EuclideanSpace.norm_sq_eq]
          nlinarith [sq_nonneg (‖WithLp.toLp 2 x‖ - 1)])
    have hd_sum_ge : (1 - 2 * δ ^ 2) * ∫ x, ‖WithLp.toLp 2 x‖ ∂stdGaussianPi k ≤
        ∑ i : Fin k, d i := by
      have hd_int : ∀ i, Integrable (fun x : Fin k → ℝ ↦ Qcoord i x * x i) (stdGaussianPi k) :=
        fun i ↦ (hQ_lp i).integrable_mul ((memLp_multiHermite (Pi.single i (1 : ℕ))).ae_eq
          (Eventually.of_forall (multiHermite_single_one i)))
      dsimp [d]
      rw [← integral_finsetSum _ fun i _ ↦ hd_int i, ← integral_const_mul]
      exact integral_mono_ae (hR_int.const_mul _)
        (integrable_finsetSum _ fun i _ ↦ hd_int i)
        (hae_ne.mono fun x hx ↦ hpoint hx)
    have hpos_lhs : 0 ≤ (1 - 2 * δ ^ 2) * ∫ x, ‖WithLp.toLp 2 x‖ ∂stdGaussianPi k :=
      mul_nonneg (by linarith) (integral_nonneg fun _ ↦ norm_nonneg _)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hsq_ge : (1 - 2 * δ ^ 2) ^ 2 * ((k : ℝ) ^ 2 / ((k : ℝ) + 2)) ≤ (∑ i, d i) ^ 2 := by
      calc (1 - 2 * δ ^ 2) ^ 2 * ((k : ℝ) ^ 2 / ((k : ℝ) + 2))
          ≤ (1 - 2 * δ ^ 2) ^ 2 * (∫ x, ‖WithLp.toLp 2 x‖ ∂stdGaussianPi k) ^ 2 :=
            mul_le_mul_of_nonneg_left (gaussian_norm_first_moment_sq_ge k hk) (sq_nonneg _)
        _ = ((1 - 2 * δ ^ 2) * ∫ x, ‖WithLp.toLp 2 x‖ ∂stdGaussianPi k) ^ 2 := (mul_pow _ _ 2).symm
        _ ≤ (∑ i, d i) ^ 2 := pow_le_pow_left₀ hpos_lhs hd_sum_ge 2
    refine le_trans ?_ hdiag
    rw [← mul_le_mul_iff_right₀ hk_pos]
    refine le_trans ?_ hcs
    calc (k : ℝ) * ((1 - 2 * δ ^ 2) ^ 2 * ((k : ℝ) / ((k : ℝ) + 2)))
        = (1 - 2 * δ ^ 2) ^ 2 * ((k : ℝ) ^ 2 / ((k : ℝ) + 2)) := by ring
      _ ≤ (∑ i, d i) ^ 2 := hsq_ge

/-- **Grothendieck's classical lower bound (1953)**: `π / 2 ≤ grothendieckConstant`. -/
theorem pi_div_two_le_grothendieckConstant : Real.pi / 2 ≤ grothendieckConstant := by
  have hseq : ∀ n : ℕ, (Real.pi / (2 * grothendieckConstant)) *
      ((1 - 2 * (1 / ((n : ℝ) + 2)) ^ 2) ^ 2 * (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 2))) ≤
      1 := fun n ↦ by
    set δ : ℝ := 1 / ((n : ℝ) + 2)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le : δ ≤ 1 / 2 := by
      dsimp [δ]; rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
    have hδ_small : 2 * δ ^ 2 < 1 := by nlinarith
    obtain ⟨L, f, g, w, hf, hg, hw_nn, hw_sum, -, -, hb1_ge⟩ :=
      exists_mixed_krivine_sphere_approx (n + 1) (Nat.succ_pos n) hδ_pos hδ_small
    refine hb1_ge.trans ?_
    calc ∑ ℓ, w ℓ * gaussianCorrCoeff (f ℓ) (g ℓ) 1
        ≤ ∑ ℓ, w ℓ * 1 := Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left
            ((le_abs_self _).trans (abs_gaussianCorrCoeff_one_le_one (hf ℓ) (hg ℓ))) (hw_nn ℓ)
      _ = 1 := by simp [hw_sum]
  have hinv1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hfac1 : Tendsto (fun n : ℕ ↦ ((1 : ℝ) - 2 * (1 / ((n : ℝ) + 2)) ^ 2) ^ 2) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub ((hinv1.pow 2).const_mul 2)).pow 2
    simpa using h
  have hfac2 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 2))
      atTop (𝓝 1) := by
    have hrew : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 2)) =
        fun n : ℕ ↦ (1 : ℝ) - 2 * (1 / ((n : ℝ) + 3)) := by
      ext n; push_cast
      have : (n : ℝ) + 1 + 2 ≠ 0 := by positivity
      have : (n : ℝ) + 3 ≠ 0 := by positivity
      field_simp; ring
    rw [hrew]
    have hinv3 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 3)) atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℕ ↦ 1 / (((n + 2 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
      exact h.congr fun n ↦ by push_cast; ring
    simpa using tendsto_const_nhds.sub (hinv3.const_mul 2)
  have hlim : Real.pi / (2 * grothendieckConstant) ≤ 1 := by
    have ht := (hfac1.mul hfac2).const_mul (Real.pi / (2 * grothendieckConstant))
    rw [mul_one, mul_one] at ht
    exact le_of_tendsto ht (Eventually.of_forall hseq)
  have hKG := grothendieckConstant_pos
  rw [div_le_one (by positivity)] at hlim
  linarith

/-- Helper: Maclaurin expansion of a finite convex combination of Gaussian correlation functions. -/
theorem hasSum_mixed_gaussianCorrCoeff {k L : ℕ} (f g : Fin L → (Fin k → ℝ) → ℝ)
    (hf : ∀ ℓ, MemLp (f ℓ) 2 (stdGaussianPi k)) (hg : ∀ ℓ, MemLp (g ℓ) 2 (stdGaussianPi k))
    (w : Fin L → ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    HasSum (fun m : ℕ ↦ (∑ ℓ, w ℓ * gaussianCorrCoeff (f ℓ) (g ℓ) m) * t ^ m)
      (∑ ℓ, w ℓ * gaussianCorr (f ℓ) (g ℓ) t) := by
  have hind : ∀ s : Finset (Fin L),
      HasSum (fun m : ℕ ↦ (∑ ℓ ∈ s, w ℓ * gaussianCorrCoeff (f ℓ) (g ℓ) m) * t ^ m)
        (∑ ℓ ∈ s, w ℓ * gaussianCorr (f ℓ) (g ℓ) t) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha, add_mul, mul_assoc]
      exact ((hasSum_gaussianCorrCoeff (hf a) (hg a) ht).mul_left (w a)).add ih
  exact hind Finset.univ

/-- **Naor–Regev theorem (2014)**: for every `γ` with `0 < γ < π / (2 * grothendieckConstant)`,
there exists a finite convex mixture of odd Gaussian sign schemes in a common dimension `k ≥ 1`
together with an odd real sequence `a : ℕ → ℝ` certifying inverse-majorant admissibility at `γ`
with strict majorant `∑' r, |a r| * γ ^ r < 1`. -/
theorem exists_mixed_krivine_admissible_of_lt {γ : ℝ} (hγ_pos : 0 < γ)
    (hγ_lt : γ < Real.pi / (2 * grothendieckConstant)) :
    ∃ (k L : ℕ) (f g : Fin L → (Fin k → ℝ) → ℝ) (w : Fin L → ℝ) (a : ℕ → ℝ),
      1 ≤ k ∧
      (∀ ℓ, IsOddSignFun (f ℓ)) ∧
      (∀ ℓ, IsOddSignFun (g ℓ)) ∧
      (∀ ℓ, 0 ≤ w ℓ) ∧
      (∑ ℓ, w ℓ = 1) ∧
      (0 < ∑ ℓ, w ℓ * gaussianCorrCoeff (f ℓ) (g ℓ) 1) ∧
      (∀ r, Even r → a r = 0) ∧
      IsInverseMajorantAdmissible (fun t ↦ ∑ ℓ, w ℓ * gaussianCorr (f ℓ) (g ℓ) t) a γ ∧
      (∑' r, |a r| * γ ^ r < 1) := by
  set γ_star : ℝ := Real.pi / (2 * grothendieckConstant)
  have hγs_pos : 0 < γ_star := hγ_pos.trans hγ_lt
  set c : ℝ := γ / γ_star
  have hc_lt : c < 1 := (div_lt_one hγs_pos).mpr hγ_lt
  -- Choose `k ≥ 1` and `δ > 0` so that `2 * (1 - 2 * δ ^ 2) ^ 2 * (k / (k + 2)) - 1 > c`.
  set α : ℝ := (3 + c) / 4
  have hα_lt : α < 1 := by dsimp [α]; linarith
  have h2α_gt : c < 2 * α - 1 := by dsimp [α]; linarith
  have hα_pos : 0 < α := by dsimp [α]; linarith [div_pos hγ_pos hγs_pos]
  have hsqrt_lt : √α < 1 := by rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact hα_lt
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (2 / (1 - √α))
  let k : ℕ := k₀ + 1
  have hk1 : 1 ≤ k := Nat.succ_pos k₀
  have hk_ratio : √α < (k : ℝ) / ((k : ℝ) + 2) := by
    rw [lt_div_iff₀ (by positivity)]
    have hsub : 0 < 1 - √α := sub_pos.mpr hsqrt_lt
    have h1 : 2 < (k₀ : ℝ) * (1 - √α) := (div_lt_iff₀ hsub).mp hk₀
    have hk_cast : (k : ℝ) = (k₀ : ℝ) + 1 := by exact_mod_cast rfl
    rw [hk_cast]; nlinarith [Real.sqrt_nonneg α]
  -- Pick `δ > 0` with `1 - 2 * δ ^ 2 > α ^ (1/4)` so `(1 - 2 * δ ^ 2) ^ 2 > √α`.
  let δ : ℝ := √((1 - √(√α)) / 4)
  have h4α_lt : √(√α) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow, Real.sqrt_lt' zero_lt_one, one_pow]; exact hα_lt
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by linarith)
  have hδ_sq : δ ^ 2 = (1 - √(√α)) / 4 := Real.sq_sqrt (by linarith)
  have hδ_small : 2 * δ ^ 2 < 1 := by
    rw [hδ_sq]; linarith [Real.sqrt_nonneg (√α)]
  have hfac_gt : √α < (1 - 2 * δ ^ 2) ^ 2 := by
    have h1 : √(√α) < 1 - 2 * δ ^ 2 := by rw [hδ_sq]; linarith
    calc √α = (√(√α)) ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg α)).symm
      _ < (1 - 2 * δ ^ 2) ^ 2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
  have hprod_gt : α < (1 - 2 * δ ^ 2) ^ 2 * ((k : ℝ) / ((k : ℝ) + 2)) := by
    calc α = √α * √α := (Real.mul_self_sqrt hα_pos.le).symm
      _ < (1 - 2 * δ ^ 2) ^ 2 * ((k : ℝ) / ((k : ℝ) + 2)) :=
          mul_lt_mul'' hfac_gt hk_ratio (Real.sqrt_nonneg α) (Real.sqrt_nonneg α)
  obtain ⟨L, f, g, w, hf, hg, hw_nn, hw_sum, hbm_nn, hbm_sum, hb1_ge⟩ :=
    exists_mixed_krivine_sphere_approx k hk1 hδ_pos hδ_small
  let b : ℕ → ℝ := fun m ↦ ∑ ℓ, w ℓ * gaussianCorrCoeff (f ℓ) (g ℓ) m
  have hb_odd : ∀ m, Even m → b m = 0 := fun m hm ↦
    Finset.sum_eq_zero fun ℓ _ ↦ by rw [gaussianCorrCoeff_eq_zero_of_even (hf ℓ) hm, mul_zero]
  have hb0 : b 0 = 0 := hb_odd 0 Even.zero
  have hbsum : Summable fun m ↦ |b m| :=
    hbm_sum.summable.congr fun m ↦ (abs_of_nonneg (hbm_nn m)).symm
  have hb1_gt : γ_star * α < b 1 :=
    (mul_lt_mul_of_pos_left hprod_gt hγs_pos).trans_le hb1_ge
  have hb1_pos : 0 < b 1 := (mul_pos hγs_pos hα_pos).trans hb1_gt
  have hΔ_eq : (∑' m, if 2 ≤ m then |b m| else 0) = γ_star - b 1 := by
    have hsp : (∑' m, b m) = b 0 + b 1 + ∑' m, (if 2 ≤ m then |b m| else 0) := by
      have h1 : ∀ m : ℕ, b m = (if m = 0 then b 0 else if m = 1 then b 1 else 0) +
          (if 2 ≤ m then |b m| else 0) := fun m ↦ by
        rcases m with _ | _ | m'
        · simp
        · simp
        · have h2 : 2 ≤ m' + 2 := by omega
          have hnn := abs_of_nonneg (hbm_nn (m' + 2))
          simp only [show m' + 2 ≠ 0 by omega, show m' + 2 ≠ 1 by omega, h2, ↓reduceIte,
            zero_add]
          exact hnn.symm
      have hsA : Summable fun m : ℕ ↦ if m = 0 then b 0 else if m = 1 then b 1 else 0 :=
        summable_of_ne_finset_zero (s := {0, 1}) fun m hm ↦ by
          have h0 : m ≠ 0 := fun h ↦ hm (by simp [h])
          have h1' : m ≠ 1 := fun h ↦ hm (by simp [h])
          simp [h0, h1']
      have hsB : Summable fun m : ℕ ↦ if 2 ≤ m then |b m| else 0 :=
        Summable.of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity)
          (fun m ↦ by split_ifs <;> [exact le_rfl; exact abs_nonneg _]) hbsum
      have hfeq : b = fun m ↦ (if m = 0 then b 0 else if m = 1 then b 1 else 0) +
          (if 2 ≤ m then |b m| else 0) := funext h1
      conv_lhs => rw [hfeq]
      rw [hsA.tsum_add hsB, tsum_eq_sum (s := {0, 1}) fun m hm ↦ by
        have h0 : m ≠ 0 := fun h ↦ hm (by simp [h])
        have h1' : m ≠ 1 := fun h ↦ hm (by simp [h])
        simp [h0, h1'], Finset.sum_pair zero_ne_one]
      simp
    rw [hbm_sum.tsum_eq, hb0, zero_add] at hsp
    linarith
  have hbudget_lt : γ + (∑' m, if 2 ≤ m then |b m| else 0) < b 1 := by
    rw [hΔ_eq]
    have hγ_eq : γ = γ_star * c := by dsimp [c]; rw [mul_div_cancel₀ _ hγs_pos.ne']
    nlinarith
  have hH_eq : ∀ t : ℝ, |t| ≤ 1 →
      (∑ ℓ, w ℓ * gaussianCorr (f ℓ) (g ℓ) t) = ∑' m, b m * t ^ m := fun t ht ↦
    (hasSum_mixed_gaussianCorrCoeff f g (fun ℓ ↦ (hf ℓ).memLp_two)
      (fun ℓ ↦ (hg ℓ).memLp_two) w ht).tsum_eq.symm
  obtain ⟨-, hctsum, hsharp, -⟩ :=
    seriesInverseCoeff_majorant_and_inv hb0 hb1_pos hbsum hγ_pos hbudget_lt.le
  have hρ_lt : (γ + (∑' m, if 2 ≤ m then |b m| else 0)) / b 1 < 1 :=
    (div_lt_one hb1_pos).mpr hbudget_lt
  refine ⟨k, L, f, g, w, seriesInverseCoeff b, hk1, hf, hg, hw_nn, hw_sum, hb1_pos,
    seriesInverseCoeff_eq_zero_of_even hb_odd,
    isInverseMajorantAdmissible_of_near_linear hb0 hb1_pos hbsum hH_eq hγ_pos hbudget_lt.le,
    (hctsum.trans hsharp).trans_lt hρ_lt⟩

/-- **Naor–Regev sharpness of mixed Krivine rounding**: the infimum of `π / (2 * γ)` over all
finite convex mixtures of odd Gaussian sign schemes with inverse-majorant admissible `γ` equals
`grothendieckConstant`. -/
theorem sInf_mixed_krivine_eq_grothendieckConstant :
    sInf {K : ℝ | ∃ (k L : ℕ) (f g : Fin L → (Fin k → ℝ) → ℝ) (w : Fin L → ℝ) (a : ℕ → ℝ)
      (γ : ℝ), (∀ ℓ, IsOddSignFun (f ℓ)) ∧ (∀ ℓ, IsOddSignFun (g ℓ)) ∧
      (∀ ℓ, 0 ≤ w ℓ) ∧ ∑ ℓ, w ℓ = 1 ∧
      IsInverseMajorantAdmissible (fun t ↦ ∑ ℓ, w ℓ * gaussianCorr (f ℓ) (g ℓ) t) a γ ∧
      K = Real.pi / (2 * γ)} = grothendieckConstant := by
  let S : Set ℝ := {K : ℝ | ∃ (k L : ℕ) (f g : Fin L → (Fin k → ℝ) → ℝ) (w : Fin L → ℝ)
    (a : ℕ → ℝ) (γ : ℝ), (∀ ℓ, IsOddSignFun (f ℓ)) ∧ (∀ ℓ, IsOddSignFun (g ℓ)) ∧
    (∀ ℓ, 0 ≤ w ℓ) ∧ ∑ ℓ, w ℓ = 1 ∧
    IsInverseMajorantAdmissible (fun t ↦ ∑ ℓ, w ℓ * gaussianCorr (f ℓ) (g ℓ) t) a γ ∧
    K = Real.pi / (2 * γ)}
  have hbdd : BddBelow S := by
    refine ⟨grothendieckConstant, ?_⟩
    rintro _ ⟨k, L, f, g, w, a, γ, hf, hg, hw_nn, hw_sum, hadm, rfl⟩
    exact grothendieckConstant_le_of_mixed_krivine (k := fun _ ↦ k) f g hf hg hw_nn hw_sum hadm
  have hne : S.Nonempty := by
    obtain ⟨k, L, f, g, w, a, -, hf, hg, hw_nn, hw_sum, -, -, hadm, -⟩ :=
      exists_mixed_krivine_admissible_of_lt
        (half_pos (div_pos Real.pi_pos (mul_pos two_pos grothendieckConstant_pos)))
        (half_lt_self (div_pos Real.pi_pos (mul_pos two_pos grothendieckConstant_pos)))
    exact ⟨_, k, L, f, g, w, a, _, hf, hg, hw_nn, hw_sum, hadm, rfl⟩
  apply le_antisymm
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set γ : ℝ := Real.pi / (2 * (grothendieckConstant + ε / 2))
    have hKG := grothendieckConstant_pos
    have hγ_pos : 0 < γ := by positivity
    have hγ_lt : γ < Real.pi / (2 * grothendieckConstant) :=
      div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
    obtain ⟨k, L, f, g, w, a, -, hf, hg, hw_nn, hw_sum, -, -, hadm, -⟩ :=
      exists_mixed_krivine_admissible_of_lt hγ_pos hγ_lt
    have hmem : Real.pi / (2 * γ) ∈ S := ⟨k, L, f, g, w, a, γ, hf, hg, hw_nn, hw_sum, hadm, rfl⟩
    have hval : Real.pi / (2 * γ) = grothendieckConstant + ε / 2 := by
      dsimp [γ]; have := Real.pi_ne_zero; have : grothendieckConstant + ε / 2 ≠ 0 := by positivity
      field_simp
    exact (csInf_le hbdd hmem).trans_lt (by linarith)
  · exact le_csInf hne fun _ hK ↦ by
      rcases hK with ⟨k, L, f, g, w, a, γ, hf, hg, hw_nn, hw_sum, hadm, rfl⟩
      exact grothendieckConstant_le_of_mixed_krivine (k := fun _ ↦ k) f g hf hg hw_nn hw_sum hadm

/-- **From a universal affine `(b_1, b_3)` inequality to a lower bound on `K_G`**:
if `λ ≥ 1 / 2` and every finite-dimensional odd Gaussian sign scheme `(f, g)` on `ℝ^k` (`k ≥ 1`)
satisfies `(1 + λ) * b_1(f, g) - (λ + 5 / 6) ≤ b_3(f, g)`, then
`π * (1 + λ) / (2 * (λ + 5 / 6)) ≤ grothendieckConstant`. -/
theorem grothendieckConstant_ge_of_affine_coeff_bound {lam : ℝ} (hlam : 1 / 2 ≤ lam)
    (haff : ∀ (k : ℕ), 1 ≤ k → ∀ (f g : (Fin k → ℝ) → ℝ),
      IsOddSignFun f → IsOddSignFun g →
        (1 + lam) * gaussianCorrCoeff f g 1 - (lam + 5 / 6) ≤ gaussianCorrCoeff f g 3) :
    Real.pi * (1 + lam) / (2 * (lam + 5 / 6)) ≤ grothendieckConstant := by
  set Γ : ℝ := (lam + 5 / 6) / (1 + lam)
  have h1lam : 0 < 1 + lam := by linarith
  have : 0 < lam + 5 / 6 := by linarith
  have hbar : ∀ γ : ℝ, 0 < γ → γ < Real.pi / (2 * grothendieckConstant) → γ ≤ Γ := by
    intro γ hγ_pos hγ_lt
    obtain ⟨k, L, f, g, w, a, hk1, hf, hg, hw_nn, hw_sum, hb1_pos, -, hadm, -⟩ :=
      exists_mixed_krivine_admissible_of_lt hγ_pos hγ_lt
    let b : ℕ → ℝ := fun m ↦ ∑ ℓ, w ℓ * gaussianCorrCoeff (f ℓ) (g ℓ) m
    have hb0 : b 0 = 0 := Finset.sum_eq_zero fun ℓ _ ↦ by
      rw [gaussianCorrCoeff_eq_zero_of_even (hf ℓ) Even.zero, mul_zero]
    have hb2 : b 2 = 0 := Finset.sum_eq_zero fun ℓ _ ↦ by
      rw [gaussianCorrCoeff_eq_zero_of_even (hf ℓ) even_two, mul_zero]
    have hbsum : Summable fun m ↦ |b m| := by
      have hind : ∀ s : Finset (Fin L),
          Summable fun m ↦ ∑ ℓ ∈ s, w ℓ * |gaussianCorrCoeff (f ℓ) (g ℓ) m| := fun s ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert x s hx ih =>
          simp_rw [Finset.sum_insert hx]
          exact ((summable_abs_gaussianCorrCoeff (hf x).memLp_two (hg x).memLp_two).mul_left
            (w x)).add ih
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_) (hind Finset.univ)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (hw_nn ℓ)]
    have hH : ∀ t : ℝ, |t| ≤ 1 →
        (∑ ℓ, w ℓ * gaussianCorr (f ℓ) (g ℓ) t) = ∑' m, b m * t ^ m := fun t ht ↦
      (hasSum_mixed_gaussianCorrCoeff f g (fun ℓ ↦ (hf ℓ).memLp_two)
        (fun ℓ ↦ (hg ℓ).memLp_two) w ht).tsum_eq.symm
    have hb1_le : b 1 ≤ 1 := by
      calc b 1 ≤ ∑ ℓ, w ℓ * 1 := Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left
              ((le_abs_self _).trans (abs_gaussianCorrCoeff_one_le_one (hf ℓ) (hg ℓ))) (hw_nn ℓ)
        _ = 1 := by simp [hw_sum]
    have hb3_aff : (1 + lam) * b 1 - (lam + 5 / 6) ≤ b 3 := by
      have hlin : (1 + lam) * b 1 - (lam + 5 / 6) =
          ∑ ℓ, w ℓ * ((1 + lam) * gaussianCorrCoeff (f ℓ) (g ℓ) 1 - (lam + 5 / 6)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul,
          b, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
      rw [hlin]
      exact Finset.sum_le_sum fun ℓ _ ↦
        mul_le_mul_of_nonneg_left (haff k hk1 (f ℓ) (g ℓ) (hf ℓ) (hg ℓ)) (hw_nn ℓ)
    exact admissible_le_of_affine_coeff_bound hb0 hb2 hb1_pos hb1_le hbsum hH hlam hb3_aff hadm
  -- Take `γ → π / (2 * K_G)` from below.
  have hγs_le : Real.pi / (2 * grothendieckConstant) ≤ Γ := by
    set γs := Real.pi / (2 * grothendieckConstant)
    have hγs_pos : 0 < γs := div_pos Real.pi_pos (mul_pos two_pos grothendieckConstant_pos)
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set γ := max (γs / 2) (γs - ε / 2)
    have hγ_pos : 0 < γ := lt_max_of_lt_left (half_pos hγs_pos)
    have hγ_lt : γ < γs := max_lt (half_lt_self hγs_pos) (by linarith)
    have hle := hbar γ hγ_pos hγ_lt
    linarith [le_max_right (γs / 2) (γs - ε / 2)]
  dsimp [Γ] at hγs_le
  have hKG := grothendieckConstant_pos
  rw [div_le_div_iff₀ (by positivity) h1lam] at hγs_le
  rw [div_le_iff₀ (by positivity)]
  linarith

-- Non-vacuity: the hyperplane scheme witnesses a sharp boundary point `(b_1, b_3) = (1, 1 / 6)`
-- with `krivineRadius = log (1 + √2) ≤ 11 / 12`.
example : ∃ (f : (Fin 1 → ℝ) → ℝ), IsOddSignFun f ∧
    gaussianCorrCoeff f f 1 = 1 ∧ gaussianCorrCoeff f f 3 = 1 / 6 :=
  ⟨hyperplaneSign, isOddSignFun_hyperplaneSign,
    gaussianCorrCoeff_hyperplaneSign_one, gaussianCorrCoeff_hyperplaneSign_three⟩

end PaperLib.Grothendieck
