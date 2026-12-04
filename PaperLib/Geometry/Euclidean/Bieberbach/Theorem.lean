module

public import PaperLib.Geometry.Euclidean.Bieberbach.Basic
public import PaperLib.Geometry.Euclidean.Bieberbach.Minkowski
public import Mathlib.GroupTheory.Nilpotent

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Bieberbach's First Theorem and the Small-Displacement Translation Lemma

This module proves Bieberbach's First Theorem with the uniform Minkowski index bound
$J(k) = \max(2, 3^{k^2})$, the pure-translation theorem for nilpotent crystallographic groups,
and the quantitative small-displacement translation lemma:

* **Commutator shrinking and Cesàro rigidity**: operator-norm and translation-norm bounds on
  commutators of Euclidean isometries, the elementary Cesàro rigidity lemma for linear isometries
  (`EuclideanGeometry.eq_one_of_opNorm_pow_sub_one_le`), unipotent rigidity
  $\ker((A - I)^n) = \ker(A - I)$ (`EuclideanGeometry.apply_eq_self_of_sub_one_pow_eq_zero`),
  and pairwise commutativity of elements with $\|R(g) - I\|_{\mathrm{op}} < 1/4$ in any metrically
  proper subgroup (`EuclideanGeometry.commute_of_isMetricallyProperAction_of_opNorm_lt`).
* **Bieberbach's First Theorem**: for every crystallographic group
  $G \le \mathrm{Isom}(\mathbb{R}^k)$, the normal subgroup
  $\mathcal{L}(G) = G \cap \mathrm{Transl}(\mathbb{R}^k)$ is a full-rank $\mathbb{Z}$-lattice
  (`IsZLattice ℝ (translationSubmodule G)`), isomorphic to `Multiplicative (Fin k → ℤ)`, of finite
  index at most `EuclideanGeometry.bieberbachIndexBound k`
  (`EuclideanGeometry.bieberbach_first_theorem`). As a corollary, every nilpotent crystallographic
  group acts purely by translations
  (`EuclideanGeometry.le_translationSubgroup_of_isCrystallographic_of_isNilpotent`).
* **Small-displacement translation lemma**: via the real spectral theorem on the symmetric
  operator $\frac{1}{2}(A + A^{-1})$ and Chebyshev cosine recurrence, any nontrivial finite-order
  linear isometry $A$ with $A^j = I$ ($2 \le j \le J$) moves some unit vector by at least
  $2 \sin(\pi / J)$ (`EuclideanGeometry.exists_unit_norm_apply_sub_ge_two_sin`). Consequently, for
  $0 < r < r_k := \sqrt{2 \sin(\pi / J(k))}$, every $g \in G$ satisfying $d(x, g(x)) < r$ for all
  $x \in B(0, 1/r)$ is a pure translation
  (`EuclideanGeometry.mem_translationSubgroup_of_dist_lt_bieberbachSmallRadius`).

## Main declarations

* `EuclideanGeometry.opNorm_commutator_sub_one_le`,
  `EuclideanGeometry.norm_eucTrans_commutator_le`,
  `EuclideanGeometry.eq_one_of_opNorm_pow_sub_one_le`,
  `EuclideanGeometry.apply_eq_self_of_sub_one_pow_eq_zero`,
  `EuclideanGeometry.commute_of_isMetricallyProperAction_of_opNorm_lt`.
* `EuclideanGeometry.isZLattice_translationSubmodule_of_isCrystallographic`,
  `EuclideanGeometry.index_maximalTranslationLattice_le_bieberbachIndexBound`,
  `EuclideanGeometry.bieberbach_first_theorem`,
  `EuclideanGeometry.le_translationSubgroup_of_isCrystallographic_of_isNilpotent`.
* `EuclideanGeometry.exists_unit_norm_apply_sub_ge_two_sin`,
  `EuclideanGeometry.bieberbachSmallRadius`, `EuclideanGeometry.bieberbachSmallRadius_def`,
  `EuclideanGeometry.bieberbachSmallRadius_pos`,
  `EuclideanGeometry.mem_translationSubgroup_of_dist_lt_bieberbachSmallRadius`.
-/

@[expose] public section

open scoped InnerProductSpace commutatorElement

namespace EuclideanGeometry

section CommutatorShrinking

variable {k : ℕ}

/-- Operator-norm commutator inequality for linear isometries on $\mathbb{R}^k$:
$\|[A, B] - I\|_{\mathrm{op}} \le 2 \|A - I\|_{\mathrm{op}} \|B - I\|_{\mathrm{op}}$. -/
theorem opNorm_commutator_sub_one_le
    (A B : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) :
    ‖(A * B * A⁻¹ * B⁻¹).toContinuousLinearMap - ContinuousLinearMap.id ℝ _‖ ≤
      2 * ‖A.toContinuousLinearMap - ContinuousLinearMap.id ℝ _‖ *
        ‖B.toContinuousLinearMap - ContinuousLinearMap.id ℝ _‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  let IA := A.toContinuousLinearMap - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))
  let IB := B.toContinuousLinearMap - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))
  let y : EuclideanSpace ℝ (Fin k) := (B * A)⁻¹ x
  have hy_norm : ‖y‖ = ‖x‖ := (B * A)⁻¹.norm_map x
  have hid : ((A * B * A⁻¹ * B⁻¹).toContinuousLinearMap -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))) x =
      IA (IB y) - IB (IA y) := by
    have hx_eq : x = (B * A) y := ((B * A).apply_symm_apply x).symm
    have hx_eq' : x = B (A y) := hx_eq
    have h1 : (A * B * A⁻¹ * B⁻¹) x = A (B y) := by
      have hmul : (A * B * A⁻¹ * B⁻¹) * (B * A) = A * B := by group
      have hcomp : ((A * B * A⁻¹ * B⁻¹) * (B * A)) y = (A * B) y := congrArg (fun f ↦ f y) hmul
      simpa only [LinearIsometryEquiv.coe_mul, Function.comp_apply, ← hx_eq'] using hcomp
    change (A * B * A⁻¹ * B⁻¹) x - x = (A (B y - y) - (B y - y)) - (B (A y - y) - (A y - y))
    rw [h1, hx_eq', map_sub, map_sub]
    abel
  change ‖((A * B * A⁻¹ * B⁻¹).toContinuousLinearMap -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))) x‖ ≤ _
  rw [hid]
  calc ‖IA (IB y) - IB (IA y)‖
      ≤ ‖IA (IB y)‖ + ‖IB (IA y)‖ := norm_sub_le _ _
    _ ≤ ‖IA‖ * (‖IB‖ * ‖y‖) + ‖IB‖ * (‖IA‖ * ‖y‖) := by
        refine add_le_add ?_ ?_
        · exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        · exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
    _ = 2 * ‖IA‖ * ‖IB‖ * ‖x‖ := by rw [hy_norm]; ring

/-- Translation-norm bound for the commutator $g h g^{-1} h^{-1}$ of two Euclidean isometries:
$\|t([g, h])\| \le \|R(g) - I\|_{\mathrm{op}}\|t(h)\| + \|R(h) - I\|_{\mathrm{op}}\|t(g)\|$. -/
theorem norm_eucTrans_commutator_le
    (g h : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) :
    ‖eucTrans (g * h * g⁻¹ * h⁻¹)‖ ≤
      ‖(eucRot g).toContinuousLinearMap - ContinuousLinearMap.id ℝ _‖ * ‖eucTrans h‖ +
      ‖(eucRot h).toContinuousLinearMap - ContinuousLinearMap.id ℝ _‖ * ‖eucTrans g‖ := by
  rw [eucTrans_commutator]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [(eucRot g * eucRot h).norm_map]
    let u := (eucRot g)⁻¹ ((eucRot h)⁻¹ (eucTrans h))
    have hu : (eucRot h)⁻¹ (eucTrans h) - (eucRot g)⁻¹ ((eucRot h)⁻¹ (eucTrans h)) =
        ((eucRot g).toContinuousLinearMap -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))) u := by
      simp [u]
    rw [hu]
    calc ‖((eucRot g).toContinuousLinearMap -
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))) u‖
        ≤ ‖(eucRot g).toContinuousLinearMap -
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))‖ * ‖u‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖(eucRot g).toContinuousLinearMap - ContinuousLinearMap.id ℝ _‖ * ‖eucTrans h‖ := by
          simp [u]
  · rw [(eucRot g).norm_map]
    let w := (eucRot g)⁻¹ (eucTrans g)
    have hw : w - eucRot h w =
        -(((eucRot h).toContinuousLinearMap -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))) w) := by
      simp
    change ‖w - eucRot h w‖ ≤ _
    rw [hw, norm_neg]
    calc ‖((eucRot h).toContinuousLinearMap -
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))) w‖
        ≤ ‖(eucRot h).toContinuousLinearMap -
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))‖ * ‖w‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖(eucRot h).toContinuousLinearMap - ContinuousLinearMap.id ℝ _‖ * ‖eucTrans g‖ := by
          simp [w]

/-- **Cesàro rigidity for linear isometries**: if $C \in \mathrm{O}(k)$ satisfies
$\|C^m - I\|_{\mathrm{op}} \le \rho < 1$ for all $m \in \mathbb{N}$, then $C = I$. -/
theorem eq_one_of_opNorm_pow_sub_one_le
    (C : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
    {ρ : ℝ} (hρ : ρ < 1)
    (hbound : ∀ m : ℕ, ‖(C ^ m).toContinuousLinearMap - ContinuousLinearMap.id ℝ _‖ ≤ ρ) :
    C = 1 := by
  refine LinearIsometryEquiv.ext fun u ↦ ?_
  let w : EuclideanSpace ℝ (Fin k) := C u - u
  suffices hw : ‖w‖ = 0 by
    exact sub_eq_zero.mp (norm_eq_zero.mp hw)
  by_contra hne
  have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hne)
  have h1ρ : 0 < 1 - ρ := by linarith
  have hle : ∀ N : ℕ, (N : ℝ) * (1 - ρ) * ‖w‖ ≤ 2 * ‖u‖ := by
    intro N
    have htele : ∑ m ∈ Finset.range N, (C ^ m) w = (C ^ N) u - u := by
      have hterm : ∀ m : ℕ, (C ^ m) w = (C ^ (m + 1)) u - (C ^ m) u := fun m ↦ by
        simp [w, map_sub, pow_succ, LinearIsometryEquiv.coe_mul]
      simp_rw [hterm]
      simpa using Finset.sum_range_sub (fun m ↦ (C ^ m) u) N
    have hdecomp : (N : ℝ) • w =
        (∑ m ∈ Finset.range N, (w - (C ^ m) w)) + ((C ^ N) u - u) := by
      rw [← htele, Finset.sum_sub_distrib, sub_add_cancel, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℝ]
    have hnorm_le : (N : ℝ) * ‖w‖ ≤ (N : ℝ) * ρ * ‖w‖ + 2 * ‖u‖ := by
      calc (N : ℝ) * ‖w‖ = ‖(N : ℝ) • w‖ := by
            rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg N)]
        _ = ‖(∑ m ∈ Finset.range N, (w - (C ^ m) w)) + ((C ^ N) u - u)‖ := by rw [hdecomp]
        _ ≤ ‖∑ m ∈ Finset.range N, (w - (C ^ m) w)‖ + ‖(C ^ N) u - u‖ := norm_add_le _ _
        _ ≤ (∑ m ∈ Finset.range N, ‖w - (C ^ m) w‖) + (‖(C ^ N) u‖ + ‖u‖) :=
            add_le_add (norm_sum_le _ _) (norm_sub_le _ _)
        _ ≤ (∑ _m ∈ Finset.range N, ρ * ‖w‖) + 2 * ‖u‖ := by
            refine add_le_add (Finset.sum_le_sum fun m _ ↦ ?_) ?_
            · have hneg : w - (C ^ m) w =
                  -(((C ^ m).toContinuousLinearMap -
                    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))) w) := by simp
              rw [hneg, norm_neg]
              exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (hbound m) (norm_nonneg w))
            · rw [(C ^ N).norm_map]; linarith
        _ = (N : ℝ) * ρ * ‖w‖ + 2 * ‖u‖ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖u‖ / ((1 - ρ) * ‖w‖))
  have hprod_pos : 0 < (1 - ρ) * ‖w‖ := mul_pos h1ρ hw_pos
  have hgt : 2 * ‖u‖ < (N : ℝ) * (1 - ρ) * ‖w‖ := by
    have := (div_lt_iff₀ hprod_pos).mp hN
    linarith
  linarith [hle N]

/-- For any linear isometry $A$ of $\mathbb{R}^k$ and any $n \ge 1$,
$\ker((A - I)^n) = \ker(A - I)$. -/
theorem apply_eq_self_of_sub_one_pow_eq_zero
    (A : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
    {v : EuclideanSpace ℝ (Fin k)} {n : ℕ}
    (h : ((A.toLinearMap - LinearMap.id :
      Module.End ℝ (EuclideanSpace ℝ (Fin k))) ^ n) v = 0) :
    A v = v := by
  let T : Module.End ℝ (EuclideanSpace ℝ (Fin k)) := A.toLinearMap - LinearMap.id
  change (T ^ n) v = 0 at h
  induction n with
  | zero =>
    have hv0 : v = 0 := by simpa using h
    simp [hv0]
  | succ m ih =>
    cases m with
    | zero =>
      have : A v - v = 0 := by simpa [T] using h
      exact sub_eq_zero.mp this
    | succ r =>
      apply ih
      let w : EuclideanSpace ℝ (Fin k) := (T ^ (r + 1)) v
      have hTw : T w = 0 := by
        change T ((T ^ (r + 1)) v) = 0
        rw [← mul_apply_eq_comp, ← pow_succ']
        exact h
      have hAw : A w = w := sub_eq_zero.mp hTw
      have hw_range : w ∈ LinearMap.range T := by
        refine ⟨(T ^ r) v, ?_⟩
        change T ((T ^ r) v) = (T ^ (r + 1)) v
        rw [← mul_apply_eq_comp, ← pow_succ']
      obtain ⟨x, hx⟩ := hw_range
      have hinner : ⟪w, w⟫_ℝ = 0 := by
        calc ⟪w, w⟫_ℝ = ⟪T x, w⟫_ℝ := by rw [hx]
          _ = ⟪A x - x, w⟫_ℝ := rfl
          _ = 0 := by rw [inner_sub_left, ← hAw, A.inner_map_map, hAw, sub_self]
      exact inner_self_eq_zero.mp hinner

/-- In any metrically proper subgroup $G \le \mathrm{Isom}(\mathbb{R}^k)$, any two elements
$g, h \in G$ whose linear parts satisfy $\|R(g) - I\|_{\mathrm{op}} < 1/4$ and
$\|R(h) - I\|_{\mathrm{op}} < 1/4$ commute. -/
theorem commute_of_isMetricallyProperAction_of_opNorm_lt
    {G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))}
    (hprop : MulAction.IsMetricallyProperAction G (EuclideanSpace ℝ (Fin k)))
    {g h : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)}
    (hg : g ∈ G) (hh : h ∈ G)
    (hRg : ‖(eucRot g).toContinuousLinearMap - ContinuousLinearMap.id ℝ _‖ < 1 / 4)
    (hRh : ‖(eucRot h).toContinuousLinearMap - ContinuousLinearMap.id ℝ _‖ < 1 / 4) :
    g * h = h * g := by
  have hstep : ∀ (u w : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)),
      u ∈ G → w ∈ G →
      ‖(eucRot u).toContinuousLinearMap - ContinuousLinearMap.id ℝ _‖ < 1 / 4 →
      ‖(eucRot w).toContinuousLinearMap - ContinuousLinearMap.id ℝ _‖ < 1 / 4 →
      eucRot (u * w * u⁻¹ * w⁻¹) = 1 ∧
        eucRot u (eucTrans (u * w * u⁻¹ * w⁻¹)) = eucTrans (u * w * u⁻¹ * w⁻¹) := by
    intro u w hu hw hRu hRw
    let seq : ℕ → EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k) :=
      Nat.rec w fun _ prev ↦ u * prev * u⁻¹ * prev⁻¹
    have hseq_mem : ∀ n, seq n ∈ G := fun n ↦ by
      induction n with
      | zero => exact hw
      | succ n ih => exact G.mul_mem (G.mul_mem (G.mul_mem hu ih) (G.inv_mem hu)) (G.inv_mem ih)
    let α : ℝ := ‖(eucRot u).toContinuousLinearMap - ContinuousLinearMap.id ℝ _‖
    let β₀ : ℝ := ‖(eucRot w).toContinuousLinearMap - ContinuousLinearMap.id ℝ _‖
    have hα_nn : 0 ≤ α := norm_nonneg _
    have hβ₀_nn : 0 ≤ β₀ := norm_nonneg _
    have hseq_rot : ∀ n,
        ‖(eucRot (seq n)).toContinuousLinearMap - ContinuousLinearMap.id ℝ _‖ ≤
          (1 / 2 : ℝ) ^ n * β₀ := by
      intro n
      induction n with
      | zero => simp [seq, β₀]
      | succ n ih =>
        have hrec : eucRot (seq (n + 1)) =
            eucRot u * eucRot (seq n) * (eucRot u)⁻¹ * (eucRot (seq n))⁻¹ := by
          simp [seq]
        rw [hrec]
        calc ‖(eucRot u * eucRot (seq n) * (eucRot u)⁻¹ * (eucRot (seq n))⁻¹).toContinuousLinearMap
                - ContinuousLinearMap.id ℝ _‖
            ≤ 2 * α * ‖(eucRot (seq n)).toContinuousLinearMap - ContinuousLinearMap.id ℝ _‖ :=
              opNorm_commutator_sub_one_le _ _
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * β₀) := by
              have h2α : 2 * α ≤ 1 / 2 := by linarith
              have h1 : 2 * α * ‖(eucRot (seq n)).toContinuousLinearMap -
                  ContinuousLinearMap.id ℝ _‖ ≤ (1 / 2) * ‖(eucRot (seq n)).toContinuousLinearMap -
                  ContinuousLinearMap.id ℝ _‖ :=
                mul_le_mul_of_nonneg_right h2α (norm_nonneg _)
              exact h1.trans (mul_le_mul_of_nonneg_left ih (by positivity))
          _ = (1 / 2 : ℝ) ^ (n + 1) * β₀ := by rw [pow_succ']; ring
    let M : ℝ := max ‖eucTrans w‖ (4 * β₀ * ‖eucTrans u‖)
    have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left _ _)
    have hseq_trans : ∀ n, ‖eucTrans (seq n)‖ ≤ (1 / 2 : ℝ) ^ n * M := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero, one_mul]
        exact le_max_left ‖eucTrans w‖ (4 * β₀ * ‖eucTrans u‖)
      | succ n ih =>
        have hle := norm_eucTrans_commutator_le u (seq n)
        change ‖eucTrans (u * seq n * u⁻¹ * (seq n)⁻¹)‖ ≤ _
        have h1 : α * ‖eucTrans (seq n)‖ ≤ (1 / 4) * ((1 / 2 : ℝ) ^ n * M) := by
          have := mul_le_mul_of_nonneg_right hRu.le (norm_nonneg (eucTrans (seq n)))
          exact this.trans (mul_le_mul_of_nonneg_left ih (by positivity))
        have h2 : ‖(eucRot (seq n)).toContinuousLinearMap - ContinuousLinearMap.id ℝ _‖ *
            ‖eucTrans u‖ ≤ (1 / 4) * ((1 / 2 : ℝ) ^ n * M) := by
          have h4 : 4 * β₀ * ‖eucTrans u‖ ≤ M := le_max_right _ _
          have := mul_le_mul_of_nonneg_right (hseq_rot n) (norm_nonneg (eucTrans u))
          calc ‖(eucRot (seq n)).toContinuousLinearMap - ContinuousLinearMap.id ℝ _‖ *
                ‖eucTrans u‖
              ≤ (1 / 2 : ℝ) ^ n * β₀ * ‖eucTrans u‖ := this
            _ = (1 / 4) * ((1 / 2 : ℝ) ^ n * (4 * β₀ * ‖eucTrans u‖)) := by ring
            _ ≤ (1 / 4) * ((1 / 2 : ℝ) ^ n * M) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact mul_le_mul_of_nonneg_left h4 (by positivity)
        have hsum : (1 / 4) * ((1 / 2 : ℝ) ^ n * M) + (1 / 4) * ((1 / 2 : ℝ) ^ n * M) =
            (1 / 2 : ℝ) ^ (n + 1) * M := by rw [pow_succ']; ring
        linarith
    -- Discreteness forces `seq N = 1` for some `N`.
    have hexN : ∃ N : ℕ, seq N = 1 := by
      classical
      let F : Set G := MulAction.orbitReturnSet G (0 : EuclideanSpace ℝ (Fin k)) M
      have hF_fin : F.Finite := hprop (0 : EuclideanSpace ℝ (Fin k)) M
      let F' : Finset G := (hF_fin.toFinset).erase 1
      let size : G → ℝ := fun x ↦
        max ‖eucTrans x.1‖ ‖(eucRot x.1).toContinuousLinearMap - ContinuousLinearMap.id ℝ _‖
      have hsize_pos : ∀ x ∈ F', 0 < size x := by
        intro x hx
        have hxne : x ≠ 1 := (Finset.mem_erase.mp hx).1
        by_contra hle
        push Not at hle
        have ht0 : eucTrans x.1 = 0 :=
          norm_eq_zero.mp (le_antisymm (le_trans (le_max_left _ _) hle) (norm_nonneg _))
        have hR0 : (eucRot x.1).toContinuousLinearMap - ContinuousLinearMap.id ℝ _ = 0 :=
          norm_eq_zero.mp (le_antisymm (le_trans (le_max_right _ _) hle) (norm_nonneg _))
        have hR1 : eucRot x.1 = 1 := LinearIsometryEquiv.ext fun z ↦ by
          have := congrArg (fun f ↦ f z) (sub_eq_zero.mp hR0)
          simpa using this
        exact hxne (Subtype.ext (isometryEquiv_ext_eucRot_eucTrans (by simpa using hR1)
          (by simpa using ht0)))
      have hseq_in_F : ∀ n, (⟨seq n, hseq_mem n⟩ : G) ∈ F := fun n ↦ by
        rw [MulAction.mem_orbitReturnSet_iff]
        change dist (seq n 0) 0 ≤ M
        rw [dist_zero_right]
        have hpow_le : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        exact (hseq_trans n).trans (by nlinarith)
      by_cases hF'empty : F' = ∅
      · refine ⟨0, ?_⟩
        have hmem : (⟨seq 0, hseq_mem 0⟩ : G) ∈ hF_fin.toFinset :=
          hF_fin.mem_toFinset.mpr (hseq_in_F 0)
        have hG1 : (⟨seq 0, hseq_mem 0⟩ : G) = 1 := by
          by_contra hne
          have : (⟨seq 0, hseq_mem 0⟩ : G) ∈ F' := Finset.mem_erase.mpr ⟨hne, hmem⟩
          rw [hF'empty] at this
          exact Finset.notMem_empty _ this
        exact congrArg Subtype.val hG1
      · have hne' : F'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF'empty
        let δ : ℝ := F'.inf' hne' size
        have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne').mpr hsize_pos
        let C₀ : ℝ := max M β₀ + 1
        have hC₀_pos : 0 < C₀ := by positivity
        have htend : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * C₀) Filter.atTop (nhds 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
            (by norm_num) (by norm_num)).mul_const C₀
        obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hδ_pos)).exists
        refine ⟨N, ?_⟩
        have hGN : (⟨seq N, hseq_mem N⟩ : G) = 1 := by
          by_contra hseq_ne
          have hmem' : (⟨seq N, hseq_mem N⟩ : G) ∈ F' :=
            Finset.mem_erase.mpr ⟨hseq_ne, hF_fin.mem_toFinset.mpr (hseq_in_F N)⟩
          have hge_δ : δ ≤ size ⟨seq N, hseq_mem N⟩ := Finset.inf'_le size hmem'
          have hlt_δ : size ⟨seq N, hseq_mem N⟩ < δ := by
            refine max_lt ?_ ?_
            · calc ‖eucTrans (seq N)‖ ≤ (1 / 2 : ℝ) ^ N * M := hseq_trans N
                _ < (1 / 2 : ℝ) ^ N * C₀ := by
                    refine mul_lt_mul_of_pos_left ?_ (by positivity)
                    linarith [le_max_left M β₀]
                _ < δ := hN
            · calc ‖(eucRot (seq N)).toContinuousLinearMap - ContinuousLinearMap.id ℝ _‖
                  ≤ (1 / 2 : ℝ) ^ N * β₀ := hseq_rot N
                _ < (1 / 2 : ℝ) ^ N * C₀ := by
                    refine mul_lt_mul_of_pos_left ?_ (by positivity)
                    linarith [le_max_right M β₀]
                _ < δ := hN
          linarith
        exact congrArg Subtype.val hGN
    obtain ⟨N, hN⟩ := hexN
    -- Downward induction from `N` to `1`: `eucRot (seq n) = 1` for all `n ≥ 1`.
    have hrot_down : ∀ d : ℕ, 1 ≤ N - d → eucRot (seq (N - d)) = 1 := by
      intro d
      induction d with
      | zero =>
        intro _
        simp [hN]
      | succ d ih =>
        intro hd
        have hnext : N - d = (N - (d + 1)) + 1 := by omega
        have hnext_ge : 1 ≤ N - d := by omega
        have hRnext : eucRot (seq (N - (d + 1) + 1)) = 1 := hnext ▸ ih hnext_ge
        set n := N - (d + 1)
        have hn1 : 1 ≤ n := hd
        set A := eucRot u
        set B := eucRot (seq (n - 1))
        set C := eucRot (seq n)
        have hC_def : C = A * B * A⁻¹ * B⁻¹ := by
          have hn_eq : n = (n - 1) + 1 := by omega
          have := congrArg eucRot (show seq n = u * seq (n - 1) * u⁻¹ * (seq (n - 1))⁻¹ by
            conv_lhs => rw [hn_eq])
          simpa [C, A, B] using this
        have hAC : A * C = C * A := by
          have h1 : A * C * A⁻¹ * C⁻¹ = 1 := by
            calc A * C * A⁻¹ * C⁻¹
                = eucRot (u * seq n * u⁻¹ * (seq n)⁻¹) := by
                  simp [A, C, eucRot_mul, eucRot_inv]
              _ = eucRot (seq (n + 1)) := rfl
              _ = 1 := hRnext
          calc A * C = (A * C * A⁻¹ * C⁻¹) * (C * A) := by group
            _ = C * A := by rw [h1, one_mul]
        have hCpow : ∀ m : ℕ, C ^ m = A ^ m * B * (A ^ m)⁻¹ * B⁻¹ := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            have hACm : A * C ^ m = C ^ m * A := by
              clear ihm
              induction m with
              | zero => simp
              | succ r ihr =>
                rw [pow_succ', ← mul_assoc, hAC, mul_assoc, ihr, ← mul_assoc]
            have hconj : A ^ m * B * (A ^ m)⁻¹ = C ^ m * B := by
              rw [ihm]; group
            calc C ^ (m + 1) = C ^ m * C := pow_succ C m
              _ = C ^ m * (A * B * A⁻¹ * B⁻¹) := by rw [hC_def]
              _ = (C ^ m * A) * B * A⁻¹ * B⁻¹ := by simp only [mul_assoc]
              _ = (A * C ^ m) * B * A⁻¹ * B⁻¹ := by rw [hACm]
              _ = A * (C ^ m * B) * A⁻¹ * B⁻¹ := by simp only [mul_assoc]
              _ = A * (A ^ m * B * (A ^ m)⁻¹) * A⁻¹ * B⁻¹ := by rw [hconj]
              _ = A ^ (m + 1) * B * (A ^ (m + 1))⁻¹ * B⁻¹ := by
                  rw [pow_succ', mul_inv_rev]; group
        have hB_lt : ‖B.toContinuousLinearMap - ContinuousLinearMap.id ℝ _‖ < 1 / 4 := by
          have hpow_le : (1 / 2 : ℝ) ^ (n - 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
          calc ‖B.toContinuousLinearMap - ContinuousLinearMap.id ℝ _‖
              ≤ (1 / 2 : ℝ) ^ (n - 1) * β₀ := hseq_rot (n - 1)
            _ ≤ β₀ := by nlinarith
            _ < 1 / 4 := hRw
        refine eq_one_of_opNorm_pow_sub_one_le C (ρ := 2 * ‖B.toContinuousLinearMap -
            ContinuousLinearMap.id ℝ _‖) (by linarith) fun m ↦ ?_
        rw [hCpow m]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
        let y : EuclideanSpace ℝ (Fin k) := (B * A ^ m)⁻¹ x
        have hy_norm : ‖y‖ = ‖x‖ := (B * A ^ m)⁻¹.norm_map x
        let IB := B.toContinuousLinearMap - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))
        have hrew : ((A ^ m * B * (A ^ m)⁻¹ * B⁻¹).toContinuousLinearMap -
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))) x =
            (A ^ m) (IB y) - IB ((A ^ m) y) := by
          have hx_eq : x = (B * A ^ m) y := ((B * A ^ m).apply_symm_apply x).symm
          have hx_eq' : x = B ((A ^ m) y) := hx_eq
          have h1 : (A ^ m * B * (A ^ m)⁻¹ * B⁻¹) x = (A ^ m) (B y) := by
            have hmul : (A ^ m * B * (A ^ m)⁻¹ * B⁻¹) * (B * A ^ m) = A ^ m * B := by group
            have hcomp : ((A ^ m * B * (A ^ m)⁻¹ * B⁻¹) * (B * A ^ m)) y = (A ^ m * B) y :=
              congrArg (fun f ↦ f y) hmul
            simpa only [LinearIsometryEquiv.coe_mul, Function.comp_apply, ← hx_eq'] using hcomp
          change (A ^ m * B * (A ^ m)⁻¹ * B⁻¹) x - x =
            (A ^ m) (B y - y) - (B ((A ^ m) y) - (A ^ m) y)
          rw [h1, hx_eq', map_sub]
          abel
        change ‖((A ^ m * B * (A ^ m)⁻¹ * B⁻¹).toContinuousLinearMap -
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))) x‖ ≤ _
        rw [hrew]
        calc ‖(A ^ m) (IB y) - IB ((A ^ m) y)‖
            ≤ ‖(A ^ m) (IB y)‖ + ‖IB ((A ^ m) y)‖ := norm_sub_le _ _
          _ = ‖IB y‖ + ‖IB ((A ^ m) y)‖ := by rw [(A ^ m).norm_map]
          _ ≤ ‖IB‖ * ‖y‖ + ‖IB‖ * ‖(A ^ m) y‖ :=
              add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
          _ = 2 * ‖IB‖ * ‖x‖ := by rw [(A ^ m).norm_map, hy_norm]; ring
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · have hw1 : w = 1 := hN
      simp [hw1]
    · have hR1 : eucRot (seq 1) = 1 := by
        simpa [Nat.sub_sub_self hN_pos] using hrot_down (N - 1) (by omega)
      refine ⟨hR1, ?_⟩
      let Tu : Module.End ℝ (EuclideanSpace ℝ (Fin k)) :=
        (eucRot u).toLinearMap - LinearMap.id
      have htrans_iter : ∀ m : ℕ,
          seq (m + 1) = IsometryEquiv.addRight ((Tu ^ m) (eucTrans (seq 1))) := by
        intro m
        induction m with
        | zero =>
          have hmem : seq 1 ∈ translationSubgroup k := mem_translationSubgroup_iff.mpr hR1
          obtain ⟨v, hv⟩ := mem_translationSubgroup_iff_exists.mp hmem
          have hveq : eucTrans (seq 1) = v := by rw [hv, eucTrans_addRight]
          change seq 1 = IsometryEquiv.addRight ((Tu ^ 0) (eucTrans (seq 1)))
          rw [pow_zero, one_apply_eq_self, hveq, ← hv]
        | succ m ih =>
          let v := (Tu ^ m) (eucTrans (seq 1))
          have hstep_eq : seq (m + 2) = u * IsometryEquiv.addRight v * u⁻¹ *
              (IsometryEquiv.addRight v)⁻¹ := by
            change u * seq (m + 1) * u⁻¹ * (seq (m + 1))⁻¹ = _
            rw [ih]
          have hinv_add : (IsometryEquiv.addRight v)⁻¹ = IsometryEquiv.addRight (-v) := by
            refine mul_left_cancel (a := IsometryEquiv.addRight v) ?_
            ext x; simp
          have hmul_add : IsometryEquiv.addRight (eucRot u v) * IsometryEquiv.addRight (-v) =
              IsometryEquiv.addRight (eucRot u v - v) := by
            refine IsometryEquiv.ext fun x ↦ ?_
            simp only [IsometryEquiv.mul_apply, IsometryEquiv.addRight_apply]
            abel
          rw [hstep_eq, conj_addRight, hinv_add, hmul_add]
          congr 1
          rw [pow_succ', mul_apply_eq_comp]
          rfl
      have hzero : (Tu ^ (N - 1)) (eucTrans (seq 1)) = 0 := by
        have h1 := htrans_iter (N - 1)
        rw [Nat.sub_add_cancel hN_pos, hN] at h1
        have := congrArg eucTrans h1
        simpa using this.symm
      exact apply_eq_self_of_sub_one_pow_eq_zero (eucRot u) hzero
  -- Apply `hstep` symmetrically to `(g, h)` and `(h, g)`.
  obtain ⟨hRgh, hAv⟩ := hstep g h hg hh hRg hRh
  obtain ⟨hRhg, hBnegv⟩ := hstep h g hh hg hRh hRg
  set c := g * h * g⁻¹ * h⁻¹
  set v := eucTrans c
  have hAB : eucRot g * eucRot h = eucRot h * eucRot g := by
    have h1 : eucRot g * eucRot h * (eucRot g)⁻¹ * (eucRot h)⁻¹ = 1 := by
      simpa [c] using hRgh
    calc eucRot g * eucRot h
        = (eucRot g * eucRot h * (eucRot g)⁻¹ * (eucRot h)⁻¹) * (eucRot h * eucRot g) := by group
      _ = eucRot h * eucRot g := by rw [h1, one_mul]
  have hcinv : h * g * h⁻¹ * g⁻¹ = c⁻¹ := by simp [c, mul_assoc]
  have hv_neg : eucTrans (h * g * h⁻¹ * g⁻¹) = -v := by
    rw [hcinv, eucTrans_inv, hRgh]
    simp [v]
  have hBv : eucRot h v = v := by
    rw [hv_neg, map_neg, neg_inj] at hBnegv
    exact hBnegv
  have hv_formula : v = (eucRot g (eucTrans h) - eucTrans h) -
      (eucRot h (eucTrans g) - eucTrans g) := by
    have hcomm_inv : (eucRot g * eucRot h) * (eucRot g)⁻¹ * (eucRot h)⁻¹ = 1 := by
      rw [hAB]; group
    have h1 : (eucRot g * eucRot h) ((eucRot h)⁻¹ (eucTrans h) -
        (eucRot g)⁻¹ ((eucRot h)⁻¹ (eucTrans h))) = eucRot g (eucTrans h) - eucTrans h := by
      rw [map_sub]
      congr 1
      · simp [LinearIsometryEquiv.coe_mul]
      · have : (eucRot g * eucRot h) ((eucRot g)⁻¹ ((eucRot h)⁻¹ (eucTrans h))) =
            ((eucRot g * eucRot h) * (eucRot g)⁻¹ * (eucRot h)⁻¹) (eucTrans h) := by
          simp [LinearIsometryEquiv.coe_mul]
        rw [this, hcomm_inv]
        rfl
    have h2 : eucRot g ((eucRot g)⁻¹ (eucTrans g) -
        eucRot h ((eucRot g)⁻¹ (eucTrans g))) = eucTrans g - eucRot h (eucTrans g) := by
      rw [map_sub]
      congr 1
      · exact (eucRot g).apply_symm_apply _
      · have : eucRot g (eucRot h ((eucRot g)⁻¹ (eucTrans g))) =
            (eucRot g * eucRot h * (eucRot g)⁻¹) (eucTrans g) := by
          simp [LinearIsometryEquiv.coe_mul]
        rw [this, hAB, mul_assoc, mul_inv_cancel, mul_one]
    have hc_eq := eucTrans_commutator g h
    change v = _ at hc_eq
    rw [hc_eq, h1, h2]
    abel
  have hinner : ⟪v, v⟫_ℝ = 0 := by
    have h1 : ⟪eucRot g (eucTrans h) - eucTrans h, v⟫_ℝ = 0 := by
      rw [inner_sub_left, ← hAv, (eucRot g).inner_map_map, hAv, sub_self]
    have h2 : ⟪eucRot h (eucTrans g) - eucTrans g, v⟫_ℝ = 0 := by
      rw [inner_sub_left, ← hBv, (eucRot h).inner_map_map, hBv, sub_self]
    have hsplit : ⟪(eucRot g (eucTrans h) - eucTrans h) -
        (eucRot h (eucTrans g) - eucTrans g), v⟫_ℝ = 0 := by
      rw [inner_sub_left, h1, h2, sub_self]
    simpa only [← hv_formula] using hsplit
  have hv0 : v = 0 := inner_self_eq_zero.mp hinner
  have hc1 : c = 1 := isometryEquiv_ext_eucRot_eucTrans (by simpa [c] using hRgh)
    (by simpa [v] using hv0)
  calc g * h = c * (h * g) := by simp [c, mul_assoc]
    _ = h * g := by rw [hc1, one_mul]

end CommutatorShrinking

/-! ### Bieberbach's First Theorem -/

section BieberbachFirstTheorem

variable {k : ℕ}

/-- The subgroup of $G$ generated by elements with $\|R(g) - I\|_{\mathrm{op}} < 1/4$ has finite
index in $G$. -/
private theorem finiteIndex_smallRotSubgroup
    (G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))) :
    let S : Set (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) :=
      {g ∈ G | ‖(eucRot g).toContinuousLinearMap - ContinuousLinearMap.id ℝ _‖ < 1 / 4}
    ((Subgroup.closure S).subgroupOf G).FiniteIndex := by
  intro S
  set H := Subgroup.closure S
  let SO : Set (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
    {T | ∀ x : EuclideanSpace ℝ (Fin k), ‖T x‖ = ‖x‖}
  have hSO_closed : IsClosed SO := by
    have hset : SO = ⋂ x : EuclideanSpace ℝ (Fin k),
        {T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) | ‖T x‖ = ‖x‖} := by
      ext T; simp [SO]
    rw [hset]
    exact isClosed_iInter fun x ↦
      isClosed_eq ((ContinuousLinearMap.apply ℝ _ x).continuous.norm) continuous_const
  have hSO_bdd : Bornology.IsBounded SO := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] _))
      (r := 1)).subset fun T hT ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ContinuousLinearMap.opNorm_le_bound T zero_le_one fun x ↦ by rw [hT x, one_mul]
  have hSO_comp : IsCompact SO := Metric.isCompact_of_isClosed_isBounded hSO_closed hSO_bdd
  have hcov : SO ⊆ ⋃ T ∈ SO, Metric.ball T (1 / 8 : ℝ) := fun T hT ↦
    Set.mem_biUnion hT (Metric.mem_ball_self (by norm_num))
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hSO_comp.elim_finite_subcover_image
    (fun T _ ↦ Metric.isOpen_ball) hcov
  have : Finite t := ht_fin.to_subtype
  have hmem_ball : ∀ q : G ⧸ H.subgroupOf G, ∃ T ∈ t,
      (eucRot (Quotient.out q).1).toContinuousLinearMap ∈ Metric.ball T (1 / 8 : ℝ) := fun q ↦ by
    have hSOq : (eucRot (Quotient.out q).1).toContinuousLinearMap ∈ SO := fun x ↦
      (eucRot (Quotient.out q).1).norm_map x
    simpa only [Set.mem_iUnion, exists_prop] using ht_cov hSOq
  choose φ hφ_mem hφ_ball using hmem_ball
  have hφ_inj : Function.Injective (fun q : G ⧸ H.subgroupOf G ↦ (⟨φ q, hφ_mem q⟩ : t)) := by
    intro q₁ q₂ hq
    have hT : φ q₁ = φ q₂ := congrArg Subtype.val hq
    let g₁ : G := Quotient.out q₁
    let g₂ : G := Quotient.out q₂
    have hdist : ‖(eucRot g₁.1).toContinuousLinearMap - (eucRot g₂.1).toContinuousLinearMap‖ <
        1 / 4 := by
      have h1 : dist (eucRot g₁.1).toContinuousLinearMap (φ q₁) < 1 / 8 := hφ_ball q₁
      have h2 : dist (eucRot g₂.1).toContinuousLinearMap (φ q₁) < 1 / 8 := hT ▸ hφ_ball q₂
      calc ‖(eucRot g₁.1).toContinuousLinearMap - (eucRot g₂.1).toContinuousLinearMap‖
          = dist (eucRot g₁.1).toContinuousLinearMap (eucRot g₂.1).toContinuousLinearMap :=
            (dist_eq_norm _ _).symm
        _ ≤ dist (eucRot g₁.1).toContinuousLinearMap (φ q₁) +
            dist (φ q₁) (eucRot g₂.1).toContinuousLinearMap := dist_triangle _ _ _
        _ < 1 / 8 + 1 / 8 := by rw [dist_comm (φ q₁)]; linarith
        _ = 1 / 4 := by norm_num
    have hnorm_inv : ‖(eucRot (g₁.1⁻¹ * g₂.1)).toContinuousLinearMap -
        ContinuousLinearMap.id ℝ _‖ ≤
        ‖(eucRot g₁.1).toContinuousLinearMap - (eucRot g₂.1).toContinuousLinearMap‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      have hrew : ((eucRot (g₁.1⁻¹ * g₂.1)).toContinuousLinearMap -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))) x =
          (eucRot g₁.1)⁻¹ (eucRot g₂.1 x - eucRot g₁.1 x) := by
        change eucRot (g₁.1⁻¹ * g₂.1) x - x = _
        rw [eucRot_mul, eucRot_inv, LinearIsometryEquiv.coe_mul, Function.comp_apply, map_sub]
        congr 1
        exact ((eucRot g₁.1).symm_apply_apply x).symm
      rw [hrew, (eucRot g₁.1)⁻¹.norm_map, norm_sub_rev]
      exact ContinuousLinearMap.le_opNorm
        ((eucRot g₁.1).toContinuousLinearMap - (eucRot g₂.1).toContinuousLinearMap) x
    have hmemS : g₁.1⁻¹ * g₂.1 ∈ S :=
      ⟨G.mul_mem (G.inv_mem g₁.2) g₂.2, lt_of_le_of_lt hnorm_inv hdist⟩
    have hmemH : g₁⁻¹ * g₂ ∈ H.subgroupOf G := Subgroup.subset_closure hmemS
    have hmk : QuotientGroup.mk g₁ = QuotientGroup.mk g₂ := QuotientGroup.eq.mpr hmemH
    rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
    exact hmk
  have : Finite (G ⧸ H.subgroupOf G) := Finite.of_injective _ hφ_inj
  exact Subgroup.finiteIndex_of_finite_quotient

/-- **Bieberbach's First Theorem (lattice part)**: for every crystallographic group
$G \le \mathrm{Isom}(\mathbb{R}^k)$, the maximal translation lattice $\mathcal{L}(G)$ has finite
index in $G$, is crystallographic, and its translation vectors form a full-rank $\mathbb{Z}$-lattice
(`IsZLattice ℝ`) in $\mathbb{R}^k$. -/
theorem isZLattice_translationSubmodule_of_isCrystallographic
    {G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))}
    (hG : IsCrystallographic G) :
    let : DiscreteTopology (translationSubmodule G) :=
      discreteTopology_translationSubmodule_of_isMetricallyProperAction hG.1
    ((maximalTranslationLattice G).subgroupOf G).FiniteIndex ∧
      IsZLattice ℝ (translationSubmodule G) := by
  let : DiscreteTopology (translationSubmodule G) :=
    discreteTopology_translationSubmodule_of_isMetricallyProperAction hG.1
  let S : Set (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) :=
    {g ∈ G | ‖(eucRot g).toContinuousLinearMap - ContinuousLinearMap.id ℝ _‖ < 1 / 4}
  let H := Subgroup.closure S
  have hHG : H ≤ G := (Subgroup.closure_le G).mpr fun _ hg ↦ hg.1
  have hHfin : (H.subgroupOf G).FiniteIndex := finiteIndex_smallRotSubgroup G
  have hHcryst : IsCrystallographic H := isCrystallographic_of_finiteIndex_le hHG hG hHfin
  have hScomm : ∀ u ∈ S, ∀ v ∈ S, u * v = v * u := fun u hu v hv ↦
    commute_of_isMetricallyProperAction_of_opNorm_lt hG.1 hu.1 hv.1 hu.2 hv.2
  have hHcomm : ∀ u ∈ H, ∀ v ∈ H, u * v = v * u := by
    intro u hu
    refine Subgroup.closure_induction (p := fun u _ ↦ ∀ v ∈ H, u * v = v * u)
      (fun s hs v hv ↦ ?_) (fun v _ ↦ by simp)
      (fun x y _ _ ihx ihy v hv ↦ by rw [mul_assoc, ihy v hv, ← mul_assoc, ihx v hv, mul_assoc])
      (fun x _ ihx v hv ↦ by
        have hxv := ihx v hv
        calc x⁻¹ * v = x⁻¹ * (v * x) * x⁻¹ := by group
          _ = x⁻¹ * (x * v) * x⁻¹ := by rw [← hxv]
          _ = v * x⁻¹ := by group) hu
    refine Subgroup.closure_induction (p := fun v _ ↦ s * v = v * s)
      (fun t ht ↦ hScomm s hs t ht) (by simp)
      (fun x y _ _ ihx ihy ↦ by rw [← mul_assoc, ihx, mul_assoc, ihy, ← mul_assoc])
      (fun x _ ihx ↦ by
        calc s * x⁻¹ = x⁻¹ * (x * s) * x⁻¹ := by group
          _ = x⁻¹ * (s * x) * x⁻¹ := by rw [← ihx]
          _ = x⁻¹ * s := by group) hv
  have hHtrans : H ≤ translationSubgroup k :=
    le_translationSubgroup_of_commute_of_cocompact hHcomm hHcryst.2
  have hHL : H ≤ maximalTranslationLattice G := le_inf hHG hHtrans
  have hHLsub : H.subgroupOf G ≤ (maximalTranslationLattice G).subgroupOf G := fun _ hx ↦ hHL hx
  have hLfin : ((maximalTranslationLattice G).subgroupOf G).FiniteIndex :=
    Subgroup.finiteIndex_of_le hHLsub
  have hLcryst : IsCrystallographic (maximalTranslationLattice G) :=
    isCrystallographic_of_finiteIndex_le inf_le_left hG hLfin
  have hL_eq : translationSubmodule (maximalTranslationLattice G) = translationSubmodule G := by
    ext v
    simp [mem_translationSubmodule_iff, mem_maximalTranslationLattice_iff]
  have hLatL : let : DiscreteTopology (translationSubmodule (maximalTranslationLattice G)) :=
      discreteTopology_translationSubmodule_of_isMetricallyProperAction hLcryst.1
    IsZLattice ℝ (translationSubmodule (maximalTranslationLattice G)) :=
    isZLattice_translationSubmodule_of_le_translationSubgroup hLcryst inf_le_right
  refine ⟨hLfin, ⟨?_⟩⟩
  rw [← hL_eq]
  exact hLatL.span_top

/-- **Bieberbach's First Theorem (uniform Minkowski index bound)**: for every crystallographic
group $G \le \mathrm{Isom}(\mathbb{R}^k)$, the index $[G : \mathcal{L}(G)]$ is at most
$3^{k^2} \le J(k) = \mathrm{bieberbachIndexBound}\,k$. -/
theorem index_maximalTranslationLattice_le_bieberbachIndexBound
    {G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))}
    (hG : IsCrystallographic G) :
    ((maximalTranslationLattice G).subgroupOf G).index ≤ bieberbachIndexBound k := by
  let : DiscreteTopology (translationSubmodule G) :=
    discreteTopology_translationSubmodule_of_isMetricallyProperAction hG.1
  obtain ⟨hLfin, hLat⟩ := isZLattice_translationSubmodule_of_isCrystallographic hG
  let : IsZLattice ℝ (translationSubmodule G) := hLat
  let : Module.Finite ℤ (translationSubmodule G) :=
    ZLattice.module_finite ℝ (translationSubmodule G)
  let : Module.Free ℤ (translationSubmodule G) :=
    ZLattice.module_free ℝ (translationSubmodule G)
  let b₀ := Module.Free.chooseBasis ℤ (translationSubmodule G)
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (translationSubmodule G)) =
      Fintype.card (Fin k) := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ (translationSubmodule G),
      finrank_euclideanSpace_fin, Fintype.card_fin]
  let b : Module.Basis (Fin k) ℤ (translationSubmodule G) :=
    b₀.reindex (Fintype.equivOfCardEq hcard)
  let rotEquiv (g : G) : translationSubmodule G ≃ₗ[ℤ] translationSubmodule G :=
    { toFun := fun v ↦ ⟨eucRot g.1 v.1, eucRot_mem_translationSubmodule g.2 v.2⟩
      invFun := fun v ↦ ⟨eucRot g.1⁻¹ v.1, eucRot_mem_translationSubmodule (G.inv_mem g.2) v.2⟩
      left_inv := fun v ↦ Subtype.ext (by
        change eucRot g.1⁻¹ (eucRot g.1 v.1) = v.1
        rw [eucRot_inv]; exact (eucRot g.1).symm_apply_apply v.1)
      right_inv := fun v ↦ Subtype.ext (by
        change eucRot g.1 (eucRot g.1⁻¹ v.1) = v.1
        rw [eucRot_inv]; exact (eucRot g.1).apply_symm_apply v.1)
      map_add' := fun u v ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun n v ↦ Subtype.ext (map_zsmul _ _ _) }
  let matHom : G →* GL (Fin k) ℤ :=
    { toFun := fun g ↦
        { val := LinearMap.toMatrix b b (rotEquiv g).toLinearMap
          inv := LinearMap.toMatrix b b (rotEquiv g).symm.toLinearMap
          val_inv := by
            rw [← LinearMap.toMatrix_comp b b b, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
              LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id]
          inv_val := by
            rw [← LinearMap.toMatrix_comp b b b, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
              LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id] }
      map_one' := Units.ext (by
        change LinearMap.toMatrix b b (rotEquiv 1).toLinearMap = 1
        have h1 : (rotEquiv 1).toLinearMap = LinearMap.id := by ext v; simp [rotEquiv]
        rw [h1, LinearMap.toMatrix_id])
      map_mul' := fun g₁ g₂ ↦ Units.ext (by
        have hmul : (rotEquiv (g₁ * g₂)).toLinearMap =
            (rotEquiv g₁).toLinearMap ∘ₗ (rotEquiv g₂).toLinearMap := by
          ext v; simp [rotEquiv, LinearIsometryEquiv.coe_mul]
        change LinearMap.toMatrix b b (rotEquiv (g₁ * g₂)).toLinearMap =
          LinearMap.toMatrix b b (rotEquiv g₁).toLinearMap *
            LinearMap.toMatrix b b (rotEquiv g₂).toLinearMap
        rw [hmul, LinearMap.toMatrix_comp b b b]) }
  have hker : matHom.ker = (maximalTranslationLattice G).subgroupOf G := by
    ext g
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_maximalTranslationLattice_iff,
      g.2, true_and]
    constructor
    · intro hM
      have hlin : (rotEquiv g).toLinearMap = LinearMap.id := by
        apply (LinearMap.toMatrix b b).injective
        rw [LinearMap.toMatrix_id]
        exact congrArg Units.val hM
      let bR : Module.Basis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) := b.ofZLatticeBasis ℝ
      refine LinearIsometryEquiv.ext fun x ↦ ?_
      have hlinR : (eucRot g.1).toLinearMap = LinearMap.id := by
        refine bR.ext fun i ↦ ?_
        have hi := congrArg (fun f ↦ (f (b i)).1) hlin
        simpa [bR, rotEquiv] using hi
      exact congrArg (fun f ↦ f x) hlinR
    · intro hR
      apply Units.ext
      have hlin : (rotEquiv g).toLinearMap = LinearMap.id := by
        ext v; simp [rotEquiv, hR]
      change LinearMap.toMatrix b b (rotEquiv g).toLinearMap = 1
      rw [hlin, LinearMap.toMatrix_id]
  let eQ : (G ⧸ matHom.ker) ≃* matHom.range := QuotientGroup.quotientKerEquivRange matHom
  have hfinQ : Finite (G ⧸ (maximalTranslationLattice G).subgroupOf G) :=
    Subgroup.finite_quotient_of_finiteIndex
  have hfinK : Finite (G ⧸ matHom.ker) := hker ▸ hfinQ
  have hfinR : Finite matHom.range := Finite.of_equiv _ eQ.toEquiv
  have hcard_eq : ((maximalTranslationLattice G).subgroupOf G).index = Nat.card matHom.range := by
    rw [Subgroup.index_eq_card, ← hker]
    exact Nat.card_congr eQ.toEquiv
  rw [hcard_eq]
  exact (natCard_le_three_pow_sq_of_finite_subgroup matHom.range).trans
    (three_pow_sq_le_bieberbachIndexBound k)

/-- **Bieberbach's First Theorem** (`Proposition 2.7`): for every crystallographic group
$G \le \mathrm{Isom}(\mathbb{R}^k)$, the maximal translation subgroup
$\mathcal{L}(G) = G \cap \mathrm{Transl}(\mathbb{R}^k)$ is normal in $G$, has finite index at most
$J(k) = \mathrm{bieberbachIndexBound}\,k$, has a full-rank $\mathbb{Z}$-lattice of translation
vectors (`IsZLattice ℝ`), and is isomorphic as a group to `Multiplicative (Fin k → ℤ)`. -/
theorem bieberbach_first_theorem
    {G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))}
    (hG : IsCrystallographic G) :
    let : DiscreteTopology (translationSubmodule G) :=
      discreteTopology_translationSubmodule_of_isMetricallyProperAction hG.1
    ((maximalTranslationLattice G).subgroupOf G).Normal ∧
      ((maximalTranslationLattice G).subgroupOf G).FiniteIndex ∧
      ((maximalTranslationLattice G).subgroupOf G).index ≤ bieberbachIndexBound k ∧
      IsZLattice ℝ (translationSubmodule G) ∧
      Nonempty (maximalTranslationLattice G ≃* Multiplicative (Fin k → ℤ)) := by
  let : DiscreteTopology (translationSubmodule G) :=
    discreteTopology_translationSubmodule_of_isMetricallyProperAction hG.1
  obtain ⟨hfin, hLat⟩ := isZLattice_translationSubmodule_of_isCrystallographic hG
  have hidx := index_maximalTranslationLattice_le_bieberbachIndexBound hG
  have hLcryst : IsCrystallographic (maximalTranslationLattice G) :=
    isCrystallographic_of_finiteIndex_le inf_le_left hG hfin
  have heq := mulEquiv_multiplicative_fin_int_of_le_translationSubgroup hLcryst inf_le_right
  exact ⟨inferInstance, hfin, hidx, hLat, heq⟩

/-- Every nilpotent crystallographic group $G \le \mathrm{Isom}(\mathbb{R}^k)$ acts purely by
translations (and hence is a free abelian lattice of rank $k$). -/
theorem le_translationSubgroup_of_isCrystallographic_of_isNilpotent
    {G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))}
    (hG : IsCrystallographic G) [Group.IsNilpotent G] :
    G ≤ translationSubgroup k := by
  let : DiscreteTopology (translationSubmodule G) :=
    discreteTopology_translationSubmodule_of_isMetricallyProperAction hG.1
  obtain ⟨_, hLat⟩ := isZLattice_translationSubmodule_of_isCrystallographic hG
  obtain ⟨m, hm⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp ‹Group.IsNilpotent G›
  intro g hg
  rw [mem_translationSubgroup_iff]
  set A := eucRot g
  let T : Module.End ℝ (EuclideanSpace ℝ (Fin k)) := A.toLinearMap - LinearMap.id
  have hfix_lat : ∀ v ∈ translationSubmodule G, A v = v := by
    intro v hv
    have hT_mem : ∀ n : ℕ, (T ^ n) v ∈ translationSubmodule G := by
      intro n
      induction n with
      | zero => simpa using hv
      | succ n ih =>
        have hsub := (translationSubmodule G).sub_mem (eucRot_mem_translationSubmodule hg ih) ih
        simpa [T, pow_succ', mul_apply_eq_comp, A] using hsub
    have hiter : ∀ n : ℕ,
        (⟨IsometryEquiv.addRight ((T ^ n) v), mem_translationSubmodule_iff.mp (hT_mem n)⟩ : G) ∈
          (⊤ : Subgroup G).lowerCentralSeries n := by
      intro n
      induction n with
      | zero => simp [Subgroup.lowerCentralSeries_zero]
      | succ n ih =>
        rw [Subgroup.lowerCentralSeries_succ]
        let gG : G := ⟨g, hg⟩
        let w : EuclideanSpace ℝ (Fin k) := (T ^ n) v
        let tG : G := ⟨IsometryEquiv.addRight w, mem_translationSubmodule_iff.mp (hT_mem n)⟩
        have hcomm_mem : ⁅tG, gG⁆⁻¹ ∈ ⁅(⊤ : Subgroup G).lowerCentralSeries n, ⊤⁆ :=
          Subgroup.inv_mem _ (Subgroup.commutator_mem_commutator ih (Subgroup.mem_top gG))
        have hcomm_eq : ⁅tG, gG⁆⁻¹ =
            (⟨IsometryEquiv.addRight ((T ^ (n + 1)) v),
              mem_translationSubmodule_iff.mp (hT_mem (n + 1))⟩ : G) := by
          apply Subtype.ext
          have hinv_comm : (⁅tG, gG⁆⁻¹ : G).1 = g * IsometryEquiv.addRight w * g⁻¹ *
              (IsometryEquiv.addRight w)⁻¹ := by
            have : ⁅tG, gG⁆⁻¹ = gG * tG * gG⁻¹ * tG⁻¹ := by rw [commutatorElement_def]; group
            simpa [tG, gG, mul_assoc] using congrArg Subtype.val this
          have hinv_add : (IsometryEquiv.addRight w)⁻¹ = IsometryEquiv.addRight (-w) := by
            refine mul_left_cancel (a := IsometryEquiv.addRight w) ?_
            ext x; simp
          have hmul_add : IsometryEquiv.addRight (A w) * IsometryEquiv.addRight (-w) =
              IsometryEquiv.addRight (A w - w) := by
            refine IsometryEquiv.ext fun x ↦ ?_
            simp only [IsometryEquiv.mul_apply, IsometryEquiv.addRight_apply]; abel
          rw [hinv_comm, conj_addRight, hinv_add, hmul_add]
          congr 1
          rw [pow_succ', mul_apply_eq_comp]; rfl
        rwa [← hcomm_eq]
    have hmem_m := hiter m
    rw [hm, Subgroup.mem_bot] at hmem_m
    have hpow0 : (T ^ m) v = 0 := by
      simpa using congrArg eucTrans (congrArg Subtype.val hmem_m)
    exact apply_eq_self_of_sub_one_pow_eq_zero A hpow0
  refine LinearIsometryEquiv.ext fun x ↦ ?_
  have hx : x ∈ Submodule.span ℝ (translationSubmodule G : Set (EuclideanSpace ℝ (Fin k))) := by
    rw [hLat.span_top]; trivial
  have hle : Submodule.span ℝ (translationSubmodule G : Set (EuclideanSpace ℝ (Fin k))) ≤
      LinearMap.ker T :=
    Submodule.span_le.mpr fun v hv ↦ sub_eq_zero.mpr (hfix_lat v hv)
  exact sub_eq_zero.mp (hle hx)

end BieberbachFirstTheorem

/-! ### Small-displacement translation lemma -/

section SmallDisplacement

variable {k : ℕ}

/-- Any nontrivial finite-order linear isometry $A \in \mathrm{O}(k)$ with $A^j = I$ and
$2 \le j \le J$ displaces some unit vector by at least $2 \sin(\pi / J)$. -/
theorem exists_unit_norm_apply_sub_ge_two_sin
    (A : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
    {j J : ℕ} (hj2 : 2 ≤ j) (hjJ : j ≤ J) (hpow : A ^ j = 1) (hAne : A ≠ 1) :
    ∃ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 ∧
      2 * Real.sin (Real.pi / (J : ℝ)) ≤ ‖A u - u‖ := by
  have hinv_apply : ∀ z, A⁻¹ z = A.symm z := fun _ ↦ rfl
  let S : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    ((2 : ℝ)⁻¹) • (A.toLinearMap + A⁻¹.toLinearMap)
  have hS_symm : S.IsSymmetric := by
    intro x y
    have h1 : ⟪A x, y⟫_ℝ = ⟪x, A⁻¹ y⟫_ℝ := by
      rw [← A.inner_map_map x (A⁻¹ y), hinv_apply, A.apply_symm_apply]
    have h2 : ⟪A⁻¹ x, y⟫_ℝ = ⟪x, A y⟫_ℝ := by
      rw [← A.inner_map_map (A⁻¹ x) y, hinv_apply, A.apply_symm_apply]
    change ⟪((2 : ℝ)⁻¹) • (A x + A⁻¹ x), y⟫_ℝ = ⟪x, ((2 : ℝ)⁻¹) • (A y + A⁻¹ y)⟫_ℝ
    rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, h1, h2]
    ring
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  let b := hS_symm.eigenvectorBasis hdim
  let lam := hS_symm.eigenvalues hdim
  have hex_i : ∃ i : Fin k, lam i < 1 := by
    by_contra hall
    push Not at hall
    apply hAne
    refine LinearIsometryEquiv.ext fun x ↦ ?_
    have hA_on_b : ∀ i : Fin k, A (b i) = b i := by
      intro i
      have hbi_norm : ‖b i‖ = 1 := b.orthonormal.1 i
      have hSbi : S (b i) = lam i • b i := hS_symm.apply_eigenvectorBasis hdim i
      have hinner_S : ⟪S (b i), b i⟫_ℝ = lam i := by
        rw [hSbi, real_inner_smul_left, real_inner_self_eq_norm_sq, hbi_norm]; ring
      have hinner_A : ⟪A (b i), b i⟫_ℝ = lam i := by
        have h2 : ⟪A⁻¹ (b i), b i⟫_ℝ = ⟪A (b i), b i⟫_ℝ := by
          rw [← A.inner_map_map (A⁻¹ (b i)) (b i), hinv_apply, A.apply_symm_apply, real_inner_comm]
        have hSexp : ⟪S (b i), b i⟫_ℝ = (2 : ℝ)⁻¹ * (⟪A (b i), b i⟫_ℝ + ⟪A⁻¹ (b i), b i⟫_ℝ) := by
          change ⟪((2 : ℝ)⁻¹) • (A (b i) + A⁻¹ (b i)), b i⟫_ℝ = _
          rw [real_inner_smul_left, inner_add_left]
        linarith
      have hsq : ‖A (b i) - b i‖ ^ 2 = 2 - 2 * lam i := by
        rw [norm_sub_sq_real, A.norm_map, hbi_norm, hinner_A]; ring
      have hzero : ‖A (b i) - b i‖ = 0 := by nlinarith [hall i, norm_nonneg (A (b i) - b i)]
      exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
    have hlin : A.toLinearMap = LinearMap.id :=
      b.toBasis.ext fun i ↦ by simpa using hA_on_b i
    exact congrArg (fun f ↦ f x) hlin
  obtain ⟨i, hi_lt⟩ := hex_i
  let u : EuclideanSpace ℝ (Fin k) := b i
  have hu_norm : ‖u‖ = 1 := b.orthonormal.1 i
  have hu_ne : u ≠ 0 := fun h0 ↦ by norm_num [h0] at hu_norm
  have hSu : S u = lam i • u := hS_symm.apply_eigenvectorBasis hdim i
  have hAu_sum : A u + A⁻¹ u = (2 * lam i) • u := by
    calc A u + A⁻¹ u = (2 : ℝ) • S u := by
          change _ = (2 : ℝ) • (((2 : ℝ)⁻¹) • (A u + A⁻¹ u))
          rw [smul_smul]; norm_num
      _ = (2 * lam i) • u := by rw [hSu, smul_smul]
  have hlam_ge : -1 ≤ lam i := by
    have hinner_S : ⟪S u, u⟫_ℝ = lam i := by
      rw [hSu, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm]; ring
    have hcs : |⟪S u, u⟫_ℝ| ≤ ‖S u‖ * ‖u‖ := abs_real_inner_le_norm _ _
    have hSn : ‖S u‖ ≤ 1 := by
      calc ‖S u‖ = (2 : ℝ)⁻¹ * ‖A u + A⁻¹ u‖ := by
            change ‖((2 : ℝ)⁻¹) • (A u + A⁻¹ u)‖ = _
            rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
        _ ≤ (2 : ℝ)⁻¹ * (‖A u‖ + ‖A⁻¹ u‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
        _ = 1 := by rw [A.norm_map, A⁻¹.norm_map, hu_norm]; norm_num
    rw [hinner_S, hu_norm, mul_one] at hcs
    linarith [(abs_le.mp (hcs.trans hSn)).1]
  let θ : ℝ := Real.arccos (lam i)
  have hcos : Real.cos θ = lam i := Real.cos_arccos hlam_ge hi_lt.le
  have hθ_pos : 0 < θ := by
    refine lt_of_le_of_ne (Real.arccos_nonneg (lam i)) fun h0 ↦ ?_
    have : lam i = 1 := by rw [← hcos, ← h0, Real.cos_zero]
    linarith
  have hθ_le : θ ≤ Real.pi := Real.arccos_le_pi (lam i)
  have hcheb : ∀ n : ℕ, (A ^ n) u + (A⁻¹ ^ n) u = (2 * Real.cos ((n : ℝ) * θ)) • u := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => simp [two_smul]
      | 1 => simpa [hcos] using hAu_sum
      | m + 2 =>
        have hm1 := ih (m + 1) (by omega)
        have hm0 := ih m (by omega)
        have hstep : (A ^ (m + 2)) u + (A⁻¹ ^ (m + 2)) u =
            (A ((A ^ (m + 1)) u + (A⁻¹ ^ (m + 1)) u) +
              A⁻¹ ((A ^ (m + 1)) u + (A⁻¹ ^ (m + 1)) u)) -
            ((A ^ m) u + (A⁻¹ ^ m) u) := by
          have h1 : A ((A⁻¹ ^ (m + 1)) u) = (A⁻¹ ^ m) u := by
            rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, hinv_apply,
              A.apply_symm_apply]
          have h2 : A⁻¹ ((A ^ (m + 1)) u) = (A ^ m) u := by
            rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, hinv_apply,
              A.symm_apply_apply]
          have h3 : A ((A ^ (m + 1)) u) = (A ^ (m + 2)) u := by
            rw [pow_succ' A (m + 1), LinearIsometryEquiv.coe_mul, Function.comp_apply]
          have h4 : A⁻¹ ((A⁻¹ ^ (m + 1)) u) = (A⁻¹ ^ (m + 2)) u := by
            rw [pow_succ' A⁻¹ (m + 1), LinearIsometryEquiv.coe_mul, Function.comp_apply]
          rw [map_add, map_add, h1, h2, h3, h4]; abel
        rw [hstep, hm1, hm0, map_smul, map_smul, ← smul_add, hAu_sum, smul_smul, ← sub_smul]
        congr 1
        have htrig : 2 * Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.cos θ -
            Real.cos ((m : ℝ) * θ) = Real.cos (((m + 2 : ℕ) : ℝ) * θ) := by
          have ha : (((m + 2 : ℕ) : ℝ) * θ) = (((m + 1 : ℕ) : ℝ) * θ) + θ := by push_cast; ring
          have hb : ((m : ℝ) * θ) = (((m + 1 : ℕ) : ℝ) * θ) - θ := by push_cast; ring
          rw [ha, hb, Real.cos_add, Real.cos_sub]; ring
        rw [← hcos]; linarith
  have hcos_j : Real.cos ((j : ℝ) * θ) = 1 := by
    have h1 := hcheb j
    have hinv_pow : A⁻¹ ^ j = 1 := by rw [inv_pow, hpow, inv_one]
    rw [hpow, hinv_pow] at h1
    have h2 : ((2 : ℝ) - 2 * Real.cos ((j : ℝ) * θ)) • u = 0 := by
      have : (2 : ℝ) • u = (2 * Real.cos ((j : ℝ) * θ)) • u := by simpa [two_smul] using h1
      rw [sub_smul, this, sub_self]
    linarith [(smul_eq_zero.mp h2).resolve_right hu_ne]
  have hθ_ge : 2 * Real.pi / (J : ℝ) ≤ θ := by
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff ((j : ℝ) * θ)).mp hcos_j
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have : 0 < (m : ℝ) * (2 * Real.pi) := hm.symm ▸ mul_pos hj_pos hθ_pos
      nlinarith [Real.pi_pos]
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by
      have hm_int : 0 < m := by exact_mod_cast hm_pos
      exact_mod_cast (by omega : (1 : ℤ) ≤ m)
    have h2pi_le : 2 * Real.pi ≤ (j : ℝ) * θ := by nlinarith [Real.pi_pos]
    have hjJ_real : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast hjJ
    rw [div_le_iff₀ hJ_pos]; nlinarith [hθ_pos]
  refine ⟨u, hu_norm, ?_⟩
  have hinner_A : ⟪A u, u⟫_ℝ = Real.cos θ := by
    have h1 := congrArg (fun v ↦ ⟪v, u⟫_ℝ) hAu_sum
    have h2 : ⟪A⁻¹ u, u⟫_ℝ = ⟪A u, u⟫_ℝ := by
      rw [← A.inner_map_map (A⁻¹ u) u, hinv_apply, A.apply_symm_apply, real_inner_comm]
    rw [inner_add_left, h2, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm] at h1
    rw [hcos]; linarith
  have hnorm_sq : ‖A u - u‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [norm_sub_sq_real, A.norm_map, hu_norm, hinner_A]
    have hdouble : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul' (θ / 2)
      rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at this
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    rw [hdouble]; ring
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hnorm_eq : ‖A u - u‖ = 2 * Real.sin (θ / 2) := by nlinarith [norm_nonneg (A u - u)]
  rw [hnorm_eq]
  have hJ_ge2 : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (by omega : 2 ≤ J)
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by linarith
  have hpiJ_le : Real.pi / (J : ℝ) ≤ θ / 2 := by
    have : 2 * (Real.pi / (J : ℝ)) = 2 * Real.pi / (J : ℝ) := by ring
    linarith
  have hsin_mono : Real.sin (Real.pi / (J : ℝ)) ≤ Real.sin (θ / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [div_pos Real.pi_pos hJ_pos, Real.pi_pos]) (by linarith) hpiJ_le
  linarith

/-- The small-displacement radius threshold
$r_k := \sqrt{2 \sin(\pi / J(k))}$ for the Bieberbach small-displacement translation lemma. -/
noncomputable def bieberbachSmallRadius (k : ℕ) : ℝ :=
  Real.sqrt (2 * Real.sin (Real.pi / (bieberbachIndexBound k : ℝ)))

/-- Definitional unfolding of `EuclideanGeometry.bieberbachSmallRadius`. -/
theorem bieberbachSmallRadius_def (k : ℕ) :
    bieberbachSmallRadius k =
      Real.sqrt (2 * Real.sin (Real.pi / (bieberbachIndexBound k : ℝ))) := rfl

/-- For every dimension $k \in \mathbb{N}$ (including $k = 0$),
`EuclideanGeometry.bieberbachSmallRadius k` is strictly positive. -/
theorem bieberbachSmallRadius_pos (k : ℕ) : 0 < bieberbachSmallRadius k :=
  Real.sqrt_pos.mpr (mul_pos two_pos (sin_pi_div_bieberbachIndexBound_pos k))

/-- **Small-displacement translation lemma** (`Lemma 2.8` / `\label{lemma-bieber}`): let $G$ be a
crystallographic group of $\mathbb{R}^k$ and let $0 < r < r_k$. If $g \in G$ satisfies
$d(x, g(x)) < r$ for all $x \in B(0, 1 / r)$, then $g$ is a pure translation. -/
theorem mem_translationSubgroup_of_dist_lt_bieberbachSmallRadius
    {G : Subgroup (EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k))}
    (hG : IsCrystallographic G) {r : ℝ} (hr_pos : 0 < r) (hr_lt : r < bieberbachSmallRadius k)
    {g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)} (hg : g ∈ G)
    (hdisp : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) (1 / r), dist x (g x) < r) :
    g ∈ translationSubgroup k := by
  by_contra hg_not_trans
  set A := eucRot g
  set b := eucTrans g
  have hAne : A ≠ 1 := fun h1 ↦ hg_not_trans (mem_translationSubgroup_iff.mpr h1)
  obtain ⟨_, hfin, hidx, _, _⟩ := bieberbach_first_theorem hG
  let L := (maximalTranslationLattice G).subgroupOf G
  let q : G ⧸ L := QuotientGroup.mk ⟨g, hg⟩
  have hfinQ : Finite (G ⧸ L) := Subgroup.finite_quotient_of_finiteIndex
  let j : ℕ := orderOf q
  have hj_pos : 0 < j := (isOfFinOrder_of_finite q).orderOf_pos
  have hj_ne1 : j ≠ 1 := fun h1 ↦
    hg_not_trans ((QuotientGroup.eq_one_iff _).mp (orderOf_eq_one_iff.mp h1)).2
  have hj_ge2 : 2 ≤ j := by omega
  have hj_le_card : j ≤ Nat.card (G ⧸ L) :=
    Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard q)
  have hj_le_J : j ≤ bieberbachIndexBound k := by
    have hcard_eq : Nat.card (G ⧸ L) = L.index := L.index_eq_card.symm
    have hidx' : L.index ≤ bieberbachIndexBound k := hidx
    omega
  have hApow : A ^ j = 1 := by
    have hqj : q ^ j = 1 := pow_orderOf_eq_one q
    have hgj : (⟨g, hg⟩ : G) ^ j ∈ L :=
      (QuotientGroup.eq_one_iff _).mp (by rw [QuotientGroup.mk_pow]; exact hqj)
    have hgj_trans : g ^ j ∈ translationSubgroup k := by
      have : ((⟨g, hg⟩ : G) ^ j).1 = g ^ j := rfl
      exact this ▸ hgj.2
    simpa [A, mem_translationSubgroup_iff] using hgj_trans
  obtain ⟨u₀, hu₀_norm, hu₀_ge⟩ :=
    exists_unit_norm_apply_sub_ge_two_sin A hj_ge2 hj_le_J hApow hAne
  have hex_v : ∃ v : EuclideanSpace ℝ (Fin k), ‖v‖ = 1 ∧
      2 * Real.sin (Real.pi / (bieberbachIndexBound k : ℝ)) ≤ ‖A v - v‖ ∧
      0 ≤ ⟪A v - v, b⟫_ℝ := by
    by_cases hsign : 0 ≤ ⟪A u₀ - u₀, b⟫_ℝ
    · exact ⟨u₀, hu₀_norm, hu₀_ge, hsign⟩
    · have hneg : A (-u₀) - (-u₀) = -(A u₀ - u₀) := by rw [map_neg]; abel
      refine ⟨-u₀, by simp [hu₀_norm], by rw [hneg, norm_neg]; exact hu₀_ge, ?_⟩
      rw [hneg, inner_neg_left]; linarith
  obtain ⟨v, hv_norm, hv_ge, hv_inner⟩ := hex_v
  set s : ℝ := 2 * Real.sin (Real.pi / (bieberbachIndexBound k : ℝ))
  have hs_pos : 0 < s := mul_pos two_pos (sin_pi_div_bieberbachIndexBound_pos k)
  have hr_sq_lt : r ^ 2 < s := by
    have := Real.sq_sqrt hs_pos.le
    have hr_lt' : r < Real.sqrt s := hr_lt
    nlinarith [Real.sqrt_nonneg s]
  let t : ℝ := r / s
  have ht_pos : 0 < t := div_pos hr_pos hs_pos
  have ht_lt : t < 1 / r := by rw [div_lt_div_iff₀ hs_pos hr_pos]; nlinarith
  have hx_ball : t • v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) (1 / r) := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le, hv_norm,
      mul_one]
    exact ht_lt
  have hlt := hdisp (t • v) hx_ball
  have hge_r : r ≤ dist (t • v) (g (t • v)) := by
    rw [dist_comm, dist_eq_norm, apply_eq_eucRot_add_eucTrans, map_smul]
    have hrew : t • A v + b - t • v = t • (A v - v) + b := by rw [smul_sub]; abel
    rw [hrew]
    have hsq : r ^ 2 ≤ ‖t • (A v - v) + b‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, real_inner_smul_left]
      have hts : t * s = r := div_mul_cancel₀ r hs_pos.ne'
      have h1 : r ≤ t * ‖A v - v‖ := by
        rw [← hts]; exact mul_le_mul_of_nonneg_left hv_ge ht_pos.le
      nlinarith [sq_nonneg ‖b‖, mul_nonneg ht_pos.le hv_inner]
    nlinarith [norm_nonneg (t • (A v - v) + b)]
  linarith

end SmallDisplacement

end EuclideanGeometry
