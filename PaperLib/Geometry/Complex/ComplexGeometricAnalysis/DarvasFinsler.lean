module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Darvas Concave Weights and Polygonal Finsler Pseudodistances

Real-analytic and metric infrastructure for Darvas Orlicz–Finsler geometry on spaces of Kähler
potentials:

1. **Darvas concave weights**: `Real.IsDarvasWeight` (vanishing at `0`, strictly increasing and
   concave on `[0, +∞)`, coercive at `+∞`), strict positivity on `(0, +∞)`, subadditivity on
   `[0, +∞)`, canonical weights (`id`, `t ↦ log(1 + max t 0)`,
   `t ↦ if 0 ≤ t then log(1 + t) else t`), and the negative witness `t ↦ t ^ 2`.
2. **Polygonal Finsler pseudodistances**: `Metric.polygonalChainCost` and
   `Metric.polygonalFinslerDist` as the infimum of finite chain sums over all polygonal chains,
   proving nonnegativity, self-vanishing, symmetry, direct-cost upper bound, triangle inequality,
   the greatest-pseudometric universal property, and a `[Nontrivial]` `Fin 3` witness exhibiting
   strict polygonal relaxation `d_ℓ(0, 2) = 2 < 5 = ℓ(0, 2)`.

## Main declarations

- `Real.IsDarvasWeight`, `Real.isDarvasWeight_def`, `Real.isDarvasWeight_iff`,
  `Real.IsDarvasWeight.pos_of_pos`, `Real.IsDarvasWeight.add_le_add`,
  `Real.isDarvasWeight_id`, `Real.isDarvasWeight_logOneAddMax`,
  `Real.isDarvasWeight_logOneAddPiecewise`, `Real.not_isDarvasWeight_sq`.
- `Metric.polygonalChainCost`, `Metric.polygonalFinslerDist`,
  `Metric.polygonalFinslerDist_nonneg`, `Metric.polygonalFinslerDist_le`,
  `Metric.polygonalFinslerDist_self`, `Metric.polygonalFinslerDist_comm`,
  `Metric.polygonalFinslerDist_triangle`, `Metric.le_polygonalFinslerDist_of_triangle`,
  `Metric.finThreeShortcutCost`, `Metric.polygonalFinslerDist_finThreeShortcutCost_zero_two`.
-/

@[expose] public section
noncomputable section

open Finset Filter

namespace Real

/-- A function `χ : ℝ → ℝ` is a **Darvas concave weight** if `χ(0) = 0`, `χ` is strictly increasing
and concave on `[0, +∞)`, and `lim_{t → +∞} χ(t) = +∞`. -/
def IsDarvasWeight (χ : ℝ → ℝ) : Prop :=
  χ 0 = 0 ∧ StrictMonoOn χ (Set.Ici 0) ∧ ConcaveOn ℝ (Set.Ici 0) χ ∧ Tendsto χ atTop atTop

/-- Definitional characterization of `Real.IsDarvasWeight`. -/
theorem isDarvasWeight_def (χ : ℝ → ℝ) :
    IsDarvasWeight χ ↔
      χ 0 = 0 ∧ StrictMonoOn χ (Set.Ici 0) ∧ ConcaveOn ℝ (Set.Ici 0) χ ∧
        Tendsto χ atTop atTop := Iff.rfl

/-- Unpacked equivalence for `Real.IsDarvasWeight`. -/
@[simp, grind =]
theorem isDarvasWeight_iff {χ : ℝ → ℝ} :
    IsDarvasWeight χ ↔
      χ 0 = 0 ∧ StrictMonoOn χ (Set.Ici 0) ∧ ConcaveOn ℝ (Set.Ici 0) χ ∧
        Tendsto χ atTop atTop := Iff.rfl

/-- Every Darvas concave weight is strictly positive on `(0, +∞)`. -/
theorem IsDarvasWeight.pos_of_pos {χ : ℝ → ℝ} (hχ : IsDarvasWeight χ) {t : ℝ} (ht : 0 < t) :
    0 < χ t := by rw [← hχ.1]; exact hχ.2.1 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (le_of_lt ht) ht

/-- **Subadditivity of Darvas concave weights**: `χ(a + b) ≤ χ(a) + χ(b)` for all `a, b ≥ 0`. -/
theorem IsDarvasWeight.add_le_add {χ : ℝ → ℝ} (hχ : IsDarvasWeight χ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : χ (a + b) ≤ χ a + χ b := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hsum0 | hsum_pos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0 hb0; simp [hχ.1]
  · have hwsum : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hsum_pos.ne']
    have h1 := hχ.2.2.1.2 (le_of_lt hsum_pos : a + b ∈ Set.Ici 0) (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
      (div_nonneg ha hsum_pos.le) (div_nonneg hb hsum_pos.le) hwsum
    have h2 := hχ.2.2.1.2 (le_of_lt hsum_pos : a + b ∈ Set.Ici 0) (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
      (div_nonneg hb hsum_pos.le) (div_nonneg ha hsum_pos.le) (by linarith)
    simp only [smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ _ hsum_pos.ne', hχ.1] at h1 h2
    have hsum : (a / (a + b) + b / (a + b)) * χ (a + b) ≤ χ a + χ b := by linarith
    rwa [hwsum, one_mul] at hsum

/-- The identity `t ↦ t` is a Darvas concave weight. -/
theorem isDarvasWeight_id : IsDarvasWeight id :=
  ⟨rfl, fun _ _ _ _ hlt ↦ hlt, concaveOn_id (convex_Ici 0), tendsto_id⟩

private lemma concaveOn_log_one_add_Ici : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t ↦ log (1 + t)) := by
  refine ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) a b ha hb hab ↦ ?_⟩
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 (by change 0 < 1 + x; linarith)
    (by change 0 < 1 + y; linarith) ha hb hab
  have hlin : a • (1 + x) + b • (1 + y) = 1 + (a • x + b • y) := by
    simp only [smul_eq_mul]; linear_combination hab
  rwa [hlin] at hlog

private lemma tendsto_log_one_add_atTop : Tendsto (fun t : ℝ ↦ log (1 + t)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)

/-- The logarithmic weight `t ↦ log (1 + max t 0)` (extended by `0` on `(-∞, 0)`) is a Darvas
concave weight. -/
theorem isDarvasWeight_logOneAddMax : IsDarvasWeight (fun t ↦ log (1 + max t 0)) := by
  refine ⟨by simp, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy ↦ ?_,
    concaveOn_log_one_add_Ici.congr fun x (hx : 0 ≤ x) ↦ by simp [max_eq_left hx], ?_⟩
  · simp only [max_eq_left hx, max_eq_left hy]; exact log_lt_log (by linarith) (by linarith)
  · exact tendsto_log_one_add_atTop.congr'
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; simp [max_eq_left ht])

/-- The logarithmic weight `t ↦ if 0 ≤ t then log (1 + t) else t` (extended by `t` on `(-∞, 0)`)
is a Darvas concave weight. -/
theorem isDarvasWeight_logOneAddPiecewise :
    IsDarvasWeight (fun t ↦ if 0 ≤ t then log (1 + t) else t) := by
  refine ⟨by simp, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy ↦ ?_,
    concaveOn_log_one_add_Ici.congr fun x (hx : 0 ≤ x) ↦ (ite_eq_left hx).symm, ?_⟩
  · simp only [ite_eq_left hx, ite_eq_left hy]; exact log_lt_log (by linarith) (by linarith)
  · exact tendsto_log_one_add_atTop.congr'
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (ite_eq_left ht).symm)

/-- **Negative Darvas weight witness**: `t ↦ t ^ 2` is not a Darvas concave weight. -/
theorem not_isDarvasWeight_sq : ¬ IsDarvasWeight (fun t : ℝ ↦ t ^ 2) := fun h ↦ by
  have hsub := h.add_le_add zero_le_one zero_le_one; norm_num at hsub

end Real

namespace Metric

section PolygonalFinsler

variable {C : Type*}

/-- Finite chain sum `∑_{k = 0}^{m - 1} ℓ(γ_k, γ_{k + 1})` of a polygonal chain
`γ : Fin (m + 1) → C` with respect to a cost `ℓ : C → C → ℝ`. -/
def polygonalChainCost (ℓ : C → C → ℝ) {m : ℕ} (γ : Fin (m + 1) → C) : ℝ :=
  ∑ k : Fin m, ℓ (γ k.castSucc) (γ k.succ)

/-- Definitional unfolding of `Metric.polygonalChainCost`. -/
theorem polygonalChainCost_def (ℓ : C → C → ℝ) {m : ℕ} (γ : Fin (m + 1) → C) :
    polygonalChainCost ℓ γ = ∑ k : Fin m, ℓ (γ k.castSucc) (γ k.succ) := (rfl)

/-- A trivial 0-edge polygonal chain has cost `0`. -/
@[simp, grind =]
theorem polygonalChainCost_zero (ℓ : C → C → ℝ) (γ : Fin 1 → C) :
    polygonalChainCost ℓ γ = 0 := by simp [polygonalChainCost_def]

/-- A single-edge polygonal chain `γ : Fin 2 → C` has cost `ℓ (γ 0) (γ 1)`. -/
@[simp, grind =]
theorem polygonalChainCost_one (ℓ : C → C → ℝ) (γ : Fin 2 → C) :
    polygonalChainCost ℓ γ = ℓ (γ 0) (γ 1) := by simp [polygonalChainCost_def]

/-- Nonnegativity of `Metric.polygonalChainCost` for a nonnegative step cost `ℓ`. -/
theorem polygonalChainCost_nonneg {ℓ : C → C → ℝ} (hℓ : ∀ x y, 0 ≤ ℓ x y) {m : ℕ}
    (γ : Fin (m + 1) → C) : 0 ≤ polygonalChainCost ℓ γ :=
  Finset.sum_nonneg fun k _ ↦ hℓ (γ k.castSucc) (γ k.succ)

/-- **Polygonal Finsler pseudodistance** `d_ℓ(u, w)` associated to a cost `ℓ : C → C → ℝ`: the
infimum of finite chain sums over all polygonal chains in `C` from `u` to `w`. -/
def polygonalFinslerDist (ℓ : C → C → ℝ) (u w : C) : ℝ :=
  ⨅ p : {p : Σ m : ℕ, Fin (m + 1) → C // p.2 0 = u ∧ p.2 (Fin.last p.1) = w},
    polygonalChainCost ℓ p.1.2

/-- Definitional infimum formula for `Metric.polygonalFinslerDist`. -/
theorem polygonalFinslerDist_def (ℓ : C → C → ℝ) (u w : C) :
    polygonalFinslerDist ℓ u w =
      ⨅ p : {p : Σ m : ℕ, Fin (m + 1) → C // p.2 0 = u ∧ p.2 (Fin.last p.1) = w},
        polygonalChainCost ℓ p.1.2 := (rfl)

private instance instNonemptyPolygonalChain (u w : C) :
    Nonempty {p : Σ m : ℕ, Fin (m + 1) → C // p.2 0 = u ∧ p.2 (Fin.last p.1) = w} :=
  ⟨⟨⟨1, ![u, w]⟩, rfl, rfl⟩⟩

private lemma bddBelow_polygonalChainCost {ℓ : C → C → ℝ} (hℓ : ∀ x y, 0 ≤ ℓ x y) (u w : C) :
    BddBelow (Set.range fun p : {p : Σ m : ℕ, Fin (m + 1) → C //
      p.2 0 = u ∧ p.2 (Fin.last p.1) = w} ↦ polygonalChainCost ℓ p.1.2) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact polygonalChainCost_nonneg hℓ p.1.2⟩

/-- Nonnegativity `0 ≤ d_ℓ(u, w)` when `0 ≤ ℓ`. -/
theorem polygonalFinslerDist_nonneg {ℓ : C → C → ℝ} (hℓ : ∀ x y, 0 ≤ ℓ x y) (u w : C) :
    0 ≤ polygonalFinslerDist ℓ u w :=
  le_ciInf fun p ↦ polygonalChainCost_nonneg hℓ p.1.2

/-- Upper bound by the direct 1-edge cost: `d_ℓ(u, w) ≤ ℓ(u, w)` when `0 ≤ ℓ`. -/
theorem polygonalFinslerDist_le {ℓ : C → C → ℝ} (hℓ : ∀ x y, 0 ≤ ℓ x y) (u w : C) :
    polygonalFinslerDist ℓ u w ≤ ℓ u w := by
  rw [polygonalFinslerDist_def]
  exact (ciInf_le (bddBelow_polygonalChainCost hℓ u w) ⟨⟨1, ![u, w]⟩, rfl, rfl⟩).trans_eq
    (by simp [polygonalChainCost_one])

/-- Self-distance `d_ℓ(u, u) = 0` when `0 ≤ ℓ`. -/
@[simp, grind =]
theorem polygonalFinslerDist_self {ℓ : C → C → ℝ} (hℓ : ∀ x y, 0 ≤ ℓ x y) (u : C) :
    polygonalFinslerDist ℓ u u = 0 := by
  refine le_antisymm ?_ (polygonalFinslerDist_nonneg hℓ u u)
  rw [polygonalFinslerDist_def]
  exact (ciInf_le (bddBelow_polygonalChainCost hℓ u u) ⟨⟨0, ![u]⟩, rfl, rfl⟩).trans_eq
    (polygonalChainCost_zero ℓ _)

/-- **Symmetry of polygonal Finsler pseudodistance**: `d_ℓ(u, w) = d_ℓ(w, u)` when `0 ≤ ℓ` and `ℓ`
is symmetric. -/
theorem polygonalFinslerDist_comm {ℓ : C → C → ℝ} (hℓ : ∀ x y, 0 ≤ ℓ x y)
    (hsym : ∀ x y, ℓ x y = ℓ y x) (u w : C) :
    polygonalFinslerDist ℓ u w = polygonalFinslerDist ℓ w u := by
  suffices hle : ∀ x y : C, polygonalFinslerDist ℓ x y ≤ polygonalFinslerDist ℓ y x from
    le_antisymm (hle u w) (hle w u)
  intro x y
  rw [polygonalFinslerDist_def, polygonalFinslerDist_def]
  refine le_ciInf fun ⟨⟨m, γ⟩, h0, hlast⟩ ↦ ?_
  dsimp only at h0 hlast
  let γ' : Fin (m + 1) → C := fun i ↦ γ i.rev
  have hcost : polygonalChainCost ℓ γ' = polygonalChainCost ℓ γ := by
    rw [polygonalChainCost_def, polygonalChainCost_def,
      ← Equiv.sum_comp Fin.revPerm (fun k : Fin m ↦ ℓ (γ k.castSucc) (γ k.succ))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [γ']
    rw [Fin.rev_castSucc, Fin.rev_succ, Fin.revPerm_apply, hsym]
  exact (ciInf_le (bddBelow_polygonalChainCost hℓ x y)
    ⟨⟨m, γ'⟩, by simp [γ', Fin.rev_zero, hlast], by simp [γ', Fin.rev_last, h0]⟩).trans_eq hcost

/-- **Triangle inequality for polygonal Finsler pseudodistance**:
`d_ℓ(u, z) ≤ d_ℓ(u, w) + d_ℓ(w, z)` when `0 ≤ ℓ`. -/
theorem polygonalFinslerDist_triangle {ℓ : C → C → ℝ} (hℓ : ∀ x y, 0 ≤ ℓ x y) (u w z : C) :
    polygonalFinslerDist ℓ u z ≤ polygonalFinslerDist ℓ u w + polygonalFinslerDist ℓ w z := by
  have hsub : ∀ p₁ : {p : Σ m : ℕ, Fin (m + 1) → C // p.2 0 = u ∧ p.2 (Fin.last p.1) = w},
      ∀ p₂ : {p : Σ m : ℕ, Fin (m + 1) → C // p.2 0 = w ∧ p.2 (Fin.last p.1) = z},
      polygonalFinslerDist ℓ u z ≤ polygonalChainCost ℓ p₁.1.2 + polygonalChainCost ℓ p₂.1.2 := by
    rintro ⟨⟨m₁, γ₁⟩, hu₁, hw₁⟩ ⟨⟨m₂, γ₂⟩, hw₂, hz₂⟩
    dsimp only at hu₁ hw₁ hw₂ hz₂
    let γ : Fin (m₁ + m₂ + 1) → C := fun i ↦
      if hi : i.val ≤ m₁ then γ₁ ⟨i.val, Nat.lt_succ_of_le hi⟩ else γ₂ ⟨i.val - m₁, by omega⟩
    have h0 : γ 0 = u := by simp [γ, hu₁]
    have hlast : γ (Fin.last (m₁ + m₂)) = z := by
      dsimp [γ]; split_ifs with hle
      · have hm2 : m₂ = 0 := by omega
        subst hm2
        rw [show (⟨m₁ + 0, Nat.lt_succ_of_le hle⟩ : Fin (m₁ + 1)) = Fin.last m₁ from
          Fin.ext (by simp), hw₁, ← hw₂]; exact hz₂
      · rw [show (⟨m₁ + m₂ - m₁, by omega⟩ : Fin (m₂ + 1)) = Fin.last m₂ from
          Fin.ext (by simp), hz₂]
    have hcost : polygonalChainCost ℓ γ = polygonalChainCost ℓ γ₁ + polygonalChainCost ℓ γ₂ := by
      rw [polygonalChainCost_def, Fin.sum_univ_add, polygonalChainCost_def, polygonalChainCost_def]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [γ,
          dite_eq_left (by change k.val ≤ m₁; omega : (Fin.castAdd m₂ k).castSucc.val ≤ m₁),
          dite_eq_left (by change k.val + 1 ≤ m₁; omega : (Fin.castAdd m₂ k).succ.val ≤ m₁)]; rfl
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk2 : ¬ (Fin.natAdd m₁ k).succ.val ≤ m₁ := by simp
        by_cases hk0 : k.val = 0
        · have hk1 : (Fin.natAdd m₁ k).castSucc.val ≤ m₁ := by simp [hk0]
          simp only [γ, dite_eq_left hk1, dite_eq_right hk2]
          rw [show (⟨(Fin.natAdd m₁ k).castSucc.val, Nat.lt_succ_of_le hk1⟩ : Fin (m₁ + 1)) =
              Fin.last m₁ from Fin.ext (by simp [hk0]), hw₁, ← hw₂,
            show (⟨(Fin.natAdd m₁ k).succ.val - m₁, by omega⟩ : Fin (m₂ + 1)) = k.succ from
              Fin.ext (by simp; omega), show k.castSucc = 0 from Fin.ext hk0]
        · have hk1 : ¬ (Fin.natAdd m₁ k).castSucc.val ≤ m₁ := by simp; omega
          simp only [γ, dite_eq_right hk1, dite_eq_right hk2]
          rw [show (⟨(Fin.natAdd m₁ k).castSucc.val - m₁, by omega⟩ : Fin (m₂ + 1)) =
              k.castSucc from Fin.ext (by simp),
            show (⟨(Fin.natAdd m₁ k).succ.val - m₁, by omega⟩ : Fin (m₂ + 1)) =
              k.succ from Fin.ext (by simp; omega)]
    exact (ciInf_le (bddBelow_polygonalChainCost hℓ u z) ⟨⟨m₁ + m₂, γ⟩, h0, hlast⟩).trans_eq hcost
  have h1 : ∀ p₁ : {p : Σ m : ℕ, Fin (m + 1) → C // p.2 0 = u ∧ p.2 (Fin.last p.1) = w},
      polygonalFinslerDist ℓ u z - polygonalChainCost ℓ p₁.1.2 ≤ polygonalFinslerDist ℓ w z :=
    fun p₁ ↦ le_ciInf fun p₂ ↦ sub_le_iff_le_add'.mpr (hsub p₁ p₂)
  have h2 : polygonalFinslerDist ℓ u z - polygonalFinslerDist ℓ w z ≤
      polygonalFinslerDist ℓ u w := le_ciInf fun p₁ ↦ sub_le_comm.mp (h1 p₁)
  linarith

/-- **Greatest-pseudometric universal property**: if `d' : C → C → ℝ` satisfies `d'(x, x) ≤ 0`,
`d'(x, y) ≤ ℓ(x, y)`, and the triangle inequality, then `d'(u, w) ≤ d_ℓ(u, w)` for all
`u, w ∈ C`. -/
theorem le_polygonalFinslerDist_of_triangle {ℓ d' : C → C → ℝ}
    (hdiag : ∀ x, d' x x ≤ 0) (hle : ∀ x y, d' x y ≤ ℓ x y)
    (htri : ∀ x y z, d' x z ≤ d' x y + d' y z) (u w : C) :
    d' u w ≤ polygonalFinslerDist ℓ u w := by
  refine le_ciInf ?_; rintro ⟨⟨m, γ⟩, rfl, rfl⟩; dsimp only
  induction m with
  | zero => rw [polygonalChainCost_zero]; exact hdiag (γ 0)
  | succ m ih =>
    rw [polygonalChainCost_def, Fin.sum_univ_castSucc]
    have hprev := ih (Fin.init γ); simp only [Fin.init, Fin.castSucc_zero] at hprev
    calc d' (γ 0) (γ (Fin.last (m + 1)))
        ≤ d' (γ 0) (γ (Fin.castSucc (Fin.last m))) +
            d' (γ (Fin.castSucc (Fin.last m))) (γ (Fin.last (m + 1))) := htri _ _ _
      _ ≤ polygonalChainCost ℓ (fun i : Fin (m + 1) ↦ γ i.castSucc) +
            ℓ (γ (Fin.castSucc (Fin.last m))) (γ (Fin.succ (Fin.last m))) :=
          add_le_add hprev (hle _ _)
      _ = _ := by rw [polygonalChainCost_def]; rfl

/-- Symmetric nonnegative cost on `Fin 3` witnessing strict polygonal relaxation
`d_ℓ(0, 2) < ℓ(0, 2)`. -/
def finThreeShortcutCost : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 0
  | 1, 1 => 0
  | 2, 2 => 0
  | 0, 2 => 5
  | 2, 0 => 5
  | _, _ => 1

/-- Diagonal vanishing of `finThreeShortcutCost`. -/
@[simp, grind =]
theorem finThreeShortcutCost_self (i : Fin 3) : finThreeShortcutCost i i = 0 := by
  fin_cases i <;> rfl

/-- Symmetry of `finThreeShortcutCost`. -/
theorem finThreeShortcutCost_comm (i j : Fin 3) :
    finThreeShortcutCost i j = finThreeShortcutCost j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Nonnegativity of `finThreeShortcutCost`. -/
theorem finThreeShortcutCost_nonneg (i j : Fin 3) : 0 ≤ finThreeShortcutCost i j := by
  fin_cases i <;> fin_cases j <;> norm_num [finThreeShortcutCost]

/-- **Nontrivial polygonal Finsler witness on `Fin 3`**: `d_ℓ(0, 2) = 2 < 5 = ℓ(0, 2)`. -/
theorem polygonalFinslerDist_finThreeShortcutCost_zero_two :
    polygonalFinslerDist finThreeShortcutCost 0 2 = 2 ∧
      polygonalFinslerDist finThreeShortcutCost 0 2 < finThreeShortcutCost 0 2 := by
  have hnn : ∀ x y : Fin 3, 0 ≤ finThreeShortcutCost x y := fun x y ↦ by
    fin_cases x <;> fin_cases y <;> norm_num [finThreeShortcutCost]
  have hub : polygonalFinslerDist finThreeShortcutCost 0 2 ≤ 2 := by
    have h1 := polygonalFinslerDist_triangle hnn 0 1 2
    have h01 := polygonalFinslerDist_le hnn 0 1
    have h12 := polygonalFinslerDist_le hnn 1 2
    norm_num [finThreeShortcutCost] at h01 h12; linarith
  have hlb : 2 ≤ polygonalFinslerDist finThreeShortcutCost 0 2 := by
    let d' : Fin 3 → Fin 3 → ℝ := fun i j ↦ |(i.val : ℝ) - (j.val : ℝ)|
    rw [show (2 : ℝ) = d' 0 2 by norm_num [d']]
    refine le_polygonalFinslerDist_of_triangle (fun x ↦ by simp [d']) (fun x y ↦ ?_)
      (fun x y z ↦ abs_sub_le (x.val : ℝ) (y.val : ℝ) (z.val : ℝ)) 0 2
    fin_cases x <;> fin_cases y <;> norm_num [d', finThreeShortcutCost]
  have heq : polygonalFinslerDist finThreeShortcutCost 0 2 = 2 := le_antisymm hub hlb
  exact ⟨heq, by rw [heq]; norm_num [finThreeShortcutCost]⟩

end PolygonalFinsler
end Metric
end
