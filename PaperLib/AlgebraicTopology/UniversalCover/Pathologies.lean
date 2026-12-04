module

public import PaperLib.AlgebraicTopology.UniversalCover.ShrinkingWedgeCover

import TauCeti.Topology.Covering.Comp
import TauCeti.Topology.Covering.Pullback

/-!
# Covering-Space Pathology: Non-Composition of Covering Maps

This module constructs the classical counterexample showing that the composition of two covering
maps need not be a covering map when the lower covering map has infinite fibers (compare Hatcher,
*Algebraic Topology*, §1.3, Exercise 1.3.16, and Munkres, *Topology*, §53).

On the unwrapped $\mathbb{Z}$-sheeted covering space $p \colon E \to B$ of the shrinking wedge of
circles $B = \bigcup_{n \in \mathbb{N}} C_n$ constructed in
`PaperLib.AlgebraicTopology.UniversalCover.ShrinkingWedgeCover`, we build a $2$-sheeted
covering map $q \colon Y \to E$ whose restriction over the $k$-th attached circle $\{k\} \times C_k$
($k \ge 1$) is the nontrivial double cover $w \mapsto w^2$ while being trivial elsewhere. Every open
neighborhood of the wedge point $(0, 0) \in B$ contains $C_k$ for sufficiently large $k$, and the
double-cover loop over $\{k\} \times C_k$ connects two distinct points of $(p \circ q)^{-1}(0, 0)$,
so $p \circ q \colon Y \to B$ is not a covering map.

In contrast, `Pathologies.isCoveringMap_fst_comp_prodMap_exp` witnesses via `IsCoveringMap.comp`
that reversing the roles of finite and infinite fibers yields a genuine covering map.

## Main declarations

- `Pathologies.shrinkingWedgeDoubleCoverSet`, `Pathologies.shrinkingWedgeDoubleCoverSet_def`,
  `Pathologies.ShrinkingWedgeDoubleCover`, `Pathologies.instNontrivialShrinkingWedgeDoubleCover`,
  `Pathologies.shrinkingWedgeDoubleProj`, `Pathologies.shrinkingWedgeDoubleProj_def`,
  `Pathologies.shrinkingWedgeDoubleProj_apply`, `Pathologies.continuous_shrinkingWedgeDoubleProj`:
  the nontrivial $2$-sheeted cover $q \colon Y \to E$ over `ShrinkingWedgeCover`.
- `Pathologies.ncard_preimage_shrinkingWedgeDoubleProj`: every fiber of `shrinkingWedgeDoubleProj`
  has cardinality `2`.
- `Pathologies.isCoveringMap_shrinkingWedgeDoubleProj`: `shrinkingWedgeDoubleProj` is a covering
  map.
- `Pathologies.not_isCoveringMap_shrinkingWedgeProj_comp_doubleProj`: the composite
  `shrinkingWedgeProj ∘ shrinkingWedgeDoubleProj` fails to be a covering map.
- `Pathologies.exists_double_cover_comp_not_coveringMap`: existential summary theorem exhibiting a
  covering map $p \colon E \to B$ and a $2$-sheeted covering map $q \colon Y \to E$ with
  $\neg \mathrm{IsCoveringMap}(p \circ q)$.
- `Pathologies.isCoveringMap_fst_comp_prodMap_exp`: positive contrast witness with $2$-sheeted lower
  cover and $\mathbb{Z}$-sheeted upper cover whose composite is a covering map.
-/

open Set Topology CoveringMap

namespace Pathologies

/-- Complex-style squaring on $\mathbb{R}^2$, $(u, v) \mapsto (u^2 - v^2, 2 u v)$. -/
private def pairSq (w : ℝ × ℝ) : ℝ × ℝ :=
  (w.1 ^ 2 - w.2 ^ 2, 2 * w.1 * w.2)

/-- The affine circle coordinate on $C_k$ mapping $(0, 0)$ to $(1, 0)$ and $C_k$ onto the unit
circle $S^1 \subseteq \mathbb{R}^2$: $x \mapsto (1 - (k+1) x_1, (k+1) x_2)$. -/
private def circleUnitCoord (k : ℕ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (1 - ((k : ℝ) + 1) * x.1, ((k : ℝ) + 1) * x.2)

private theorem circleUnitCoord_sq_sum {k : ℕ} {x : ℝ × ℝ} (hx : x ∈ shrinkingWedgeCircle k) :
    (circleUnitCoord k x).1 ^ 2 + (circleUnitCoord k x).2 ^ 2 = 1 := by
  rw [mem_shrinkingWedgeCircle_iff] at hx
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  dsimp only [circleUnitCoord]
  have hmul := congrArg (fun r : ℝ ↦ ((k : ℝ) + 1) ^ 2 * r) hx
  have h1 : ((k : ℝ) + 1) ^ 2 * ((x.1 - 1 / ((k : ℝ) + 1)) ^ 2 + x.2 ^ 2) =
      (1 - ((k : ℝ) + 1) * x.1) ^ 2 + (((k : ℝ) + 1) * x.2) ^ 2 := by
    field_simp [hk]; ring
  have h2 : ((k : ℝ) + 1) ^ 2 * (1 / ((k : ℝ) + 1)) ^ 2 = 1 := by
    field_simp [hk]
  linarith

/-- Positive-first-coordinate square root on $S^1 \setminus \{(-1, 0)\}$. -/
private noncomputable def sqrtPosFst (z : ℝ × ℝ) : ℝ × ℝ :=
  ((z.1 + 1) / Real.sqrt (2 * (z.1 + 1)), z.2 / Real.sqrt (2 * (z.1 + 1)))

private theorem pairSq_sqrtPosFst {z : ℝ × ℝ} (hz : z.1 ^ 2 + z.2 ^ 2 = 1) (hz1 : -1 < z.1) :
    pairSq (sqrtPosFst z) = z := by
  have hpos : 0 < 2 * (z.1 + 1) := by linarith
  have hsq : Real.sqrt (2 * (z.1 + 1)) ^ 2 = 2 * (z.1 + 1) := Real.sq_sqrt hpos.le
  have hne : 2 * (z.1 + 1) ≠ 0 := hpos.ne'
  have hsqrt : Real.sqrt (2 * (z.1 + 1)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  dsimp only [pairSq, sqrtPosFst]
  ext
  · dsimp
    rw [div_pow, div_pow, hsq, ← sub_div]
    have hnum : (z.1 + 1) ^ 2 - z.2 ^ 2 = 2 * (z.1 + 1) * z.1 := by nlinarith
    rw [hnum, mul_div_cancel_left₀ _ hne]
  · dsimp
    field_simp [hsqrt]
    rw [hsq]

private theorem sqrtPosFst_fst_pos {z : ℝ × ℝ} (hz1 : -1 < z.1) : 0 < (sqrtPosFst z).1 :=
  div_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))

private theorem sqrtPosFst_one : sqrtPosFst (1, 0) = (1, 0) := by
  dsimp only [sqrtPosFst]
  ext
  · dsimp
    rw [show (2 : ℝ) * (1 + 1) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · simp

/-- Positive-second-coordinate square root on $S^1 \setminus \{(1, 0)\}$. -/
private noncomputable def sqrtPosSnd (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2 / Real.sqrt (2 * (1 - z.1)), (1 - z.1) / Real.sqrt (2 * (1 - z.1)))

private theorem pairSq_sqrtPosSnd {z : ℝ × ℝ} (hz : z.1 ^ 2 + z.2 ^ 2 = 1) (hz1 : z.1 < 1) :
    pairSq (sqrtPosSnd z) = z := by
  have hpos : 0 < 2 * (1 - z.1) := by linarith
  have hsq : Real.sqrt (2 * (1 - z.1)) ^ 2 = 2 * (1 - z.1) := Real.sq_sqrt hpos.le
  have hne : 2 * (1 - z.1) ≠ 0 := hpos.ne'
  have hsqrt : Real.sqrt (2 * (1 - z.1)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  dsimp only [pairSq, sqrtPosSnd]
  ext
  · dsimp
    rw [div_pow, div_pow, hsq, ← sub_div]
    have hnum : z.2 ^ 2 - (1 - z.1) ^ 2 = 2 * (1 - z.1) * z.1 := by nlinarith
    rw [hnum, mul_div_cancel_left₀ _ hne]
  · dsimp
    field_simp [hsqrt]
    rw [hsq]
    ring

private theorem sqrtPosSnd_snd_pos {z : ℝ × ℝ} (hz1 : z.1 < 1) : 0 < (sqrtPosSnd z).2 :=
  div_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))

private theorem pairSq_eq_iff {w w₀ : ℝ × ℝ} (hw : pairSq w = pairSq w₀) :
    w = w₀ ∨ w = -w₀ := by
  rcases Prod.mk.inj hw with ⟨h1, h2⟩
  have hnorm : (w.1 ^ 2 + w.2 ^ 2) ^ 2 = (w₀.1 ^ 2 + w₀.2 ^ 2) ^ 2 := by
    have : (w.1 ^ 2 + w.2 ^ 2) ^ 2 = (w.1 ^ 2 - w.2 ^ 2) ^ 2 + (2 * w.1 * w.2) ^ 2 := by ring
    have : (w₀.1 ^ 2 + w₀.2 ^ 2) ^ 2 = (w₀.1 ^ 2 - w₀.2 ^ 2) ^ 2 + (2 * w₀.1 * w₀.2) ^ 2 := by ring
    linarith [congrArg (· ^ 2) h1, congrArg (· ^ 2) h2]
  have hsum : w.1 ^ 2 + w.2 ^ 2 = w₀.1 ^ 2 + w₀.2 ^ 2 := by
    nlinarith [sq_nonneg w.1, sq_nonneg w.2, sq_nonneg w₀.1, sq_nonneg w₀.2]
  have h1sq : w.1 ^ 2 = w₀.1 ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1sq with he1 | he1
  · by_cases hw0 : w₀.1 = 0
    · have h2sq : w.2 ^ 2 = w₀.2 ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2sq with he2 | he2
      · exact Or.inl (Prod.ext he1 he2)
      · exact Or.inr (Prod.ext (by simp [he1, hw0]) he2)
    · have he2 : w.2 = w₀.2 := by
        rw [he1] at h2
        exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hw0) (by linarith)
      exact Or.inl (Prod.ext he1 he2)
  · by_cases hw0 : w₀.1 = 0
    · have h2sq : w.2 ^ 2 = w₀.2 ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2sq with he2 | he2
      · exact Or.inl (Prod.ext (by simp [he1, hw0]) he2)
      · exact Or.inr (Prod.ext (by simp [he1, hw0]) he2)
    · have he2 : w.2 = -w₀.2 := by
        rw [he1] at h2
        have : 2 * w₀.1 * (w.2 + w₀.2) = 0 := by linarith
        linarith [(mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hw0)]
      exact Or.inr (Prod.ext he1 he2)

/-- The $2$-sheeted cover $Y \subseteq E \times \mathbb{R}^2$ of `ShrinkingWedgeCover`: over
each positive integer sheet $k \ge 1$, the $k$-th inner circle $C_k$ carries its nontrivial double
cover $w^2 = (1 - (k+1) x_1, (k+1) x_2)$, while everywhere else the fiber is $\{(1, 0), (-1, 0)\}$.
-/
@[expose] public def shrinkingWedgeDoubleCoverSet : Set (ShrinkingWedgeCover × (ℝ × ℝ)) :=
  {y | (∃ k : ℕ, 1 ≤ k ∧ y.1.1.1 = k ∧ y.1.1.2 ∈ shrinkingWedgeCircle k ∧
        (y.2.1 ^ 2 - y.2.2 ^ 2, 2 * y.2.1 * y.2.2) =
          (1 - ((k : ℝ) + 1) * y.1.1.2.1, ((k : ℝ) + 1) * y.1.1.2.2)) ∨
       ((∀ k : ℕ, 1 ≤ k → y.1.1.1 = k → y.1.1.2 ∉ shrinkingWedgeCircle k) ∧
        (y.2 = (1, 0) ∨ y.2 = (-1, 0)))}

/-- Defining formula for `Pathologies.shrinkingWedgeDoubleCoverSet`. -/
public theorem shrinkingWedgeDoubleCoverSet_def :
    shrinkingWedgeDoubleCoverSet =
      {y : ShrinkingWedgeCover × (ℝ × ℝ) |
        (∃ k : ℕ, 1 ≤ k ∧ y.1.1.1 = k ∧ y.1.1.2 ∈ shrinkingWedgeCircle k ∧
          (y.2.1 ^ 2 - y.2.2 ^ 2, 2 * y.2.1 * y.2.2) =
            (1 - ((k : ℝ) + 1) * y.1.1.2.1, ((k : ℝ) + 1) * y.1.1.2.2)) ∨
        ((∀ k : ℕ, 1 ≤ k → y.1.1.1 = k → y.1.1.2 ∉ shrinkingWedgeCircle k) ∧
          (y.2 = (1, 0) ∨ y.2 = (-1, 0)))} :=
  rfl

/-- The $2$-sheeted covering space $Y$ of `ShrinkingWedgeCover`. -/
public abbrev ShrinkingWedgeDoubleCover : Type :=
  shrinkingWedgeDoubleCoverSet

/-- `ShrinkingWedgeDoubleCover` is nontrivial, witnessed by two distinct points in the fiber over
`(0, (0, 0))`. -/
public scoped instance instNontrivialShrinkingWedgeDoubleCover :
    Nontrivial ShrinkingWedgeDoubleCover := by
  let e₀ : ShrinkingWedgeCover := ⟨(0, (0, 0)), Or.inl rfl⟩
  have hnone : ∀ k : ℕ, 1 ≤ k → e₀.1.1 = k → e₀.1.2 ∉ shrinkingWedgeCircle k := fun k hk1 h0 ↦ by
    have hk0 : (k : ℝ) = 0 := h0.symm
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    linarith
  refine ⟨⟨(e₀, (1, 0)), Or.inr ⟨hnone, Or.inl rfl⟩⟩,
    ⟨(e₀, (-1, 0)), Or.inr ⟨hnone, Or.inr rfl⟩⟩, fun h ↦ ?_⟩
  have h1 : (1 : ℝ) = -1 := congrArg (fun y : ShrinkingWedgeDoubleCover ↦ y.1.2.1) h
  norm_num at h1

/-- The $2$-sheeted projection $q \colon Y \to E$ forgetting the $\mathbb{R}^2$ fiber coordinate. -/
@[expose] public def shrinkingWedgeDoubleProj (y : ShrinkingWedgeDoubleCover) :
    ShrinkingWedgeCover :=
  y.1.1

/-- Defining formula for `Pathologies.shrinkingWedgeDoubleProj`. -/
public theorem shrinkingWedgeDoubleProj_def (y : ShrinkingWedgeDoubleCover) :
    shrinkingWedgeDoubleProj y = y.1.1 :=
  rfl

/-- Evaluation formula for `Pathologies.shrinkingWedgeDoubleProj`. -/
@[simp, grind =]
public theorem shrinkingWedgeDoubleProj_apply (y : ShrinkingWedgeDoubleCover) :
    shrinkingWedgeDoubleProj y = y.1.1 :=
  rfl

/-- The projection `shrinkingWedgeDoubleProj` is continuous. -/
public theorem continuous_shrinkingWedgeDoubleProj : Continuous shrinkingWedgeDoubleProj :=
  continuous_fst.comp continuous_subtype_val

/-- Every fiber of `shrinkingWedgeDoubleProj` has cardinality exactly `2`. -/
public theorem ncard_preimage_shrinkingWedgeDoubleProj (e : ShrinkingWedgeCover) :
    Set.ncard (shrinkingWedgeDoubleProj ⁻¹' {e}) = 2 := by
  by_cases hspec : ∃ k : ℕ, 1 ≤ k ∧ e.1.1 = k ∧ e.1.2 ∈ shrinkingWedgeCircle k
  · rcases hspec with ⟨k, hk1, hke, hmem⟩
    have huniq : ∀ m : ℕ, 1 ≤ m → e.1.1 = m → m = k := fun m _ hm ↦ by
      exact_mod_cast hm.symm.trans hke
    set z : ℝ × ℝ := circleUnitCoord k e.1.2
    have hz : z.1 ^ 2 + z.2 ^ 2 = 1 := circleUnitCoord_sq_sum hmem
    have hex : ∃ w₀ : ℝ × ℝ, pairSq w₀ = z ∧ w₀ ≠ -w₀ := by
      by_cases hz1 : -1 < z.1
      · refine ⟨sqrtPosFst z, pairSq_sqrtPosFst hz hz1, fun h ↦ ?_⟩
        have hpos := sqrtPosFst_fst_pos hz1
        have hf : (sqrtPosFst z).1 = -(sqrtPosFst z).1 := congrArg Prod.fst h
        linarith
      · have hz1' : z.1 < 1 := by linarith
        refine ⟨sqrtPosSnd z, pairSq_sqrtPosSnd hz hz1', fun h ↦ ?_⟩
        have hpos := sqrtPosSnd_snd_pos hz1'
        have hs : (sqrtPosSnd z).2 = -(sqrtPosSnd z).2 := congrArg Prod.snd h
        linarith
    rcases hex with ⟨w₀, hw₀, hne⟩
    let y₁ : ShrinkingWedgeDoubleCover := ⟨(e, w₀), Or.inl ⟨k, hk1, hke, hmem, hw₀⟩⟩
    let y₂ : ShrinkingWedgeDoubleCover := ⟨(e, -w₀), Or.inl ⟨k, hk1, hke, hmem, by
      have hneg : pairSq (-w₀) = pairSq w₀ := by simp [pairSq]
      exact hneg.trans hw₀⟩⟩
    have hEq : shrinkingWedgeDoubleProj ⁻¹' {e} = {y₁, y₂} := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, mem_insert_iff, shrinkingWedgeDoubleProj]
      constructor
      · intro hye
        rcases y.2 with ⟨m, hm1, hme, _, hsq⟩ | ⟨hnone, _⟩
        · have hmk : m = k := huniq m hm1 (by rw [← hye, hme])
          subst hmk
          rw [hye] at hsq
          rcases pairSq_eq_iff (hsq.trans hw₀.symm) with h | h
          · exact Or.inl (Subtype.ext (Prod.ext hye h))
          · exact Or.inr (Subtype.ext (Prod.ext hye h))
        · exfalso
          exact hnone k hk1 (by rw [hye, hke]) (by rw [hye]; exact hmem)
      · rintro (rfl | rfl) <;> rfl
    rw [hEq, Set.ncard_pair (fun h ↦ hne (congrArg (fun a : ShrinkingWedgeDoubleCover ↦ a.1.2) h))]
  · push Not at hspec
    let y₁ : ShrinkingWedgeDoubleCover := ⟨(e, (1, 0)), Or.inr ⟨hspec, Or.inl rfl⟩⟩
    let y₂ : ShrinkingWedgeDoubleCover := ⟨(e, (-1, 0)), Or.inr ⟨hspec, Or.inr rfl⟩⟩
    have hEq : shrinkingWedgeDoubleProj ⁻¹' {e} = {y₁, y₂} := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, mem_insert_iff, shrinkingWedgeDoubleProj]
      constructor
      · intro hye
        rcases y.2 with ⟨k, hk1, hke, hmem, _⟩ | ⟨_, h1 | h2⟩
        · exfalso
          exact hspec k hk1 (by rw [← hye, hke]) (by rw [← hye]; exact hmem)
        · exact Or.inl (Subtype.ext (Prod.ext hye h1))
        · exact Or.inr (Subtype.ext (Prod.ext hye h2))
      · rintro (rfl | rfl) <;> rfl
    have hne : y₁ ≠ y₂ := fun h ↦ by
      have : (1 : ℝ) = -1 := congrArg (fun a : ShrinkingWedgeDoubleCover ↦ a.1.2.1) h
      norm_num at this
    rw [hEq, Set.ncard_pair hne]

private theorem eq_of_abs_sub_lt_half_nat {r : ℝ} {m k : ℕ} (hlt : |r - k| < 1 / 2)
    (hm : r = m) : m = k := by
  rw [hm] at hlt
  have : |((m : ℤ) - (k : ℤ))| < 1 := by
    have : (|((m : ℤ) - (k : ℤ))| : ℝ) < 1 / 2 := by simpa using hlt
    exact_mod_cast lt_trans this (by norm_num : (1 / 2 : ℝ) < 1)
  exact_mod_cast sub_eq_zero.mp (Int.abs_lt_one_iff.mp this)

private def signPair (b : Bool) (w : ℝ × ℝ) : ℝ × ℝ :=
  if b then w else -w

private theorem continuous_signPair (b : Bool) : Continuous (signPair b) := by
  cases b
  · exact continuous_neg
  · exact continuous_id

private noncomputable def doubleCoverPosFstSection (k : ℕ) (hk1 : 1 ≤ k) (b : Bool)
    (u : ({e' : ShrinkingWedgeCover |
      |e'.1.1 - k| < 1 / 2 ∧ -1 < (circleUnitCoord k e'.1.2).1} : Set ShrinkingWedgeCover)) :
    ShrinkingWedgeDoubleCover := by
  classical
  exact if h : u.1.1.1 = k ∧ u.1.1.2 ∈ shrinkingWedgeCircle k then
    ⟨(u.1, signPair b (sqrtPosFst (circleUnitCoord k u.1.1.2))),
      Or.inl ⟨k, hk1, h.1, h.2, by
        cases b
        · have hneg : ∀ w : ℝ × ℝ, pairSq (-w) = pairSq w := fun w ↦ by simp [pairSq]
          exact (hneg _).trans (pairSq_sqrtPosFst (circleUnitCoord_sq_sum h.2) u.2.2)
        · exact pairSq_sqrtPosFst (circleUnitCoord_sq_sum h.2) u.2.2⟩⟩
  else
    ⟨(u.1, signPair b (1, 0)), Or.inr ⟨fun m _ hm hmem_m ↦ by
      have hmk : m = k := eq_of_abs_sub_lt_half_nat u.2.1 hm
      subst hmk
      exact h ⟨hm, hmem_m⟩, by cases b <;> simp [signPair]⟩⟩

private theorem continuous_doubleCoverPosFstSection (k : ℕ) (hk1 : 1 ≤ k) (b : Bool) :
    Continuous (doubleCoverPosFstSection k hk1 b) := by
  classical
  let U : Set ShrinkingWedgeCover :=
    {e' | |e'.1.1 - k| < 1 / 2 ∧ -1 < (circleUnitCoord k e'.1.2).1}
  refine continuous_induced_rng.mpr ?_
  have hEq : (Subtype.val ∘ doubleCoverPosFstSection k hk1 b) =
      fun u : U ↦ (u.1, (doubleCoverPosFstSection k hk1 b u).1.2) := funext fun u ↦ by
    dsimp only [Function.comp_apply, doubleCoverPosFstSection]
    split_ifs <;> rfl
  rw [hEq]
  refine continuous_subtype_val.prodMk ?_
  let A : Set U := {u | u.1.1.1 = k ∧ u.1.1.2 ∈ shrinkingWedgeCircle k}
  let B : Set U := {u | u.1.1.2 = (0, 0) ∨
    u.1.1.2 ∈ ⋃ n ∈ ({n : ℕ | 1 ≤ n ∧ n ≠ k} : Set ℕ), shrinkingWedgeCircle n}
  have hA : IsClosed A :=
    (isClosed_eq (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
      continuous_const).inter
      ((isClosed_shrinkingWedgeCircle k).preimage
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))
  have hB : IsClosed B :=
    (isClosed_eq (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
      continuous_const).union
      ((isClosed_iUnion_shrinkingWedgeCircle_of_subset _).preimage
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))
  have hCov : A ∪ B = univ := by
    ext u
    simp only [mem_union, mem_univ, iff_true, A, B, mem_ofPred_eq]
    rcases u.1.2 with h0 | ⟨⟨m, hm⟩, hinner⟩
    · exact Or.inr (Or.inl h0)
    · rcases mem_shrinkingWedgeInnerSet_iff.mp hinner with ⟨n, hn⟩
      by_cases hnk : n + 1 = k
      · subst hnk
        have hmk : m = n + 1 := by
          have hlt := u.2.1
          rw [hm] at hlt
          have : |m - (↑(n + 1) : ℤ)| < 1 := by
            have : (|m - (↑(n + 1) : ℤ)| : ℝ) < 1 / 2 := by simpa using hlt
            exact_mod_cast lt_trans this (by norm_num : (1 / 2 : ℝ) < 1)
          exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp this)
        exact Or.inl ⟨by rw [hm, hmk]; norm_cast, hn⟩
      · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨n + 1, ⟨Nat.succ_pos n, hnk⟩, hn⟩))
  have hCA : ContinuousOn (fun u : U ↦ (doubleCoverPosFstSection k hk1 b u).1.2) A := by
    refine ContinuousOn.congr
      (f := fun u : U ↦ signPair b (sqrtPosFst (circleUnitCoord k u.1.1.2))) ?_ ?_
    · refine (continuous_signPair b).comp_continuousOn ?_
      dsimp only [sqrtPosFst, circleUnitCoord]
      refine ContinuousOn.prodMk ?_ ?_
      · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun u _ ↦ ?_
        have hu2 : -1 < 1 - ((k : ℝ) + 1) * u.1.1.2.1 := u.2.2
        exact (Real.sqrt_pos.mpr (by linarith)).ne'
      · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun u _ ↦ ?_
        have hu2 : -1 < 1 - ((k : ℝ) + 1) * u.1.1.2.1 := u.2.2
        exact (Real.sqrt_pos.mpr (by linarith)).ne'
    · intro u hu
      have hu' : u.1.1.1 = k ∧ u.1.1.2 ∈ shrinkingWedgeCircle k := hu
      dsimp only [doubleCoverPosFstSection]
      rw [dite_eq_left_of_eq_true (eq_true hu')]
  have hCB : ContinuousOn (fun u : U ↦ (doubleCoverPosFstSection k hk1 b u).1.2) B := by
    refine ContinuousOn.congr (f := fun _ : U ↦ signPair b (1, 0)) continuousOn_const ?_
    intro u hu
    dsimp only [doubleCoverPosFstSection]
    by_cases h : u.1.1.1 = k ∧ u.1.1.2 ∈ shrinkingWedgeCircle k
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      have hu0 : u.1.1.2 = (0, 0) := by
        rcases hu with h0 | hmem
        · exact h0
        · rcases mem_iUnion₂.mp hmem with ⟨n, ⟨_, hnk⟩, hn⟩
          by_contra hne
          exact hnk (shrinkingWedgeCircle_unique_index hn h.2 hne)
      simp [hu0, circleUnitCoord, sqrtPosFst_one]
    · rw [dite_eq_right_of_eq_false (eq_false h)]
  rw [← continuousOn_univ, ← hCov]
  exact hCA.union_of_isClosed hCB hA hB

private theorem isEvenlyCovered_doubleProj_posFst {e : ShrinkingWedgeCover} {k : ℕ}
    (hk1 : 1 ≤ k) (hke : e.1.1 = k) (hfar : -1 < (circleUnitCoord k e.1.2).1) :
    IsEvenlyCovered shrinkingWedgeDoubleProj e (shrinkingWedgeDoubleProj ⁻¹' {e}) := by
  classical
  let U : Set ShrinkingWedgeCover :=
    {e' | |e'.1.1 - k| < 1 / 2 ∧ -1 < (circleUnitCoord k e'.1.2).1}
  have hU : IsOpen U :=
    (isOpen_lt ((continuous_fst.comp continuous_subtype_val).sub continuous_const).abs
      continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))))
  have heU : e ∈ U := ⟨by rw [hke, sub_self, abs_zero]; norm_num, hfar⟩
  have hfst_ne : ∀ y : shrinkingWedgeDoubleProj ⁻¹' U, y.1.1.2.1 ≠ 0 := by
    intro y
    rcases y.1.2 with ⟨m, _, hme, hmem_m, hsq⟩ | ⟨_, h1 | h2⟩
    · have hmk : m = k := eq_of_abs_sub_lt_half_nat y.2.1 hme
      subst hmk
      have hpos := sqrtPosFst_fst_pos y.2.2
      have hpair := pairSq_sqrtPosFst (circleUnitCoord_sq_sum hmem_m) y.2.2
      rcases pairSq_eq_iff (hsq.trans hpair.symm) with h | h
      · rw [h]; exact hpos.ne'
      · rw [h]; exact neg_ne_zero.mpr hpos.ne'
    · rw [h1]; norm_num
    · rw [h2]; norm_num
  let idx : shrinkingWedgeDoubleProj ⁻¹' U → Bool := fun y ↦ decide (0 < y.1.1.2.1)
  have hidx : Continuous idx := by
    rw [continuous_discrete_rng]
    intro b
    cases b
    · have hEq : idx ⁻¹' {false} = {y | y.1.1.2.1 < 0} := by
        ext y
        simp only [mem_preimage, mem_singleton_iff, idx, decide_eq_false_iff_not, not_lt,
          mem_ofPred_eq]
        exact ⟨fun h ↦ lt_of_le_of_ne h (hfst_ne y), le_of_lt⟩
      rw [hEq]
      exact isOpen_lt (continuous_fst.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_subtype_val))) continuous_const
    · have hEq : idx ⁻¹' {true} = {y | 0 < y.1.1.2.1} := by
        ext y; simp [idx]
      rw [hEq]
      exact isOpen_lt continuous_const (continuous_fst.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_subtype_val)))
  have hproj : ∀ b u, shrinkingWedgeDoubleProj (doubleCoverPosFstSection k hk1 b u) = u.1 :=
    fun b u ↦ by dsimp only [shrinkingWedgeDoubleProj, doubleCoverPosFstSection]; split_ifs <;> rfl
  have hidx_sec : ∀ b u,
      idx ⟨doubleCoverPosFstSection k hk1 b u, Set.mem_preimage.mpr (hproj b u ▸ u.2)⟩ = b := by
    intro b u
    change decide (0 < (doubleCoverPosFstSection k hk1 b u).1.2.1) = b
    by_cases h : u.1.1.1 = k ∧ u.1.1.2 ∈ shrinkingWedgeCircle k
    · have hsec_eq : (doubleCoverPosFstSection k hk1 b u).1.2 =
          signPair b (sqrtPosFst (circleUnitCoord k u.1.1.2)) := by
        dsimp only [doubleCoverPosFstSection]; rw [dite_eq_left_of_eq_true (eq_true h)]
      have hpos := sqrtPosFst_fst_pos u.2.2
      cases b <;> simp [hsec_eq, signPair, hpos, not_lt.mpr (neg_nonpos.mpr hpos.le)]
    · have hsec_eq : (doubleCoverPosFstSection k hk1 b u).1.2 = signPair b (1, 0) := by
        dsimp only [doubleCoverPosFstSection]; rw [dite_eq_right_of_eq_false (eq_false h)]
      cases b <;> simp [hsec_eq, signPair]
  have hsec_idx : ∀ y : shrinkingWedgeDoubleProj ⁻¹' U,
      doubleCoverPosFstSection k hk1 (idx y) ⟨shrinkingWedgeDoubleProj y.1, y.2⟩ = y.1 := by
    intro y
    apply Subtype.ext
    dsimp only [doubleCoverPosFstSection, idx]
    split_ifs with h
    · dsimp only [shrinkingWedgeDoubleProj] at h ⊢
      rcases y.1.2 with ⟨m, _, hme, _, hsq⟩ | ⟨hnone, _⟩
      · have hmk : m = k := eq_of_abs_sub_lt_half_nat y.2.1 hme
        subst hmk
        have hpair := pairSq_sqrtPosFst (circleUnitCoord_sq_sum h.2) y.2.2
        have hpos := sqrtPosFst_fst_pos y.2.2
        dsimp only [shrinkingWedgeDoubleProj] at hpos
        rcases pairSq_eq_iff (hsq.trans hpair.symm) with hpos_eq | hneg_eq
        · have hypos : 0 < y.1.1.2.1 := hpos_eq ▸ hpos
          have hdec : decide (0 < y.1.1.2.1) = true := decide_eq_true hypos
          rw [hdec]
          exact Prod.ext rfl (by simp [signPair, hpos_eq])
        · have hyneg : ¬ (0 < y.1.1.2.1) := by rw [hneg_eq, Prod.fst_neg]; linarith
          have hdec : decide (0 < y.1.1.2.1) = false := decide_eq_false hyneg
          rw [hdec]
          exact Prod.ext rfl (by simp [signPair, hneg_eq])
      · exact absurd h.2 (hnone k hk1 h.1)
    · dsimp only [shrinkingWedgeDoubleProj] at h ⊢
      rcases y.1.2 with ⟨m, _, hme, hmem_m, _⟩ | ⟨_, h1 | h2⟩
      · have hmk : m = k := eq_of_abs_sub_lt_half_nat y.2.1 hme
        subst hmk
        exact absurd ⟨hme, hmem_m⟩ h
      · exact Prod.ext rfl (by rw [h1]; simp [signPair])
      · exact Prod.ext rfl (by rw [h2]; simp [signPair])
  exact isEvenlyCovered_of_sections continuous_shrinkingWedgeDoubleProj heU hU idx hidx
    (doubleCoverPosFstSection k hk1) (continuous_doubleCoverPosFstSection k hk1)
    hproj hidx_sec hsec_idx

private theorem isEvenlyCovered_doubleProj_negFst {e : ShrinkingWedgeCover} {k : ℕ}
    (hk1 : 1 ≤ k) (hke : e.1.1 = k) (hmem : e.1.2 ∈ shrinkingWedgeCircle k)
    (hlt1 : (circleUnitCoord k e.1.2).1 < 1) :
    IsEvenlyCovered shrinkingWedgeDoubleProj e (shrinkingWedgeDoubleProj ⁻¹' {e}) := by
  classical
  have he2_ne : e.1.2 ≠ (0, 0) := fun h0 ↦ by simp [h0, circleUnitCoord] at hlt1
  let U : Set ShrinkingWedgeCover :=
    {e' | |e'.1.1 - k| < 1 / 2 ∧ (circleUnitCoord k e'.1.2).1 < 1 ∧
      e'.1.2 ∉ (⋃ n ∈ ({n : ℕ | n ≠ k} : Set ℕ), shrinkingWedgeCircle n)}
  have hU : IsOpen U :=
    (isOpen_lt ((continuous_fst.comp continuous_subtype_val).sub continuous_const).abs
      continuous_const).inter
      ((isOpen_lt (continuous_const.sub (continuous_const.mul
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))))
        continuous_const).inter
      ((isClosed_iUnion_shrinkingWedgeCircle_of_subset _).isOpen_compl.preimage
        (continuous_snd.comp continuous_subtype_val)))
  have heU : e ∈ U := by
    refine ⟨by rw [hke, sub_self, abs_zero]; norm_num, hlt1, ?_⟩
    intro hbad
    rcases mem_iUnion₂.mp hbad with ⟨n, hnk, hn⟩
    exact hnk (shrinkingWedgeCircle_unique_index hn hmem he2_ne)
  have hU_mem : ∀ e' ∈ U, e'.1.1 = k ∧ e'.1.2 ∈ shrinkingWedgeCircle k := by
    intro e' he'
    have he'0 : e'.1.2 ≠ (0, 0) := fun h0 ↦ by
      have h := he'.2.1; simp [h0, circleUnitCoord] at h
    rcases e'.2 with h0 | ⟨⟨m, hm⟩, hinner⟩
    · exact absurd h0 he'0
    · rcases mem_shrinkingWedgeInnerSet_iff.mp hinner with ⟨n, hn⟩
      have hnk : n + 1 = k := by
        by_contra hne
        exact he'.2.2 (mem_iUnion₂.mpr ⟨n + 1, hne, hn⟩)
      have hmk : m = k := by
        have hlt := he'.1
        rw [hm] at hlt
        have : |m - (k : ℤ)| < 1 := by
          have : (|m - (k : ℤ)| : ℝ) < 1 / 2 := by simpa using hlt
          exact_mod_cast lt_trans this (by norm_num : (1 / 2 : ℝ) < 1)
        exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp this)
      exact ⟨by rw [hm, hmk]; norm_cast, hnk ▸ hn⟩
  have hsnd_ne : ∀ y : shrinkingWedgeDoubleProj ⁻¹' U, y.1.1.2.2 ≠ 0 := by
    intro y
    have ⟨hky, hmemy⟩ := hU_mem y.1.1.1 y.2
    rcases y.1.2 with ⟨m, _, hme, _, hsq⟩ | ⟨hnone, _⟩
    · have hmk : m = k := eq_of_abs_sub_lt_half_nat y.2.1 hme
      subst hmk
      have hpos := sqrtPosSnd_snd_pos y.2.2.1
      have hpair := pairSq_sqrtPosSnd (circleUnitCoord_sq_sum hmemy) y.2.2.1
      rcases pairSq_eq_iff (hsq.trans hpair.symm) with h | h
      · rw [h]; exact hpos.ne'
      · rw [h]; exact neg_ne_zero.mpr hpos.ne'
    · exact absurd hmemy (hnone k hk1 hky)
  let idx : shrinkingWedgeDoubleProj ⁻¹' U → Bool := fun y ↦ decide (0 < y.1.1.2.2)
  have hidx : Continuous idx := by
    rw [continuous_discrete_rng]
    intro b
    cases b
    · have hEq : idx ⁻¹' {false} = {y | y.1.1.2.2 < 0} := by
        ext y
        simp only [mem_preimage, mem_singleton_iff, idx, decide_eq_false_iff_not, not_lt,
          mem_ofPred_eq]
        exact ⟨fun h ↦ lt_of_le_of_ne h (hsnd_ne y), le_of_lt⟩
      rw [hEq]
      exact isOpen_lt (continuous_snd.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_subtype_val))) continuous_const
    · have hEq : idx ⁻¹' {true} = {y | 0 < y.1.1.2.2} := by
        ext y; simp [idx]
      rw [hEq]
      exact isOpen_lt continuous_const (continuous_snd.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_subtype_val)))
  let sec : Bool → U → ShrinkingWedgeDoubleCover := fun b u ↦
    ⟨(u.1, signPair b (sqrtPosSnd (circleUnitCoord k u.1.1.2))),
      Or.inl ⟨k, hk1, (hU_mem u.1 u.2).1, (hU_mem u.1 u.2).2, by
        cases b
        · have hneg : ∀ w : ℝ × ℝ, pairSq (-w) = pairSq w := fun w ↦ by simp [pairSq]
          exact (hneg _).trans
            (pairSq_sqrtPosSnd (circleUnitCoord_sq_sum (hU_mem u.1 u.2).2) u.2.2.1)
        · exact pairSq_sqrtPosSnd (circleUnitCoord_sq_sum (hU_mem u.1 u.2).2) u.2.2.1⟩⟩
  have hsec : ∀ b, Continuous (sec b) := by
    intro b
    refine continuous_induced_rng.mpr (continuous_subtype_val.prodMk ?_)
    refine (continuous_signPair b).comp ?_
    dsimp only [sqrtPosSnd, circleUnitCoord]
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.div (by fun_prop) (by fun_prop) fun u ↦ ?_
      have hu2 : 1 - ((k : ℝ) + 1) * u.1.1.2.1 < 1 := u.2.2.1
      exact (Real.sqrt_pos.mpr (by linarith)).ne'
    · refine Continuous.div (by fun_prop) (by fun_prop) fun u ↦ ?_
      have hu2 : 1 - ((k : ℝ) + 1) * u.1.1.2.1 < 1 := u.2.2.1
      exact (Real.sqrt_pos.mpr (by linarith)).ne'
  have hproj : ∀ b u, shrinkingWedgeDoubleProj (sec b u) = u.1 := fun _ _ ↦ rfl
  have hidx_sec : ∀ b u, idx ⟨sec b u, Set.mem_preimage.mpr (hproj b u ▸ u.2)⟩ = b := by
    intro b u
    dsimp only [idx, sec]
    have hpos := sqrtPosSnd_snd_pos u.2.2.1
    cases b <;> simp [signPair, hpos, not_lt.mpr (neg_nonpos.mpr hpos.le)]
  have hsec_idx : ∀ y : shrinkingWedgeDoubleProj ⁻¹' U,
      sec (idx y) ⟨shrinkingWedgeDoubleProj y.1, y.2⟩ = y.1 := by
    intro y
    apply Subtype.ext
    have ⟨hky, hmemy⟩ := hU_mem y.1.1.1 y.2
    rcases y.1.2 with ⟨m, _, hme, _, hsq⟩ | ⟨hnone, _⟩
    · have hmk : m = k := eq_of_abs_sub_lt_half_nat y.2.1 hme
      subst hmk
      have hpair := pairSq_sqrtPosSnd (circleUnitCoord_sq_sum hmemy) y.2.2.1
      have hpos := sqrtPosSnd_snd_pos y.2.2.1
      dsimp only [shrinkingWedgeDoubleProj] at hpos
      rcases pairSq_eq_iff (hsq.trans hpair.symm) with hpos_eq | hneg_eq
      · have hypos : 0 < y.1.1.2.2 := hpos_eq ▸ hpos
        have hdec : decide (0 < y.1.1.2.2) = true := decide_eq_true hypos
        exact Prod.ext rfl (by dsimp only [sec, idx]; rw [hdec]; simp [signPair, hpos_eq])
      · have hyneg : ¬ (0 < y.1.1.2.2) := by rw [hneg_eq, Prod.snd_neg]; linarith
        have hdec : decide (0 < y.1.1.2.2) = false := decide_eq_false hyneg
        exact Prod.ext rfl (by dsimp only [sec, idx]; rw [hdec]; simp [signPair, hneg_eq])
    · exact absurd hmemy (hnone k hk1 hky)
  exact isEvenlyCovered_of_sections continuous_shrinkingWedgeDoubleProj heU hU idx hidx sec hsec
    hproj hidx_sec hsec_idx

private theorem isClosed_posNat_set : IsClosed {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ r = k} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro r hr
  simp only [mem_compl_iff, mem_ofPred_eq, not_exists, not_and] at hr
  by_cases hr0 : r < 1
  · refine ⟨1 - r, by linarith, fun x hx ↦ ?_⟩
    simp only [mem_compl_iff, mem_ofPred_eq, not_exists, not_and]
    intro k hk1 hx'
    rw [Metric.mem_ball, Real.dist_eq, hx'] at hx
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    linarith [(abs_lt.mp hx).2]
  · set m : ℤ := round r
    have hne : r ≠ m := fun h ↦ by
      have hm1 : 1 ≤ m := by
        have : (1 : ℝ) ≤ r := not_lt.mp hr0
        have hm_ge : (0 : ℝ) < m := by linarith [abs_sub_round r]
        have : (0 : ℤ) < m := by exact_mod_cast hm_ge
        omega
      exact hr m.toNat (by omega)
        (by rw [h]; exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm)
    set δ : ℝ := min |r - m| (1 / 2)
    have hδ : 0 < δ := lt_min (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    simp only [mem_compl_iff, mem_ofPred_eq, not_exists, not_and]
    intro k _ hxk
    rw [Metric.mem_ball, Real.dist_eq, hxk] at hx
    have hkm : |(k : ℝ) - m| < 1 := by
      have h1 := abs_sub_round r
      have h2 : |(k : ℝ) - r| < 1 / 2 := hx.trans_le (min_le_right _ _)
      have htri : |(k : ℝ) - m| ≤ |(k : ℝ) - r| + |r - m| := by
        simpa [sub_eq_add_neg, add_assoc] using abs_add_le ((k : ℝ) - r) (r - m)
      linarith
    have hkmZ : |((k : ℤ) - m)| < 1 := by exact_mod_cast hkm
    have hEq : (k : ℤ) = m := sub_eq_zero.mp (Int.abs_lt_one_iff.mp hkmZ)
    have : |(k : ℝ) - r| < |r - m| := hx.trans_le (min_le_left _ _)
    rw [show (k : ℝ) = m by exact_mod_cast hEq, abs_sub_comm] at this
    exact lt_irrefl _ this

private theorem isClosed_specialDoubleCoverSet :
    IsClosed {e' : ShrinkingWedgeCover |
      ∃ k : ℕ, 1 ≤ k ∧ e'.1.1 = k ∧ e'.1.2 ∈ shrinkingWedgeCircle k} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro e' he'
  simp only [mem_compl_iff, mem_ofPred_eq, not_exists, not_and] at he'
  by_cases hInt : ∃ k : ℕ, 1 ≤ k ∧ e'.1.1 = k
  · rcases hInt with ⟨k, hk1, hke'⟩
    have hnotCk : e'.1.2 ∉ shrinkingWedgeCircle k := he' k hk1 hke'
    let V : Set ShrinkingWedgeCover :=
      {x | |x.1.1 - k| < 1 / 2 ∧ x.1.2 ∉ shrinkingWedgeCircle k}
    have hV : IsOpen V :=
      (isOpen_lt ((continuous_fst.comp continuous_subtype_val).sub continuous_const).abs
        continuous_const).inter
        ((isClosed_shrinkingWedgeCircle k).isOpen_compl.preimage
          (continuous_snd.comp continuous_subtype_val))
    refine mem_nhds_iff.mpr ⟨V, fun x hx ↦ ?_, hV,
      by rw [hke', sub_self, abs_zero]; norm_num, hnotCk⟩
    simp only [mem_compl_iff, mem_ofPred_eq, not_exists, not_and]
    intro m _ hm
    exact (eq_of_abs_sub_lt_half_nat hx.1 hm) ▸ hx.2
  · push Not at hInt
    let V : Set ShrinkingWedgeCover := {x | ∀ k : ℕ, 1 ≤ k → x.1.1 ≠ k}
    have hV : IsOpen V := by
      have hEq : V = (fun x : ShrinkingWedgeCover ↦ x.1.1) ⁻¹'
          {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ r = k}ᶜ := by
        ext x; simp [V]
      rw [hEq]
      exact isClosed_posNat_set.isOpen_compl.preimage (continuous_fst.comp continuous_subtype_val)
    refine mem_nhds_iff.mpr ⟨V, fun x hx ↦ ?_, hV, hInt⟩
    simp only [mem_compl_iff, mem_ofPred_eq, not_exists, not_and]
    intro k hk1 hxk
    exact absurd hxk (hx k hk1)

private theorem isEvenlyCovered_doubleProj_compl {e : ShrinkingWedgeCover}
    (hspec : ∀ k : ℕ, 1 ≤ k → e.1.1 = k → e.1.2 ∉ shrinkingWedgeCircle k) :
    IsEvenlyCovered shrinkingWedgeDoubleProj e (shrinkingWedgeDoubleProj ⁻¹' {e}) := by
  let U : Set ShrinkingWedgeCover :=
    {e' | ∃ k : ℕ, 1 ≤ k ∧ e'.1.1 = k ∧ e'.1.2 ∈ shrinkingWedgeCircle k}ᶜ
  have hU : IsOpen U := isClosed_specialDoubleCoverSet.isOpen_compl
  have heU : e ∈ U := by
    simp only [U, mem_compl_iff, mem_ofPred_eq, not_exists, not_and]
    exact hspec
  have hFiber : ∀ y : shrinkingWedgeDoubleProj ⁻¹' U, y.1.1.2 = (1, 0) ∨ y.1.1.2 = (-1, 0) := by
    intro y
    rcases y.1.2 with ⟨k, hk1, hke, hmem, _⟩ | ⟨_, h⟩
    · exact absurd ⟨k, hk1, hke, hmem⟩ y.2
    · exact h
  let idx : shrinkingWedgeDoubleProj ⁻¹' U → Bool := fun y ↦ decide (0 < y.1.1.2.1)
  have hidx : Continuous idx := by
    rw [continuous_discrete_rng]
    intro b
    cases b
    · have hEq : idx ⁻¹' {false} = {y | y.1.1.2.1 < 0} := by
        ext y
        simp only [mem_preimage, mem_singleton_iff, idx, decide_eq_false_iff_not, not_lt,
          mem_ofPred_eq]
        rcases hFiber y with h1 | h2
        · rw [h1]; norm_num
        · rw [h2]; norm_num
      rw [hEq]
      exact isOpen_lt (continuous_fst.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_subtype_val))) continuous_const
    · have hEq : idx ⁻¹' {true} = {y | 0 < y.1.1.2.1} := by
        ext y; simp [idx]
      rw [hEq]
      exact isOpen_lt continuous_const (continuous_fst.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_subtype_val)))
  let sec : Bool → U → ShrinkingWedgeDoubleCover := fun b u ↦
    ⟨(u.1, if b then (1, 0) else (-1, 0)), Or.inr ⟨fun k hk1 hk hmem ↦ u.2 ⟨k, hk1, hk, hmem⟩,
      by cases b <;> simp⟩⟩
  have hsec : ∀ b, Continuous (sec b) := fun b ↦
    continuous_induced_rng.mpr (continuous_subtype_val.prodMk continuous_const)
  have hproj : ∀ b u, shrinkingWedgeDoubleProj (sec b u) = u.1 := fun _ _ ↦ rfl
  have hidx_sec : ∀ b u, idx ⟨sec b u, Set.mem_preimage.mpr (hproj b u ▸ u.2)⟩ = b := fun b u ↦ by
    cases b <;> simp [idx, sec]
  have hsec_idx : ∀ y : shrinkingWedgeDoubleProj ⁻¹' U,
      sec (idx y) ⟨shrinkingWedgeDoubleProj y.1, y.2⟩ = y.1 := by
    intro y
    apply Subtype.ext
    rcases hFiber y with h1 | h2
    · exact Prod.ext rfl (by dsimp only [sec, idx]; rw [h1]; simp)
    · exact Prod.ext rfl (by dsimp only [sec, idx]; rw [h2]; simp)
  exact isEvenlyCovered_of_sections continuous_shrinkingWedgeDoubleProj heU hU idx hidx sec hsec
    hproj hidx_sec hsec_idx

/-- The $2$-sheeted projection `shrinkingWedgeDoubleProj : Y → E` is a covering map. -/
public theorem isCoveringMap_shrinkingWedgeDoubleProj :
    IsCoveringMap shrinkingWedgeDoubleProj := by
  intro e
  by_cases hspec : ∃ k : ℕ, 1 ≤ k ∧ e.1.1 = k ∧ e.1.2 ∈ shrinkingWedgeCircle k
  · rcases hspec with ⟨k, hk1, hke, hmem⟩
    by_cases hfar : -1 < (circleUnitCoord k e.1.2).1
    · exact isEvenlyCovered_doubleProj_posFst hk1 hke hfar
    · exact isEvenlyCovered_doubleProj_negFst hk1 hke hmem (by linarith)
  · push Not at hspec
    exact isEvenlyCovered_doubleProj_compl hspec

/-- The composite `shrinkingWedgeProj ∘ shrinkingWedgeDoubleProj : Y → B` fails to be a covering
map at the wedge point `(0, 0) ∈ B`. -/
public theorem not_isCoveringMap_shrinkingWedgeProj_comp_doubleProj :
    ¬ IsCoveringMap (shrinkingWedgeProj ∘ shrinkingWedgeDoubleProj) := by
  intro hCov
  let b0 : ShrinkingWedge :=
    ⟨(0, 0), mem_shrinkingWedgeSet_iff.mpr ⟨0, zero_mem_shrinkingWedgeCircle 0⟩⟩
  obtain ⟨U, hb0U, hU, S, hSo, hSi, -, -, hSd, hSU⟩ := (hCov b0).exists_sheets
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hU b0 hb0U
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  set k : ℕ := N + 1
  have hk1 : 1 ≤ k := Nat.succ_pos N
  have hk_rad : 2 / ((k : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    have h1 : 2 < ε * (N : ℝ) := by
      have := (div_lt_iff₀ hε).mp hN; linarith
    have h2 : (N : ℝ) < (k : ℝ) + 1 := by dsimp [k]; push_cast; linarith
    nlinarith
  have hCk_sub : ∀ x : ShrinkingWedge, x.1 ∈ shrinkingWedgeCircle k → x ∈ U := by
    intro x hx
    refine hBall ?_
    change dist x.1 (0, 0) < ε
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    have h1 : |x.1.1| ≤ 2 / ((k : ℝ) + 1) := by
      rw [abs_of_nonneg (shrinkingWedgeCircle_fst_nonneg hx)]
      exact shrinkingWedgeCircle_fst_le hx
    have h2 : |x.1.2| ≤ 2 / ((k : ℝ) + 1) :=
      (shrinkingWedgeCircle_abs_snd_le hx).trans (by
        have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        gcongr; norm_num)
    exact max_lt (h1.trans_lt hk_rad) (h2.trans_lt hk_rad)
  let xFun : ℝ → ℝ × ℝ := fun s ↦
    ((1 - Real.cos (2 * Real.pi * s)) / ((k : ℝ) + 1),
      Real.sin (2 * Real.pi * s) / ((k : ℝ) + 1))
  have hxFun : ∀ s : ℝ, xFun s ∈ shrinkingWedgeCircle k := fun s ↦ by
    rw [mem_shrinkingWedgeCircle_iff]
    dsimp only [xFun]
    have hk0 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hsc := Real.cos_sq_add_sin_sq (2 * Real.pi * s)
    field_simp [hk0]
    nlinarith
  let γ : ℝ → ShrinkingWedgeDoubleCover := fun s ↦
    let e : ShrinkingWedgeCover := ⟨((k : ℝ), xFun s), Or.inr ⟨⟨(k : ℤ), by norm_cast⟩,
      mem_shrinkingWedgeInnerSet_iff.mpr ⟨N, hxFun s⟩⟩⟩
    ⟨(e, (Real.cos (Real.pi * s), Real.sin (Real.pi * s))),
      Or.inl ⟨k, hk1, rfl, hxFun s, by
        dsimp only [pairSq, circleUnitCoord, xFun]
        have hk0 : ((k : ℝ) + 1) ≠ 0 := by positivity
        ext
        · dsimp
          rw [mul_div_cancel₀ _ hk0, sub_sub_cancel,
            show 2 * Real.pi * s = 2 * (Real.pi * s) by ring, Real.cos_two_mul']
        · dsimp
          rw [mul_div_cancel₀ _ hk0, show 2 * Real.pi * s = 2 * (Real.pi * s) by ring,
            Real.sin_two_mul]
          ring⟩⟩
  have hγCont : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    refine (Continuous.subtype_mk ?_ _).prodMk ?_
    · exact continuous_const.prodMk (by dsimp only [xFun]; fun_prop)
    · fun_prop
  have hγ_pre : ∀ s : ℝ, γ s ∈ (shrinkingWedgeProj ∘ shrinkingWedgeDoubleProj) ⁻¹' U := by
    intro s
    refine hCk_sub _ ?_
    change (shrinkingWedgeProj (γ s).1.1).1 ∈ shrinkingWedgeCircle k
    rw [shrinkingWedgeProj_of_int (γ s).1.1 (k := (k : ℤ)) (by dsimp [γ]; norm_cast)]
    exact hxFun s
  have h0_mem : γ 0 ∈ ⋃ i, S i := hSU ▸ hγ_pre 0
  rcases mem_iUnion.mp h0_mem with ⟨i₀, hi₀⟩
  have hOpen1 : IsOpen (γ ⁻¹' S i₀) := (hSo i₀).preimage hγCont
  have hOpen2 : IsOpen (γ ⁻¹' ⋃ j ∈ ({j | j ≠ i₀} : Set _), S j) :=
    (isOpen_biUnion fun j _ ↦ hSo j).preimage hγCont
  have h1_mem : γ 1 ∈ S i₀ := by
    by_contra hnot
    have h1_other : (1 : ℝ) ∈ γ ⁻¹' ⋃ j ∈ ({j | j ≠ i₀} : Set _), S j := by
      rcases mem_iUnion.mp (hSU ▸ hγ_pre 1) with ⟨j, hj⟩
      have hji : j ≠ i₀ := fun h ↦ hnot (h ▸ hj)
      exact mem_iUnion₂.mpr ⟨j, hji, hj⟩
    have hCovI : Icc (0 : ℝ) 1 ⊆
        (γ ⁻¹' S i₀) ∪ (γ ⁻¹' ⋃ j ∈ ({j | j ≠ i₀} : Set _), S j) := by
      intro s _
      rcases mem_iUnion.mp (hSU ▸ hγ_pre s) with ⟨j, hj⟩
      by_cases hji : j = i₀
      · exact Or.inl (hji ▸ hj)
      · exact Or.inr (mem_iUnion₂.mpr ⟨j, hji, hj⟩)
    rcases isPreconnected_Icc _ _ hOpen1 hOpen2 hCovI ⟨0, ⟨le_rfl, zero_le_one⟩, hi₀⟩
      ⟨1, ⟨zero_le_one, le_rfl⟩, h1_other⟩ with ⟨s, _, hs1, hs2⟩
    rcases mem_iUnion₂.mp hs2 with ⟨j, hji, hsj⟩
    exact Set.disjoint_left.mp (hSd hji.symm) hs1 hsj
  have hProjEq : (shrinkingWedgeProj ∘ shrinkingWedgeDoubleProj) (γ 0) =
      (shrinkingWedgeProj ∘ shrinkingWedgeDoubleProj) (γ 1) := by
    apply Subtype.ext
    change (shrinkingWedgeProj (γ 0).1.1).1 = (shrinkingWedgeProj (γ 1).1.1).1
    rw [shrinkingWedgeProj_of_int (γ 0).1.1 (k := (k : ℤ)) (by dsimp [γ]; norm_cast),
      shrinkingWedgeProj_of_int (γ 1).1.1 (k := (k : ℤ)) (by dsimp [γ]; norm_cast)]
    simp [γ, xFun]
  have hEq01 : γ 0 = γ 1 := hSi i₀ hi₀ h1_mem hProjEq
  have hFst : (γ 0).1.2.1 = (γ 1).1.2.1 := congrArg (fun a ↦ a.1.2.1) hEq01
  simp only [γ, mul_zero, Real.cos_zero, mul_one, Real.cos_pi] at hFst
  norm_num at hFst

/-- Existence of a covering map $p \colon E \to B$ and a $2$-sheeted covering map $q \colon Y \to E$
whose composition $p \circ q \colon Y \to B$ is not a covering map. This shows that the finite-fiber
hypothesis on the lower covering map in `IsCoveringMap.comp` cannot be dropped, even when the upper
covering map is $2$-sheeted. -/
public theorem exists_double_cover_comp_not_coveringMap :
    ∃ (B E Y : Type) (_ : TopologicalSpace B) (_ : TopologicalSpace E) (_ : TopologicalSpace Y)
      (p : E → B) (q : Y → E),
      IsCoveringMap p ∧ IsCoveringMap q ∧ (∀ e : E, Set.ncard (q ⁻¹' {e}) = 2) ∧
        ¬ IsCoveringMap (p ∘ q) :=
  ⟨ShrinkingWedge, ShrinkingWedgeCover, ShrinkingWedgeDoubleCover, inferInstance, inferInstance,
    inferInstance, shrinkingWedgeProj, shrinkingWedgeDoubleProj, isCoveringMap_shrinkingWedgeProj,
    isCoveringMap_shrinkingWedgeDoubleProj, ncard_preimage_shrinkingWedgeDoubleProj,
    not_isCoveringMap_shrinkingWedgeProj_comp_doubleProj⟩

/-- Positive contrast witness: reversing the roles of finite and infinite fibers, if the *lower*
covering map has finite fibers (here the trivial $2$-sheeted cover `Prod.fst : Circle × Bool →
Circle`) while the upper covering map has infinite fibers (`Prod.map Circle.exp id`), then their
composition is unconditionally a covering map via `IsCoveringMap.comp`. -/
public theorem isCoveringMap_fst_comp_prodMap_exp :
    IsCoveringMap
      ((Prod.fst : Circle × Bool → Circle) ∘
        (Prod.map Circle.exp (id : Bool → Bool))) := by
  have hLower : IsCoveringMap (Prod.fst : Circle × Bool → Circle) := fun c ↦
    (isEvenlyCovered_of_sections continuous_fst (mem_univ c) isOpen_univ
      (fun x ↦ x.1.2) (continuous_snd.comp continuous_subtype_val)
      (fun b u ↦ (u.1, b)) (fun _ ↦ continuous_subtype_val.prodMk continuous_const)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl))
  have hUpper : IsCoveringMap (Prod.map Circle.exp (id : Bool → Bool)) := by
    have hPull :
        IsCoveringMap (Function.Pullback.fst :
          (Prod.fst : Circle × Bool → Circle).Pullback Circle.exp → Circle × Bool) :=
      Circle.isCoveringMap_exp.pullback_fst continuous_fst
    let eHomeo : (ℝ × Bool) ≃ₜ (Prod.fst : Circle × Bool → Circle).Pullback Circle.exp :=
      { toFun p := ⟨((Circle.exp p.1, p.2), p.1), rfl⟩
        invFun w := (w.1.2, w.1.1.2)
        left_inv _ := rfl
        right_inv w := Subtype.ext (Prod.ext (Prod.ext w.2.symm rfl) rfl)
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          exact ((Circle.exp.continuous.comp continuous_fst).prodMk continuous_snd).prodMk
            continuous_fst
        continuous_invFun :=
          Function.Pullback.continuous_snd.prodMk
            (continuous_snd.comp Function.Pullback.continuous_fst) }
    exact hPull.comp_homeomorph eHomeo
  refine hLower.comp hUpper fun c ↦ ?_
  have hEq : (Prod.fst : Circle × Bool → Circle) ⁻¹' {c} = {(c, false), (c, true)} := by
    ext ⟨c', b⟩
    cases b <;> simp
  rw [hEq]
  exact Set.toFinite _

end Pathologies
