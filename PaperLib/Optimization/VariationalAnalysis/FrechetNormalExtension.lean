/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.AsplundRenorming
public import PaperLib.Optimization.VariationalAnalysis.NormalCone

import PaperLib.Optimization.VariationalAnalysis.MordukhovichSubdiff
import Mathlib.Data.Finsupp.Encodable

/-!
# Exact Fréchet Normal Separable Extension in Banach Asplund Spaces

Infinite-dimensional exact ($\varepsilon = 0$) Fabian two-set separable extension for Fréchet normal
cones under standard Lean axioms:

- `VariationalAnalysis.exists_separable_frechetNormalCone_two_set_extension_invariant`:
  for any separable subspace `W₀` of an Asplund space `Z`, nonempty sets `S₁, S₂`, and bounded
  linear operator `P : Z →L[ℝ] Z`, constructs a closed separable `P`-invariant subspace `W ≥ W₀`
  such that exact Fréchet normals `w₁Star`, `w₂Star` on `W` lift simultaneously to exact Fréchet
  normals `z₁Star`, `z₂Star` on `Z` while preserving `‖z₁Star‖`, `‖z₂Star‖`, and
  `‖z₁Star + z₂Star‖` within arbitrary tolerance `η > 0`.
- `VariationalAnalysis.exists_separable_frechetNormalCone_two_set_extension`:
  standard (operator-free) two-set exact Fréchet normal separable extension.
- `VariationalAnalysis.exists_separable_frechetNormalCone_extension`:
  single-set exact Fréchet normal separable extension.

## Main declarations

- `VariationalAnalysis.exists_separable_frechetNormalCone_two_set_extension_invariant`
- `VariationalAnalysis.exists_separable_frechetNormalCone_two_set_extension`
- `VariationalAnalysis.exists_separable_frechetNormalCone_extension`
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal Pointwise

namespace VariationalAnalysis

section ExactFrechetExtension

private abbrev QPos := {q : ℚ // 0 < q}

private abbrev ScaleTriple := QPos × QPos × QPos

private abbrev FrechetParam := List ScaleTriple × QPos × QPos × QPos × QPos

private structure FrechetWit (Z : Type*) [NormedAddCommGroup Z] (L : List ScaleTriple) where
  n₁ : ℕ
  idx₁ : Fin n₁ → Fin L.length
  lam : Fin n₁ → ℝ
  h : Fin n₁ → Z
  n₂ : ℕ
  idx₂ : Fin n₂ → Fin L.length
  mu : Fin n₂ → ℝ
  k : Fin n₂ → Z
  m : Z
  hlam : ∀ i, 0 ≤ lam i
  hh : ∀ i, ‖h i‖ ≤ (L[idx₁ i].2.1.1 : ℝ)
  hmu : ∀ j, 0 ≤ mu j
  hk : ∀ j, ‖k j‖ ≤ (L[idx₂ j].2.1.1 : ℝ)

section FrechetNormedGroup

variable {Z : Type*} [NormedAddCommGroup Z]

private def emptyFrechetWit (L : List ScaleTriple) : FrechetWit Z L :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, 0, Fin.elim0, Fin.elim0, Fin.elim0, 0,
    fun i ↦ i.elim0, fun i ↦ i.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩

private def coupFrechetWit (L : List ScaleTriple) (v : Z) : FrechetWit Z L :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, 0, Fin.elim0, Fin.elim0, Fin.elim0, v,
    fun i ↦ i.elim0, fun i ↦ i.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩

private noncomputable def frechetTerm (S : Set Z) (y : Z) (L : List ScaleTriple) (δ : ℝ) {n : ℕ}
    (idx : Fin n → Fin L.length) (c : Fin n → ℝ) (v : Fin n → Z) : ℝ :=
  ∑ i, c i * ((L[idx i].1.1 : ℝ) * (Metric.infDist (y + v i) S + δ) +
    (L[idx i].2.2.1 : ℝ) * ‖v i‖)

private lemma frechetTerm_nonneg {S : Set Z} {y : Z} {L : List ScaleTriple} {δ : ℝ} (hδ : 0 ≤ δ)
    {n : ℕ} (idx : Fin n → Fin L.length) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (v : Fin n → Z) :
    0 ≤ frechetTerm S y L δ idx c v :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) <|
    add_nonneg (mul_nonneg (by exact_mod_cast L[idx i].1.2.le)
      (add_nonneg Metric.infDist_nonneg hδ))
      (mul_nonneg (by exact_mod_cast L[idx i].2.2.2.le) (norm_nonneg _))

private lemma frechetTerm_sum_le {S : Set Z} {y : Z} {L : List ScaleTriple} {δ : ℝ} {n : ℕ}
    (idx : Fin n → Fin L.length) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (v : Fin n → Z) :
    (∑ i, c i * (L[idx i].1.1 : ℝ)) * δ ≤ frechetTerm S y L δ idx c v := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hM : (0 : ℝ) ≤ L[idx i].1.1 := by exact_mod_cast L[idx i].1.2.le
  have hε : (0 : ℝ) ≤ L[idx i].2.2.1 := by exact_mod_cast L[idx i].2.2.2.le
  have h1 : (L[idx i].1.1 : ℝ) * δ ≤
      (L[idx i].1.1 : ℝ) * (Metric.infDist (y + v i) S + δ) + (L[idx i].2.2.1 : ℝ) * ‖v i‖ := by
    linarith [mul_nonneg hM (Metric.infDist_nonneg (x := y + v i) (s := S)),
      mul_nonneg hε (norm_nonneg (v i))]
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left h1 (hc i)

private lemma frechetTerm_shift_le {S : Set Z} {y y' : Z} {L : List ScaleTriple} {δ ρ : ℝ}
    (hy : ‖y - y'‖ ≤ ρ) {n : ℕ} (idx : Fin n → Fin L.length) {c : Fin n → ℝ}
    (hc : ∀ i, 0 ≤ c i) (v : Fin n → Z) :
    frechetTerm S y L δ idx c v ≤
      frechetTerm S y' L δ idx c v + (∑ i, c i * (L[idx i].1.1 : ℝ)) * ρ := by
  rw [frechetTerm, frechetTerm, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hM : (0 : ℝ) ≤ L[idx i].1.1 := by exact_mod_cast L[idx i].1.2.le
  have hinf := Metric.infDist_le_infDist_add_dist (x := y + v i) (y := y' + v i) (s := S)
  have hdist : dist (y + v i) (y' + v i) ≤ ρ := by simpa [dist_eq_norm] using hy
  have h1 : (L[idx i].1.1 : ℝ) * (Metric.infDist (y + v i) S + δ) + (L[idx i].2.2.1 : ℝ) * ‖v i‖ ≤
      (L[idx i].1.1 : ℝ) * (Metric.infDist (y' + v i) S + δ) + (L[idx i].2.2.1 : ℝ) * ‖v i‖ +
        (L[idx i].1.1 : ℝ) * ρ := by
    linarith [mul_le_mul_of_nonneg_left
      (by linarith : Metric.infDist (y + v i) S ≤ Metric.infDist (y' + v i) S + ρ) hM]
  linarith [mul_le_mul_of_nonneg_left h1 (hc i)]

end FrechetNormedGroup

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private noncomputable def frechetRem₁ {L : List ScaleTriple} (v₁ : Z) (u : FrechetWit Z L) : Z :=
  v₁ - u.m - ∑ i, u.lam i • u.h i

private noncomputable def frechetRem₂ {L : List ScaleTriple} (v₂ : Z) (u : FrechetWit Z L) : Z :=
  v₂ - u.m - ∑ j, u.mu j • u.k j

private noncomputable def frechetCost (S₁ S₂ : Set Z) (y₁ y₂ : Z) (L : List ScaleTriple)
    (K₁ K₂ α δ : ℝ) (p : Z × Z) (u : FrechetWit Z L) : ℝ :=
  K₁ * ‖frechetRem₁ p.1 u‖ + K₂ * ‖frechetRem₂ p.2 u‖ + α * ‖u.m‖ +
    frechetTerm S₁ y₁ L δ u.idx₁ u.lam u.h + frechetTerm S₂ y₂ L δ u.idx₂ u.mu u.k

private noncomputable def frechetSublinear (S₁ S₂ : Set Z) (y₁ y₂ : Z) (L : List ScaleTriple)
    (K₁ K₂ α δ : ℝ) (p : Z × Z) : ℝ :=
  sInf (Set.range (frechetCost S₁ S₂ y₁ y₂ L K₁ K₂ α δ p))

private lemma frechetCost_nonneg {S₁ S₂ : Set Z} {y₁ y₂ : Z} {L : List ScaleTriple}
    {K₁ K₂ α δ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (p : Z × Z) (u : FrechetWit Z L) : 0 ≤ frechetCost S₁ S₂ y₁ y₂ L K₁ K₂ α δ p u :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg hK₁ (norm_nonneg _)) (mul_nonneg hK₂ (norm_nonneg _)))
    (mul_nonneg hα (norm_nonneg _)))
    (frechetTerm_nonneg hδ u.idx₁ u.hlam u.h))
    (frechetTerm_nonneg hδ u.idx₂ u.hmu u.k)

private lemma frechetSublinear_le_cost {S₁ S₂ : Set Z} {y₁ y₂ : Z} {L : List ScaleTriple}
    {K₁ K₂ α δ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (p : Z × Z) (u : FrechetWit Z L) :
    frechetSublinear S₁ S₂ y₁ y₂ L K₁ K₂ α δ p ≤ frechetCost S₁ S₂ y₁ y₂ L K₁ K₂ α δ p u :=
  csInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact frechetCost_nonneg hK₁ hK₂ hα hδ p v⟩ ⟨u, rfl⟩

private lemma frechetSublinear_pos_hom {S₁ S₂ : Set Z} {y₁ y₂ : Z} {L : List ScaleTriple}
    {K₁ K₂ α δ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    {c : ℝ} (hc : 0 < c) (p : Z × Z) :
    frechetSublinear S₁ S₂ y₁ y₂ L K₁ K₂ α δ (c • p) =
      c * frechetSublinear S₁ S₂ y₁ y₂ L K₁ K₂ α δ p := by
  have hle : ∀ (t : ℝ), 0 < t → ∀ q : Z × Z,
      frechetSublinear S₁ S₂ y₁ y₂ L K₁ K₂ α δ (t • q) ≤
        t * frechetSublinear S₁ S₂ y₁ y₂ L K₁ K₂ α δ q := fun t ht q ↦ by
    rw [← div_le_iff₀' ht]
    refine le_csInf ⟨_, ⟨emptyFrechetWit L, rfl⟩⟩ ?_; rintro _ ⟨u, rfl⟩; rw [div_le_iff₀' ht]
    let u' : FrechetWit Z L := ⟨u.n₁, u.idx₁, fun i ↦ t * u.lam i, u.h,
      u.n₂, u.idx₂, fun j ↦ t * u.mu j, u.k, t • u.m,
      fun i ↦ mul_nonneg ht.le (u.hlam i), u.hh, fun j ↦ mul_nonneg ht.le (u.hmu j), u.hk⟩
    refine (frechetSublinear_le_cost hK₁ hK₂ hα hδ (t • q) u').trans_eq ?_
    have hr1 : frechetRem₁ (t • q).1 u' = t • frechetRem₁ q.1 u := by
      simp only [frechetRem₁, u', Prod.smul_fst, mul_smul, ← Finset.smul_sum, smul_sub]
    have hr2 : frechetRem₂ (t • q).2 u' = t • frechetRem₂ q.2 u := by
      simp only [frechetRem₂, u', Prod.smul_snd, mul_smul, ← Finset.smul_sum, smul_sub]
    have ht1 : frechetTerm S₁ y₁ L δ u'.idx₁ u'.lam u'.h =
        t * frechetTerm S₁ y₁ L δ u.idx₁ u.lam u.h := by
      simp only [frechetTerm, u', Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have ht2 : frechetTerm S₂ y₂ L δ u'.idx₂ u'.mu u'.k =
        t * frechetTerm S₂ y₂ L δ u.idx₂ u.mu u.k := by
      simp only [frechetTerm, u', Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hm : ‖u'.m‖ = t * ‖u.m‖ := by simp [u', norm_smul, Real.norm_of_nonneg ht.le]
    simp only [frechetCost, hr1, hr2, norm_smul, Real.norm_of_nonneg ht.le, hm, ht1, ht2]; ring
  refine le_antisymm (hle c hc p) ?_
  have hback := hle c⁻¹ (inv_pos.2 hc) (c • p)
  rw [inv_smul_smul₀ hc.ne'] at hback; exact (le_inv_mul_iff₀ hc).1 hback

private lemma frechetSublinear_subadd {S₁ S₂ : Set Z} {y₁ y₂ : Z} {L : List ScaleTriple}
    {K₁ K₂ α δ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (p₁ p₂ : Z × Z) :
    frechetSublinear S₁ S₂ y₁ y₂ L K₁ K₂ α δ (p₁ + p₂) ≤
      frechetSublinear S₁ S₂ y₁ y₂ L K₁ K₂ α δ p₁ +
        frechetSublinear S₁ S₂ y₁ y₂ L K₁ K₂ α δ p₂ := by
  have hne : ∀ q : Z × Z, (Set.range (frechetCost S₁ S₂ y₁ y₂ L K₁ K₂ α δ q)).Nonempty :=
    fun _ ↦ ⟨_, ⟨emptyFrechetWit L, rfl⟩⟩
  rw [← sub_le_iff_le_add]; refine le_csInf (hne p₁) ?_; rintro _ ⟨u₁, rfl⟩
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  refine le_csInf (hne p₂) ?_; rintro _ ⟨u₂, rfl⟩; rw [sub_le_iff_le_add']
  let u : FrechetWit Z L := ⟨u₁.n₁ + u₂.n₁, Fin.append u₁.idx₁ u₂.idx₁,
    Fin.append u₁.lam u₂.lam, Fin.append u₁.h u₂.h,
    u₁.n₂ + u₂.n₂, Fin.append u₁.idx₂ u₂.idx₂,
    Fin.append u₁.mu u₂.mu, Fin.append u₁.k u₂.k, u₁.m + u₂.m,
    fun i ↦ Fin.addCases (fun a ↦ by simpa [Fin.append_left] using u₁.hlam a)
      (fun b ↦ by simpa [Fin.append_right] using u₂.hlam b) i,
    fun i ↦ Fin.addCases (fun a ↦ by simpa [Fin.append_left] using u₁.hh a)
      (fun b ↦ by simpa [Fin.append_right] using u₂.hh b) i,
    fun j ↦ Fin.addCases (fun a ↦ by simpa [Fin.append_left] using u₁.hmu a)
      (fun b ↦ by simpa [Fin.append_right] using u₂.hmu b) j,
    fun j ↦ Fin.addCases (fun a ↦ by simpa [Fin.append_left] using u₁.hk a)
      (fun b ↦ by simpa [Fin.append_right] using u₂.hk b) j⟩
  refine (frechetSublinear_le_cost hK₁ hK₂ hα hδ (p₁ + p₂) u).trans ?_
  have hr1 : frechetRem₁ (p₁ + p₂).1 u = frechetRem₁ p₁.1 u₁ + frechetRem₁ p₂.1 u₂ := by
    simp only [frechetRem₁, u, Prod.fst_add, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    abel
  have hr2 : frechetRem₂ (p₁ + p₂).2 u = frechetRem₂ p₁.2 u₁ + frechetRem₂ p₂.2 u₂ := by
    simp only [frechetRem₂, u, Prod.snd_add, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    abel
  have hc1 : frechetTerm S₁ y₁ L δ u.idx₁ u.lam u.h =
      frechetTerm S₁ y₁ L δ u₁.idx₁ u₁.lam u₁.h + frechetTerm S₁ y₁ L δ u₂.idx₁ u₂.lam u₂.h := by
    dsimp only [frechetTerm, u]; rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]
  have hc2 : frechetTerm S₂ y₂ L δ u.idx₂ u.mu u.k =
      frechetTerm S₂ y₂ L δ u₁.idx₂ u₁.mu u₁.k + frechetTerm S₂ y₂ L δ u₂.idx₂ u₂.mu u₂.k := by
    dsimp only [frechetTerm, u]; rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]
  dsimp only [frechetCost]; rw [hr1, hr2, hc1, hc2]
  linarith [mul_le_mul_of_nonneg_left (norm_add_le (frechetRem₁ p₁.1 u₁) (frechetRem₁ p₂.1 u₂)) hK₁,
    mul_le_mul_of_nonneg_left (norm_add_le (frechetRem₂ p₁.2 u₁) (frechetRem₂ p₂.2 u₂)) hK₂,
    mul_le_mul_of_nonneg_left (norm_add_le u₁.m u₂.m) hα]

private def qSpanSet (B : Set Z) : Set Z :=
  Set.range fun f : B →₀ ℚ ↦ f.sum fun x q ↦ (q : ℝ) • x.1

private lemma qSpanSet_countable {B : Set Z} (hB : B.Countable) : (qSpanSet B).Countable :=
  have : Countable B := hB.to_subtype; Set.countable_range _

private lemma qSpanSet_subset_span (B : Set Z) : qSpanSet B ⊆ (Submodule.span ℝ B : Set Z) := by
  rintro _ ⟨f, rfl⟩
  exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span x.2)

private lemma qSpanSet_mono {B₁ B₂ : Set Z} (h : B₁ ⊆ B₂) : qSpanSet B₁ ⊆ qSpanSet B₂ := by
  rintro _ ⟨f, rfl⟩; refine ⟨f.mapDomain (Set.inclusion h), ?_⟩
  dsimp only; rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]

private lemma qSpanSet_dense_closure_span {B : Set Z} :
    ∀ x ∈ (Submodule.span ℝ B).topologicalClosure, ∀ ε > (0 : ℝ),
      ∃ y ∈ qSpanSet B, ‖x - y‖ < ε := by
  classical
  intro x hx ε hε
  obtain ⟨u, hu_span, hu_dist⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
  rw [show Submodule.span ℝ B = Submodule.span ℝ (Set.range (Subtype.val : B → Z)) by simp]
    at hu_span
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hu_span
  let η : ℝ := (ε / 2) / ((c.support.card : ℝ) + 1)
  have hη : 0 < η := div_pos (half_pos hε) (by positivity)
  choose q hq using fun i : B ↦ show ∃ q : ℚ, |((q : ℝ) - c i)| * ‖i.1‖ < η by
    by_cases hi : ‖i.1‖ = 0
    · exact ⟨0, by simp [hi, hη]⟩
    · have hpos : 0 < ‖i.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hi)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (c i) (div_pos hη hpos))
      exact ⟨q, (lt_div_iff₀ hpos).mp (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
  let qf : B →₀ ℚ := Finsupp.onFinset c.support (fun i ↦ if i ∈ c.support then q i else 0)
    fun i hi ↦ by by_contra h; simp [h] at hi
  refine ⟨qf.sum fun i r ↦ (r : ℝ) • i.1, ⟨qf, rfl⟩, ?_⟩
  rw [← dist_eq_norm]; refine (dist_triangle x (c.sum fun i r ↦ r • i.1) _).trans_lt ?_
  have hsub : (qf.sum fun i r ↦ (r : ℝ) • i.1) - (c.sum fun i r ↦ r • i.1) =
      ∑ i ∈ c.support, (((q i : ℝ) - c i) • i.1) := by
    rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (by simp),
      Finsupp.sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ by
      simp only [Finsupp.onFinset_apply, hi, ↓reduceIte, sub_smul]
  have hdiff : dist (c.sum fun i r ↦ r • i.1) (qf.sum fun i r ↦ (r : ℝ) • i.1) < ε / 2 := by
    rw [dist_comm, dist_eq_norm, hsub]
    have h1 : ‖∑ i ∈ c.support, ((q i : ℝ) - c i) • i.1‖ ≤
        ∑ i ∈ c.support, |(q i : ℝ) - c i| * ‖i.1‖ :=
      (norm_sum_le c.support fun i ↦ ((q i : ℝ) - c i) • i.1).trans_eq
        (by simp [norm_smul, Real.norm_eq_abs])
    have h2 : ∑ i ∈ c.support, |(q i : ℝ) - c i| * ‖i.1‖ ≤ (c.support.card : ℝ) * η := by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ c.support) ↦ (hq i).le
    have hlt : (c.support.card : ℝ) * η < ((c.support.card : ℝ) + 1) * η := by nlinarith
    exact (h1.trans h2).trans_lt (hlt.trans_eq (by dsimp [η]; field_simp))
  linarith

private lemma mem_frechetNormalCone_dist_bound {W : Submodule ℝ Z} {S : Set Z} {y : W}
    {wStar : StrongDual ℝ W} {M ε' : ℝ}
    (hinf : ∀ z ∈ W, Metric.infDist z (S ∩ (W : Set Z)) = Metric.infDist z S)
    (hε' : 0 < ε') (hM : ‖wStar‖ + ε' < M)
    (hw : wStar ∈ frechetNormalCone (Subtype.val ⁻¹' S) y) :
    ∃ ρ > (0 : ℝ), ∀ h : W, ‖h‖ ≤ ρ →
      wStar h ≤ M * Metric.infDist (y.1 + h.1) S + ε' * ‖h‖ := by
  have hyS : y.1 ∈ S := (mem_frechetNormalCone_iff.1 hw).1
  obtain ⟨ρ₁, hρ₁, hball⟩ := (mem_frechetNormalCone_iff_exists_pos.1 hw).2 (ε' / 2) (half_pos hε')
  refine ⟨ρ₁ / 4, by positivity, fun h hh ↦ le_of_forall_pos_le_add fun τ hτ ↦ ?_⟩
  have hd_eq := hinf (y.1 + h.1) (W.add_mem y.2 h.2)
  have hM_pos : 0 < M := lt_of_le_of_lt (by linarith [norm_nonneg wStar]) hM
  let σ : ℝ := min (ρ₁ / 4) (τ / M)
  obtain ⟨u, ⟨huS, huW⟩, hu_dist⟩ :=
    (Metric.infDist_lt_iff (x := y.1 + h.1) (s := S ∩ (W : Set Z)) ⟨y.1, hyS, y.2⟩).1
      (lt_add_of_pos_right _ (lt_min (by positivity) (div_pos hτ hM_pos) : 0 < σ))
  let uW : W := ⟨u, huW⟩
  have hu_norm : ‖y.1 + h.1 - u‖ < Metric.infDist (y.1 + h.1) S + σ := by
    simpa [dist_eq_norm, hd_eq] using hu_dist
  have hd_le : Metric.infDist (y.1 + h.1) (S ∩ (W : Set Z)) ≤ ‖h‖ := by
    simpa [dist_eq_norm] using
      Metric.infDist_le_dist_of_mem (x := y.1 + h.1) (s := S ∩ (W : Set Z)) ⟨hyS, y.2⟩
  have htri : ‖uW - y‖ ≤ ‖h‖ + ‖y.1 + h.1 - u‖ := by
    change ‖u - y.1‖ ≤ ‖h.1‖ + ‖y.1 + h.1 - u‖; rw [add_comm]
    simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub u (y.1 + h.1) y.1
  have h1 := hball uW huS (by linarith [min_le_left (ρ₁ / 4) (τ / M)])
  have h2 : wStar (h - (uW - y)) ≤ ‖wStar‖ * ‖y.1 + h.1 - u‖ := by
    have hsub : (h - (uW - y)).1 = y.1 + h.1 - u := by simp [uW]; abel
    simpa [hsub] using (Real.le_norm_self _).trans (wStar.le_opNorm (h - (uW - y)))
  have hw_split : wStar h = wStar (uW - y) + wStar (h - (uW - y)) := by
    rw [← map_add]; congr 1; abel
  have hσ2 : M * σ ≤ τ := (mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le).trans_eq
    (mul_div_cancel₀ τ hM_pos.ne')
  nlinarith [norm_nonneg h, norm_nonneg (y.1 + h.1 - u),
    Metric.infDist_nonneg (x := y.1 + h.1) (s := S)]

private lemma frechet_sum_mul_le {S₁ S₂ : Set Z} {y₁ y₂ : Z} {L : List ScaleTriple}
    {K₁ K₂ α δ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hα : 0 ≤ α) (hδ : 0 < δ)
    (p : Z × Z) (u : FrechetWit Z L) :
    (∑ i, u.lam i * (L[u.idx₁ i].1.1 : ℝ)) + (∑ j, u.mu j * (L[u.idx₂ j].1.1 : ℝ)) ≤
      frechetCost S₁ S₂ y₁ y₂ L K₁ K₂ α δ p u / δ := by
  have h1 := frechetTerm_sum_le (S := S₁) (y := y₁) (δ := δ) u.idx₁ u.hlam u.h
  have h2 := frechetTerm_sum_le (S := S₂) (y := y₂) (δ := δ) u.idx₂ u.hmu u.k
  rw [le_div_iff₀ hδ]; dsimp only [frechetCost]
  linarith [mul_nonneg hK₁ (norm_nonneg (frechetRem₁ p.1 u)),
    mul_nonneg hK₂ (norm_nonneg (frechetRem₂ p.2 u)),
    mul_nonneg hα (norm_nonneg u.m)]

private lemma frechet_dom_of_approx {W : Submodule ℝ Z} {S₁ S₂ : Set Z} {y₁ y₂ : W}
    {w₁Star w₂Star : StrongDual ℝ W} {L : List ScaleTriple} {K₁ K₂ α δ : ℝ}
    (hK₁ : ‖w₁Star‖ < K₁) (hK₂ : ‖w₂Star‖ < K₂) (hα : ‖w₁Star + w₂Star‖ < α) (hδ : 0 < δ)
    (hbd₁ : ∀ (j : Fin L.length) (h : W), ‖h‖ ≤ (L[j].2.1.1 : ℝ) →
      w₁Star h ≤ (L[j].1.1 : ℝ) * Metric.infDist (y₁.1 + h.1) S₁ + (L[j].2.2.1 : ℝ) * ‖h‖)
    (hbd₂ : ∀ (j : Fin L.length) (k : W), ‖k‖ ≤ (L[j].2.1.1 : ℝ) →
      w₂Star k ≤ (L[j].1.1 : ℝ) * Metric.infDist (y₂.1 + k.1) S₂ + (L[j].2.2.1 : ℝ) * ‖k‖)
    (happrox : ∀ (v₁ v₂ : W) (ρ : ℝ), 0 < ρ → ∀ m : ℕ,
      ∃ y₁d y₂d v₁d v₂d : Z, ∃ u' : FrechetWit Z L,
        ‖y₁.1 - y₁d‖ < ρ ∧ ‖y₂.1 - y₂d‖ < ρ ∧ ‖v₁.1 - v₁d‖ < ρ ∧ ‖v₂.1 - v₂d‖ < ρ ∧
        u'.m ∈ W ∧ (∀ i, u'.h i ∈ W) ∧ (∀ j, u'.k j ∈ W) ∧
        frechetCost S₁ S₂ y₁d y₂d L K₁ K₂ α δ (v₁d, v₂d) u' <
          frechetSublinear S₁ S₂ y₁d y₂d L K₁ K₂ α δ (v₁d, v₂d) + 1 / (m + 1 : ℝ))
    (v₁ v₂ : W) :
    w₁Star v₁ + w₂Star v₂ ≤
      frechetSublinear S₁ S₂ y₁.1 y₂.1 L K₁ K₂ α δ (v₁.1, v₂.1) := by
  have hK₁_pos : 0 < K₁ := lt_of_le_of_lt (norm_nonneg _) hK₁
  have hK₂_pos : 0 < K₂ := lt_of_le_of_lt (norm_nonneg _) hK₂
  have hα_pos : 0 < α := lt_of_le_of_lt (norm_nonneg _) hα
  refine le_csInf ⟨_, ⟨emptyFrechetWit L, rfl⟩⟩ ?_; rintro _ ⟨u, rfl⟩
  set T : ℝ := frechetCost S₁ S₂ y₁.1 y₂.1 L K₁ K₂ α δ (v₁.1, v₂.1) u
  have hT_nn : 0 ≤ T := frechetCost_nonneg hK₁_pos.le hK₂_pos.le hα_pos.le hδ.le _ _
  refine le_of_forall_pos_le_add fun τ hτ ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < τ / 2 by positivity)
  let C₀ : ℝ := K₁ + K₂ + (T + K₁ + K₂ + T / δ + 1) / δ + 1
  have hC₀_pos : 0 < C₀ := by positivity
  let ρ : ℝ := min 1 ((τ / 4) / C₀)
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (div_pos (by positivity) hC₀_pos)
  obtain ⟨y₁d, y₂d, v₁d, v₂d, u', hd₁, hd₂, hdv₁, hdv₂, hmW, hhW, hkW, hu'⟩ :=
    happrox v₁ v₂ ρ hρ_pos m
  have hshift : frechetCost S₁ S₂ y₁d y₂d L K₁ K₂ α δ (v₁d, v₂d) u ≤
      T + (K₁ + K₂ + T / δ) * ρ := by
    have hsumM := frechet_sum_mul_le hK₁_pos.le hK₂_pos.le hα_pos.le hδ (v₁.1, v₂.1) u
      (S₁ := S₁) (S₂ := S₂) (y₁ := y₁.1) (y₂ := y₂.1)
    have hn1 : ‖frechetRem₁ v₁d u‖ ≤ ‖frechetRem₁ v₁.1 u‖ + ρ := by
      have htri := norm_add_le (frechetRem₁ v₁.1 u) (v₁d - v₁.1)
      rw [show frechetRem₁ v₁.1 u + (v₁d - v₁.1) = frechetRem₁ v₁d u by dsimp [frechetRem₁]; abel,
        norm_sub_rev] at htri; linarith
    have hn2 : ‖frechetRem₂ v₂d u‖ ≤ ‖frechetRem₂ v₂.1 u‖ + ρ := by
      have htri := norm_add_le (frechetRem₂ v₂.1 u) (v₂d - v₂.1)
      rw [show frechetRem₂ v₂.1 u + (v₂d - v₂.1) = frechetRem₂ v₂d u by dsimp [frechetRem₂]; abel,
        norm_sub_rev] at htri; linarith
    have hs1 := frechetTerm_shift_le (S := S₁) (y := y₁d) (y' := y₁.1) (δ := δ) (ρ := ρ)
      (by rw [norm_sub_rev]; exact hd₁.le) u.idx₁ u.hlam u.h
    have hs2 := frechetTerm_shift_le (S := S₂) (y := y₂d) (y' := y₂.1) (δ := δ) (ρ := ρ)
      (by rw [norm_sub_rev]; exact hd₂.le) u.idx₂ u.hmu u.k
    dsimp only [T, frechetCost] at *
    linarith [mul_le_mul_of_nonneg_left hn1 hK₁_pos.le,
      mul_le_mul_of_nonneg_left hn2 hK₂_pos.le,
      mul_le_mul_of_nonneg_right hsumM hρ_pos.le]
  set T' : ℝ := frechetCost S₁ S₂ y₁d y₂d L K₁ K₂ α δ (v₁d, v₂d) u'
  have hT'_le : T' ≤ T + (K₁ + K₂ + T / δ) * ρ + 1 / (m + 1 : ℝ) := by
    have h2 := frechetSublinear_le_cost (S₁ := S₁) (S₂ := S₂) (y₁ := y₁d) (y₂ := y₂d)
      hK₁_pos.le hK₂_pos.le hα_pos.le hδ.le (v₁d, v₂d) u
    dsimp only [T'] at *; linarith
  let m'W : W := ⟨u'.m, hmW⟩
  let h'W : Fin u'.n₁ → W := fun i ↦ ⟨u'.h i, hhW i⟩
  let k'W : Fin u'.n₂ → W := fun j ↦ ⟨u'.k j, hkW j⟩
  let rem₁W : W := v₁ - m'W - ∑ i, u'.lam i • h'W i
  let rem₂W : W := v₂ - m'W - ∑ j, u'.mu j • k'W j
  have hw_decomp : w₁Star v₁ + w₂Star v₂ =
      w₁Star rem₁W + w₂Star rem₂W + (w₁Star + w₂Star) m'W +
        (∑ i, u'.lam i * w₁Star (h'W i)) + (∑ j, u'.mu j * w₂Star (k'W j)) := by
    conv_lhs => rw [show v₁ = rem₁W + m'W + ∑ i, u'.lam i • h'W i by dsimp [rem₁W]; abel,
      show v₂ = rem₂W + m'W + ∑ j, u'.mu j • k'W j by dsimp [rem₂W]; abel]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, add_apply]; ring
  have hrem₁_bd : w₁Star rem₁W ≤ K₁ * ‖frechetRem₁ v₁d u'‖ + K₁ * ρ := by
    have htri : ‖rem₁W‖ ≤ ‖frechetRem₁ v₁d u'‖ + ρ := by
      change ‖rem₁W.1‖ ≤ _
      have hrv : rem₁W.1 = frechetRem₁ v₁.1 u' := by simp [rem₁W, frechetRem₁, m'W, h'W]
      rw [hrv]; have htr := norm_add_le (frechetRem₁ v₁d u') (v₁.1 - v₁d)
      rw [show frechetRem₁ v₁d u' + (v₁.1 - v₁d) = frechetRem₁ v₁.1 u' by
        dsimp [frechetRem₁]; abel] at htr
      linarith
    linarith [(Real.le_norm_self _).trans (w₁Star.le_opNorm rem₁W),
      mul_le_mul_of_nonneg_left htri hK₁_pos.le,
      mul_le_mul_of_nonneg_right hK₁.le (norm_nonneg rem₁W)]
  have hrem₂_bd : w₂Star rem₂W ≤ K₂ * ‖frechetRem₂ v₂d u'‖ + K₂ * ρ := by
    have htri : ‖rem₂W‖ ≤ ‖frechetRem₂ v₂d u'‖ + ρ := by
      change ‖rem₂W.1‖ ≤ _
      have hrv : rem₂W.1 = frechetRem₂ v₂.1 u' := by simp [rem₂W, frechetRem₂, m'W, k'W]
      rw [hrv]; have htr := norm_add_le (frechetRem₂ v₂d u') (v₂.1 - v₂d)
      rw [show frechetRem₂ v₂d u' + (v₂.1 - v₂d) = frechetRem₂ v₂.1 u' by
        dsimp [frechetRem₂]; abel] at htr
      linarith
    linarith [(Real.le_norm_self _).trans (w₂Star.le_opNorm rem₂W),
      mul_le_mul_of_nonneg_left htri hK₂_pos.le,
      mul_le_mul_of_nonneg_right hK₂.le (norm_nonneg rem₂W)]
  have hm_bd : (w₁Star + w₂Star) m'W ≤ α * ‖u'.m‖ := by
    have h1 := (Real.le_norm_self _).trans ((w₁Star + w₂Star).le_opNorm m'W)
    have h2 : ‖m'W‖ = ‖u'.m‖ := rfl
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hα.le (norm_nonneg u'.m))
  have hsum1_bd : ∑ i, u'.lam i * w₁Star (h'W i) ≤
      frechetTerm S₁ y₁d L δ u'.idx₁ u'.lam u'.h +
        (∑ i, u'.lam i * (L[u'.idx₁ i].1.1 : ℝ)) * ρ := by
    refine le_trans ?_ (frechetTerm_shift_le (S := S₁) (y := y₁.1) (y' := y₁d) (δ := δ)
      (ρ := ρ) hd₁.le u'.idx₁ u'.hlam u'.h)
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (u'.hlam i)
    have hM_nn : (0 : ℝ) ≤ L[u'.idx₁ i].1.1 := by exact_mod_cast L[u'.idx₁ i].1.2.le
    have h1 := hbd₁ (u'.idx₁ i) (h'W i) (u'.hh i)
    change w₁Star (h'W i) ≤
      (L[u'.idx₁ i].1.1 : ℝ) * Metric.infDist (y₁.1 + u'.h i) S₁ +
        (L[u'.idx₁ i].2.2.1 : ℝ) * ‖u'.h i‖ at h1
    linarith [mul_nonneg hM_nn hδ.le]
  have hsum2_bd : ∑ j, u'.mu j * w₂Star (k'W j) ≤
      frechetTerm S₂ y₂d L δ u'.idx₂ u'.mu u'.k +
        (∑ j, u'.mu j * (L[u'.idx₂ j].1.1 : ℝ)) * ρ := by
    refine le_trans ?_ (frechetTerm_shift_le (S := S₂) (y := y₂.1) (y' := y₂d) (δ := δ)
      (ρ := ρ) hd₂.le u'.idx₂ u'.hmu u'.k)
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (u'.hmu j)
    have hM_nn : (0 : ℝ) ≤ L[u'.idx₂ j].1.1 := by exact_mod_cast L[u'.idx₂ j].1.2.le
    have h1 := hbd₂ (u'.idx₂ j) (k'W j) (u'.hk j)
    change w₂Star (k'W j) ≤
      (L[u'.idx₂ j].1.1 : ℝ) * Metric.infDist (y₂.1 + u'.k j) S₂ +
        (L[u'.idx₂ j].2.2.1 : ℝ) * ‖u'.k j‖ at h1
    linarith [mul_nonneg hM_nn hδ.le]
  have hw_le_T' : w₁Star v₁ + w₂Star v₂ ≤ T' + (K₁ + K₂ + T' / δ) * ρ := by
    have hsum'M := frechet_sum_mul_le hK₁_pos.le hK₂_pos.le hα_pos.le hδ (v₁d, v₂d) u'
      (S₁ := S₁) (S₂ := S₂) (y₁ := y₁d) (y₂ := y₂d)
    dsimp only [T', frechetCost] at *; linarith [mul_le_mul_of_nonneg_right hsum'M hρ_pos.le]
  have hT'_cap : T' ≤ T + K₁ + K₂ + T / δ + 1 := by
    have hρ1 : ρ ≤ 1 := min_le_left _ _
    have hm1 : (1 : ℝ) / (m + 1 : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    nlinarith [show 0 ≤ K₁ + K₂ + T / δ by positivity]
  have hC₀_err : (K₁ + K₂ + T / δ) * ρ + (K₁ + K₂ + T' / δ) * ρ ≤ τ / 2 := by
    have hsum_le : (K₁ + K₂ + T / δ) + (K₁ + K₂ + T' / δ) ≤ 2 * C₀ := by
      have h1 : T / δ ≤ (T + K₁ + K₂ + T / δ + 1) / δ :=
        div_le_div_of_nonneg_right
          (by linarith [show 0 ≤ K₁ + K₂ + T / δ + 1 by positivity]) hδ.le
      have h2 : T' / δ ≤ (T + K₁ + K₂ + T / δ + 1) / δ :=
        div_le_div_of_nonneg_right hT'_cap hδ.le
      dsimp only [C₀]; linarith
    have hρ_bd : C₀ * ρ ≤ τ / 4 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀_pos.le).trans_eq
        (mul_div_cancel₀ _ hC₀_pos.ne')
    nlinarith
  linarith

private lemma exists_frechet_subspace_w {S₁ S₂ : Set Z} (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty)
    (W₀ : Submodule ℝ Z) [TopologicalSpace.SeparableSpace W₀] (P : Z →L[ℝ] Z) :
    ∃ W : Submodule ℝ Z, W₀ ≤ W ∧ IsClosed (W : Set Z) ∧ TopologicalSpace.SeparableSpace W ∧
      (∀ z ∈ W, P z ∈ W) ∧
      (∀ z ∈ W, Metric.infDist z (S₁ ∩ (W : Set Z)) = Metric.infDist z S₁) ∧
      (∀ z ∈ W, Metric.infDist z (S₂ ∩ (W : Set Z)) = Metric.infDist z S₂) ∧
      ∀ (y₁ y₂ v₁ v₂ : W) (q : FrechetParam) (ρ : ℝ), 0 < ρ → ∀ m : ℕ,
        ∃ y₁d y₂d v₁d v₂d : Z, ∃ u' : FrechetWit Z q.1,
          ‖y₁.1 - y₁d‖ < ρ ∧ ‖y₂.1 - y₂d‖ < ρ ∧ ‖v₁.1 - v₁d‖ < ρ ∧ ‖v₂.1 - v₂d‖ < ρ ∧
          u'.m ∈ W ∧ (∀ i, u'.h i ∈ W) ∧ (∀ j, u'.k j ∈ W) ∧
          frechetCost S₁ S₂ y₁d y₂d q.1 q.2.1.1 q.2.2.1.1 q.2.2.2.1.1 q.2.2.2.2.1
            (v₁d, v₂d) u' <
          frechetSublinear S₁ S₂ y₁d y₂d q.1 q.2.1.1 q.2.2.1.1 q.2.2.2.1.1 q.2.2.2.2.1
            (v₁d, v₂d) + 1 / (m + 1 : ℝ) := by
  classical
  have hnear₁ : ∀ (u : Z) (m : ℕ), ∃ a ∈ S₁, dist u a < Metric.infDist u S₁ + 1 / (m + 1 : ℝ) :=
    fun u m ↦ (Metric.infDist_lt_iff hS₁).1 (lt_add_of_pos_right _ (by positivity))
  have hnear₂ : ∀ (u : Z) (m : ℕ), ∃ a ∈ S₂, dist u a < Metric.infDist u S₂ + 1 / (m + 1 : ℝ) :=
    fun u m ↦ (Metric.infDist_lt_iff hS₂).1 (lt_add_of_pos_right _ (by positivity))
  choose a₁ ha₁_mem ha₁_dist using hnear₁
  choose a₂ ha₂_mem ha₂_dist using hnear₂
  have hwit : ∀ (y₁ y₂ v₁ v₂ : Z) (q : FrechetParam) (m : ℕ),
      ∃ u : FrechetWit Z q.1,
        frechetCost S₁ S₂ y₁ y₂ q.1 q.2.1.1 q.2.2.1.1 q.2.2.2.1.1 q.2.2.2.2.1 (v₁, v₂) u <
        frechetSublinear S₁ S₂ y₁ y₂ q.1 q.2.1.1 q.2.2.1.1 q.2.2.2.1.1 q.2.2.2.2.1 (v₁, v₂) +
          1 / (m + 1 : ℝ) := fun y₁ y₂ v₁ v₂ q m ↦ by
    have hne : (Set.range (frechetCost S₁ S₂ y₁ y₂ q.1 q.2.1.1 q.2.2.1.1 q.2.2.2.1.1
        q.2.2.2.2.1 (v₁, v₂))).Nonempty := ⟨_, ⟨emptyFrechetWit q.1, rfl⟩⟩
    obtain ⟨_, ⟨u, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos hne (by positivity : (0 : ℝ) < 1 / (m + 1))
    exact ⟨u, hlt⟩
  choose witSel hwitSel using hwit
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense W₀
  let stepSet : Set Z → Set Z := fun B ↦
    let D := qSpanSet B
    B ∪ (P '' D) ∪ (⋃ u : D, ⋃ m : ℕ, {a₁ u.1 m, a₂ u.1 m}) ∪
      (⋃ y₁ : D, ⋃ y₂ : D, ⋃ v₁ : D, ⋃ v₂ : D, ⋃ q : FrechetParam, ⋃ m : ℕ,
        {(witSel y₁.1 y₂.1 v₁.1 v₂.1 q m).m} ∪
          Set.range (witSel y₁.1 y₂.1 v₁.1 v₂.1 q m).h ∪
          Set.range (witSel y₁.1 y₂.1 v₁.1 v₂.1 q m).k)
  let A : ℕ → Set Z := Nat.rec (Subtype.val '' D₀) (fun _ B ↦ stepSet B)
  have hA_cnt : ∀ k, (A k).Countable := fun k ↦ by
    induction k with
    | zero => exact hD₀_cnt.image Subtype.val
    | succ k ih =>
      have hD := qSpanSet_countable ih; have : Countable (qSpanSet (A k)) := hD.to_subtype
      exact ((ih.union (hD.image P)).union
        (Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
          (Set.countable_singleton _).union (Set.countable_singleton _))).union
        (Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
          Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
            Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
              ((Set.countable_singleton _).union (Set.countable_range _)).union
                (Set.countable_range _))
  have hA_mono : Monotone A := monotone_nat_of_le_succ fun _ _ hx ↦ Or.inl (Or.inl (Or.inl hx))
  let Ainf : Set Z := ⋃ k, A k
  let W : Submodule ℝ Z := (Submodule.span ℝ Ainf).topologicalClosure
  have hW_closed : IsClosed (W : Set Z) := Submodule.isClosed_topologicalClosure _
  have hA_sub_W : ∀ k, A k ⊆ W := fun k _ hx ↦
    Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_iUnion.2 ⟨k, hx⟩))
  have hD_dense : ∀ x ∈ W, ∀ ρ > (0 : ℝ), ∃ k, ∃ d ∈ qSpanSet (A k), ‖x - d‖ < ρ :=
    fun x hx ρ hρ ↦ by
      obtain ⟨y, ⟨f, rfl⟩, hy⟩ := qSpanSet_dense_closure_span x hx ρ hρ
      choose idx hidx using fun b : Ainf ↦ Set.mem_iUnion.1 b.2
      let k := f.support.sup idx
      have hk : ∀ b ∈ f.support, b.1 ∈ A k := fun b hb ↦ hA_mono (Finset.le_sup hb) (hidx b)
      let sA : Finset ↥(A k) := f.support.attach.image fun b ↦ ⟨b.1.1, hk b.1 b.2⟩
      let g : ↥(A k) →₀ ℚ := Finsupp.onFinset sA
        (fun a ↦ f ⟨a.1, Set.mem_iUnion.2 ⟨k, a.2⟩⟩) fun a ha ↦
          Finset.mem_image.2 ⟨⟨⟨a.1, Set.mem_iUnion.2 ⟨k, a.2⟩⟩, Finsupp.mem_support_iff.2 ha⟩,
            Finset.mem_attach _ _, rfl⟩
      have hgf : (g.sum fun a r ↦ (r : ℝ) • a.1) = f.sum fun b r ↦ (r : ℝ) • b.1 := by
        rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (by simp),
          Finset.sum_image (by
            rintro ⟨⟨_, _⟩, _⟩ _ ⟨⟨_, _⟩, _⟩ _ h
            simp only [Subtype.mk.injEq] at h; ext; exact h),
          Finsupp.sum, ← Finset.sum_attach f.support]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp
      exact ⟨k, _, ⟨g, rfl⟩, by simpa [hgf] using hy⟩
  have hW₀_le : W₀ ≤ W := fun x hx ↦ by
    change x ∈ (W : Set Z); rw [← hW_closed.closure_eq, Metric.mem_closure_iff]; intro ε hε
    obtain ⟨⟨y, hyW₀⟩, hyD₀, hdist⟩ := Metric.mem_closure_iff.1 (hD₀_dense ⟨x, hx⟩) ε hε
    exact ⟨y, hA_sub_W 0 ⟨⟨y, hyW₀⟩, hyD₀, rfl⟩, hdist⟩
  have hW_sep : TopologicalSpace.SeparableSpace W := by
    have : Countable (qSpanSet Ainf) :=
      (qSpanSet_countable (Set.countable_iUnion hA_cnt)).to_subtype
    exact TopologicalSpace.SeparableSpace.of_denseRange
      (fun u : qSpanSet Ainf ↦
        (⟨u.1, Submodule.le_topologicalClosure _ (qSpanSet_subset_span Ainf u.2)⟩ : W))
      (Metric.denseRange_iff.2 fun ⟨x, hx⟩ ε hε ↦ by
        obtain ⟨y, hy, hxy⟩ := qSpanSet_dense_closure_span x hx ε hε
        exact ⟨⟨y, hy⟩, by simpa [dist_eq_norm] using hxy⟩)
  have hP_inv : ∀ z ∈ W, P z ∈ W := fun z hz ↦ by
    change P z ∈ (W : Set Z); rw [← hW_closed.closure_eq, Metric.mem_closure_iff]; intro ε hε
    obtain ⟨k, d, hd, hzd⟩ := hD_dense z hz (ε / (‖P‖ + 1)) (div_pos hε (by positivity))
    refine ⟨P d, hA_sub_W (k + 1) (Or.inl (Or.inl (Or.inr ⟨d, hd, rfl⟩))), ?_⟩
    rw [dist_eq_norm, ← map_sub]
    exact (P.le_opNorm _).trans_lt <| (mul_le_mul_of_nonneg_left hzd.le (norm_nonneg P)).trans_lt <|
      (mul_lt_mul_of_pos_right (lt_add_one ‖P‖) (div_pos hε (by positivity))).trans_eq
        (mul_div_cancel₀ ε (by positivity))
  have hinf_eq : ∀ {S : Set Z},
      (∀ k (u : qSpanSet (A k)) (m : ℕ),
        ∃ a ∈ S ∩ (W : Set Z), dist u.1 a < Metric.infDist u.1 S + 1 / (m + 1 : ℝ)) →
      ∀ y ∈ W, Metric.infDist y (S ∩ (W : Set Z)) = Metric.infDist y S :=
    fun {S} happrox y hy ↦ by
      obtain ⟨a₀, ha₀, _⟩ := happrox 0 ⟨0, ⟨0, by simp⟩⟩ 0
      refine le_antisymm (le_of_forall_pos_le_add fun τ hτ ↦ ?_)
        (Metric.infDist_le_infDist_of_subset Set.inter_subset_left ⟨a₀, ha₀⟩)
      obtain ⟨k, u, hu, hyu⟩ := hD_dense y hy (τ / 3) (by positivity)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < τ / 3 by positivity)
      obtain ⟨a, ha, hua⟩ := happrox k ⟨u, hu⟩ m
      have h1 := Metric.infDist_le_dist_of_mem (x := y) ha
      have h2 : dist y a ≤ ‖y - u‖ + dist u a := by
        simpa [dist_eq_norm] using dist_triangle y u a
      have h3 : Metric.infDist u S ≤ Metric.infDist y S + ‖y - u‖ := by
        simpa [dist_comm u y, dist_eq_norm] using
          Metric.infDist_le_infDist_add_dist (x := u) (y := y) (s := S)
      dsimp only at hua; linarith
  refine ⟨W, hW₀_le, hW_closed, hW_sep, hP_inv,
    hinf_eq fun k u m ↦ ⟨a₁ u.1 m, ⟨ha₁_mem u.1 m, hA_sub_W (k + 1) (Or.inl (Or.inr
      (Set.mem_iUnion.2 ⟨u, Set.mem_iUnion.2 ⟨m, Or.inl rfl⟩⟩)))⟩, ha₁_dist u.1 m⟩,
    hinf_eq fun k u m ↦ ⟨a₂ u.1 m, ⟨ha₂_mem u.1 m, hA_sub_W (k + 1) (Or.inl (Or.inr
      (Set.mem_iUnion.2 ⟨u, Set.mem_iUnion.2 ⟨m, Or.inr rfl⟩⟩)))⟩, ha₂_dist u.1 m⟩,
    fun y₁ y₂ v₁ v₂ q ρ hρ m ↦ ?_⟩
  obtain ⟨k₁, d₁, hd₁, hr₁⟩ := hD_dense y₁.1 y₁.2 ρ hρ
  obtain ⟨k₂, d₂, hd₂, hr₂⟩ := hD_dense y₂.1 y₂.2 ρ hρ
  obtain ⟨k₃, d₃, hd₃, hr₃⟩ := hD_dense v₁.1 v₁.2 ρ hρ
  obtain ⟨k₄, d₄, hd₄, hr₄⟩ := hD_dense v₂.1 v₂.2 ρ hρ
  let k := max (max k₁ k₂) (max k₃ k₄)
  have hd₁' : d₁ ∈ qSpanSet (A k) := qSpanSet_mono (hA_mono (by omega)) hd₁
  have hd₂' : d₂ ∈ qSpanSet (A k) := qSpanSet_mono (hA_mono (by omega)) hd₂
  have hd₃' : d₃ ∈ qSpanSet (A k) := qSpanSet_mono (hA_mono (by omega)) hd₃
  have hd₄' : d₄ ∈ qSpanSet (A k) := qSpanSet_mono (hA_mono (by omega)) hd₄
  have hmem_wit : ∀ z ∈ ({(witSel d₁ d₂ d₃ d₄ q m).m} ∪
      Set.range (witSel d₁ d₂ d₃ d₄ q m).h ∪ Set.range (witSel d₁ d₂ d₃ d₄ q m).k), z ∈ W :=
    fun z hz ↦ hA_sub_W (k + 1) <| Or.inr <| Set.mem_iUnion.2 ⟨⟨d₁, hd₁'⟩,
      Set.mem_iUnion.2 ⟨⟨d₂, hd₂'⟩, Set.mem_iUnion.2 ⟨⟨d₃, hd₃'⟩,
        Set.mem_iUnion.2 ⟨⟨d₄, hd₄'⟩, Set.mem_iUnion.2 ⟨q, Set.mem_iUnion.2 ⟨m, hz⟩⟩⟩⟩⟩⟩
  exact ⟨d₁, d₂, d₃, d₄, witSel d₁ d₂ d₃ d₄ q m, hr₁, hr₂, hr₃, hr₄,
    hmem_wit _ (Or.inl (Or.inl rfl)),
    fun i ↦ hmem_wit _ (Or.inl (Or.inr ⟨i, rfl⟩)),
    fun j ↦ hmem_wit _ (Or.inr ⟨j, rfl⟩),
    hwitSel d₁ d₂ d₃ d₄ q m⟩

/-- Operator-invariant exact ($\varepsilon = 0$) Fréchet normal two-set separable extension theorem:
in an Asplund space `Z`, any separable subspace `W₀` is contained in a closed separable
`P`-invariant subspace `W` such that exact Fréchet normals `w₁Star`, `w₂Star` to nonempty sets
`S₁`, `S₂` on `W` extend simultaneously to exact Fréchet normals `z₁Star`, `z₂Star` on `Z` with
arbitrary precision `η > 0` on `‖z₁Star‖`, `‖z₂Star‖`, and `‖z₁Star + z₂Star‖`. -/
theorem exists_separable_frechetNormalCone_two_set_extension_invariant
    (hZ : IsAsplundSpace Z) {S₁ S₂ : Set Z} (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty)
    (W₀ : Submodule ℝ Z) [TopologicalSpace.SeparableSpace W₀] (P : Z →L[ℝ] Z) :
    ∃ W : Submodule ℝ Z, W₀ ≤ W ∧ IsClosed (W : Set Z) ∧
      TopologicalSpace.SeparableSpace W ∧ (∀ z ∈ W, P z ∈ W) ∧
      ∀ (y₁ y₂ : W) (w₁Star w₂Star : StrongDual ℝ W) (η : ℝ),
        0 < η →
        w₁Star ∈ frechetNormalCone (Subtype.val ⁻¹' S₁) y₁ →
        w₂Star ∈ frechetNormalCone (Subtype.val ⁻¹' S₂) y₂ →
        ∃ z₁Star z₂Star : StrongDual ℝ Z,
          (∀ w : W, z₁Star w = w₁Star w) ∧
          (∀ w : W, z₂Star w = w₂Star w) ∧
          ‖z₁Star‖ ≤ ‖w₁Star‖ + η ∧
          ‖z₂Star‖ ≤ ‖w₂Star‖ + η ∧
          ‖z₁Star + z₂Star‖ ≤ ‖w₁Star + w₂Star‖ + η ∧
          z₁Star ∈ frechetNormalCone S₁ y₁.1 ∧
          z₂Star ∈ frechetNormalCone S₂ y₂.1 := by
  obtain ⟨W, hW₀_le, hW_closed, hW_sep, hP_inv, hinf₁, hinf₂, hwit_approx⟩ :=
    exists_frechet_subspace_w hS₁ hS₂ W₀ P
  refine ⟨W, hW₀_le, hW_closed, hW_sep, hP_inv,
    fun y₁ y₂ w₁Star w₂Star η hη hw₁ hw₂ ↦ ?_⟩
  obtain ⟨K₁q, hK₁q1, hK₁q2⟩ := exists_rat_btwn (show ‖w₁Star‖ < ‖w₁Star‖ + η by linarith)
  obtain ⟨K₂q, hK₂q1, hK₂q2⟩ := exists_rat_btwn (show ‖w₂Star‖ < ‖w₂Star‖ + η by linarith)
  obtain ⟨αq, hαq1, hαq2⟩ :=
    exists_rat_btwn (show ‖w₁Star + w₂Star‖ < ‖w₁Star + w₂Star‖ + η by linarith)
  have hK₁_pos : (0 : ℝ) < K₁q := lt_of_le_of_lt (norm_nonneg _) hK₁q1
  have hK₂_pos : (0 : ℝ) < K₂q := lt_of_le_of_lt (norm_nonneg _) hK₂q1
  have hα_pos : (0 : ℝ) < αq := lt_of_le_of_lt (norm_nonneg _) hαq1
  have hscale : ∀ k : ℕ, ∃ sc : ScaleTriple,
      (sc.2.2.1 : ℝ) < 1 / (k + 1 : ℝ) ∧
      (∀ h : W, ‖h‖ ≤ (sc.2.1.1 : ℝ) →
        w₁Star h ≤ (sc.1.1 : ℝ) * Metric.infDist (y₁.1 + h.1) S₁ + (sc.2.2.1 : ℝ) * ‖h‖) ∧
      (∀ v : W, ‖v‖ ≤ (sc.2.1.1 : ℝ) →
        w₂Star v ≤ (sc.1.1 : ℝ) * Metric.infDist (y₂.1 + v.1) S₂ + (sc.2.2.1 : ℝ) * ‖v‖) :=
    fun k ↦ by
      obtain ⟨εq, hεq0, hεq1⟩ := exists_rat_btwn (show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity)
      obtain ⟨Mq, hMq1, _⟩ := exists_rat_btwn
        (show max ‖w₁Star‖ ‖w₂Star‖ + 1 < max ‖w₁Star‖ ‖w₂Star‖ + 2 by linarith)
      have hε1 : (εq : ℝ) ≤ 1 := hεq1.le.trans ((div_le_one (by positivity)).2 (by linarith))
      have hM_pos : (0 : ℝ) < Mq := by linarith [norm_nonneg w₁Star, le_max_left ‖w₁Star‖ ‖w₂Star‖]
      obtain ⟨ρ₁, hρ₁, hbd₁⟩ := mem_frechetNormalCone_dist_bound (M := Mq) (ε' := εq) hinf₁ hεq0
        (by linarith [le_max_left ‖w₁Star‖ ‖w₂Star‖]) hw₁
      obtain ⟨ρ₂, hρ₂, hbd₂⟩ := mem_frechetNormalCone_dist_bound (M := Mq) (ε' := εq) hinf₂ hεq0
        (by linarith [le_max_right ‖w₁Star‖ ‖w₂Star‖]) hw₂
      obtain ⟨rq, hrq0, hrq_le⟩ := exists_rat_btwn (show (0 : ℝ) < min ρ₁ ρ₂ by positivity)
      refine ⟨(⟨Mq, by exact_mod_cast hM_pos⟩, ⟨rq, by exact_mod_cast hrq0⟩,
        ⟨εq, by exact_mod_cast hεq0⟩), hεq1,
        fun h hh ↦ hbd₁ h (hh.trans (hrq_le.le.trans (min_le_left _ _))),
        fun v hv ↦ hbd₂ v (hv.trans (hrq_le.le.trans (min_le_right _ _)))⟩
  choose sc hsc_eps hsc_bd₁ hsc_bd₂ using hscale
  let LSeq : ℕ → List ScaleTriple := fun n ↦ List.ofFn fun j : Fin (n + 1) ↦ sc j.1
  let fW : (W.prod W) →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ w₁Star ⟨p.1.1, p.2.1⟩ + w₂Star ⟨p.1.2, p.2.2⟩
      map_add' := fun p q ↦ by
        change w₁Star (⟨p.1.1, p.2.1⟩ + ⟨q.1.1, q.2.1⟩) +
          w₂Star (⟨p.1.2, p.2.2⟩ + ⟨q.1.2, q.2.2⟩) = _; simp only [map_add]; ring
      map_smul' := fun c p ↦ by
        change w₁Star (c • ⟨p.1.1, p.2.1⟩) + w₂Star (c • ⟨p.1.2, p.2.2⟩) = _
        simp only [map_smul, smul_eq_mul, RingHom.id_apply]; ring }
  have hseq : ∀ n : ℕ, ∃ z₁ z₂ : StrongDual ℝ Z,
      (∀ w : W, z₁ w = w₁Star w) ∧ (∀ w : W, z₂ w = w₂Star w) ∧
      ‖z₁‖ ≤ K₁q ∧ ‖z₂‖ ≤ K₂q ∧ ‖z₁ + z₂‖ ≤ αq ∧
      (∀ (k : ℕ), k ≤ n → ∀ h : Z, ‖h‖ ≤ ((sc k).2.1.1 : ℝ) →
        z₁ h ≤ ((sc k).1.1 : ℝ) * (Metric.infDist (y₁.1 + h) S₁ + 1 / (n + 1 : ℝ)) +
          ((sc k).2.2.1 : ℝ) * ‖h‖) ∧
      (∀ (k : ℕ), k ≤ n → ∀ v : Z, ‖v‖ ≤ ((sc k).2.1.1 : ℝ) →
        z₂ v ≤ ((sc k).1.1 : ℝ) * (Metric.infDist (y₂.1 + v) S₂ + 1 / (n + 1 : ℝ)) +
          ((sc k).2.2.1 : ℝ) * ‖v‖) := fun n ↦ by
    let δq : QPos := ⟨(1 : ℚ) / (n + 1 : ℚ), by positivity⟩
    have hδ : (0 : ℝ) < (δq.1 : ℝ) := by exact_mod_cast δq.2
    have hδ_eq : 1 / (n + 1 : ℝ) = (δq.1 : ℝ) := by simp [δq]
    let pSub := frechetSublinear S₁ S₂ y₁.1 y₂.1 (LSeq n) K₁q K₂q αq δq.1
    let qParam : FrechetParam := (LSeq n, ⟨K₁q, by exact_mod_cast hK₁_pos⟩,
      ⟨K₂q, by exact_mod_cast hK₂_pos⟩, ⟨αq, by exact_mod_cast hα_pos⟩, δq)
    have hdom : ∀ p : W.prod W, fW p ≤ pSub p.1 := fun p ↦
      frechet_dom_of_approx hK₁q1 hK₂q1 hαq1 hδ
        (fun j h hh ↦ by
          have hj : qParam.1[j] = sc j.1 := by
            simp only [qParam, LSeq, Fin.getElem_fin, List.getElem_ofFn]
          exact hj ▸ hsc_bd₁ j.1 h (hj ▸ hh))
        (fun j v hv ↦ by
          have hj : qParam.1[j] = sc j.1 := by
            simp only [qParam, LSeq, Fin.getElem_fin, List.getElem_ofFn]
          exact hj ▸ hsc_bd₂ j.1 v (hj ▸ hv))
        (fun v₁ v₂ ρ hρ m ↦ hwit_approx y₁ y₂ v₁ v₂ qParam ρ hρ m)
        ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2⟩
    obtain ⟨G, hG_ext, hG_le⟩ := exists_extension_of_le_sublinear ⟨W.prod W, fW⟩ pSub
      (fun c hc x ↦ frechetSublinear_pos_hom hK₁_pos.le hK₂_pos.le hα_pos.le hδ.le hc x)
      (fun x y ↦ frechetSublinear_subadd hK₁_pos.le hK₂_pos.le hα_pos.le hδ.le x y) hdom
    let g₁ : Z →ₗ[ℝ] ℝ := G.comp (LinearMap.inl ℝ Z Z)
    let g₂ : Z →ₗ[ℝ] ℝ := G.comp (LinearMap.inr ℝ Z Z)
    have hg₁_up : ∀ x : Z, g₁ x ≤ K₁q * ‖x‖ := fun x ↦
      (hG_le (x, 0)).trans <| (frechetSublinear_le_cost hK₁_pos.le hK₂_pos.le hα_pos.le hδ.le
        (x, 0) (emptyFrechetWit (LSeq n))).trans_eq <| by
          unfold frechetCost frechetRem₁ frechetRem₂ emptyFrechetWit frechetTerm
          simp [Finset.univ_eq_empty]
    have hg₂_up : ∀ x : Z, g₂ x ≤ K₂q * ‖x‖ := fun x ↦
      (hG_le (0, x)).trans <| (frechetSublinear_le_cost hK₁_pos.le hK₂_pos.le hα_pos.le hδ.le
        (0, x) (emptyFrechetWit (LSeq n))).trans_eq <| by
          unfold frechetCost frechetRem₁ frechetRem₂ emptyFrechetWit frechetTerm
          simp [Finset.univ_eq_empty]
    have hg_sum_up : ∀ x : Z, g₁ x + g₂ x ≤ αq * ‖x‖ := fun x ↦ by
      have hadd : g₁ x + g₂ x = G (x, x) := by
        change G (x, 0) + G (0, x) = G (x, x); rw [← map_add]; simp
      rw [hadd]
      exact (hG_le (x, x)).trans <| (frechetSublinear_le_cost hK₁_pos.le hK₂_pos.le hα_pos.le hδ.le
        (x, x) (coupFrechetWit (LSeq n) x)).trans_eq <| by
          unfold frechetCost frechetRem₁ frechetRem₂ coupFrechetWit frechetTerm
          simp [Finset.univ_eq_empty]
    have hg₁_bdd : ∀ x : Z, ‖g₁ x‖ ≤ K₁q * ‖x‖ := fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      have hneg := hg₁_up (-x); rw [map_neg, norm_neg] at hneg; exact ⟨by linarith, hg₁_up x⟩
    have hg₂_bdd : ∀ x : Z, ‖g₂ x‖ ≤ K₂q * ‖x‖ := fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      have hneg := hg₂_up (-x); rw [map_neg, norm_neg] at hneg; exact ⟨by linarith, hg₂_up x⟩
    let z₁ : StrongDual ℝ Z := g₁.mkContinuous K₁q hg₁_bdd
    let z₂ : StrongDual ℝ Z := g₂.mkContinuous K₂q hg₂_bdd
    have hz_sum_bdd : ∀ x : Z, ‖(z₁ + z₂) x‖ ≤ αq * ‖x‖ := fun x ↦ by
      change ‖g₁ x + g₂ x‖ ≤ αq * ‖x‖; rw [Real.norm_eq_abs, abs_le]
      have hneg := hg_sum_up (-x); rw [map_neg, map_neg, norm_neg] at hneg
      exact ⟨by linarith, hg_sum_up x⟩
    refine ⟨z₁, z₂,
      fun w ↦ by
        have h := hG_ext ⟨(w.1, 0), ⟨w.2, W.zero_mem⟩⟩
        have h0 : (⟨0, W.zero_mem⟩ : W) = 0 := rfl
        simpa [z₁, g₁, fW, h0] using h,
      fun w ↦ by
        have h := hG_ext ⟨(0, w.1), ⟨W.zero_mem, w.2⟩⟩
        have h0 : (⟨0, W.zero_mem⟩ : W) = 0 := rfl
        simpa [z₂, g₂, fW, h0] using h,
      ContinuousLinearMap.opNorm_le_bound _ hK₁_pos.le hg₁_bdd,
      ContinuousLinearMap.opNorm_le_bound _ hK₂_pos.le hg₂_bdd,
      ContinuousLinearMap.opNorm_le_bound _ hα_pos.le hz_sum_bdd,
      fun k hkn h hh ↦ ?_, fun k hkn v hv ↦ ?_⟩
    · let j : Fin (LSeq n).length := ⟨k, by rw [List.length_ofFn]; omega⟩
      have hj : (LSeq n)[j] = sc k := by simp only [j, LSeq, Fin.getElem_fin, List.getElem_ofFn]
      let u : FrechetWit Z (LSeq n) := ⟨1, fun _ ↦ j, fun _ ↦ 1, fun _ ↦ h,
        0, Fin.elim0, Fin.elim0, Fin.elim0, 0,
        fun _ ↦ zero_le_one, fun _ ↦ by simpa [hj] using hh,
        fun i ↦ i.elim0, fun i ↦ i.elim0⟩
      have hcost := (hG_le (h, 0)).trans
        (frechetSublinear_le_cost hK₁_pos.le hK₂_pos.le hα_pos.le hδ.le (h, 0) u)
      rw [hδ_eq]
      simpa [z₁, g₁, frechetCost, frechetRem₁, frechetRem₂, frechetTerm, u, hj,
        Finset.univ_eq_empty] using hcost
    · let j : Fin (LSeq n).length := ⟨k, by rw [List.length_ofFn]; omega⟩
      have hj : (LSeq n)[j] = sc k := by simp only [j, LSeq, Fin.getElem_fin, List.getElem_ofFn]
      let u : FrechetWit Z (LSeq n) := ⟨0, Fin.elim0, Fin.elim0, Fin.elim0,
        1, fun _ ↦ j, fun _ ↦ 1, fun _ ↦ v, 0,
        fun i ↦ i.elim0, fun i ↦ i.elim0,
        fun _ ↦ zero_le_one, fun _ ↦ by simpa [hj] using hv⟩
      have hcost := (hG_le (0, v)).trans
        (frechetSublinear_le_cost hK₁_pos.le hK₂_pos.le hα_pos.le hδ.le (0, v) u)
      rw [hδ_eq]
      simpa [z₂, g₂, frechetCost, frechetRem₁, frechetRem₂, frechetTerm, u, hj,
        Finset.univ_eq_empty] using hcost
  choose z₁Seq z₂Seq hz₁_ext hz₂_ext hz₁_norm hz₂_norm hz_sum_norm hz₁_bd hz₂_bd using hseq
  obtain ⟨φ₁, z₁Star, hφ₁, hweak₁⟩ :=
    exists_subseq_tendsto_weakDual_of_isAsplundSpace hZ ⟨K₁q, hz₁_norm⟩
  obtain ⟨φ₂, z₂Star, hφ₂, hweak₂⟩ :=
    exists_subseq_tendsto_weakDual_of_isAsplundSpace hZ
      (ξ := fun m ↦ z₂Seq (φ₁ m)) ⟨K₂q, fun m ↦ hz₂_norm (φ₁ m)⟩
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  have hev₁ : ∀ z : Z, Tendsto (fun m ↦ z₁Seq (φ m) z) atTop (𝓝 (z₁Star z)) :=
    fun z ↦ (tendsto_iff_forall_eval_tendsto_topDualPairing.1 hweak₁ z).comp hφ₂.tendsto_atTop
  have hev₂ : ∀ z : Z, Tendsto (fun m ↦ z₂Seq (φ m) z) atTop (𝓝 (z₂Star z)) :=
    tendsto_iff_forall_eval_tendsto_topDualPairing.1 hweak₂
  have hinv0 : Tendsto (fun m ↦ (1 : ℝ) / (φ m + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hcone : ∀ {S : Set Z} {y : Z} {ζ : StrongDual ℝ Z} (gSeq : ℕ → Z → ℝ),
      y ∈ S → (∀ z : Z, Tendsto (fun m ↦ gSeq m z) atTop (𝓝 (ζ z))) →
      (∀ m (k : ℕ), k ≤ φ m → ∀ v : Z, ‖v‖ ≤ ((sc k).2.1.1 : ℝ) →
        gSeq m v ≤ ((sc k).1.1 : ℝ) * (Metric.infDist (y + v) S + 1 / (φ m + 1 : ℝ)) +
          ((sc k).2.2.1 : ℝ) * ‖v‖) →
      ζ ∈ frechetNormalCone S y := by
    intro S y ζ gSeq hyS hev hbd
    rw [mem_frechetNormalCone_iff_exists_pos]
    refine ⟨hyS, fun ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    have hrk : (0 : ℝ) < ((sc k).2.1.1 : ℝ) := by exact_mod_cast (sc k).2.1.2
    refine ⟨((sc k).2.1.1 : ℝ), hrk, fun u huS hu ↦ ?_⟩
    have hinf0 : Metric.infDist (y + (u - y)) S = 0 := by
      simpa [add_sub_cancel] using Metric.infDist_zero_of_mem huS
    have hlim : Tendsto (fun m ↦ ((sc k).1.1 : ℝ) *
        (Metric.infDist (y + (u - y)) S + 1 / (φ m + 1 : ℝ)) +
        ((sc k).2.2.1 : ℝ) * ‖u - y‖) atTop (𝓝 (((sc k).2.2.1 : ℝ) * ‖u - y‖)) := by
      simp only [hinf0, zero_add]
      simpa using (hinv0.const_mul ((sc k).1.1 : ℝ)).add_const (((sc k).2.2.1 : ℝ) * ‖u - y‖)
    have hev_bd : ∀ᶠ m in atTop, gSeq m (u - y) ≤
        ((sc k).1.1 : ℝ) * (Metric.infDist (y + (u - y)) S + 1 / (φ m + 1 : ℝ)) +
          ((sc k).2.2.1 : ℝ) * ‖u - y‖ := by
      filter_upwards [eventually_ge_atTop k] with m hm
      exact hbd m k (hm.trans (hφ.id_le m)) (u - y) hu.le
    have hle := le_of_tendsto_of_tendsto (hev (u - y)) hlim hev_bd
    have hεk : ((sc k).2.2.1 : ℝ) < ε := (hsc_eps k).trans hk
    nlinarith [norm_nonneg (u - y)]
  refine ⟨z₁Star, z₂Star,
    fun w ↦ tendsto_nhds_unique (hev₁ w.1) (by simp [hz₁_ext]),
    fun w ↦ tendsto_nhds_unique (hev₂ w.1) (by simp [hz₂_ext]),
    (ContinuousLinearMap.opNorm_le_bound _ hK₁_pos.le fun z ↦ le_of_tendsto (hev₁ z).norm
      (Eventually.of_forall fun m ↦ ((z₁Seq (φ m)).le_opNorm z).trans
        (mul_le_mul_of_nonneg_right (hz₁_norm (φ m)) (norm_nonneg z)))).trans hK₁q2.le,
    (ContinuousLinearMap.opNorm_le_bound _ hK₂_pos.le fun z ↦ le_of_tendsto (hev₂ z).norm
      (Eventually.of_forall fun m ↦ ((z₂Seq (φ m)).le_opNorm z).trans
        (mul_le_mul_of_nonneg_right (hz₂_norm (φ m)) (norm_nonneg z)))).trans hK₂q2.le,
    (ContinuousLinearMap.opNorm_le_bound _ hα_pos.le fun z ↦ le_of_tendsto
      ((hev₁ z).add (hev₂ z)).norm
      (Eventually.of_forall fun m ↦ ((z₁Seq (φ m) + z₂Seq (φ m)).le_opNorm z).trans
        (mul_le_mul_of_nonneg_right (hz_sum_norm (φ m)) (norm_nonneg z)))).trans hαq2.le,
    hcone (fun m z ↦ z₁Seq (φ m) z) (mem_frechetNormalCone_iff.1 hw₁).1 hev₁
      (fun m k hk v hv ↦ hz₁_bd (φ m) k hk v hv),
    hcone (fun m z ↦ z₂Seq (φ m) z) (mem_frechetNormalCone_iff.1 hw₂).1 hev₂
      (fun m k hk v hv ↦ hz₂_bd (φ m) k hk v hv)⟩

/-- Exact ($\varepsilon = 0$) Fréchet normal two-set separable extension theorem: in an Asplund
space `Z`, any separable subspace `W₀` is contained in a closed separable subspace `W` such that
exact Fréchet normals `w₁Star`, `w₂Star` to nonempty sets `S₁`, `S₂` on `W` extend simultaneously
to exact Fréchet normals `z₁Star`, `z₂Star` on `Z` with arbitrary precision `η > 0` on `‖z₁Star‖`,
`‖z₂Star‖`, and `‖z₁Star + z₂Star‖`. -/
theorem exists_separable_frechetNormalCone_two_set_extension
    (hZ : IsAsplundSpace Z) {S₁ S₂ : Set Z} (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty)
    (W₀ : Submodule ℝ Z) [TopologicalSpace.SeparableSpace W₀] :
    ∃ W : Submodule ℝ Z, W₀ ≤ W ∧ IsClosed (W : Set Z) ∧
      TopologicalSpace.SeparableSpace W ∧
      ∀ (y₁ y₂ : W) (w₁Star w₂Star : StrongDual ℝ W) (η : ℝ),
        0 < η →
        w₁Star ∈ frechetNormalCone (Subtype.val ⁻¹' S₁) y₁ →
        w₂Star ∈ frechetNormalCone (Subtype.val ⁻¹' S₂) y₂ →
        ∃ z₁Star z₂Star : StrongDual ℝ Z,
          (∀ w : W, z₁Star w = w₁Star w) ∧
          (∀ w : W, z₂Star w = w₂Star w) ∧
          ‖z₁Star‖ ≤ ‖w₁Star‖ + η ∧
          ‖z₂Star‖ ≤ ‖w₂Star‖ + η ∧
          ‖z₁Star + z₂Star‖ ≤ ‖w₁Star + w₂Star‖ + η ∧
          z₁Star ∈ frechetNormalCone S₁ y₁.1 ∧
          z₂Star ∈ frechetNormalCone S₂ y₂.1 := by
  obtain ⟨W, hW₀, hcl, hsep, _, hext⟩ :=
    exists_separable_frechetNormalCone_two_set_extension_invariant hZ hS₁ hS₂ W₀
      (ContinuousLinearMap.id ℝ Z)
  exact ⟨W, hW₀, hcl, hsep, hext⟩

/-- Exact ($\varepsilon = 0$) Fréchet normal single-set separable extension theorem: in an Asplund
space `Z`, any separable subspace `W₀` is contained in a closed separable subspace `W` such that
every exact Fréchet normal `wStar` to a nonempty set `S` on `W` extends to an exact Fréchet normal
`zStar` to `S` on `Z` with `‖zStar‖ ≤ ‖wStar‖ + η`. -/
theorem exists_separable_frechetNormalCone_extension
    (hZ : IsAsplundSpace Z) {S : Set Z} (hS : S.Nonempty)
    (W₀ : Submodule ℝ Z) [TopologicalSpace.SeparableSpace W₀] :
    ∃ W : Submodule ℝ Z, W₀ ≤ W ∧ IsClosed (W : Set Z) ∧
      TopologicalSpace.SeparableSpace W ∧
      ∀ (y : W) (wStar : StrongDual ℝ W) (η : ℝ),
        0 < η →
        wStar ∈ frechetNormalCone (Subtype.val ⁻¹' S) y →
        ∃ zStar : StrongDual ℝ Z,
          (∀ w : W, zStar w = wStar w) ∧
          ‖zStar‖ ≤ ‖wStar‖ + η ∧
          zStar ∈ frechetNormalCone S y.1 := by
  obtain ⟨W, hW₀, hcl, hsep, hext⟩ :=
    exists_separable_frechetNormalCone_two_set_extension hZ hS hS W₀
  refine ⟨W, hW₀, hcl, hsep, fun y wStar η hη hw ↦ ?_⟩
  have h0 : (0 : StrongDual ℝ W) ∈ frechetNormalCone (Subtype.val ⁻¹' S) y :=
    zero_mem_frechetNormalCone_iff.2 (mem_frechetNormalCone_iff.1 hw).1
  obtain ⟨z₁Star, _, hz₁_ext, _, hz₁_norm, _, _, hz₁_cone, _⟩ := hext y y wStar 0 η hη hw h0
  exact ⟨z₁Star, hz₁_ext, hz₁_norm, hz₁_cone⟩

end ExactFrechetExtension

end VariationalAnalysis
