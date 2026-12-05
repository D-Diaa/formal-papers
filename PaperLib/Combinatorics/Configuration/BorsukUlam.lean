module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real

import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Sequences

/-!
# Ky Fan's Lemma, Tucker's Lemma, and the Borsuk–Ulam Theorem

Constructs the Kuhn–octahedral triangulation of $\partial [-m, m]^{n+1}$, proves the exact
pseudomanifold pivoting count ($1$ on the equator, $2$ off the equator) on the upper hemisphere,
proves Ky Fan's lemma by induction on $n$ via double counting mod $2$, deduces Tucker's lemma,
and proves the Borsuk–Ulam theorem on the $\ell^\infty$ unit sphere under standard Lean axioms.

## Main definitions

No new public definitions are introduced; `PaperLib.Configuration.borsuk_ulam` uses standard
Mathlib terms (`Continuous`, `Norm`, `Fin`, `ℝ`).

## Main results

- `PaperLib.Configuration.borsuk_ulam`: every continuous map $f : \mathbb{R}^{n+1} \to \mathbb{R}^n$
  that is odd on the $\ell^\infty$ unit sphere $\{x : \|x\| = 1\}$ has a zero on that sphere.

## References

- K. Fan, *A generalization of Tucker's combinatorial lemma with topological applications*,
  Ann. of Math. (2) **56** (1952), 431–437.
- K. Borsuk, *Drei Sätze über die $n$-dimensionale euklidische Sphäre*,
  Fund. Math. **20** (1933), 177–190.
-/

namespace PaperLib.Configuration

open Finset Filter Topology

/-! ### Part 1: Kuhn Triangulation, Pivoting Lemma, Ky Fan's Lemma, and Tucker's Lemma -/

section KuhnTriangulation

private abbrev GridPt (d : ℕ) := Fin d → ℤ

private def absSum {d : ℕ} (v : GridPt d) : ℤ := ∑ i : Fin d, |v i|

private def sg (x : ℤ) : ℤ := if 0 ≤ x then 1 else -1

private lemma eq_of_abs_eq_of_mul_nonneg {a b : ℤ} (h : |a| = |b|) (hm : 0 ≤ a * b) : a = b := by
  rcases abs_eq_abs.mp h with rfl | _ <;> [rfl; nlinarith]

private lemma abs_sub_le_one_of_same_sign {a b : ℤ} (hm : 0 ≤ a * b)
    (h1 : |b| - |a| ≤ 1) (h2 : |a| - |b| ≤ 1) : |a - b| ≤ 1 := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [abs_of_nonneg ha, abs_of_nonneg hb] at h1 h2; rw [abs_le]; omega
  · have : a = 0 := by nlinarith
    subst this; rw [abs_zero, abs_of_neg (not_le.mp hb)] at h1 h2; rw [abs_le]; omega
  · have : b = 0 := by nlinarith
    subst this; rw [abs_zero, abs_of_neg (not_le.mp ha)] at h1 h2; rw [abs_le]; omega
  · rw [abs_of_neg (not_le.mp ha), abs_of_neg (not_le.mp hb)] at h1 h2; rw [abs_le]; omega

private lemma abs_sub_sg {x : ℤ} (hx : x ≠ 0) : |x - sg x| = |x| - 1 := by
  unfold sg; split_ifs with h
  · rw [abs_of_nonneg (by omega), abs_of_nonneg h]
  · rw [abs_of_nonpos (by omega), abs_of_neg (not_le.mp h)]; omega

private lemma mul_sub_sg_nonneg {x y : ℤ} (hx : x ≠ 0) (hxy : 0 ≤ x * y) :
    0 ≤ (x - sg x) * y := by
  unfold sg; split_ifs with h
  · have h1 : 1 ≤ x := by omega
    nlinarith [show 0 ≤ y by nlinarith]
  · have h1 : x ≤ -1 := by omega
    nlinarith [show y ≤ 0 by nlinarith]

private lemma abs_add_sg {x : ℤ} : |x + sg x| = |x| + 1 := by
  unfold sg; split_ifs with h
  · rw [abs_of_nonneg (by omega), abs_of_nonneg h]
  · rw [abs_of_nonpos (by omega), abs_of_neg (not_le.mp h)]; omega

private lemma mul_add_sg_nonneg {x y : ℤ} (hx : x ≠ 0) (hxy : 0 ≤ x * y) :
    0 ≤ (x + sg x) * y := by
  unfold sg; split_ifs with h
  · have h1 : 1 ≤ x := by omega
    nlinarith [show 0 ≤ y by nlinarith]
  · have h1 : x ≤ -1 := by omega
    nlinarith [show y ≤ 0 by nlinarith]

private lemma eq_sub_sg_of {a b : ℤ} (ha : a ≠ 0) (hm : 0 ≤ b * a) (h : |b| = |a| - 1) :
    b = a - sg a :=
  eq_of_abs_eq_of_mul_nonneg (by rw [h, abs_sub_sg ha])
    (by rw [mul_comm]; exact mul_sub_sg_nonneg ha (by linarith))

private lemma eq_add_sg_of {a b : ℤ} (ha : a ≠ 0) (hm : 0 ≤ b * a) (h : |b| = |a| + 1) :
    b = a + sg a :=
  eq_of_abs_eq_of_mul_nonneg (by rw [h, abs_add_sg])
    (by rw [mul_comm]; exact mul_add_sg_nonneg ha (by linarith))

private def IsSimplex {d : ℕ} (m : ℕ) (S : Finset (GridPt d)) : Prop :=
  S.Nonempty ∧ (∀ v ∈ S, ∀ i, |v i| ≤ (m : ℤ)) ∧ (∀ u ∈ S, ∀ w ∈ S, ∀ i, 0 ≤ u i * w i) ∧
  (∀ u ∈ S, ∀ w ∈ S, (∀ i, |u i| ≤ |w i|) ∨ (∀ i, |w i| ≤ |u i|)) ∧
  (∀ u ∈ S, ∀ w ∈ S, ∀ i, |u i - w i| ≤ 1)

private def OnBoundary {d : ℕ} (m : ℕ) (S : Finset (GridPt d)) : Prop :=
  ∃ j : Fin d, ∃ b : Bool, ∀ v ∈ S, v j = if b then (m : ℤ) else -(m : ℤ)

private def OnCubeBoundary {d : ℕ} (m : ℕ) (v : GridPt d) : Prop :=
  (∀ i, |v i| ≤ (m : ℤ)) ∧ ∃ j : Fin d, |v j| = (m : ℤ)

private def InUpper {n : ℕ} (S : Finset (GridPt (n + 1))) : Prop := ∀ v ∈ S, 0 ≤ v (Fin.last n)

private def InLower {n : ℕ} (S : Finset (GridPt (n + 1))) : Prop := ∀ v ∈ S, v (Fin.last n) ≤ 0

private def OnEquator {n : ℕ} (S : Finset (GridPt (n + 1))) : Prop := ∀ v ∈ S, v (Fin.last n) = 0

private def cubeVerts (d m : ℕ) : Finset (GridPt d) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(m : ℤ)) (m : ℤ)

private lemma mem_cubeVerts {d m : ℕ} {v : GridPt d} :
    v ∈ cubeVerts d m ↔ ∀ i, |v i| ≤ (m : ℤ) := by simp [cubeVerts, Fintype.mem_piFinset, abs_le]

private lemma isSimplex_subset {d m : ℕ} {S T : Finset (GridPt d)}
    (hS : IsSimplex m S) (hTS : T ⊆ S) (hT : T.Nonempty) : IsSimplex m T :=
  ⟨hT, fun v hv ↦ hS.2.1 v (hTS hv), fun u hu w hw ↦ hS.2.2.1 u (hTS hu) w (hTS hw),
    fun u hu w hw ↦ hS.2.2.2.1 u (hTS hu) w (hTS hw),
    fun u hu w hw ↦ hS.2.2.2.2 u (hTS hu) w (hTS hw)⟩

private lemma onBoundary_subset {d m : ℕ} {S T : Finset (GridPt d)}
    (hB : OnBoundary m S) (hTS : T ⊆ S) : OnBoundary m T :=
  let ⟨j, b, h⟩ := hB; ⟨j, b, fun v hv ↦ h v (hTS hv)⟩

private lemma onBoundary_iff_exists_abs {d m : ℕ} {S : Finset (GridPt d)}
    (hS : IsSimplex m S) (hm : 0 < m) :
    OnBoundary m S ↔ ∃ j : Fin d, ∀ v ∈ S, |v j| = (m : ℤ) := by
  constructor
  · rintro ⟨j, b, h⟩; exact ⟨j, fun v hv ↦ by rw [h v hv]; cases b <;> simp⟩
  · rintro ⟨j, h⟩; obtain ⟨v₀, hv₀⟩ := hS.1
    rcases abs_eq (Int.natCast_nonneg m) |>.mp (h v₀ hv₀) with hpos | hneg
    · refine ⟨j, true, fun v hv ↦ ?_⟩
      have hmul := hS.2.2.1 v hv v₀ hv₀ j; rw [hpos] at hmul
      simpa [abs_of_nonneg (show 0 ≤ v j by nlinarith)] using h v hv
    · refine ⟨j, false, fun v hv ↦ ?_⟩
      have hmul := hS.2.2.1 v hv v₀ hv₀ j; rw [hneg] at hmul
      have := h v hv; rw [abs_of_nonpos (show v j ≤ 0 by nlinarith)] at this; simp; omega

private lemma isSimplex_insert {d m : ℕ} {F : Finset (GridPt d)} (hF : IsSimplex m F)
    {w : GridPt d} (hbd : ∀ i, |w i| ≤ (m : ℤ)) (hmul : ∀ v ∈ F, ∀ i, 0 ≤ w i * v i)
    (hord : ∀ v ∈ F, (∀ i, |v i| ≤ |w i|) ∨ (∀ i, |w i| ≤ |v i|))
    (hdist : ∀ v ∈ F, ∀ i, |w i - v i| ≤ 1) : IsSimplex m (insert w F) := by
  refine ⟨insert_nonempty w F, fun v hv i ↦ ?_, fun x hx y hy i ↦ ?_,
    fun x hx y hy ↦ ?_, fun x hx y hy i ↦ ?_⟩
  · rcases mem_insert.mp hv with rfl | hv' <;> [exact hbd i; exact hF.2.1 v hv' i]
  · rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy' <;>
      [exact mul_self_nonneg _; exact hmul y hy' i;
       (rw [mul_comm]; exact hmul x hx' i); exact hF.2.2.1 x hx' y hy' i]
  · rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy' <;>
      [exact Or.inl fun _ ↦ le_rfl; exact (hord y hy').symm; exact hord x hx';
       exact hF.2.2.2.1 x hx' y hy']
  · rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy' <;>
      [simp; exact hdist y hy' i; (rw [abs_sub_comm]; exact hdist x hx' i);
       exact hF.2.2.2.2 x hx' y hy' i]

private lemma isSimplex_image {d d' m : ℕ} {S : Finset (GridPt d)} (hS : IsSimplex m S)
    (f : GridPt d → GridPt d')
    (hbd : ∀ v ∈ S, ∀ i, |f v i| ≤ (m : ℤ))
    (hmul : ∀ u ∈ S, ∀ w ∈ S, ∀ i, 0 ≤ f u i * f w i)
    (hord : ∀ u ∈ S, ∀ w ∈ S, (∀ i, |u i| ≤ |w i|) → ∀ i, |f u i| ≤ |f w i|)
    (hdist : ∀ u ∈ S, ∀ w ∈ S, ∀ i, |f u i - f w i| ≤ 1) : IsSimplex m (S.image f) := by
  refine ⟨hS.1.image _, ?_, ?_, ?_, ?_⟩
  · intro v hv i; rcases mem_image.mp hv with ⟨u, hu, rfl⟩; exact hbd u hu i
  · intro x hx y hy i
    rcases mem_image.mp hx with ⟨u, hu, rfl⟩; rcases mem_image.mp hy with ⟨w, hw, rfl⟩
    exact hmul u hu w hw i
  · intro x hx y hy
    rcases mem_image.mp hx with ⟨u, hu, rfl⟩; rcases mem_image.mp hy with ⟨w, hw, rfl⟩
    exact (hS.2.2.2.1 u hu w hw).imp (hord u hu w hw) (hord w hw u hu)
  · intro x hx y hy i
    rcases mem_image.mp hx with ⟨u, hu, rfl⟩; rcases mem_image.mp hy with ⟨w, hw, rfl⟩
    exact hdist u hu w hw i

private lemma isSimplex_image_neg {d m : ℕ} {S : Finset (GridPt d)} (hS : IsSimplex m S) :
    IsSimplex m (S.image (-·)) :=
  isSimplex_image hS (-·) (fun v hv i ↦ by simpa using hS.2.1 v hv i)
    (fun u hu w hw i ↦ by simpa using hS.2.2.1 u hu w hw i)
    (fun _ _ _ _ h i ↦ by simpa using h i)
    (fun u hu w hw i ↦ by
      rw [show (-u) i - (-w) i = -(u i - w i) by simp [sub_eq_add_neg]; ring, abs_neg]
      exact hS.2.2.2.2 u hu w hw i)

private lemma onBoundary_image_neg {d m : ℕ} {S : Finset (GridPt d)} (hB : OnBoundary m S) :
    OnBoundary m (S.image (-·)) := by
  rcases hB with ⟨j, b, h⟩
  refine ⟨j, !b, fun v hv ↦ ?_⟩
  rcases mem_image.mp hv with ⟨u, hu, rfl⟩; cases b <;> simp [Pi.neg_apply, h u hu]

private lemma isSimplex_image_snoc {n m : ℕ} {S : Finset (GridPt (n + 1))} (hS : IsSimplex m S) :
    IsSimplex m (S.image fun v : GridPt (n + 1) ↦ Fin.snoc v (0 : ℤ)) :=
  isSimplex_image hS _
    (fun v hv i ↦ by cases i using Fin.lastCases <;> simp [hS.2.1 v hv])
    (fun u hu w hw i ↦ by cases i using Fin.lastCases <;> simp [hS.2.2.1 u hu w hw])
    (fun _ _ _ _ h i ↦ by cases i using Fin.lastCases <;> simp [h])
    (fun u hu w hw i ↦ by cases i using Fin.lastCases <;> simp [hS.2.2.2.2 u hu w hw])

private lemma isSimplex_image_proj {n m : ℕ} {S : Finset (GridPt (n + 2))} (hS : IsSimplex m S) :
    IsSimplex m (S.image fun v : GridPt (n + 2) ↦ fun i : Fin (n + 1) ↦ -(v i.castSucc)) :=
  isSimplex_image hS _
    (fun v hv i ↦ by simpa using hS.2.1 v hv i.castSucc)
    (fun u hu w hw i ↦ by simpa using hS.2.2.1 u hu w hw i.castSucc)
    (fun _ _ _ _ h i ↦ by simpa using h i.castSucc)
    (fun u hu w hw i ↦ by
      rw [show -u i.castSucc - -w i.castSucc = -(u i.castSucc - w i.castSucc) by ring, abs_neg]
      exact hS.2.2.2.2 u hu w hw i.castSucc)

private lemma absSum_lt_of_le_ne {d m : ℕ} {S : Finset (GridPt d)} (hS : IsSimplex m S)
    {u w : GridPt d} (hu : u ∈ S) (hw : w ∈ S) (hle : ∀ i, |u i| ≤ |w i|) (hne : u ≠ w) :
    absSum u < absSum w := by
  have hex : ∃ i, |u i| < |w i| := by
    by_contra h; push Not at h; apply hne; ext i
    exact eq_of_abs_eq_of_mul_nonneg (le_antisymm (hle i) (h i)) (hS.2.2.1 u hu w hw i)
  rcases hex with ⟨i, hi⟩
  exact Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, mem_univ i, hi⟩

private lemma absSum_le_iff {d m : ℕ} {S : Finset (GridPt d)} (hS : IsSimplex m S)
    {u w : GridPt d} (hu : u ∈ S) (hw : w ∈ S) :
    absSum u ≤ absSum w ↔ ∀ i, |u i| ≤ |w i| := by
  constructor
  · intro h; rcases hS.2.2.2.1 u hu w hw with h1 | h2
    · exact h1
    · by_cases heq : u = w
      · subst heq; exact fun _ ↦ le_rfl
      · exact absurd (absSum_lt_of_le_ne hS hw hu h2 (Ne.symm heq)) (not_lt.mpr h)
  · exact fun h ↦ Finset.sum_le_sum fun i _ ↦ h i

private lemma absSum_injOn {d m : ℕ} {S : Finset (GridPt d)} (hS : IsSimplex m S) :
    Set.InjOn absSum (S : Set (GridPt d)) := fun u hu w hw heq ↦ by
  by_contra hne; rcases hS.2.2.2.1 u hu w hw with h1 | h2
  · exact ne_of_lt (absSum_lt_of_le_ne hS hu hw h1 hne) heq
  · exact ne_of_gt (absSum_lt_of_le_ne hS hw hu h2 (Ne.symm hne)) heq

private lemma exists_sortedVerts {d m k : ℕ} {S : Finset (GridPt d)}
    (hS : IsSimplex m S) (hk : S.card = k) :
    ∃ u : Fin k → GridPt d,
      Function.Injective u ∧ Finset.univ.image u = S ∧
      StrictMono (fun r ↦ absSum (u r)) ∧
      ∀ r r' : Fin k, r ≤ r' → ∀ i, |u r i| ≤ |u r' i| := by
  classical
  have hcard : (S.image absSum).card = k := by rw [Finset.card_image_of_injOn (absSum_injOn hS), hk]
  let e : Fin k ↪o ℤ := (S.image absSum).orderEmbOfFin hcard
  have hmem : ∀ r : Fin k, ∃ v ∈ S, absSum v = e r :=
    fun r ↦ Finset.mem_image.mp (Finset.orderEmbOfFin_mem _ hcard r)
  let u : Fin k → GridPt d := fun r ↦ Classical.choose (hmem r)
  have hu_mem : ∀ r, u r ∈ S := fun r ↦ (Classical.choose_spec (hmem r)).1
  have hu_sum : ∀ r, absSum (u r) = e r := fun r ↦ (Classical.choose_spec (hmem r)).2
  have hstrict : StrictMono (fun r ↦ absSum (u r)) := fun r₁ r₂ hlt ↦ by
    dsimp only; rw [hu_sum, hu_sum]; exact e.strictMono hlt
  have hinj : Function.Injective u := fun r₁ r₂ h ↦ hstrict.injective (congrArg absSum h)
  refine ⟨u, hinj, Finset.eq_of_subset_of_card_le
      (fun v hv ↦ by rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩; exact hu_mem r)
      (by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hk]),
    hstrict, fun r₁ r₂ hle ↦ (absSum_le_iff hS (hu_mem r₁) (hu_mem r₂)).mp (hstrict.monotone hle)⟩

private lemma absSum_step_ge {d k : ℕ} {u : Fin k → GridPt d}
    (hstrict : StrictMono (fun r ↦ absSum (u r))) (r₁ r₂ : Fin k) (h : r₁ ≤ r₂) :
    absSum (u r₁) + (r₂.1 - r₁.1 : ℤ) ≤ absSum (u r₂) := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
  induction t generalizing r₂ with
  | zero => have : r₂ = r₁ := Fin.ext (by omega); subst this; simp
  | succ t ih =>
    let r' : Fin k := ⟨r₁.1 + t, by omega⟩
    have h1 := ih r' (by change r₁.1 ≤ r₁.1 + t; omega) rfl
    have h2 : absSum (u r') < absSum (u r₂) := hstrict (by change r'.1 < r₂.1; dsimp [r']; omega)
    have hval : (r'.1 : ℤ) = (r₁.1 : ℤ) + (t : ℤ) := by simp [r']
    have hval2 : (r₂.1 : ℤ) = (r₁.1 : ℤ) + (t : ℤ) + 1 := by omega
    omega

private lemma absSum_diff_eq_card_inc {d m : ℕ} {S : Finset (GridPt d)} (hS : IsSimplex m S)
    {u w : GridPt d} (hu : u ∈ S) (hw : w ∈ S) (hle : ∀ i, |u i| ≤ |w i|) :
    absSum w - absSum u = ((Finset.univ.filter fun i : Fin d ↦ |u i| < |w i|).card : ℤ) := by
  have hdiff : ∀ i : Fin d, |w i| - |u i| = if |u i| < |w i| then 1 else 0 := fun i ↦ by
    have h1 := hle i; have h2 := abs_sub_abs_le_abs_sub (w i) (u i)
    have h3 := hS.2.2.2.2 w hw u hu i; split_ifs <;> omega
  unfold absSum; rw [← Finset.sum_sub_distrib]; simp_rw [hdiff, Finset.sum_boole]

private lemma nSimplex_props {n m : ℕ} {σ : Finset (GridPt (n + 1))}
    (hσ : IsSimplex m σ) (hB : OnBoundary m σ) (hcard : σ.card = n + 1) (hm : 0 < m) :
    ∃ u : Fin (n + 1) → GridPt (n + 1), Finset.univ.image u = σ ∧
      (∀ r : Fin (n + 1), absSum (u r) = absSum (u 0) + (r.1 : ℤ)) ∧
      (∀ r r' : Fin (n + 1), r ≤ r' → ∀ i, |u r i| ≤ |u r' i|) ∧
      (∀ i : Fin (n + 1), u (Fin.last n) i ≠ 0) := by
  obtain ⟨u, _, himg, hstrict, hmono⟩ := exists_sortedVerts hσ hcard
  have hu_mem : ∀ r, u r ∈ σ := fun r ↦ himg ▸ mem_image_of_mem u (mem_univ r)
  have hge : (n : ℤ) ≤ absSum (u (Fin.last n)) - absSum (u 0) := by
    have := absSum_step_ge hstrict 0 (Fin.last n) (Fin.zero_le _); simp at this; omega
  obtain ⟨j₀, hj₀⟩ := (onBoundary_iff_exists_abs hσ hm).mp hB
  let A := Finset.univ.filter fun i : Fin (n + 1) ↦ |u 0 i| < |u (Fin.last n) i|
  have hj₀_not : j₀ ∉ A := by
    simp only [A, mem_filter, mem_univ, true_and, not_lt,
      hj₀ _ (hu_mem 0), hj₀ _ (hu_mem _), le_rfl]
  have hA_sub : A ⊆ Finset.univ.erase j₀ := fun i hi ↦
    mem_erase.mpr ⟨fun h ↦ hj₀_not (h ▸ hi), mem_univ i⟩
  have hA_le : A.card ≤ n := by
    have h1 := Finset.card_le_card hA_sub
    rw [Finset.card_erase_of_mem (mem_univ j₀), Finset.card_fin] at h1; omega
  have hdiff : absSum (u (Fin.last n)) - absSum (u 0) = (A.card : ℤ) :=
    absSum_diff_eq_card_inc hσ (hu_mem 0) (hu_mem (Fin.last n)) (hmono 0 _ (Fin.zero_le _))
  have hspan : absSum (u (Fin.last n)) - absSum (u 0) = (n : ℤ) := by omega
  have hA_eq : A = Finset.univ.erase j₀ := Finset.eq_of_subset_of_card_le hA_sub
    (by rw [Finset.card_erase_of_mem (mem_univ j₀), Finset.card_fin]; omega)
  refine ⟨u, himg, fun r ↦ ?_, hmono, fun i ↦ ?_⟩
  · have h1 := absSum_step_ge hstrict 0 r (Fin.zero_le _)
    have h2 := absSum_step_ge hstrict r (Fin.last n) (Fin.le_last _); simp at h1 h2; omega
  · by_cases hi : i = j₀
    · subst hi; have := hj₀ (u (Fin.last n)) (hu_mem (Fin.last n))
      intro h0; rw [h0] at this; simp at this; omega
    · have hmem : i ∈ A := by rw [hA_eq]; exact mem_erase.mpr ⟨hi, mem_univ i⟩
      simp only [A, mem_filter, mem_univ, true_and] at hmem
      have hnn : 0 ≤ |u 0 i| := abs_nonneg _; intro h0; rw [h0, abs_zero] at hmem; omega

private lemma nSimplex_upper_or_lower {n m : ℕ} {σ : Finset (GridPt (n + 1))}
    (hσ : IsSimplex m σ) (hB : OnBoundary m σ) (hcard : σ.card = n + 1) (hm : 0 < m) :
    (InUpper σ ∧ ¬ InLower σ) ∨ (InLower σ ∧ ¬ InUpper σ) := by
  obtain ⟨u, himg, _, _, hnz⟩ := nSimplex_props hσ hB hcard hm
  have hmax_mem : u (Fin.last n) ∈ σ := himg ▸ mem_image_of_mem u (mem_univ _)
  rcases lt_or_gt_of_ne (hnz (Fin.last n)) with hneg | hpos
  · right; refine ⟨fun v hv ↦ ?_, fun hu ↦ not_le.mpr hneg (hu _ hmax_mem)⟩
    have := hσ.2.2.1 v hv (u (Fin.last n)) hmax_mem (Fin.last n); nlinarith
  · left; refine ⟨fun v hv ↦ ?_, fun hl ↦ not_le.mpr hpos (hl _ hmax_mem)⟩
    have := hσ.2.2.1 v hv (u (Fin.last n)) hmax_mem (Fin.last n); nlinarith

private noncomputable def upperSimplices (n m : ℕ) : Finset (Finset (GridPt (n + 1))) := by
  classical exact (cubeVerts (n + 1) m).powerset.filter fun σ ↦
    IsSimplex m σ ∧ OnBoundary m σ ∧ InUpper σ ∧ σ.card = n + 1

private lemma mem_upperSimplices {n m : ℕ} {σ : Finset (GridPt (n + 1))} :
    σ ∈ upperSimplices n m ↔ IsSimplex m σ ∧ OnBoundary m σ ∧ InUpper σ ∧ σ.card = n + 1 := by
  classical
  simp only [upperSimplices, mem_filter, mem_powerset, and_iff_right_iff_imp]
  exact fun h v hv ↦ mem_cubeVerts.mpr (h.1.2.1 v hv)

private lemma upper_face_card_pivots {n m : ℕ} (hn : 1 ≤ n) (hm : 0 < m)
    {F : Finset (GridPt (n + 1))}
    (hF : IsSimplex m F) (hB : OnBoundary m F) (hU : InUpper F) (hcard : F.card = n) :
    (OnEquator F → ((upperSimplices n m).filter (F ⊆ ·)).card = 1) ∧
    (¬ OnEquator F → ((upperSimplices n m).filter (F ⊆ ·)).card = 2) := by
  classical
  let W : Finset (GridPt (n + 1)) := (cubeVerts (n + 1) m).filter fun w ↦
    w ∉ F ∧ IsSimplex m (insert w F) ∧ OnBoundary m (insert w F) ∧ InUpper (insert w F)
  have hW_mem : ∀ w, w ∈ W ↔
      w ∉ F ∧ IsSimplex m (insert w F) ∧ OnBoundary m (insert w F) ∧ InUpper (insert w F) := by
    intro w; simp only [W, mem_filter, mem_cubeVerts, and_iff_right_iff_imp]
    exact fun h ↦ h.2.1.2.1 w (mem_insert_self w F)
  have hW_card : ((upperSimplices n m).filter (F ⊆ ·)).card = W.card := by
    have himg : (upperSimplices n m).filter (F ⊆ ·) = W.image (fun w ↦ insert w F) := by
      ext σ; simp only [mem_filter, mem_upperSimplices, mem_image, hW_mem]; constructor
      · rintro ⟨⟨hσ, hBσ, hUσ, hcardσ⟩, hsub⟩
        obtain ⟨w, hwσ, hwF⟩ :=
          Finset.exists_mem_notMem_of_card_lt_card (by omega : F.card < σ.card)
        have heq : insert w F = σ := Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hwσ hsub) (by rw [card_insert_of_notMem hwF, hcard, hcardσ])
        exact ⟨w, ⟨hwF, heq.symm ▸ hσ, heq.symm ▸ hBσ, heq.symm ▸ hUσ⟩, heq⟩
      · rintro ⟨w, ⟨hwF, hσ, hBσ, hUσ⟩, rfl⟩
        exact ⟨⟨hσ, hBσ, hUσ, by rw [card_insert_of_notMem hwF, hcard]⟩, subset_insert w F⟩
    rw [himg, Finset.card_image_of_injOn]
    intro w₁ hw₁ w₂ hw₂ heq
    have hmem : w₁ ∈ insert w₂ F := by
      have : insert w₁ F = insert w₂ F := heq; rw [← this]; exact mem_insert_self w₁ F
    exact (mem_insert.mp hmem).resolve_right ((hW_mem w₁).mp hw₁).1
  suffices hgoal : (OnEquator F → W.card = 1) ∧ (¬ OnEquator F → W.card = 2) by
    rw [hW_card]; exact hgoal
  obtain ⟨u, _, hu_img, hstrict, hmono⟩ := exists_sortedVerts hF hcard
  have hu_mem : ∀ r, u r ∈ F := fun r ↦ hu_img ▸ mem_image_of_mem u (mem_univ r)
  let r0 : Fin n := ⟨0, hn⟩; let rL : Fin n := ⟨n - 1, by omega⟩
  have hr0_val : (r0.1 : ℤ) = 0 := rfl
  have hrL_val : (rL.1 : ℤ) = (n : ℤ) - 1 := by simp [rL]; omega
  have hr0_le : ∀ r : Fin n, r0 ≤ r := fun _ ↦ Nat.zero_le _
  have hle_rL : ∀ r : Fin n, r ≤ rL := fun r ↦ by change r.1 ≤ n - 1; omega
  have humin : ∀ v ∈ F, ∀ i, |u r0 i| ≤ |v i| := fun v hv ↦ by
    rw [← hu_img] at hv; rcases mem_image.mp hv with ⟨r, _, rfl⟩; exact hmono r0 r (hr0_le r)
  have humax : ∀ v ∈ F, ∀ i, |v i| ≤ |u rL i| := fun v hv ↦ by
    rw [← hu_img] at hv; rcases mem_image.mp hv with ⟨r, _, rfl⟩; exact hmono r rL (hle_rL r)
  let A := Finset.univ.filter fun i : Fin (n + 1) ↦ |u r0 i| < |u rL i|
  have hdiff : absSum (u rL) - absSum (u r0) = (A.card : ℤ) :=
    absSum_diff_eq_card_inc hF (hu_mem r0) (hu_mem rL) (hmono r0 rL (hr0_le rL))
  have hspan_ge : (n - 1 : ℤ) ≤ absSum (u rL) - absSum (u r0) := by
    have := absSum_step_ge hstrict r0 rL (hr0_le rL); omega
  obtain ⟨jB, hjB⟩ := (onBoundary_iff_exists_abs hF hm).mp hB
  have hjB_not : jB ∉ A := by
    simp only [A, mem_filter, mem_univ, true_and, not_lt, hjB _ (hu_mem r0), hjB _ (hu_mem rL),
      le_rfl]
  have hA_sub : A ⊆ Finset.univ.erase jB := fun i hi ↦
    mem_erase.mpr ⟨fun h ↦ hjB_not (h ▸ hi), mem_univ i⟩
  have hA_le : A.card ≤ n := by
    have h1 := Finset.card_le_card hA_sub
    rw [Finset.card_erase_of_mem (mem_univ jB), Finset.card_fin] at h1; omega
  have hW_span : ∀ w ∈ W, ∃ s : Fin (n + 1) → GridPt (n + 1),
      Finset.univ.image s = insert w F ∧
      (∀ r : Fin (n + 1), absSum (s r) = absSum (s 0) + (r.1 : ℤ)) ∧
      absSum (s 0) ≤ absSum (u r0) ∧ absSum (u rL) ≤ absSum (s (Fin.last n)) ∧
      absSum (s 0) ≤ absSum w ∧ absSum w ≤ absSum (s (Fin.last n)) := by
    intro w hw; rcases (hW_mem w).mp hw with ⟨hwF, hσ, hBσ, _⟩
    have hcs : (insert w F).card = n + 1 := by rw [card_insert_of_notMem hwF, hcard]
    obtain ⟨s, hs1, hs2, _, _⟩ := nSimplex_props hσ hBσ hcs hm
    have hbd : ∀ v ∈ insert w F, absSum (s 0) ≤ absSum v ∧ absSum v ≤ absSum (s (Fin.last n)) :=
      fun v hv ↦ by
        obtain ⟨r, _, hr⟩ := mem_image.mp (hs1.symm ▸ hv)
        rw [← hr, hs2 r, hs2 (Fin.last n)]; simp; omega
    exact ⟨s, hs1, hs2, (hbd _ (mem_insert_of_mem (hu_mem r0))).1,
      (hbd _ (mem_insert_of_mem (hu_mem rL))).2, hbd w (mem_insert_self w F)⟩
  by_cases hcase : absSum (u rL) - absSum (u r0) = (n : ℤ)
  · have hA_eq : A = Finset.univ.erase jB := Finset.eq_of_subset_of_card_le hA_sub
      (by rw [Finset.card_erase_of_mem (mem_univ jB), Finset.card_fin]; omega)
    have hnotEq : ¬ OnEquator F := fun hEq ↦ by
      have h0 := hEq (u rL) (hu_mem rL)
      by_cases hj : Fin.last n = jB
      · have := hjB (u rL) (hu_mem rL); rw [← hj, h0] at this; simp at this; omega
      · have hmA : Fin.last n ∈ A := by rw [hA_eq]; exact mem_erase.mpr ⟨hj, mem_univ _⟩
        simp only [A, mem_filter, mem_univ, true_and, h0, abs_zero] at hmA
        linarith [abs_nonneg (u r0 (Fin.last n))]
    refine ⟨fun h ↦ absurd h hnotEq, fun _ ↦ ?_⟩
    have hex_gap : ∃ g : Fin n, ∃ hg : g.1 + 1 < n,
        absSum (u ⟨g.1 + 1, hg⟩) = absSum (u g) + 2 := by
      by_contra hno; push Not at hno
      have hstep1 : ∀ k (hk : k < n), absSum (u ⟨k, hk⟩) ≤ absSum (u r0) + (k : ℤ) := by
        intro k; induction k with
        | zero => intro hk; have : (⟨0, hk⟩ : Fin n) = r0 := rfl; rw [this]; omega
        | succ k ih =>
          intro hk; let rk : Fin n := ⟨k, by omega⟩
          have h1 : absSum (u rk) ≤ absSum (u r0) + (k : ℤ) := ih (by omega)
          have hlt := hstrict (show rk < ⟨k + 1, hk⟩ by change k < k + 1; omega)
          have hne2 : absSum (u ⟨k + 1, hk⟩) ≠ absSum (u rk) + 2 := hno rk hk
          have ha := absSum_step_ge hstrict r0 rk (hr0_le rk)
          have hb := absSum_step_ge hstrict ⟨k + 1, hk⟩ rL (hle_rL _)
          have hrk : (rk.1 : ℤ) = (k : ℤ) := rfl
          have hk1 : ((⟨k + 1, hk⟩ : Fin n).1 : ℤ) = (k : ℤ) + 1 := by simp
          omega
      have hL : absSum (u rL) ≤ absSum (u r0) + ((n - 1 : ℕ) : ℤ) := hstep1 (n - 1) (by omega)
      omega
    rcases hex_gap with ⟨g, hg, hgap⟩
    let g1 : Fin n := ⟨g.1 + 1, hg⟩
    change absSum (u g1) = absSum (u g) + 2 at hgap
    have hg1_val : (g1.1 : ℤ) = (g.1 : ℤ) + 1 := by simp [g1]
    have hlow : ∀ r : Fin n, r ≤ g → absSum (u r) = absSum (u r0) + (r.1 : ℤ) := fun r hr ↦ by
      have h1 := absSum_step_ge hstrict r0 r (hr0_le r)
      have h2 := absSum_step_ge hstrict r g hr
      have h3 := absSum_step_ge hstrict g1 rL (hle_rL g1); omega
    have hhigh : ∀ r : Fin n, g1 ≤ r → absSum (u r) = absSum (u r0) + (r.1 : ℤ) + 1 :=
      fun r hr ↦ by
        have h1 := absSum_step_ge hstrict r0 g (hr0_le g)
        have h2 := absSum_step_ge hstrict g1 r hr
        have h3 := absSum_step_ge hstrict r rL (hle_rL r); omega
    let D := Finset.univ.filter fun i : Fin (n + 1) ↦ |u g i| < |u g1 i|
    have hD_card : D.card = 2 := by
      have hg1 : g ≤ g1 := by change g.1 ≤ g.1 + 1; omega
      have hd : absSum (u g1) - absSum (u g) = (D.card : ℤ) :=
        absSum_diff_eq_card_inc hF (hu_mem g) (hu_mem g1) (hmono g g1 hg1)
      omega
    obtain ⟨a, b, hab, hD_eq⟩ := Finset.card_eq_two.mp hD_card
    have haD : a ∈ D := hD_eq ▸ mem_insert_self a {b}
    have hbD : b ∈ D := hD_eq ▸ mem_insert_of_mem (mem_singleton_self b)
    have hD_step : ∀ i ∈ D, |u g1 i| = |u g i| + 1 := fun i hi ↦ by
      have hlt : |u g i| < |u g1 i| := (mem_filter.mp hi).2
      have h1 := abs_sub_abs_le_abs_sub (u g1 i) (u g i)
      have h2 := hF.2.2.2.2 (u g1) (hu_mem g1) (u g) (hu_mem g) i; omega
    have hD_eq_out : ∀ i, i ∉ D → u g1 i = u g i := fun i hi ↦ by
      simp only [D, mem_filter, mem_univ, true_and, not_lt] at hi
      exact eq_of_abs_eq_of_mul_nonneg
        (le_antisymm hi (hmono g g1 (by change g.1 ≤ g.1 + 1; omega) i))
        (hF.2.2.1 (u g1) (hu_mem g1) (u g) (hu_mem g) i)
    let w₁ : GridPt (n + 1) := Function.update (u g) a (u g1 a)
    let w₂ : GridPt (n + 1) := Function.update (u g) b (u g1 b)
    have hw_ne : w₁ ≠ w₂ := fun heq ↦ by
      have h1 : w₁ a = w₂ a := congrFun heq a
      simp only [w₁, w₂, Function.update_self, Function.update_of_ne hab] at h1
      have := hD_step a haD; rw [h1] at this; omega
    have hmk : ∀ c ∈ D, Function.update (u g) c (u g1 c) ∈ W := fun c hc ↦ by
      have hpt : ∀ (P : ℤ → Prop) (i : Fin (n + 1)),
          P (u g i) → P (u g1 i) → P (Function.update (u g) c (u g1 c) i) := fun P i h1 h2 ↦ by
        by_cases h : i = c
        · subst h; rw [Function.update_self]; exact h2
        · rw [Function.update_of_ne h]; exact h1
      have hw_sum : absSum (Function.update (u g) c (u g1 c)) = absSum (u g) + 1 := by
        have h1 : absSum (Function.update (u g) c (u g1 c)) - absSum (u g) =
            |u g1 c| - |u g c| := by
          unfold absSum; rw [← Finset.sum_sub_distrib, Finset.sum_eq_single c]
          · simp
          · intro i _ hic; simp [hic]
          · intro h; exact absurd (mem_univ c) h
        have := hD_step c hc; omega
      have hw_notF : Function.update (u g) c (u g1 c) ∉ F := fun hwF ↦ by
        rw [← hu_img] at hwF; rcases mem_image.mp hwF with ⟨r, _, hr⟩
        have hsr : absSum (u r) = absSum (u g) + 1 := by rw [hr, hw_sum]
        by_cases hrg : r ≤ g
        · have := hlow r hrg; have := hlow g le_rfl; have : r.1 ≤ g.1 := hrg; omega
        · have hg1r : g1 ≤ r := by change g.1 + 1 ≤ r.1; omega
          have := hhigh r hg1r; have := hlow g le_rfl; have : g.1 + 1 ≤ r.1 := hg1r; omega
      rw [hW_mem]
      refine ⟨hw_notF, isSimplex_insert hF
        (fun i ↦ hpt (|·| ≤ (m : ℤ)) i (hF.2.1 _ (hu_mem g) i) (hF.2.1 _ (hu_mem g1) i))
        (fun v hv i ↦ hpt (0 ≤ · * v i) i
          (hF.2.2.1 _ (hu_mem g) v hv i) (hF.2.2.1 _ (hu_mem g1) v hv i))
        (fun v hv ↦ by
          rw [← hu_img] at hv; rcases mem_image.mp hv with ⟨r, _, rfl⟩
          by_cases hrg : r ≤ g
          · exact Or.inl fun i ↦ hpt (|u r i| ≤ |·|) i (hmono r g hrg i)
              (hmono r g1 (le_trans hrg (by change g.1 ≤ g.1 + 1; omega)) i)
          · have hg1r : g1 ≤ r := by change g.1 + 1 ≤ r.1; omega
            exact Or.inr fun i ↦ hpt (|·| ≤ |u r i|) i
              (hmono g r (le_trans (by change g.1 ≤ g.1 + 1; omega) hg1r) i) (hmono g1 r hg1r i))
        (fun v hv i ↦ hpt (|· - v i| ≤ 1) i
          (hF.2.2.2.2 _ (hu_mem g) v hv i) (hF.2.2.2.2 _ (hu_mem g1) v hv i)), ?_, ?_⟩
      · rcases hB with ⟨j, jb, hjb⟩; refine ⟨j, jb, fun v hv ↦ ?_⟩
        rcases mem_insert.mp hv with rfl | hv'
        · exact hpt (· = if jb then (m : ℤ) else -(m : ℤ)) j
            (hjb _ (hu_mem g)) (hjb _ (hu_mem g1))
        · exact hjb v hv'
      · intro v hv; rcases mem_insert.mp hv with rfl | hv'
        · exact hpt (0 ≤ ·) (Fin.last n) (hU _ (hu_mem g)) (hU _ (hu_mem g1))
        · exact hU v hv'
    have hW_eq : W = {w₁, w₂} := by
      ext w; rw [mem_insert, mem_singleton]; constructor
      · intro hw
        obtain ⟨s, hs_img, hs_sum, hs0_le, hlast_ge, _, _⟩ := hW_span w hw
        have hw_ins : w ∈ insert w F := mem_insert_self w F
        have hσ := ((hW_mem w).mp hw).2.1
        have hs0_eq : absSum (s 0) = absSum (u r0) := by
          have := hs_sum (Fin.last n); simp at this; omega
        obtain ⟨rw_, _, hrw⟩ := mem_image.mp (hs_img.symm ▸ hw_ins)
        have hrw_val : rw_.1 = g.1 + 1 := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · let r' : Fin n := ⟨rw_.1, by omega⟩
            have h1 : absSum (u r') = absSum w := by
              rw [hlow r' (by change rw_.1 ≤ g.1; omega), ← hrw, hs_sum rw_, hs0_eq]
            exact ((hW_mem w).mp hw).1
              (absSum_injOn hσ (mem_insert_of_mem (hu_mem r')) hw_ins h1 ▸ hu_mem r')
          · let r' : Fin n := ⟨rw_.1 - 1, by omega⟩
            have h1 : absSum (u r') = absSum w := by
              rw [hhigh r' (by change g.1 + 1 ≤ rw_.1 - 1; omega), ← hrw, hs_sum rw_, hs0_eq]
              simp only [r']; omega
            exact ((hW_mem w).mp hw).1
              (absSum_injOn hσ (mem_insert_of_mem (hu_mem r')) hw_ins h1 ▸ hu_mem r')
        have hw_sum : absSum w = absSum (u g) + 1 := by
          rw [← hrw, hs_sum rw_, hs0_eq, hrw_val, hlow g le_rfl]; omega
        have hug_le := (absSum_le_iff hσ (mem_insert_of_mem (hu_mem g)) hw_ins).mp (by omega)
        have hw_le := (absSum_le_iff hσ hw_ins (mem_insert_of_mem (hu_mem g1))).mp (by omega)
        have hw_out : ∀ i, i ∉ D → w i = u g i := fun i hi ↦ by
          have heq := hD_eq_out i hi; have h1 := hug_le i; have h2 := hw_le i; rw [heq] at h2
          exact eq_of_abs_eq_of_mul_nonneg (by omega)
            (hσ.2.2.1 w hw_ins (u g) (mem_insert_of_mem (hu_mem g)) i)
        have hsum_ab : (|w a| - |u g a|) + (|w b| - |u g b|) = 1 := by
          have h1 : absSum w - absSum (u g) = ∑ i ∈ D, (|w i| - |u g i|) := by
            unfold absSum; rw [← Finset.sum_sub_distrib]; symm
            exact Finset.sum_subset (subset_univ D) fun i _ hi ↦ by rw [hw_out i hi, sub_self]
          rw [hD_eq, Finset.sum_pair hab] at h1; omega
        have h_upd : ∀ c d, D = {c, d} → |w c| = |u g1 c| → |w d| = |u g d| →
            w = Function.update (u g) c (u g1 c) := fun c d hcd hc hd ↦ by
          ext i; by_cases hic : i = c
          · rw [hic, Function.update_self]
            exact eq_of_abs_eq_of_mul_nonneg hc
              (hσ.2.2.1 w hw_ins (u g1) (mem_insert_of_mem (hu_mem g1)) c)
          · rw [Function.update_of_ne hic]; by_cases hid : i = d
            · rw [hid]; exact eq_of_abs_eq_of_mul_nonneg hd
                (hσ.2.2.1 w hw_ins (u g) (mem_insert_of_mem (hu_mem g)) d)
            · exact hw_out i (by rw [hcd]; simp [hic, hid])
        have ha1 := hug_le a; have ha2 := hw_le a; have has := hD_step a haD
        have hb1 := hug_le b; have hb2 := hw_le b; have hbs := hD_step b hbD
        by_cases ha0 : |w a| = |u g a|
        · right; exact h_upd b a (by rw [hD_eq, pair_comm]) (by omega) ha0
        · left; exact h_upd a b hD_eq (by omega) (by omega)
      · rintro (rfl | rfl)
        · exact hmk a haD
        · exact hmk b hbD
    rw [hW_eq, Finset.card_pair hw_ne]
  · -- CASE B: span = n - 1, every step in F has jump 1, two constant coords {jB, q}
    have hspan : absSum (u rL) - absSum (u r0) = (n - 1 : ℤ) := by omega
    have hA_card : A.card = n - 1 := by omega
    have hstep_all : ∀ r : Fin n, absSum (u r) = absSum (u r0) + (r.1 : ℤ) := fun r ↦ by
      have h1 := absSum_step_ge hstrict r0 r (hr0_le r)
      have h2 := absSum_step_ge hstrict r rL (hle_rL r); omega
    have hjB_in : jB ∈ Finset.univ \ A := mem_sdiff.mpr ⟨mem_univ jB, hjB_not⟩
    have hrem_card : ((Finset.univ \ A).erase jB).card = 1 := by
      rw [Finset.card_erase_of_mem hjB_in, Finset.card_sdiff_of_subset (subset_univ A),
        Finset.card_fin, hA_card]; omega
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hrem_card
    have hqp : q ≠ jB := (mem_erase.mp (hq_eq ▸ mem_singleton_self q)).1
    have hAc_eq : Finset.univ \ A = {jB, q} := by
      ext i; by_cases hi : i = jB
      · subst hi; simp [hjB_in]
      · simp only [mem_insert, mem_singleton, hi, false_or]
        have : i ∈ (Finset.univ \ A).erase jB ↔ i = q := by rw [hq_eq, mem_singleton]
        simpa [mem_erase, hi] using this
    have hconst : ∀ k ∈ ({jB, q} : Finset (Fin (n + 1))), ∀ v ∈ F, v k = u r0 k :=
      fun k hk v hv ↦ by
        have hk_notA : k ∉ A := (mem_sdiff.mp (hAc_eq.symm ▸ hk)).2
        simp only [A, mem_filter, mem_univ, true_and, not_lt] at hk_notA
        have h1 := humin v hv k; have h2 := humax v hv k
        exact eq_of_abs_eq_of_mul_nonneg (by omega) (hF.2.2.1 v hv (u r0) (hu_mem r0) k)
    have hA_step : ∀ i ∈ A, |u rL i| = |u r0 i| + 1 := fun i hi ↦ by
      have hlt : |u r0 i| < |u rL i| := (mem_filter.mp hi).2
      have h1 := abs_sub_abs_le_abs_sub (u rL i) (u r0 i)
      have h2 := hF.2.2.2.2 (u rL) (hu_mem rL) (u r0) (hu_mem r0) i; omega
    have hEq_iff : OnEquator F ↔ u r0 q = 0 ∧ q = Fin.last n := by
      constructor
      · intro hEq; have h0 := hEq (u rL) (hu_mem rL)
        have hnotjB : Fin.last n ≠ jB := fun h ↦ by
          have := hjB (u rL) (hu_mem rL); rw [← h, h0] at this; simp at this; omega
        have hnotA : Fin.last n ∉ A := fun hA ↦ by
          have := hA_step (Fin.last n) hA; rw [h0, abs_zero] at this
          linarith [abs_nonneg (u r0 (Fin.last n))]
        have hin : Fin.last n ∈ ({jB, q} : Finset (Fin (n + 1))) :=
          hAc_eq ▸ mem_sdiff.mpr ⟨mem_univ _, hnotA⟩
        have hql : q = Fin.last n := (by simpa [hnotjB] using hin : Fin.last n = q).symm
        exact ⟨by rw [← hconst q (by simp) (u rL) (hu_mem rL), hql, h0], hql⟩
      · rintro ⟨hq0, hql⟩ v hv; rw [← hql, hconst q (by simp) v hv, hq0]
    have hW_class : ∀ w ∈ W,
        (∃ k ∈ ({jB, q} : Finset (Fin (n + 1))),
          u r0 k ≠ 0 ∧ w = Function.update (u r0) k (u r0 k - sg (u r0 k))) ∨
        (|u r0 q| < (m : ℤ) ∧
          ∃ val : ℤ, |val| = |u r0 q| + 1 ∧ 0 ≤ val * u r0 q ∧
            w = Function.update (u rL) q val) := by
      intro w hw
      obtain ⟨s, _, hs_sum, hmin_le, hmax_ge, hwm1, hwm2⟩ := hW_span w hw
      have hw_ins : w ∈ insert w F := mem_insert_self w F
      have hσ := ((hW_mem w).mp hw).2.1; have hwF := ((hW_mem w).mp hw).1
      have hw_out : absSum w < absSum (u r0) ∨ absSum (u rL) < absSum w := by
        by_contra h; push Not at h
        let r : Fin n := ⟨(absSum w - absSum (u r0)).toNat, by omega⟩
        have h1 : absSum (u r) = absSum w := by rw [hstep_all r]; simp only [r]; omega
        exact hwF (absSum_injOn hσ (mem_insert_of_mem (hu_mem r)) hw_ins h1 ▸ hu_mem r)
      have hsL := hs_sum (Fin.last n); simp only [Fin.val_last] at hsL
      rcases hw_out with hw_lt | hw_gt
      · left
        have hw_le := (absSum_le_iff hσ hw_ins (mem_insert_of_mem (hu_mem r0))).mp (by omega)
        have hc1 : (Finset.univ.filter fun i ↦ |w i| < |u r0 i|).card = 1 := by
          have := absSum_diff_eq_card_inc hσ hw_ins (mem_insert_of_mem (hu_mem r0)) hw_le; omega
        obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hc1
        have hk_lt : |w k| < |u r0 k| :=
          (mem_filter.mp (hk_eq ▸ mem_singleton_self k : k ∈ Finset.univ.filter _)).2
        have hk_notA : k ∉ A := fun hkA ↦ by
          have h1 := hA_step k hkA; have h2 := abs_sub_abs_le_abs_sub (u rL k) (w k)
          have h3 := hσ.2.2.2.2 (u rL) (mem_insert_of_mem (hu_mem rL)) w hw_ins k; omega
        have hk_nz : u r0 k ≠ 0 := fun h0 ↦ by
          rw [h0, abs_zero] at hk_lt; linarith [abs_nonneg (w k)]
        have hk_abs : |w k| = |u r0 k| - 1 := by
          have h1 := abs_sub_abs_le_abs_sub (u r0 k) (w k)
          have h2 := hσ.2.2.2.2 (u r0) (mem_insert_of_mem (hu_mem r0)) w hw_ins k; omega
        refine ⟨k, hAc_eq ▸ mem_sdiff.mpr ⟨mem_univ k, hk_notA⟩, hk_nz, ?_⟩
        ext i; by_cases hi : i = k
        · rw [hi, Function.update_self]
          exact eq_sub_sg_of hk_nz
            (hσ.2.2.1 w hw_ins (u r0) (mem_insert_of_mem (hu_mem r0)) k) hk_abs
        · rw [Function.update_of_ne hi]
          have hnot : i ∉ Finset.univ.filter fun j ↦ |w j| < |u r0 j| := by rw [hk_eq]; simp [hi]
          simp only [mem_filter, mem_univ, true_and, not_lt] at hnot
          exact eq_of_abs_eq_of_mul_nonneg (le_antisymm (hw_le i) hnot)
            (hσ.2.2.1 w hw_ins (u r0) (mem_insert_of_mem (hu_mem r0)) i)
      · right
        have hw_ge := (absSum_le_iff hσ (mem_insert_of_mem (hu_mem rL)) hw_ins).mp (by omega)
        have hc1 : (Finset.univ.filter fun i ↦ |u rL i| < |w i|).card = 1 := by
          have := absSum_diff_eq_card_inc hσ (mem_insert_of_mem (hu_mem rL)) hw_ins hw_ge; omega
        obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hc1
        have hk_lt : |u rL k| < |w k| :=
          (mem_filter.mp (hk_eq ▸ mem_singleton_self k : k ∈ Finset.univ.filter _)).2
        have hk_notA : k ∉ A := fun hkA ↦ by
          have h1 := hA_step k hkA; have h2 := abs_sub_abs_le_abs_sub (w k) (u r0 k)
          have h3 := hσ.2.2.2.2 w hw_ins (u r0) (mem_insert_of_mem (hu_mem r0)) k; omega
        have hk_in : k ∈ ({jB, q} : Finset (Fin (n + 1))) :=
          hAc_eq ▸ mem_sdiff.mpr ⟨mem_univ k, hk_notA⟩
        have hk_bd : |w k| ≤ (m : ℤ) := hσ.2.1 w hw_ins k
        have hk_ne_jB : k ≠ jB := fun h ↦ by subst h; have := hjB (u rL) (hu_mem rL); omega
        have hk_eq_q : k = q := (mem_insert.mp hk_in).resolve_left hk_ne_jB |> mem_singleton.mp
        rw [hk_eq_q] at hk_lt hk_bd hk_eq
        have huq : u rL q = u r0 q := hconst q (by simp) (u rL) (hu_mem rL)
        have hq_abs : |w q| = |u r0 q| + 1 := by
          have h1 := abs_sub_abs_le_abs_sub (w q) (u rL q)
          have h2 := hσ.2.2.2.2 w hw_ins (u rL) (mem_insert_of_mem (hu_mem rL)) q
          rw [huq] at hk_lt h1 h2; omega
        refine ⟨by rw [← huq]; omega, w q, hq_abs,
          hσ.2.2.1 w hw_ins (u r0) (mem_insert_of_mem (hu_mem r0)) q, ?_⟩
        ext i; by_cases hi : i = q
        · rw [hi, Function.update_self]
        · rw [Function.update_of_ne hi]
          have hnot : i ∉ Finset.univ.filter fun j ↦ |u rL j| < |w j| := by rw [hk_eq]; simp [hi]
          simp only [mem_filter, mem_univ, true_and, not_lt] at hnot
          exact eq_of_abs_eq_of_mul_nonneg (le_antisymm hnot (hw_ge i))
            (hσ.2.2.1 w hw_ins (u rL) (mem_insert_of_mem (hu_mem rL)) i)
    have hmk_down : ∀ k ∈ ({jB, q} : Finset (Fin (n + 1))), u r0 k ≠ 0 →
        (∃ j' : Fin (n + 1), j' ≠ k ∧ ∀ v ∈ F, |v j'| = (m : ℤ)) →
        Function.update (u r0) k (u r0 k - sg (u r0 k)) ∈ W := by
      intro k hk hknz ⟨j', hj'k, hj'm⟩
      let val := u r0 k - sg (u r0 k); let w := Function.update (u r0) k val
      have hval_abs : |val| = |u r0 k| - 1 := abs_sub_sg hknz
      have hpt : ∀ (P : Fin (n + 1) → ℤ → Prop) (i : Fin (n + 1)),
          P k val → (i ≠ k → P i (u r0 i)) → P i (w i) := fun P i h1 h2 ↦ by
        by_cases h : i = k
        · rw [h]; simpa [w] using h1
        · simpa [w, h] using h2 h
      have hw_simp : IsSimplex m (insert w F) := isSimplex_insert hF
        (fun i ↦ hpt (fun _ x ↦ |x| ≤ (m : ℤ)) i
          (by have := hF.2.1 (u r0) (hu_mem r0) k; omega) (fun _ ↦ hF.2.1 (u r0) (hu_mem r0) i))
        (fun v hv i ↦ hpt (fun l x ↦ 0 ≤ x * v l) i
          (by rw [hconst k hk v hv]; exact mul_sub_sg_nonneg hknz (mul_self_nonneg _))
          (fun _ ↦ hF.2.2.1 (u r0) (hu_mem r0) v hv i))
        (fun v hv ↦ Or.inr fun i ↦ hpt (fun l x ↦ |x| ≤ |v l|) i
          (by have := humin v hv k; omega) (fun _ ↦ humin v hv i))
        (fun v hv i ↦ hpt (fun l x ↦ |x - v l| ≤ 1) i
          (by rw [hconst k hk v hv, show val - u r0 k = -sg (u r0 k) by ring, abs_neg]
              unfold sg; split_ifs <;> simp)
          (fun _ ↦ hF.2.2.2.2 (u r0) (hu_mem r0) v hv i))
      refine (hW_mem w).mpr ⟨fun hwF ↦ by
          have := humin w hwF k; simp only [w, Function.update_self, hval_abs] at this; omega,
        hw_simp, (onBoundary_iff_exists_abs hw_simp hm).mpr ⟨j', fun v hv ↦ by
          rcases mem_insert.mp hv with rfl | hv'
          · simp only [w, Function.update_of_ne hj'k]; exact hj'm (u r0) (hu_mem r0)
          · exact hj'm v hv'⟩,
        fun v hv ↦ by
          rcases mem_insert.mp hv with rfl | hv'
          · by_cases h : Fin.last n = k
            · rw [h]; simp only [w, Function.update_self, val, sg]
              have h0 := hU (u r0) (hu_mem r0); rw [h] at h0; simp only [h0, ↓reduceIte]; omega
            · simp only [w, Function.update_of_ne h]; exact hU (u r0) (hu_mem r0)
          · exact hU v hv'⟩
    have hmk_up : ∀ val : ℤ, |u r0 q| < (m : ℤ) → |val| = |u r0 q| + 1 →
        0 ≤ val * u r0 q → (q = Fin.last n → 0 ≤ val) →
        Function.update (u rL) q val ∈ W := by
      intro val hqm hval_abs hval_mul hval_up
      let w := Function.update (u rL) q val
      have huq : u rL q = u r0 q := hconst q (by simp) (u rL) (hu_mem rL)
      have hpt : ∀ (P : Fin (n + 1) → ℤ → Prop) (i : Fin (n + 1)),
          P q val → (i ≠ q → P i (u rL i)) → P i (w i) := fun P i h1 h2 ↦ by
        by_cases h : i = q
        · rw [h]; simpa [w] using h1
        · simpa [w, h] using h2 h
      have hw_simp : IsSimplex m (insert w F) := isSimplex_insert hF
        (fun i ↦ hpt (fun _ x ↦ |x| ≤ (m : ℤ)) i (by omega) (fun _ ↦ hF.2.1 (u rL) (hu_mem rL) i))
        (fun v hv i ↦ hpt (fun l x ↦ 0 ≤ x * v l) i
          (by rw [hconst q (by simp) v hv]; exact hval_mul)
          (fun _ ↦ hF.2.2.1 (u rL) (hu_mem rL) v hv i))
        (fun v hv ↦ Or.inl fun i ↦ hpt (fun l x ↦ |v l| ≤ |x|) i
          (by rw [hconst q (by simp) v hv]; omega) (fun _ ↦ humax v hv i))
        (fun v hv i ↦ hpt (fun l x ↦ |x - v l| ≤ 1) i
          (by rw [hconst q (by simp) v hv]
              exact abs_sub_le_one_of_same_sign hval_mul (by omega) (by omega))
          (fun _ ↦ hF.2.2.2.2 (u rL) (hu_mem rL) v hv i))
      refine (hW_mem w).mpr ⟨fun hwF ↦ by
          have := humax w hwF q; simp only [w, Function.update_self, hval_abs, huq] at this; omega,
        hw_simp, (onBoundary_iff_exists_abs hw_simp hm).mpr ⟨jB, fun v hv ↦ by
          rcases mem_insert.mp hv with rfl | hv'
          · simp only [w, Function.update_of_ne (Ne.symm hqp)]; exact hjB (u rL) (hu_mem rL)
          · exact hjB v hv'⟩,
        fun v hv ↦ by
          rcases mem_insert.mp hv with rfl | hv'
          · by_cases h : Fin.last n = q
            · rw [h]; simp only [w, Function.update_self]; exact hval_up h.symm
            · simp only [w, Function.update_of_ne h]; exact hU (u rL) (hu_mem rL)
          · exact hU v hv'⟩
    have hq_le_m : |u r0 q| ≤ (m : ℤ) := hF.2.1 (u r0) (hu_mem r0) q
    have hjB_nz : u r0 jB ≠ 0 := fun h0 ↦ by
      have := hjB (u r0) (hu_mem r0); rw [h0] at this; simp at this; omega
    by_cases hqm : |u r0 q| = (m : ℤ)
    · have hq_nz : u r0 q ≠ 0 := fun h0 ↦ by rw [h0] at hqm; simp at hqm; omega
      refine ⟨fun h ↦ absurd (hEq_iff.mp h).1 hq_nz, fun _ ↦ ?_⟩
      let w₁ := Function.update (u r0) jB (u r0 jB - sg (u r0 jB))
      let w₂ := Function.update (u r0) q (u r0 q - sg (u r0 q))
      have hw_ne : w₁ ≠ w₂ := fun heq ↦ by
        have h1 : w₁ jB = w₂ jB := congrFun heq jB
        simp only [w₁, w₂, Function.update_self, Function.update_of_ne (Ne.symm hqp)] at h1
        unfold sg at h1; split_ifs at h1 <;> omega
      have hW_eq : W = {w₁, w₂} := by
        ext w; rw [mem_insert, mem_singleton]; constructor
        · intro hw; rcases hW_class w hw with ⟨k, hk, _, rfl⟩ | ⟨hlt, _⟩
          · rcases mem_insert.mp hk with rfl | hk'
            · left; rfl
            · right; rw [mem_singleton.mp hk']
          · omega
        · rintro (rfl | rfl)
          · exact hmk_down jB (by simp) hjB_nz
              ⟨q, hqp, fun v hv ↦ by rw [hconst q (by simp) v hv, hqm]⟩
          · exact hmk_down q (by simp) hq_nz ⟨jB, Ne.symm hqp, hjB⟩
      rw [hW_eq, Finset.card_pair hw_ne]
    · have hq_lt_m : |u r0 q| < (m : ℤ) := lt_of_le_of_ne hq_le_m hqm
      have hno_jB_down : Function.update (u r0) jB (u r0 jB - sg (u r0 jB)) ∉ W := fun hw ↦ by
        rcases (hW_mem _).mp hw with ⟨_, hσ, hBσ, _⟩
        obtain ⟨j', hj'⟩ := (onBoundary_iff_exists_abs hσ hm).mp hBσ
        have hj'F : ∀ v ∈ F, |v j'| = (m : ℤ) := fun v hv ↦ hj' v (mem_insert_of_mem hv)
        by_cases hj'1 : j' = jB
        · subst hj'1; have := hj' _ (mem_insert_self _ _)
          simp only [Function.update_self, abs_sub_sg hjB_nz, hjB (u r0) (hu_mem r0)] at this
          omega
        · by_cases hj'2 : j' = q
          · subst hj'2; have := hj'F (u r0) (hu_mem r0); omega
          · have hj'A : j' ∈ A := by
              by_contra hnotA
              have : j' ∈ ({jB, q} : Finset (Fin (n + 1))) :=
                hAc_eq ▸ mem_sdiff.mpr ⟨mem_univ _, hnotA⟩
              simp [hj'1, hj'2] at this
            have := hA_step j' hj'A
            rw [hj'F (u r0) (hu_mem r0), hj'F (u rL) (hu_mem rL)] at this; omega
      by_cases hq0 : u r0 q = 0
      · have hq0_class : ∀ w ∈ W, ∃ val : ℤ, |val| = 1 ∧ w = Function.update (u rL) q val := by
          intro w hw; rcases hW_class w hw with ⟨k, hk, hknz, rfl⟩ | ⟨_, val, hval_abs, _, rfl⟩
          · rcases mem_insert.mp hk with rfl | hk'
            · exact absurd hw hno_jB_down
            · rw [mem_singleton.mp hk'] at hknz; exact absurd hq0 hknz
          · rw [hq0, abs_zero, zero_add] at hval_abs; exact ⟨val, hval_abs, rfl⟩
        by_cases hqlast : q = Fin.last n
        · refine ⟨fun _ ↦ ?_, fun h ↦ absurd (hEq_iff.mpr ⟨hq0, hqlast⟩) h⟩
          have hW_eq : W = {Function.update (u rL) q 1} := by
            ext w; rw [mem_singleton]; constructor
            · intro hw; rcases hq0_class w hw with ⟨val, hval_abs, rfl⟩
              have hup : 0 ≤ val := by
                have := ((hW_mem _).mp hw).2.2.2 _ (mem_insert_self _ _)
                rw [← hqlast] at this; simpa using this
              have : val = 1 := by rw [abs_of_nonneg hup] at hval_abs; exact hval_abs
              subst this; rfl
            · rintro rfl
              exact hmk_up 1 hq_lt_m (by simp [hq0]) (by simp [hq0]) (fun _ ↦ by omega)
          rw [hW_eq, Finset.card_singleton]
        · refine ⟨fun h ↦ absurd (hEq_iff.mp h).2 hqlast, fun _ ↦ ?_⟩
          let wp := Function.update (u rL) q 1; let wm := Function.update (u rL) q (-1)
          have hw_ne : wp ≠ wm := fun heq ↦ by have := congrFun heq q; simp [wp, wm] at this
          have hW_eq : W = {wp, wm} := by
            ext w; rw [mem_insert, mem_singleton]; constructor
            · intro hw; rcases hq0_class w hw with ⟨val, hval_abs, rfl⟩
              rcases abs_eq (by omega : (0 : ℤ) ≤ 1) |>.mp hval_abs with rfl | rfl <;>
                [left; right] <;> rfl
            · rintro (rfl | rfl)
              · exact hmk_up 1 hq_lt_m (by simp [hq0]) (by simp [hq0]) (fun h ↦ absurd h hqlast)
              · exact hmk_up (-1) hq_lt_m (by simp [hq0]) (by simp [hq0]) (fun h ↦ absurd h hqlast)
          rw [hW_eq, Finset.card_pair hw_ne]
      · refine ⟨fun h ↦ absurd (hEq_iff.mp h).1 hq0, fun _ ↦ ?_⟩
        let w₁ := Function.update (u r0) q (u r0 q - sg (u r0 q))
        let w₂ := Function.update (u rL) q (u r0 q + sg (u r0 q))
        have hw_ne : w₁ ≠ w₂ := fun heq ↦ by
          have h1 : w₁ q = w₂ q := congrFun heq q
          simp only [w₁, w₂, Function.update_self] at h1; unfold sg at h1; split_ifs at h1 <;> omega
        have hW_eq : W = {w₁, w₂} := by
          ext w; rw [mem_insert, mem_singleton]; constructor
          · intro hw
            rcases hW_class w hw with ⟨k, hk, _, rfl⟩ | ⟨_, val, hval_abs, hval_mul, rfl⟩
            · rcases mem_insert.mp hk with rfl | hk'
              · exact absurd hw hno_jB_down
              · left; rw [mem_singleton.mp hk']
            · right; rw [eq_add_sg_of hq0 hval_mul hval_abs]
          · rintro (rfl | rfl)
            · exact hmk_down q (by simp) hq0 ⟨jB, Ne.symm hqp, hjB⟩
            · exact hmk_up (u r0 q + sg (u r0 q)) hq_lt_m abs_add_sg
                (mul_add_sg_nonneg hq0 (mul_self_nonneg _)) (fun hql ↦ by
                  have h0 := hU (u r0) (hu_mem r0)
                  rw [← hql] at h0; unfold sg; simp only [h0, ↓reduceIte]; omega)
        rw [hW_eq, Finset.card_pair hw_ne]

/-! #### Rank-Based Alternating Simplices and Face Parity -/

private def altSign (b : Bool) (i : ℕ) : Bool := if i % 2 = 0 then b else !b

private def IsAlt {α : Type*} (b : Bool) (lab : α → ℤ) (S : Finset α) : Prop :=
  Set.InjOn (fun x ↦ |lab x|) (S : Set α) ∧
  ∀ x ∈ S,
    if altSign b (S.filter fun y ↦ |lab y| < |lab x|).card then 0 < lab x else lab x < 0

private lemma isAlt_congr {α : Type*} {b : Bool} {lab₁ lab₂ : α → ℤ} {S : Finset α}
    (h : ∀ x ∈ S, lab₁ x = lab₂ x) : IsAlt b lab₁ S ↔ IsAlt b lab₂ S := by
  have hflt : ∀ x ∈ S, (S.filter fun y ↦ |lab₁ y| < |lab₁ x|) =
      (S.filter fun y ↦ |lab₂ y| < |lab₂ x|) := fun x hx ↦
    Finset.filter_congr fun y hy ↦ by rw [h y hy, h x hx]
  constructor <;> rintro ⟨hi, hs⟩ <;> refine ⟨fun x hx y hy heq ↦ hi hx hy ?_, fun x hx ↦ ?_⟩
  · dsimp only at heq ⊢; rw [h x hx, h y hy]; exact heq
  · have := hs x hx; rwa [hflt x hx, h x hx] at this
  · dsimp only at heq ⊢; rw [← h x hx, ← h y hy]; exact heq
  · have := hs x hx; rwa [← hflt x hx, ← h x hx] at this

private lemma isAlt_disjoint {α : Type*} {lab : α → ℤ} {S : Finset α} (hS : S.Nonempty) :
    ¬ (IsAlt true lab S ∧ IsAlt false lab S) := by
  rintro ⟨⟨_, ht⟩, ⟨_, hf⟩⟩
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image S (fun y ↦ |lab y|) hS
  have hemp : (S.filter fun y ↦ |lab y| < |lab x|) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun y hy ↦ not_lt.mpr (hmin y hy)
  have h1 := ht x hx; have h2 := hf x hx
  simp only [hemp, card_empty, altSign, Nat.zero_mod, ↓reduceIte, Bool.false_eq_true] at h1 h2
  omega

private lemma isAlt_neg_lab {α : Type*} {b : Bool} {lab : α → ℤ} {S : Finset α} :
    IsAlt b (fun x ↦ -lab x) S ↔ IsAlt (!b) lab S := by
  have haux : ∀ b' : Bool, ∀ i : ℕ, altSign (!b') i = !altSign b' i := fun b' i ↦ by
    unfold altSign; cases b' <;> split_ifs <;> rfl
  simp only [IsAlt, abs_neg, haux]
  constructor <;> rintro ⟨hi, hs⟩ <;> refine ⟨hi, fun x hx ↦ ?_⟩ <;>
    (have h := hs x hx
     cases h1 : altSign b (S.filter fun y ↦ |lab y| < |lab x|).card <;> simp_all)

private lemma isAlt_image_of_injOn {α β : Type*} [DecidableEq β] {b : Bool} {lab : β → ℤ}
    {f : α → β} {S : Finset α} (hf : Set.InjOn f (S : Set α)) :
    IsAlt b lab (S.image f) ↔ IsAlt b (lab ∘ f) S := by
  have hcard_f : ∀ x ∈ S, ((S.image f).filter fun y ↦ |lab y| < |lab (f x)|).card =
      (S.filter fun y ↦ |(lab ∘ f) y| < |(lab ∘ f) x|).card := fun x _ ↦ by
    rw [Finset.filter_image, Finset.card_image_of_injOn (hf.mono (Finset.filter_subset _ _))]; rfl
  constructor
  · rintro ⟨hi, hs⟩
    refine ⟨fun x hx y hy heq ↦ hf hx hy (hi (mem_image_of_mem f hx) (mem_image_of_mem f hy) heq),
      fun x hx ↦ by have h := hs (f x) (mem_image_of_mem f hx); rwa [hcard_f x hx] at h⟩
  · rintro ⟨hi, hs⟩
    refine ⟨fun x hx y hy heq ↦ by
        rcases mem_image.mp hx with ⟨x', hx', rfl⟩; rcases mem_image.mp hy with ⟨y', hy', rfl⟩
        rw [hi hx' hy' heq],
      fun x hx ↦ by
        rcases mem_image.mp hx with ⟨x', hx', rfl⟩; simpa [hcard_f x' hx'] using hs x' hx'⟩

private lemma isAlt_of_card_one {α : Type*} {b : Bool} {lab : α → ℤ} {x : α} :
    IsAlt b lab {x} ↔ if b then 0 < lab x else lab x < 0 := by
  simp only [IsAlt, mem_singleton, forall_eq]
  have hemp : (({x} : Finset α).filter fun y ↦ |lab y| < |lab x|) = ∅ := by simp
  simp [hemp, altSign, Set.injOn_singleton]

private noncomputable def negAltFaces {α : Type*} [DecidableEq α] (lab : α → ℤ)
    (S : Finset α) : Finset α := by classical exact S.filter fun v ↦ IsAlt false lab (S.erase v)

private lemma altFace_parity {α : Type*} [DecidableEq α] {S : Finset α} {lab : α → ℤ}
    (hSne : S.Nonempty) (hnz : ∀ x ∈ S, lab x ≠ 0)
    (hnc : ∀ x ∈ S, ∀ y ∈ S, lab x + lab y ≠ 0) :
    ((IsAlt true lab S ∨ IsAlt false lab S) → (negAltFaces lab S).card % 2 = 1) ∧
    (¬ (IsAlt true lab S ∨ IsAlt false lab S) → (negAltFaces lab S).card % 2 = 0) := by
  classical
  have hflip : ∀ i : ℕ, 0 < i → altSign false (i - 1) = !altSign false i := fun i hi ↦ by
    unfold altSign; by_cases h : i % 2 = 0
    · simp [h, show (i - 1) % 2 ≠ 0 by omega]
    · simp [h, show (i - 1) % 2 = 0 by omega]
  have htrue : ∀ i : ℕ, altSign true i = !altSign false i := fun i ↦ by
    unfold altSign; split_ifs <;> rfl
  let R := negAltFaces lab S
  have hR_def : ∀ v, v ∈ R ↔ v ∈ S ∧ IsAlt false lab (S.erase v) := fun v ↦ by
    simp [R, negAltFaces]
  change ((IsAlt true lab S ∨ IsAlt false lab S) → R.card % 2 = 1) ∧
    (¬ (IsAlt true lab S ∨ IsAlt false lab S) → R.card % 2 = 0)
  by_cases hinj : Set.InjOn (fun x ↦ |lab x|) (S : Set α)
  · let rk : α → ℕ := fun x ↦ (S.filter fun y ↦ |lab y| < |lab x|).card
    let good : α → Prop := fun x ↦ if altSign false (rk x) then 0 < lab x else lab x < 0
    let A := S.filter good; let B := S.filter fun x ↦ ¬ good x
    have hngood : ∀ x ∈ S,
        (if !altSign false (rk x) then 0 < lab x else lab x < 0) ↔ ¬ good x := fun x hx ↦ by
      have := hnz x hx; simp only [good]
      cases altSign false (rk x) <;>
        simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> omega
    have hR_iff : ∀ v ∈ S, v ∈ R ↔
        (∀ x ∈ S, |lab x| < |lab v| → x ∈ A) ∧ (∀ x ∈ S, |lab v| < |lab x| → x ∈ B) := by
      intro v hv
      have her_rk : ∀ x ∈ S.erase v,
          ((S.erase v).filter fun y ↦ |lab y| < |lab x|).card =
          if |lab v| < |lab x| then rk x - 1 else rk x := fun x hx ↦ by
        rw [Finset.filter_erase]; split_ifs with hlt
        · exact Finset.card_erase_of_mem (mem_filter.mpr ⟨hv, hlt⟩)
        · exact congrArg Finset.card (Finset.erase_eq_of_notMem fun h ↦ hlt (mem_filter.mp h).2)
      rw [hR_def]; constructor
      · rintro ⟨_, _, hs⟩
        refine ⟨fun x hx hlt ↦ mem_filter.mpr ⟨hx, ?_⟩, fun x hx hlt ↦ mem_filter.mpr ⟨hx, ?_⟩⟩
        · have hx' : x ∈ S.erase v := mem_erase.mpr ⟨fun h ↦ by subst h; exact lt_irrefl _ hlt, hx⟩
          have h1 := hs x hx'
          rw [her_rk x hx'] at h1; simp only [not_lt.mpr (le_of_lt hlt), ↓reduceIte] at h1; exact h1
        · have hx' : x ∈ S.erase v := mem_erase.mpr ⟨fun h ↦ by subst h; exact lt_irrefl _ hlt, hx⟩
          have h1 := hs x hx'
          rw [her_rk x hx'] at h1; simp only [hlt, ↓reduceIte] at h1
          rw [hflip (rk x) (Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hlt⟩⟩)] at h1
          exact (hngood x hx).mp h1
      · rintro ⟨h1, h2⟩
        refine ⟨hv, hinj.mono (erase_subset _ _), fun x hx' ↦ ?_⟩
        rcases mem_erase.mp hx' with ⟨hxv, hx⟩; rw [her_rk x hx']
        rcases lt_or_gt_of_ne (fun h ↦ hxv (hinj hx hv h)) with hlt | hgt
        · simp only [not_lt.mpr (le_of_lt hlt), ↓reduceIte]; exact (mem_filter.mp (h1 x hx hlt)).2
        · simp only [hgt, ↓reduceIte]
          rw [hflip (rk x) (Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hgt⟩⟩)]
          exact (hngood x hx).mpr (mem_filter.mp (h2 x hx hgt)).2
    have hplus_iff : IsAlt true lab S ↔ A = ∅ := by
      simp only [IsAlt, hinj, true_and, htrue, A, Finset.filter_eq_empty_iff]
      exact ⟨fun h x hx ↦ (hngood x hx).mp (h x hx), fun h x hx ↦ (hngood x hx).mpr (h hx)⟩
    have hminus_iff : IsAlt false lab S ↔ B = ∅ := by
      simp only [IsAlt, hinj, true_and, B, Finset.filter_eq_empty_iff, not_not]; rfl
    rw [hplus_iff, hminus_iff]
    by_cases hA : A = ∅
    · refine ⟨fun _ ↦ ?_, fun h ↦ absurd (Or.inl hA) h⟩
      obtain ⟨v₀, hv₀, hmin⟩ := Finset.exists_min_image S (fun y ↦ |lab y|) hSne
      have hR1 : R = {v₀} := by
        ext v; rw [mem_singleton]; constructor
        · intro hvR; have hvS := ((hR_def v).mp hvR).1; by_contra hne
          exact hA ▸ notMem_empty v₀ |>.elim (((hR_iff v hvS).mp hvR).1 v₀ hv₀
            (lt_of_le_of_ne (hmin v hvS) (fun h ↦ hne (hinj hv₀ hvS h).symm)))
        · intro hv; rw [hv, hR_iff v₀ hv₀]
          refine ⟨fun x hx hlt ↦ absurd hlt (not_lt.mpr (hmin x hx)), fun x hx _ ↦ ?_⟩
          have : x ∉ A := hA ▸ notMem_empty x
          simp only [A, B, mem_filter, hx, true_and] at this ⊢; exact this
      rw [hR1, card_singleton]
    · by_cases hB : B = ∅
      · refine ⟨fun _ ↦ ?_, fun h ↦ absurd (Or.inr hB) h⟩
        obtain ⟨v₁, hv₁, hmax⟩ := Finset.exists_max_image S (fun y ↦ |lab y|) hSne
        have hR1 : R = {v₁} := by
          ext v; rw [mem_singleton]; constructor
          · intro hvR; have hvS := ((hR_def v).mp hvR).1; by_contra hne
            exact hB ▸ notMem_empty v₁ |>.elim (((hR_iff v hvS).mp hvR).2 v₁ hv₁
              (lt_of_le_of_ne (hmax v hvS) (fun h ↦ hne (hinj hvS hv₁ h))))
          · intro hv; rw [hv, hR_iff v₁ hv₁]
            refine ⟨fun x hx _ ↦ ?_, fun x hx hlt ↦ absurd hlt (not_lt.mpr (hmax x hx))⟩
            have : x ∉ B := hB ▸ notMem_empty x
            simp only [A, B, mem_filter, hx, true_and, not_not] at this ⊢; exact this
        rw [hR1, card_singleton]
      · refine ⟨fun h ↦ h.elim hA hB |>.elim, fun _ ↦ ?_⟩
        obtain ⟨a, ha, ha_max⟩ := Finset.exists_max_image A (fun y ↦ |lab y|)
          (Finset.nonempty_iff_ne_empty.mpr hA)
        obtain ⟨b, hb, hb_min⟩ := Finset.exists_min_image B (fun y ↦ |lab y|)
          (Finset.nonempty_iff_ne_empty.mpr hB)
        have haS : a ∈ S := (mem_filter.mp ha).1; have hbS : b ∈ S := (mem_filter.mp hb).1
        have hab : a ≠ b := fun h ↦ by
          rw [h] at ha; exact (mem_filter.mp hb).2 (mem_filter.mp ha).2
        rcases lt_or_gt_of_ne (fun h ↦ hab (hinj haS hbS h)) with hlt | hgt
        · have hR2 : R = {a, b} := by
            ext v; rw [mem_insert, mem_singleton]; constructor
            · intro hvR; have hvS := ((hR_def v).mp hvR).1
              obtain ⟨h1, h2⟩ := (hR_iff v hvS).mp hvR
              have hge : |lab a| ≤ |lab v| := by
                by_contra h; exact (mem_filter.mp (h2 a haS (not_le.mp h))).2 (mem_filter.mp ha).2
              have hle : |lab v| ≤ |lab b| := by
                by_contra h; exact (mem_filter.mp hb).2 (mem_filter.mp (h1 b hbS (not_le.mp h))).2
              by_cases hvA : v ∈ A
              · left; exact hinj hvS haS (le_antisymm (ha_max v hvA) hge)
              · right; exact hinj hvS hbS (le_antisymm hle
                  (hb_min v (mem_filter.mpr ⟨hvS, fun hg ↦ hvA (mem_filter.mpr ⟨hvS, hg⟩)⟩)))
            · rintro (hv | hv)
              · rw [hv, hR_iff a haS]
                refine ⟨fun x hx hxa ↦ by
                    by_contra hxA; exact not_le.mpr (lt_trans hxa hlt)
                      (hb_min x (mem_filter.mpr ⟨hx, fun hg ↦ hxA (mem_filter.mpr ⟨hx, hg⟩)⟩)),
                  fun x hx hax ↦ by
                    by_contra hxB; exact not_le.mpr hax (ha_max x (mem_filter.mpr ⟨hx, by
                      by_contra hng; exact hxB (mem_filter.mpr ⟨hx, hng⟩)⟩))⟩
              · rw [hv, hR_iff b hbS]
                refine ⟨fun x hx hxb ↦ by
                    by_contra hxA; exact not_le.mpr hxb
                      (hb_min x (mem_filter.mpr ⟨hx, fun hg ↦ hxA (mem_filter.mpr ⟨hx, hg⟩)⟩)),
                  fun x hx hbx ↦ by
                    by_contra hxB; exact not_le.mpr (lt_trans hlt hbx) (ha_max x (mem_filter.mpr
                      ⟨hx, by by_contra hng; exact hxB (mem_filter.mpr ⟨hx, hng⟩)⟩))⟩
          rw [hR2, card_pair hab]
        · have hR0 : R = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hvR ↦ by
            obtain ⟨h1, h2⟩ := (hR_iff v ((hR_def v).mp hvR).1).mp hvR
            by_cases hbv : |lab b| < |lab v|
            · exact (mem_filter.mp hb).2 (mem_filter.mp (h1 b hbS hbv)).2
            · exact (mem_filter.mp (h2 a haS (lt_of_le_of_lt (not_lt.mp hbv) hgt))).2
                (mem_filter.mp ha).2
          rw [hR0, card_empty]
  · have hnot : ¬ (IsAlt true lab S ∨ IsAlt false lab S) := by
      rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hinj hi
    refine ⟨fun h ↦ absurd h hnot, fun _ ↦ ?_⟩
    unfold Set.InjOn at hinj; push Not at hinj
    rcases hinj with ⟨u, hu, w, hw, habs, huw⟩
    have hlab : lab u = lab w := by
      rcases abs_eq_abs.mp habs with h | h
      · exact h
      · exact absurd (by omega) (hnc u hu w hw)
    have hsub : R ⊆ {u, w} := fun v hv ↦ by
      have hi := ((hR_def v).mp hv).2.1
      by_contra hnot; simp only [mem_insert, mem_singleton, not_or] at hnot
      exact huw (hi (mem_erase.mpr ⟨Ne.symm hnot.1, hu⟩) (mem_erase.mpr ⟨Ne.symm hnot.2, hw⟩) habs)
    have hiff : IsAlt false lab (S.erase u) ↔ IsAlt false lab (S.erase w) := by
      let swap : α → α := fun x ↦ if x = u then w else if x = w then u else x
      have hswap_inj : Function.Injective swap := fun x y h ↦ by
        simp only [swap] at h; split_ifs at h <;> subst_vars <;> first | rfl | contradiction
      have hswap_img : (S.erase u).image swap = S.erase w := by
        ext x; simp only [mem_image, mem_erase]; constructor
        · rintro ⟨y, ⟨hyu, hyS⟩, rfl⟩
          simp only [swap, hyu, ↓reduceIte]; split_ifs with hyw
          · exact ⟨huw, hu⟩
          · exact ⟨hyw, hyS⟩
        · rintro ⟨hxw, hxS⟩; by_cases hxu : x = u
          · subst hxu; exact ⟨w, ⟨Ne.symm huw, hw⟩, by simp [swap, Ne.symm huw]⟩
          · exact ⟨x, ⟨hxu, hxS⟩, by simp [swap, hxu, hxw]⟩
      rw [← hswap_img, isAlt_image_of_injOn hswap_inj.injOn]
      exact isAlt_congr fun x _ ↦ by
        simp only [Function.comp_apply, swap]; split_ifs with h1 h2
        · rw [h1, hlab]
        · rw [h2, hlab]
        · rfl
    by_cases hFu : IsAlt false lab (S.erase u)
    · have hR2 : R = {u, w} := Finset.Subset.antisymm hsub fun x hx ↦ by
        rcases mem_insert.mp hx with rfl | hx'
        · exact (hR_def x).mpr ⟨hu, hFu⟩
        · rw [mem_singleton.mp hx']; exact (hR_def w).mpr ⟨hw, hiff.mp hFu⟩
      rw [hR2, card_pair huw]
    · have hR0 : R = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
        have hFx := ((hR_def x).mp hx).2
        rcases mem_insert.mp (hsub hx) with rfl | hx'
        · exact hFu hFx
        · rw [mem_singleton.mp hx'] at hFx; exact hFu (hiff.mpr hFx)
      rw [hR0, card_empty]

/-! #### Ky Fan's Lemma and Tucker's Lemma -/

private noncomputable def boundarySimplices (n m : ℕ) : Finset (Finset (GridPt (n + 1))) := by
  classical
  exact (cubeVerts (n + 1) m).powerset.filter fun σ ↦
    IsSimplex m σ ∧ OnBoundary m σ ∧ σ.card = n + 1

private lemma mem_boundarySimplices {n m : ℕ} {σ : Finset (GridPt (n + 1))} :
    σ ∈ boundarySimplices n m ↔ IsSimplex m σ ∧ OnBoundary m σ ∧ σ.card = n + 1 := by
  classical
  simp only [boundarySimplices, mem_filter, mem_powerset, and_iff_right_iff_imp]
  exact fun h v hv ↦ mem_cubeVerts.mpr (h.1.2.1 v hv)

private noncomputable def plusAltBoundary (n m : ℕ) (lab : GridPt (n + 1) → ℤ) :
    Finset (Finset (GridPt (n + 1))) := by
  classical exact (boundarySimplices n m).filter (IsAlt true lab)

private lemma mem_plusAltBoundary {n m : ℕ} {lab : GridPt (n + 1) → ℤ}
    {σ : Finset (GridPt (n + 1))} :
    σ ∈ plusAltBoundary n m lab ↔ σ ∈ boundarySimplices n m ∧ IsAlt true lab σ := by
  classical simp [plusAltBoundary]

private lemma ky_fan_lemma (n : ℕ) {m : ℕ} (hm : 0 < m) (lab : GridPt (n + 1) → ℤ)
    (hodd : ∀ v : GridPt (n + 1), OnCubeBoundary m v → lab v ≠ 0 ∧ lab (-v) = -lab v)
    (hnc : ∀ S : Finset (GridPt (n + 1)), IsSimplex m S → OnBoundary m S → S.card = 2 →
      ∀ u ∈ S, ∀ w ∈ S, lab u + lab w ≠ 0) :
    (plusAltBoundary n m lab).card % 2 = 1 := by
  classical
  induction n with
  | zero =>
    let vp : GridPt 1 := fun _ ↦ (m : ℤ); let vm : GridPt 1 := fun _ ↦ -(m : ℤ)
    have hsing : ∀ b : Bool,
        ({(fun _ : Fin 1 ↦ if b then (m : ℤ) else -(m : ℤ))} : Finset (GridPt 1)) ∈
          boundarySimplices 0 m := fun b ↦ by
      rw [mem_boundarySimplices]
      refine ⟨⟨singleton_nonempty _, fun v hv _ ↦ by cases b <;> simp [mem_singleton.mp hv],
        fun u hu w hw _ ↦ by
          rw [mem_singleton.mp hu, mem_singleton.mp hw]; exact mul_self_nonneg _,
        fun u hu w hw ↦ Or.inl fun _ ↦ by rw [mem_singleton.mp hu, mem_singleton.mp hw],
        fun u hu w hw _ ↦ by simp [mem_singleton.mp hu, mem_singleton.mp hw]⟩,
        ⟨0, b, fun v hv ↦ by simp [mem_singleton.mp hv]⟩, card_singleton _⟩
    have hB0 : boundarySimplices 0 m = {{vp}, {vm}} := by
      ext σ; rw [mem_boundarySimplices, mem_insert, mem_singleton]; constructor
      · rintro ⟨_, ⟨j, b, hjb⟩, hcard⟩
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
        have hv0 := hjb v (mem_singleton_self v); rw [Fin.eq_zero j] at hv0
        cases b
        · right; congr 1; ext i; rw [Fin.eq_zero i]; simpa [vm] using hv0
        · left; congr 1; ext i; rw [Fin.eq_zero i]; simpa [vp] using hv0
      · rintro (rfl | rfl) <;>
          [simpa [vp] using mem_boundarySimplices.mp (hsing true);
           simpa [vm] using mem_boundarySimplices.mp (hsing false)]
    have ⟨hnz, hneg⟩ := hodd vp ⟨fun _ ↦ by simp [vp], 0, by simp [vp]⟩
    have hvm_eq : vm = -vp := by ext _; simp [vp, vm]
    rcases lt_or_gt_of_ne hnz with hlt | hgt
    · have hf : plusAltBoundary 0 m lab = {{vm}} := by
        ext σ; simp only [mem_plusAltBoundary, hB0, mem_insert, mem_singleton]; constructor
        · rintro ⟨rfl | rfl, ha⟩
          · rw [isAlt_of_card_one] at ha; simp at ha; omega
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, by rw [isAlt_of_card_one]; simp [hvm_eq, hneg]; omega⟩
      rw [hf, card_singleton]
    · have hf : plusAltBoundary 0 m lab = {{vp}} := by
        ext σ; simp only [mem_plusAltBoundary, hB0, mem_insert, mem_singleton]; constructor
        · rintro ⟨rfl | rfl, ha⟩
          · rfl
          · rw [isAlt_of_card_one] at ha; simp [hvm_eq, hneg] at ha; omega
        · rintro rfl; exact ⟨Or.inl rfl, by rw [isAlt_of_card_one]; simp [hgt]⟩
      rw [hf, card_singleton]
  | succ n ih =>
    let U := upperSimplices (n + 1) m
    let Fset := (cubeVerts (n + 2) m).powerset.filter fun F ↦
      IsSimplex m F ∧ OnBoundary m F ∧ InUpper F ∧ F.card = n + 1 ∧ IsAlt false lab F
    have hFset_mem : ∀ F, F ∈ Fset ↔
        IsSimplex m F ∧ OnBoundary m F ∧ InUpper F ∧ F.card = n + 1 ∧ IsAlt false lab F := by
      intro F; simp only [Fset, mem_filter, mem_powerset, and_iff_right_iff_imp]
      exact fun h v hv ↦ mem_cubeVerts.mpr (h.1.2.1 v hv)
    have hcomm : (∑ σ ∈ U, (Fset.filter (· ⊆ σ)).card) =
        ∑ F ∈ Fset, (U.filter (F ⊆ ·)).card := by simp_rw [Finset.card_filter]; exact sum_comm
    have hRHS : (∑ F ∈ Fset, (U.filter (F ⊆ ·)).card) % 2 = (Fset.filter OnEquator).card % 2 := by
      have hterm : ∀ F ∈ Fset, (U.filter (F ⊆ ·)).card % 2 = if OnEquator F then 1 else 0 :=
        fun F hF ↦ by
          rcases (hFset_mem F).mp hF with ⟨hS, hB, hU, hcard, _⟩
          have hpiv := upper_face_card_pivots (Nat.succ_pos n) hm hS hB hU hcard
          split_ifs with hEq <;> [rw [hpiv.1 hEq]; rw [hpiv.2 hEq]]
      rw [Finset.sum_nat_mod, Finset.sum_congr rfl hterm, ← Finset.card_filter]
    have hLHS : (∑ σ ∈ U, (Fset.filter (· ⊆ σ)).card) % 2 =
        ((U.filter (IsAlt true lab)).card + (U.filter (IsAlt false lab)).card) % 2 := by
      have hterm : ∀ σ ∈ U, (Fset.filter (· ⊆ σ)).card % 2 =
          (if IsAlt true lab σ then 1 else 0) + (if IsAlt false lab σ then 1 else 0) := by
        intro σ hσ; rcases mem_upperSimplices.mp hσ with ⟨hS, hB, hU, hcard⟩
        have hface_eq : (Fset.filter (· ⊆ σ)).card = (negAltFaces lab σ).card := by
          have himg : Fset.filter (· ⊆ σ) = (negAltFaces lab σ).image (fun v ↦ σ.erase v) := by
            ext F; simp only [mem_filter, hFset_mem, mem_image, negAltFaces]; constructor
            · rintro ⟨⟨_, _, _, hFc, hFalt⟩, hsub⟩
              obtain ⟨v, hvσ, hvF⟩ := Finset.exists_mem_notMem_of_card_lt_card
                (by omega : F.card < σ.card)
              have heq : σ.erase v = F := (Finset.eq_of_subset_of_card_le
                (fun x hx ↦ mem_erase.mpr ⟨fun (h : x = v) ↦ hvF (h ▸ hx), hsub hx⟩)
                (by rw [card_erase_of_mem hvσ, hcard, hFc]; simp)).symm
              exact ⟨v, ⟨hvσ, by rw [heq]; exact hFalt⟩, heq⟩
            · rintro ⟨v, ⟨hvσ, hFalt⟩, rfl⟩
              have hne : (σ.erase v).Nonempty :=
                Finset.card_pos.mp (by rw [card_erase_of_mem hvσ, hcard]; omega)
              exact ⟨⟨isSimplex_subset hS (erase_subset _ _) hne,
                onBoundary_subset hB (erase_subset _ _), fun x hx ↦ hU x (erase_subset _ _ hx),
                by rw [card_erase_of_mem hvσ, hcard]; simp, hFalt⟩, erase_subset _ _⟩
          rw [himg, Finset.card_image_of_injOn]
          intro v₁ hv₁ v₂ hv₂ heq; by_contra hne
          have h1 : v₁ ∈ σ.erase v₂ := mem_erase.mpr ⟨hne, (mem_filter.mp hv₁).1⟩
          have h2 : σ.erase v₁ = σ.erase v₂ := heq
          rw [← h2] at h1; exact (mem_erase.mp h1).1 rfl
        rw [hface_eq]
        obtain ⟨j, hj⟩ := (onBoundary_iff_exists_abs hS hm).mp hB
        have hnz_σ : ∀ v ∈ σ, lab v ≠ 0 := fun v hv ↦ (hodd v ⟨hS.2.1 v hv, j, hj v hv⟩).1
        have hnc_σ : ∀ u ∈ σ, ∀ w ∈ σ, lab u + lab w ≠ 0 := fun u hu w hw ↦ by
          by_cases huw : u = w
          · subst huw; have := hnz_σ u hu; omega
          · have hsub2 : ({u, w} : Finset _) ⊆ σ := fun x hx ↦ by
              rcases mem_insert.mp hx with rfl | hx'
              · exact hu
              · rw [mem_singleton.mp hx']; exact hw
            exact hnc {u, w} (isSimplex_subset hS hsub2 (insert_nonempty _ _))
              (onBoundary_subset hB hsub2) (card_pair huw)
              u (mem_insert_self _ _) w (mem_insert_of_mem (mem_singleton_self _))
        have hpar := altFace_parity hS.1 hnz_σ hnc_σ
        by_cases h1 : IsAlt true lab σ <;> by_cases h2 : IsAlt false lab σ <;>
          simp only [h1, h2, ↓reduceIte]
        · exact absurd ⟨h1, h2⟩ (@isAlt_disjoint _ lab σ hS.1)
        · exact hpar.1 (Or.inl h1)
        · exact hpar.1 (Or.inr h2)
        · exact hpar.2 (by tauto)
      rw [Finset.sum_nat_mod, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
        ← Finset.card_filter, ← Finset.card_filter]
    have hsplit : (U.filter (IsAlt true lab)).card + (U.filter (IsAlt false lab)).card =
        (plusAltBoundary (n + 1) m lab).card := by
      let Bplus := plusAltBoundary (n + 1) m lab
      have hU_eq : Bplus.filter InUpper = U.filter (IsAlt true lab) := by
        ext σ; simp only [Bplus, U, mem_filter, mem_plusAltBoundary, mem_boundarySimplices,
          mem_upperSimplices]; tauto
      have hneg_alt : ∀ τ : Finset (GridPt (n + 2)), IsSimplex m τ → OnBoundary m τ →
          ∀ b : Bool, IsAlt b lab (τ.image (-·)) ↔ IsAlt (!b) lab τ := fun τ hS hB b ↦ by
        obtain ⟨j, hj⟩ := (onBoundary_iff_exists_abs hS hm).mp hB
        rw [isAlt_image_of_injOn neg_injective.injOn,
          isAlt_congr fun v hv ↦ show (lab ∘ (-·)) v = -lab v from
            (hodd v ⟨hS.2.1 v hv, j, hj v hv⟩).2, isAlt_neg_lab]
      have hL_eq : Bplus.filter (fun σ ↦ ¬ InUpper σ) =
          (U.filter (IsAlt false lab)).image (fun σ ↦ σ.image (-·)) := by
        ext σ; simp only [Bplus, U, mem_filter, mem_plusAltBoundary, mem_boundarySimplices,
          mem_image, mem_upperSimplices]; constructor
        · rintro ⟨⟨⟨hS, hB, hcard⟩, hAlt⟩, hnotU⟩
          have hLow : InLower σ :=
            (nSimplex_upper_or_lower hS hB hcard hm).elim (fun h ↦ absurd h.1 hnotU) (·.1)
          refine ⟨σ.image (-·), ⟨⟨isSimplex_image_neg hS, onBoundary_image_neg hB,
            fun v hv ↦ by rcases mem_image.mp hv with ⟨u, hu, rfl⟩; have := hLow u hu; simp; omega,
            by rw [card_image_of_injective _ neg_injective, hcard]⟩,
            (hneg_alt σ hS hB false).mpr hAlt⟩, ?_⟩
          ext v; simp only [mem_image]
          exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, hu⟩ ↦ by rw [← hu, neg_neg]; exact hw,
            fun hv ↦ ⟨-v, ⟨v, hv, rfl⟩, neg_neg v⟩⟩
        · rintro ⟨τ, ⟨⟨hS, hB, hU, hcard⟩, hAlt⟩, rfl⟩
          have hS' := isSimplex_image_neg hS; have hB' := onBoundary_image_neg hB
          have hcard' : (τ.image (-·)).card = n + 2 := by
            rw [card_image_of_injective _ neg_injective, hcard]
          have hLow' : InLower (τ.image (-·)) := fun v hv ↦ by
            rcases mem_image.mp hv with ⟨u, hu, rfl⟩; have := hU u hu; simp; omega
          have hnotU' : ¬ InUpper (τ.image (-·)) :=
            (nSimplex_upper_or_lower hS' hB' hcard' hm).elim (fun h ↦ absurd hLow' h.2) (·.2)
          exact ⟨⟨⟨hS', hB', hcard'⟩, (hneg_alt τ hS hB true).mpr hAlt⟩, hnotU'⟩
      have hcard_L : (Bplus.filter (fun σ ↦ ¬ InUpper σ)).card =
          (U.filter (IsAlt false lab)).card := by
        rw [hL_eq, Finset.card_image_of_injOn]
        intro τ₁ _ τ₂ _ h; dsimp only at h; ext v
        have : -v ∈ τ₁.image (-·) ↔ -v ∈ τ₂.image (-·) := by rw [h]
        simpa [mem_image] using this
      rw [← hU_eq, ← hcard_L, Finset.card_filter_add_card_filter_not]
    let emb : GridPt (n + 1) → GridPt (n + 2) := fun v ↦ Fin.snoc v 0
    have hemb_inj : Function.Injective emb := fun u w h ↦ by
      ext i; have := congrFun h i.castSucc; simpa [emb] using this
    have hemb_neg : ∀ v, emb (-v) = -emb v := fun v ↦ by
      ext i; cases i using Fin.lastCases <;> simp [emb]
    have hneg_emb_inj : Function.Injective (fun v : GridPt (n + 1) ↦ emb (-v)) :=
      hemb_inj.comp neg_injective
    have hlab_emb_odd : ∀ v : GridPt (n + 1), OnCubeBoundary m v →
        lab (emb v) ≠ 0 ∧ lab (emb (-v)) = -lab (emb v) := fun v ⟨hbd, j, hj⟩ ↦ by
      rw [hemb_neg]
      exact hodd (emb v) ⟨fun i ↦ by cases i using Fin.lastCases <;> simp [emb, hbd],
        j.castSucc, by simpa [emb] using hj⟩
    have hlab_emb_nc : ∀ S : Finset (GridPt (n + 1)), IsSimplex m S → OnBoundary m S →
        S.card = 2 → ∀ u ∈ S, ∀ w ∈ S, lab (emb u) + lab (emb w) ≠ 0 := by
      intro S hS ⟨j, b, hj⟩ hcard u hu w hw
      exact hnc (S.image emb) (isSimplex_image_snoc hS)
        ⟨j.castSucc, b, fun x hx ↦ by
          rcases mem_image.mp hx with ⟨y, hy, rfl⟩; simpa [emb] using hj y hy⟩
        (by rw [card_image_of_injective _ hemb_inj, hcard])
        (emb u) (mem_image_of_mem emb hu) (emb w) (mem_image_of_mem emb hw)
    have heq_alt : ∀ σ : Finset (GridPt (n + 1)), IsSimplex m σ → OnBoundary m σ →
        (IsAlt false lab (σ.image fun v ↦ emb (-v)) ↔ IsAlt true (lab ∘ emb) σ) :=
      fun σ hSσ hBσ ↦ by
        obtain ⟨j', hj'⟩ := (onBoundary_iff_exists_abs hSσ hm).mp hBσ
        rw [isAlt_image_of_injOn hneg_emb_inj.injOn,
          isAlt_congr fun v hv ↦ show (lab ∘ fun w ↦ emb (-w)) v = -(lab ∘ emb) v from
            (hlab_emb_odd v ⟨hSσ.2.1 v hv, j', hj' v hv⟩).2, isAlt_neg_lab]; rfl
    have hEq_card : (Fset.filter OnEquator).card = (plusAltBoundary n m (lab ∘ emb)).card := by
      have himg : Fset.filter OnEquator =
          (plusAltBoundary n m (lab ∘ emb)).image (fun σ ↦ σ.image (fun v ↦ emb (-v))) := by
        ext F; simp only [mem_filter, hFset_mem, mem_image, mem_plusAltBoundary,
          mem_boundarySimplices]; constructor
        · rintro ⟨⟨hS, hB, _, hcard, hAlt⟩, hEq⟩
          let proj : GridPt (n + 2) → GridPt (n + 1) := fun v i ↦ -(v i.castSucc)
          have hpe : ∀ v ∈ F, emb (-proj v) = v := fun v hv ↦ by
            ext i; cases i using Fin.lastCases <;> simp [emb, proj, hEq v hv]
          have hp_inj : Set.InjOn proj (F : Set (GridPt (n + 2))) := fun u hu w hw h ↦ by
            rw [← hpe u hu, ← hpe w hw, h]
          let σ := F.image proj
          have hF_eq : σ.image (fun v ↦ emb (-v)) = F := by
            ext x; simp only [σ, mem_image]
            exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, hy⟩ ↦ by rw [← hy, hpe v hv]; exact hv,
              fun hx ↦ ⟨proj x, ⟨x, hx, rfl⟩, hpe x hx⟩⟩
          have hSσ : IsSimplex m σ := isSimplex_image_proj hS
          have hBσ : OnBoundary m σ := by
            obtain ⟨j, hj⟩ := (onBoundary_iff_exists_abs hS hm).mp hB
            rw [onBoundary_iff_exists_abs hSσ hm]
            cases j using Fin.lastCases with
            | last =>
              obtain ⟨v, hv⟩ := hS.1; have := hj v hv; rw [hEq v hv] at this; simp at this; omega
            | cast j' =>
              exact ⟨j', fun x hx ↦ by
                rcases mem_image.mp hx with ⟨v, hv, rfl⟩; simpa [proj] using hj v hv⟩
          exact ⟨σ, ⟨⟨hSσ, hBσ, by rw [card_image_of_injOn hp_inj, hcard]⟩,
            (heq_alt σ hSσ hBσ).mp (hF_eq.symm ▸ hAlt)⟩, hF_eq⟩
        · rintro ⟨σ, ⟨⟨hSσ, hBσ, hcardσ⟩, hAlt⟩, rfl⟩
          have hS' : IsSimplex m (σ.image fun v ↦ emb (-v)) := by
            rw [show (σ.image fun v ↦ emb (-v)) = (σ.image (-·)).image emb by
              rw [Finset.image_image]; rfl]
            exact isSimplex_image_snoc (isSimplex_image_neg hSσ)
          have hEq : OnEquator (σ.image fun v ↦ emb (-v)) := fun x hx ↦ by
            rcases mem_image.mp hx with ⟨v, _, rfl⟩; simp [emb]
          obtain ⟨j', hj'⟩ := (onBoundary_iff_exists_abs hSσ hm).mp hBσ
          have hB' : OnBoundary m (σ.image fun v ↦ emb (-v)) :=
            (onBoundary_iff_exists_abs hS' hm).mpr ⟨j'.castSucc, fun x hx ↦ by
              rcases mem_image.mp hx with ⟨v, hv, rfl⟩; simpa [emb] using hj' v hv⟩
          exact ⟨⟨hS', hB', fun x hx ↦ by rw [hEq x hx],
            by rw [card_image_of_injective _ hneg_emb_inj, hcardσ],
            (heq_alt σ hSσ hBσ).mpr hAlt⟩, hEq⟩
      rw [himg, Finset.card_image_of_injOn]
      intro σ₁ _ σ₂ _ h; dsimp only at h; ext v
      have h1 : emb (-v) ∈ σ₁.image (fun w ↦ emb (-w)) ↔
          emb (-v) ∈ σ₂.image (fun w ↦ emb (-w)) := by rw [h]
      simp only [mem_image, hneg_emb_inj.eq_iff, exists_eq_right] at h1; exact h1
    rw [← hsplit, ← hLHS, hcomm, hRHS, hEq_card]
    exact ih (lab ∘ emb) hlab_emb_odd hlab_emb_nc

private lemma tucker_lemma {n m : ℕ} (hm : 0 < m) (lab : GridPt (n + 1) → ℤ)
    (hodd : ∀ v : GridPt (n + 1), OnCubeBoundary m v →
      lab v ≠ 0 ∧ |lab v| ≤ (n : ℤ) ∧ lab (-v) = -lab v) :
    ∃ u w : GridPt (n + 1), OnCubeBoundary m u ∧ OnCubeBoundary m w ∧
      (∀ i, |u i - w i| ≤ 1) ∧ lab u + lab w = 0 := by
  classical
  by_contra hno
  have hnc : ∀ S : Finset (GridPt (n + 1)), IsSimplex m S → OnBoundary m S → S.card = 2 →
      ∀ u ∈ S, ∀ w ∈ S, lab u + lab w ≠ 0 := fun S hS hB _ u hu w hw heq ↦ by
    obtain ⟨j, hj⟩ := (onBoundary_iff_exists_abs hS hm).mp hB
    exact hno ⟨u, w, ⟨hS.2.1 u hu, j, hj u hu⟩, ⟨hS.2.1 w hw, j, hj w hw⟩,
      hS.2.2.2.2 u hu w hw, heq⟩
  have hky := ky_fan_lemma n hm lab (fun v hv ↦ ⟨(hodd v hv).1, (hodd v hv).2.2⟩) hnc
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp (by omega : 0 < (plusAltBoundary n m lab).card)
  rcases mem_plusAltBoundary.mp hσ with ⟨hσB, ⟨hinj, _⟩⟩
  rcases mem_boundarySimplices.mp hσB with ⟨hS, hB, hcard⟩
  obtain ⟨j, hj⟩ := (onBoundary_iff_exists_abs hS hm).mp hB
  let f : GridPt (n + 1) → ℕ := fun v ↦ (|lab v|).toNat
  have hf_inj : Set.InjOn f (σ : Set (GridPt (n + 1))) := fun u hu w hw heq ↦ by
    apply hinj hu hw; dsimp only
    have := abs_nonneg (lab u); have := abs_nonneg (lab w); dsimp only [f] at heq; omega
  have hf_sub : σ.image f ⊆ Finset.Icc 1 n := fun x hx ↦ by
    rcases mem_image.mp hx with ⟨v, hv, rfl⟩
    have ⟨hnz, hle, _⟩ := hodd v ⟨hS.2.1 v hv, j, hj v hv⟩
    have : 0 < |lab v| := abs_pos.mpr hnz; simp only [Finset.mem_Icc, f]; omega
  have hle := Finset.card_le_card hf_sub
  rw [Finset.card_image_of_injOn hf_inj, hcard, Nat.card_Icc] at hle; omega

end KuhnTriangulation

/-! ### Part 2: The Borsuk–Ulam Theorem -/

public section

/-- The Borsuk–Ulam theorem on the $\ell^\infty$ unit sphere $\{x \in \mathbb{R}^{n+1} : \|x\|=1\}$:
every continuous map $f : \mathbb{R}^{n+1} \to \mathbb{R}^n$ that is odd on the unit sphere
vanishes at some point on the unit sphere. -/
theorem borsuk_ulam {n : ℕ} {f : (Fin (n + 1) → ℝ) → (Fin n → ℝ)}
    (hf : Continuous f) (hodd : ∀ x, ‖x‖ = 1 → f (-x) = -f x) :
    ∃ x : Fin (n + 1) → ℝ, ‖x‖ = 1 ∧ f x = 0 := by
  classical
  cases n with
  | zero => refine ⟨fun _ ↦ 1, ?_, Subsingleton.elim _ _⟩; rw [Pi.norm_def]; simp
  | succ n =>
    by_contra hno; push Not at hno
    let scale : ℕ → GridPt (n + 2) → (Fin (n + 2) → ℝ) := fun m v i ↦ (v i : ℝ) / (m : ℝ)
    have hscale_norm : ∀ m, 0 < m → ∀ v, OnCubeBoundary m v → ‖scale m v‖ = 1 :=
      fun m hm v ⟨hbd, j, hj⟩ ↦ by
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        apply le_antisymm
        · rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i
          simp only [scale, Real.norm_eq_abs, abs_div, Nat.abs_cast]
          rw [div_le_one hm_pos]; exact_mod_cast hbd i
        · have h1 := norm_le_pi_norm (scale m v) j
          have h2 : ‖scale m v j‖ = 1 := by
            simp only [scale, Real.norm_eq_abs, abs_div, Nat.abs_cast]
            rw [div_eq_one_iff_eq (ne_of_gt hm_pos)]; exact_mod_cast hj
          linarith
    have hscale_neg : ∀ m v, scale m (-v) = -scale m v := fun m v ↦ by ext i; simp [scale, neg_div]
    have hscale_dist : ∀ m, 0 < m → ∀ u w : GridPt (n + 2),
        (∀ i, |u i - w i| ≤ 1) → ‖scale m u - scale m w‖ ≤ 1 / (m : ℝ) := fun m hm u w hd ↦ by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
      simp only [Pi.sub_apply, scale, ← sub_div, Real.norm_eq_abs, abs_div, Nat.abs_cast]
      gcongr
      rw [show |(u i : ℝ) - (w i : ℝ)| = ((|u i - w i| : ℤ) : ℝ) by push_cast; rfl]
      exact_mod_cast hd i
    let M : (Fin (n + 2) → ℝ) → Finset (Fin (n + 1)) := fun x ↦
      Finset.univ.filter fun i : Fin (n + 1) ↦ ∀ j : Fin (n + 1), |f x j| ≤ |f x i|
    have hM_ne : ∀ x, (M x).Nonempty := fun x ↦ by
      obtain ⟨i, _, hi⟩ := exists_max_image Finset.univ (fun j ↦ |f x j|) univ_nonempty
      exact ⟨i, mem_filter.mpr ⟨mem_univ i, fun j ↦ hi j (mem_univ j)⟩⟩
    let idx : (Fin (n + 2) → ℝ) → Fin (n + 1) := fun x ↦ (M x).min' (hM_ne x)
    have hidx_norm : ∀ x, ‖f x‖ = |f x (idx x)| := fun x ↦ le_antisymm
      ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j ↦ by
        rw [Real.norm_eq_abs]; exact (mem_filter.mp (Finset.min'_mem (M x) (hM_ne x))).2 j)
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (f x) (idx x))
    have hidx_neg : ∀ x, ‖x‖ = 1 → idx (-x) = idx x := fun x hx ↦ by
      have hMeq : M (-x) = M x := by
        ext i; simp only [M, mem_filter, mem_univ, true_and, hodd x hx, Pi.neg_apply, abs_neg]
      simp only [idx, hMeq]
    have hex_pair : ∀ k : ℕ, ∃ x y : Fin (n + 2) → ℝ,
        ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖x - y‖ ≤ 1 / ((k : ℝ) + 1) ∧ ‖f x‖ ≤ ‖f x - f y‖ := fun k ↦ by
      let m := k + 1
      let lab : GridPt (n + 2) → ℤ := fun v ↦
        let j := idx (scale m v)
        if 0 < f (scale m v) j then (j.1 : ℤ) + 1 else -((j.1 : ℤ) + 1)
      have habs_lab : ∀ v, |lab v| = ((idx (scale m v)).1 : ℤ) + 1 := fun v ↦ by
        dsimp only [lab]; split_ifs
        · exact abs_of_nonneg (by omega)
        · rw [abs_neg]; exact abs_of_nonneg (by omega)
      have hlab : ∀ v : GridPt (n + 2), OnCubeBoundary m v →
          lab v ≠ 0 ∧ |lab v| ≤ ((n + 1 : ℕ) : ℤ) ∧ lab (-v) = -lab v := fun v hv ↦ by
        have hx : ‖scale m v‖ = 1 := hscale_norm m (Nat.succ_pos k) v hv
        have hfx_nz : f (scale m v) (idx (scale m v)) ≠ 0 := fun h0 ↦
          hno (scale m v) hx (norm_eq_zero.mp (by rw [hidx_norm, h0, abs_zero]))
        refine ⟨by dsimp only [lab]; split_ifs <;> omega,
          by rw [habs_lab]; have := (idx (scale m v)).isLt; omega, ?_⟩
        simp only [lab, hscale_neg, hidx_neg _ hx, hodd _ hx, Pi.neg_apply]
        by_cases hpos : 0 < f (scale m v) (idx (scale m v))
        · simp [hpos, show ¬ (0 < -f (scale m v) (idx (scale m v))) by linarith]
        · simp [hpos, neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hfx_nz)]
      obtain ⟨u, w, hu, hw, hd, hcomp⟩ := tucker_lemma (Nat.succ_pos k) lab hlab
      refine ⟨scale m u, scale m w, hscale_norm m (Nat.succ_pos k) u hu,
        hscale_norm m (Nat.succ_pos k) w hw,
        by simpa [m, Nat.cast_add, Nat.cast_one] using hscale_dist m (Nat.succ_pos k) u w hd, ?_⟩
      have hj_eq : idx (scale m u) = idx (scale m w) := by
        have habs : |lab u| = |lab w| := by rw [show lab u = -lab w by omega, abs_neg]
        rw [habs_lab, habs_lab] at habs; exact Fin.ext (by omega)
      have hopp : (0 < f (scale m u) (idx (scale m u)) ∧ f (scale m w) (idx (scale m u)) ≤ 0) ∨
          (f (scale m u) (idx (scale m u)) ≤ 0 ∧ 0 < f (scale m w) (idx (scale m u))) := by
        dsimp only [lab] at hcomp; rw [← hj_eq] at hcomp
        by_cases h1 : 0 < f (scale m u) (idx (scale m u)) <;>
          by_cases h2 : 0 < f (scale m w) (idx (scale m u)) <;>
          [ (simp only [h1, h2, ↓reduceIte] at hcomp; omega); exact Or.inl ⟨h1, not_lt.mp h2⟩;
            exact Or.inr ⟨not_lt.mp h1, h2⟩; (simp only [h1, h2, ↓reduceIte] at hcomp; omega)]
      have hle_j : |f (scale m u) (idx (scale m u))| ≤
          |f (scale m u) (idx (scale m u)) - f (scale m w) (idx (scale m u))| := by
        rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_pos h1, abs_of_pos (by linarith)]; linarith
        · rw [abs_of_nonpos h1, abs_of_neg (by linarith)]; linarith
      calc ‖f (scale m u)‖ = |f (scale m u) (idx (scale m u))| := hidx_norm (scale m u)
        _ ≤ |f (scale m u) (idx (scale m u)) - f (scale m w) (idx (scale m u))| := hle_j
        _ = ‖(f (scale m u) - f (scale m w)) (idx (scale m u))‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖f (scale m u) - f (scale m w)‖ := norm_le_pi_norm _ (idx (scale m u))
    choose x y hx_norm hy_norm hxy hfx using hex_pair
    have hcomp : IsCompact (Metric.sphere (0 : Fin (n + 2) → ℝ) 1) := isCompact_sphere 0 1
    obtain ⟨x₀, hx₀_mem, φ, hφ_mono, hx_lim⟩ :=
      hcomp.tendsto_subseq (fun k ↦ by simpa [Metric.mem_sphere] using hx_norm k)
    have hdiff_lim : Tendsto (fun k ↦ y (φ k) - x (φ k)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [norm_sub_rev]
      calc ‖x (φ k) - y (φ k)‖ ≤ 1 / ((φ k : ℝ) + 1) := hxy (φ k)
        _ ≤ 1 / ((k : ℝ) + 1) := by gcongr; exact_mod_cast hφ_mono.id_le k
    have hy_lim : Tendsto (y ∘ φ) atTop (𝓝 x₀) := by
      rw [show y ∘ φ = fun k ↦ (y (φ k) - x (φ k)) + x (φ k) by ext k i; simp]
      simpa using hdiff_lim.add hx_lim
    have hfx_lim := (hf.continuousAt.tendsto.comp hx_lim).norm
    have hfxy_lim : Tendsto (fun k ↦ ‖f (x (φ k)) - f (y (φ k))‖) atTop (𝓝 0) := by
      simpa using ((hf.continuousAt.tendsto.comp hx_lim).sub
        (hf.continuousAt.tendsto.comp hy_lim)).norm
    have hnorm0 : ‖f x₀‖ ≤ 0 := le_of_tendsto_of_tendsto' hfx_lim hfxy_lim (fun k ↦ hfx (φ k))
    exact hno x₀ (by simpa [Metric.mem_sphere] using hx₀_mem)
      (norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _)))

end

end PaperLib.Configuration
