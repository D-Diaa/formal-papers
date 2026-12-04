module

public import PaperLib.Algebra.Group.StronglyGradedMonoid.Convolution

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Kaluza's Lemma for Strongly Graded Monoids

This module defines the Kaluza predecessor ratio (`kaluzaRatio`) on a strongly graded monoid and
proves the general monoid version of Kaluza's lemma: if a locally summable strictly positive
function `f : M → ℝ` with `f 1 = 1` has right-monotone Kaluza ratio, then the unique locally
summable solution `renewalSolution f` of the discrete renewal equation `f = δ₁ + f * g` is
nonnegative everywhere. It also derives the free-monoid and finite multi-index specializations.

## Main declarations

- `PaperLib.StronglyGradedMonoid.kaluzaRatio`, `PaperLib.StronglyGradedMonoid.kaluzaRatio_def`,
  `PaperLib.StronglyGradedMonoid.kaluzaRatio_one`,
  `PaperLib.StronglyGradedMonoid.kaluzaRatio_of_ne_one`,
  `PaperLib.StronglyGradedMonoid.kaluzaRatio_nonneg`,
  `PaperLib.StronglyGradedMonoid.kaluzaRatio_pos`,
  `PaperLib.StronglyGradedMonoid.eq_kaluzaRatio_mul_tsum_immediatePreds`: the predecessor ratio
  $r(w) = f(w) / \sum_{v \in P_w} f(v)$ ($w \neq 1$), $r(1) = 0$.
- `PaperLib.StronglyGradedMonoid.renewalSolution_nonneg_of_isRightMonotone_kaluzaRatio`: general
  monoid Kaluza lemma under `[HasTrivialLengthKernel M]` and `[HasGradeOneRightCancel M]`.
- `PaperLib.StronglyGradedMonoid.kaluzaRatio_freeMonoid_of_mul`,
  `PaperLib.StronglyGradedMonoid.renewalSolution_nonneg_freeMonoid`,
  `PaperLib.StronglyGradedMonoid.renewalSolution_nonneg_freeMonoid_of_finite`: free-monoid
  specialization for arbitrary and finite alphabets.
- `PaperLib.StronglyGradedMonoid.renewalSolution_nonneg_multiplicative_fin`,
  `PaperLib.StronglyGradedMonoid.renewalSolution_nonneg_fin_pi`: finite multi-index specialization
  on `Multiplicative (Fin d → ℕ)` and directly on `Fin d → ℕ`.

## References

* [T. Kaluza, *Über die Koeffizienten reziproker Potenzreihen*][kaluza_1928] (1928),
  Mathematische Zeitschrift, Springer, doi:10.1007/bf01181155.
* [W. Feller, *An Introduction to Probability Theory and Its Applications, Vol. 1*][feller_1968]
  (1968), Wiley.
* [J. Agler and J. E. McCarthy, *Pick Interpolation and Hilbert Function
  Spaces*][agler_mccarthy_2002] (2002), Graduate Studies in Mathematics 44, AMS,
  doi:10.1090/gsm/044.
-/

public section

namespace PaperLib.StronglyGradedMonoid

/-! ### Kaluza Predecessor Ratio -/

section KaluzaRatio

variable {M : Type*} [Monoid M] [StronglyGradedMonoid M]

/-- The Kaluza predecessor ratio of `f : M → ℝ`: equal to `0` at `1`, and to
`f w / ∑' v : immediatePreds w, f v.1` for `w ≠ 1`. -/
noncomputable def kaluzaRatio (f : M → ℝ) (w : M) : ℝ :=
  @ite _ (w = 1) (Classical.propDecidable _) 0 (f w / ∑' v : immediatePreds w, f v.1)

/-- Definitional unfolding of `StronglyGradedMonoid.kaluzaRatio`. -/
theorem kaluzaRatio_def (f : M → ℝ) (w : M) :
    kaluzaRatio f w =
      @ite _ (w = 1) (Classical.propDecidable _) 0 (f w / ∑' v : immediatePreds w, f v.1) := by rfl

/-- Evaluation of `kaluzaRatio` at `1`. -/
@[simp, grind =]
theorem kaluzaRatio_one (f : M → ℝ) : kaluzaRatio f 1 = 0 := by
  simp [kaluzaRatio]

/-- Evaluation of `kaluzaRatio` away from `1`. -/
@[simp, grind =]
theorem kaluzaRatio_of_ne_one (f : M → ℝ) {w : M} (hw : w ≠ 1) :
    kaluzaRatio f w = f w / ∑' v : immediatePreds w, f v.1 := by
  simp [kaluzaRatio, hw]

/-- Under trivial length kernel, if `f` is locally summable and strictly positive, then the sum of
`f` over `immediatePreds w` is strictly positive for every `w ≠ 1`. -/
theorem tsum_immediatePreds_pos [HasTrivialLengthKernel M] {f : M → ℝ}
    (hf : IsLocallySummable f) (hpos : ∀ w : M, 0 < f w) {w : M} (hw : w ≠ 1) :
    0 < ∑' v : immediatePreds w, f v.1 := by
  obtain ⟨v₀, hv₀⟩ := immediatePreds_nonempty_of_ne_one hw
  have hsum : Summable (fun v : immediatePreds w ↦ f v.1) := hf.summable_immediatePreds w
  have hle : f v₀ ≤ ∑' v : immediatePreds w, f v.1 :=
    hsum.le_tsum ⟨v₀, hv₀⟩ (fun v _ ↦ le_of_lt (hpos v.1))
  exact lt_of_lt_of_le (hpos v₀) hle

/-- Under trivial length kernel, if `f` is locally summable and strictly positive, then
`f w = kaluzaRatio f w * ∑' v : immediatePreds w, f v.1` for every `w ≠ 1`. -/
theorem eq_kaluzaRatio_mul_tsum_immediatePreds [HasTrivialLengthKernel M] {f : M → ℝ}
    (hf : IsLocallySummable f) (hpos : ∀ w : M, 0 < f w) {w : M} (hw : w ≠ 1) :
    f w = kaluzaRatio f w * ∑' v : immediatePreds w, f v.1 := by
  rw [kaluzaRatio_of_ne_one f hw,
    div_mul_cancel₀ _ (ne_of_gt (tsum_immediatePreds_pos hf hpos hw))]

/-- If `f` is locally summable and strictly positive, then `0 < kaluzaRatio f w` for `w ≠ 1`. -/
theorem kaluzaRatio_pos [HasTrivialLengthKernel M] {f : M → ℝ}
    (hf : IsLocallySummable f) (hpos : ∀ w : M, 0 < f w) {w : M} (hw : w ≠ 1) :
    0 < kaluzaRatio f w := by
  rw [kaluzaRatio_of_ne_one f hw]
  exact div_pos (hpos w) (tsum_immediatePreds_pos hf hpos hw)

/-- If `f` is locally summable and strictly positive, then `0 ≤ kaluzaRatio f w` for all `w`. -/
theorem kaluzaRatio_nonneg [HasTrivialLengthKernel M] {f : M → ℝ}
    (hf : IsLocallySummable f) (hpos : ∀ w : M, 0 < f w) (w : M) :
    0 ≤ kaluzaRatio f w := by
  by_cases hw : w = 1
  · subst hw; rw [kaluzaRatio_one]
  · exact le_of_lt (kaluzaRatio_pos hf hpos hw)

end KaluzaRatio

/-! ### Kaluza's Lemma for Strongly Graded Monoids -/

section MonoidKaluza

variable {M : Type*} [Monoid M] [StronglyGradedMonoid M]
  [HasTrivialLengthKernel M] [HasGradeOneRightCancel M]

/-- The set of pairs `(x, y)` whose product `x * y` is an immediate predecessor of `w`. -/
private def predMulPairs (w : M) : Set (M × M) :=
  {p : M × M | p.1 * p.2 ∈ immediatePreds w}

/-- Under `HasGradeOneRightCancel`, `Σ v : immediatePreds w, decompositions v.1` is equivalent to
`predMulPairs w`. -/
private def sigmaImmediatePredsDecompEquiv (w : M) :
    (Σ v : immediatePreds w, decompositions v.1) ≃ predMulPairs w where
  toFun q := ⟨q.2.1, by change q.2.1.1 * q.2.1.2 ∈ immediatePreds w; rw [q.2.2]; exact q.1.2⟩
  invFun p := ⟨⟨p.1.1 * p.1.2, p.2⟩, ⟨p.1, rfl⟩⟩
  left_inv := fun ⟨⟨v, hv⟩, ⟨⟨x, y⟩, hxy⟩⟩ ↦ by
    simp only [mem_decompositions_iff] at hxy
    subst hxy
    rfl
  right_inv := fun ⟨⟨x, y⟩, hp⟩ ↦ rfl

/-- Under `HasGradeOneRightCancel`, the triple index set
`Σ p : properDecompositions w, immediatePreds p.1.1` is equivalent to `predMulPairs w`. -/
private noncomputable def sigmaProperDecompPredEquiv (w : M) :
    (Σ p : properDecompositions w, immediatePreds p.1.1) ≃ predMulPairs w := by
  classical
  refine
    { toFun := fun ⟨⟨⟨u, y⟩, ⟨huy, _⟩⟩, ⟨x, hxu⟩⟩ ↦
        ⟨(x, y), ?_⟩
      invFun := fun ⟨⟨x, y⟩, hxy⟩ ↦
        let hex := (mul_mem_immediatePreds_iff_existsUnique_mul x y w).mp hxy
        let u := Classical.choose hex
        have hu : (u, y) ∈ decompositions w ∧ x ∈ immediatePreds u := (Classical.choose_spec hex).1
        ⟨⟨(u, y), ⟨hu.1, right_ne_of_mul_mem_immediatePreds hxy⟩⟩, ⟨x, hu.2⟩⟩
      left_inv := fun ⟨⟨⟨u, y⟩, ⟨huy, hyne⟩⟩, ⟨x, hxu⟩⟩ ↦ ?_
      right_inv := fun ⟨⟨x, y⟩, hxy⟩ ↦ rfl }
  · obtain ⟨a, ha, hax⟩ := hxu
    refine ⟨a, ha, ?_⟩
    rw [← mul_assoc, hax]
    exact huy
  · dsimp only
    have hxy : x * y ∈ immediatePreds w := by
      obtain ⟨a, ha, hax⟩ := hxu
      refine ⟨a, ha, ?_⟩
      rw [← mul_assoc, hax]
      exact huy
    have hspec := Classical.choose_spec ((mul_mem_immediatePreds_iff_existsUnique_mul x y w).mp hxy)
    have heq : Classical.choose ((mul_mem_immediatePreds_iff_existsUnique_mul x y w).mp hxy) = u :=
      (hspec.2 u ⟨huy, hxu⟩).symm
    cases heq
    rfl

/-- **Kaluza's Lemma for Strongly Graded Monoids**: Let `M` be a strongly graded monoid satisfying
trivial length kernel (`HasTrivialLengthKernel`) and grade-one right cancellation
(`HasGradeOneRightCancel`). If `f : M → ℝ` is locally summable, strictly positive, normalized by
`f 1 = 1`, and has right-monotone Kaluza ratio `kaluzaRatio f`, then the unique locally summable
solution `renewalSolution f` of `f = δ₁ + f * g` satisfies `0 ≤ renewalSolution f w` for all
`w : M`. -/
theorem renewalSolution_nonneg_of_isRightMonotone_kaluzaRatio {f : M → ℝ}
    (hf : IsLocallySummable f) (hf1 : f 1 = 1) (hpos : ∀ w : M, 0 < f w)
    (hmono : IsRightMonotone (kaluzaRatio f)) (w : M) :
    0 ≤ renewalSolution f w := by
  let g := renewalSolution f
  have hg_summ : IsLocallySummable g := isLocallySummable_renewalSolution hf hf1
  suffices h : ∀ n : ℕ, ∀ z : M, length z ≤ n → 0 ≤ g z by
    exact h (length w) w le_rfl
  intro n
  induction n with
  | zero =>
    intro z hz
    have hz1 : z = 1 := (length_eq_zero_iff z).mp (Nat.eq_zero_of_le_zero hz)
    subst hz1
    simp [g]
  | succ n ih =>
    intro z hz
    rcases Nat.lt_or_eq_of_le hz with hlt | heq
    · exact ih z (Nat.lt_succ_iff.mp hlt)
    · cases n with
      | zero =>
        have hlen1 : length z = 1 := heq
        change 0 ≤ renewalSolution f z
        rw [renewalSolution_of_length_one hf hf1 hlen1]
        exact le_of_lt (hpos z)
      | succ m =>
        have hz_len : length z = m + 2 := heq
        have hz_ne : z ≠ 1 := (length_pos_iff z).mp (by omega)
        have hz_ge2 : 2 ≤ length z := by omega
        have hg_nonneg : ∀ y : M, length y ≤ m + 1 → 0 ≤ g y := ih
        have hsum_preds : Summable (fun v : immediatePreds z ↦ f v.1) :=
          hf.summable_immediatePreds z
        have hfz : f z = ∑' v : immediatePreds z, kaluzaRatio f z * f v.1 := by
          rw [eq_kaluzaRatio_mul_tsum_immediatePreds hf hpos hz_ne, ← hsum_preds.tsum_mul_left]
        have hv_ne : ∀ v : immediatePreds z, v.1 ≠ 1 := fun v ↦
          ne_one_of_mem_immediatePreds_of_two_le_length hz_ge2 v.2
        have hfz_double : f z = ∑' v : immediatePreds z,
            ∑' p : decompositions v.1, kaluzaRatio f z * (f p.1.1 * g p.1.2) := by
          rw [hfz]
          refine tsum_congr fun v ↦ ?_
          rw [eq_gradedConv_renewalSolution_of_ne_one hf hf1 (hv_ne v), gradedConv_apply]
          exact ((hf.summable_gradedConv_terms hg_summ v.1).tsum_mul_left _).symm
        have hpair_len : ∀ p : predMulPairs z, length p.1.1 ≤ m + 1 ∧ length p.1.2 ≤ m + 1 := by
          intro p
          have hlt := length_add_one_of_mem_immediatePreds p.2
          rw [length_mul, hz_len] at hlt
          omega
        have hpair_nonneg : ∀ p : predMulPairs z, 0 ≤ f p.1.1 * g p.1.2 := fun p ↦
          mul_nonneg (le_of_lt (hpos p.1.1)) (hg_nonneg p.1.2 (hpair_len p).2)
        have hpair_summ : Summable (fun p : predMulPairs z ↦ f p.1.1 * g p.1.2) := by
          let ι : predMulPairs z →
              {u : M // length u ≤ m + 1} × {v : M // length v ≤ m + 1} :=
            fun p ↦ (⟨p.1.1, (hpair_len p).1⟩, ⟨p.1.2, (hpair_len p).2⟩)
          have hι : Function.Injective ι := fun p q hpq ↦
            Subtype.ext (Prod.ext (congrArg (fun t ↦ t.1.1) hpq) (congrArg (fun t ↦ t.2.1) hpq))
          have hprod : Summable (fun q : {u : M // length u ≤ m + 1} × {v : M // length v ≤ m + 1} ↦
              ‖f q.1.1‖ * ‖g q.2.1‖) :=
            (hf (m + 1)).mul_of_nonneg (hg_summ (m + 1)) (fun _ ↦ norm_nonneg _)
              (fun _ ↦ norm_nonneg _)
          have hdom := hprod.comp_injective hι
          refine hdom.of_nonneg_of_le hpair_nonneg fun p ↦ ?_
          simp only [Function.comp_apply, ι, Real.norm_eq_abs, abs_of_pos (hpos p.1.1),
            abs_of_nonneg (hg_nonneg p.1.2 (hpair_len p).2), le_rfl]
        have hpair_summ_left :
            Summable (fun p : predMulPairs z ↦ kaluzaRatio f z * (f p.1.1 * g p.1.2)) :=
          hpair_summ.mul_left (kaluzaRatio f z)
        have hfz_pair : f z = ∑' p : predMulPairs z, kaluzaRatio f z * (f p.1.1 * g p.1.2) := by
          rw [hfz_double]
          have hsig : Summable (fun q : Σ v : immediatePreds z, decompositions v.1 ↦
              kaluzaRatio f z * (f q.2.1.1 * g q.2.1.2)) :=
            (sigmaImmediatePredsDecompEquiv z).summable_iff.mpr hpair_summ_left
          rw [← hsig.tsum_sigma' fun v ↦
            (hf.summable_gradedConv_terms hg_summ v.1).mul_left (kaluzaRatio f z)]
          exact (sigmaImmediatePredsDecompEquiv z).tsum_eq
            (fun p : predMulPairs z ↦ kaluzaRatio f z * (f p.1.1 * g p.1.2))
        let uOf : predMulPairs z → M :=
          fun p ↦ ((sigmaProperDecompPredEquiv z).symm p).1.1.1
        have huOf_le : ∀ p : predMulPairs z, rightLE (uOf p) z := fun p ↦
          rightLE_of_mem_decompositions ((sigmaProperDecompPredEquiv z).symm p).1.2.1
        have hr_le : ∀ p : predMulPairs z, kaluzaRatio f (uOf p) ≤ kaluzaRatio f z := fun p ↦
          hmono (huOf_le p)
        have hproper_u_ne : ∀ p : properDecompositions z, p.1.1 ≠ 1 := by
          intro p hu1
          apply p.2.2
          have hp := p.2.1
          rwa [hu1, one_mul] at hp
        have hsub_double :
            (∑' p : properDecompositions z, f p.1.1 * g p.1.2) =
              ∑' p : properDecompositions z,
                ∑' x : immediatePreds p.1.1,
                  kaluzaRatio f p.1.1 * (f x.1 * g p.1.2) := by
          refine tsum_congr fun p ↦ ?_
          rw [eq_kaluzaRatio_mul_tsum_immediatePreds hf hpos (hproper_u_ne p), mul_assoc,
            ← (hf.summable_immediatePreds p.1.1).tsum_mul_right (g p.1.2),
            ← ((hf.summable_immediatePreds p.1.1).mul_right (g p.1.2)).tsum_mul_left
              (kaluzaRatio f p.1.1)]
        have hpair_summ_right :
            Summable (fun p : predMulPairs z ↦ kaluzaRatio f (uOf p) * (f p.1.1 * g p.1.2)) := by
          refine hpair_summ_left.of_nonneg_of_le (fun p ↦
            mul_nonneg (kaluzaRatio_nonneg hf hpos (uOf p)) (hpair_nonneg p)) (fun p ↦ ?_)
          exact mul_le_mul_of_nonneg_right (hr_le p) (hpair_nonneg p)
        have hsub_pair :
            (∑' p : properDecompositions z, f p.1.1 * g p.1.2) =
              ∑' p : predMulPairs z, kaluzaRatio f (uOf p) * (f p.1.1 * g p.1.2) := by
          rw [hsub_double]
          have hsig : Summable (fun q : Σ p : properDecompositions z,
              immediatePreds p.1.1 ↦
              kaluzaRatio f q.1.1.1 * (f q.2.1 * g q.1.1.2)) := by
            rw [← (sigmaProperDecompPredEquiv z).symm.summable_iff]
            have hfun : (fun p : predMulPairs z ↦
                kaluzaRatio f ((sigmaProperDecompPredEquiv z).symm p).1.1.1 *
                  (f ((sigmaProperDecompPredEquiv z).symm p).2.1 *
                    g ((sigmaProperDecompPredEquiv z).symm p).1.1.2)) =
                fun p : predMulPairs z ↦ kaluzaRatio f (uOf p) * (f p.1.1 * g p.1.2) := by
              funext p
              have hinv :
                  (sigmaProperDecompPredEquiv z) ((sigmaProperDecompPredEquiv z).symm p) = p :=
                (sigmaProperDecompPredEquiv z).apply_symm_apply p
              have h1 : ((sigmaProperDecompPredEquiv z).symm p).2.1 = p.1.1 :=
                congrArg (fun t : predMulPairs z ↦ t.1.1) hinv
              have h2 : ((sigmaProperDecompPredEquiv z).symm p).1.1.2 = p.1.2 :=
                congrArg (fun t : predMulPairs z ↦ t.1.2) hinv
              rw [h1, h2]
            change Summable (fun p : predMulPairs z ↦
                kaluzaRatio f ((sigmaProperDecompPredEquiv z).symm p).1.1.1 *
                  (f ((sigmaProperDecompPredEquiv z).symm p).2.1 *
                    g ((sigmaProperDecompPredEquiv z).symm p).1.1.2))
            rw [hfun]
            exact hpair_summ_right
          rw [← hsig.tsum_sigma' fun p ↦
            ((hf.summable_immediatePreds p.1.1).mul_right (g p.1.2)).mul_left
              (kaluzaRatio f p.1.1)]
          rw [← (sigmaProperDecompPredEquiv z).symm.tsum_eq]
          refine tsum_congr fun p ↦ ?_
          have hinv : (sigmaProperDecompPredEquiv z) ((sigmaProperDecompPredEquiv z).symm p) = p :=
            (sigmaProperDecompPredEquiv z).apply_symm_apply p
          have h1 : ((sigmaProperDecompPredEquiv z).symm p).2.1 = p.1.1 :=
            congrArg (fun t : predMulPairs z ↦ t.1.1) hinv
          have h2 : ((sigmaProperDecompPredEquiv z).symm p).1.1.2 = p.1.2 :=
            congrArg (fun t : predMulPairs z ↦ t.1.2) hinv
          change kaluzaRatio f (uOf p) *
            (f ((sigmaProperDecompPredEquiv z).symm p).2.1 *
              g ((sigmaProperDecompPredEquiv z).symm p).1.1.2) = _
          rw [h1, h2]
        change 0 ≤ renewalSolution f z
        rw [renewalSolution_eq_sub hf hf1 hz_ne, hfz_pair, hsub_pair,
          ← hpair_summ_left.tsum_sub hpair_summ_right]
        refine tsum_nonneg fun p ↦ ?_
        have hdiff : 0 ≤ (kaluzaRatio f z - kaluzaRatio f (uOf p)) * (f p.1.1 * g p.1.2) :=
          mul_nonneg (sub_nonneg.mpr (hr_le p)) (hpair_nonneg p)
        linarith

end MonoidKaluza

/-! ### Specializations to Free Monoids and Multi-Indices -/

section FreeMonoidKaluza

variable {A : Type*}

/-- In `FreeMonoid A`, the Kaluza ratio at `FreeMonoid.of a * v` simplifies to
`f (FreeMonoid.of a * v) / f v`. -/
theorem kaluzaRatio_freeMonoid_of_mul (f : FreeMonoid A → ℝ) (a : A) (v : FreeMonoid A) :
    kaluzaRatio f (FreeMonoid.of a * v) = f (FreeMonoid.of a * v) / f v := by
  have hne : FreeMonoid.of a * v ≠ 1 := by
    intro h
    have := congrArg length h
    simp at this
  rw [kaluzaRatio_of_ne_one f hne]
  congr 1
  have hsing : immediatePreds (FreeMonoid.of a * v) = {v} :=
    immediatePreds_freeMonoid_of_mul a v
  rw [tsum_eq_single (⟨v, by rw [hsing]; rfl⟩ : immediatePreds (FreeMonoid.of a * v))]
  rintro ⟨u, hu⟩ hne'
  exfalso
  apply hne'
  apply Subtype.ext
  rw [hsing, Set.mem_singleton_iff] at hu
  exact hu

/-- **Kaluza's Lemma for Free Monoids**: Let `f : FreeMonoid A → ℝ` be locally summable, strictly
positive, and normalized by `f 1 = 1`. If
`f (FreeMonoid.of a * v) / f v ≤`
`f (FreeMonoid.of a * v * FreeMonoid.of b) / f (v * FreeMonoid.of b)`
for all `a, b : A` and `v : FreeMonoid A`, then `0 ≤ renewalSolution f w` for all `w`. -/
theorem renewalSolution_nonneg_freeMonoid {f : FreeMonoid A → ℝ}
    (hf : IsLocallySummable f) (hf1 : f 1 = 1) (hpos : ∀ w : FreeMonoid A, 0 < f w)
    (hstep : ∀ (a b : A) (v : FreeMonoid A),
      f (FreeMonoid.of a * v) / f v ≤
        f (FreeMonoid.of a * v * FreeMonoid.of b) / f (v * FreeMonoid.of b))
    (w : FreeMonoid A) : 0 ≤ renewalSolution f w := by
  refine renewalSolution_nonneg_of_isRightMonotone_kaluzaRatio hf hf1 hpos ?_ w
  rw [isRightMonotone_iff_of_nonneg (kaluzaRatio f) (kaluzaRatio_one f)
    (fun x _ ↦ kaluzaRatio_nonneg hf hpos x)]
  intro x y v hx hy
  obtain ⟨a, rfl⟩ := (length_freeMonoid_eq_one_iff x).mp hx
  obtain ⟨b, rfl⟩ := (length_freeMonoid_eq_one_iff y).mp hy
  rw [kaluzaRatio_freeMonoid_of_mul, mul_assoc, kaluzaRatio_freeMonoid_of_mul, ← mul_assoc]
  exact hstep a b v

/-- Specialization of `renewalSolution_nonneg_freeMonoid` to finite alphabets `A`, where local
summability holds automatically. -/
theorem renewalSolution_nonneg_freeMonoid_of_finite [Finite A] {f : FreeMonoid A → ℝ}
    (hf1 : f 1 = 1) (hpos : ∀ w : FreeMonoid A, 0 < f w)
    (hstep : ∀ (a b : A) (v : FreeMonoid A),
      f (FreeMonoid.of a * v) / f v ≤
        f (FreeMonoid.of a * v * FreeMonoid.of b) / f (v * FreeMonoid.of b))
    (w : FreeMonoid A) : 0 ≤ renewalSolution f w :=
  renewalSolution_nonneg_freeMonoid (isLocallySummable_freeMonoid_of_finite f) hf1 hpos hstep w

end FreeMonoidKaluza

section MultiIndexKaluza

variable {d : ℕ}

/-- Explicit predecessor sum formula for `kaluzaRatio` on `Multiplicative (Fin d → ℕ)`: for
`α ≠ 1`, `∑' β : immediatePreds α, f β.1 = ∑ i : Fin d with 0 < (Multiplicative.toAdd α) i, ...`. -/
theorem tsum_immediatePreds_multiplicative_fin (f : Multiplicative (Fin d → ℕ) → ℝ)
    (α : Multiplicative (Fin d → ℕ)) :
    (∑' β : immediatePreds α, f β.1) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ 0 < (Multiplicative.toAdd α) i),
        f (Multiplicative.ofAdd
          (Function.update (Multiplicative.toAdd α) i ((Multiplicative.toAdd α) i - 1))) := by
  classical
  let S : Finset (Fin d) :=
    Finset.univ.filter (fun i : Fin d ↦ 0 < (Multiplicative.toAdd α) i)
  let φ : S → immediatePreds α := fun i ↦
    ⟨Multiplicative.ofAdd
      (Function.update (Multiplicative.toAdd α) i.1 ((Multiplicative.toAdd α) i.1 - 1)),
     (mem_immediatePreds_multiplicative_fin_iff α _).mpr
       ⟨i.1, (Finset.mem_filter.mp i.2).2, rfl⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hfun : Function.update (Multiplicative.toAdd α) i.1 ((Multiplicative.toAdd α) i.1 - 1) =
          Function.update (Multiplicative.toAdd α) j.1 ((Multiplicative.toAdd α) j.1 - 1) :=
        Multiplicative.ofAdd.injective (congrArg Subtype.val hij)
      apply Subtype.ext
      by_contra hne
      have heval := congrFun hfun i.1
      rw [Function.update_self, Function.update_of_ne hne] at heval
      have hi_pos : 0 < (Multiplicative.toAdd α) i.1 := (Finset.mem_filter.mp i.2).2
      omega
    · rintro ⟨β, hβ⟩
      obtain ⟨i, hi, hupd⟩ := (mem_immediatePreds_multiplicative_fin_iff α β).mp hβ
      refine ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩, ?_⟩
      apply Subtype.ext
      apply Multiplicative.toAdd.injective
      exact hupd.symm
  let e : S ≃ immediatePreds α := Equiv.ofBijective φ hbij
  rw [← e.tsum_eq, tsum_fintype, Finset.univ_eq_attach]
  exact Finset.sum_attach S fun i ↦
    f (Multiplicative.ofAdd
      (Function.update (Multiplicative.toAdd α) i ((Multiplicative.toAdd α) i - 1)))

/-- **Kaluza's Lemma for Finite Multi-Indices** on `Multiplicative (Fin d → ℕ)`: if `f` is
strictly positive with `f 1 = 1` and `kaluzaRatio f` is monotone with respect to the
componentwise partial order `≤` on `Fin d → ℕ`, then `0 ≤ renewalSolution f α` for all `α`. -/
theorem renewalSolution_nonneg_multiplicative_fin {f : Multiplicative (Fin d → ℕ) → ℝ}
    (hf1 : f 1 = 1) (hpos : ∀ α : Multiplicative (Fin d → ℕ), 0 < f α)
    (hmono : ∀ α β : Multiplicative (Fin d → ℕ),
      Multiplicative.toAdd α ≤ Multiplicative.toAdd β → kaluzaRatio f α ≤ kaluzaRatio f β)
    (α : Multiplicative (Fin d → ℕ)) :
    0 ≤ renewalSolution f α := by
  refine renewalSolution_nonneg_of_isRightMonotone_kaluzaRatio
    (isLocallySummable_multiplicative_fin f) hf1 hpos ?_ α
  intro β γ hle
  exact hmono β γ ((rightLE_multiplicative_fin_iff β γ).mp hle)

/-- Multi-index formulation of Kaluza's Lemma directly on functions `c : (Fin d → ℕ) → ℝ`. -/
theorem renewalSolution_nonneg_fin_pi {c : (Fin d → ℕ) → ℝ}
    (hc0 : c 0 = 1) (hpos : ∀ α : Fin d → ℕ, 0 < c α)
    (hmono : ∀ α β : Fin d → ℕ, α ≤ β →
      kaluzaRatio (c ∘ Multiplicative.toAdd) (Multiplicative.ofAdd α) ≤
        kaluzaRatio (c ∘ Multiplicative.toAdd) (Multiplicative.ofAdd β))
    (α : Fin d → ℕ) :
    0 ≤ renewalSolution (c ∘ Multiplicative.toAdd) (Multiplicative.ofAdd α) := by
  refine renewalSolution_nonneg_multiplicative_fin (f := c ∘ Multiplicative.toAdd)
    (by simpa using hc0) (fun β ↦ hpos (Multiplicative.toAdd β)) (fun β γ hle ↦ ?_)
    (Multiplicative.ofAdd α)
  exact hmono (Multiplicative.toAdd β) (Multiplicative.toAdd γ) hle

end MultiIndexKaluza

end PaperLib.StronglyGradedMonoid
