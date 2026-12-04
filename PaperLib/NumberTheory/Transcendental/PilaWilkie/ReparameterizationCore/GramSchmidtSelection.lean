module

public import PaperLib.Analysis.AnalyticOMinimality.SmoothCell
public import PaperLib.NumberTheory.Transcendental.PilaWilkie.ReparameterizationCore.Defs

import PaperLib.Analysis.AnalyticOMinimality.PiecewiseSmooth
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Greedy Gram–Schmidt Definable Selection and Blow-Up Dimension Drop

Core analytic and o-minimal lemmas for the multivariate Yomdin–Gromov $C^r$ reparameterization
induction over an arbitrary o-minimal structure `D : Real.OMinimalStructure` on $\mathbb{R}$,
proved under standard Lean axioms.

## Main results

- `PaperLib.Real.exists_greedy_gramSchmidt_basis`: pure linear-algebraic greedy Gram–Schmidt
  spanning bound with constant $3^d$.
- `PaperLib.Real.OMinimalStructure.exists_definable_greedy_selection`: definable greedy selector
  functions in $(0, 1)$ for fiberwise bounded definable families of curves.
- `PaperLib.Real.OMinimalStructure.hasFiberDimLe_blowup_locus`: definability and fiber-dimension
  drop for the horizontal derivative blow-up locus.

## References

- Y. Yomdin, *Volume growth and entropy*, Israel J. Math. 57 (1987), no. 3, 285–300.
- M. Gromov, *Entropy, homology and semialgebraic geometry*, Séminaire Bourbaki, vol. 1985/86,
  Astérisque 145–146 (1987), 225–240.
- J. Pila and A. J. Wilkie, *The rational points of a definable set*, Duke Math. J. 133 (2006),
  no. 3, 591–616.
- L. van den Dries, *Tame Topology and o-Minimal Structures*, London Math. Soc. Lecture Note Ser.
  248, Cambridge Univ. Press, 1998.
-/

public section

open Real Set Filter Topology
open Real.OMinimalStructure

namespace PaperLib.Real

private lemma partialDeriv_eq {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    partialDeriv i f x = deriv (fun t : ℝ ↦ f (Function.update x i t)) (x i) := rfl

private lemma update_append_natAdd {p n : ℕ} (w : Fin p → ℝ) (y : Fin n → ℝ) (k : Fin n) (t : ℝ) :
    Function.update (Fin.append w y) (Fin.natAdd p k) t =
      Fin.append w (Function.update y k t) := by
  ext q; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) q
  · simp [Function.update_of_ne (show Fin.castAdd n a ≠ Fin.natAdd p k from fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega)]
  · by_cases hbk : b = k
    · subst hbk; simp
    · simp [Function.update_of_ne (show Fin.natAdd p b ≠ Fin.natAdd p k from fun h ↦ hbk <| by
        ext; have := congrArg Fin.val h; simp at this; omega), Function.update_of_ne hbk]

/-! ### Section 1: Pure Linear-Algebraic Greedy Gram–Schmidt Spanning Bound -/

private noncomputable def toEuc {d : ℕ} (v : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm v

private lemma inner_toEuc {d : ℕ} (u v : Fin d → ℝ) :
    @inner ℝ _ _ (toEuc u) (toEuc v) = ∑ i : Fin d, u i * v i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [toEuc, mul_comm]

private lemma norm_sq_toEuc {d : ℕ} (u : Fin d → ℝ) : ‖toEuc u‖ ^ 2 = ∑ i : Fin d, (u i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toEuc]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma toEuc_sub_sum {d s : ℕ} (y : Fin d → ℝ) (c : Fin s → ℝ) (vs : Fin s → Fin d → ℝ) :
    toEuc (fun i ↦ y i - ∑ j : Fin s, c j * vs j i) =
      toEuc y - ∑ j : Fin s, c j • toEuc (vs j) := by
  ext i; simp [toEuc]

private lemma mem_span_range_iff_coeff {d s : ℕ} (vs : Fin s → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ Submodule.span ℝ (range vs) ↔ ∃ c : Fin s → ℝ, x = ∑ j : Fin s, c j • vs j := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨c, h⟩ ↦ ⟨c, h.symm⟩, fun ⟨c, h⟩ ↦ ⟨c, h.symm⟩⟩

private lemma norm_sq_sub_proj_le {d : ℕ} (K : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    [K.HasOrthogonalProjection] (x y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ K) :
    ‖x - K.starProjection x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have ho : @inner ℝ _ _ (x - K.starProjection x) (K.starProjection x - y) = 0 := by
    rw [real_inner_comm]
    exact K.sub_starProjection_mem_orthogonal x _ (K.sub_mem (K.starProjection_apply_mem x) hy)
  rw [show x - y = (x - K.starProjection x) + (K.starProjection x - y) by abel,
    norm_add_sq_real, ho]; nlinarith [sq_nonneg ‖K.starProjection x - y‖]

private lemma exists_greedy_step_euclid {d s : ℕ} {S : Set (Fin d → ℝ)} (hne : S.Nonempty)
    (hbdd : ∃ B : ℝ, ∀ w ∈ S, ∀ i : Fin d, |w i| ≤ B) (vs : Fin s → (Fin d → ℝ)) :
    ∃ w ∈ S, ∀ y ∈ S, ∀ c : Fin s → ℝ, ∃ c' : Fin s → ℝ,
      ∑ i : Fin d, (y i - ∑ j : Fin s, c' j * vs j i) ^ 2 ≤
        4 * ∑ i : Fin d, (w i - ∑ j : Fin s, c j * vs j i) ^ 2 := by
  classical
  let V := Submodule.span ℝ (range fun j : Fin s ↦ toEuc (vs j))
  have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
  let distSq : (Fin d → ℝ) → ℝ := fun y ↦ ‖toEuc y - V.starProjection (toEuc y)‖ ^ 2
  have hmin : ∀ y (c : Fin s → ℝ), distSq y ≤ ∑ i : Fin d, (y i - ∑ j : Fin s, c j * vs j i) ^ 2 :=
    fun y c ↦ by
      rw [← norm_sq_toEuc, toEuc_sub_sum]
      exact norm_sq_sub_proj_le V (toEuc y) _ ((mem_span_range_iff_coeff _ _).mpr ⟨c, rfl⟩)
  have hach : ∀ y, ∃ c' : Fin s → ℝ, ∑ i : Fin d, (y i - ∑ j : Fin s, c' j * vs j i) ^ 2 =
      distSq y := fun y ↦ by
    obtain ⟨c', hc'⟩ := (mem_span_range_iff_coeff _ _).mp (V.starProjection_apply_mem (toEuc y))
    exact ⟨c', by rw [← norm_sq_toEuc, toEuc_sub_sum, ← hc']⟩
  obtain ⟨B, hB⟩ := hbdd
  have hDbdd : BddAbove (distSq '' S) := ⟨(d : ℝ) * (max B 0) ^ 2, by
    rintro _ ⟨y, hyS, rfl⟩; refine (hmin y 0).trans ?_
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
    exact (Finset.sum_le_sum (g := fun _ ↦ (max B 0) ^ 2) fun i _ ↦ by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (y i), le_max_right B 0])
        ((hB y hyS i).trans (le_max_left B 0))).trans_eq (by simp)⟩
  let M : ℝ := sSup (distSq '' S)
  have hM_ge : ∀ y ∈ S, distSq y ≤ M := fun y hy ↦ le_csSup hDbdd ⟨y, hy, rfl⟩
  by_cases hM0 : M = 0
  · obtain ⟨w0, hw0⟩ := hne
    exact ⟨w0, hw0, fun y hy c ↦ let ⟨c', hc'⟩ := hach y; ⟨c', by
      linarith [hM0 ▸ hM_ge y hy, Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
        sq_nonneg (w0 i - ∑ j : Fin s, c j * vs j i)]⟩⟩
  · have hM_pos : 0 < M := let ⟨y0, hy0⟩ := hne
      lt_of_le_of_ne (le_trans (sq_nonneg _) (hM_ge y0 hy0)) (Ne.symm hM0)
    obtain ⟨_, ⟨w, hwS, rfl⟩, hgt⟩ :=
      exists_lt_of_lt_csSup (hne.image distSq) (by linarith : M / 4 < M)
    exact ⟨w, hwS, fun y hy c ↦ let ⟨c', hc'⟩ := hach y; ⟨c', by linarith [hM_ge y hy, hmin w c]⟩⟩

/-- **Pure linear-algebraic greedy Gram–Schmidt spanning bound**: if `w_sel : Fin d → (Fin d → ℝ)`
is chosen greedily inside `S ⊆ ℝ^d` so that at each step `s : Fin d`, the squared Euclidean distance
from `w_sel s` to $\mathrm{span}\{w_{\mathrm{sel}}(j) : j < s\}$ is at least $1/4$ of the squared
distance from every $y \in S$, then for every $w \in S$ and every $z \in \mathbb{R}^d$,
$|\langle w, z \rangle| \le 3^d \sum_{s < d} |\langle w_{\mathrm{sel}}(s), z \rangle|$. -/
theorem exists_greedy_gramSchmidt_basis (d : ℕ) {S : Set (Fin d → ℝ)}
    {w_sel : Fin d → (Fin d → ℝ)} (hw_mem : ∀ s : Fin d, w_sel s ∈ S)
    (hgreedy : ∀ (s : Fin d) (y : Fin d → ℝ), y ∈ S → ∀ c : Fin s → ℝ, ∃ c' : Fin s → ℝ,
      ∑ i : Fin d, (y i - ∑ j : Fin s, c' j * w_sel ⟨j.1, j.2.trans s.2⟩ i) ^ 2 ≤
        4 * ∑ i : Fin d, (w_sel s i - ∑ j : Fin s, c j * w_sel ⟨j.1, j.2.trans s.2⟩ i) ^ 2) :
    ∀ w ∈ S, ∀ z : Fin d → ℝ,
      |∑ i : Fin d, w i * z i| ≤
        (3 : ℝ) ^ d * ∑ s : Fin d, |∑ i : Fin d, w_sel s i * z i| := by
  classical
  let E := EuclideanSpace ℝ (Fin d); let v : Fin d → E := fun s ↦ toEuc (w_sel s)
  let V : (k : ℕ) → k ≤ d → Submodule ℝ E := fun k hk ↦
    Submodule.span ℝ (range fun j : Fin k ↦ v ⟨j.1, lt_of_lt_of_le j.2 hk⟩)
  have hproj : ∀ (k : ℕ) (hk : k ≤ d), (V k hk).HasOrthogonalProjection :=
    fun _ _ ↦ Submodule.HasOrthogonalProjection.ofCompleteSpace _
  let proj : (k : ℕ) → (hk : k ≤ d) → E → E := fun k hk x ↦ (V k hk).starProjection x
  let u : Fin d → E := fun s ↦ v s - proj s.1 s.2.le (v s)
  have hu_in_V : ∀ (s : Fin d) k hk, s.1 < k → u s ∈ V k hk := fun s k hk hlt ↦
    Submodule.sub_mem _ (Submodule.subset_span ⟨⟨s.1, hlt⟩, rfl⟩)
      (Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨⟨j.1, j.2.trans hlt⟩, rfl⟩)
        ((V s.1 s.2.le).starProjection_apply_mem (v s)))
  have hgn : ∀ (s : Fin d) y, y ∈ S → ‖toEuc y - proj s.1 s.2.le (toEuc y)‖ ≤ 2 * ‖u s‖ :=
    fun s y hyS ↦ by
      obtain ⟨c, hc⟩ := (mem_span_range_iff_coeff _ _).mp
        ((V s.1 s.2.le).starProjection_apply_mem _)
      obtain ⟨c', hc'⟩ := hgreedy s y hyS c
      have h1 := norm_sq_sub_proj_le (V s.1 s.2.le) (toEuc y) _
        ((mem_span_range_iff_coeff _ _).mpr ⟨c', rfl⟩)
      rw [← toEuc_sub_sum, norm_sq_toEuc] at h1
      have h3 : ‖u s‖ ^ 2 = ∑ i : Fin d,
          (w_sel s i - ∑ j : Fin s.1, c j * w_sel ⟨j.1, j.2.trans s.2⟩ i) ^ 2 := by
        rw [show u s = toEuc (w_sel s) - ∑ j : Fin s.1, c j • toEuc (w_sel ⟨j.1, j.2.trans s.2⟩)
          by simpa only [u, v, proj] using congrArg (v s - ·) hc, ← toEuc_sub_sum, norm_sq_toEuc]
      exact le_of_sq_le_sq (by nlinarith) (by positivity)
  have hib : ∀ y ∈ S, ∀ s : Fin d, |@inner ℝ _ _ (toEuc y) (u s)| ≤ 2 * ‖u s‖ ^ 2 := fun y hyS s ↦
    by
      rw [show @inner ℝ _ _ (toEuc y) (u s) =
          @inner ℝ _ _ (toEuc y - proj s.1 s.2.le (toEuc y)) (u s) by
        rw [inner_sub_left, real_inner_comm, (V s.1 s.2.le).sub_starProjection_mem_orthogonal (v s)
          _ ((V s.1 s.2.le).starProjection_apply_mem _), sub_zero]]
      linarith [abs_real_inner_le_norm (toEuc y - proj s.1 s.2.le (toEuc y)) (u s),
        mul_le_mul_of_nonneg_right (hgn s y hyS) (norm_nonneg (u s))]
  have hS_sub : ∀ y ∈ S, toEuc y ∈ V d le_rfl := fun y hyS ↦ by
    by_cases hall : ∀ s : Fin d, u s ≠ 0
    · have hu_orth : Pairwise fun s₁ s₂ : Fin d ↦ @inner ℝ _ _ (u s₁) (u s₂) = 0 :=
        fun s₁ s₂ hne ↦ (lt_or_gt_of_ne hne).elim
          (fun h ↦ (V s₂.1 s₂.2.le).sub_starProjection_mem_orthogonal _ _
            (hu_in_V s₁ s₂.1 s₂.2.le h))
          (fun h ↦ by
            dsimp only; rw [real_inner_comm]
            exact (V s₁.1 s₁.2.le).sub_starProjection_mem_orthogonal _ _
              (hu_in_V s₂ s₁.1 s₁.2.le h))
      have h1 : d ≤ Module.finrank ℝ (V d le_rfl) :=
        (show d = Module.finrank ℝ (Submodule.span ℝ (range u)) by simpa using
          (finrank_span_eq_card (linearIndependent_of_ne_zero_of_inner_eq_zero hall hu_orth)).symm
          ).trans_le (Submodule.finrank_mono (Submodule.span_le.mpr
            (by rintro _ ⟨s, rfl⟩; exact hu_in_V s d le_rfl s.2)))
      have h2 : Module.finrank ℝ (V d le_rfl) ≤ d := by
        simpa [E, finrank_euclideanSpace_fin] using Submodule.finrank_le (V d le_rfl)
      rw [Submodule.eq_top_of_finrank_eq (S := V d le_rfl)
        (by simpa [E, finrank_euclideanSpace_fin] using le_antisymm h2 h1)]; trivial
    · push Not at hall; obtain ⟨s, hs⟩ := hall
      have h0 := hgn s y hyS; rw [hs, norm_zero, mul_zero] at h0
      rw [sub_eq_zero.mp (norm_le_zero_iff.mp h0)]
      exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨⟨j.1, j.2.trans s.2⟩, rfl⟩)
        ((V s.1 s.2.le).starProjection_apply_mem (toEuc y))
  have hsolve : ∀ (k : ℕ) (hk : k ≤ d) (x : E) (A : ℝ), 0 ≤ A → x ∈ V k hk →
      (∀ s : Fin k, |@inner ℝ _ _ x (u ⟨s.1, lt_of_lt_of_le s.2 hk⟩)| ≤
        A * ‖u ⟨s.1, lt_of_lt_of_le s.2 hk⟩‖ ^ 2) →
      ∃ c : Fin k → ℝ, (∀ j : Fin k, |c j| ≤ A * (3 : ℝ) ^ (k - 1 - j.1)) ∧
        x = ∑ j : Fin k, c j • v ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := by
    intro k; induction k with
    | zero =>
      exact fun _ _ _ _ hx _ ↦ ⟨Fin.elim0, fun j ↦ j.elim0, by simp_all [V, range_eq_empty]⟩
    | succ k ih =>
      intro hk x A hA hx hxb
      let sL : Fin d := ⟨k, hk⟩; have hkd : k ≤ d := Nat.le_of_succ_le hk
      let cL : ℝ := if u sL = 0 then 0 else @inner ℝ _ _ x (u sL) / ‖u sL‖ ^ 2
      have hcL : |cL| ≤ A := by
        by_cases h0 : u sL = 0
        · simp [cL, h0, hA]
        · have hpos : 0 < ‖u sL‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h0)
          simp only [cL, h0, ↓reduceIte, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
          exact hxb (Fin.last k)
      let x' : E := x - cL • v sL
      have hx'V : x' ∈ V k hkd := by
        obtain ⟨a, ha⟩ := (mem_span_range_iff_coeff _ _).mp hx; let α := a (Fin.last k) - cL
        let y : E := (∑ j : Fin k, a j.castSucc • v ⟨j.1, j.2.trans hk⟩) + α • proj k hkd (v sL)
        have hyV : y ∈ V k hkd := Submodule.add_mem _
          ((mem_span_range_iff_coeff _ _).mpr ⟨fun j ↦ a j.castSucc, rfl⟩)
          (Submodule.smul_mem _ _ ((V k hkd).starProjection_apply_mem (v sL)))
        have hdec : x' = y + α • u sL := by
          simp only [x', ha, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, y, u, sL, α,
            sub_smul, smul_sub]; abel
        by_cases h0 : u sL = 0
        · rw [hdec, h0, smul_zero, add_zero]; exact hyV
        · have hpos : 0 < ‖u sL‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h0)
          have hvu : @inner ℝ _ _ (v sL) (u sL) = ‖u sL‖ ^ 2 := by
            rw [show v sL = proj k hkd (v sL) + u sL by simp [u, sL], inner_add_left,
              (V k hkd).sub_starProjection_mem_orthogonal (v sL) _
                ((V k hkd).starProjection_apply_mem _), zero_add, real_inner_self_eq_norm_sq]
          have hα0 : α = 0 := by
            have := congrArg (fun z ↦ @inner ℝ _ _ z (u sL)) hdec
            rw [show @inner ℝ _ _ x' (u sL) = 0 by simp only [x', cL, h0, ↓reduceIte,
                inner_sub_left, real_inner_smul_left, hvu, div_mul_cancel₀ _ hpos.ne', sub_self],
              inner_add_left, (V k hkd).sub_starProjection_mem_orthogonal (v sL) y hyV, zero_add,
              real_inner_smul_left, real_inner_self_eq_norm_sq] at this
            exact (mul_eq_zero.mp this.symm).resolve_right hpos.ne'
          rw [hdec, hα0, zero_smul, add_zero]; exact hyV
      obtain ⟨c', hc'bd, hc'eq⟩ := ih hkd x' (3 * A) (by linarith) hx'V fun s ↦ by
        have h1 := hxb s.castSucc; simp only [Fin.val_castSucc] at h1
        rw [show @inner ℝ _ _ x' (u ⟨s.1, s.2.trans hk⟩) = @inner ℝ _ _ x (u ⟨s.1, s.2.trans hk⟩)
          - cL * @inner ℝ _ _ (v sL) (u ⟨s.1, s.2.trans hk⟩) by
            simp [x', inner_sub_left, real_inner_smul_left]]
        have h3 := abs_mul cL _ ▸ mul_le_mul hcL (hib (w_sel sL) (hw_mem sL) ⟨s.1, s.2.trans hk⟩)
          (abs_nonneg _) hA
        linarith [abs_sub (@inner ℝ _ _ x (u ⟨s.1, s.2.trans hk⟩))
          (cL * @inner ℝ _ _ (v sL) (u ⟨s.1, s.2.trans hk⟩))]
      refine ⟨Fin.snoc c' cL, fun j ↦ Fin.lastCases (by simpa using hcL) (fun i ↦ by
          simp only [Fin.snoc_castSucc, Fin.val_castSucc]
          rw [show k + 1 - 1 - i.1 = (k - 1 - i.1) + 1 by omega, pow_succ]; linarith [hc'bd i]) j,
        by simp only [Fin.sum_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc, Fin.val_castSucc,
          Fin.val_last]; rw [← hc'eq]; simp [x', sL]⟩
  intro w hwS z
  obtain ⟨c, hc_bd', hw_eq⟩ := hsolve d le_rfl (toEuc w) 2 (by norm_num) (hS_sub w hwS) (hib w hwS)
  rw [show ∑ i : Fin d, w i * z i = ∑ k : Fin d, c k * (∑ i : Fin d, w_sel k i * z i) by
    rw [← inner_toEuc, hw_eq, sum_inner]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_smul_left, inner_toEuc]]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
    rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _); have hklt := k.2
    have h2 : (3 : ℝ) ^ (d - 1 - k.1) ≤ (3 : ℝ) ^ (d - 1) := pow_le_pow_right₀ (by norm_num)
      (by omega)
    have h3 : (3 : ℝ) ^ d = 3 * (3 : ℝ) ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
    nlinarith [hc_bd' k, pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (d - 1)])).trans_eq
    (Finset.mul_sum _ _ _).symm

/-! ### Section 2: Definable Greedy Selection in an O-Minimal Structure -/

namespace OMinimalStructure

private lemma splitLeft_eq {p n : ℕ} (z : Fin (p + n) → ℝ) (i : Fin p) :
    splitLeft z i = z (Fin.castAdd n i) := rfl

private lemma splitRight_eq {p n : ℕ} (z : Fin (p + n) → ℝ) (i : Fin n) :
    splitRight z i = z (Fin.natAdd p i) := rfl

private lemma isDefinableFun_sum_fin {D : OMinimalStructure} {n k : ℕ} {U : Set (Fin n → ℝ)}
    (hU : D.IsDefinable U) (f : Fin k → (Fin n → ℝ) → ℝ)
    (hf : ∀ i : Fin k, D.IsDefinableFun U (f i)) :
    D.IsDefinableFun U (fun x ↦ ∑ i : Fin k, f i x) := by
  induction k with
  | zero => simpa using IsDefinableFun.const hU 0
  | succ k ih =>
    exact ((ih (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc)).add (hf (Fin.last k))).congr
      fun _ _ ↦ by simp [Fin.sum_univ_castSucc]

private lemma isDefinable_Ioo_coord {D : OMinimalStructure} {n : ℕ} (i : Fin n) :
    D.IsDefinable {x : Fin n → ℝ | x i ∈ Ioo (0 : ℝ) 1} :=
  ((IsDefinable.const_lt_coord D 0 i).inter (IsDefinable.coord_lt_const D i 1)).of_eq (by ext; simp)

private lemma exists_definable_greedy_prefix (D : OMinimalStructure) {N d : ℕ}
    {U : Set (Fin N → ℝ)} (hU : D.IsDefinable U) {w : (Fin (N + 1) → ℝ) → (Fin d → ℝ)}
    (hw : D.IsDefinableMap
      {z : Fin (N + 1) → ℝ | Fin.init z ∈ U ∧ z (Fin.last N) ∈ Ioo (0 : ℝ) 1} w)
    (hbdd : ∀ x ∈ U, ∃ B : ℝ, ∀ v ∈ Ioo (0 : ℝ) 1, ∀ i : Fin d, |w (Fin.snoc x v) i| ≤ B) :
    ∀ k : ℕ, ∃ v_sel : Fin k → (Fin N → ℝ) → ℝ, (∀ s : Fin k, D.IsDefinableFun U (v_sel s)) ∧
      (∀ x ∈ U, ∀ s : Fin k, v_sel s x ∈ Ioo (0 : ℝ) 1) ∧
      (∀ x ∈ U, ∀ (s : Fin k), ∀ v' ∈ Ioo (0 : ℝ) 1, ∀ c : Fin s → ℝ, ∃ c' : Fin s → ℝ,
        ∑ i : Fin d, (w (Fin.snoc x v') i -
            ∑ j : Fin s, c' j * w (Fin.snoc x (v_sel ⟨j.1, j.2.trans s.2⟩ x)) i) ^ 2 ≤
          4 * ∑ i : Fin d, (w (Fin.snoc x (v_sel s x)) i -
            ∑ j : Fin s, c j * w (Fin.snoc x (v_sel ⟨j.1, j.2.trans s.2⟩ x)) i) ^ 2) := by
  intro k; induction k with
  | zero => exact ⟨Fin.elim0, fun s ↦ s.elim0, fun _ _ s ↦ s.elim0, fun _ _ s ↦ s.elim0⟩
  | succ k ih =>
    obtain ⟨v_prev, hv_def, hv_mem, hv_greedy⟩ := ih
    let M3 := (((N + 1) + 1) + k) + k
    let pZ : (Fin M3 → ℝ) → (Fin (N + 1) → ℝ) := fun u ↦ splitLeft (splitLeft (splitLeft u))
    let pV' : (Fin M3 → ℝ) → ℝ := fun u ↦ (splitLeft (splitLeft u)) (Fin.last (N + 1))
    let iZ : Fin (N + 1) → Fin M3 := fun a ↦ Fin.castAdd k (Fin.castAdd k (Fin.castAdd 1 a))
    let iV' : Fin M3 := Fin.castAdd k (Fin.castAdd k (Fin.last (N + 1)))
    let E3 : Set (Fin M3 → ℝ) :=
      {u | (Fin.init (pZ u) ∈ U ∧ pZ u (Fin.last N) ∈ Ioo (0 : ℝ) 1) ∧ pV' u ∈ Ioo (0 : ℝ) 1}
    have hE3 : D.IsDefinable E3 :=
      ((hw.1.preimage_coord iZ).inter (isDefinable_Ioo_coord iV')).of_eq (by ext; rfl)
    have hX : D.IsDefinableMap E3 (fun u ↦ Fin.init (pZ u)) :=
      ⟨hE3, fun b ↦ (IsDefinableFun.proj hE3 (iZ b.castSucc)).congr fun _ _ ↦ rfl⟩
    let wp : Fin k → (Fin M3 → ℝ) → Fin d → ℝ :=
      fun j u ↦ w (Fin.snoc (Fin.init (pZ u)) (v_prev j (Fin.init (pZ u))))
    have hWp : ∀ j i, D.IsDefinableFun E3 (fun u ↦ wp j u i) := fun j i ↦
      (hw.2 i).comp_map ⟨hE3, fun a ↦ Fin.lastCases
        (((hv_def j).comp_map hX fun _ hu ↦ hu.1.1).congr fun _ _ ↦ by simp)
        (fun b ↦ (hX.2 b).congr fun _ _ ↦ by simp only [Fin.snoc_castSucc]) a⟩
        fun _ hu ↦ ⟨by simpa using hu.1.1, by simpa using hv_mem _ hu.1.1 j⟩
    have hSq : ∀ (fw : Fin d → (Fin M3 → ℝ) → ℝ) (fc : Fin k → (Fin M3 → ℝ) → ℝ),
        (∀ i, D.IsDefinableFun E3 (fw i)) → (∀ j, D.IsDefinableFun E3 (fc j)) →
        D.IsDefinableFun E3 (fun u ↦ ∑ i : Fin d, (fw i u - ∑ j : Fin k, fc j u * wp j u i) ^ 2) :=
      fun _ _ hfw hfc ↦ isDefinableFun_sum_fin hE3 _ fun i ↦
        have ht := (hfw i).sub (isDefinableFun_sum_fin hE3 _ fun j ↦ (hfc j).mul (hWp j i))
        (ht.mul ht).congr fun _ _ ↦ (sq _).symm
    let lhs3 : (Fin M3 → ℝ) → ℝ := fun u ↦ ∑ i : Fin d,
      (w (Fin.snoc (Fin.init (pZ u)) (pV' u)) i - ∑ j : Fin k, splitRight u j * wp j u i) ^ 2
    let rhs3 : (Fin M3 → ℝ) → ℝ := fun u ↦ 4 * ∑ i : Fin d,
      (w (pZ u) i - ∑ j : Fin k, splitRight (splitLeft u) j * wp j u i) ^ 2
    have hlhs3 : D.IsDefinableFun E3 lhs3 := hSq _ _ (fun i ↦ (hw.2 i).comp_map
      (f := fun u ↦ Fin.snoc (Fin.init (pZ u)) (pV' u))
      ⟨hE3, fun a ↦ Fin.lastCases ((IsDefinableFun.proj hE3 iV').congr fun _ _ ↦ by
        simp [pV', splitLeft_eq, iV']) (fun b ↦ (hX.2 b).congr fun _ _ ↦ by
        simp only [Fin.snoc_castSucc]) a⟩ fun _ hu ↦ ⟨by simpa using hu.1.1, by simpa using hu.2⟩)
      fun j ↦ IsDefinableFun.proj hE3 (Fin.natAdd (((N + 1) + 1) + k) j)
    have hrhs3 : D.IsDefinableFun E3 rhs3 := (IsDefinableFun.const hE3 4).mul (hSq _ _ (fun i ↦
      (hw.2 i).comp_map ⟨hE3, fun a ↦ IsDefinableFun.proj hE3 (iZ a)⟩ fun _ hu ↦ hu.1)
      fun j ↦ IsDefinableFun.proj hE3 (Fin.castAdd k (Fin.natAdd ((N + 1) + 1) j)))
    let A : Set (Fin (N + 1) → ℝ) := {z | Fin.init z ∈ U ∧ z (Fin.last N) ∈ Ioo (0 : ℝ) 1} ∩
      {z | ∀ v' : ℝ, Fin.snoc z v' ∈ {u1 : Fin ((N + 1) + 1) → ℝ |
        u1 (Fin.last (N + 1)) ∈ Ioo (0 : ℝ) 1 → ∀ c : Fin k → ℝ, ∃ c' : Fin k → ℝ,
          Fin.append (Fin.append u1 c) c' ∈ {u | u ∈ E3 ∧ lhs3 u ≤ rhs3 u}}}
    have hA : D.IsDefinable A := hw.1.inter (((isDefinable_Ioo_coord (Fin.last (N + 1))).compl.union
      (IsDefinable.le_fun hlhs3 hrhs3).exists_append.forall_append).of_eq
      (by ext; simp [imp_iff_not_or])).forall_snoc
    have hA_iff : ∀ (x : Fin N → ℝ) (v : ℝ),
        Fin.snoc x v ∈ A ↔ x ∈ U ∧ v ∈ Ioo (0 : ℝ) 1 ∧
          ∀ v' ∈ Ioo (0 : ℝ) 1, ∀ c : Fin k → ℝ, ∃ c' : Fin k → ℝ,
            ∑ i : Fin d, (w (Fin.snoc x v') i -
                ∑ j : Fin k, c' j * w (Fin.snoc x (v_prev j x)) i) ^ 2 ≤
              4 * ∑ i : Fin d, (w (Fin.snoc x v) i -
                ∑ j : Fin k, c j * w (Fin.snoc x (v_prev j x)) i) ^ 2 := fun x v ↦ by
      have hz : ∀ v' c c', pZ (Fin.append (Fin.append (Fin.snoc (Fin.snoc x v) v') c) c') =
          Fin.snoc x v := fun v' _ _ ↦ by
        simp only [pZ, splitLeft_append]; ext a; exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) v' _ a
      have hv' : ∀ v' c c', pV' (Fin.append (Fin.append (Fin.snoc (Fin.snoc x v) v') c) c') =
          v' := fun _ _ _ ↦ by simp [pV', splitLeft_append]
      simp only [A, E3, lhs3, rhs3, wp, mem_inter_iff, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
      refine ⟨fun ⟨⟨hxU, hvI⟩, h⟩ ↦ ⟨hxU, hvI, fun v' hv'I c ↦ ?_⟩,
        fun ⟨hxU, hvI, h⟩ ↦ ⟨⟨hxU, hvI⟩, fun v' hv'I c ↦ ?_⟩⟩
      · obtain ⟨c', _, hle⟩ := h v' hv'I c
        rw [hz, hv', splitLeft_append, splitRight_append, splitRight_append, Fin.init_snoc] at hle
        exact ⟨c', hle⟩
      · obtain ⟨c', hle⟩ := h v' hv'I c
        refine ⟨c', by rw [hz, hv', Fin.init_snoc, Fin.snoc_last]; exact ⟨⟨hxU, hvI⟩, hv'I⟩, ?_⟩
        rwa [hz, hv', splitLeft_append, splitRight_append, splitRight_append, Fin.init_snoc]
    obtain ⟨v_new, hv_new_def, hv_new_spec⟩ := exists_definableFun_skolem hA
    have hv_new_A : ∀ x ∈ U, Fin.snoc x (v_new x) ∈ A := fun x hxU ↦ hv_new_spec x <| by
      obtain ⟨B, hB⟩ := hbdd x hxU
      obtain ⟨_, ⟨v0, hv0I, rfl⟩, hv0_g⟩ := exists_greedy_step_euclid
        (S := (fun v : ℝ ↦ w (Fin.snoc x v)) '' Ioo (0 : ℝ) 1)
        ⟨w (Fin.snoc x (1 / 2)), 1 / 2, by norm_num, rfl⟩
        ⟨B, by rintro _ ⟨v, hv, rfl⟩ i; exact hB v hv i⟩ (fun j ↦ w (Fin.snoc x (v_prev j x)))
      exact ⟨v0, (hA_iff x v0).mpr ⟨hxU, hv0I, fun v' hv'I c ↦ hv0_g _ ⟨v', hv'I, rfl⟩ c⟩⟩
    refine ⟨Fin.snoc v_prev v_new, fun s ↦ Fin.lastCases
        (by simpa only [Fin.snoc_last] using hv_new_def.mono hU (subset_univ U))
        (fun j ↦ by simpa only [Fin.snoc_castSucc] using hv_def j) s,
      fun x hxU s ↦ Fin.lastCases
        (by simpa only [Fin.snoc_last] using ((hA_iff x (v_new x)).mp (hv_new_A x hxU)).2.1)
        (fun j ↦ by simpa only [Fin.snoc_castSucc] using hv_mem x hxU j) s,
      fun x hxU s ↦ Fin.lastCases (fun v' hv'I c ↦ ?_) (fun j v' hv'I c ↦ ?_) s⟩
    · obtain ⟨c', hle⟩ := ((hA_iff x (v_new x)).mp (hv_new_A x hxU)).2.2 v' hv'I c; refine ⟨c', ?_⟩
      simp only [Fin.snoc_last, show ∀ r : Fin (Fin.last k : Fin (k + 1)).1,
        Fin.snoc (α := fun _ ↦ (Fin N → ℝ) → ℝ) v_prev v_new ⟨r.1, r.2.trans (Fin.last k).2⟩ =
          v_prev r from fun r ↦ Fin.snoc_castSucc (α := fun _ ↦ (Fin N → ℝ) → ℝ) v_new v_prev r]
      exact hle
    · obtain ⟨c', hle⟩ := hv_greedy x hxU j v' hv'I c; refine ⟨c', ?_⟩
      simp only [Fin.snoc_castSucc, show ∀ r : Fin j.castSucc.1,
        Fin.snoc (α := fun _ ↦ (Fin N → ℝ) → ℝ) v_prev v_new ⟨r.1, r.2.trans j.castSucc.2⟩ =
          v_prev ⟨r.1, r.2.trans j.2⟩ from fun r ↦
        Fin.snoc_castSucc (α := fun _ ↦ (Fin N → ℝ) → ℝ) v_new v_prev ⟨r.1, r.2.trans j.2⟩]
      exact hle

/-- **Definable greedy Gram–Schmidt selection**: given a `D`-definable family of fiberwise bounded
curves $w(x, v) : (0, 1) \to \mathbb{R}^d$ over a `D`-definable domain $U \subseteq \mathbb{R}^N$,
there exist $d$ `D`-definable selector functions $v_0^*, \dots, v_{d-1}^* : U \to (0, 1)$ such that
for every $x \in U$, $v \in (0, 1)$, and $z \in \mathbb{R}^d$,
$|\langle w(x, v), z \rangle| \le 3^d \sum_{s < d} |\langle w(x, v_s^*(x)), z \rangle|$. -/
theorem exists_definable_greedy_selection (D : OMinimalStructure) {N d : ℕ}
    {U : Set (Fin N → ℝ)} (hU : D.IsDefinable U) {w : (Fin (N + 1) → ℝ) → (Fin d → ℝ)}
    (hw : D.IsDefinableMap
      {z : Fin (N + 1) → ℝ | Fin.init z ∈ U ∧ z (Fin.last N) ∈ Ioo (0 : ℝ) 1} w)
    (hbdd : ∀ x ∈ U, ∃ B : ℝ, ∀ v ∈ Ioo (0 : ℝ) 1, ∀ i : Fin d, |w (Fin.snoc x v) i| ≤ B) :
    ∃ v_sel : Fin d → (Fin N → ℝ) → ℝ, (∀ s : Fin d, D.IsDefinableFun U (v_sel s)) ∧
      (∀ x ∈ U, ∀ s : Fin d, v_sel s x ∈ Ioo (0 : ℝ) 1) ∧
      (∀ x ∈ U, ∀ v ∈ Ioo (0 : ℝ) 1, ∀ z : Fin d → ℝ,
        |∑ i : Fin d, w (Fin.snoc x v) i * z i| ≤
          (3 : ℝ) ^ d * ∑ s : Fin d, |∑ i : Fin d, w (Fin.snoc x (v_sel s x)) i * z i|) :=
  let ⟨v_sel, hv_def, hv_mem, hv_greedy⟩ := exists_definable_greedy_prefix D hU hw hbdd d
  ⟨v_sel, hv_def, hv_mem, fun x hxU v hvI z ↦
    exists_greedy_gramSchmidt_basis d (S := (fun t : ℝ ↦ w (Fin.snoc x t)) '' Ioo 0 1)
      (w_sel := fun s ↦ w (Fin.snoc x (v_sel s x)))
      (fun s ↦ ⟨v_sel s x, hv_mem x hxU s, rfl⟩)
      (fun s _ ⟨v', hv'I, hv'eq⟩ c ↦ hv'eq ▸ hv_greedy x hxU s v' hv'I c)
      (w (Fin.snoc x v)) ⟨v, hvI, rfl⟩ z⟩

/-! ### Section 3: Blow-Up Locus Dimension Drop -/

private lemma isDefinable_Icc_coord {D : OMinimalStructure} {n : ℕ} (a b : ℝ) (i : Fin n) :
    D.IsDefinable {x : Fin n → ℝ | x i ∈ Icc a b} :=
  ((IsDefinable.const_le_coord D a i).inter (IsDefinable.coord_le_const D i b)).of_eq (by ext; simp)

private lemma isOpen_fiber_prod_cube {p n : ℕ} (P : Set (Fin p → ℝ)) (w : Fin p → ℝ) :
    IsOpen {y : Fin n → ℝ | Fin.append w y ∈
      {z | splitLeft z ∈ P ∧ splitRight z ∈ posUnitCube n}} := by
  by_cases hw : w ∈ P
  · rw [show {y | Fin.append w y ∈ _} = posUnitCube n by ext; simp [hw]]; exact isOpen_posUnitCube n
  · simp [hw]

private lemma update_snoc_castSucc {d : ℕ} (u : Fin d → ℝ) (v : ℝ) (i : Fin d) (s : ℝ) :
    Function.update (Fin.snoc (α := fun _ ↦ ℝ) u v) i.castSucc s =
      Fin.snoc (Function.update u i s) v := by
  ext k; refine Fin.lastCases (by simp [Function.update_of_ne (Fin.castSucc_ne_last i).symm])
    (fun b ↦ by by_cases h : b = i
                · subst h; simp
                · simp [Function.update_of_ne h,
                    Function.update_of_ne ((Fin.castSucc_injective d).ne h)]) k

private lemma isDefinable_exists_bound_Ioo {D : OMinimalStructure} {m k : ℕ}
    {U : Set (Fin m → ℝ)} (hU : D.IsDefinable U) {f : Fin k → (Fin (m + 1) → ℝ) → ℝ}
    (hf : ∀ i : Fin k, D.IsDefinableFun
      {z : Fin (m + 1) → ℝ | Fin.init z ∈ U ∧ z (Fin.last m) ∈ Ioo (0 : ℝ) 1} (f i)) :
    D.IsDefinable {x : Fin m → ℝ | x ∈ U ∧
      ∃ M : ℝ, ∀ v ∈ Ioo (0 : ℝ) 1, ∀ i : Fin k, |f i (Fin.snoc x v)| ≤ M} := by
  let E : Set (Fin ((m + 1) + 1) → ℝ) :=
    {a | Fin.init (Fin.init a) ∈ U ∧ a (Fin.last (m + 1)) ∈ Ioo (0 : ℝ) 1}
  have hE : D.IsDefinable E :=
    hU.preimage_init.preimage_init.inter (isDefinable_Ioo_coord (Fin.last (m + 1)))
  let toDom : (Fin ((m + 1) + 1) → ℝ) → (Fin (m + 1) → ℝ) :=
    fun a ↦ Fin.snoc (Fin.init (Fin.init a)) (a (Fin.last (m + 1)))
  have htoDom : D.IsDefinableMap E toDom := ⟨hE, fun j ↦ Fin.lastCases
    ((IsDefinableFun.proj hE (Fin.last (m + 1))).congr fun _ _ ↦ by simp [toDom])
    (fun b ↦ (IsDefinableFun.proj hE b.castSucc.castSucc).congr fun _ _ ↦ by
      simp [toDom, Fin.init]) j⟩
  have himp : D.IsDefinable {a : Fin ((m + 1) + 1) → ℝ | a (Fin.last (m + 1)) ∈ Ioo (0 : ℝ) 1 →
      a ∈ E ∧ ∀ i : Fin k, |f i (toDom a)| ≤ a (Fin.last m).castSucc} :=
    ((isDefinable_Ioo_coord (Fin.last (m + 1))).compl.union (hE.inter (IsDefinable.iInter_fin
      fun i ↦ IsDefinable.le_fun (((hf i).comp_map htoDom fun _ ha ↦
        ⟨by simpa [toDom] using ha.1, by simpa [toDom] using ha.2⟩).abs)
        (IsDefinableFun.proj hE (Fin.last m).castSucc)))).of_eq (Set.ext fun _ ↦ by
      simp only [mem_union, mem_compl_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq, imp_iff_not_or]
      exact ⟨fun h ↦ h.imp_right fun ⟨haE, h'⟩ ↦ ⟨haE, fun i ↦ (h' i).2⟩,
        fun h ↦ h.imp_right fun ⟨haE, h'⟩ ↦ ⟨haE, fun i ↦ ⟨haE, h' i⟩⟩⟩)
  refine (hU.inter himp.forall_snoc.exists_snoc).of_eq (Set.ext fun _ ↦ ?_)
  simp only [E, toDom, mem_inter_iff, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last,
    Fin.snoc_castSucc]
  exact ⟨fun ⟨hx, M, hM⟩ ↦ ⟨hx, M, fun v hv i ↦ (hM v hv).2 i⟩,
    fun ⟨hx, M, hM⟩ ↦ ⟨hx, M, fun v hv ↦ ⟨⟨hx, hv⟩, hM v hv⟩⟩⟩

private lemma exists_delta_subset_or_disjoint_zero {S : Set ℝ}
    (hS : S.IsFiniteUnionOfPointsAndIntervals) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, Ioo (0 : ℝ) δ ⊆ S ∨ Disjoint (Ioo (0 : ℝ) δ) S := by
  classical
  obtain ⟨P, ℐ, hPfin, hℐfin, hℐopen, rfl⟩ := hS
  by_cases hhit : ∃ I ∈ ℐ, ∀ δ ∈ Ioo (0 : ℝ) 1, (Ioo (0 : ℝ) δ ∩ I).Nonempty
  · obtain ⟨I, hI, h⟩ := hhit
    have hord : I.OrdConnected := by
      rcases Set.isOpenIntervalOrRay_iff.mp (hℐopen I hI) with
        rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> infer_instance
    obtain ⟨b, hbIoo, hbI⟩ := h (1 / 2) (by norm_num)
    refine ⟨b, ⟨hbIoo.1, hbIoo.2.trans (by norm_num)⟩, Or.inl fun t ht ↦ Or.inr
      (Set.mem_sUnion.mpr ⟨I, hI, let ⟨_, haIoo, haI⟩ := h t ⟨ht.1, ht.2.trans
        (hbIoo.2.trans (by norm_num))⟩; hord.out haI hbI ⟨haIoo.2.le, ht.2.le⟩⟩)⟩
  · push Not at hhit
    choose δI hδI hdisjI using fun I : hℐfin.toFinset ↦ hhit I.1 (hℐfin.mem_toFinset.mp I.2)
    let Sδ : Finset ℝ := insert (1 / 2) ((hPfin.toFinset.filter (0 < ·)) ∪ Finset.univ.image δI)
    let δ : ℝ := Sδ.min' (Finset.insert_nonempty _ _); have hδ_pos : 0 < δ := by
      rcases Finset.mem_insert.mp (Sδ.min'_mem (Finset.insert_nonempty _ _)) with h | h
      · dsimp only [δ]; linarith
      · rcases Finset.mem_union.mp h with hP | hℐ
        · exact (Finset.mem_filter.mp hP).2
        · obtain ⟨I, _, hEq⟩ := Finset.mem_image.mp hℐ; dsimp only [δ]; exact hEq ▸ (hδI I).1
    refine ⟨δ, ⟨hδ_pos, (Sδ.min'_le _ (Finset.mem_insert_self _ _)).trans_lt (by norm_num)⟩,
      Or.inr (Set.disjoint_left.mpr fun t ht hmem ↦ hmem.elim (fun htP ↦ not_le_of_gt ht.2
        (Sδ.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hPfin.mem_toFinset.mpr htP, ht.1⟩))))) fun ⟨I, hI, htI⟩ ↦
        let I' : hℐfin.toFinset := ⟨I, hℐfin.mem_toFinset.mpr hI⟩
        Set.notMem_empty t ((hdisjI I') ▸ ⟨⟨ht.1, ht.2.trans_le (Sδ.min'_le _
          (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ I')))))⟩, htI⟩))⟩

private lemma exists_end_blowup_of_unbounded_definable {D : OMinimalStructure} {φ : ℝ → ℝ}
    (hφ_def : D.IsDefinableFun {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1} (fun x ↦ φ (x 0)))
    (hφ_cont : ContinuousOn φ (Ioo (0 : ℝ) 1)) (hunb : ¬ ∃ M : ℝ, ∀ v ∈ Ioo (0 : ℝ) 1, |φ v| ≤ M) :
    ∃ (s fl : Bool), ∀ M : ℝ, ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) δ,
      M < (if s then (1 : ℝ) else -1) * φ (if fl then 1 - v else v) := by
  by_contra hnone; push Not at hnone
  have hdom := isDefinable_Ioo_coord (D := D) (n := 1) 0
  choose Mb δb hδbI hδb using (show ∀ p : Bool × Bool, ∃ (M δ : ℝ), δ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ v ∈ Ioo (0 : ℝ) δ, (if p.1 then (1 : ℝ) else -1) * φ (if p.2 then 1 - v else v) ≤ M
    from fun ⟨s, fl⟩ ↦ by
      obtain ⟨M, hM⟩ := hnone s fl
      have hψ : D.IsDefinableFun {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1}
          (fun x ↦ (if s then (1 : ℝ) else -1) * φ (if fl then 1 - x 0 else x 0)) :=
        (IsDefinableFun.const hdom _).mul (hφ_def.comp_map
          (f := fun x : Fin 1 → ℝ ↦ ![if fl then 1 - x 0 else x 0])
          ⟨hdom, fun i ↦ by fin_cases i; cases fl
                            · exact IsDefinableFun.proj hdom 0
                            · exact (IsDefinableFun.const hdom 1).sub (IsDefinableFun.proj hdom 0)⟩
          fun _ hx ↦ by cases fl <;> dsimp <;> constructor <;> linarith [hx.1, hx.2])
      obtain ⟨δ, hδI, hsub | hdisj⟩ := exists_delta_subset_or_disjoint_zero (by
        simpa using (IsDefinable.lt_fun (IsDefinableFun.const hdom M)
          hψ).isFiniteUnionOfPointsAndIntervals_fin_one)
      · obtain ⟨_, hv, hle⟩ := hM δ hδI
        exact (not_lt.mpr hle (by cases s <;> simpa using (hsub hv).2)).elim
      · exact ⟨M, δ, hδI, fun _ hv ↦ not_lt.mp fun hgt ↦ Set.disjoint_left.mp hdisj hv
          ⟨⟨hv.1, hv.2.trans hδI.2⟩, by cases s <;> simpa using hgt⟩⟩)
  let δS := Finset.univ.image δb; let δ0 : ℝ := δS.min' (Finset.univ_nonempty.image _) / 2
  have hδ0_pos : 0 < δ0 := by
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (δS.min'_mem (Finset.univ_nonempty.image _))
    dsimp only [δ0]; linarith [hp ▸ (hδbI p).1]
  have hδ0_lt : ∀ p, δ0 < δb p := fun p ↦ by
    have := δS.min'_le (δb p) (Finset.mem_image_of_mem _ (Finset.mem_univ p))
    dsimp only [δ0] at hδ0_pos ⊢; linarith
  obtain ⟨Mmid, hMmid⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ_cont.mono
    fun _ (hv : _ ∈ Icc δ0 (1 - δ0)) ↦ ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  let MS := Finset.univ.image fun p ↦ |Mb p|
  let B : ℝ := max Mmid (MS.max' (Finset.univ_nonempty.image _))
  have hB : ∀ p, Mb p ≤ B := fun p ↦ (le_abs_self _).trans ((MS.le_max' |Mb p|
    (Finset.mem_image_of_mem _ (Finset.mem_univ p))).trans (le_max_right _ _))
  refine hunb ⟨B, fun v hv ↦ ?_⟩
  by_cases hvL : v < δ0
  · have h1 := hδb (true, false) v ⟨hv.1, hvL.trans (hδ0_lt _)⟩
    have h2 := hδb (false, false) v ⟨hv.1, hvL.trans (hδ0_lt _)⟩
    simp only [↓reduceIte, Bool.false_eq_true, one_mul] at h1 h2
    exact abs_le.mpr ⟨by linarith [hB (false, false)], by linarith [hB (true, false)]⟩
  · by_cases hvR : 1 - δ0 < v
    · have h3 := hδb (true, true) (1 - v) ⟨by linarith [hv.2], by linarith [hδ0_lt (true, true)]⟩
      have h4 := hδb (false, true) (1 - v) ⟨by linarith [hv.2], by linarith [hδ0_lt (false, true)]⟩
      simp only [↓reduceIte, Bool.false_eq_true, one_mul, sub_sub_cancel] at h3 h4
      exact abs_le.mpr ⟨by linarith [hB (false, true)], by linarith [hB (true, true)]⟩
    · exact (Real.norm_eq_abs _ ▸ hMmid v ⟨not_lt.mp hvL, not_lt.mp hvR⟩).trans (le_max_left _ _)

private lemma isClosed_Icc_forall_ge {a b c : ℝ} {f : ℕ → ℝ → ℝ} (k : ℕ)
    (hcont : ∀ n : ℕ, ContinuousOn (f n) (Icc a b)) :
    IsClosed {t : ℝ | t ∈ Icc a b ∧ ∀ n ≥ k, c ≤ f n t} := by
  rw [show {t : ℝ | t ∈ Icc a b ∧ ∀ n ≥ k, c ≤ f n t} =
      Icc a b ∩ ⋂ n : ℕ, ⋂ (_ : k ≤ n), (Icc a b ∩ f n ⁻¹' Set.Ici c) by
    ext; simp only [mem_inter_iff, mem_iInter, mem_preimage, mem_Ici, mem_ofPred_eq]
    exact ⟨fun ⟨ht, h⟩ ↦ ⟨ht, fun n hn ↦ ⟨ht, h n hn⟩⟩, fun ⟨ht, h⟩ ↦ ⟨ht, fun n hn ↦ (h n hn).2⟩⟩]
  exact isClosed_Icc.inter (isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
    (hcont n).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)

private lemma false_of_bounded_and_deriv_tendsto_atTop {a b C : ℝ} (hab : a < b) {F Φ : ℝ → ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc a b, ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s ↦ F s v) (Φ t v) t)
    (hcont : ∀ v ∈ Ioo (0 : ℝ) 1, ContinuousOn (fun t ↦ Φ t v) (Icc a b))
    (hbdd : ∀ t ∈ Icc a b, ∀ v ∈ Ioo (0 : ℝ) 1, |F t v| ≤ C)
    (hblow : ∀ t ∈ Icc a b, ∀ M : ℝ, ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) δ, M < Φ t v) :
    False := by
  let vseq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hvI : ∀ n, vseq n ∈ Ioo (0 : ℝ) 1 := fun _ ↦
    ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  have hseq : ∀ t ∈ Icc a b, ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, M < Φ t (vseq n) := fun t ht M ↦ by
    obtain ⟨δ, hδI, hδ⟩ := hblow t ht M; obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, fun n hn ↦ hδ (vseq n) ⟨(hvI n).1, (div_lt_iff₀ (by positivity)).mpr ?_⟩⟩
    have h1 : 1 / δ < (n : ℝ) + 2 := lt_of_lt_of_le hN (by exact_mod_cast le_trans hn (by omega))
    rwa [div_lt_iff₀ hδI.1, mul_comm] at h1
  let K : ℕ → Set ℝ := fun k ↦ {t | t ∈ Icc a b ∧ ∀ n ≥ k, 0 ≤ Φ t (vseq n)}
  obtain ⟨k₀, t₀, ht₀⟩ : ∃ k₀ : ℕ, (interior (K k₀)).Nonempty := by
    by_contra hno; push Not at hno
    obtain ⟨t, ht_o, ht_i⟩ := (dense_iInter_of_isOpen_nat
      (fun k ↦ (isClosed_Icc_forall_ge k fun n ↦ hcont (vseq n) (hvI n)).isOpen_compl) fun k ↦ by
        rw [dense_iff_closure_eq, closure_compl, hno k, Set.compl_empty]).inter_open_nonempty
      (Ioo a b) isOpen_Ioo ⟨(a + b) / 2, by constructor <;> linarith⟩
    obtain ⟨N, hN⟩ := hseq t ⟨ht_o.1.le, ht_o.2.le⟩ 0
    exact (Set.mem_iInter.mp ht_i N) ⟨⟨ht_o.1.le, ht_o.2.le⟩, fun n hn ↦ (hN n hn).le⟩
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior t₀ ht₀
  let a' := t₀ - r / 2; let b' := t₀ + r / 2; have ha'b' : a' < b' := by dsimp [a', b']; linarith
  have hsub_K : Icc a' b' ⊆ K k₀ := fun _ ht ↦ interior_subset (hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [a', b'] at ht; constructor <;> linarith [ht.1, ht.2]))
  let M : ℝ := (4 * |C| + 4) / (b' - a')
  let A : ℕ → Set ℝ := fun N ↦ {t | t ∈ Icc a' b' ∧ ∀ n ≥ N + k₀, M ≤ Φ t (vseq n)}
  have hA_un : (⋃ N : ℕ, A N) = Icc a' b' := by
    ext t; simp only [Set.mem_iUnion, A, mem_ofPred_eq]; exact ⟨fun ⟨_, ht, _⟩ ↦ ht, fun ht ↦
      let ⟨N, hN⟩ := hseq t (hsub_K ht).1 M; ⟨N, ht, fun n hn ↦ (hN n (by omega)).le⟩⟩
  obtain ⟨N₀, hN₀⟩ := ((hA_un ▸ MeasureTheory.tendsto_measure_iUnion_atTop
      (μ := MeasureTheory.volume) (show Monotone A from fun _ _ hle _ ht ↦
        ⟨ht.1, fun n hn ↦ ht.2 n (by omega)⟩)).eventually (Ioi_mem_nhds (by
          rw [Real.volume_Icc]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith) :
          ENNReal.ofReal ((b' - a') / 2) < MeasureTheory.volume (Icc a' b')))).exists
  let n₀ := N₀ + k₀; have hA_sub : A N₀ ⊆ Icc a' b' := fun _ ht ↦ ht.1
  have hvf : MeasureTheory.volume (A N₀) ≠ ⊤ := (lt_of_le_of_lt
    (MeasureTheory.measure_mono hA_sub) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  have hvr : (b' - a') / 2 < (MeasureTheory.volume (A N₀)).toReal :=
    ENNReal.toReal_ofReal (by linarith : 0 ≤ (b' - a') / 2) ▸
      (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hvf).mpr hN₀
  have hcn := (hcont (vseq n₀) (hvI n₀)).mono fun _ ht ↦ (hsub_K ht).1
  have hup : ∫ t in a'..b', Φ t (vseq n₀) ≤ 2 * |C| := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
        rw [Set.uIcc_of_le ha'b'.le] at ht; exact hderiv t (hsub_K ht).1 (vseq n₀) (hvI n₀))
      (hcn.intervalIntegrable_of_Icc ha'b'.le)]
    linarith [(abs_le.mp (hbdd b' (hsub_K ⟨ha'b'.le, le_rfl⟩).1 (vseq n₀) (hvI n₀))).2,
      (abs_le.mp (hbdd a' (hsub_K ⟨le_rfl, ha'b'.le⟩).1 (vseq n₀) (hvI n₀))).1, le_abs_self C]
  have hlo : (MeasureTheory.volume (A N₀)).toReal * M ≤ ∫ t in a'..b', Φ t (vseq n₀) := by
    rw [intervalIntegral.integral_of_le ha'b'.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have h1 := MeasureTheory.setIntegral_mono_set (μ := MeasureTheory.volume) hcn.integrableOn_Icc
      ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall
        fun t ht ↦ (hsub_K ht).2 n₀ (Nat.le_add_left k₀ N₀))) (Filter.Eventually.of_forall hA_sub)
    have h2 := MeasureTheory.setIntegral_mono_on (MeasureTheory.integrableOn_const hvf)
      (hcn.integrableOn_Icc.mono_set hA_sub) (isClosed_Icc_forall_ge n₀ fun n ↦
        (hcont (vseq n) (hvI n)).mono fun _ ht ↦ (hsub_K ht).1).measurableSet
      fun t ht ↦ ht.2 n₀ le_rfl
    linarith [show ∫ _ in A N₀, M = (MeasureTheory.volume (A N₀)).toReal * M by
      simp [MeasureTheory.measureReal_def]]
  linarith [mul_lt_mul_of_pos_right hvr (by positivity : 0 < M),
    show ((b' - a') / 2) * M = 2 * |C| + 2 by
      dsimp only [M]; field_simp [(sub_pos.mpr ha'b').ne']; ring]

private lemma blowup_slice_contradiction {D : OMinimalStructure} {a₀ b₀ C : ℝ} (ha₀b₀ : a₀ < b₀)
    {F Φ : ℝ → ℝ → ℝ}
    (hF_deriv : ∀ t ∈ Icc a₀ b₀, ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s ↦ F s v) (Φ t v) t)
    (hΦ_cont_t : ∀ v ∈ Ioo (0 : ℝ) 1, ContinuousOn (fun t ↦ Φ t v) (Icc a₀ b₀))
    (hΦ_cont_v : ∀ t ∈ Icc a₀ b₀, ContinuousOn (fun v ↦ Φ t v) (Ioo (0 : ℝ) 1))
    (hF_bdd : ∀ t ∈ Icc a₀ b₀, ∀ v ∈ Ioo (0 : ℝ) 1, |F t v| ≤ C) (hΦ_def2 : D.IsDefinableFun
      {z : Fin 2 → ℝ | z 0 ∈ Icc a₀ b₀ ∧ z 1 ∈ Ioo (0 : ℝ) 1} (fun z ↦ Φ (z 0) (z 1)))
    (hunb : ∀ t ∈ Icc a₀ b₀, ¬ ∃ M : ℝ, ∀ v ∈ Ioo (0 : ℝ) 1, |Φ t v| ≤ M) : False := by
  let Ereg : Bool × Bool → Set ℝ := fun p ↦
    {t | t ∈ Icc a₀ b₀ ∧ ∀ M : ℝ, ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) δ,
      M < (if p.1 then (1 : ℝ) else -1) * Φ t (if p.2 then 1 - v else v)}
  have hEreg_fu : ∀ p, (Ereg p).IsFiniteUnionOfPointsAndIntervals := fun ⟨s, flip⟩ ↦ by
    let E4 : Set (Fin 4 → ℝ) := {a | a 0 ∈ Icc a₀ b₀ ∧ a 3 ∈ Ioo (0 : ℝ) 1}
    have hE4 : D.IsDefinable E4 := (isDefinable_Icc_coord a₀ b₀ 0).inter (isDefinable_Ioo_coord 3)
    have hΦ4 : D.IsDefinableFun E4 (fun a : Fin 4 → ℝ ↦
        (if s then (1 : ℝ) else -1) * Φ (a 0) (if flip then 1 - a 3 else a 3)) :=
      (IsDefinableFun.const hE4 _).mul (hΦ_def2.comp_map
        (f := fun a : Fin 4 → ℝ ↦ ![a 0, if flip then 1 - a 3 else a 3])
        ⟨hE4, fun i ↦ by fin_cases i
                         · exact IsDefinableFun.proj hE4 0
                         · cases flip
                           · simpa using IsDefinableFun.proj hE4 3
                           · simpa using (IsDefinableFun.const hE4 1).sub
                               (IsDefinableFun.proj hE4 3)⟩
        fun _ ha ↦ ⟨ha.1, by cases flip <;> simp <;> constructor <;> linarith [ha.2.1, ha.2.2]⟩)
    have himp4 : D.IsDefinable {a : Fin 4 → ℝ | a 3 ∈ Ioo (0 : ℝ) (a 2) → a ∈ E4 ∧
        a 1 < (if s then (1 : ℝ) else -1) * Φ (a 0) (if flip then 1 - a 3 else a 3)} :=
      (((IsDefinable.const_lt_coord D 0 3).inter (IsDefinable.lt_coord D 3 2)).compl.union
        (IsDefinable.lt_fun (IsDefinableFun.proj hE4 1) hΦ4)).of_eq (Set.ext fun _ ↦ by
          simp only [mem_union, mem_compl_iff, mem_inter_iff, mem_ofPred_eq, mem_Ioo,
            imp_iff_not_or])
    have hdef : D.IsDefinable {x : Fin 1 → ℝ | x 0 ∈ Ereg (s, flip)} :=
      ((isDefinable_Icc_coord a₀ b₀ 0).inter
        ((isDefinable_Ioo_coord 2).inter himp4.forall_snoc).exists_snoc.forall_snoc).of_eq
        (Set.ext fun x ↦ by
          have hsn : ∀ M δ v, Fin.snoc (Fin.snoc (Fin.snoc x M) δ) v = ![x 0, M, δ, v] :=
            fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp [Fin.snoc]
          have h2 : ∀ M δ, (Fin.snoc (Fin.snoc x M) δ : Fin 3 → ℝ) 2 = δ :=
            fun _ _ ↦ by simp [Fin.snoc]
          simp only [Ereg, E4, mem_inter_iff, mem_ofPred_eq, hsn, h2, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]
          exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun M ↦ let ⟨δ, hδI, hv⟩ := h M;
              ⟨δ, hδI, fun v hvc ↦ (hv v hvc).2⟩⟩,
            fun ⟨hx, h⟩ ↦ ⟨hx, fun M ↦ let ⟨δ, hδI, hv⟩ := h M;
              ⟨δ, hδI, fun v hvc ↦ ⟨⟨hx, ⟨hvc.1, hvc.2.trans hδI.2⟩⟩, hv v hvc⟩⟩⟩⟩)
    simpa using hdef.isFiniteUnionOfPointsAndIntervals_fin_one
  have hcov : Icc a₀ b₀ ⊆ ⋃ p : Bool × Bool, Ereg p := fun t ht ↦
    let ⟨s, fl, h⟩ := exists_end_blowup_of_unbounded_definable
      (hΦ_def2.comp_map (f := fun x : Fin 1 → ℝ ↦ ![t, x 0]) ⟨isDefinable_Ioo_coord 0, fun i ↦ by
        fin_cases i
        · exact IsDefinableFun.const (isDefinable_Ioo_coord 0) t
        · exact IsDefinableFun.proj (isDefinable_Ioo_coord 0) 0⟩ fun _ hx ↦ ⟨ht, hx⟩)
      (hΦ_cont_v t ht) (hunb t ht)
    Set.mem_iUnion.mpr ⟨(s, fl), ht, h⟩
  obtain ⟨⟨s, flip⟩, hinf⟩ : ∃ p : Bool × Bool, (Ereg p).Infinite := by
    by_contra hfin; push Not at hfin
    exact (Icc_infinite ha₀b₀) ((Set.finite_iUnion hfin).subset hcov)
  obtain ⟨a₁, b₁, ha₁b₁, hsub⟩ := (hEreg_fu (s, flip)).infinite_iff_exists_Ioo_subset.mp hinf
  let a₂ := (3 * a₁ + b₁) / 4; let b₂ := (a₁ + 3 * b₁) / 4
  have hsub2 : Icc a₂ b₂ ⊆ Ereg (s, flip) := fun _ ht ↦
    hsub ⟨by dsimp [a₂, b₂] at ht; linarith [ht.1], by dsimp [a₂, b₂] at ht; linarith [ht.2]⟩
  have hv_ok : ∀ v ∈ Ioo (0 : ℝ) 1, (if flip then 1 - v else v) ∈ Ioo (0 : ℝ) 1 :=
    fun _ hv ↦ by cases flip <;> simp <;> constructor <;> linarith [hv.1, hv.2]
  exact false_of_bounded_and_deriv_tendsto_atTop (C := C) (by dsimp [a₂, b₂]; linarith)
    (F := fun t v ↦ (if s then (1 : ℝ) else -1) * F t (if flip then 1 - v else v))
    (Φ := fun t v ↦ (if s then (1 : ℝ) else -1) * Φ t (if flip then 1 - v else v))
    (fun t ht v hv ↦ (hF_deriv t (hsub2 ht).1 _ (hv_ok v hv)).const_mul _)
    (fun v hv ↦ continuousOn_const.mul ((hΦ_cont_t _ (hv_ok v hv)).mono fun _ ht ↦ (hsub2 ht).1))
    (fun t ht v hv ↦ by
      rw [abs_mul, show |if s then (1 : ℝ) else -1| = 1 by cases s <;> norm_num, one_mul]
      exact hF_bdd t (hsub2 ht).1 _ (hv_ok v hv))
    (fun t ht ↦ (hsub2 ht).2)

/-- **Blow-up locus definability and dimension drop**: for a `D`-definable family $q(w, u, v)$
on $P \times (0, 1)^d \times (0, 1)$ that is $C^1$ on each fiber $(0, 1)^{d + 1}$ with uniform
bounds $|q| \le C$ and $|\partial_v q| \le C$, the blow-up locus $B \subseteq P \times (0, 1)^d$
where the horizontal partial derivatives $\partial_{u_i} q(w, u, v)$ are unbounded as $v$ varies
in $(0, 1)$ is `D`-definable, and its cylinder $B \times (0, 1)$ has fiber dimension at most $d$
in `D`. -/
theorem hasFiberDimLe_blowup_locus (D : OMinimalStructure) {p d : ℕ}
    {P : Set (Fin p → ℝ)} (hP : D.IsDefinable P) {q : (Fin (p + (d + 1)) → ℝ) → ℝ}
    (hq_def : D.IsDefinableFun
      {z : Fin (p + (d + 1)) → ℝ | splitLeft z ∈ P ∧ splitRight z ∈ posUnitCube (d + 1)} q) {C : ℝ}
    (hq_c1 : ∀ w ∈ P, ContDiffOn ℝ 1 (fun y : Fin (d + 1) → ℝ ↦ q (Fin.append w y))
      (posUnitCube (d + 1))) (hq_bd : ∀ w ∈ P, ∀ y ∈ posUnitCube (d + 1),
      |q (Fin.append w y)| ≤ C ∧
      |partialDeriv (Fin.last d) (fun z ↦ q (Fin.append w z)) y| ≤ C) :
    let B : Set (Fin (p + d) → ℝ) :=
      {z : Fin (p + d) → ℝ | splitLeft z ∈ P ∧ splitRight z ∈ posUnitCube d ∧
        ¬ ∃ M : ℝ, ∀ v ∈ Ioo (0 : ℝ) 1, ∀ i : Fin d,
          |partialDeriv i.castSucc
            (fun y ↦ q (Fin.append (splitLeft z) y)) (Fin.snoc (splitRight z) v)| ≤ M}
    D.IsDefinable B ∧
    HasFiberDimLe D d {z : Fin (p + (d + 1)) → ℝ |
      Fin.init z ∈ B ∧ z (Fin.last (p + d)) ∈ Ioo (0 : ℝ) 1} := by
  classical
  intro B
  have hpd_eq : ∀ (w : Fin p → ℝ) (y : Fin (d + 1) → ℝ) (i : Fin d),
      partialDeriv (Fin.natAdd p i.castSucc) q (Fin.append w y) =
        partialDeriv i.castSucc (fun y' ↦ q (Fin.append w y')) y :=
    fun _ _ _ ↦ by simp only [partialDeriv_eq, Fin.append_right, update_append_natAdd]
  have hqi_def : ∀ i : Fin d, D.IsDefinableFun
      {z | splitLeft z ∈ P ∧ splitRight z ∈ posUnitCube (d + 1)}
      (partialDeriv (Fin.natAdd p i.castSucc) q) := fun i ↦
    hq_def.partialDeriv_right (isOpen_fiber_prod_cube P) i.castSucc fun z hz ↦ by
      rw [show (fun t : ℝ ↦ q (Function.update z (Fin.natAdd p i.castSucc) t)) = fun t : ℝ ↦
          q (Fin.append (splitLeft z) (Function.update (splitRight z) i.castSucc t)) from funext
        fun _ ↦ by conv_lhs => rw [← append_splitLeft_splitRight z, update_append_natAdd]]
      exact (hasDerivAt_partialDeriv_of_contDiffOn_one (isOpen_posUnitCube (d + 1))
        (hq_c1 (splitLeft z) hz.1) (splitRight z) hz.2 i.castSucc).differentiableAt
  have hB_def : D.IsDefinable B := by
    let DomB : Set (Fin (p + d) → ℝ) := {z | splitLeft z ∈ P ∧ splitRight z ∈ posUnitCube d}
    have hDomB : D.IsDefinable DomB := hP.prod (isDefinable_posUnitCube D d)
    have hDomQ_eq : {z : Fin ((p + d) + 1) → ℝ |
        Fin.init z ∈ DomB ∧ z (Fin.last (p + d)) ∈ Ioo (0 : ℝ) 1} =
        {z | splitLeft z ∈ P ∧ splitRight z ∈ posUnitCube (d + 1)} := by
      ext z; simp only [DomB, mem_ofPred_eq, mem_posUnitCube_iff,
        show splitLeft (p := p) (n := d) (Fin.init z) = splitLeft (p := p) (n := d + 1) z from rfl]
      exact ⟨fun ⟨⟨hP', hu⟩, hv⟩ ↦ ⟨hP', fun k ↦ Fin.lastCases (by simpa [splitRight_eq] using hv)
          (fun b ↦ by simpa [splitRight_eq, Fin.init] using hu b) k⟩,
        fun ⟨hP', hy⟩ ↦ ⟨⟨hP', fun b ↦ by simpa [splitRight_eq, Fin.init] using hy b.castSucc⟩,
          by simpa [splitRight_eq] using hy (Fin.last d)⟩⟩
    refine (hDomB.inter (isDefinable_exists_bound_Ioo hDomB
      (f := fun i : Fin d ↦ partialDeriv (Fin.natAdd p i.castSucc) q)
      (fun i ↦ hDomQ_eq.symm ▸ hqi_def i)).compl).of_eq (Set.ext fun z ↦ ?_)
    have hsn : ∀ v : ℝ, Fin.snoc z v = Fin.append (splitLeft z) (Fin.snoc (splitRight z) v) :=
      fun _ ↦ by rw [append_snoc, append_splitLeft_splitRight]
    simp only [B, DomB, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, hsn, hpd_eq]; tauto
  refine ⟨hB_def, hasFiberDimLe_iff.mpr fun w τ C₀ hC₀ hC₀_sub ↦ ?_⟩
  by_contra hgt; obtain ⟨y₀, hy₀⟩ := hC₀.nonempty
  have hy₀_B : Fin.append w (Fin.init y₀) ∈ B := by
    have h1 := (hC₀_sub hy₀).1; rwa [init_append (p := p) (n := d) w y₀] at h1
  have hwP : w ∈ P := by simpa using hy₀_B.1
  cases d with
  | zero => exact hy₀_B.2.2 ⟨0, fun _ _ i ↦ i.elim0⟩
  | succ d' =>
    let d₁ := d' + 1; let g : (Fin (d₁ + 1) → ℝ) → ℝ := fun y ↦ q (Fin.append w y)
    have hgi_def : ∀ i : Fin d₁, D.IsDefinableFun (posUnitCube (d₁ + 1))
        (partialDeriv i.castSucc g) := fun i ↦
      ((hqi_def i).comp_map (f := fun y : Fin (d₁ + 1) → ℝ ↦ Fin.append w y)
        ⟨isDefinable_posUnitCube D (d₁ + 1), fun k ↦ Fin.addCases
          (fun a ↦ by simpa using IsDefinableFun.const (isDefinable_posUnitCube D (d₁ + 1)) (w a))
          (fun b ↦ by simpa using IsDefinableFun.proj (isDefinable_posUnitCube D (d₁ + 1)) b) k⟩
        (fun _ hy ↦ ⟨by simpa using hwP, by simpa using hy⟩)).congr fun y _ ↦ hpd_eq w y i
    obtain ⟨r₀, hr₀_pos, hball₀⟩ := Metric.isOpen_iff.mp
      (hC₀.isOpen_of_dim_eq (le_antisymm τ.dim_le (by omega))) y₀ hy₀
    let U₀ : Set (Fin d₁ → ℝ) :=
      Set.pi Set.univ fun k ↦ Ioo (Fin.init y₀ k - r₀ / 2) (Fin.init y₀ k + r₀ / 2)
    have hU₀_def : D.IsDefinable U₀ :=
      (IsSmoothCell.isSmoothCell_box D 0 (fun _ ↦ by linarith)).isDefinable
    have hU₀_sub : ∀ u ∈ U₀, Fin.append w u ∈ B := fun u hu ↦ by
      let y : Fin (d₁ + 1) → ℝ := Fin.snoc u (y₀ (Fin.last d₁))
      have hyb : y ∈ Metric.ball y₀ r₀ := Metric.mem_ball.mpr ((dist_pi_lt_iff hr₀_pos).mpr fun k ↦
        Fin.lastCases (by simp [y, hr₀_pos]) (fun b ↦ by
          have hb := hu b (Set.mem_univ b); dsimp only [Fin.init] at hb
          simp only [y, Fin.snoc_castSucc, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hb.1], by linarith [hb.2]⟩) k)
      have h1 := (hC₀_sub (hball₀ hyb)).1
      rw [init_append (p := p) (n := d₁) w y] at h1; simpa [y] using h1
    let Bi : Fin d₁ → Set (Fin d₁ → ℝ) := fun i ↦ {u | u ∈ U₀ ∧ ¬ ∃ M : ℝ,
      ∀ v ∈ Ioo (0 : ℝ) 1, |partialDeriv i.castSucc g (Fin.snoc u v)| ≤ M}
    have hBi_def : ∀ i : Fin d₁, D.IsDefinable (Bi i) := fun i ↦
      (hU₀_def.inter (isDefinable_exists_bound_Ioo hU₀_def
        (f := fun _ : Fin 1 ↦ partialDeriv i.castSucc g)
        (fun _ ↦ (hgi_def i).mono
          (hU₀_def.preimage_init.inter (isDefinable_Ioo_coord (Fin.last d₁)))
          fun _ hz ↦ mem_posUnitCube_iff.mpr fun k ↦ Fin.lastCases (by simpa using hz.2)
            (fun b ↦ by simpa [Fin.init] using (mem_posUnitCube_iff.mp (hU₀_sub _ hz.1).2.1) b) k)
      ).compl).of_eq (Set.ext fun _ ↦ by
        simp only [Bi, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, forall_const]; tauto)
    have hU₀_cov : U₀ ⊆ ⋃ i : Fin d₁, Bi i := fun u hu ↦ by
      by_contra hnot
      choose Mi hMi using fun i ↦ by_contra fun hni ↦ hnot (Set.mem_iUnion.mpr ⟨i, hu, hni⟩)
      refine (hU₀_sub u hu).2.2 ⟨(Finset.univ.image Mi).max' (Finset.univ_nonempty.image _),
        fun v hv i ↦ by simpa [g, splitLeft_append, splitRight_append] using
          (hMi i v hv).trans (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩
    obtain ⟨𝒟, h𝒟, hcompat⟩ := exists_cellPartition_zero (insert U₀ (Finset.univ.image Bi))
      fun A hA ↦ (Finset.mem_insert.mp hA).elim (fun h ↦ h ▸ hU₀_def) fun h ↦
        let ⟨i, _, hi⟩ := Finset.mem_image.mp h; hi ▸ hBi_def i
    obtain ⟨W, hW_mem, _, hW_cell, hW_dim, hW_sub⟩ := h𝒟.exists_open_cell_subset_of_isOpen
      (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
      ⟨Fin.init y₀, fun _ _ ↦ ⟨by linarith, by linarith⟩⟩
      (fun C hC ↦ hcompat C hC U₀ (Finset.mem_insert_self _ _))
    obtain ⟨u₁, hu₁W⟩ := hW_cell.nonempty
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hU₀_cov (hW_sub hu₁W))
    have hW_sub_Bi : W ⊆ Bi i₀ := (hcompat W hW_mem (Bi i₀) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩))).resolve_right
      fun hdisj ↦ Set.disjoint_left.mp hdisj hu₁W hi₀
    obtain ⟨r₁, hr₁_pos, hball₁⟩ := Metric.isOpen_iff.mp (hW_cell.isOpen_of_dim_eq hW_dim) u₁ hu₁W
    let a₀ := u₁ i₀ - r₁ / 2; let b₀ := u₁ i₀ + r₁ / 2
    have hline : ∀ t ∈ Icc a₀ b₀, Function.update u₁ i₀ t ∈ Bi i₀ := fun t ht ↦
      hW_sub_Bi (hball₁ (Metric.mem_ball.mpr ((dist_pi_lt_iff hr₁_pos).mpr fun k ↦ by
        by_cases hk : k = i₀
        · subst hk; simp only [Function.update_self, Real.dist_eq, abs_lt]
          dsimp only [a₀, b₀] at ht; constructor <;> linarith [ht.1, ht.2]
        · simp [Function.update_of_ne hk, hr₁_pos])))
    have hcube : ∀ t ∈ Icc a₀ b₀, ∀ v ∈ Ioo (0 : ℝ) 1,
        Fin.snoc (Function.update u₁ i₀ t) v ∈ posUnitCube (d₁ + 1) := fun t ht v hv ↦
      mem_posUnitCube_iff.mpr fun k ↦ Fin.lastCases (by simpa using hv)
        (fun b ↦ by simpa using (mem_posUnitCube_iff.mp (hU₀_sub _ (hline t ht).1).2.1) b) k
    have hpd_cont := (contDiffOn_partialDeriv_of_contDiffOn_succ (r := 0)
      (isOpen_posUnitCube (d₁ + 1)) (hq_c1 w hwP) i₀.castSucc).continuousOn
    have hDom2 := (isDefinable_Icc_coord (D := D) (n := 2) a₀ b₀ 0).inter (isDefinable_Ioo_coord 1)
    exact blowup_slice_contradiction (D := D) (C := C) (by dsimp [a₀, b₀]; linarith)
      (F := fun t v ↦ g (Fin.snoc (Function.update u₁ i₀ t) v))
      (Φ := fun t v ↦ partialDeriv i₀.castSucc g (Fin.snoc (Function.update u₁ i₀ t) v))
      (fun t ht v hv ↦ by
        have hhd := hasDerivAt_partialDeriv_of_contDiffOn_one (isOpen_posUnitCube (d₁ + 1))
          (hq_c1 w hwP) (Fin.snoc (Function.update u₁ i₀ t) v) (hcube t ht v hv) i₀.castSucc
        simpa only [update_snoc_castSucc, Function.update_idem, Fin.snoc_castSucc,
          Function.update_self] using hhd)
      (fun v hv ↦ hpd_cont.comp (continuous_pi fun k ↦ Fin.lastCases
        (by simpa using continuous_const) (fun b ↦ by
          simp only [Fin.snoc_castSucc]; by_cases hbi : b = i₀
          · subst hbi; simpa using continuous_id'
          · simp only [Function.update_of_ne hbi]; exact continuous_const) k).continuousOn
        fun t ht ↦ hcube t ht v hv)
      (fun t ht ↦ hpd_cont.comp (continuous_pi fun k ↦ Fin.lastCases (by simpa using continuous_id')
        (fun _ ↦ by simpa using continuous_const) k).continuousOn fun v hv ↦ hcube t ht v hv)
      (fun t ht v hv ↦ (hq_bd w hwP _ (hcube t ht v hv)).1)
      ((hgi_def i₀).comp_map ⟨hDom2, fun k ↦ Fin.lastCases
        ((IsDefinableFun.proj hDom2 1).congr fun _ _ ↦ by simp)
        (fun b ↦ by by_cases hbi : b = i₀
                    · subst hbi; exact (IsDefinableFun.proj hDom2 0).congr fun _ _ ↦ by simp
                    · exact (IsDefinableFun.const hDom2 (u₁ b)).congr fun _ _ ↦ by
                        simp [Function.update_of_ne hbi]) k⟩ fun z hz ↦ hcube (z 0) hz.1 (z 1) hz.2)
      (fun t ht ↦ (hline t ht).2)

end OMinimalStructure

end PaperLib.Real
