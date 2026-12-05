module

public import PaperLib.NumberTheory.Discrepancy.Sequence
public import PaperLib.NumericalAnalysis.Quadrature.KoksmaHlawka.Variation

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Classical Koksma–Hlawka Quadrature, Symmetric-Cube Transfer, and Halton Error Bounds

Deterministic quasi–Monte Carlo quadrature theory built on `Variation.lean` and
`PaperLib.NumberTheory.Discrepancy`:

1. **Discrete multidimensional Abel–Zaremba identity** on uniform cube grids, decomposing
   piecewise-constant lower-corner approximations into $\mathbf{1}$-anchored half-open box
   indicators $[\mathbf{0}, \mathbf{b}_{K, u, \mathbf{s}})$ and face alternating differences.
2. **Classical $L_\infty$ Koksma–Hlawka inequality** on $[0, 1]^d$ for continuous integrands of
   bounded Hardy–Krause variation.
3. **Symmetric-cube probability integration** on $[-1, 1]^J$ via `Analysis.truncParamMeasure`,
   exact measure-preserving pushforward from $[0, 1]^J$, symmetric-cube Koksma–Hlawka, and
   deterministic $O((\log N)^J / N)$ error bounds for the symmetric Halton sequence `haltonSymmSeq`.
4. **Sharpness and counterexamples**: 1D linear benchmarks, asymptotic constant-$1$ optimality on
   continuous ramps, strict necessity of lower-dimensional anchored face terms in dimension
   $d \ge 2$, interior jump-spike behavior at $x = 1/2$, and infinite Vitali/Hardy–Krause
   variation of the 2D simplex jump $\mathbf{1}_{x_0 + x_1 \le 1}$.

## Main declarations

* `NumericalAnalysis.uniformCellIdx`, `NumericalAnalysis.uniformGridLowerPt`,
  `NumericalAnalysis.uniformGridZaremba_identity`:
  lower-corner uniform grid discretization and discrete multidimensional Abel–Zaremba identity.
* `NumericalAnalysis.abs_integral_unitCube_sub_quadrature_le`,
  `NumericalAnalysis.abs_integral_unitCube_sub_quadrature_le_of_contDiff`,
  `NumericalAnalysis.exists_haltonSeq_quadrature_bound`:
  classical $L_\infty$ Koksma–Hlawka inequality and Halton $O((\log N)^d / N)$ rate on $[0, 1]^d$.
* `NumericalAnalysis.measurePreserving_unitToSymmCube`,
  `NumericalAnalysis.integral_truncParamMeasure`,
  `NumericalAnalysis.abs_integral_truncParamCube_sub_quadrature_le`:
  measure-preserving pushforward to `Analysis.truncParamMeasure`, change of variables, and
  symmetric Koksma–Hlawka.
* `NumericalAnalysis.haltonSymmSeq`, `NumericalAnalysis.haltonSymmSeq_mem_truncParamCube`,
  `NumericalAnalysis.exists_haltonSymmSeq_quadrature_bound`,
  `NumericalAnalysis.exists_haltonSymmSeq_quadrature_bound_of_contDiff`:
  symmetric Halton sequence in $[-1, 1]^J$ and deterministic $O((\log N)^J / N)$ quadrature rate.
* `NumericalAnalysis.not_forall_koksmaHlawka_lt_one`,
  `NumericalAnalysis.vitaliVariation_insufficient_dim_two`,
  `NumericalAnalysis.spikeMidpoint1D_properties`,
  `NumericalAnalysis.eVitaliVariationCube_simplexIndicator_eq_top`:
  sharpness, face-term necessity, jump-spike, and simplex-jump witnesses.
-/

public section

open Set
open PaperLib.MeasureTheory
open MeasureTheory (Measure volume Integrable IntegrableOn IsProbabilityMeasure MeasurePreserving)
open NumberTheory.Discrepancy (axisBox pointCount localDiscrepancy linfStarDiscrepancy
  seqPrefix seqStarDiscrepancy haltonSeq)
open scoped BigOperators ENNReal ContDiff

namespace NumericalAnalysis

/-! ### 1. Uniform Grid Discretization and Discrete Multidimensional Abel–Zaremba Identity -/

/-- Clamped uniform-grid cell index $\min(\lfloor (K + 1) t \rfloor, K) \in \mathrm{Fin}(K + 1)$. -/
@[expose] noncomputable def uniformCellIdx (K : ℕ) (t : ℝ) : Fin (K + 1) :=
  ⟨min ⌊((K + 1 : ℕ) : ℝ) * t⌋₊ K, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem uniformCellIdx_def (K : ℕ) (t : ℝ) :
    uniformCellIdx K t = ⟨min ⌊((K + 1 : ℕ) : ℝ) * t⌋₊ K, Nat.lt_succ_of_le (min_le_right _ _)⟩ :=
  rfl

theorem uniformCellIdx_val_of_mem_Ico (K : ℕ) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    (uniformCellIdx K t).val = ⌊((K + 1 : ℕ) : ℝ) * t⌋₊ := by
  have hM : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  have hlt : ⌊((K + 1 : ℕ) : ℝ) * t⌋₊ < K + 1 :=
    (Nat.floor_lt (mul_nonneg hM.le ht.1)).mpr (by nlinarith [ht.2])
  exact min_eq_left (Nat.le_of_lt_succ hlt)

theorem uniformCellIdx_le_iff_mem_Ico (K : ℕ) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (s₀ : Fin (K + 1)) :
    uniformCellIdx K t ≤ s₀ ↔
      t ∈ Set.Ico (0 : ℝ) (((s₀.val + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)) := by
  have hM : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  rw [Fin.le_iff_val_le_val, uniformCellIdx_val_of_mem_Ico K ht]
  refine ⟨fun hle ↦ ⟨ht.1, ?_⟩, fun ⟨_, hlt⟩ ↦ ?_⟩
  · rw [lt_div_iff₀ hM, mul_comm]
    calc ((K + 1 : ℕ) : ℝ) * t < (⌊((K + 1 : ℕ) : ℝ) * t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      _ ≤ (s₀.val : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hle 1
      _ = ((s₀.val + 1 : ℕ) : ℝ) := by push_cast; ring
  · have hmul : ((K + 1 : ℕ) : ℝ) * t < ((s₀.val + 1 : ℕ) : ℝ) := by
      rwa [lt_div_iff₀ hM, mul_comm] at hlt
    exact Nat.le_of_lt_succ ((Nat.floor_lt (mul_nonneg hM.le ht.1)).mpr hmul)

/-- Lower uniform-grid corner $\boldsymbol{\rho}_K(\mathbf{x}) \in [0, 1]^d$ of mesh $K + 1$. -/
@[expose] noncomputable def uniformGridLowerPt (K : ℕ) {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ ((uniformCellIdx K (x i)).val : ℝ) / ((K + 1 : ℕ) : ℝ)

theorem uniformGridLowerPt_def (K : ℕ) {d : ℕ} (x : Fin d → ℝ) :
    uniformGridLowerPt K x = fun i ↦ ((uniformCellIdx K (x i)).val : ℝ) / ((K + 1 : ℕ) : ℝ) := rfl

@[simp, grind =] theorem uniformGridLowerPt_apply (K : ℕ) {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    uniformGridLowerPt K x i = ((uniformCellIdx K (x i)).val : ℝ) / ((K + 1 : ℕ) : ℝ) := rfl

theorem uniformGridLowerPt_mem_unitCube (K : ℕ) {d : ℕ} (x : Fin d → ℝ) :
    uniformGridLowerPt K x ∈ QMC.unitCube d := by
  have hM : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  refine mem_unitCube.mpr fun i ↦ ⟨div_nonneg (Nat.cast_nonneg _) hM.le, (div_le_one hM).mpr ?_⟩
  exact_mod_cast le_of_lt (uniformCellIdx K (x i)).isLt

theorem abs_sub_uniformGridLowerPt_lt (K : ℕ) {d : ℕ} {x : Fin d → ℝ}
    (hx : ∀ i : Fin d, x i ∈ Set.Ico (0 : ℝ) 1) (i : Fin d) :
    |x i - uniformGridLowerPt K x i| < 1 / ((K + 1 : ℕ) : ℝ) := by
  have hM : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  rw [uniformGridLowerPt_apply, uniformCellIdx_val_of_mem_Ico K (hx i)]
  have hle : (((⌊((K + 1 : ℕ) : ℝ) * x i⌋₊ : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)) ≤ x i := by
    rw [div_le_iff₀ hM]
    simpa [mul_comm] using Nat.floor_le (mul_nonneg hM.le (hx i).1)
  have hlt : x i - (((⌊((K + 1 : ℕ) : ℝ) * x i⌋₊ : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)) <
      1 / ((K + 1 : ℕ) : ℝ) := by
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hM, mul_comm]
    simpa [add_comm] using Nat.lt_floor_add_one (((K + 1 : ℕ) : ℝ) * x i)
  rwa [abs_of_nonneg (sub_nonneg.mpr hle)]

private lemma fin_tail_telescope {K : ℕ} (h : Fin (K + 2) → ℝ) (r₀ : Fin (K + 1)) :
    h (Fin.last (K + 1)) -
      ∑ s₀ : Fin (K + 1), (if r₀ ≤ s₀ then h s₀.succ - h s₀.castSucc else 0) = h r₀.castSucc := by
  let H (m : ℕ) : ℝ := if hm : m < K + 2 then h ⟨m, hm⟩ else 0
  have hsum : ∑ s₀ : Fin (K + 1), (if r₀ ≤ s₀ then h s₀.succ - h s₀.castSucc else 0) =
      ∑ m ∈ Finset.Ico r₀.val (K + 1), (H (m + 1) - H m) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun (s₀ : Fin (K + 1)) _ ↦ s₀.val)
      (fun s₀ hs₀ ↦ Finset.mem_Ico.mpr ⟨Fin.le_iff_val_le_val.mp (Finset.mem_filter.mp hs₀).2,
        s₀.isLt⟩)
      (fun _ _ _ _ heq ↦ Fin.ext heq)
      (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_iff_val_le_val.mpr
          (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
      fun s₀ _ ↦ ?_
    have h1 : s₀.val + 1 < K + 2 := Nat.add_lt_add_right s₀.isLt 1
    have h2 : s₀.val < K + 2 := Nat.lt_succ_of_lt s₀.isLt
    simp only [H, h1, h2, ↓reduceDIte]; rfl
  rw [hsum, Finset.sum_Ico_sub H (Nat.le_of_lt r₀.isLt)]
  have hlast : H (K + 1) = h (Fin.last (K + 1)) := by
    simp only [H, Nat.lt_succ_self, ↓reduceDIte]; rfl
  have hr₀ : H r₀.val = h r₀.castSucc := by
    simp only [H, Nat.lt_succ_of_lt r₀.isLt, ↓reduceDIte]; rfl
  rw [hlast, hr₀]; ring

private def faceCellSet (K : ℕ) {d : ℕ} (u : Finset (Fin d)) : Finset (Fin d → Fin (K + 1)) :=
  Fintype.piFinset fun i ↦ if i ∈ u then Finset.univ else {Fin.last K}

private def faceSignSet {d : ℕ} (u : Finset (Fin d)) : Finset (Fin d → Bool) :=
  Fintype.piFinset fun i ↦ if i ∈ u then Finset.univ else {true}

private lemma card_filter_cons_true {d : ℕ} (η' : Fin d → Bool) :
    (Finset.univ.filter fun i : Fin (d + 1) ↦
      !(Fin.cons (α := fun _ ↦ Bool) true η' i)).card =
    (Finset.univ.filter fun j : Fin d ↦ !(η' j)).card := by
  refine Finset.card_bij (fun (i : Fin (d + 1)) hi ↦ i.pred (by rintro rfl; simp at hi))
    (fun i hi ↦ by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨_, rfl⟩
      · simp at hi
      · simpa using hi)
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      rcases Fin.eq_zero_or_eq_succ i₁ with rfl | ⟨_, rfl⟩
      · simp at hi₁
      · rcases Fin.eq_zero_or_eq_succ i₂ with rfl | ⟨_, rfl⟩
        · simp at hi₂
        · simpa using congrArg Fin.succ h)
    (fun j hj ↦ ⟨j.succ, by simpa using hj, Fin.pred_succ j⟩)

private lemma card_filter_cons_false {d : ℕ} (η' : Fin d → Bool) :
    (Finset.univ.filter fun i : Fin (d + 1) ↦
      !(Fin.cons (α := fun _ ↦ Bool) false η' i)).card =
    (Finset.univ.filter fun j : Fin d ↦ !(η' j)).card + 1 := by
  have hins : (Finset.univ.filter fun i : Fin (d + 1) ↦
        !(Fin.cons (α := fun _ ↦ Bool) false η' i)) =
      insert 0 ((Finset.univ.filter fun j : Fin d ↦ !(η' j)).map (Fin.succEmb d)) := by
    ext i; exact Fin.cases (by simp) (fun _ ↦ by simp) i
  rw [hins, Finset.card_insert_of_notMem (by simp), Finset.card_map, add_comm]

private lemma ite_of_true {α : Type*} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a := by split_ifs; rfl

private lemma ite_of_false {α : Type*} {p : Prop} [Decidable p] (hp : ¬p) (a b : α) :
    (if p then a else b) = b := by split_ifs; rfl

private lemma discreteZaremba_raw :
    ∀ {d : ℕ} (K : ℕ) (g : (Fin d → Fin (K + 2)) → ℝ) (r : Fin d → Fin (K + 1)),
      g (fun i ↦ (r i).castSucc) =
        ∑ u : Finset (Fin d), (-1 : ℝ) ^ u.card *
          ∑ s ∈ faceCellSet K u,
            if (∀ i : Fin d, r i ≤ s i) then
              ∑ η ∈ faceSignSet u,
                (-1 : ℝ) ^ (Finset.univ.filter (fun i ↦ !(η i))).card *
                  g (fun i ↦ if η i then (s i).succ else (s i).castSucc)
            else 0
  | 0, K, g, r => by
    have hu : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext u; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext i; exact i.elim0
    have hs : faceCellSet K (∅ : Finset (Fin 0)) = {default} := by
      ext s; simp only [faceCellSet, Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun i ↦ i.elim0, fun _ i ↦ i.elim0⟩
    have hη : faceSignSet (∅ : Finset (Fin 0)) = {default} := by
      ext η; simp only [faceSignSet, Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun i ↦ i.elim0, fun _ i ↦ i.elim0⟩
    rw [hu, Finset.sum_singleton, hs, Finset.sum_singleton, hη, Finset.sum_singleton]
    have hcond : ∀ i : Fin 0, r i ≤ (default : Fin 0 → Fin (K + 1)) i := fun i ↦ i.elim0
    have hfilt : (Finset.univ.filter fun i : Fin 0 ↦ !((default : Fin 0 → Bool) i)) = ∅ := by
      ext i; exact i.elim0
    rw [ite_of_true hcond, hfilt]
    simp only [Finset.card_empty, pow_zero, one_mul]
    exact congrArg g (funext fun i ↦ i.elim0)
  | d + 1, K, g, r => by
    let term (u : Finset (Fin (d + 1))) : ℝ :=
      (-1 : ℝ) ^ u.card *
        ∑ s ∈ faceCellSet K u,
          if (∀ i : Fin (d + 1), r i ≤ s i) then
            ∑ η ∈ faceSignSet u,
              (-1 : ℝ) ^ (Finset.univ.filter (fun i ↦ !(η i))).card *
                g (fun i ↦ if η i then (s i).succ else (s i).castSucc)
          else 0
    have hsplit : (∑ u : Finset (Fin (d + 1)), term u) =
        (∑ u ∈ Finset.univ.filter (fun u : Finset (Fin (d + 1)) ↦ (0 : Fin (d + 1)) ∉ u), term u) +
        (∑ u ∈ Finset.univ.filter (fun u : Finset (Fin (d + 1)) ↦ (0 : Fin (d + 1)) ∈ u), term u) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm.trans (add_comm _ _)
    change g (fun i ↦ (r i).castSucc) = ∑ u : Finset (Fin (d + 1)), term u
    rw [hsplit]
    have hpart0 :
        (∑ u ∈ Finset.univ.filter (fun u : Finset (Fin (d + 1)) ↦ (0 : Fin (d + 1)) ∉ u), term u) =
        g (Fin.cons (Fin.last (K + 1)) (fun j : Fin d ↦ (Fin.tail r j).castSucc)) := by
      have hbij0 :
          (∑ u ∈ Finset.univ.filter (fun u : Finset (Fin (d + 1)) ↦ (0 : Fin (d + 1)) ∉ u),
            term u) =
          ∑ u' : Finset (Fin d), term (u'.map (Fin.succEmb d)) := by
        refine (Finset.sum_bij (fun (u' : Finset (Fin d)) _ ↦ u'.map (Fin.succEmb d))
          (fun u' _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
          (fun _ _ _ _ h ↦ by ext j; simpa using Finset.ext_iff.mp h j.succ)
          (fun u hu ↦ ⟨u.preimage Fin.succ (Fin.succ_injective d).injOn, Finset.mem_univ _, by
            ext i; exact Fin.cases (by simp [(Finset.mem_filter.mp hu).2]) (fun _ ↦ by simp) i⟩)
          fun _ _ ↦ rfl).symm
      rw [hbij0, discreteZaremba_raw K (fun y ↦ g (Fin.cons (Fin.last (K + 1)) y)) (Fin.tail r)]
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      dsimp only [term]; rw [Finset.card_map]; congr 1
      refine (Finset.sum_bij
        (fun (s' : Fin d → Fin (K + 1)) _ ↦
          Fin.cons (α := fun _ ↦ Fin (K + 1)) (Fin.last K) s')
        (fun s' hs' ↦ by
          rw [faceCellSet, Fintype.mem_piFinset] at hs' ⊢
          intro i; exact Fin.cases (by simp) (fun j ↦ by simpa using hs' j) i)
        (fun _ _ _ _ h ↦ funext fun j ↦ by simpa using congr_fun h j.succ)
        (fun s hs ↦ ⟨Fin.tail s, by
          rw [faceCellSet, Fintype.mem_piFinset] at hs ⊢
          intro j; simpa [Fin.tail] using hs j.succ, by
          have hs0 : s 0 = Fin.last K := by
            rw [faceCellSet, Fintype.mem_piFinset] at hs; simpa using hs 0
          funext i; exact Fin.cases hs0.symm (fun _ ↦ rfl) i⟩)
        fun s' _ ↦ ?_).symm
      have hcond :
          (∀ i : Fin (d + 1), r i ≤ Fin.cons (α := fun _ ↦ Fin (K + 1)) (Fin.last K) s' i) ↔
          (∀ j : Fin d, Fin.tail r j ≤ s' j) :=
        ⟨fun h j ↦ h j.succ,
          fun h i ↦ Fin.cases (Fin.le_last (r 0)) (fun j ↦ h j) i⟩
      by_cases hrle : ∀ j : Fin d, Fin.tail r j ≤ s' j
      · rw [ite_of_true hrle, ite_of_true (hcond.mpr hrle)]
        refine Finset.sum_bij
          (fun (η' : Fin d → Bool) _ ↦ Fin.cons (α := fun _ ↦ Bool) true η')
          (fun η' hη' ↦ by
            rw [faceSignSet, Fintype.mem_piFinset] at hη' ⊢
            intro i; exact Fin.cases (by simp) (fun j ↦ by simpa using hη' j) i)
          (fun _ _ _ _ h ↦ funext fun j ↦ by simpa using congr_fun h j.succ)
          (fun η hη ↦ ⟨Fin.tail η, by
            rw [faceSignSet, Fintype.mem_piFinset] at hη ⊢
            intro j; simpa [Fin.tail] using hη j.succ, by
            have hη0 : η 0 = true := by
              rw [faceSignSet, Fintype.mem_piFinset] at hη; simpa using hη 0
            funext i; exact Fin.cases hη0.symm (fun _ ↦ rfl) i⟩)
          fun η' _ ↦ ?_
        have hpt : (fun i : Fin (d + 1) ↦
              if Fin.cons (α := fun _ ↦ Bool) true η' i then
                (Fin.cons (α := fun _ ↦ Fin (K + 1)) (Fin.last K) s' i).succ
              else (Fin.cons (α := fun _ ↦ Fin (K + 1)) (Fin.last K) s' i).castSucc) =
            Fin.cons (Fin.last (K + 1))
              (fun j : Fin d ↦ if η' j then (s' j).succ else (s' j).castSucc) := by
          funext i; exact Fin.cases (by simp [Fin.succ_last]) (fun _ ↦ by simp) i
        rw [card_filter_cons_true, hpt]
      · rw [ite_of_false hrle, ite_of_false (mt hcond.mp hrle)]
    have hpart1 :
        (∑ u ∈ Finset.univ.filter (fun u : Finset (Fin (d + 1)) ↦ (0 : Fin (d + 1)) ∈ u), term u) =
        -(∑ s₀ : Fin (K + 1),
          if r 0 ≤ s₀ then
            g (Fin.cons s₀.succ (fun j : Fin d ↦ (Fin.tail r j).castSucc)) -
              g (Fin.cons s₀.castSucc (fun j : Fin d ↦ (Fin.tail r j).castSucc))
          else 0) := by
      have hbij1 :
          (∑ u ∈ Finset.univ.filter (fun u : Finset (Fin (d + 1)) ↦ (0 : Fin (d + 1)) ∈ u),
            term u) =
          ∑ u' : Finset (Fin d), term (insert 0 (u'.map (Fin.succEmb d))) := by
        refine (Finset.sum_bij (fun (u' : Finset (Fin d)) _ ↦ insert 0 (u'.map (Fin.succEmb d)))
          (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
          (fun _ _ _ _ h ↦ by ext j; simpa using Finset.ext_iff.mp h j.succ)
          (fun u hu ↦ ⟨u.preimage Fin.succ (Fin.succ_injective d).injOn, Finset.mem_univ _, by
            ext i; exact Fin.cases (by simp [(Finset.mem_filter.mp hu).2]) (fun _ ↦ by simp) i⟩)
          fun _ _ ↦ rfl).symm
      rw [hbij1]
      have hterm1 : ∀ u' : Finset (Fin d),
          term (insert 0 (u'.map (Fin.succEmb d))) =
            ∑ s₀ : Fin (K + 1),
              if r 0 ≤ s₀ then
                -((-1 : ℝ) ^ u'.card *
                  ∑ s' ∈ faceCellSet K u',
                    if (∀ j : Fin d, Fin.tail r j ≤ s' j) then
                      ∑ η' ∈ faceSignSet u',
                        (-1 : ℝ) ^ (Finset.univ.filter (fun j ↦ !(η' j))).card *
                          (g (Fin.cons s₀.succ
                              (fun j ↦ if η' j then (s' j).succ else (s' j).castSucc)) -
                            g (Fin.cons s₀.castSucc
                              (fun j ↦ if η' j then (s' j).succ else (s' j).castSucc)))
                    else 0)
              else 0 := by
        intro u'
        set u := insert (0 : Fin (d + 1)) (u'.map (Fin.succEmb d))
        have hu_card : u.card = u'.card + 1 := by
          rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]
        have hcell_bij :
            (∑ s ∈ faceCellSet K u,
              if (∀ i : Fin (d + 1), r i ≤ s i) then
                ∑ η ∈ faceSignSet u,
                  (-1 : ℝ) ^ (Finset.univ.filter (fun i ↦ !(η i))).card *
                    g (fun i ↦ if η i then (s i).succ else (s i).castSucc)
              else 0) =
            ∑ s₀ : Fin (K + 1), ∑ s' ∈ faceCellSet K u',
              if r 0 ≤ s₀ ∧ (∀ j : Fin d, Fin.tail r j ≤ s' j) then
                ∑ η ∈ faceSignSet u,
                  (-1 : ℝ) ^ (Finset.univ.filter (fun i ↦ !(η i))).card *
                    g (fun i ↦ if η i then
                      (Fin.cons (α := fun _ ↦ Fin (K + 1)) s₀ s' i).succ else
                      (Fin.cons (α := fun _ ↦ Fin (K + 1)) s₀ s' i).castSucc)
              else 0 := by
          rw [← Finset.sum_product']
          refine (Finset.sum_bij
            (fun (p : Fin (K + 1) × (Fin d → Fin (K + 1))) _ ↦
              Fin.cons (α := fun _ ↦ Fin (K + 1)) p.1 p.2)
            (fun p hp ↦ by
              have hp2 := (Finset.mem_product.mp hp).2
              rw [faceCellSet, Fintype.mem_piFinset] at hp2 ⊢
              intro i; exact Fin.cases (by simp [u]) (fun j ↦ by simpa [u] using hp2 j) i)
            (fun _ _ _ _ h ↦ Prod.ext (by simpa using congr_fun h 0)
              (funext fun j ↦ by simpa using congr_fun h j.succ))
            (fun s hs ↦ ⟨(s 0, Fin.tail s), Finset.mem_product.mpr ⟨Finset.mem_univ _, by
              rw [faceCellSet, Fintype.mem_piFinset] at hs ⊢
              intro j; simpa [u, Fin.tail] using hs j.succ⟩, Fin.cons_self_tail s⟩)
            fun p _ ↦ ?_).symm
          have hcond :
              (∀ i : Fin (d + 1), r i ≤ Fin.cons (α := fun _ ↦ Fin (K + 1)) p.1 p.2 i) ↔
              (r 0 ≤ p.1 ∧ ∀ j : Fin d, Fin.tail r j ≤ p.2 j) :=
            ⟨fun h ↦ ⟨h 0, fun j ↦ h j.succ⟩, fun ⟨h0, hj⟩ i ↦ Fin.cases h0 (fun j ↦ hj j) i⟩
          simp only [hcond]
        have hsign_split : ∀ (s₀ : Fin (K + 1)) (s' : Fin d → Fin (K + 1)),
            (∑ η ∈ faceSignSet u,
              (-1 : ℝ) ^ (Finset.univ.filter (fun i ↦ !(η i))).card *
                g (fun i ↦ if η i then
                  (Fin.cons (α := fun _ ↦ Fin (K + 1)) s₀ s' i).succ else
                  (Fin.cons (α := fun _ ↦ Fin (K + 1)) s₀ s' i).castSucc)) =
            ∑ η' ∈ faceSignSet u',
              (-1 : ℝ) ^ (Finset.univ.filter (fun j ↦ !(η' j))).card *
                (g (Fin.cons s₀.succ (fun j ↦ if η' j then (s' j).succ else (s' j).castSucc)) -
                  g (Fin.cons s₀.castSucc
                    (fun j ↦ if η' j then (s' j).succ else (s' j).castSucc))) := by
          intro s₀ s'
          have hbij_sign :
              (∑ η ∈ faceSignSet u,
                (-1 : ℝ) ^ (Finset.univ.filter (fun i ↦ !(η i))).card *
                  g (fun i ↦ if η i then
                    (Fin.cons (α := fun _ ↦ Fin (K + 1)) s₀ s' i).succ else
                    (Fin.cons (α := fun _ ↦ Fin (K + 1)) s₀ s' i).castSucc)) =
              ∑ b₀ : Bool, ∑ η' ∈ faceSignSet u',
                (-1 : ℝ) ^
                  (Finset.univ.filter (fun i ↦ !(Fin.cons (α := fun _ ↦ Bool) b₀ η' i))).card *
                  g (fun i ↦ if Fin.cons (α := fun _ ↦ Bool) b₀ η' i then
                    (Fin.cons (α := fun _ ↦ Fin (K + 1)) s₀ s' i).succ else
                    (Fin.cons (α := fun _ ↦ Fin (K + 1)) s₀ s' i).castSucc) := by
            rw [← Finset.sum_product']
            exact (Finset.sum_bij
              (fun (p : Bool × (Fin d → Bool)) _ ↦ Fin.cons (α := fun _ ↦ Bool) p.1 p.2)
              (fun p hp ↦ by
                have hp2 := (Finset.mem_product.mp hp).2
                rw [faceSignSet, Fintype.mem_piFinset] at hp2 ⊢
                intro i; exact Fin.cases (by simp [u]) (fun j ↦ by simpa [u] using hp2 j) i)
              (fun _ _ _ _ h ↦ Prod.ext (by simpa using congr_fun h 0)
                (funext fun j ↦ by simpa using congr_fun h j.succ))
              (fun η hη ↦ ⟨(η 0, Fin.tail η), Finset.mem_product.mpr ⟨Finset.mem_univ _, by
                rw [faceSignSet, Fintype.mem_piFinset] at hη ⊢
                intro j; simpa [u, Fin.tail] using hη j.succ⟩, Fin.cons_self_tail η⟩)
              fun _ _ ↦ rfl).symm
          rw [hbij_sign, Fintype.sum_bool, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun η' _ ↦ ?_
          have hp_true : (fun i : Fin (d + 1) ↦
                if Fin.cons (α := fun _ ↦ Bool) true η' i then
                  (Fin.cons (α := fun _ ↦ Fin (K + 1)) s₀ s' i).succ else
                  (Fin.cons (α := fun _ ↦ Fin (K + 1)) s₀ s' i).castSucc) =
              Fin.cons s₀.succ (fun j ↦ if η' j then (s' j).succ else (s' j).castSucc) := by
            funext i; exact Fin.cases (by simp) (fun _ ↦ by simp) i
          have hp_false : (fun i : Fin (d + 1) ↦
                if Fin.cons (α := fun _ ↦ Bool) false η' i then
                  (Fin.cons (α := fun _ ↦ Fin (K + 1)) s₀ s' i).succ else
                  (Fin.cons (α := fun _ ↦ Fin (K + 1)) s₀ s' i).castSucc) =
              Fin.cons s₀.castSucc (fun j ↦ if η' j then (s' j).succ else (s' j).castSucc) := by
            funext i; exact Fin.cases (by simp) (fun _ ↦ by simp) i
          rw [card_filter_cons_true, card_filter_cons_false, pow_succ, hp_true, hp_false]; ring
        dsimp only [term]
        rw [hu_card, pow_succ, mul_neg_one, neg_mul, hcell_bij, Finset.mul_sum,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
        by_cases hr0 : r 0 ≤ s₀
        · simp only [hr0, true_and, ↓reduceIte, hsign_split s₀]
        · simp [hr0]
      simp_rw [hterm1]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
      by_cases hr0 : r 0 ≤ s₀
      · simp only [hr0, ↓reduceIte, Finset.sum_neg_distrib]
        congr 1
        exact (discreteZaremba_raw K
          (fun y ↦ g (Fin.cons s₀.succ y) - g (Fin.cons s₀.castSucc y)) (Fin.tail r)).symm
      · simp [hr0]
    rw [hpart0, hpart1, ← sub_eq_add_neg]
    have htel := fin_tail_telescope
      (fun m : Fin (K + 2) ↦ g (Fin.cons m (fun j : Fin d ↦ (Fin.tail r j).castSucc))) (r 0)
    have hhead : Fin.cons ((r 0).castSucc) (fun j : Fin d ↦ (Fin.tail r j).castSucc) =
        fun i : Fin (d + 1) ↦ (r i).castSucc := by
      funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [hhead] at htel
    exact htel.symm

/-- Anchored upper corner $\mathbf{b}_{K, u, \mathbf{s}} \in [0, 1]^d$ for uniform-grid cell
$\mathbf{s}$ on coordinate subset $u$. -/
noncomputable def uniformFaceUpperCorner (K : ℕ) {d : ℕ} (u : Finset (Fin d))
    (s : ∀ _ : Fin u.card, Fin (K + 1)) : Fin d → ℝ :=
  facePoint u (cellUpper (fun _ : Fin u.card ↦ uniformGrid1D K) s)

theorem uniformFaceUpperCorner_mem_Icc (K : ℕ) {d : ℕ} (u : Finset (Fin d))
    (s : ∀ _ : Fin u.card, Fin (K + 1)) :
    uniformFaceUpperCorner K u s ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
  have hmem : uniformFaceUpperCorner K u s ∈ QMC.unitCube d :=
    facePoint_mem_unitCube u (cellUpper_mem_unitCube (fun _ : Fin u.card ↦ uniformGrid1D K) s)
  exact ⟨fun i ↦ (mem_unitCube.mp hmem i).1, fun i ↦ (mem_unitCube.mp hmem i).2⟩

theorem axisBox_zero_uniformFaceUpperCorner_subset (K : ℕ) {d : ℕ} (u : Finset (Fin d))
    (s : ∀ _ : Fin u.card, Fin (K + 1)) :
    axisBox (0 : Fin d → ℝ) (uniformFaceUpperCorner K u s) ⊆
      axisBox (0 : Fin d → ℝ) (1 : Fin d → ℝ) := by
  intro x hx
  rw [NumberTheory.Discrepancy.mem_axisBox] at hx ⊢
  exact fun i ↦ ⟨(hx i).1, (hx i).2.trans_le ((uniformFaceUpperCorner_mem_Icc K u s).2 i)⟩

/-- **Discrete Multidimensional Abel–Zaremba Identity** on uniform grids: for every $K \in
\mathbb{N}$, $f : \mathbb{R}^d \to \mathbb{R}$, and $\mathbf{x} \in [0, 1)^d$,
$f(\boldsymbol{\rho}_K(\mathbf{x}))$ decomposes into $f(\mathbf{1})$ plus an inclusion-exclusion
linear combination of anchored half-open box indicators $[\mathbf{0}, \mathbf{b}_{K, u,
\mathbf{s}})$ weighted by face alternating differences. -/
theorem uniformGridZaremba_identity (K : ℕ) {d : ℕ} (f : (Fin d → ℝ) → ℝ) {x : Fin d → ℝ}
    (hx : ∀ i : Fin d, x i ∈ Set.Ico (0 : ℝ) 1) :
    f (uniformGridLowerPt K x) =
      f (1 : Fin d → ℝ) +
        ∑ u ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun s ↦ s.Nonempty),
          (-1 : ℝ) ^ u.card *
            ∑ s : (∀ _ : Fin u.card, Fin (K + 1)),
              (axisBox (0 : Fin d → ℝ) (uniformFaceUpperCorner K u s)).indicator
                  (1 : (Fin d → ℝ) → ℝ) x *
                boxAltDiff (faceRestriction u f)
                  (cellLower (fun _ : Fin u.card ↦ uniformGrid1D K) s)
                  (cellUpper (fun _ : Fin u.card ↦ uniformGrid1D K) s) := by
  let g : (Fin d → Fin (K + 2)) → ℝ :=
    fun m ↦ f (fun i ↦ ((m i).val : ℝ) / ((K + 1 : ℕ) : ℝ))
  let r : Fin d → Fin (K + 1) := fun i ↦ uniformCellIdx K (x i)
  have hraw := discreteZaremba_raw K g r
  change g (fun i ↦ (r i).castSucc) = _
  rw [hraw, ← Finset.sum_filter_add_sum_filter_not Finset.univ Finset.Nonempty, add_comm]
  have hempty_set : (Finset.univ : Finset (Finset (Fin d))).filter (fun s ↦ ¬s.Nonempty) =
      {∅} := by ext u; simp
  rw [hempty_set, Finset.sum_singleton]
  congr 1
  · have hs0 : faceCellSet K (∅ : Finset (Fin d)) = {fun _ ↦ Fin.last K} := by
      ext s; simp [faceCellSet, funext_iff]
    have hη0 : faceSignSet (∅ : Finset (Fin d)) = {fun _ ↦ true} := by
      ext η; simp [faceSignSet, funext_iff]
    rw [hs0, Finset.sum_singleton, hη0, Finset.sum_singleton]
    have hrle : ∀ i : Fin d, r i ≤ (fun _ : Fin d ↦ Fin.last K) i := fun i ↦ Fin.le_last (r i)
    have hfilt : (Finset.univ.filter fun _ : Fin d ↦ !true) = ∅ := by simp
    rw [ite_of_true hrle, hfilt]
    simp only [Finset.card_empty, pow_zero, one_mul]
    refine congrArg f (funext fun i ↦ ?_)
    dsimp only [Pi.one_apply]
    simp only [↓reduceIte, Fin.val_succ, Fin.val_last]
    exact div_self (by positivity)
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    congr 1
    let iso := u.orderIsoOfFin rfl
    let liftS (s : Fin u.card → Fin (K + 1)) : Fin d → Fin (K + 1) :=
      fun i ↦ if hi : i ∈ u then s (iso.symm ⟨i, hi⟩) else Fin.last K
    refine (Finset.sum_bij (fun (s : Fin u.card → Fin (K + 1)) _ ↦ liftS s)
      (fun s _ ↦ by
        rw [faceCellSet, Fintype.mem_piFinset]
        intro i; by_cases hi : i ∈ u <;> simp [liftS, hi])
      (fun s₁ _ s₂ _ h ↦ funext fun q ↦ by
        have hq := congr_fun h (u.orderEmbOfFin rfl q)
        have hm : u.orderEmbOfFin rfl q ∈ u := u.orderEmbOfFin_mem rfl q
        simp only [liftS, hm, ↓reduceDIte] at hq
        change s₁ (iso.symm (iso q)) = s₂ (iso.symm (iso q)) at hq
        simpa using hq)
      (fun s' hs' ↦ ⟨fun q ↦ s' (u.orderEmbOfFin rfl q), Finset.mem_univ _, by
        rw [faceCellSet, Fintype.mem_piFinset] at hs'
        funext i; by_cases hi : i ∈ u
        · simp only [liftS, hi, ↓reduceDIte]
          exact congrArg s' (congrArg Subtype.val (iso.apply_symm_apply ⟨i, hi⟩))
        · have hlast : s' i = Fin.last K := by simpa [hi] using hs' i
          simp [liftS, hi, hlast]⟩)
      fun s _ ↦ ?_).symm
    have hcond : (∀ i : Fin d, r i ≤ liftS s i) ↔
        x ∈ axisBox (0 : Fin d → ℝ) (uniformFaceUpperCorner K u s) := by
      rw [NumberTheory.Discrepancy.mem_axisBox]
      refine forall_congr' fun i ↦ ?_
      by_cases hi : i ∈ u
      · simp only [liftS, hi, ↓reduceDIte, r, uniformCellIdx_le_iff_mem_Ico K (hx i),
          Pi.zero_apply, uniformFaceUpperCorner, facePoint_def]
        rfl
      · simp only [liftS, hi, ↓reduceDIte, Fin.le_last, true_iff, Pi.zero_apply,
          uniformFaceUpperCorner, facePoint_of_notMem hi]
        exact hx i
    by_cases hxbox : x ∈ axisBox (0 : Fin d → ℝ) (uniformFaceUpperCorner K u s)
    · have hr_all : ∀ i : Fin d, r i ≤ liftS s i := hcond.mpr hxbox
      rw [Set.indicator_of_mem hxbox, Pi.one_apply, one_mul, ite_of_true hr_all, boxAltDiff_def]
      let liftEta (ξ : Fin u.card → Bool) : Fin d → Bool :=
        fun i ↦ if hi : i ∈ u then ξ (iso.symm ⟨i, hi⟩) else true
      refine Finset.sum_bij (fun (ξ : Fin u.card → Bool) _ ↦ liftEta ξ)
        (fun ξ _ ↦ by
          rw [faceSignSet, Fintype.mem_piFinset]
          intro i; by_cases hi : i ∈ u <;> simp [liftEta, hi])
        (fun ξ₁ _ ξ₂ _ h ↦ funext fun q ↦ by
          have hq := congr_fun h (u.orderEmbOfFin rfl q)
          have hm : u.orderEmbOfFin rfl q ∈ u := u.orderEmbOfFin_mem rfl q
          simp only [liftEta, hm, ↓reduceDIte] at hq
          change ξ₁ (iso.symm (iso q)) = ξ₂ (iso.symm (iso q)) at hq
          simpa using hq)
        (fun η hη ↦ ⟨fun q ↦ η (u.orderEmbOfFin rfl q), Finset.mem_univ _, by
          rw [faceSignSet, Fintype.mem_piFinset] at hη
          funext i; by_cases hi : i ∈ u
          · simp only [liftEta, hi, ↓reduceDIte]
            exact congrArg η (congrArg Subtype.val (iso.apply_symm_apply ⟨i, hi⟩))
          · have htr : η i = true := by simpa [hi] using hη i
            simp [liftEta, hi, htr]⟩)
        fun ξ _ ↦ ?_
      have hcard : (Finset.univ.filter fun i : Fin d ↦ !(liftEta ξ i)).card =
          (Finset.univ.filter fun q : Fin u.card ↦ !(ξ q)).card := by
        refine Finset.card_bij
          (fun (i : Fin d) hi ↦ iso.symm ⟨i, by by_contra hni; simp [liftEta, hni] at hi⟩)
          (fun i hi ↦ by
            have hiu : i ∈ u := by by_contra hni; simp [liftEta, hni] at hi
            simpa [liftEta, hiu] using hi)
          (fun _ _ _ _ h ↦ congrArg Subtype.val (iso.symm.injective h))
          (fun q hq ↦ ⟨u.orderEmbOfFin rfl q, by
            have hm : u.orderEmbOfFin rfl q ∈ u := u.orderEmbOfFin_mem rfl q
            have hiso : iso.symm ⟨u.orderEmbOfFin rfl q, hm⟩ = q := iso.symm_apply_apply q
            simpa [liftEta, hm, hiso] using hq, iso.symm_apply_apply q⟩)
      have hpt : (fun i : Fin d ↦
            (((if liftEta ξ i then (liftS s i).succ else (liftS s i).castSucc).val : ℝ) /
              ((K + 1 : ℕ) : ℝ))) =
          facePoint u (fun q : Fin u.card ↦
            if ξ q then cellUpper (fun _ : Fin u.card ↦ uniformGrid1D K) s q
            else cellLower (fun _ : Fin u.card ↦ uniformGrid1D K) s q) := by
        funext i; by_cases hi : i ∈ u
        · simp only [liftEta, liftS, hi, ↓reduceDIte, facePoint_def]
          split_ifs <;> rfl
        · have hpos : ((K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          simp only [liftEta, liftS, hi, ↓reduceIte, ↓reduceDIte, facePoint_of_notMem hi,
            Fin.val_succ, Fin.val_last]
          exact div_self hpos
      dsimp only [g]
      rw [faceRestriction_apply, hcard, hpt]
    · have hr_not : ¬(∀ i : Fin d, r i ≤ liftS s i) := fun hr ↦ hxbox (hcond.mp hr)
      rw [Set.indicator_of_notMem hxbox, zero_mul, ite_of_false hr_not]

/-! ### 2. Classical $L_\infty$ Koksma–Hlawka Inequality on $[0, 1]^d$ -/

private lemma volume_axisBox_zero_one (d : ℕ) :
    (volume : Measure (Fin d → ℝ)) (axisBox (0 : Fin d → ℝ) 1) = 1 := by
  rw [NumberTheory.Discrepancy.axisBox_def, Real.volume_pi_Ico]
  exact Finset.prod_eq_one fun _ _ ↦ by simp

private lemma volume_real_axisBox_zero_one (d : ℕ) :
    (volume : Measure (Fin d → ℝ)).real (axisBox (0 : Fin d → ℝ) 1) = 1 := by
  rw [NumberTheory.Discrepancy.volume_real_axisBox_zero (t := (1 : Fin d → ℝ))
    (fun _ ↦ zero_le_one)]
  exact Finset.prod_eq_one fun _ _ ↦ rfl

private lemma ae_eq_axisBox_zero_one_unitCube (d : ℕ) :
    (axisBox (0 : Fin d → ℝ) 1 : Set (Fin d → ℝ)) =ᵐ[volume] QMC.unitCube d := by
  have hsub : axisBox (0 : Fin d → ℝ) 1 ⊆ QMC.unitCube d := fun x hx ↦
    mem_unitCube.mpr fun i ↦ Set.Ico_subset_Icc_self (NumberTheory.Discrepancy.mem_axisBox.mp hx i)
  have hfin : volume (QMC.unitCube d) ≠ ⊤ := by rw [QMC.volume_unitCube]; exact ENNReal.one_ne_top
  exact MeasureTheory.ae_eq_of_subset_of_measure_ge hsub
    (by rw [volume_axisBox_zero_one, QMC.volume_unitCube])
    (NumberTheory.Discrepancy.measurableSet_axisBox 0 1).nullMeasurableSet hfin

private lemma abs_integral_uniformGrid_sub_quadrature_le (K : ℕ) {d N : ℕ} (hN : 1 ≤ N)
    {f : (Fin d → ℝ) → ℝ} (hf_var : HasBoundedHardyKrauseVariationCube f)
    {P : Fin N → Fin d → ℝ} (hP : ∀ k i, P k i ∈ Set.Ico (0 : ℝ) 1) :
    |(∫ x in QMC.unitCube d, f (uniformGridLowerPt K x)) -
        (∑ k : Fin N, f (uniformGridLowerPt K (P k))) / (N : ℝ)| ≤
      hardyKrauseVariationCube f * (linfStarDiscrepancy P / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hfin_box : (volume : Measure (Fin d → ℝ)) (axisBox (0 : Fin d → ℝ) 1) ≠ ⊤ := by
    rw [volume_axisBox_zero_one]; exact ENNReal.one_ne_top
  let U := (Finset.univ : Finset (Finset (Fin d))).filter (fun s ↦ s.Nonempty)
  let w (u : Finset (Fin d)) (s : Fin u.card → Fin (K + 1)) : ℝ :=
    boxAltDiff (faceRestriction u f)
      (cellLower (fun _ : Fin u.card ↦ uniformGrid1D K) s)
      (cellUpper (fun _ : Fin u.card ↦ uniformGrid1D K) s)
  let B (u : Finset (Fin d)) (s : Fin u.card → Fin (K + 1)) : Set (Fin d → ℝ) :=
    axisBox (0 : Fin d → ℝ) (uniformFaceUpperCorner K u s)
  let rhsFun (x : Fin d → ℝ) : ℝ :=
    f 1 + ∑ u ∈ U, (-1 : ℝ) ^ u.card *
      ∑ s : (Fin u.card → Fin (K + 1)), ((B u s).indicator (1 : (Fin d → ℝ) → ℝ) x) * w u s
  have hint_ind : ∀ (u : Finset (Fin d)) (s : Fin u.card → Fin (K + 1)),
      IntegrableOn (fun x ↦ ((B u s).indicator (1 : (Fin d → ℝ) → ℝ) x) * w u s)
        (axisBox (0 : Fin d → ℝ) 1) volume := by
    intro u s
    have h1 : IntegrableOn (1 : (Fin d → ℝ) → ℝ) (axisBox (0 : Fin d → ℝ) 1) volume :=
      MeasureTheory.integrableOn_const hfin_box
    exact (h1.indicator (NumberTheory.Discrepancy.measurableSet_axisBox _ _)).mul_const (w u s)
  have hint_val : ∀ (u : Finset (Fin d)) (s : Fin u.card → Fin (K + 1)),
      (∫ x in axisBox (0 : Fin d → ℝ) 1,
        ((B u s).indicator (1 : (Fin d → ℝ) → ℝ) x) * w u s) =
      volume.real (B u s) * w u s := by
    intro u s
    rw [MeasureTheory.integral_mul_const,
      MeasureTheory.setIntegral_indicator (NumberTheory.Discrepancy.measurableSet_axisBox _ _),
      Set.inter_eq_right.mpr (axisBox_zero_uniformFaceUpperCorner_subset K u s)]
    simp only [Pi.one_apply, MeasureTheory.setIntegral_one_eq_measureReal]; rfl
  have hint_eq : (∫ x in QMC.unitCube d, f (uniformGridLowerPt K x)) =
      f 1 + ∑ u ∈ U, (-1 : ℝ) ^ u.card *
        ∑ s : (Fin u.card → Fin (K + 1)), volume.real (B u s) * w u s := by
    rw [← MeasureTheory.setIntegral_congr_set (ae_eq_axisBox_zero_one_unitCube d)]
    have hcongr : (∫ x in axisBox (0 : Fin d → ℝ) 1, f (uniformGridLowerPt K x)) =
        ∫ x in axisBox (0 : Fin d → ℝ) 1, rhsFun x :=
      MeasureTheory.setIntegral_congr_fun
        (NumberTheory.Discrepancy.measurableSet_axisBox 0 1) fun x hx ↦
          uniformGridZaremba_identity K f (NumberTheory.Discrepancy.mem_axisBox.mp hx)
    rw [hcongr]
    have hconst_int : IntegrableOn (fun _ : Fin d → ℝ ↦ f 1)
        (axisBox (0 : Fin d → ℝ) 1) volume :=
      MeasureTheory.integrableOn_const hfin_box
    have hsum_int : IntegrableOn (fun x ↦ ∑ u ∈ U, (-1 : ℝ) ^ u.card *
        ∑ s : (Fin u.card → Fin (K + 1)), ((B u s).indicator 1 x) * w u s)
        (axisBox (0 : Fin d → ℝ) 1) volume :=
      MeasureTheory.integrable_finsetSum U fun u _ ↦
        (MeasureTheory.integrable_finsetSum Finset.univ fun s _ ↦ hint_ind u s).const_mul _
    dsimp only [rhsFun]
    rw [MeasureTheory.integral_add hconst_int hsum_int, MeasureTheory.setIntegral_const,
      volume_real_axisBox_zero_one, one_smul,
      MeasureTheory.integral_finsetSum U fun u _ ↦
        (MeasureTheory.integrable_finsetSum Finset.univ fun s _ ↦ hint_ind u s).const_mul _]
    congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum Finset.univ fun s _ ↦ hint_ind u s]
    congr 1; exact Finset.sum_congr rfl fun s _ ↦ hint_val u s
  have hquad_eq : (∑ k : Fin N, f (uniformGridLowerPt K (P k))) / (N : ℝ) =
      f 1 + ∑ u ∈ U, (-1 : ℝ) ^ u.card *
        ∑ s : (Fin u.card → Fin (K + 1)), ((pointCount P (B u s) : ℝ) / (N : ℝ)) * w u s := by
    have hpt : ∀ k : Fin N, f (uniformGridLowerPt K (P k)) = rhsFun (P k) :=
      fun k ↦ uniformGridZaremba_identity K f (hP k)
    simp_rw [hpt, rhsFun]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, add_div, mul_div_cancel_left₀ (f 1) hN_pos.ne']
    congr 1
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp_rw [← Finset.mul_sum, mul_div_assoc]
    congr 1
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp_rw [← Finset.sum_mul, ← NumberTheory.Discrepancy.cast_pointCount_eq_sum_indicator,
      mul_div_right_comm]
  have hdiff : (∫ x in QMC.unitCube d, f (uniformGridLowerPt K x)) -
        (∑ k : Fin N, f (uniformGridLowerPt K (P k))) / (N : ℝ) =
      -(∑ u ∈ U, (-1 : ℝ) ^ u.card *
        ∑ s : (Fin u.card → Fin (K + 1)), (localDiscrepancy P (B u s) / (N : ℝ)) * w u s) := by
    rw [hint_eq, hquad_eq]
    have hsub_u : (∑ u ∈ U, (-1 : ℝ) ^ u.card *
          ∑ s : (Fin u.card → Fin (K + 1)), volume.real (B u s) * w u s) -
        (∑ u ∈ U, (-1 : ℝ) ^ u.card *
          ∑ s : (Fin u.card → Fin (K + 1)), ((pointCount P (B u s) : ℝ) / (N : ℝ)) * w u s) =
      -(∑ u ∈ U, (-1 : ℝ) ^ u.card *
        ∑ s : (Fin u.card → Fin (K + 1)), (localDiscrepancy P (B u s) / (N : ℝ)) * w u s) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← mul_sub, ← mul_neg]
      congr 1
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [NumberTheory.Discrepancy.localDiscrepancy_def, sub_div,
        mul_div_cancel_left₀ _ hN_pos.ne']
      ring
    linarith
  rw [hdiff, abs_neg]
  calc |∑ u ∈ U, (-1 : ℝ) ^ u.card *
          ∑ s : (Fin u.card → Fin (K + 1)), (localDiscrepancy P (B u s) / (N : ℝ)) * w u s|
      ≤ ∑ u ∈ U, |(-1 : ℝ) ^ u.card *
          ∑ s : (Fin u.card → Fin (K + 1)), (localDiscrepancy P (B u s) / (N : ℝ)) * w u s| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ U, ∑ s : (Fin u.card → Fin (K + 1)),
          (|localDiscrepancy P (B u s)| / (N : ℝ)) * |w u s| := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun s _ ↦ by
          rw [abs_mul, abs_div, abs_of_pos hN_pos]
    _ ≤ ∑ u ∈ U, ∑ s : (Fin u.card → Fin (K + 1)),
          (linfStarDiscrepancy P / (N : ℝ)) * |w u s| := by
        refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
        refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hN_pos.le) (abs_nonneg _)
        exact NumberTheory.Discrepancy.abs_localDiscrepancy_le_linfStarDiscrepancy P
          (uniformFaceUpperCorner_mem_Icc K u s)
    _ = (∑ u ∈ U, gridVitaliSum (faceRestriction u f) (fun _ ↦ uniformGrid1D K)) *
          (linfStarDiscrepancy P / (N : ℝ)) := by
        have h1 : ∀ u ∈ U, (∑ s : (Fin u.card → Fin (K + 1)),
              (linfStarDiscrepancy P / (N : ℝ)) * |w u s|) =
            gridVitaliSum (faceRestriction u f) (fun _ ↦ uniformGrid1D K) *
              (linfStarDiscrepancy P / (N : ℝ)) := fun u _ ↦ by
          rw [← Finset.mul_sum, mul_comm]; rfl
        rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
    _ ≤ hardyKrauseVariationCube f * (linfStarDiscrepancy P / (N : ℝ)) := by
        rw [hardyKrauseVariationCube_eq_sum hf_var]
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun u hu ↦ ?_)
          (div_nonneg (NumberTheory.Discrepancy.linfStarDiscrepancy_nonneg P) hN_pos.le)
        exact gridVitaliSum_le_vitaliVariationCube
          ((hasBoundedHardyKrauseVariationCube_iff f).mp hf_var u (Finset.mem_filter.mp hu).2) _

/-- **Classical $L_\infty$ Koksma–Hlawka Inequality**: for any continuous function
$f : \mathbb{R}^d \to \mathbb{R}$ on $[0, 1]^d$ of bounded Hardy–Krause variation, any $N \ge 1$,
and any point configuration $\mathcal{P} : \mathrm{Fin}\,N \to [0, 1)^d$,
$\bigl|\int_{[0, 1]^d} f(x)\,dx - \frac{1}{N} \sum_{k=0}^{N-1} f(\mathcal{P}_k)\bigr|
\le V_{\mathrm{HK}}(f) \cdot \frac{D_N^*(\mathcal{P})}{N}$. -/
theorem abs_integral_unitCube_sub_quadrature_le {d N : ℕ} (hN : 1 ≤ N)
    {f : (Fin d → ℝ) → ℝ} (hf_cont : ContinuousOn f (QMC.unitCube d))
    (hf_var : HasBoundedHardyKrauseVariationCube f)
    {P : Fin N → Fin d → ℝ} (hP : ∀ k i, P k i ∈ Set.Ico (0 : ℝ) 1) :
    |(∫ x in QMC.unitCube d, f x) - (∑ k : Fin N, f (P k)) / (N : ℝ)| ≤
      hardyKrauseVariationCube f * (linfStarDiscrepancy P / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hfin_box : (volume : Measure (Fin d → ℝ)) (axisBox (0 : Fin d → ℝ) 1) ≠ ⊤ := by
    rw [volume_axisBox_zero_one]; exact ENNReal.one_ne_top
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hunif : UniformContinuousOn f (QMC.unitCube d) :=
    (QMC.isCompact_unitCube d).uniformContinuousOn_of_continuous hf_cont
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  have hmesh_lt : 1 / ((K + 1 : ℕ) : ℝ) < δ := by
    have hK1 : 1 / δ < ((K + 1 : ℕ) : ℝ) := hK.trans (by exact_mod_cast Nat.lt_succ_self K)
    have hposK : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
    rwa [div_lt_iff₀ hδ_pos, ← div_lt_iff₀' hposK] at hK1
  have hclose : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Set.Ico (0 : ℝ) 1) →
      |f x - f (uniformGridLowerPt K x)| ≤ ε / 2 := by
    intro x hx
    have hx_mem : x ∈ QMC.unitCube d := mem_unitCube.mpr fun i ↦ Set.Ico_subset_Icc_self (hx i)
    have hdist : dist x (uniformGridLowerPt K x) < δ := by
      rw [dist_pi_lt_iff hδ_pos]; intro i; rw [Real.dist_eq]
      exact (abs_sub_uniformGridLowerPt_lt K hx i).trans hmesh_lt
    exact (Real.dist_eq _ _ ▸ hδ x hx_mem (uniformGridLowerPt K x)
      (uniformGridLowerPt_mem_unitCube K x) hdist).le
  have hint_f : IntegrableOn f (axisBox (0 : Fin d → ℝ) 1) volume :=
    (hf_cont.integrableOn_compact (QMC.isCompact_unitCube d)).mono_set fun x hx ↦
      mem_unitCube.mpr fun i ↦ Set.Ico_subset_Icc_self
        (NumberTheory.Discrepancy.mem_axisBox.mp hx i)
  have hint_fK : IntegrableOn (fun x ↦ f (uniformGridLowerPt K x))
      (axisBox (0 : Fin d → ℝ) 1) volume := by
    let U := (Finset.univ : Finset (Finset (Fin d))).filter (fun s ↦ s.Nonempty)
    have hconst : IntegrableOn (fun _ : Fin d → ℝ ↦ f 1) (axisBox (0 : Fin d → ℝ) 1) volume :=
      MeasureTheory.integrableOn_const hfin_box
    have h1 : IntegrableOn (1 : (Fin d → ℝ) → ℝ) (axisBox (0 : Fin d → ℝ) 1) volume :=
      MeasureTheory.integrableOn_const hfin_box
    have hsum : IntegrableOn (fun x ↦ ∑ u ∈ U, (-1 : ℝ) ^ u.card *
        ∑ s : (Fin u.card → Fin (K + 1)),
          ((axisBox (0 : Fin d → ℝ) (uniformFaceUpperCorner K u s)).indicator 1 x) *
            boxAltDiff (faceRestriction u f) (cellLower (fun _ ↦ uniformGrid1D K) s)
              (cellUpper (fun _ ↦ uniformGrid1D K) s))
        (axisBox (0 : Fin d → ℝ) 1) volume :=
      MeasureTheory.integrable_finsetSum U fun u _ ↦
        (MeasureTheory.integrable_finsetSum Finset.univ fun s _ ↦
          (h1.indicator (NumberTheory.Discrepancy.measurableSet_axisBox _ _)).mul_const
            _).const_mul _
    exact (hconst.add hsum).congr_fun
      (fun x hx ↦ (uniformGridZaremba_identity K f
        (NumberTheory.Discrepancy.mem_axisBox.mp hx)).symm)
      (NumberTheory.Discrepancy.measurableSet_axisBox 0 1)
  have hint_err : |(∫ x in QMC.unitCube d, f x) -
      (∫ x in QMC.unitCube d, f (uniformGridLowerPt K x))| ≤ ε / 2 := by
    rw [← MeasureTheory.setIntegral_congr_set (ae_eq_axisBox_zero_one_unitCube d),
      ← MeasureTheory.setIntegral_congr_set (ae_eq_axisBox_zero_one_unitCube d),
      ← MeasureTheory.integral_sub hint_f hint_fK]
    calc |∫ x in axisBox (0 : Fin d → ℝ) 1, (f x - f (uniformGridLowerPt K x))|
        ≤ ∫ x in axisBox (0 : Fin d → ℝ) 1, |f x - f (uniformGridLowerPt K x)| := by
          simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
            (fun x : Fin d → ℝ ↦ f x - f (uniformGridLowerPt K x))
      _ ≤ ∫ _ in axisBox (0 : Fin d → ℝ) 1, (ε / 2) :=
          MeasureTheory.setIntegral_mono_on (hint_f.sub hint_fK).norm
            (MeasureTheory.integrableOn_const hfin_box)
            (NumberTheory.Discrepancy.measurableSet_axisBox 0 1)
            fun x hx ↦ hclose x (NumberTheory.Discrepancy.mem_axisBox.mp hx)
      _ = ε / 2 := by
          rw [MeasureTheory.setIntegral_const, volume_real_axisBox_zero_one, one_smul]
  have hquad_err : |(∑ k : Fin N, f (uniformGridLowerPt K (P k))) / (N : ℝ) -
      (∑ k : Fin N, f (P k)) / (N : ℝ)| ≤ ε / 2 := by
    rw [← sub_div, abs_div, abs_of_pos hN_pos, ← Finset.sum_sub_distrib, div_le_iff₀ hN_pos]
    calc |∑ k : Fin N, (f (uniformGridLowerPt K (P k)) - f (P k))|
        ≤ ∑ k : Fin N, |f (uniformGridLowerPt K (P k)) - f (P k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin N, (ε / 2) :=
          Finset.sum_le_sum fun k _ ↦ by rw [abs_sub_comm]; exact hclose (P k) (hP k)
      _ = (ε / 2) * (N : ℝ) := by simp [mul_comm]
  have hK_kh := abs_integral_uniformGrid_sub_quadrature_le K hN hf_var hP
  calc |(∫ x in QMC.unitCube d, f x) - (∑ k : Fin N, f (P k)) / (N : ℝ)|
      = |((∫ x in QMC.unitCube d, f x) - (∫ x in QMC.unitCube d, f (uniformGridLowerPt K x))) +
          ((∫ x in QMC.unitCube d, f (uniformGridLowerPt K x)) -
            (∑ k : Fin N, f (uniformGridLowerPt K (P k))) / (N : ℝ)) +
          ((∑ k : Fin N, f (uniformGridLowerPt K (P k))) / (N : ℝ) -
            (∑ k : Fin N, f (P k)) / (N : ℝ))| := by ring_nf
    _ ≤ |(∫ x in QMC.unitCube d, f x) - (∫ x in QMC.unitCube d, f (uniformGridLowerPt K x))| +
          |(∫ x in QMC.unitCube d, f (uniformGridLowerPt K x)) -
            (∑ k : Fin N, f (uniformGridLowerPt K (P k))) / (N : ℝ)| +
          |(∑ k : Fin N, f (uniformGridLowerPt K (P k))) / (N : ℝ) -
            (∑ k : Fin N, f (P k)) / (N : ℝ)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ ε / 2 + hardyKrauseVariationCube f * (linfStarDiscrepancy P / (N : ℝ)) + ε / 2 :=
        add_le_add (add_le_add hint_err hK_kh) hquad_err
    _ = hardyKrauseVariationCube f * (linfStarDiscrepancy P / (N : ℝ)) + ε := by ring

/-- Smooth specialization of Koksma–Hlawka on $[0, 1]^d$ for $C^d$ integrands. -/
theorem abs_integral_unitCube_sub_quadrature_le_of_contDiff {d N : ℕ} (hN : 1 ≤ N)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ d f)
    {P : Fin N → Fin d → ℝ} (hP : ∀ k i, P k i ∈ Set.Ico (0 : ℝ) 1) :
    |(∫ x in QMC.unitCube d, f x) - (∑ k : Fin N, f (P k)) / (N : ℝ)| ≤
      hardyKrauseVariationCube f * (linfStarDiscrepancy P / (N : ℝ)) :=
  abs_integral_unitCube_sub_quadrature_le hN hf.continuous.continuousOn
    (hasBoundedHardyKrauseVariationCube_of_contDiff hf) hP

/-- Deterministic $O((\log N)^d / N)$ Halton quadrature error bound on $[0, 1]^d$. -/
theorem exists_haltonSeq_quadrature_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ f : (Fin d → ℝ) → ℝ,
      ContinuousOn f (QMC.unitCube d) → HasBoundedHardyKrauseVariationCube f →
      |(∫ x in QMC.unitCube d, f x) - (∑ k : Fin N, f (haltonSeq d (k.val + 1))) / (N : ℝ)| ≤
        C * hardyKrauseVariationCube f * (Real.log (N : ℝ)) ^ d / (N : ℝ) := by
  obtain ⟨C, hC_pos, hHalton⟩ := NumberTheory.Discrepancy.exists_seqStarDiscrepancy_haltonSeq_le d
  refine ⟨C, hC_pos, fun N hN f hf_cont hf_var ↦ ?_⟩
  have hP : ∀ (k : Fin N) (i : Fin d), seqPrefix (haltonSeq d) N k i ∈ Set.Ico (0 : ℝ) 1 :=
    fun _ _ ↦ NumberTheory.Discrepancy.radicalInverse_mem_Ico _ _
  have hkh := abs_integral_unitCube_sub_quadrature_le (by omega : 1 ≤ N) hf_cont hf_var hP
  calc |(∫ x in QMC.unitCube d, f x) - (∑ k : Fin N, f (haltonSeq d (k.val + 1))) / (N : ℝ)|
      ≤ hardyKrauseVariationCube f * seqStarDiscrepancy (haltonSeq d) N := hkh
    _ ≤ hardyKrauseVariationCube f * (C * (Real.log (N : ℝ)) ^ d / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (hHalton N hN) (hardyKrauseVariationCube_nonneg f)
    _ = C * hardyKrauseVariationCube f * (Real.log (N : ℝ)) ^ d / (N : ℝ) := by ring

/-! ### 3. Symmetric-Cube Probability Measure, Transfer, and Symmetric Halton Quadrature -/

private lemma measurePreserving_affine1D :
    MeasurePreserving (fun t : ℝ ↦ 2 * t - 1)
      (Measure.restrict volume (Set.Icc (0 : ℝ) 1))
      Analysis.unitIntervalProbMeasure where
  measurable := (continuous_const.mul continuous_id |>.sub continuous_const).measurable
  map_eq := by
    have hm : Measurable (fun t : ℝ ↦ 2 * t - 1) :=
      (continuous_const.mul continuous_id |>.sub continuous_const).measurable
    ext s hs
    rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs),
      Analysis.unitIntervalProbMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply hs]
    have hset : (fun t : ℝ ↦ 2 * t - 1) ⁻¹' s ∩ Set.Icc (0 : ℝ) 1 =
        (2 * ·) ⁻¹' ((· + (-1 : ℝ)) ⁻¹' (s ∩ Set.Icc (-1 : ℝ) 1)) := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
      exact ⟨fun ⟨hts, ht0, ht1⟩ ↦ ⟨by simpa [sub_eq_add_neg] using hts, by linarith, by linarith⟩,
        fun ⟨hts, ht0, ht1⟩ ↦ ⟨by simpa [sub_eq_add_neg] using hts, by linarith, by linarith⟩⟩
    rw [hset, Real.volume_preimage_mul_left (two_ne_zero : (2 : ℝ) ≠ 0),
      MeasureTheory.measure_preimage_add_right, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
      ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]

/-- `unitToSymmCube` as a topological homeomorphism $\mathbb{R}^J \simeqₜ \mathbb{R}^J$. -/
noncomputable def unitToSymmCubeHomeomorph (J : ℕ) : (Fin J → ℝ) ≃ₜ (Fin J → ℝ) :=
  { toFun := unitToSymmCube, invFun := symmToUnitCube,
    left_inv := symmToUnitCube_unitToSymmCube, right_inv := unitToSymmCube_symmToUnitCube,
    continuous_toFun := continuous_unitToSymmCube,
    continuous_invFun := continuous_symmToUnitCube }

/-- `unitToSymmCube` is measure-preserving from Lebesgue measure restricted to $[0, 1]^J$ onto
`Analysis.truncParamMeasure J`. -/
theorem measurePreserving_unitToSymmCube (J : ℕ) :
    MeasurePreserving (unitToSymmCube : (Fin J → ℝ) → Fin J → ℝ)
      (Measure.restrict volume (QMC.unitCube J)) (Analysis.truncParamMeasure J) := by
  have hres : Measure.restrict (volume : Measure (Fin J → ℝ)) (QMC.unitCube J) =
      Measure.pi fun _ : Fin J ↦ Measure.restrict (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) := by
    rw [QMC.unitCube_def, ← MeasureTheory.Measure.restrict_pi_pi]; rfl
  rw [hres, Analysis.truncParamMeasure_def]
  exact MeasureTheory.measurePreserving_pi _ _ fun _ ↦ measurePreserving_affine1D

/-- Change-of-variables identity equating integration against `Analysis.truncParamMeasure J` with
integration of `g ∘ unitToSymmCube` over `QMC.unitCube J`. -/
theorem integral_truncParamMeasure (J : ℕ) (g : (Fin J → ℝ) → ℝ) :
    ∫ y, g y ∂(Analysis.truncParamMeasure J) = ∫ x in QMC.unitCube J, g (unitToSymmCube x) :=
  ((measurePreserving_unitToSymmCube J).integral_comp
    (unitToSymmCubeHomeomorph J).measurableEmbedding g).symm

/-- **Symmetric-Cube $L_\infty$ Koksma–Hlawka Inequality**: for any continuous function
$g : \mathbb{R}^J \to \mathbb{R}$ on $[-1, 1]^J$ of bounded symmetric-cube Hardy–Krause variation,
any $N \ge 1$, and any point set $\mathcal{P} : \mathrm{Fin}\,N \to [0, 1)^J$,
$\bigl|\int g\,d\mu_J - \frac{1}{N} \sum_{k=0}^{N-1} g(\Phi_J(\mathcal{P}_k))\bigr|
\le V_{\mathrm{HK}}^{[-1, 1]^J}(g) \cdot \frac{D_N^*(\mathcal{P})}{N}$. -/
theorem abs_integral_truncParamCube_sub_quadrature_le {J N : ℕ} (hN : 1 ≤ N)
    {g : (Fin J → ℝ) → ℝ} (hg_cont : ContinuousOn g (Analysis.truncParamCube J))
    (hg_var : HasBoundedHardyKrauseVariationSymmCube g)
    {P : Fin N → Fin J → ℝ} (hP : ∀ k i, P k i ∈ Set.Ico (0 : ℝ) 1) :
    |(∫ y, g y ∂(Analysis.truncParamMeasure J)) -
        (∑ k : Fin N, g (unitToSymmCube (P k))) / (N : ℝ)| ≤
      hardyKrauseVariationSymmCube g * (linfStarDiscrepancy P / (N : ℝ)) := by
  rw [integral_truncParamMeasure, hardyKrauseVariationSymmCube_eq_cube]
  exact abs_integral_unitCube_sub_quadrature_le hN
    (hg_cont.comp continuous_unitToSymmCube.continuousOn
      fun _ hx ↦ unitToSymmCube_mem_truncParamCube_iff.mpr hx) hg_var hP

/-- The $J$-dimensional symmetric Halton sequence $\Phi_J(\mathrm{Halton}_J(n)) \in [-1, 1)^J
\subseteq [-1, 1]^J$. -/
@[expose] noncomputable def haltonSymmSeq (J : ℕ) (n : ℕ) : Fin J → ℝ :=
  unitToSymmCube (haltonSeq J n)

theorem haltonSymmSeq_def (J n : ℕ) : haltonSymmSeq J n = unitToSymmCube (haltonSeq J n) := rfl

@[simp, grind =] theorem haltonSymmSeq_apply (J n : ℕ) (i : Fin J) :
    haltonSymmSeq J n i = 2 * haltonSeq J n i - 1 := rfl

/-- Every coordinate of `haltonSymmSeq J n` lies in the half-open interval $[-1, 1)$. -/
theorem haltonSymmSeq_apply_mem_Ico (J n : ℕ) (i : Fin J) :
    haltonSymmSeq J n i ∈ Set.Ico (-1 : ℝ) 1 := by
  have h := NumberTheory.Discrepancy.radicalInverse_mem_Ico (Nat.nth Nat.Prime i.val) n
  simp only [haltonSymmSeq_apply, NumberTheory.Discrepancy.haltonSeq_apply, Set.mem_Ico] at h ⊢
  exact ⟨by linarith, by linarith⟩

/-- Every point of `haltonSymmSeq J` lies in the compact symmetric cube
`Analysis.truncParamCube J`. -/
theorem haltonSymmSeq_mem_truncParamCube (J n : ℕ) :
    haltonSymmSeq J n ∈ Analysis.truncParamCube J :=
  Analysis.mem_truncParamCube.mpr fun i ↦
    Set.Ico_subset_Icc_self (haltonSymmSeq_apply_mem_Ico J n i)

/-- **Deterministic Quasi–Monte Carlo Error Bound for Symmetric Halton Quadrature**:
for every dimension $J \in \mathbb{N}$, there exists $C > 0$ such that for all $N \ge 2$ and all
continuous $g : \mathbb{R}^J \to \mathbb{R}$ on $[-1, 1]^J$ with bounded Hardy–Krause variation on
$[-1, 1]^J$, the $N$-point symmetric Halton quadrature error is bounded by
$C \cdot V_{\mathrm{HK}}^{[-1, 1]^J}(g) \cdot (\log N)^J / N$. -/
theorem exists_haltonSymmSeq_quadrature_bound (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ g : (Fin J → ℝ) → ℝ,
      ContinuousOn g (Analysis.truncParamCube J) → HasBoundedHardyKrauseVariationSymmCube g →
      |(∫ y, g y ∂(Analysis.truncParamMeasure J)) -
          (∑ k : Fin N, g (haltonSymmSeq J (k.val + 1))) / (N : ℝ)| ≤
        C * hardyKrauseVariationSymmCube g * (Real.log (N : ℝ)) ^ J / (N : ℝ) := by
  obtain ⟨C, hC_pos, hHalton⟩ := NumberTheory.Discrepancy.exists_seqStarDiscrepancy_haltonSeq_le J
  refine ⟨C, hC_pos, fun N hN g hg_cont hg_var ↦ ?_⟩
  have hP : ∀ (k : Fin N) (i : Fin J), seqPrefix (haltonSeq J) N k i ∈ Set.Ico (0 : ℝ) 1 :=
    fun _ _ ↦ NumberTheory.Discrepancy.radicalInverse_mem_Ico _ _
  have hkh := abs_integral_truncParamCube_sub_quadrature_le (by omega : 1 ≤ N) hg_cont hg_var hP
  calc |(∫ y, g y ∂(Analysis.truncParamMeasure J)) -
          (∑ k : Fin N, g (haltonSymmSeq J (k.val + 1))) / (N : ℝ)|
      ≤ hardyKrauseVariationSymmCube g * seqStarDiscrepancy (haltonSeq J) N := hkh
    _ ≤ hardyKrauseVariationSymmCube g * (C * (Real.log (N : ℝ)) ^ J / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (hHalton N hN) (hardyKrauseVariationSymmCube_nonneg g)
    _ = C * hardyKrauseVariationSymmCube g * (Real.log (N : ℝ)) ^ J / (N : ℝ) := by ring

/-- Smooth specialization of `exists_haltonSymmSeq_quadrature_bound` for $C^J$ integrands on
$\mathbb{R}^J$. -/
theorem exists_haltonSymmSeq_quadrature_bound_of_contDiff (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ g : (Fin J → ℝ) → ℝ, ContDiff ℝ J g →
      |(∫ y, g y ∂(Analysis.truncParamMeasure J)) -
          (∑ k : Fin N, g (haltonSymmSeq J (k.val + 1))) / (N : ℝ)| ≤
        C * hardyKrauseVariationSymmCube g * (Real.log (N : ℝ)) ^ J / (N : ℝ) := by
  obtain ⟨C, hC_pos, hbound⟩ := exists_haltonSymmSeq_quadrature_bound J
  exact ⟨C, hC_pos, fun N hN g hg ↦ hbound N hN g hg.continuous.continuousOn
    (hasBoundedHardyKrauseVariationSymmCube_of_contDiff hg)⟩

/-! ### 4. Sharpness, Face-Term Necessity, and Jump-Spike Counterexamples -/

/-- Exact integral $\int_{[0, 1]^1} x_0\,dx = 1 / 2$ of the 1D linear coordinate function. -/
theorem integral_unitCube_fin_one_id :
    (∫ x in QMC.unitCube 1, x 0) = 1 / 2 := by
  have hint : IntegrableOn (fun x : Fin 1 → ℝ ↦ x 0) (QMC.unitCube 1) volume :=
    (continuous_apply 0).continuousOn.integrableOn_compact (QMC.isCompact_unitCube 1)
  rw [QMC.setIntegral_unitCube_succ hint]
  simp [volume_real_unitCube]

/-- Exact $L_\infty$ star discrepancy $D_1^*((0)) = 1$ of the single-point configuration at $0$. -/
theorem linfStarDiscrepancy_single_zero :
    linfStarDiscrepancy (fun (_ : Fin 1) (_ : Fin 1) ↦ (0 : ℝ)) = 1 := by
  classical
  let P : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  apply le_antisymm
  · simpa using NumberTheory.Discrepancy.linfStarDiscrepancy_le_card P
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := min (1 / 2) ε
    have hδ_pos : 0 < δ := lt_min (by norm_num) hε
    have hδ_le1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let t : Fin 1 → ℝ := fun _ ↦ δ
    have ht_mem : t ∈ Set.Icc (0 : Fin 1 → ℝ) 1 := ⟨fun _ ↦ hδ_pos.le, fun _ ↦ hδ_le1⟩
    have hcnt : pointCount P (axisBox 0 t) = 1 := by
      have hflt : (Finset.univ.filter fun k : Fin 1 ↦ P k ∈ axisBox 0 t) = Finset.univ := by
        ext k; simp [P, t, NumberTheory.Discrepancy.mem_axisBox, hδ_pos]
      rw [NumberTheory.Discrepancy.pointCount_eq_card_filter, hflt]; simp
    have hvol : volume.real (axisBox 0 t) = δ := by
      rw [NumberTheory.Discrepancy.volume_real_axisBox_zero (fun _ ↦ hδ_pos.le)]; simp
    have hloc : |localDiscrepancy P (axisBox 0 t)| = 1 - δ := by
      rw [NumberTheory.Discrepancy.localDiscrepancy_def, hcnt, hvol]
      simp only [Nat.cast_one, one_mul]
      exact abs_of_nonneg (by linarith)
    have hle := NumberTheory.Discrepancy.abs_localDiscrepancy_le_linfStarDiscrepancy P ht_mem
    have hδ_leε : δ ≤ ε := min_le_right _ _
    linarith

/-- Exact $L_\infty$ star discrepancy $D_1^*((1/2)) = 1/2$ of the single midpoint configuration. -/
theorem linfStarDiscrepancy_single_half :
    linfStarDiscrepancy (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 / 2 : ℝ)) = 1 / 2 := by
  classical
  let P : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1 / 2
  apply le_antisymm
  · rw [NumberTheory.Discrepancy.linfStarDiscrepancy_def]
    refine csSup_le ⟨|localDiscrepancy P (axisBox 0 0)|, 0,
        ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    change |localDiscrepancy P (axisBox 0 t)| ≤ 1 / 2
    have ht0 : 0 ≤ t 0 := ht.1 0
    have ht1 : t 0 ≤ 1 := ht.2 0
    have hvol : volume.real (axisBox 0 t) = t 0 := by
      rw [NumberTheory.Discrepancy.volume_real_axisBox_zero ht.1]; simp
    by_cases hle : t 0 ≤ 1 / 2
    · have hcnt : pointCount P (axisBox 0 t) = 0 := by
        rw [NumberTheory.Discrepancy.pointCount_eq_card_filter, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro _ _; rw [NumberTheory.Discrepancy.mem_axisBox]; intro hm
        have := (hm 0).2; dsimp [P] at this; linarith
      rw [NumberTheory.Discrepancy.localDiscrepancy_def, hcnt, hvol]
      simp only [Nat.cast_zero, zero_sub, abs_neg]
      rw [Nat.cast_one, one_mul, abs_of_nonneg ht0]
      exact hle
    · push Not at hle
      have hcnt : pointCount P (axisBox 0 t) = 1 := by
        have hflt : (Finset.univ.filter fun k : Fin 1 ↦ P k ∈ axisBox 0 t) = Finset.univ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            NumberTheory.Discrepancy.mem_axisBox]
          refine ⟨fun _ ↦ trivial, fun _ i ↦ ?_⟩
          rw [Subsingleton.elim i 0]; exact ⟨by norm_num [P], hle⟩
        rw [NumberTheory.Discrepancy.pointCount_eq_card_filter, hflt]; simp
      rw [NumberTheory.Discrepancy.localDiscrepancy_def, hcnt, hvol]
      simp only [Nat.cast_one, one_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - t 0)]
      linarith
  · let t : Fin 1 → ℝ := fun _ ↦ 1 / 2
    have ht_mem : t ∈ Set.Icc (0 : Fin 1 → ℝ) 1 :=
      ⟨fun _ ↦ by norm_num [t], fun _ ↦ by norm_num [t]⟩
    have hcnt : pointCount P (axisBox 0 t) = 0 := by
      rw [NumberTheory.Discrepancy.pointCount_eq_card_filter, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro _ _; simp [NumberTheory.Discrepancy.mem_axisBox, P, t]
    have hvol : volume.real (axisBox 0 t) = 1 / 2 := by
      rw [NumberTheory.Discrepancy.volume_real_axisBox_zero ht_mem.1]; simp [t]
    have hval : |localDiscrepancy P (axisBox 0 t)| = 1 / 2 := by
      rw [NumberTheory.Discrepancy.localDiscrepancy_def, hcnt, hvol]; norm_num
    calc (1 / 2 : ℝ) = |localDiscrepancy P (axisBox 0 t)| := hval.symm
      _ ≤ linfStarDiscrepancy P :=
          NumberTheory.Discrepancy.abs_localDiscrepancy_le_linfStarDiscrepancy P ht_mem

/-- Continuous 1D ramp $f_\varepsilon(x) = \min(x_0 / \varepsilon, 1)$ achieving $V_{\mathrm{HK}} =
1$ and $\int_0^1 f_\varepsilon = 1 - \varepsilon / 2$. -/
noncomputable def ramp1D (ε : ℝ) (x : Fin 1 → ℝ) : ℝ := min (x 0 / ε) 1

theorem continuousOn_ramp1D (ε : ℝ) : ContinuousOn (ramp1D ε) (QMC.unitCube 1) := by
  have hc0 : Continuous (fun x : Fin 1 → ℝ ↦ x 0) := continuous_apply 0
  exact ((hc0.div_const ε).min continuous_const).continuousOn

theorem hardyKrauseVariationCube_ramp1D {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    HasBoundedHardyKrauseVariationCube (ramp1D ε) ∧
      hardyKrauseVariationCube (ramp1D ε) = 1 := by
  have hmono : MonotoneOn (fun t : ℝ ↦ min (t / ε) 1) (Set.Icc (0 : ℝ) 1) :=
    fun _ _ _ _ hab ↦ min_le_min_right 1 (div_le_div_of_nonneg_right hab hε0.le)
  have hgrid : ∀ G : CubeGrid 1, gridVitaliSum (ramp1D ε) G = 1 := by
    intro G; rw [gridVitaliSum_def]
    have hcell : ∀ idx : (∀ i : Fin 1, Fin ((G i).len + 1)),
        |boxAltDiff (ramp1D ε) (cellLower G idx) (cellUpper G idx)| =
          min ((G 0).pts (idx 0).succ / ε) 1 - min ((G 0).pts (idx 0).castSucc / ε) 1 := by
      intro idx
      rw [boxAltDiff_fin_one, abs_of_nonneg]
      · rfl
      · exact sub_nonneg.mpr (hmono ((G 0).pts_mem_Icc _) ((G 0).pts_mem_Icc _)
          ((G 0).pts_castSucc_le_succ _))
    simp_rw [hcell]
    let eqv : Fin ((G 0).len + 1) ≃ (∀ i : Fin 1, Fin ((G i).len + 1)) :=
      { toFun := fun m i ↦ (Subsingleton.elim 0 i) ▸ m
        invFun := fun idx ↦ idx 0
        left_inv := fun _ ↦ rfl
        right_inv := fun idx ↦ funext fun i ↦ by cases Subsingleton.elim 0 i; rfl }
    rw [← eqv.sum_comp]
    have heqv0 : ∀ m : Fin ((G 0).len + 1), eqv m 0 = m := fun _ ↦ rfl
    simp_rw [heqv0]
    have htel : ∑ m : Fin ((G 0).len + 1),
        (min ((G 0).pts m.succ / ε) 1 - min ((G 0).pts m.castSucc / ε) 1) =
        min ((G 0).pts (Fin.last ((G 0).len + 1)) / ε) 1 - min ((G 0).pts 0 / ε) 1 := by
      let h : Fin ((G 0).len + 2) → ℝ := fun m ↦ min ((G 0).pts m / ε) 1
      have h0 := fin_tail_telescope h 0
      simp only [Fin.zero_le, ↓reduceIte] at h0
      dsimp only [h] at h0
      have hc0 : (0 : Fin ((G 0).len + 1)).castSucc = 0 := rfl
      rw [hc0] at h0
      linarith
    rw [htel, (G 0).pts_last, (G 0).pts_zero, zero_div, min_eq_left zero_le_one,
      min_eq_right ((one_le_div hε0).mpr hε1.le), sub_zero]
  have hev : eVitaliVariationCube (ramp1D ε) = 1 := by
    rw [eVitaliVariationCube_eq_iSup_gridVitaliSum]
    simp_rw [hgrid, ENNReal.ofReal_one, ciSup_const]
  refine ⟨?_, ?_⟩
  · rw [hasBoundedHardyKrauseVariationCube_def, eHardyKrauseVariationCube_fin_one, hev]
    exact ENNReal.one_ne_top
  · rw [hardyKrauseVariationCube_fin_one, vitaliVariationCube_def, hev, ENNReal.toReal_one]

theorem integral_unitCube_ramp1D {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∫ x in QMC.unitCube 1, ramp1D ε x) = 1 - ε / 2 := by
  have hramp_int : IntegrableOn (ramp1D ε) (QMC.unitCube 1) volume :=
    (continuousOn_ramp1D ε).integrableOn_compact (QMC.isCompact_unitCube 1)
  rw [QMC.setIntegral_unitCube_succ hramp_int]
  simp only [QMC.setIntegral_unitCube_zero, ramp1D, Fin.cons_zero]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ min (t / ε) 1) volume 0 ε :=
    (((continuous_id.div_const ε).min continuous_const).continuousOn).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ min (t / ε) 1) volume ε 1 :=
    (((continuous_id.div_const ε).min continuous_const).continuousOn).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hleft : (∫ t in (0 : ℝ)..ε, min (t / ε) 1) = ε / 2 := by
    have hcongr : Set.EqOn (fun t : ℝ ↦ min (t / ε) 1) (fun t ↦ (t ^ 1) * ε⁻¹)
        (Set.uIcc 0 ε) := by
      rw [Set.uIcc_of_le hε0.le]; intro t ht
      change min (t / ε) 1 = (t ^ 1) * ε⁻¹
      rw [pow_one, ← div_eq_mul_inv, min_eq_left ((div_le_one hε0).mpr ht.2)]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_mul_const, integral_pow]
    field_simp [hε0.ne']; ring
  have hright : (∫ t in ε..1, min (t / ε) 1) = 1 - ε := by
    have hcongr : Set.EqOn (fun t : ℝ ↦ min (t / ε) 1) (fun _ ↦ (1 : ℝ)) (Set.uIcc ε 1) := by
      rw [Set.uIcc_of_le hε1.le]; intro t ht
      exact min_eq_right ((one_le_div hε0).mpr ht.1)
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul,
      mul_one]
  rw [hleft, hright]; ring

/-- **Optimality of Multiplicative Constant $1$ in Koksma–Hlawka**: no constant $\kappa < 1$ can
replace $1$ on the right-hand side of `abs_integral_unitCube_sub_quadrature_le`, even for $d = 1$,
$N = 1$, and continuous integrands. -/
theorem not_forall_koksmaHlawka_lt_one {κ : ℝ} (hκ : κ < 1) :
    ¬ (∀ (f : (Fin 1 → ℝ) → ℝ), ContinuousOn f (QMC.unitCube 1) →
        HasBoundedHardyKrauseVariationCube f →
        ∀ (P : Fin 1 → Fin 1 → ℝ), (∀ k i, P k i ∈ Set.Ico (0 : ℝ) 1) →
          |(∫ x in QMC.unitCube 1, f x) - (∑ k : Fin 1, f (P k)) / (1 : ℝ)| ≤
            κ * hardyKrauseVariationCube f * (linfStarDiscrepancy P / (1 : ℝ))) := by
  intro hall
  let ε : ℝ := min (1 / 2) (1 - max κ 0)
  have hε0 : 0 < ε := lt_min (by norm_num) (by
    rcases le_or_gt κ 0 with h | h
    · rw [max_eq_right h]; norm_num
    · rw [max_eq_left h.le]; linarith)
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨hvar, hhk⟩ := hardyKrauseVariationCube_ramp1D hε0 hε1
  let P₀ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  have hP₀ : ∀ k i, P₀ k i ∈ Set.Ico (0 : ℝ) 1 := fun _ _ ↦ ⟨le_rfl, zero_lt_one⟩
  have hineq := hall (ramp1D ε) (continuousOn_ramp1D ε) hvar P₀ hP₀
  rw [integral_unitCube_ramp1D hε0 hε1, hhk, linfStarDiscrepancy_single_zero] at hineq
  have hf0 : (∑ k : Fin 1, ramp1D ε (P₀ k)) = 0 := by simp [ramp1D, P₀]
  rw [hf0] at hineq
  have hpos : 0 ≤ 1 - ε / 2 := by linarith
  simp only [div_one, sub_zero, mul_one, abs_of_nonneg hpos] at hineq
  have hε_le : ε ≤ 1 - max κ 0 := min_le_right _ _
  have hκ_le : κ ≤ max κ 0 := le_max_left _ _
  linarith

/-- **Necessity of Lower-Dimensional Anchored Face Terms ($d = 2$)**: the smooth coordinate
projection $f(x_0, x_1) = x_0$ on $[0, 1]^2$ has zero 2D Vitali variation, yet nonzero quadrature
error $1/2$ at $\mathcal{P}_0 = (0, 0)$. -/
theorem vitaliVariation_insufficient_dim_two :
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0
    let P : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 0
    ContinuousOn f (QMC.unitCube 2) ∧
      vitaliVariationCube f = 0 ∧
      |(∫ x in QMC.unitCube 2, f x) - (∑ k : Fin 1, f (P k)) / (1 : ℝ)| = 1 / 2 := by
  refine ⟨(continuous_apply 0).continuousOn, ?_, ?_⟩
  · have hzero : ∀ a b : Fin 2 → ℝ, boxAltDiff (fun x : Fin 2 → ℝ ↦ x 0) a b = 0 := by
      intro a b
      have hprod : (fun x : Fin 2 → ℝ ↦ x 0) =
          fun x ↦ ∏ i : Fin 2, (if i = 0 then x i else 1) := by
        ext x; rw [Fin.prod_univ_two]; simp
      rw [hprod, boxAltDiff_prod (fun i t ↦ if i = 0 then t else 1), Fin.prod_univ_two]; simp
    simp [vitaliVariationCube_def, eVitaliVariationCube_def, hzero]
  · have hint2 : IntegrableOn (fun x : Fin 2 → ℝ ↦ x 0) (QMC.unitCube 2) volume :=
      (continuous_apply 0).continuousOn.integrableOn_compact (QMC.isCompact_unitCube 2)
    have hint : (∫ x in QMC.unitCube 2, x 0) = 1 / 2 := by
      rw [QMC.setIntegral_unitCube_succ hint2]
      have h1 : ∀ t : ℝ, (∫ y in QMC.unitCube 1, (Fin.cons t y : Fin 2 → ℝ) 0) = t := fun t ↦ by
        simp only [Fin.cons_zero, MeasureTheory.setIntegral_const, volume_real_unitCube, one_smul]
      simp_rw [h1]; simp
    rw [hint]; norm_num

/-- Interior 1D jump spike $s(x) = \mathbf{1}_{\{x_0 = 1/2\}}(x)$ at $x_0 = 1/2$. -/
noncomputable def spikeMidpoint1D (x : Fin 1 → ℝ) : ℝ :=
  if x 0 = 1 / 2 then 1 else 0

/-- Jump-spike benchmark at $x_0 = 1/2$: zero Lebesgue integral, $V_{\mathrm{HK}}(s) = 2$, exact
Koksma–Hlawka equality $1 = 2 \cdot (1/2)$, strict failure of uniform-norm replacement
$1 \cdot (1/2) < 1$, and failure of odd-mesh uniform step approximations to converge at $1/2$. -/
theorem spikeMidpoint1D_properties :
    let P : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1 / 2
    (∫ x in QMC.unitCube 1, spikeMidpoint1D x) = 0 ∧
      HasBoundedHardyKrauseVariationCube spikeMidpoint1D ∧
      hardyKrauseVariationCube spikeMidpoint1D = 2 ∧
      |(∫ x in QMC.unitCube 1, spikeMidpoint1D x) -
          (∑ k : Fin 1, spikeMidpoint1D (P k)) / (1 : ℝ)| = 1 ∧
      (∀ m : ℕ, spikeMidpoint1D (uniformGridLowerPt (2 * m) (P 0)) = 0) := by
  intro P
  have hint : (∫ x in QMC.unitCube 1, spikeMidpoint1D x) = 0 := by
    have hae : spikeMidpoint1D =ᵐ[volume] (fun _ : Fin 1 → ℝ ↦ (0 : ℝ)) := by
      rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
      have hset : {a : Fin 1 → ℝ | ¬(spikeMidpoint1D a = 0)} =
          Set.pi Set.univ (fun _ : Fin 1 ↦ {(1 / 2 : ℝ)}) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_singleton_iff,
          forall_true_left, spikeMidpoint1D]
        refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
        · rw [Subsingleton.elim i 0]
          by_contra hne; exact h (ite_of_false hne 1 0)
        · rw [ite_of_true (h 0)]; norm_num
      rw [hset, MeasureTheory.volume_pi_pi]; simp
    rw [MeasureTheory.setIntegral_congr_ae (QMC.measurableSet_unitCube 1)
      (hae.mono fun _ hx _ ↦ hx)]; simp
  have hev : eVitaliVariationCube spikeMidpoint1D = 2 := by
    apply le_antisymm
    · have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [h2]
      refine eVitaliVariationCube_le_of_forall_gridVitaliSum_le fun G ↦ ?_
      rw [gridVitaliSum_def]
      let eqv : Fin ((G 0).len + 1) ≃ (∀ i : Fin 1, Fin ((G i).len + 1)) :=
        { toFun := fun m i ↦ (Subsingleton.elim 0 i) ▸ m, invFun := fun idx ↦ idx 0,
          left_inv := fun _ ↦ rfl,
          right_inv := fun idx ↦ funext fun i ↦ by cases Subsingleton.elim 0 i; rfl }
      rw [← eqv.sum_comp]
      have hterm : ∀ m : Fin ((G 0).len + 1),
          |boxAltDiff spikeMidpoint1D (cellLower G (eqv m)) (cellUpper G (eqv m))| =
            |spikeMidpoint1D (fun _ ↦ (G 0).pts m.succ) -
              spikeMidpoint1D (fun _ ↦ (G 0).pts m.castSucc)| := fun _ ↦ by
        rw [boxAltDiff_fin_one]; rfl
      simp_rw [hterm]
      by_cases hex : ∃ k : Fin ((G 0).len + 2), (G 0).pts k = 1 / 2
      · obtain ⟨k₀, hk₀⟩ := hex
        have hk0_pos : 0 < k₀.val := by
          by_contra h0; push Not at h0
          have hk : k₀ = 0 := Fin.ext (Nat.eq_zero_of_le_zero h0)
          rw [hk, (G 0).pts_zero] at hk₀; norm_num at hk₀
        have hk0_lt : k₀.val < (G 0).len + 1 := by
          by_contra hlast
          have hk : k₀ = Fin.last ((G 0).len + 1) := Fin.ext (by dsimp [Fin.last]; omega)
          rw [hk, (G 0).pts_last] at hk₀; norm_num at hk₀
        let m₁ : Fin ((G 0).len + 1) := ⟨k₀.val - 1, by omega⟩
        let m₂ : Fin ((G 0).len + 1) := ⟨k₀.val, hk0_lt⟩
        have hvanish : ∀ m : Fin ((G 0).len + 1), m ≠ m₁ → m ≠ m₂ →
            |spikeMidpoint1D (fun _ ↦ (G 0).pts m.succ) -
              spikeMidpoint1D (fun _ ↦ (G 0).pts m.castSucc)| = 0 := by
          intro m hm1 hm2
          have hs_ne : (G 0).pts m.succ ≠ 1 / 2 := fun hs ↦
            hm1 (Fin.ext (Nat.eq_sub_of_add_eq
              (congrArg Fin.val ((G 0).strictMono_pts.injective (hs.trans hk₀.symm)))))
          have hc_ne : (G 0).pts m.castSucc ≠ 1 / 2 := fun hc ↦ by
            have hk : m.castSucc = k₀ := (G 0).strictMono_pts.injective (hc.trans hk₀.symm)
            have hv : m.val = k₀.val := by simpa using congrArg Fin.val hk
            exact hm2 (Fin.ext hv)
          dsimp only [spikeMidpoint1D]
          rw [ite_of_false hs_ne, ite_of_false hc_ne]; norm_num
        have hle_each : ∀ m : Fin ((G 0).len + 1),
            |spikeMidpoint1D (fun _ ↦ (G 0).pts m.succ) -
              spikeMidpoint1D (fun _ ↦ (G 0).pts m.castSucc)| ≤ 1 := by
          intro m; dsimp only [spikeMidpoint1D]; split_ifs <;> norm_num
        have hsub_pair : ∀ m : Fin ((G 0).len + 1),
            |spikeMidpoint1D (fun _ ↦ (G 0).pts m.succ) -
              spikeMidpoint1D (fun _ ↦ (G 0).pts m.castSucc)| ≤
            (if m ∈ ({m₁, m₂} : Finset _) then (1 : ℝ) else 0) := by
          intro m; by_cases hm : m ∈ ({m₁, m₂} : Finset _)
          · simp only [hm, ↓reduceIte]; exact hle_each m
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
            rw [hvanish m hm.1 hm.2]; simp [hm.1, hm.2]
        calc ∑ m : Fin ((G 0).len + 1),
              |spikeMidpoint1D (fun _ ↦ (G 0).pts m.succ) -
                spikeMidpoint1D (fun _ ↦ (G 0).pts m.castSucc)|
            ≤ ∑ m : Fin ((G 0).len + 1), if m ∈ ({m₁, m₂} : Finset _) then (1 : ℝ) else 0 :=
              Finset.sum_le_sum fun m _ ↦ hsub_pair m
          _ ≤ (({m₁, m₂} : Finset _).card : ℝ) := by
              rw [← Finset.sum_filter]
              have hflt : Finset.univ.filter (fun m ↦ m ∈ ({m₁, m₂} : Finset _)) = {m₁, m₂} := by
                ext m; simp
              rw [hflt]; simp
          _ ≤ 2 := by exact_mod_cast Finset.card_le_two
      · push Not at hex
        have h0 : ∀ m : Fin ((G 0).len + 1),
            |spikeMidpoint1D (fun _ ↦ (G 0).pts m.succ) -
              spikeMidpoint1D (fun _ ↦ (G 0).pts m.castSucc)| = 0 := fun m ↦ by
          dsimp only [spikeMidpoint1D]
          rw [ite_of_false (hex m.succ), ite_of_false (hex m.castSucc)]; norm_num
        simp [h0]
    · let G₁ : CubeGrid 1 := fun _ ↦ uniformGrid1D 1
      have hval : gridVitaliSum spikeMidpoint1D G₁ = 2 := by
        rw [gridVitaliSum_def]
        let eqv : Fin 2 ≃ (∀ i : Fin 1, Fin ((G₁ i).len + 1)) :=
          { toFun := fun m _ ↦ m, invFun := fun idx ↦ idx 0, left_inv := fun _ ↦ rfl,
            right_inv := fun idx ↦ funext fun i ↦ by rw [Subsingleton.elim i 0] }
        rw [← eqv.sum_comp, Fin.sum_univ_two]
        change |boxAltDiff spikeMidpoint1D (cellLower G₁ (fun _ ↦ 0)) (cellUpper G₁ (fun _ ↦ 0))| +
            |boxAltDiff spikeMidpoint1D (cellLower G₁ (fun _ ↦ 1)) (cellUpper G₁ (fun _ ↦ 1))| = 2
        rw [boxAltDiff_fin_one, boxAltDiff_fin_one]
        have hl0 : cellLower G₁ (fun _ ↦ 0) 0 = 0 := by
          change (((0 : Fin 2).castSucc.val : ℕ) : ℝ) / 2 = 0; norm_num
        have hu0 : cellUpper G₁ (fun _ ↦ 0) 0 = 1 / 2 := by
          change (((0 : Fin 2).succ.val : ℕ) : ℝ) / 2 = 1 / 2; norm_num
        have hl1 : cellLower G₁ (fun _ ↦ 1) 0 = 1 / 2 := by
          change (((1 : Fin 2).castSucc.val : ℕ) : ℝ) / 2 = 1 / 2; norm_num
        have hu1 : cellUpper G₁ (fun _ ↦ 1) 0 = 1 := by
          change (((1 : Fin 2).succ.val : ℕ) : ℝ) / 2 = 1; norm_num
        dsimp only [spikeMidpoint1D]; rw [hu0, hl0, hu1, hl1]; norm_num
      have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [h2, ← hval]; exact ofReal_gridVitaliSum_le_eVitaliVariationCube spikeMidpoint1D G₁
  refine ⟨hint, ?_, ?_, ?_, ?_⟩
  · rw [hasBoundedHardyKrauseVariationCube_def, eHardyKrauseVariationCube_fin_one, hev]
    exact ENNReal.ofNat_ne_top
  · rw [hardyKrauseVariationCube_fin_one, vitaliVariationCube_def, hev]; norm_num
  · rw [hint]; simp [P, spikeMidpoint1D]
  · intro m
    have hfl : (uniformCellIdx (2 * m) (1 / 2 : ℝ)).val = m := by
      rw [uniformCellIdx_val_of_mem_Ico (2 * m) ⟨by norm_num, by norm_num⟩]
      have hval : ((2 * m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) = (m : ℝ) + 1 / 2 := by push_cast; ring
      rw [hval]; exact (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith, by linarith⟩
    have hne : uniformGridLowerPt (2 * m) (P 0) 0 ≠ 1 / 2 := by
      rw [uniformGridLowerPt_apply]; dsimp only [P]; rw [hfl]
      have hpos : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      intro heq; rw [div_eq_div_iff hpos two_ne_zero] at heq
      have hcast : (m : ℝ) * 2 = ((2 * m + 1 : ℕ) : ℝ) := by linarith
      push_cast at hcast; linarith
    exact ite_of_false hne 1 0

/-- The anti-diagonal simplex indicator $\mathbf{1}_{\{x_0 + x_1 \le 1\}}$ on $\mathbb{R}^2$. -/
@[expose] noncomputable def simplexIndicator2D (x : Fin 2 → ℝ) : ℝ :=
  if x 0 + x 1 ≤ 1 then 1 else 0

theorem simplexIndicator2D_def (x : Fin 2 → ℝ) :
    simplexIndicator2D x = if x 0 + x 1 ≤ 1 then 1 else 0 := rfl

/-- The simplex indicator $\mathbf{1}_{\{x_0 + x_1 \le 1\}}$ has infinite Vitali variation on
$[0, 1]^2$. -/
theorem eVitaliVariationCube_simplexIndicator_eq_top :
    eVitaliVariationCube simplexIndicator2D = ⊤ := by
  by_contra hfin
  obtain ⟨K, hK⟩ := exists_nat_gt (vitaliVariationCube simplexIndicator2D)
  let M : ℕ := K + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let G : CubeGrid 2 := fun _ ↦ uniformGrid1D K
  let emb : Fin M ↪ (∀ i : Fin 2, Fin ((G i).len + 1)) :=
    { toFun := fun m i ↦ if i = 0 then m else ⟨K - m.val, by change K - m.val < K + 1; omega⟩
      inj' := fun _ _ h ↦ congr_fun h 0 }
  have hanti : ∀ m : Fin M,
      |boxAltDiff simplexIndicator2D (cellLower G (emb m)) (cellUpper G (emb m))| = 1 := by
    intro m
    have hm_le : m.val ≤ K := Nat.le_of_lt_succ m.isLt
    have ha0 : cellLower G (emb m) 0 = (m.val : ℝ) / (M : ℝ) := rfl
    have hb0 : cellUpper G (emb m) 0 = ((m.val + 1 : ℕ) : ℝ) / (M : ℝ) := rfl
    have ha1 : cellLower G (emb m) 1 = ((K - m.val : ℕ) : ℝ) / (M : ℝ) := rfl
    have hb1 : cellUpper G (emb m) 1 = ((K - m.val + 1 : ℕ) : ℝ) / (M : ℝ) := rfl
    have hsum_aa : cellLower G (emb m) 0 + cellLower G (emb m) 1 ≤ 1 := by
      rw [ha0, ha1, ← add_div, div_le_one hM_pos]
      have : (m.val : ℝ) + ((K - m.val : ℕ) : ℝ) = (K : ℝ) := by rw [Nat.cast_sub hm_le]; ring
      rw [this]; exact_mod_cast Nat.le_succ K
    have hsum_ba : cellUpper G (emb m) 0 + cellLower G (emb m) 1 ≤ 1 := by
      rw [hb0, ha1, ← add_div, div_le_one hM_pos]
      have : ((m.val + 1 : ℕ) : ℝ) + ((K - m.val : ℕ) : ℝ) = (M : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hm_le]; push_cast [M]; ring
      rw [this]
    have hsum_ab : cellLower G (emb m) 0 + cellUpper G (emb m) 1 ≤ 1 := by
      rw [ha0, hb1, ← add_div, div_le_one hM_pos]
      have : (m.val : ℝ) + ((K - m.val + 1 : ℕ) : ℝ) = (M : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hm_le]; push_cast [M]; ring
      rw [this]
    have hsum_bb : ¬ (cellUpper G (emb m) 0 + cellUpper G (emb m) 1 ≤ 1) := by
      rw [hb0, hb1, ← add_div, div_le_one hM_pos]; push Not
      have : ((m.val + 1 : ℕ) : ℝ) + ((K - m.val + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_sub hm_le]; push_cast [M]; ring
      rw [this]; linarith
    rw [boxAltDiff_succ, boxAltDiff_fin_one, boxAltDiff_fin_one]
    have hv11 : simplexIndicator2D (Fin.cons (cellUpper G (emb m) 0)
        (Fin.tail (cellUpper G (emb m)))) = 0 := by
      rw [Fin.cons_self_tail, simplexIndicator2D_def]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hsum_bb
    have hv10 : simplexIndicator2D (Fin.cons (cellUpper G (emb m) 0)
        (Fin.tail (cellLower G (emb m)))) = 1 := by
      have hh : (Fin.cons (cellUpper G (emb m) 0) (Fin.tail (cellLower G (emb m))) : Fin 2 → ℝ) 0 +
          (Fin.cons (cellUpper G (emb m) 0) (Fin.tail (cellLower G (emb m))) : Fin 2 → ℝ) 1 ≤ 1 :=
        hsum_ba
      rw [simplexIndicator2D_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hh h
    have hv01 : simplexIndicator2D (Fin.cons (cellLower G (emb m) 0)
        (Fin.tail (cellUpper G (emb m)))) = 1 := by
      have hh : (Fin.cons (cellLower G (emb m) 0) (Fin.tail (cellUpper G (emb m))) : Fin 2 → ℝ) 0 +
          (Fin.cons (cellLower G (emb m) 0) (Fin.tail (cellUpper G (emb m))) : Fin 2 → ℝ) 1 ≤ 1 :=
        hsum_ab
      rw [simplexIndicator2D_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hh h
    have hv00 : simplexIndicator2D (Fin.cons (cellLower G (emb m) 0)
        (Fin.tail (cellLower G (emb m)))) = 1 := by
      rw [Fin.cons_self_tail, simplexIndicator2D_def]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hsum_aa h
    rw [hv11, hv10, hv01, hv00]; norm_num
  have hsum_ge : (M : ℝ) ≤ gridVitaliSum simplexIndicator2D G := by
    rw [gridVitaliSum_def]
    calc (M : ℝ) = ∑ _m : Fin M, (1 : ℝ) := by simp
      _ = ∑ m : Fin M, |boxAltDiff simplexIndicator2D (cellLower G (emb m))
            (cellUpper G (emb m))| := Finset.sum_congr rfl fun m _ ↦ (hanti m).symm
      _ = ∑ idx ∈ Finset.univ.map emb,
            |boxAltDiff simplexIndicator2D (cellLower G idx) (cellUpper G idx)| :=
          (Finset.sum_map Finset.univ emb fun idx ↦
            |boxAltDiff simplexIndicator2D (cellLower G idx) (cellUpper G idx)|).symm
      _ ≤ ∑ idx : (∀ i : Fin 2, Fin ((G i).len + 1)),
            |boxAltDiff simplexIndicator2D (cellLower G idx) (cellUpper G idx)| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
  have hle := gridVitaliSum_le_vitaliVariationCube hfin G
  have hKM : (K : ℝ) < (M : ℝ) := by push_cast [M]; linarith
  linarith

/-- Negative witness: `simplexIndicator2D` does not have bounded Hardy–Krause variation on
$[0, 1]^2$. -/
theorem not_hasBoundedHardyKrauseVariationCube_simplexIndicator :
    ¬ HasBoundedHardyKrauseVariationCube simplexIndicator2D := by
  rw [hasBoundedHardyKrauseVariationCube_iff]; intro h
  have huniv := h Finset.univ ⟨0, Finset.mem_univ 0⟩
  rw [hasBoundedVitaliVariationCube_iff, eVitaliVariationCube_faceRestriction_univ,
    eVitaliVariationCube_simplexIndicator_eq_top] at huniv
  exact huniv rfl

end NumericalAnalysis
