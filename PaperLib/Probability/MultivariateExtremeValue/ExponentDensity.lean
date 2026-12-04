module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Partition.Finpartition

import PaperLib.Probability.PointProcess.JointMoments
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Order.Partition.Finpartition

/-!
# Mixed Coordinate Partial Derivatives, Multivariate Exponential Faà di Bruno, and MEV Densities

This module develops mixed partial differentiation over finite coordinate subsets of `Fin d → ℝ`,
proves the multivariate Faà di Bruno expansion for `exp (-V x)` over `Finpartition S`, and
defines the Stephenson–Tawn joint and conditional multivariate extreme-value (MEV) densities
associated with an exponent function `V`.

## Main declarations

* `ProbabilityTheory.coordSliceDeriv`, `ProbabilityTheory.listPartialDeriv`,
  `ProbabilityTheory.setPartialDeriv`: canonical coordinatewise, list-ordered, and finite-set
  mixed partial derivative operators on `(Fin d → ℝ) → ℝ`, together with regularity
  (`contDiffOn_coordSliceDeriv`, `contDiffOn_listPartialDeriv`, `contDiffOn_setPartialDeriv`),
  Schwarz commutativity (`coordSliceDeriv_comm`, `listPartialDeriv_perm`), and block insertion
  (`setPartialDeriv_insert`).
* `ProbabilityTheory.setPartialDeriv_exp_neg`, `ProbabilityTheory.setPartialDeriv_exp_neg_grouped`,
  `ProbabilityTheory.setPartialDeriv_exp_neg_fin_two`: multivariate Faà di Bruno formula for
  `y ↦ Real.exp (-V y)` over `Finpartition S`, its partition-size grouped form over
  `Finset.Icc 1 S.card`, and its explicit `d = 2` specialization.
* `ProbabilityTheory.mevDensityOfExp`, `ProbabilityTheory.condMevDensityOfExp`: Stephenson–Tawn
  joint and conditional MEV densities with `mevDensityOfExp_eq_setPartialDeriv`,
  `mevDensityOfExp_nonneg`, `mevDensityOfExp_fin_two`, `condMevDensityOfExp_eq_partition_sum`,
  `condMevDensityOfExp_eq_setPartialDeriv_div`, `condMevDensityOfExp_nonneg`,
  `integral_condMevDensityOfExp_eq_one`, conditional CDF properties
  (`setIntegral_Ioc_condMevDensityOfExp_nonneg`, `setIntegral_Ioc_condMevDensityOfExp_le_one`,
  `setIntegral_Ioc_condMevDensityOfExp_mem_Icc`, `monotone_setIntegral_Ioc_condMevDensityOfExp`,
  `tendsto_setIntegral_Ioc_condMevDensityOfExp`), and the bivariate independent benchmark
  (`mevDensityOfExp_inv_add_inv`, `condMevDensityOfExp_inv_add_inv`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace ProbabilityTheory

/-! ### 1. Mixed Coordinate Partial Derivatives over Finite Coordinate Sets -/

section PartialDeriv

/-- First-order coordinate partial derivative of `f : (Fin d → ℝ) → ℝ` along coordinate
`i : Fin d` at `x : Fin d → ℝ`, defined as the one-dimensional derivative along the coordinate
slice `t ↦ f (Function.update x i t)`. -/
def coordSliceDeriv {d : ℕ} (i : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  deriv (fun t : ℝ ↦ f (Function.update x i t)) (x i)

/-- Definitional unfolding of `ProbabilityTheory.coordSliceDeriv`. -/
theorem coordSliceDeriv_def {d : ℕ} (i : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    coordSliceDeriv i f x = deriv (fun t : ℝ ↦ f (Function.update x i t)) (x i) := (rfl)

/-- For a function differentiable at `x`, `coordSliceDeriv i f x` agrees with the directional
Fréchet derivative along the `i`-th standard basis vector `Pi.single i 1`. -/
theorem coordSliceDeriv_eq_fderiv {d : ℕ} (i : Fin d) {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) : coordSliceDeriv i f x = fderiv ℝ f x (Pi.single i 1) := by
  have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]
    exact hf.hasFDerivAt
  have hline := (hf'.comp (x i) (hasFDerivAt_update x (i := i) (x i))).hasDerivAt
  refine hline.deriv.trans ?_
  simp only [ContinuousLinearMap.comp_apply]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- For a function differentiable at `x`, its coordinate slice `t ↦ f (Function.update x i t)`
has derivative `coordSliceDeriv i f x` at `x i`. -/
theorem hasDerivAt_update_comp {d : ℕ} (i : Fin d) {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ ↦ f (Function.update x i t)) (coordSliceDeriv i f x) (x i) :=
  (hf.comp_update i).hasDerivAt

/-- `coordSliceDeriv i f x` depends only on the germ of `f` at `x`. -/
theorem coordSliceDeriv_congr_of_eventuallyEq {d : ℕ} (i : Fin d) {f g : (Fin d → ℝ) → ℝ}
    {x : Fin d → ℝ} (h : f =ᶠ[𝓝 x] g) : coordSliceDeriv i f x = coordSliceDeriv i g x := by
  have htend : Tendsto (fun t : ℝ ↦ Function.update x i t) (𝓝 (x i)) (𝓝 x) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ Function.update x i t) (x i) :=
      (hasDerivAt_update x i (x i)).continuousAt
    simpa only [Function.update_eq_self] using hcont.tendsto
  exact (h.comp_tendsto htend).deriv_eq

/-- On an open set `U`, `coordSliceDeriv i` preserves pointwise equality on `U`. -/
theorem coordSliceDeriv_congr_of_eqOn {d : ℕ} (i : Fin d) {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {f g : (Fin d → ℝ) → ℝ} (hfg : Set.EqOn f g U) {x : Fin d → ℝ} (hx : x ∈ U) :
    coordSliceDeriv i f x = coordSliceDeriv i g x :=
  coordSliceDeriv_congr_of_eventuallyEq i (hfg.eventuallyEq_of_mem (hU.mem_nhds hx))

private lemma one_le_of_add_one_le {m n : ℕ∞ω} (h : m + 1 ≤ n) : (1 : ℕ∞ω) ≤ n :=
  (le_add_self : (1 : ℕ∞ω) ≤ m + 1).trans h

private lemma ne_zero_of_one_le {n : ℕ∞ω} (h : (1 : ℕ∞ω) ≤ n) : n ≠ 0 := by
  intro h0
  rw [h0] at h
  simp at h

/-- If `f` is `C^{m+1}` on an open set `U`, then `coordSliceDeriv i f` is `C^m` on `U`. -/
theorem contDiffOn_coordSliceDeriv {d : ℕ} (i : Fin d) {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {f : (Fin d → ℝ) → ℝ} {m n : ℕ∞ω} (hf : ContDiffOn ℝ n f U) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (coordSliceDeriv i f) U := by
  have hf' : ContDiffOn ℝ m (fderiv ℝ f) U := hf.fderiv_of_isOpen hU hmn
  have happly :
      ContDiffOn ℝ m (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ)) ∘ fderiv ℝ f) U :=
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp_contDiffOn hf'
  refine happly.congr fun x hx ↦ ?_
  have h1n : (1 : ℕ∞ω) ≤ n := one_le_of_add_one_le hmn
  exact coordSliceDeriv_eq_fderiv i
    ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (ne_zero_of_one_le h1n))

/-- **Schwarz commutativity of coordinate partial derivatives** on an open set `U` under `C^2`
regularity (`2 ≤ n`). -/
theorem coordSliceDeriv_comm {d : ℕ} (i j : Fin d) {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {f : (Fin d → ℝ) → ℝ} {n : ℕ∞ω} (hf : ContDiffOn ℝ n f U) (hn : 2 ≤ n)
    {x : Fin d → ℝ} (hx : x ∈ U) :
    coordSliceDeriv i (coordSliceDeriv j f) x = coordSliceDeriv j (coordSliceDeriv i f) x := by
  have key (k l : Fin d) :
      coordSliceDeriv k (coordSliceDeriv l f) x =
        fderiv ℝ (fderiv ℝ f) x (Pi.single k 1) (Pi.single l 1) := by
    have h1 : ContDiffOn ℝ 1 (coordSliceDeriv l f) U :=
      contDiffOn_coordSliceDeriv l hU hf (by simpa [one_add_one_eq_two] using hn)
    have hdiff_l : DifferentiableAt ℝ (coordSliceDeriv l f) x :=
      (h1.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
    have hdiff_f : ∀ y ∈ U, DifferentiableAt ℝ f y := fun y hy ↦
      (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt
        (ne_zero_of_one_le ((by norm_num : (1 : ℕ∞ω) ≤ 2).trans hn))
    have hev : coordSliceDeriv l f =ᶠ[𝓝 x] fun y ↦ fderiv ℝ f y (Pi.single l 1) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact coordSliceDeriv_eq_fderiv l (hdiff_f y hy)
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      ((hf.fderiv_of_isOpen hU (by simpa [one_add_one_eq_two] using hn)).contDiffAt
        (hU.mem_nhds hx)).differentiableAt one_ne_zero
    rw [coordSliceDeriv_eq_fderiv k hdiff_l, Filter.EventuallyEq.fderiv_eq hev,
      fderiv_clm_apply hfd (differentiableAt_const _)]
    simp
  rw [key i j, key j i]
  exact ((hf.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by simp [hn])).eq
    (Pi.single i 1) (Pi.single j 1)

/-- Iterated coordinate partial derivative along a list of coordinates `l : List (Fin d)`,
applying `coordSliceDeriv` successively from right to left. -/
def listPartialDeriv {d : ℕ} : List (Fin d) → ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ
  | [], f => f
  | i :: l, f => coordSliceDeriv i (listPartialDeriv l f)

/-- Evaluating `listPartialDeriv` on the empty list returns `f`. -/
@[simp, grind =]
theorem listPartialDeriv_nil {d : ℕ} (f : (Fin d → ℝ) → ℝ) : listPartialDeriv [] f = f := (rfl)

/-- Evaluating `listPartialDeriv` on `i :: l` differentiates `listPartialDeriv l f` along `i`. -/
@[simp, grind =]
theorem listPartialDeriv_cons {d : ℕ} (i : Fin d) (l : List (Fin d)) (f : (Fin d → ℝ) → ℝ) :
    listPartialDeriv (i :: l) f = coordSliceDeriv i (listPartialDeriv l f) := (rfl)

/-- If `f` is `C^{m + l.length}` on an open set `U`, then `listPartialDeriv l f` is `C^m` on
`U`. -/
theorem contDiffOn_listPartialDeriv {d : ℕ} (l : List (Fin d)) {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) {f : (Fin d → ℝ) → ℝ} {m n : ℕ∞ω} (hf : ContDiffOn ℝ n f U)
    (hmn : m + (l.length : ℕ∞ω) ≤ n) : ContDiffOn ℝ m (listPartialDeriv l f) U := by
  induction l generalizing m with
  | nil => exact hf.of_le (by simpa using hmn)
  | cons i l ih =>
    have hstep : (m + 1) + (l.length : ℕ∞ω) ≤ n := by
      simpa [List.length_cons, Nat.cast_add, add_assoc, add_comm, add_left_comm] using hmn
    exact contDiffOn_coordSliceDeriv i hU (ih hstep) le_rfl

/-- On an open set `U`, `listPartialDeriv l` preserves pointwise equality on `U`. -/
theorem listPartialDeriv_congr_of_eqOn {d : ℕ} (l : List (Fin d)) {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) {f g : (Fin d → ℝ) → ℝ} (hfg : Set.EqOn f g U) :
    Set.EqOn (listPartialDeriv l f) (listPartialDeriv l g) U := by
  induction l with
  | nil => exact hfg
  | cons i l ih =>
    intro x hx
    exact coordSliceDeriv_congr_of_eqOn i hU ih hx

/-- On an open set `U`, `listPartialDeriv l f` is invariant under permutations of `l` whenever
`f` has regularity at least `l.length` on `U`. -/
theorem listPartialDeriv_perm {d : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {l₁ l₂ : List (Fin d)} (hl : List.Perm l₁ l₂) {f : (Fin d → ℝ) → ℝ} {n : ℕ∞ω}
    (hf : ContDiffOn ℝ n f U) (hn : (l₁.length : ℕ∞ω) ≤ n) {x : Fin d → ℝ} (hx : x ∈ U) :
    listPartialDeriv l₁ f x = listPartialDeriv l₂ f x := by
  have eqOn_perm : ∀ {a b : List (Fin d)}, List.Perm a b → (a.length : ℕ∞ω) ≤ n →
      Set.EqOn (listPartialDeriv a f) (listPartialDeriv b f) U := by
    intro a b hab
    induction hab with
    | nil => intro _ _ _; rfl
    | @cons x a b hab ih =>
      intro hlen y hy
      have hlen' : (a.length : ℕ∞ω) ≤ n :=
        le_trans (by exact_mod_cast Nat.le_succ _) hlen
      exact coordSliceDeriv_congr_of_eqOn x hU (ih hlen') hy
    | @swap y x l =>
      intro hlen z hz
      have hlen2 : (2 : ℕ∞ω) + (l.length : ℕ∞ω) ≤ n := by
        simpa [List.length_cons, Nat.cast_add, add_assoc, add_comm, add_left_comm] using hlen
      have hcd2 : ContDiffOn ℝ 2 (listPartialDeriv l f) U :=
        contDiffOn_listPartialDeriv l hU hf hlen2
      exact coordSliceDeriv_comm x y hU hcd2 le_rfl hz
    | @trans a b c hab hbc ih₁ ih₂ =>
      intro hlen
      exact (ih₁ hlen).trans (ih₂ (hab.length_eq ▸ hlen))
  exact eqOn_perm hl hn hx

/-- Canonical mixed partial derivative of `f : (Fin d → ℝ) → ℝ` over a finite coordinate set
`S : Finset (Fin d)`, defined by differentiating along the sorted coordinate list
`S.sort (· ≤ ·)`. -/
def setPartialDeriv {d : ℕ} (S : Finset (Fin d)) (f : (Fin d → ℝ) → ℝ) :
    (Fin d → ℝ) → ℝ :=
  listPartialDeriv (S.sort (· ≤ ·)) f

/-- Definitional unfolding of `ProbabilityTheory.setPartialDeriv`. -/
theorem setPartialDeriv_def {d : ℕ} (S : Finset (Fin d)) (f : (Fin d → ℝ) → ℝ) :
    setPartialDeriv S f = listPartialDeriv (S.sort (· ≤ ·)) f := (rfl)

/-- The mixed partial derivative over the empty coordinate set is `f` itself. -/
@[simp, grind =]
theorem setPartialDeriv_empty {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    setPartialDeriv (∅ : Finset (Fin d)) f = f := by
  simp [setPartialDeriv_def]

/-- The mixed partial derivative over a singleton coordinate set `{i}` is `coordSliceDeriv i f`. -/
@[simp, grind =]
theorem setPartialDeriv_singleton {d : ℕ} (i : Fin d) (f : (Fin d → ℝ) → ℝ) :
    setPartialDeriv ({i} : Finset (Fin d)) f = coordSliceDeriv i f := by
  simp [setPartialDeriv_def]

/-- If `f` is `C^{m + S.card}` on an open set `U`, then `setPartialDeriv S f` is `C^m` on `U`. -/
theorem contDiffOn_setPartialDeriv {d : ℕ} (S : Finset (Fin d)) {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) {f : (Fin d → ℝ) → ℝ} {m n : ℕ∞ω} (hf : ContDiffOn ℝ n f U)
    (hmn : m + (S.card : ℕ∞ω) ≤ n) : ContDiffOn ℝ m (setPartialDeriv S f) U := by
  rw [setPartialDeriv_def]
  exact contDiffOn_listPartialDeriv (S.sort (· ≤ ·)) hU hf (by simpa using hmn)

/-- On an open set `U`, `setPartialDeriv S` preserves pointwise equality on `U`. -/
theorem setPartialDeriv_congr_of_eqOn {d : ℕ} (S : Finset (Fin d)) {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) {f g : (Fin d → ℝ) → ℝ} (hfg : Set.EqOn f g U) :
    Set.EqOn (setPartialDeriv S f) (setPartialDeriv S g) U :=
  listPartialDeriv_congr_of_eqOn (S.sort (· ≤ ·)) hU hfg

/-- **Coordinate insertion recurrence for `setPartialDeriv`**: for `a ∉ S` and `f` of regularity
at least `S.card + 1` on an open set `U`, `setPartialDeriv (insert a S) f x` equals
`coordSliceDeriv a (setPartialDeriv S f) x` for every `x ∈ U`. -/
theorem setPartialDeriv_insert {d : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {S : Finset (Fin d)} {a : Fin d} (ha : a ∉ S) {f : (Fin d → ℝ) → ℝ} {n : ℕ∞ω}
    (hf : ContDiffOn ℝ n f U) (hn : ((S.card + 1 : ℕ) : ℕ∞ω) ≤ n) {x : Fin d → ℝ}
    (hx : x ∈ U) :
    setPartialDeriv (insert a S) f x = coordSliceDeriv a (setPartialDeriv S f) x := by
  have hperm : List.Perm ((insert a S).sort (· ≤ ·)) (a :: S.sort (· ≤ ·)) := by
    rw [← Multiset.coe_eq_coe]
    change ((insert a S).sort (· ≤ ·) : Multiset (Fin d)) =
      a ::ₘ (S.sort (· ≤ ·) : Multiset (Fin d))
    rw [Finset.sort_eq, Finset.sort_eq, Finset.insert_val_of_notMem ha]
  have hlen : (((insert a S).sort (· ≤ ·)).length : ℕ∞ω) ≤ n := by
    simpa [Finset.card_insert_of_notMem ha] using hn
  exact listPartialDeriv_perm hU hperm hf hlen hx

end PartialDeriv

/-! ### 2. Multivariate Faà di Bruno Formula for `exp (-V x)` over `Finpartition` -/

section FaaDiBruno

private lemma parts_restrict_sdiff_of_mem {α : Type*} [DecidableEq α] {S T : Finset α}
    (P : Finpartition S) (hT : T ∈ P.parts) :
    (P.restrict (Finset.sdiff_subset : S \ T ⊆ S)).parts = P.parts.erase T := by
  have hDisj : ∀ {B : Finset α}, B ∈ P.parts → B ≠ T → B ⊆ S \ T := fun hB hBT x hxB ↦
    Finset.mem_sdiff.2 ⟨P.le hB hxB, Finset.disjoint_left.1 (P.disjoint hB hT hBT) hxB⟩
  ext B
  simp only [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image, Finset.bot_eq_empty]
  refine ⟨?_, fun ⟨hBne, hB⟩ ↦ ⟨P.ne_empty hB, B, hB, Finset.inter_eq_left.2 (hDisj hB hBne)⟩⟩
  rintro ⟨hBne, C, hC, rfl⟩
  rcases eq_or_ne C T with rfl | hCT
  · simp at hBne
  · rw [Finset.inter_eq_left.2 (hDisj hC hCT)]
    exact ⟨hCT, hC⟩

private lemma notMem_parts_of_sdiff {α : Type*} [DecidableEq α] {S T : Finset α}
    (hT : T.Nonempty) (Q : Finpartition (S \ T)) : T ∉ Q.parts := fun h ↦ by
  obtain ⟨y, hy⟩ := hT
  exact (Finset.mem_sdiff.1 (Q.le h hy)).2 hy

private lemma sum_finpartition_insert_split {d : ℕ} {S : Finset (Fin d)} {a : Fin d}
    (ha : a ∉ S) (w : Finset (Fin d) → ℝ) :
    ∑ P : Finpartition (insert a S), (-1 : ℝ) ^ P.parts.card * ∏ B ∈ P.parts, w B =
      (-w {a}) * (∑ π : Finpartition S, (-1 : ℝ) ^ π.parts.card * ∏ Λ ∈ π.parts, w Λ) +
        ∑ π : Finpartition S, (-1 : ℝ) ^ π.parts.card *
          ∑ Λ₀ ∈ π.parts, w (insert a Λ₀) * ∏ Λ ∈ π.parts.erase Λ₀, w Λ := by
  have h1 :
      ∑ P : Finpartition (insert a S), (-1 : ℝ) ^ P.parts.card * ∏ B ∈ P.parts, w B =
        ∑ T ∈ S.powerset, ∑ Q : Finpartition (S \ T),
          (-1 : ℝ) ^ (Q.parts.card + 1) * (w (insert a T) * ∏ B ∈ Q.parts, w B) := by
    rw [Finpartition.sum_finpartition_insert ha]
    have hattach :
        ∑ T ∈ S.powerset.attach, ∑ Q : Finpartition (S \ T.1),
            (-1 : ℝ) ^ (Finpartition.insertSubset ha (Finset.mem_powerset.1 T.2) Q).parts.card *
              ∏ B ∈ (Finpartition.insertSubset ha (Finset.mem_powerset.1 T.2) Q).parts, w B =
          ∑ T ∈ S.powerset.attach, ∑ Q : Finpartition (S \ T.1),
            (-1 : ℝ) ^ (Q.parts.card + 1) * (w (insert a T.1) * ∏ B ∈ Q.parts, w B) := by
      refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
      have hTS : T.1 ⊆ S := Finset.mem_powerset.1 T.2
      rw [Finpartition.card_parts_insertSubset ha hTS Q, Finpartition.insertSubset_parts,
        Finset.prod_insert (Finpartition.insert_notMem_parts_sdiff ha Q)]
    rw [hattach, ← Finset.sum_attach S.powerset]
  rw [h1, ← Finset.add_sum_erase S.powerset _ (Finset.empty_mem_powerset S)]
  congr 1
  · let e0 : Finpartition (S \ ∅) ≃ Finpartition S :=
      { toFun := fun Q ↦ Q.copy (Finset.sdiff_empty)
        invFun := fun π ↦ π.copy (Finset.sdiff_empty).symm
        left_inv := fun Q ↦ by ext B; rfl
        right_inv := fun π ↦ by ext B; rfl }
    rw [← Equiv.sum_comp e0.symm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have hcopy : (e0.symm π).parts = π.parts := rfl
    rw [hcopy, show insert a (∅ : Finset (Fin d)) = {a} from rfl, pow_succ]
    ring
  · have h_lhs :
        ∑ T ∈ S.powerset.erase ∅, ∑ Q : Finpartition (S \ T),
            (-1 : ℝ) ^ (Q.parts.card + 1) * (w (insert a T) * ∏ B ∈ Q.parts, w B) =
          ∑ q ∈ (S.powerset.erase ∅).sigma (fun T ↦ (Finset.univ : Finset (Finpartition (S \ T)))),
            (-1 : ℝ) ^ (q.2.parts.card + 1) * (w (insert a q.1) * ∏ B ∈ q.2.parts, w B) :=
      (Finset.sum_sigma' (S.powerset.erase ∅)
        (fun T ↦ (Finset.univ : Finset (Finpartition (S \ T))))
        (fun T Q ↦ (-1 : ℝ) ^ (Q.parts.card + 1) * (w (insert a T) * ∏ B ∈ Q.parts, w B)))
    rw [h_lhs]
    have h_rhs :
        ∑ π : Finpartition S, (-1 : ℝ) ^ π.parts.card *
            ∑ Λ₀ ∈ π.parts, w (insert a Λ₀) * ∏ Λ ∈ π.parts.erase Λ₀, w Λ =
          ∑ r ∈ (Finset.univ : Finset (Finpartition S)).sigma (fun π ↦ π.parts),
            (-1 : ℝ) ^ r.1.parts.card * (w (insert a r.2) * ∏ Λ ∈ r.1.parts.erase r.2, w Λ) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      rw [Finset.mul_sum]
    rw [h_rhs]
    refine Finset.sum_bij
      (fun q hq ↦
        ⟨q.2.extend (Finset.mem_erase.1 (Finset.mem_sigma.1 hq).1).1 Finset.sdiff_disjoint
          (Finset.sdiff_union_of_subset
            (Finset.mem_powerset.1 (Finset.mem_erase.1 (Finset.mem_sigma.1 hq).1).2)),
          q.1⟩)
      ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_univ, Finpartition.extend_parts,
        Finset.mem_insert, true_and, true_or]
    · intro q₁ hq₁ q₂ hq₂ heq
      have hT : q₁.1 = q₂.1 := congrArg Sigma.snd heq
      rcases q₁ with ⟨T₁, Q₁⟩
      rcases q₂ with ⟨T₂, Q₂⟩
      dsimp only at hT heq
      subst hT
      have hπ : Q₁.parts.erase T₁ = Q₂.parts.erase T₁ := by
        have hparts :=
          congrArg (fun r : Σ π : Finpartition S, Finset (Fin d) ↦ r.1.parts.erase T₁) heq
        simpa [Finpartition.extend_parts] using hparts
      have hT₁ne : T₁ ≠ ∅ := (Finset.mem_erase.1 (Finset.mem_sigma.1 hq₁).1).1
      have hn₁ : T₁ ∉ Q₁.parts := notMem_parts_of_sdiff (Finset.nonempty_iff_ne_empty.2 hT₁ne) Q₁
      have hn₂ : T₁ ∉ Q₂.parts := notMem_parts_of_sdiff (Finset.nonempty_iff_ne_empty.2 hT₁ne) Q₂
      have hQ : Q₁ = Q₂ := by
        ext B
        have hmem := congrArg (B ∈ ·) hπ
        simpa [Finset.mem_erase, hn₁, hn₂] using hmem
      subst hQ
      rfl
    · rintro ⟨π, Λ₀⟩ hr
      obtain ⟨_, hΛ₀⟩ := Finset.mem_sigma.1 hr
      refine ⟨⟨Λ₀, π.restrict Finset.sdiff_subset⟩, Finset.mem_sigma.2
        ⟨Finset.mem_erase.2 ⟨π.ne_empty hΛ₀, Finset.mem_powerset.2 (π.le hΛ₀)⟩,
          Finset.mem_univ _⟩, ?_⟩
      refine Sigma.ext ?_ (heq_of_eq rfl)
      ext B
      rw [Finpartition.extend_parts, parts_restrict_sdiff_of_mem π hΛ₀, Finset.insert_erase hΛ₀]
    · intro q hq
      have hTne : q.1 ≠ ∅ := (Finset.mem_erase.1 (Finset.mem_sigma.1 hq).1).1
      have hnot : q.1 ∉ q.2.parts :=
        notMem_parts_of_sdiff (Finset.nonempty_iff_ne_empty.2 hTne) q.2
      dsimp only
      rw [Finpartition.extend_parts, Finset.card_insert_of_notMem hnot,
        Finset.erase_insert hnot]

/-- **Multivariate Faà di Bruno formula** for `y ↦ Real.exp (-V y)`: for any open set
`U ⊆ (Fin d → ℝ)`, coordinate set `S : Finset (Fin d)`, `V : (Fin d → ℝ) → ℝ` of regularity
`ContDiffOn ℝ n V U` with `(S.card : ℕ∞ω) ≤ n`, and `x ∈ U`,
`setPartialDeriv S (fun y ↦ Real.exp (-V y)) x` equals `Real.exp (-V x)` times the alternating
partition sum over `Finpartition S`. -/
theorem setPartialDeriv_exp_neg {d : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {S : Finset (Fin d)} {V : (Fin d → ℝ) → ℝ} {n : ℕ∞ω}
    (hV : ContDiffOn ℝ n V U) (hn : (S.card : ℕ∞ω) ≤ n) {x : Fin d → ℝ} (hx : x ∈ U) :
    setPartialDeriv S (fun y ↦ Real.exp (-V y)) x =
      Real.exp (-V x) * ∑ π : Finpartition S,
        (-1 : ℝ) ^ π.parts.card * ∏ Λ ∈ π.parts, setPartialDeriv Λ V x := by
  classical
  induction S using Finset.induction_on generalizing x with
  | empty =>
    have : Unique (Finpartition (∅ : Finset (Fin d))) := Finset.bot_eq_empty ▸ inferInstance
    rw [setPartialDeriv_empty, Fintype.sum_unique,
      Finpartition.parts_eq_empty_iff.2 (rfl : (∅ : Finset (Fin d)) = ⊥)]
    simp
  | @insert a S ha ih =>
    have hn_ins : ((S.card + 1 : ℕ) : ℕ∞ω) ≤ n := by
      simpa [Finset.card_insert_of_notMem ha] using hn
    have hn_S : (S.card : ℕ∞ω) ≤ n :=
      le_trans (by exact_mod_cast Nat.le_succ S.card) hn_ins
    let G : (Fin d → ℝ) → ℝ := fun y ↦
      Real.exp (-V y) * ∑ π : Finpartition S,
        (-1 : ℝ) ^ π.parts.card * ∏ Λ ∈ π.parts, setPartialDeriv Λ V y
    have hEq : Set.EqOn (setPartialDeriv S (fun y ↦ Real.exp (-V y))) G U :=
      fun y hy ↦ ih hn_S hy
    rw [setPartialDeriv_insert hU ha (hV.neg.exp) hn_ins hx,
      coordSliceDeriv_congr_of_eqOn a hU hEq hx]
    have h1n : (1 : ℕ∞ω) ≤ n :=
      le_trans (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le S.card)) hn_ins
    have hVx : DifferentiableAt ℝ V x :=
      (hV.contDiffAt (hU.mem_nhds hx)).differentiableAt (ne_zero_of_one_le h1n)
    have hExp_deriv :
        HasDerivAt (fun t : ℝ ↦ Real.exp (-V (Function.update x a t)))
          (Real.exp (-V x) * (-coordSliceDeriv a V x)) (x a) := by
      have hsub := ((hasDerivAt_update_comp a hVx).fun_neg).exp
      rw [Function.update_eq_self] at hsub
      exact hsub
    have hPart_deriv : ∀ {Λ : Finset (Fin d)}, Λ ⊆ S →
        HasDerivAt (fun t : ℝ ↦ setPartialDeriv Λ V (Function.update x a t))
          (setPartialDeriv (insert a Λ) V x) (x a) := by
      intro Λ hΛS
      have hΛ_len : ((Λ.card + 1 : ℕ) : ℕ∞ω) ≤ n :=
        le_trans (by exact_mod_cast Nat.succ_le_succ (Finset.card_le_card hΛS)) hn_ins
      have hΛ_cd : ContDiffOn ℝ 1 (setPartialDeriv Λ V) U :=
        contDiffOn_setPartialDeriv Λ hU hV (by simpa [add_comm] using hΛ_len)
      have hΛ_diff : DifferentiableAt ℝ (setPartialDeriv Λ V) x :=
        (hΛ_cd.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
      have haΛ : a ∉ Λ := fun h ↦ ha (hΛS h)
      rw [setPartialDeriv_insert hU haΛ hV hΛ_len hx]
      exact hasDerivAt_update_comp a hΛ_diff
    have hProd_deriv : ∀ π : Finpartition S,
        HasDerivAt (fun t : ℝ ↦ ∏ Λ ∈ π.parts, setPartialDeriv Λ V (Function.update x a t))
          (∑ Λ₀ ∈ π.parts,
            setPartialDeriv (insert a Λ₀) V x *
              ∏ Λ ∈ π.parts.erase Λ₀, setPartialDeriv Λ V x) (x a) := by
      intro π
      have hp := HasDerivAt.fun_finsetProd (u := π.parts)
        (f := fun Λ t ↦ setPartialDeriv Λ V (Function.update x a t))
        fun Λ hΛ ↦ hPart_deriv (π.le hΛ)
      simpa only [Function.update_eq_self, smul_eq_mul, mul_comm] using hp
    have hSum_deriv :
        HasDerivAt (fun t : ℝ ↦ ∑ π : Finpartition S,
            (-1 : ℝ) ^ π.parts.card * ∏ Λ ∈ π.parts, setPartialDeriv Λ V (Function.update x a t))
          (∑ π : Finpartition S, (-1 : ℝ) ^ π.parts.card *
            ∑ Λ₀ ∈ π.parts,
              setPartialDeriv (insert a Λ₀) V x *
                ∏ Λ ∈ π.parts.erase Λ₀, setPartialDeriv Λ V x) (x a) :=
      HasDerivAt.fun_sum fun π _ ↦ (hProd_deriv π).const_mul _
    have hG_deriv :
        HasDerivAt (fun t : ℝ ↦ G (Function.update x a t))
          (Real.exp (-V x) *
            ((-coordSliceDeriv a V x) *
                (∑ π : Finpartition S,
                  (-1 : ℝ) ^ π.parts.card * ∏ Λ ∈ π.parts, setPartialDeriv Λ V x) +
              ∑ π : Finpartition S, (-1 : ℝ) ^ π.parts.card *
                ∑ Λ₀ ∈ π.parts,
                  setPartialDeriv (insert a Λ₀) V x *
                    ∏ Λ ∈ π.parts.erase Λ₀, setPartialDeriv Λ V x)) (x a) := by
      have hm := hExp_deriv.mul hSum_deriv
      simp only [Function.update_eq_self] at hm
      exact hm.congr_deriv (by ring)
    rw [coordSliceDeriv_def, hG_deriv.deriv, ← setPartialDeriv_singleton a V,
      ← sum_finpartition_insert_split ha (fun Λ ↦ setPartialDeriv Λ V x)]

/-- Groups a multiplicative partition sum over `Finpartition S` (`S.Nonempty`) by block count
`k ∈ Finset.Icc 1 S.card`. -/
theorem sum_finpartition_eq_sum_Icc {α : Type*} [DecidableEq α] {S : Finset α}
    (hS : S.Nonempty) (w : Finset α → ℝ) :
    ∑ π : Finpartition S, (-1 : ℝ) ^ π.parts.card * ∏ Λ ∈ π.parts, w Λ =
      ∑ k ∈ Finset.Icc 1 S.card, (-1 : ℝ) ^ k *
        ∑ π ∈ Finset.univ.filter (fun π : Finpartition S ↦ π.parts.card = k),
          ∏ Λ ∈ π.parts, w Λ := by
  have hmaps : ∀ π ∈ (Finset.univ : Finset (Finpartition S)),
      π.parts.card ∈ Finset.Icc 1 S.card := fun π _ ↦
    Finset.mem_Icc.2
      ⟨Nat.succ_le_of_lt (Finset.card_pos.2 (π.parts_nonempty hS.ne_empty)), π.card_parts_le_card⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π hπ ↦ ?_
  rw [(Finset.mem_filter.1 hπ).2]

/-- Partition-size grouped form of the multivariate Faà di Bruno formula for `exp (-V x)` over
`Finset.Icc 1 S.card` when `S.Nonempty`. -/
theorem setPartialDeriv_exp_neg_grouped {d : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {S : Finset (Fin d)} (hS : S.Nonempty) {V : (Fin d → ℝ) → ℝ} {n : ℕ∞ω}
    (hV : ContDiffOn ℝ n V U) (hn : (S.card : ℕ∞ω) ≤ n) {x : Fin d → ℝ} (hx : x ∈ U) :
    setPartialDeriv S (fun y ↦ Real.exp (-V y)) x =
      Real.exp (-V x) * ∑ k ∈ Finset.Icc 1 S.card, (-1 : ℝ) ^ k *
        ∑ π ∈ Finset.univ.filter (fun π : Finpartition S ↦ π.parts.card = k),
          ∏ Λ ∈ π.parts, setPartialDeriv Λ V x := by
  rw [setPartialDeriv_exp_neg hU hV hn hx, sum_finpartition_eq_sum_Icc hS]

private lemma univ_fin_two_finpartition :
    (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 2)))) = {⊥, ⊤} := by
  have hpair : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  ext P
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases Finpartition.eq_bot_or_eq_top_of_pair (P.copy hpair) with hbot | htop
  · left
    ext B
    simpa [hpair] using congrArg (B ∈ ·.parts) hbot
  · right
    ext B
    have htop1 : (⊤ : Finpartition ({0, 1} : Finset (Fin 2))).parts = {{0, 1}} :=
      Finpartition.parts_top (by decide)
    have htop2 : (⊤ : Finpartition (Finset.univ : Finset (Fin 2))).parts = {Finset.univ} :=
      Finpartition.parts_top (by decide)
    simpa [htop1, htop2, hpair] using congrArg (B ∈ ·.parts) htop

private lemma bot_ne_top_fin_two_finpartition :
    (⊥ : Finpartition (Finset.univ : Finset (Fin 2))) ≠ ⊤ := by
  intro h
  have hcard : Finset.card (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts = 2 := by
    rw [Finpartition.card_bot]
    decide
  rw [h, Finpartition.parts_top (by decide), Finset.card_singleton] at hcard
  omega

private lemma sum_finpartition_fin_two (w : Finset (Fin 2) → ℝ) :
    ∑ π : Finpartition (Finset.univ : Finset (Fin 2)),
        (-1 : ℝ) ^ π.parts.card * ∏ Λ ∈ π.parts, w Λ =
      w {0} * w {1} - w Finset.univ := by
  have hbot : (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts = {{0}, {1}} := by decide
  have htop : (⊤ : Finpartition (Finset.univ : Finset (Fin 2))).parts = {Finset.univ} :=
    Finpartition.parts_top (by decide)
  change ∑ π ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 2)))),
      (-1 : ℝ) ^ π.parts.card * ∏ Λ ∈ π.parts, w Λ = _
  rw [univ_fin_two_finpartition, Finset.sum_pair bot_ne_top_fin_two_finpartition, hbot, htop,
    Finset.card_pair (by decide), Finset.card_singleton, Finset.prod_pair (by decide),
    Finset.prod_singleton]
  ring

private lemma sort_univ_fin_two :
    (Finset.univ : Finset (Fin 2)).sort (· ≤ ·) = [0, 1] := by
  have hmem : ([0, 1] : List (Fin 2)).toFinset = Finset.univ := by decide
  rw [← hmem]
  exact (List.toFinset_sort (· ≤ ·) (by decide : ([0, 1] : List (Fin 2)).Nodup)).2 (by decide)

/-- Explicit bivariate (`d = 2`) specialization of `setPartialDeriv_exp_neg`. -/
theorem setPartialDeriv_exp_neg_fin_two {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    {V : (Fin 2 → ℝ) → ℝ} {n : ℕ∞ω} (hV : ContDiffOn ℝ n V U) (hn : 2 ≤ n)
    {x : Fin 2 → ℝ} (hx : x ∈ U) :
    setPartialDeriv Finset.univ (fun y ↦ Real.exp (-V y)) x =
      Real.exp (-V x) * (coordSliceDeriv 0 V x * coordSliceDeriv 1 V x -
        coordSliceDeriv 0 (coordSliceDeriv 1 V) x) := by
  have huniv_card : ((Finset.univ : Finset (Fin 2)).card : ℕ∞ω) ≤ n := by
    simpa using hn
  rw [setPartialDeriv_exp_neg hU hV huniv_card hx, sum_finpartition_fin_two,
    setPartialDeriv_singleton, setPartialDeriv_singleton, setPartialDeriv_def, sort_univ_fin_two,
    listPartialDeriv_cons, listPartialDeriv_cons, listPartialDeriv_nil]

end FaaDiBruno

/-! ### 3. Stephenson–Tawn Joint and Conditional MEV Densities -/

section MevDensity

/-- Stephenson–Tawn joint density of a multivariate extreme-value distribution with exponent
function `V : (Fin d → ℝ) → ℝ` at `z : Fin d → ℝ`, given by the alternating `Finpartition`
expansion of `∂₁ ⋯ ∂_d exp (-V z)`. -/
def mevDensityOfExp {d : ℕ} (V : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ) : ℝ :=
  Real.exp (-V z) * ∑ π : Finpartition (Finset.univ : Finset (Fin d)),
    (-1 : ℝ) ^ π.parts.card * ∏ Λ ∈ π.parts, setPartialDeriv Λ V z

/-- Definitional unfolding of `ProbabilityTheory.mevDensityOfExp`. -/
theorem mevDensityOfExp_def {d : ℕ} (V : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ) :
    mevDensityOfExp V z =
      Real.exp (-V z) * ∑ π : Finpartition (Finset.univ : Finset (Fin d)),
        (-1 : ℝ) ^ π.parts.card * ∏ Λ ∈ π.parts, setPartialDeriv Λ V z := (rfl)

/-- For `V` of regularity at least `d` on an open set `U` containing `z`, `mevDensityOfExp V z`
equals the full mixed partial derivative `setPartialDeriv Finset.univ (fun w ↦ Real.exp (-V w)) z`.
-/
theorem mevDensityOfExp_eq_setPartialDeriv {d : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {V : (Fin d → ℝ) → ℝ} {n : ℕ∞ω} (hV : ContDiffOn ℝ n V U) (hn : (d : ℕ∞ω) ≤ n)
    {z : Fin d → ℝ} (hz : z ∈ U) :
    mevDensityOfExp V z = setPartialDeriv Finset.univ (fun w ↦ Real.exp (-V w)) z := by
  rw [mevDensityOfExp_def,
    setPartialDeriv_exp_neg hU hV (by simpa using hn) hz]

/-- Explicit bivariate (`d = 2`) formula for `mevDensityOfExp`. -/
theorem mevDensityOfExp_fin_two (V : (Fin 2 → ℝ) → ℝ) (z : Fin 2 → ℝ) :
    mevDensityOfExp V z =
      Real.exp (-V z) * (coordSliceDeriv 0 V z * coordSliceDeriv 1 V z -
        coordSliceDeriv 0 (coordSliceDeriv 1 V) z) := by
  rw [mevDensityOfExp_def, sum_finpartition_fin_two, setPartialDeriv_singleton,
    setPartialDeriv_singleton, setPartialDeriv_def, sort_univ_fin_two, listPartialDeriv_cons,
    listPartialDeriv_cons, listPartialDeriv_nil]

/-- Nonnegativity of `mevDensityOfExp V z` when every nonempty mixed partial derivative
`setPartialDeriv Λ V z` is nonpositive. -/
theorem mevDensityOfExp_nonneg {d : ℕ} {V : (Fin d → ℝ) → ℝ} {z : Fin d → ℝ}
    (hnonpos : ∀ Λ : Finset (Fin d), Λ.Nonempty → setPartialDeriv Λ V z ≤ 0) :
    0 ≤ mevDensityOfExp V z := by
  rw [mevDensityOfExp_def]
  refine mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun π _ ↦ ?_)
  have hprod : (-1 : ℝ) ^ π.parts.card * ∏ Λ ∈ π.parts, setPartialDeriv Λ V z =
      ∏ Λ ∈ π.parts, (-setPartialDeriv Λ V z) := by
    rw [Finset.prod_neg, mul_comm]
  rw [hprod]
  exact Finset.prod_nonneg fun Λ hΛ ↦ neg_nonneg.2 (hnonpos Λ (π.nonempty_of_mem_parts hΛ))

/-- Conditional MEV density of the first coordinate `y : ℝ` given the remaining coordinates
`x : Fin p → ℝ`, obtained by normalizing `mevDensityOfExp V (Fin.cons y x)` by its integral
over `(0, ∞)`. -/
def condMevDensityOfExp {p : ℕ} (V : (Fin (p + 1) → ℝ) → ℝ) (y : ℝ) (x : Fin p → ℝ) : ℝ :=
  mevDensityOfExp V (Fin.cons y x) / ∫ t in Ioi (0 : ℝ), mevDensityOfExp V (Fin.cons t x)

/-- Definitional unfolding of `ProbabilityTheory.condMevDensityOfExp`. -/
theorem condMevDensityOfExp_def {p : ℕ} (V : (Fin (p + 1) → ℝ) → ℝ) (y : ℝ) (x : Fin p → ℝ) :
    condMevDensityOfExp V y x =
      mevDensityOfExp V (Fin.cons y x) /
        ∫ t in Ioi (0 : ℝ), mevDensityOfExp V (Fin.cons t x) := (rfl)

/-- Partition-sum expansion of `condMevDensityOfExp`. -/
theorem condMevDensityOfExp_eq_partition_sum {p : ℕ} (V : (Fin (p + 1) → ℝ) → ℝ)
    (y : ℝ) (x : Fin p → ℝ) :
    condMevDensityOfExp V y x =
      ∑ π : Finpartition (Finset.univ : Finset (Fin (p + 1))),
        (Real.exp (-V (Fin.cons y x)) * (-1 : ℝ) ^ π.parts.card *
          ∏ Λ ∈ π.parts, setPartialDeriv Λ V (Fin.cons y x)) /
          ∫ t in Ioi (0 : ℝ), mevDensityOfExp V (Fin.cons t x) := by
  rw [condMevDensityOfExp_def, mevDensityOfExp_def, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun π _ ↦ by ring

/-- For `V` of regularity at least `p + 1` on an open set `U` containing the ray
`{Fin.cons t x | t ∈ Ioi 0}` and `Fin.cons y x`, `condMevDensityOfExp V y x` equals the ratio
of mixed partial derivatives of `exp (-V)`. -/
theorem condMevDensityOfExp_eq_setPartialDeriv_div {p : ℕ} {U : Set (Fin (p + 1) → ℝ)}
    (hU : IsOpen U) {V : (Fin (p + 1) → ℝ) → ℝ} {n : ℕ∞ω} (hV : ContDiffOn ℝ n V U)
    (hn : ((p + 1 : ℕ) : ℕ∞ω) ≤ n) {y : ℝ} {x : Fin p → ℝ} (hy : Fin.cons y x ∈ U)
    (hray : ∀ t ∈ Ioi (0 : ℝ), Fin.cons t x ∈ U) :
    condMevDensityOfExp V y x =
      setPartialDeriv Finset.univ (fun w ↦ Real.exp (-V w)) (Fin.cons y x) /
        ∫ t in Ioi (0 : ℝ),
          setPartialDeriv Finset.univ (fun w ↦ Real.exp (-V w)) (Fin.cons t x) := by
  rw [condMevDensityOfExp_def, mevDensityOfExp_eq_setPartialDeriv hU hV hn hy]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
    mevDensityOfExp_eq_setPartialDeriv hU hV hn (hray t ht)

/-- Nonnegativity of `condMevDensityOfExp V y x` for `y > 0` when all nonempty mixed partial
derivatives of `V` along `Ioi 0` are nonpositive. -/
theorem condMevDensityOfExp_nonneg {p : ℕ} {V : (Fin (p + 1) → ℝ) → ℝ} {y : ℝ}
    {x : Fin p → ℝ} (hy : 0 < y)
    (hnonpos : ∀ t ∈ Ioi (0 : ℝ), ∀ Λ : Finset (Fin (p + 1)), Λ.Nonempty →
      setPartialDeriv Λ V (Fin.cons t x) ≤ 0) :
    0 ≤ condMevDensityOfExp V y x := by
  rw [condMevDensityOfExp_def]
  refine div_nonneg (mevDensityOfExp_nonneg (hnonpos y hy)) ?_
  exact setIntegral_nonneg measurableSet_Ioi fun t ht ↦ mevDensityOfExp_nonneg (hnonpos t ht)

/-- Normalization of `condMevDensityOfExp`: its integral over `(0, ∞)` equals `1` whenever the
marginal density integral is nonzero. -/
theorem integral_condMevDensityOfExp_eq_one {p : ℕ} {V : (Fin (p + 1) → ℝ) → ℝ}
    {x : Fin p → ℝ} (hZ : ∫ t in Ioi (0 : ℝ), mevDensityOfExp V (Fin.cons t x) ≠ 0) :
    ∫ y in Ioi (0 : ℝ), condMevDensityOfExp V y x = 1 := by
  simp_rw [condMevDensityOfExp_def, integral_div]
  exact div_self hZ

private lemma integrableOn_condMevDensityOfExp_Ioi {p : ℕ} {V : (Fin (p + 1) → ℝ) → ℝ}
    {x : Fin p → ℝ} (hZ : ∫ t in Ioi (0 : ℝ), mevDensityOfExp V (Fin.cons t x) ≠ 0) :
    IntegrableOn (fun y ↦ condMevDensityOfExp V y x) (Ioi (0 : ℝ)) := by
  have hint : IntegrableOn (fun t ↦ mevDensityOfExp V (Fin.cons t x)) (Ioi (0 : ℝ)) := by
    by_contra hnot
    exact hZ (integral_undef hnot)
  change Integrable (fun y ↦ condMevDensityOfExp V y x) (volume.restrict (Ioi 0))
  simp_rw [condMevDensityOfExp_def]
  exact hint.div_const _

/-- Nonnegativity of the conditional CDF `∫ t in Ioc 0 y, condMevDensityOfExp V t x`. -/
theorem setIntegral_Ioc_condMevDensityOfExp_nonneg {p : ℕ} {V : (Fin (p + 1) → ℝ) → ℝ}
    (y : ℝ) {x : Fin p → ℝ}
    (hnonpos : ∀ t ∈ Ioi (0 : ℝ), ∀ Λ : Finset (Fin (p + 1)), Λ.Nonempty →
      setPartialDeriv Λ V (Fin.cons t x) ≤ 0) :
    0 ≤ ∫ t in Ioc (0 : ℝ) y, condMevDensityOfExp V t x :=
  setIntegral_nonneg measurableSet_Ioc fun _ ht ↦ condMevDensityOfExp_nonneg ht.1 hnonpos

/-- Upper bound `≤ 1` on the conditional CDF `∫ t in Ioc 0 y, condMevDensityOfExp V t x`. -/
theorem setIntegral_Ioc_condMevDensityOfExp_le_one {p : ℕ} {V : (Fin (p + 1) → ℝ) → ℝ}
    (y : ℝ) {x : Fin p → ℝ}
    (hnonpos : ∀ t ∈ Ioi (0 : ℝ), ∀ Λ : Finset (Fin (p + 1)), Λ.Nonempty →
      setPartialDeriv Λ V (Fin.cons t x) ≤ 0)
    (hZ : 0 < ∫ t in Ioi (0 : ℝ), mevDensityOfExp V (Fin.cons t x)) :
    ∫ t in Ioc (0 : ℝ) y, condMevDensityOfExp V t x ≤ 1 := by
  rw [← integral_condMevDensityOfExp_eq_one hZ.ne']
  refine setIntegral_mono_set (integrableOn_condMevDensityOfExp_Ioi hZ.ne') ?_
    (Eventually.of_forall fun _ ht ↦ ht.1)
  exact (ae_restrict_iff' measurableSet_Ioi).2
    (ae_of_all _ fun t ht ↦ condMevDensityOfExp_nonneg ht hnonpos)

/-- Conditional CDF values lie in `[0, 1]`. -/
theorem setIntegral_Ioc_condMevDensityOfExp_mem_Icc {p : ℕ} {V : (Fin (p + 1) → ℝ) → ℝ}
    (y : ℝ) {x : Fin p → ℝ}
    (hnonpos : ∀ t ∈ Ioi (0 : ℝ), ∀ Λ : Finset (Fin (p + 1)), Λ.Nonempty →
      setPartialDeriv Λ V (Fin.cons t x) ≤ 0)
    (hZ : 0 < ∫ t in Ioi (0 : ℝ), mevDensityOfExp V (Fin.cons t x)) :
    ∫ t in Ioc (0 : ℝ) y, condMevDensityOfExp V t x ∈ Icc (0 : ℝ) 1 :=
  ⟨setIntegral_Ioc_condMevDensityOfExp_nonneg y hnonpos,
    setIntegral_Ioc_condMevDensityOfExp_le_one y hnonpos hZ⟩

/-- Monotonicity of the conditional CDF `y ↦ ∫ t in Ioc 0 y, condMevDensityOfExp V t x`. -/
theorem monotone_setIntegral_Ioc_condMevDensityOfExp {p : ℕ} {V : (Fin (p + 1) → ℝ) → ℝ}
    {x : Fin p → ℝ}
    (hnonpos : ∀ t ∈ Ioi (0 : ℝ), ∀ Λ : Finset (Fin (p + 1)), Λ.Nonempty →
      setPartialDeriv Λ V (Fin.cons t x) ≤ 0)
    (hZ : 0 < ∫ t in Ioi (0 : ℝ), mevDensityOfExp V (Fin.cons t x)) :
    Monotone fun y : ℝ ↦ ∫ t in Ioc (0 : ℝ) y, condMevDensityOfExp V t x := by
  intro y₁ y₂ hy
  refine setIntegral_mono_set
    ((integrableOn_condMevDensityOfExp_Ioi hZ.ne').mono_set Set.Ioc_subset_Ioi_self) ?_
    (Eventually.of_forall (Set.Ioc_subset_Ioc_right hy))
  exact (ae_restrict_iff' measurableSet_Ioc).2
    (ae_of_all _ fun t ht ↦ condMevDensityOfExp_nonneg ht.1 hnonpos)

/-- Right-tail convergence `∫ t in Ioc 0 y, condMevDensityOfExp V t x → 1` as `y → ∞`. -/
theorem tendsto_setIntegral_Ioc_condMevDensityOfExp {p : ℕ} {V : (Fin (p + 1) → ℝ) → ℝ}
    {x : Fin p → ℝ} (hZ : 0 < ∫ t in Ioi (0 : ℝ), mevDensityOfExp V (Fin.cons t x)) :
    Tendsto (fun y : ℝ ↦ ∫ t in Ioc (0 : ℝ) y, condMevDensityOfExp V t x) atTop (𝓝 1) := by
  have htend := intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
    (integrableOn_condMevDensityOfExp_Ioi hZ.ne') tendsto_id
  rw [integral_condMevDensityOfExp_eq_one hZ.ne'] at htend
  refine htend.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
  exact intervalIntegral.integral_of_le hy

/-- Bivariate independent benchmark for `mevDensityOfExp`: on `V(w) = (w 0)⁻¹ + (w 1)⁻¹`,
`mevDensityOfExp V z = (z 0 ^ 2)⁻¹ * (z 1 ^ 2)⁻¹ * Real.exp (-(z 0)⁻¹ - (z 1)⁻¹)` whenever
`z 0 ≠ 0` and `z 1 ≠ 0`. -/
theorem mevDensityOfExp_inv_add_inv {z : Fin 2 → ℝ} (hz0 : z 0 ≠ 0) (hz1 : z 1 ≠ 0) :
    mevDensityOfExp (fun w : Fin 2 → ℝ ↦ (w 0)⁻¹ + (w 1)⁻¹) z =
      (z 0 ^ 2)⁻¹ * (z 1 ^ 2)⁻¹ * Real.exp (-(z 0)⁻¹ - (z 1)⁻¹) := by
  let V : (Fin 2 → ℝ) → ℝ := fun w ↦ (w 0)⁻¹ + (w 1)⁻¹
  have h0 : ∀ w : Fin 2 → ℝ, w 0 ≠ 0 → coordSliceDeriv 0 V w = -(w 0 ^ 2)⁻¹ := by
    intro w hw0
    have hd : HasDerivAt (fun t : ℝ ↦ V (Function.update w 0 t)) (-(w 0 ^ 2)⁻¹) (w 0) := by
      have hfun : (fun t : ℝ ↦ V (Function.update w 0 t)) = fun t : ℝ ↦ t⁻¹ + (w 1)⁻¹ := by
        ext t; simp [V]
      rw [hfun]
      exact (hasDerivAt_inv hw0).add_const (w 1)⁻¹
    exact hd.deriv
  have h1 : ∀ w : Fin 2 → ℝ, w 1 ≠ 0 → coordSliceDeriv 1 V w = -(w 1 ^ 2)⁻¹ := by
    intro w hw1
    have hd : HasDerivAt (fun t : ℝ ↦ V (Function.update w 1 t)) (-(w 1 ^ 2)⁻¹) (w 1) := by
      have hfun : (fun t : ℝ ↦ V (Function.update w 1 t)) = fun t : ℝ ↦ (w 0)⁻¹ + t⁻¹ := by
        ext t; simp [V]
      rw [hfun]
      exact (hasDerivAt_inv hw1).const_add (w 0)⁻¹
    exact hd.deriv
  have h01 : coordSliceDeriv 0 (coordSliceDeriv 1 V) z = 0 := by
    have hfun : (fun t : ℝ ↦ coordSliceDeriv 1 V (Function.update z 0 t)) =
        fun _ : ℝ ↦ -(z 1 ^ 2)⁻¹ := by
      ext t
      exact h1 (Function.update z 0 t) (by simpa using hz1)
    rw [coordSliceDeriv_def, hfun, deriv_const]
  rw [mevDensityOfExp_fin_two, h0 z hz0, h1 z hz1, h01]
  simp only [sub_zero, neg_add, ← sub_eq_add_neg]
  ring

private lemma integral_Ioi_inv_sq_mul_exp_neg_inv :
    ∫ t in Ioi (0 : ℝ), (t ^ 2)⁻¹ * Real.exp (-t⁻¹) = 1 := by
  let g : ℝ → ℝ := fun t ↦ if 0 < t then Real.exp (-t⁻¹) else 0
  have hcont : ContinuousWithinAt g (Ici (0 : ℝ)) 0 := by
    have ht0 : Tendsto (fun t : ℝ ↦ Real.exp (-t⁻¹)) (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero)
    have hIoi : Tendsto g (𝓝[>] 0) (𝓝 0) :=
      ht0.congr' (eventually_mem_nhdsWithin.mono fun t ht ↦ by simp [g, Set.mem_Ioi.1 ht])
    have hg0 : g 0 = 0 := by simp [g]
    have hIci : insert (0 : ℝ) (Ioi 0) = Ici 0 := by
      ext t; simp [le_iff_eq_or_lt, eq_comm]
    rw [ContinuousWithinAt, hg0, ← hIci, nhdsWithin_insert]
    exact tendsto_sup.2 ⟨by simpa [hg0] using tendsto_pure_nhds g 0, hIoi⟩
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g ((t ^ 2)⁻¹ * Real.exp (-t⁻¹)) t := by
    intro t ht
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s⁻¹)) ((t ^ 2)⁻¹ * Real.exp (-t⁻¹)) t := by
      have hd := ((hasDerivAt_inv ht.ne').fun_neg).exp
      exact hd.congr_deriv (by simp only [neg_neg, mul_comm])
    exact hd_exp.congr_of_eventuallyEq
      (Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht) fun s hs ↦ by simp [g, Set.mem_Ioi.1 hs])
  have hnonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ (t ^ 2)⁻¹ * Real.exp (-t⁻¹) :=
    fun t _ ↦ by positivity
  have htend : Tendsto g atTop (𝓝 1) := by
    have hneg : Tendsto (fun t : ℝ ↦ -t⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-t⁻¹)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hneg
    exact h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by simp [g, ht])
  simpa [g] using integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg htend

/-- Bivariate independent benchmark for `condMevDensityOfExp`: on `V(w) = (w 0)⁻¹ + (w 1)⁻¹`,
the conditional density reduces to the unit Fréchet density `(y ^ 2)⁻¹ * Real.exp (-y⁻¹)` for
`y > 0` and `x 0 > 0`. -/
theorem condMevDensityOfExp_inv_add_inv {y : ℝ} (hy : 0 < y) {x : Fin 1 → ℝ} (hx : 0 < x 0) :
    condMevDensityOfExp (fun w : Fin 2 → ℝ ↦ (w 0)⁻¹ + (w 1)⁻¹) y x =
      (y ^ 2)⁻¹ * Real.exp (-y⁻¹) := by
  let V : (Fin 2 → ℝ) → ℝ := fun w ↦ (w 0)⁻¹ + (w 1)⁻¹
  let c : ℝ := (x 0 ^ 2)⁻¹ * Real.exp (-(x 0)⁻¹)
  have hc_pos : 0 < c := by positivity
  have hnum : mevDensityOfExp V (Fin.cons y x) = c * ((y ^ 2)⁻¹ * Real.exp (-y⁻¹)) := by
    dsimp only [V]
    rw [mevDensityOfExp_inv_add_inv (by simpa using hy.ne') (by simpa using hx.ne')]
    have h1 : (Fin.cons y x : Fin 2 → ℝ) 1 = x 0 := by
      rw [show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cons_succ]
    simp only [Fin.cons_zero, h1, c, Real.exp_sub, Real.exp_neg]
    ring
  have hden : ∫ t in Ioi (0 : ℝ), mevDensityOfExp V (Fin.cons t x) = c := by
    have hcongr : Set.EqOn (fun t : ℝ ↦ mevDensityOfExp V (Fin.cons t x))
        (fun t : ℝ ↦ c * ((t ^ 2)⁻¹ * Real.exp (-t⁻¹))) (Ioi 0) := by
      intro t ht
      dsimp only [V]
      rw [mevDensityOfExp_inv_add_inv (by simpa using ht.ne') (by simpa using hx.ne')]
      have h1 : (Fin.cons t x : Fin 2 → ℝ) 1 = x 0 := by
        rw [show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cons_succ]
      simp only [Fin.cons_zero, h1, c, Real.exp_sub, Real.exp_neg]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_Ioi_inv_sq_mul_exp_neg_inv, mul_one]
  rw [condMevDensityOfExp_def, hnum, hden, mul_div_cancel_left₀ _ hc_pos.ne']

end MevDensity

end ProbabilityTheory
