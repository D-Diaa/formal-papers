module

public import PaperLib.Analysis.RiemannStieltjes.Basic
public import PaperLib.Analysis.RiemannStieltjes.Integrability
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.Tactic.Positivity

/-!
# Trapezoidal Riemann-Stieltjes Integration for Lipschitz Functions

This module connects the canonical one-dimensional Riemann-Stieltjes integral
`MeasureTheory.riemannStieltjesIntegral` (from `PaperLib.Analysis.RiemannStieltjes.Basic`) to
refinement limits along `Filter.atTop` on `Finset ℝ` of trapezoidal partition sums
`PaperLib.MeasureTheory.finsetRS F G a b P` for functions $F, G : \mathbb{R} \to \mathbb{R}$ that
are Lipschitz on $[a, b]$, and establishes Lipschitz integrability, trapezoidal convergence,
bilinearity helpers, interval splitting, affine/reflection reparametrization identities, integral
mass and uniform-grid bounds, and uniform convergence stability.

## Main definitions

- `PaperLib.MeasureTheory.finsetRS`: trapezoidal Riemann-Stieltjes partition sums on $[a, b]$
  induced by a finite point set $P \subset \mathbb{R}$.
- `PaperLib.MeasureTheory.uniformGridPt`: uniform $m$-subdivision grid points on $[a, b]$.

## Main results

- Integrability and trapezoidal convergence to `MeasureTheory.riemannStieltjesIntegral`:
  `PaperLib.MeasureTheory.riemannStieltjesIntegrableOn_of_lipschitzOn`,
  `PaperLib.MeasureTheory.tendsto_finsetRS_of_integrable`,
  `PaperLib.MeasureTheory.tendsto_finsetRS`,
  `PaperLib.MeasureTheory.riemannStieltjesIntegral_eq_limUnder_finsetRS`.
- Bilinearity and fundamental identities:
  `PaperLib.MeasureTheory.riemannStieltjesIntegral_of_le`,
  `PaperLib.MeasureTheory.riemannStieltjesIntegral_zero_right`,
  `PaperLib.MeasureTheory.riemannStieltjesIntegral_id_id`,
  `PaperLib.MeasureTheory.riemannStieltjesIntegral_add_left`,
  `PaperLib.MeasureTheory.riemannStieltjesIntegral_sub_left`,
  `PaperLib.MeasureTheory.riemannStieltjesIntegral_neg_left`,
  `PaperLib.MeasureTheory.riemannStieltjesIntegral_smul_left`,
  `PaperLib.MeasureTheory.riemannStieltjesIntegral_smul_right`.
- Domain operations: `PaperLib.MeasureTheory.riemannStieltjesIntegral_add_interval`,
  `PaperLib.MeasureTheory.riemannStieltjesIntegral_comp_add`,
  `PaperLib.MeasureTheory.riemannStieltjesIntegral_comp_add_sub`,
  `PaperLib.MeasureTheory.riemannStieltjesIntegral_comp_sub`.
- Quantitative bounds and uniform stability:
  `PaperLib.MeasureTheory.abs_riemannStieltjesIntegral_le_integral_abs`,
  `PaperLib.MeasureTheory.abs_riemannStieltjesIntegral_le_of_lipschitzOn`,
  `PaperLib.MeasureTheory.abs_riemannStieltjesIntegral_sub_sum_le`,
  `PaperLib.MeasureTheory.tendsto_riemannStieltjesIntegral_of_tendsto_uniform`.

## References

- Walter Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987, ISBN `0-07-100276-6`.
- Luigi Ambrosio and Bernd Kirchheim, *Currents in metric spaces*, Acta Mathematica 185 (2000),
  1--80, DOI `10.1007/bf02392711`.
-/

public section

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory Filter Set
open scoped Topology

/-! ### Private partition-sum helpers -/

private noncomputable def listRS (F G : ℝ → ℝ) : ℝ → List ℝ → ℝ → ℝ
  | a, [], b => (F a + F b) / 2 * (G b - G a)
  | a, x :: xs, b => (F a + F x) / 2 * (G x - G a) + listRS F G x xs b

private lemma listRS_eq_zipWith_sum (F G : ℝ → ℝ) : ∀ (a : ℝ) (L : List ℝ) (b : ℝ),
    listRS F G a L b =
      (List.zipWith (fun x y ↦ (F x + F y) / 2 * (G y - G x)) (a :: L) (L ++ [b])).sum
  | _, [], _ => by simp [listRS]
  | _, x :: xs, b => by simp [listRS, listRS_eq_zipWith_sum F G x xs b]

private lemma listRS_const_left (c : ℝ) (G : ℝ → ℝ) :
    ∀ (a : ℝ) (L : List ℝ) (b : ℝ), listRS (fun _ ↦ c) G a L b = c * (G b - G a)
  | _, [], _ => by simp only [listRS]; ring
  | _, x :: xs, b => by simp only [listRS, listRS_const_left c G x xs b]; ring

private lemma listRS_const_right (F : ℝ → ℝ) (c : ℝ) :
    ∀ (a : ℝ) (L : List ℝ) (b : ℝ), listRS F (fun _ ↦ c) a L b = 0
  | _, [], _ => by simp [listRS]
  | _, x :: xs, b => by simp [listRS, listRS_const_right F c x xs b]

private lemma listRS_linear_comb_left (c₁ c₂ : ℝ) (F₁ F₂ G : ℝ → ℝ) :
    ∀ (a : ℝ) (L : List ℝ) (b : ℝ),
      listRS (fun t ↦ c₁ * F₁ t + c₂ * F₂ t) G a L b =
        c₁ * listRS F₁ G a L b + c₂ * listRS F₂ G a L b
  | _, [], _ => by simp only [listRS]; ring
  | _, x :: xs, b => by
    simp only [listRS, listRS_linear_comb_left c₁ c₂ F₁ F₂ G x xs b]; ring

private lemma listRS_id_id : ∀ (a : ℝ) (L : List ℝ) (b : ℝ),
    listRS id id a L b = (b ^ 2 - a ^ 2) / 2
  | _, [], _ => by simp only [listRS, id_eq]; ring
  | _, x :: xs, b => by simp only [listRS, id_eq, listRS_id_id x xs b]; ring

private lemma listRS_append (F G : ℝ → ℝ) :
    ∀ (a : ℝ) (L₁ : List ℝ) (c : ℝ) (L₂ : List ℝ) (b : ℝ),
      listRS F G a (L₁ ++ c :: L₂) b = listRS F G a L₁ c + listRS F G c L₂ b
  | _, [], _, _, _ => rfl
  | _, x :: xs, c, L₂, b => by
    simp only [List.cons_append, listRS, listRS_append F G x xs c L₂ b]; ring

private lemma abs_mid_mul_le {u v d M K Δ : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ M)
    (hd : |d| ≤ K * Δ) : |(u + v) / 2 * d| ≤ M * K * Δ := by
  have hmid : |(u + v) / 2| ≤ M := by
    rw [abs_div, abs_two, div_le_iff₀ two_pos]; linarith [abs_add_le u v]
  rw [abs_mul]
  exact (mul_le_mul hmid hd (abs_nonneg _) ((abs_nonneg u).trans hu)).trans_eq (by ring)

private lemma abs_listRS_le {F G : ℝ → ℝ} {M K a b : ℝ} {L : List ℝ} (hab : a ≤ b)
    (hp : L.Pairwise (· ≤ ·)) (hmem : ∀ x ∈ L, x ∈ Icc a b)
    (hF : ∀ t ∈ Icc a b, |F t| ≤ M)
    (hG : ∀ x y, a ≤ x → x ≤ y → y ≤ b → |G y - G x| ≤ K * (y - x)) :
    |listRS F G a L b| ≤ M * K * (b - a) := by
  induction L generalizing a with
  | nil =>
    exact abs_mid_mul_le (hF a ⟨le_rfl, hab⟩) (hF b ⟨hab, le_rfl⟩)
      (hG a b le_rfl hab le_rfl)
  | cons x xs ih =>
    rw [List.pairwise_cons] at hp
    have hx := hmem x List.mem_cons_self
    have h_step := abs_mid_mul_le (hF a ⟨le_rfl, hab⟩) (hF x hx) (hG a x le_rfl hx.1 hx.2)
    have h_rest := ih hx.2 hp.2
      (fun y hy ↦ ⟨hp.1 y hy, (hmem y (List.mem_cons_of_mem x hy)).2⟩)
      (fun t ht ↦ hF t ⟨hx.1.trans ht.1, ht.2⟩)
      (fun u v h1 h2 h3 ↦ hG u v (hx.1.trans h1) h2 h3)
    simp only [listRS]
    linarith [abs_add_le ((F a + F x) / 2 * (G x - G a)) (listRS F G x xs b),
      show M * K * (x - a) + M * K * (b - x) = M * K * (b - a) by ring]

private noncomputable def partitionList (P : Finset ℝ) (a b : ℝ) : List ℝ :=
  (P.filter fun x ↦ a < x ∧ x < b).sort (· ≤ ·)

private lemma mem_partitionList {P : Finset ℝ} {a b x : ℝ} :
    x ∈ partitionList P a b ↔ x ∈ P ∧ a < x ∧ x < b := by simp [partitionList]

private lemma partitionList_split (P : Finset ℝ) {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hc : c ∈ P) : partitionList P a b = partitionList P a c ++ c :: partitionList P c b := by
  let l := partitionList P a c ++ c :: partitionList P c b
  have hlt (u v : ℝ) : (partitionList P u v).Pairwise (· < ·) :=
    ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp fun h ↦ lt_of_le_of_ne h.1 h.2
  have hl_lt : l.Pairwise (· < ·) := by
    rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨hlt a c, ⟨fun y hy ↦ (mem_partitionList.mp hy).2.1, hlt c b⟩,
      fun x hx y hy ↦ ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact (mem_partitionList.mp hx).2.2
    · exact (mem_partitionList.mp hx).2.2.trans (mem_partitionList.mp hy').2.1
  have hl_finset : l.toFinset = P.filter fun x ↦ a < x ∧ x < b := by
    ext x
    simp only [l, List.mem_toFinset, List.mem_append, List.mem_cons, mem_partitionList,
      Finset.mem_filter]
    refine ⟨?_, fun ⟨hP, h1, h2⟩ ↦ ?_⟩
    · rintro (⟨hP, h1, h2⟩ | rfl | ⟨hP, h1, h2⟩)
      · exact ⟨hP, h1, h2.trans hcb⟩
      · exact ⟨hc, hac, hcb⟩
      · exact ⟨hP, hac.trans h1, h2⟩
    · rcases lt_trichotomy x c with h | rfl | h
      · exact Or.inl ⟨hP, h1, h⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hP, h, h2⟩)
  rw [partitionList, ← hl_finset]
  exact (List.toFinset_sort (· ≤ ·) (hl_lt.imp ne_of_lt)).mpr (hl_lt.imp le_of_lt)

private lemma nonneg_of_lipschitzOn_Icc {F : ℝ → ℝ} {L a b : ℝ} (hab : a < b)
    (hF : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F x - F y| ≤ L * |x - y|) : 0 ≤ L := by
  have h := hF b ⟨hab.le, le_rfl⟩ a ⟨le_rfl, hab.le⟩
  rw [abs_of_pos (sub_pos.mpr hab)] at h
  exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) (sub_pos.mpr hab)

private lemma exists_pos_nat_div_lt {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ C / (m : ℝ) < ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (C / ε)
  have hm_pos : 0 < m := Nat.cast_pos.mp ((div_nonneg hC hε.le).trans_lt hm)
  exact ⟨m, hm_pos,
    (div_lt_iff₀ (Nat.cast_pos.mpr hm_pos)).mpr (by linarith [(div_lt_iff₀ hε).mp hm])⟩

private lemma eq_of_sub_sum_le {I₁ I₂ C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m : ℕ, 0 < m → ∃ S : ℝ, |I₁ - S| ≤ C / m ∧ |I₂ - S| ≤ C / m) :
    I₁ = I₂ := by
  refine sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_))
  obtain ⟨m, hm_pos, hm_lt⟩ := exists_pos_nat_div_lt (C := 2 * C) (by positivity) hε
  obtain ⟨S, h₁, h₂⟩ := h m hm_pos
  rw [show I₁ - I₂ = (I₁ - S) - (I₂ - S) by ring]
  linarith [abs_sub (I₁ - S) (I₂ - S), show 2 * C / (m : ℝ) = C / m + C / m by ring]

private lemma lip_shift {F : ℝ → ℝ} {L a b c : ℝ}
    (hF : ∀ x ∈ Icc (a + c) (b + c), ∀ y ∈ Icc (a + c) (b + c),
      |F x - F y| ≤ L * |x - y|) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F (x + c) - F (y + c)| ≤ L * |x - y| :=
  fun x hx y hy ↦ by
    simpa [add_sub_add_right_eq_sub] using
      hF (x + c) ⟨by linarith [hx.1], by linarith [hx.2]⟩
        (y + c) ⟨by linarith [hy.1], by linarith [hy.2]⟩

private lemma lip_reflect {F : ℝ → ℝ} {L a b : ℝ}
    (hF : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F x - F y| ≤ L * |x - y|) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F (a + b - x) - F (a + b - y)| ≤ L * |x - y| :=
  fun x hx y hy ↦ by
    simpa [sub_sub_sub_cancel_left, abs_sub_comm] using
      hF (a + b - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
        (a + b - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩

/-! ### Partition sums and uniform grid points -/

/-- Trapezoidal Riemann-Stieltjes sum of $F$ with respect to $G$ on $[a, b]$ induced by a finite
point set $P \subset \mathbb{R}$, returning $0$ whenever $b \le a$. -/
noncomputable def finsetRS (F G : ℝ → ℝ) (a b : ℝ) (P : Finset ℝ) : ℝ :=
  if b ≤ a then 0
  else
    let pts := (P.filter fun x ↦ a < x ∧ x < b).sort (· ≤ ·)
    (List.zipWith (fun x y ↦ (F x + F y) / 2 * (G y - G x)) (a :: pts) (pts ++ [b])).sum

/-- Definitional unfolding of `finsetRS`. -/
lemma finsetRS_def (F G : ℝ → ℝ) (a b : ℝ) (P : Finset ℝ) :
    finsetRS F G a b P = if b ≤ a then 0 else
      let pts := (P.filter fun x ↦ a < x ∧ x < b).sort (· ≤ ·)
      (List.zipWith (fun x y ↦ (F x + F y) / 2 * (G y - G x)) (a :: pts) (pts ++ [b])).sum := by
  rfl

private lemma finsetRS_eq_listRS_of_le (F G : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (P : Finset ℝ) : finsetRS F G a b P = listRS F G a (partitionList P a b) b := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · have hnil : partitionList P a a = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun _ hx ↦ by linarith [(mem_partitionList.mp hx).2]
    simp [finsetRS, hnil, listRS]
  · simp only [finsetRS, not_le.mpr hab', ↓reduceIte]
    exact (listRS_eq_zipWith_sum F G a (partitionList P a b) b).symm

/-- When $b \le a$, `finsetRS F G a b P = 0`. -/
lemma finsetRS_of_le (F G : ℝ → ℝ) {a b : ℝ} (hba : b ≤ a) (P : Finset ℝ) :
    finsetRS F G a b P = 0 := by simp [finsetRS, hba]

@[simp]
lemma finsetRS_self (F G : ℝ → ℝ) (a : ℝ) (P : Finset ℝ) : finsetRS F G a a P = 0 :=
  finsetRS_of_le F G le_rfl P

/-- Telescoping of `finsetRS` for a constant integrand $c$ when $a \le b$. -/
lemma finsetRS_const_left (c : ℝ) (G : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) (P : Finset ℝ) :
    finsetRS (fun _ ↦ c) G a b P = c * (G b - G a) := by
  rw [finsetRS_eq_listRS_of_le _ _ hab P]; exact listRS_const_left c G _ _ _

@[simp]
lemma finsetRS_zero_left (G : ℝ → ℝ) (a b : ℝ) (P : Finset ℝ) :
    finsetRS 0 G a b P = 0 := by
  rcases le_or_gt b a with hba | hab
  · exact finsetRS_of_le _ _ hba P
  · change finsetRS (fun _ ↦ 0) G a b P = 0; simp [finsetRS_const_left 0 G hab.le]

@[simp]
lemma finsetRS_const_right (F : ℝ → ℝ) (c a b : ℝ) (P : Finset ℝ) :
    finsetRS F (fun _ ↦ c) a b P = 0 := by
  rcases le_or_gt b a with hba | hab
  · exact finsetRS_of_le _ _ hba P
  · rw [finsetRS_eq_listRS_of_le _ _ hab.le P]; exact listRS_const_right F c _ _ _

@[simp]
lemma finsetRS_zero_right (F : ℝ → ℝ) (a b : ℝ) (P : Finset ℝ) : finsetRS F 0 a b P = 0 :=
  finsetRS_const_right F 0 a b P

private lemma finsetRS_linear_comb_left (c₁ c₂ : ℝ) (F₁ F₂ G : ℝ → ℝ) (a b : ℝ)
    (P : Finset ℝ) :
    finsetRS (fun t ↦ c₁ * F₁ t + c₂ * F₂ t) G a b P =
      c₁ * finsetRS F₁ G a b P + c₂ * finsetRS F₂ G a b P := by
  rcases le_or_gt b a with hba | hab
  · simp [finsetRS_of_le _ _ hba]
  · simp only [finsetRS_eq_listRS_of_le _ _ hab.le]; exact listRS_linear_comb_left ..

private lemma abs_finsetRS_le {F G : ℝ → ℝ} {M K a b : ℝ} (P : Finset ℝ) (hab : a ≤ b)
    (hF : ∀ t ∈ Icc a b, |F t| ≤ M)
    (hG : ∀ x y, a ≤ x → x ≤ y → y ≤ b → |G y - G x| ≤ K * (y - x)) :
    |finsetRS F G a b P| ≤ M * K * (b - a) := by
  rw [finsetRS_eq_listRS_of_le _ _ hab]
  exact abs_listRS_le hab (Finset.pairwise_sort _ _)
    (fun _ hx ↦ ⟨(mem_partitionList.mp hx).2.1.le, (mem_partitionList.mp hx).2.2.le⟩) hF hG

private lemma finsetRS_split (F G : ℝ → ℝ) {P : Finset ℝ} {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hc : c ∈ P) :
    finsetRS F G a c P + finsetRS F G c b P = finsetRS F G a b P := by
  rcases eq_or_lt_of_le hac with rfl | hac'
  · simp
  · rcases eq_or_lt_of_le hcb with rfl | hcb'
    · simp
    · rw [finsetRS_eq_listRS_of_le _ _ hac, finsetRS_eq_listRS_of_le _ _ hcb,
        finsetRS_eq_listRS_of_le _ _ (hac.trans hcb), partitionList_split P hac' hcb' hc,
        listRS_append]

private lemma finsetRS_sum_range (F G : ℝ → ℝ) (P : Finset ℝ) (t : ℕ → ℝ)
    (ht : Monotone t) : ∀ k : ℕ, (∀ i ≤ k, t i ∈ P) →
      finsetRS F G (t 0) (t k) P = ∑ i ∈ Finset.range k, finsetRS F G (t i) (t (i + 1)) P
  | 0, _ => by simp
  | k + 1, hP => by
    rw [Finset.sum_range_succ,
      ← finsetRS_sum_range F G P t ht k (fun i hi ↦ hP i (Nat.le_succ_of_le hi))]
    exact (finsetRS_split F G (ht (Nat.zero_le k)) (ht (Nat.le_succ k))
      (hP k (Nat.le_succ k))).symm

/-- The $i$-th point of the uniform $m$-subdivision of $[a, b]$, given by
$a + \frac{i}{m}(b - a)$. -/
noncomputable def uniformGridPt (a b : ℝ) (m i : ℕ) : ℝ :=
  a + (i : ℝ) / (m : ℝ) * (b - a)

/-- Definitional unfolding of `uniformGridPt`. -/
lemma uniformGridPt_def (a b : ℝ) (m i : ℕ) :
    uniformGridPt a b m i = a + (i : ℝ) / (m : ℝ) * (b - a) := by
  rfl

@[simp]
lemma uniformGridPt_zero (a b : ℝ) (m : ℕ) :
    uniformGridPt a b m 0 = a := by simp [uniformGridPt]

/-- At $i = m$ with $m > 0$, `uniformGridPt a b m m = b`. -/
lemma uniformGridPt_self (a b : ℝ) {m : ℕ} (hm : 0 < m) : uniformGridPt a b m m = b := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
  simp [uniformGridPt, div_self hm']

/-- Step size between consecutive points of the uniform $m$-subdivision of $[a, b]$. -/
lemma uniformGridPt_succ_sub (a b : ℝ) (m i : ℕ) :
    uniformGridPt a b m (i + 1) - uniformGridPt a b m i = (b - a) / (m : ℝ) := by
  simp only [uniformGridPt, Nat.cast_add, Nat.cast_one]; ring

/-- `uniformGridPt a b m` is monotone whenever $a \le b$. -/
lemma monotone_uniformGridPt {a b : ℝ} (hab : a ≤ b) (m : ℕ) :
    Monotone (uniformGridPt a b m) := fun _ _ hij ↦ by
  simp only [uniformGridPt]
  have h1 := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hij) (Nat.cast_nonneg m)
  linarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hab)]

/-- Every uniform grid point with $i \le m$ lies in $[a, b]$ when $a \le b$ and $m > 0$. -/
lemma uniformGridPt_mem_Icc {a b : ℝ} (hab : a ≤ b) {m i : ℕ} (hm : 0 < m) (hi : i ≤ m) :
    uniformGridPt a b m i ∈ Icc a b :=
  ⟨by simpa using monotone_uniformGridPt hab m (Nat.zero_le i),
    by simpa [uniformGridPt_self a b hm] using monotone_uniformGridPt hab m hi⟩

private noncomputable def uniformGridFinset (a b : ℝ) (m : ℕ) : Finset ℝ :=
  (Finset.range (m + 1)).image (uniformGridPt a b m)

private lemma abs_finsetRS_sub_sum_le {F G : ℝ → ℝ} {L_F K a b : ℝ} {m : ℕ}
    {P : Finset ℝ} (hab : a ≤ b) (hm : 0 < m) (hLF : 0 ≤ L_F)
    (hF : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F x - F y| ≤ L_F * |x - y|)
    (hG : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |G x - G y| ≤ K * |x - y|)
    (hP : uniformGridFinset a b m ⊆ P) (s_star : ℕ → ℝ)
    (hs : ∀ i < m, s_star i ∈ Icc (uniformGridPt a b m i) (uniformGridPt a b m (i + 1))) :
    |finsetRS F G a b P -
      ∑ i ∈ Finset.range m,
        F (s_star i) * (G (uniformGridPt a b m (i + 1)) - G (uniformGridPt a b m i))| ≤
      L_F * K * (b - a) ^ 2 / (m : ℝ) := by
  let t := uniformGridPt a b m
  have h_sum := finsetRS_sum_range F G P (uniformGridPt a b m) (monotone_uniformGridPt hab m) m
    fun i hi ↦ hP (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩)
  rw [uniformGridPt_zero, uniformGridPt_self a b hm] at h_sum
  rw [h_sum, ← Finset.sum_sub_distrib]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ Finset.range m,
          |finsetRS F G (t i) (t (i + 1)) P - F (s_star i) * (G (t (i + 1)) - G (t i))|
      ≤ ∑ _i ∈ Finset.range m, L_F * K * ((b - a) / (m : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have him : i < m := Finset.mem_range.mp hi
        have hsi := hs i him
        have h_sub : Icc (t i) (t (i + 1)) ⊆ Icc a b := fun u hu ↦
          ⟨(uniformGridPt_mem_Icc hab hm him.le).1.trans hu.1,
            hu.2.trans (uniformGridPt_mem_Icc hab hm (Nat.succ_le_of_lt him)).2⟩
        have ht_le : t i ≤ t (i + 1) := monotone_uniformGridPt hab m (Nat.le_succ i)
        have h_diff := finsetRS_linear_comb_left 1 (-1) F (fun _ ↦ F (s_star i)) G
          (t i) (t (i + 1)) P
        simp only [one_mul, neg_one_mul, ← sub_eq_add_neg,
          finsetRS_const_left _ _ ht_le] at h_diff
        have h_step : t (i + 1) - t i = (b - a) / (m : ℝ) := uniformGridPt_succ_sub a b m i
        have h_bd := abs_finsetRS_le (M := L_F * ((b - a) / (m : ℝ))) (K := K) P ht_le
          (fun u hu ↦ (hF u (h_sub hu) (s_star i) (h_sub hsi)).trans
            (mul_le_mul_of_nonneg_left (by
              rw [← h_step, abs_sub_le_iff]
              exact ⟨by linarith [hu.2, hsi.1], by linarith [hsi.2, hu.1]⟩) hLF))
          (fun u v htu huv hvt ↦ by
            simpa [abs_of_nonneg (sub_nonneg.mpr huv)] using
              hG v (h_sub ⟨htu.trans huv, hvt⟩) u (h_sub ⟨htu, huv.trans hvt⟩))
        rw [← h_diff]; rw [h_step] at h_bd
        linarith [show L_F * ((b - a) / (m : ℝ)) * K * ((b - a) / (m : ℝ)) =
          L_F * K * ((b - a) / (m : ℝ)) ^ 2 by ring]
    _ = (m : ℝ) * (L_F * K * ((b - a) / (m : ℝ)) ^ 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = L_F * K * (b - a) ^ 2 / (m : ℝ) := by field_simp [hm_ne]

/-! ### Bridge to canonical `MeasureTheory.riemannStieltjesIntegral`, convergence, and algebra -/

private lemma listRS_eq_avg_endpoint_sums (F G : ℝ → ℝ) :
    ∀ (a : ℝ) (L : List ℝ) (b : ℝ),
      listRS F G a L b =
        ((∑ k : Fin (L.length + 1),
            F ((a :: (L ++ [b]))[k.val]'(by simp)) *
              (G ((a :: (L ++ [b]))[k.val + 1]'(by simp; omega)) -
                G ((a :: (L ++ [b]))[k.val]'(by simp)))) +
          (∑ k : Fin (L.length + 1),
            F ((a :: (L ++ [b]))[k.val + 1]'(by simp; omega)) *
              (G ((a :: (L ++ [b]))[k.val + 1]'(by simp; omega)) -
                G ((a :: (L ++ [b]))[k.val]'(by simp))))) / 2
  | a, [], b => by simp [listRS]; ring
  | a, x :: xs, b => by
    conv_rhs => rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    rw [listRS, listRS_eq_avg_endpoint_sums F G x xs b]
    set S₁ : ℝ := ∑ k : Fin (xs.length + 1),
      F ((x :: (xs ++ [b]))[k.val]'(by simp)) *
        (G ((xs ++ [b])[k.val]'(by simp; omega)) - G ((x :: (xs ++ [b]))[k.val]'(by simp)))
    set S₂ : ℝ := ∑ k : Fin (xs.length + 1),
      F ((xs ++ [b])[k.val]'(by simp; omega)) *
        (G ((xs ++ [b])[k.val]'(by simp; omega)) - G ((x :: (xs ++ [b]))[k.val]'(by simp)))
    have hx0 : (x :: (xs ++ [b]))[0] = x := rfl
    simp only [List.cons_append, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ, hx0]
    change (F a + F x) / 2 * (G x - G a) + (S₁ + S₂) / 2 =
      (F a * (G x - G a) + S₁ + (F x * (G x - G a) + S₂)) / 2
    ring

private noncomputable def subdivisionOfFinset {a b : ℝ} (hab : a < b) (P : Finset ℝ) :
    IntervalSubdivision a b :=
  let L := partitionList P a b
  let v : List ℝ := a :: (L ++ [b])
  have hv_pair : v.Pairwise (· ≤ ·) := by
    have hL_le : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    have hL_mem : ∀ x ∈ L, a ≤ x ∧ x ≤ b :=
      fun _ hx ↦ ⟨(mem_partitionList.mp hx).2.1.le, (mem_partitionList.mp hx).2.2.le⟩
    rw [List.pairwise_cons, List.pairwise_append]
    refine ⟨?_, hL_le, List.pairwise_singleton _ _, ?_⟩
    · intro y hy
      rcases List.mem_append.mp hy with hyL | hyb
      · exact (hL_mem y hyL).1
      · rw [List.mem_singleton.mp hyb]; exact hab.le
    · intro x hx y hy
      rw [List.mem_singleton.mp hy]
      exact (hL_mem x hx).2
  { n := L.length + 1
    hn := Nat.succ_pos _
    pts := fun i ↦ v[i.val]'(by simp [v]; omega)
    monotone := fun i j hij ↦ by
      rcases eq_or_lt_of_le (Fin.le_iff_val_le_val.mp hij) with heq | hlt
      · simp [heq]
      · exact List.pairwise_iff_getElem.mp hv_pair i.val j.val
          (by simp [v]; omega) (by simp [v]; omega) hlt
    pts_zero := rfl
    pts_last := by simp [v, Fin.val_last] }

private lemma isRefinement_subdivisionOfFinset {a b : ℝ} (hab : a < b)
    (P₀ : IntervalSubdivision a b) {P : Finset ℝ}
    (hP : Finset.univ.image P₀.pts ⊆ P) :
    (subdivisionOfFinset hab P).IsRefinement P₀ := by
  rw [IntervalSubdivision.isRefinement_iff]
  intro i
  set x := P₀.pts i
  have hx_mem : x ∈ Icc a b := P₀.pts_mem_Icc i
  rcases eq_or_lt_of_le hx_mem.1 with hxa | hax
  · exact ⟨0, hxa⟩
  · rcases eq_or_lt_of_le hx_mem.2 with hxb | hxb
    · exact ⟨Fin.last _, (subdivisionOfFinset hab P).pts_last.trans hxb.symm⟩
    · have hxP : x ∈ P := hP (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      have hxL : x ∈ partitionList P a b := mem_partitionList.mpr ⟨hxP, hax, hxb⟩
      obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hxL
      refine ⟨⟨k + 1, by dsimp [subdivisionOfFinset]; omega⟩, ?_⟩
      change (partitionList P a b ++ [b])[k]'(by simp; omega) = x
      exact (List.getElem_append_left hk).trans hkx

private lemma finsetRS_eq_avg_taggedStieltjesSum (F G : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (P : Finset ℝ) :
    let Q := subdivisionOfFinset hab P
    finsetRS F G a b P =
      (Q.taggedStieltjesSum (fun k ↦ Q.pts k.castSucc) F G +
        Q.taggedStieltjesSum (fun k ↦ Q.pts k.succ) F G) / 2 := by
  intro Q
  rw [finsetRS_eq_listRS_of_le F G hab.le P, listRS_eq_avg_endpoint_sums,
    Q.taggedStieltjesSum_def, Q.taggedStieltjesSum_def]
  rfl

/-- When $b \le a$, `riemannStieltjesIntegral F G a b = 0`. -/
lemma riemannStieltjesIntegral_of_le (F G : ℝ → ℝ) {a b : ℝ} (hba : b ≤ a) :
    riemannStieltjesIntegral F G a b = 0 := by
  rcases eq_or_lt_of_le hba with rfl | hlt
  · exact riemannStieltjesIntegral_self F G b
  · exact riemannStieltjesIntegral_of_not_integrable fun h ↦ hlt.not_ge h.le

@[simp] lemma riemannStieltjesIntegral_zero_right (F : ℝ → ℝ) (a b : ℝ) :
    riemannStieltjesIntegral F 0 a b = 0 :=
  riemannStieltjesIntegral_const_right F a b 0

/-- Every pair of functions $F, G : \mathbb{R} \to \mathbb{R}$ that are Lipschitz on $[a, b]$
($a \le b$) is Riemann-Stieltjes integrable on $[a, b]$. -/
theorem riemannStieltjesIntegrableOn_of_lipschitzOn {F G : ℝ → ℝ} {L_F K a b : ℝ}
    (hab : a ≤ b)
    (hF : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F x - F y| ≤ L_F * |x - y|)
    (hG : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |G x - G y| ≤ K * |x - y|) :
    RiemannStieltjesIntegrableOn F G a b := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · exact riemannStieltjesIntegrableOn_self F G a
  have hLF : 0 ≤ L_F := nonneg_of_lipschitzOn_Icc hab' hF
  have hK : 0 ≤ K := nonneg_of_lipschitzOn_Icc hab' hG
  have hF_lip : LipschitzOnWith (Real.toNNReal L_F) F (Icc a b) :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ by
      simpa [Real.dist_eq, Real.coe_toNNReal L_F hLF] using hF x hx y hy
  have hG₁ : MonotoneOn (fun t ↦ K * t) (Icc a b) :=
    fun _ _ _ _ hxy ↦ mul_le_mul_of_nonneg_left hxy hK
  have hG₂ : MonotoneOn (fun t ↦ K * t - G t) (Icc a b) := fun x hx y hy hxy ↦ by
    have hstep : |G y - G x| ≤ K * (y - x) := by
      simpa [abs_of_nonneg (sub_nonneg.mpr hxy)] using hG y hy x hx
    linarith [(le_abs_self (G y - G x)).trans hstep]
  have hint₁ := ContinuousOn.riemannStieltjesIntegrableOn_of_monotoneOn hab hF_lip.continuousOn hG₁
  have hint₂ := ContinuousOn.riemannStieltjesIntegrableOn_of_monotoneOn hab hF_lip.continuousOn hG₂
  exact (hint₁.sub_right hint₂).congr (eqOn_refl F _) fun t _ ↦ by dsimp; ring

/-- Whenever `RiemannStieltjesIntegrableOn F G a b` holds, the trapezoidal partition sums
`finsetRS F G a b` converge along `Filter.atTop` to `riemannStieltjesIntegral F G a b`. -/
theorem tendsto_finsetRS_of_integrable {F G : ℝ → ℝ} {a b : ℝ}
    (h : RiemannStieltjesIntegrableOn F G a b) :
    Tendsto (finsetRS F G a b) atTop (𝓝 (riemannStieltjesIntegral F G a b)) := by
  rcases eq_or_lt_of_le h.le with rfl | hab'
  · rw [riemannStieltjesIntegral_self, funext (finsetRS_self F G a)]
    exact tendsto_const_nhds
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨P₀, hP₀⟩ := ((hasRiemannStieltjesIntegral_iff _ _ _ _ _).mp
    h.hasRiemannStieltjesIntegral).2.2 ε hε
  refine ⟨Finset.univ.image P₀.pts, fun P hP ↦ ?_⟩
  let Q := subdivisionOfFinset hab' P
  have href : Q.IsRefinement P₀ := isRefinement_subdivisionOfFinset hab' P₀ hP
  have h₁ := hP₀ Q href (fun k ↦ Q.pts k.castSucc) Q.isTag_pts_castSucc
  have h₂ := hP₀ Q href (fun k ↦ Q.pts k.succ) Q.isTag_pts_succ
  set I := riemannStieltjesIntegral F G a b
  rw [Real.dist_eq, finsetRS_eq_avg_taggedStieltjesSum F G hab' P]
  have havg :
      (Q.taggedStieltjesSum (fun k ↦ Q.pts k.castSucc) F G +
          Q.taggedStieltjesSum (fun k ↦ Q.pts k.succ) F G) / 2 - I =
        ((Q.taggedStieltjesSum (fun k ↦ Q.pts k.castSucc) F G - I) +
          (Q.taggedStieltjesSum (fun k ↦ Q.pts k.succ) F G - I)) / 2 := by ring
  rw [havg, abs_div, abs_two, div_lt_iff₀ two_pos]
  linarith [abs_add_le (Q.taggedStieltjesSum (fun k ↦ Q.pts k.castSucc) F G - I)
    (Q.taggedStieltjesSum (fun k ↦ Q.pts k.succ) F G - I)]

/-- Convergence of `finsetRS F G a b` along `Filter.atTop` to `riemannStieltjesIntegral F G a b`
whenever $a \le b$ and $F, G$ are Lipschitz on $[a, b]$. -/
theorem tendsto_finsetRS {F G : ℝ → ℝ} {L_F K a b : ℝ} (hab : a ≤ b)
    (hF : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F x - F y| ≤ L_F * |x - y|)
    (hG : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |G x - G y| ≤ K * |x - y|) :
    Tendsto (finsetRS F G a b) atTop (𝓝 (riemannStieltjesIntegral F G a b)) :=
  tendsto_finsetRS_of_integrable (riemannStieltjesIntegrableOn_of_lipschitzOn hab hF hG)

/-- For functions $F, G$ that are Lipschitz on $[a, b]$, the canonical
`riemannStieltjesIntegral F G a b` coincides with `limUnder atTop (finsetRS F G a b)`. -/
theorem riemannStieltjesIntegral_eq_limUnder_finsetRS {F G : ℝ → ℝ} {L_F K a b : ℝ}
    (hF : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F x - F y| ≤ L_F * |x - y|)
    (hG : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |G x - G y| ≤ K * |x - y|) :
    riemannStieltjesIntegral F G a b = limUnder atTop (finsetRS F G a b) := by
  rcases le_or_gt b a with hba | hab
  · rw [riemannStieltjesIntegral_of_le F G hba, funext (finsetRS_of_le F G hba)]
    exact tendsto_const_nhds.limUnder_eq.symm
  · exact (tendsto_finsetRS hab.le hF hG).limUnder_eq.symm

/-- Non-trivial evaluation witness: $\int_a^b t\, dt = \frac{1}{2}(b^2 - a^2)$ for $a \le b$. -/
theorem riemannStieltjesIntegral_id_id {a b : ℝ} (hab : a ≤ b) :
    riemannStieltjesIntegral id id a b = (b ^ 2 - a ^ 2) / 2 := by
  have hid : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |id x - id y| ≤ 1 * |x - y| :=
    fun _ _ _ _ ↦ by simp
  have hconst : finsetRS id id a b = fun _ ↦ (b ^ 2 - a ^ 2) / 2 :=
    funext fun P ↦ by rw [finsetRS_eq_listRS_of_le _ _ hab P, listRS_id_id]
  have ht := tendsto_finsetRS hab hid hid
  rw [hconst] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- Additivity of `riemannStieltjesIntegral` in a Lipschitz integrand. -/
theorem riemannStieltjesIntegral_add_left {F₁ F₂ G : ℝ → ℝ} {L₁ L₂ K a b : ℝ}
    (hF₁ : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F₁ x - F₁ y| ≤ L₁ * |x - y|)
    (hF₂ : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F₂ x - F₂ y| ≤ L₂ * |x - y|)
    (hG : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |G x - G y| ≤ K * |x - y|) :
    riemannStieltjesIntegral (fun t ↦ F₁ t + F₂ t) G a b =
      riemannStieltjesIntegral F₁ G a b + riemannStieltjesIntegral F₂ G a b := by
  rcases le_or_gt b a with hba | hab
  · simp [riemannStieltjesIntegral_of_le _ _ hba]
  · exact riemannStieltjesIntegral_add
      (riemannStieltjesIntegrableOn_of_lipschitzOn hab.le hF₁ hG)
      (riemannStieltjesIntegrableOn_of_lipschitzOn hab.le hF₂ hG)

/-- Subtraction linearity of `riemannStieltjesIntegral` in a Lipschitz integrand. -/
theorem riemannStieltjesIntegral_sub_left {F₁ F₂ G : ℝ → ℝ} {L₁ L₂ K a b : ℝ}
    (hF₁ : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F₁ x - F₁ y| ≤ L₁ * |x - y|)
    (hF₂ : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F₂ x - F₂ y| ≤ L₂ * |x - y|)
    (hG : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |G x - G y| ≤ K * |x - y|) :
    riemannStieltjesIntegral (fun t ↦ F₁ t - F₂ t) G a b =
      riemannStieltjesIntegral F₁ G a b - riemannStieltjesIntegral F₂ G a b := by
  rcases le_or_gt b a with hba | hab
  · simp [riemannStieltjesIntegral_of_le _ _ hba]
  · exact riemannStieltjesIntegral_sub
      (riemannStieltjesIntegrableOn_of_lipschitzOn hab.le hF₁ hG)
      (riemannStieltjesIntegrableOn_of_lipschitzOn hab.le hF₂ hG)

/-- Negation linearity of `riemannStieltjesIntegral` in a Lipschitz integrand. -/
theorem riemannStieltjesIntegral_neg_left {F G : ℝ → ℝ} {L_F K a b : ℝ}
    (_hF : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F x - F y| ≤ L_F * |x - y|)
    (_hG : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |G x - G y| ≤ K * |x - y|) :
    riemannStieltjesIntegral (fun t ↦ -F t) G a b = -riemannStieltjesIntegral F G a b :=
  riemannStieltjesIntegral_neg F G a b

/-- Scalar multiplication linearity of `riemannStieltjesIntegral` in a Lipschitz integrand. -/
theorem riemannStieltjesIntegral_smul_left (c : ℝ) {F G : ℝ → ℝ} {L_F K a b : ℝ}
    (_hF : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F x - F y| ≤ L_F * |x - y|)
    (_hG : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |G x - G y| ≤ K * |x - y|) :
    riemannStieltjesIntegral (fun t ↦ c * F t) G a b = c * riemannStieltjesIntegral F G a b :=
  riemannStieltjesIntegral_const_mul c F G a b

/-- Scalar multiplication linearity of `riemannStieltjesIntegral` in a Lipschitz integrator. -/
theorem riemannStieltjesIntegral_smul_right (c : ℝ) {F G : ℝ → ℝ} {L_F K a b : ℝ}
    (_hF : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F x - F y| ≤ L_F * |x - y|)
    (_hG : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |G x - G y| ≤ K * |x - y|) :
    riemannStieltjesIntegral F (fun t ↦ c * G t) a b = c * riemannStieltjesIntegral F G a b :=
  riemannStieltjesIntegral_const_mul_right c F G a b

/-- Interval additivity: $\int_a^c F\, dG + \int_c^b F\, dG = \int_a^b F\, dG$ for
$a \le c \le b$ and Lipschitz $F, G$ on $[a, b]$. -/
theorem riemannStieltjesIntegral_add_interval {F G : ℝ → ℝ} {L_F K a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b)
    (hF : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F x - F y| ≤ L_F * |x - y|)
    (hG : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |G x - G y| ≤ K * |x - y|) :
    riemannStieltjesIntegral F G a c + riemannStieltjesIntegral F G c b =
      riemannStieltjesIntegral F G a b := by
  have h₁ := tendsto_finsetRS hac
    (fun x hx y hy ↦ hF x ⟨hx.1, hx.2.trans hcb⟩ y ⟨hy.1, hy.2.trans hcb⟩)
    (fun x hx y hy ↦ hG x ⟨hx.1, hx.2.trans hcb⟩ y ⟨hy.1, hy.2.trans hcb⟩)
  have h₂ := tendsto_finsetRS hcb
    (fun x hx y hy ↦ hF x ⟨hac.trans hx.1, hx.2⟩ y ⟨hac.trans hy.1, hy.2⟩)
    (fun x hx y hy ↦ hG x ⟨hac.trans hx.1, hx.2⟩ y ⟨hac.trans hy.1, hy.2⟩)
  have h₃ := tendsto_finsetRS (hac.trans hcb) hF hG
  exact tendsto_nhds_unique
    ((h₁.add h₂).congr' (eventually_atTop.mpr ⟨{c}, fun P hP ↦
      finsetRS_split F G hac hcb (Finset.singleton_subset_iff.mp hP)⟩))
    h₃

/-! ### Uniform-grid approximation, translation invariance, and reversal -/

/-- Uniform-grid approximation bound: for $m \ge 1$, $a \le b$, Lipschitz functions $F, G$ on
$[a, b]$, and sample points $s_i^* \in [t_i, t_{i+1}]$ where $t_i = a + \frac{i}{m}(b - a)$,
$\left|\int_a^b F\, dG - \sum_{i=0}^{m-1} F(s_i^*)(G(t_{i+1}) - G(t_i))\right|
\le \frac{L_F K (b - a)^2}{m}$. -/
theorem abs_riemannStieltjesIntegral_sub_sum_le {F G : ℝ → ℝ} {L_F K a b : ℝ} {m : ℕ}
    (hab : a ≤ b) (hm : 0 < m)
    (hF : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F x - F y| ≤ L_F * |x - y|)
    (hG : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |G x - G y| ≤ K * |x - y|)
    (s_star : ℕ → ℝ)
    (hs : ∀ i < m, s_star i ∈ Icc (uniformGridPt a b m i) (uniformGridPt a b m (i + 1))) :
    |riemannStieltjesIntegral F G a b -
      ∑ i ∈ Finset.range m,
        F (s_star i) * (G (uniformGridPt a b m (i + 1)) - G (uniformGridPt a b m i))| ≤
      L_F * K * (b - a) ^ 2 / (m : ℝ) := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · simp [uniformGridPt]
  · refine le_of_tendsto (((continuous_abs.comp (continuous_id.sub continuous_const)).tendsto
      _).comp (tendsto_finsetRS hab hF hG)) ?_
    filter_upwards [Filter.mem_atTop (uniformGridFinset a b m)] with P hP
    exact abs_finsetRS_sub_sum_le hab hm (nonneg_of_lipschitzOn_Icc hab' hF) hF hG hP s_star hs

private lemma abs_rs_sub_leftSum_le {F G : ℝ → ℝ} {L_F K a b : ℝ} {m : ℕ}
    (hab : a ≤ b) (hm : 0 < m)
    (hF : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F x - F y| ≤ L_F * |x - y|)
    (hG : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |G x - G y| ≤ K * |x - y|) :
    |riemannStieltjesIntegral F G a b -
      ∑ i ∈ Finset.range m,
        F (uniformGridPt a b m i) *
          (G (uniformGridPt a b m (i + 1)) - G (uniformGridPt a b m i))| ≤
      L_F * K * (b - a) ^ 2 / (m : ℝ) :=
  abs_riemannStieltjesIntegral_sub_sum_le hab hm hF hG (uniformGridPt a b m)
    fun i _ ↦ ⟨le_rfl, monotone_uniformGridPt hab m (Nat.le_succ i)⟩

/-- Translation invariance: $\int_a^b F(t + c)\, d(G(t + c)) = \int_{a+c}^{b+c} F(t)\, dG(t)$. -/
theorem riemannStieltjesIntegral_comp_add {F G : ℝ → ℝ} {L_F K a b : ℝ} (c : ℝ)
    (hF : ∀ x ∈ Icc (a + c) (b + c), ∀ y ∈ Icc (a + c) (b + c),
      |F x - F y| ≤ L_F * |x - y|)
    (hG : ∀ x ∈ Icc (a + c) (b + c), ∀ y ∈ Icc (a + c) (b + c),
      |G x - G y| ≤ K * |x - y|) :
    riemannStieltjesIntegral (fun t ↦ F (t + c)) (fun t ↦ G (t + c)) a b =
      riemannStieltjesIntegral F G (a + c) (b + c) := by
  rcases le_or_gt b a with hba | hab
  · rw [riemannStieltjesIntegral_of_le _ _ hba, riemannStieltjesIntegral_of_le _ _ (by linarith)]
  · have habc : a + c < b + c := by linarith
    have hLF : 0 ≤ L_F := nonneg_of_lipschitzOn_Icc habc hF
    have hK : 0 ≤ K := nonneg_of_lipschitzOn_Icc habc hG
    refine eq_of_sub_sum_le (C := L_F * K * (b - a) ^ 2) (by positivity) fun m hm ↦ ?_
    let s₂ := uniformGridPt (a + c) (b + c) m
    refine ⟨∑ i ∈ Finset.range m, F (s₂ i) * (G (s₂ (i + 1)) - G (s₂ i)), ?_, ?_⟩
    · have h_pt : ∀ i, uniformGridPt a b m i + c = s₂ i := fun i ↦ by
        simp only [s₂, uniformGridPt]; ring
      simpa only [h_pt] using abs_rs_sub_leftSum_le hab.le hm (lip_shift hF) (lip_shift hG)
    · simpa [add_sub_add_right_eq_sub] using abs_rs_sub_leftSum_le habc.le hm hF hG

private lemma sum_uniformGridPt_reflect_eq_neg (F G : ℝ → ℝ) (a b : ℝ) {m : ℕ}
    (hm : 0 < m) :
    (∑ i ∈ Finset.range m,
      F (a + b - uniformGridPt a b m (i + 1)) *
        (G (a + b - uniformGridPt a b m (i + 1)) - G (a + b - uniformGridPt a b m i))) =
    -∑ i ∈ Finset.range m,
      F (uniformGridPt a b m i) *
        (G (uniformGridPt a b m (i + 1)) - G (uniformGridPt a b m i)) := by
  let t := uniformGridPt a b m
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
  have h_pt : ∀ i ≤ m, a + b - t i = t (m - i) := fun i hi ↦ by
    simp only [t, uniformGridPt, Nat.cast_sub hi]; field_simp [hm_ne]; ring
  change (∑ i ∈ Finset.range m,
      F (a + b - t (i + 1)) * (G (a + b - t (i + 1)) - G (a + b - t i))) =
    -∑ i ∈ Finset.range m, F (t i) * (G (t (i + 1)) - G (t i))
  rw [← Finset.sum_neg_distrib, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i < m := Finset.mem_range.mp hi
  rw [show m - 1 - i + 1 = m - i by omega, h_pt (m - i) (by omega),
    h_pt (m - 1 - i) (by omega), show m - (m - i) = i by omega,
    show m - (m - 1 - i) = i + 1 by omega]; ring

/-- General orientation reversal negation:
$\int_a^b F(a + b - t)\, d(G(a + b - t)) = -\int_a^b F(t)\, dG(t)$. -/
theorem riemannStieltjesIntegral_comp_add_sub {F G : ℝ → ℝ} {L_F K a b : ℝ}
    (hF : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F x - F y| ≤ L_F * |x - y|)
    (hG : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |G x - G y| ≤ K * |x - y|) :
    riemannStieltjesIntegral (fun t ↦ F (a + b - t)) (fun t ↦ G (a + b - t)) a b =
      -riemannStieltjesIntegral F G a b := by
  rcases le_or_gt b a with hba | hab
  · simp [riemannStieltjesIntegral_of_le _ _ hba]
  · have hLF : 0 ≤ L_F := nonneg_of_lipschitzOn_Icc hab hF
    have hK : 0 ≤ K := nonneg_of_lipschitzOn_Icc hab hG
    refine eq_of_sub_sum_le (C := L_F * K * (b - a) ^ 2) (by positivity) fun m hm ↦ ?_
    let t := uniformGridPt a b m
    refine ⟨-∑ i ∈ Finset.range m, F (t i) * (G (t (i + 1)) - G (t i)), ?_, ?_⟩
    · rw [← sum_uniformGridPt_reflect_eq_neg F G a b hm]
      exact abs_riemannStieltjesIntegral_sub_sum_le hab.le hm (lip_reflect hF) (lip_reflect hG)
        (fun i ↦ t (i + 1))
        (fun i _ ↦ ⟨monotone_uniformGridPt hab.le m (Nat.le_succ i), le_rfl⟩)
    · have h₂ := abs_rs_sub_leftSum_le hab.le hm hF hG
      rwa [show -riemannStieltjesIntegral F G a b -
        (-∑ i ∈ Finset.range m, F (t i) * (G (t (i + 1)) - G (t i))) =
        -(riemannStieltjesIntegral F G a b -
          ∑ i ∈ Finset.range m, F (t i) * (G (t (i + 1)) - G (t i))) by ring, abs_neg]

/-- Orientation reversal negation on $[0, L]$:
$\int_0^L F(L - t)\, d(G(L - t)) = -\int_0^L F(t)\, dG(t)$. -/
theorem riemannStieltjesIntegral_comp_sub {F G : ℝ → ℝ} {L_F K L : ℝ}
    (hF : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, |F x - F y| ≤ L_F * |x - y|)
    (hG : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, |G x - G y| ≤ K * |x - y|) :
    riemannStieltjesIntegral (fun t ↦ F (L - t)) (fun t ↦ G (L - t)) 0 L =
      -riemannStieltjesIntegral F G 0 L := by
  simpa using riemannStieltjesIntegral_comp_add_sub hF hG

/-! ### Mass bounds and uniform convergence stability -/

/-- Supremum-norm bound: $\left|\int_a^b F\, dG\right| \le M K (b - a)$ when $|F| \le M$ and $G$
is $K$-Lipschitz on $[a, b]$. -/
theorem abs_riemannStieltjesIntegral_le_of_lipschitzOn {F G : ℝ → ℝ} {M L_F K a b : ℝ}
    (hab : a ≤ b)
    (hM : ∀ t ∈ Icc a b, |F t| ≤ M)
    (hF : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F x - F y| ≤ L_F * |x - y|)
    (hG : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |G x - G y| ≤ K * |x - y|) :
    |riemannStieltjesIntegral F G a b| ≤ M * K * (b - a) := by
  refine le_of_tendsto ((continuous_abs.tendsto _).comp (tendsto_finsetRS hab hF hG))
    (Eventually.of_forall fun P ↦ abs_finsetRS_le P hab hM fun x y hax hxy hyb ↦ ?_)
  simpa [abs_of_nonneg (sub_nonneg.mpr hxy)] using
    hG y ⟨hax.trans hxy, hyb⟩ x ⟨hax, hxy.trans hyb⟩

private lemma sum_setIntegral_Ioc_range {H : ℝ → ℝ} {a b : ℝ}
    (hH : IntegrableOn H (Icc a b) volume) {t : ℕ → ℝ} (ht : Monotone t) (ht0 : a ≤ t 0) :
    ∀ k : ℕ, t k ≤ b →
      ∑ i ∈ Finset.range k, ∫ u in Ioc (t i) (t (i + 1)), H u = ∫ u in Ioc (t 0) (t k), H u
  | 0, _ => by simp
  | k + 1, hk => by
    have hdisj : Disjoint (Ioc (t 0) (t k)) (Ioc (t k) (t (k + 1))) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
    have htk : t k ≤ b := (ht (Nat.le_succ k)).trans hk
    have h1 : IntegrableOn H (Ioc (t 0) (t k)) volume :=
      hH.mono_set fun _ hu ↦ ⟨ht0.trans hu.1.le, hu.2.trans htk⟩
    have h2 : IntegrableOn H (Ioc (t k) (t (k + 1))) volume :=
      hH.mono_set fun _ hu ↦ ⟨(ht0.trans (ht (Nat.zero_le k))).trans hu.1.le, hu.2.trans hk⟩
    rw [Finset.sum_range_succ, sum_setIntegral_Ioc_range hH ht ht0 k htk,
      ← setIntegral_union hdisj measurableSet_Ioc h1 h2,
      Ioc_union_Ioc_eq_Ioc (ht (Nat.zero_le k)) (ht (Nat.le_succ k))]

private lemma sum_abs_mul_le_setIntegral_Icc_add {F : ℝ → ℝ} {L_F a b : ℝ} {m : ℕ}
    (hab : a ≤ b) (hm : 0 < m) (hLF : 0 ≤ L_F)
    (hF : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F x - F y| ≤ L_F * |x - y|) :
    ∑ i ∈ Finset.range m, |F (uniformGridPt a b m i)| * ((b - a) / (m : ℝ)) ≤
      (∫ u in Icc a b, |F u|) + L_F * (b - a) ^ 2 / (m : ℝ) := by
  let t := uniformGridPt a b m
  have hm_r : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have h_lip : LipschitzOnWith (Real.toNNReal L_F) F (Icc a b) :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ by
      simpa [Real.dist_eq, Real.coe_toNNReal L_F hLF] using hF x hx y hy
  have h_absF_int : IntegrableOn (fun u ↦ |F u|) (Icc a b) volume :=
    (continuous_abs.comp_continuousOn h_lip.continuousOn).integrableOn_Icc
  refine (Finset.sum_le_sum (g := fun i ↦
      (∫ u in Ioc (t i) (t (i + 1)), |F u|) + L_F * ((b - a) / (m : ℝ)) ^ 2)
      fun i hi ↦ ?_).trans_eq ?_
  · have him : i < m := Finset.mem_range.mp hi
    have hti := uniformGridPt_mem_Icc hab hm him.le
    have hti1 := uniformGridPt_mem_Icc hab hm (Nat.succ_le_of_lt him)
    have h_step : t (i + 1) - t i = (b - a) / (m : ℝ) := uniformGridPt_succ_sub a b m i
    let c := |F (t i)| - L_F * ((b - a) / (m : ℝ))
    have h_mono := setIntegral_mono_on (μ := volume)
      (continuous_const : Continuous fun _ : ℝ ↦ c).integrableOn_Ioc
      (h_absF_int.mono_set fun _ hu ↦ ⟨hti.1.trans hu.1.le, hu.2.trans hti1.2⟩)
      measurableSet_Ioc fun u hu ↦ by
        have h_dist : |t i - u| ≤ (b - a) / (m : ℝ) := by
          rw [← h_step, abs_sub_le_iff]
          exact ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
        have h_ut := (hF (t i) hti u ⟨hti.1.trans hu.1.le, hu.2.trans hti1.2⟩).trans
          (mul_le_mul_of_nonneg_left h_dist hLF)
        linarith [abs_sub_abs_le_abs_sub (F (t i)) (F u)]
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, h_step,
      ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr hab) hm_r.le)] at h_mono
    linarith [show (b - a) / (m : ℝ) * c =
      |F (t i)| * ((b - a) / (m : ℝ)) - L_F * ((b - a) / (m : ℝ)) ^ 2 by dsimp [c]; ring]
  · have h_tel := sum_setIntegral_Ioc_range h_absF_int (monotone_uniformGridPt hab m)
      (by simp) m (by simp [uniformGridPt_self a b hm])
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      h_tel, uniformGridPt_zero, uniformGridPt_self a b hm,
      setIntegral_congr_set Ioc_ae_eq_Icc]
    congr 1; field_simp [ne_of_gt hm_r]

/-- Integral bound for `riemannStieltjesIntegral`:
$\left|\int_a^b F(t)\, dG(t)\right| \le K \int_{t \in [a, b]} |F(t)|\, dt$. -/
theorem abs_riemannStieltjesIntegral_le_integral_abs {F G : ℝ → ℝ} {L_F K a b : ℝ}
    (hF : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F x - F y| ≤ L_F * |x - y|)
    (hG : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |G x - G y| ≤ K * |x - y|) :
    |riemannStieltjesIntegral F G a b| ≤ K * ∫ t in Icc a b, |F t| := by
  rcases le_or_gt b a with hba | hab
  · rw [riemannStieltjesIntegral_of_le _ _ hba, abs_zero]
    rcases eq_or_lt_of_le hba with rfl | hba'
    · simp [Measure.restrict_singleton]
    · simp [Icc_eq_empty_of_lt hba']
  have hLF : 0 ≤ L_F := nonneg_of_lipschitzOn_Icc hab hF
  have hK : 0 ≤ K := nonneg_of_lipschitzOn_Icc hab hG
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨m, hm_pos, hm_lt⟩ := exists_pos_nat_div_lt (C := 2 * (L_F * K * (b - a) ^ 2))
    (by positivity) hε
  have hm_r : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let t := uniformGridPt a b m
  have h_rs := abs_rs_sub_leftSum_le hab.le hm_pos hF hG
  have h_sum_int := sum_abs_mul_le_setIntegral_Icc_add hab.le hm_pos hLF hF
  have h_sum_G : |∑ i ∈ Finset.range m, F (t i) * (G (t (i + 1)) - G (t i))| ≤
      K * ∑ i ∈ Finset.range m, |F (t i)| * ((b - a) / (m : ℝ)) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have him : i < m := Finset.mem_range.mp hi
    have h_step : t (i + 1) - t i = (b - a) / (m : ℝ) := uniformGridPt_succ_sub a b m i
    have hG_step : |G (t (i + 1)) - G (t i)| ≤ K * ((b - a) / (m : ℝ)) := by
      simpa [h_step, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab.le) hm_r.le)] using
        hG (t (i + 1)) (uniformGridPt_mem_Icc hab.le hm_pos (Nat.succ_le_of_lt him))
          (t i) (uniformGridPt_mem_Icc hab.le hm_pos him.le)
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_left hG_step (abs_nonneg (F (t i)))]
  set I := riemannStieltjesIntegral F G a b
  set S := ∑ i ∈ Finset.range m, F (t i) * (G (t (i + 1)) - G (t i))
  rw [show I = (I - S) + S by ring]
  linarith [abs_add_le (I - S) S, mul_le_mul_of_nonneg_left h_sum_int hK,
    show L_F * K * (b - a) ^ 2 / (m : ℝ) +
        K * ((∫ u in Icc a b, |F u|) + L_F * (b - a) ^ 2 / (m : ℝ)) =
      K * (∫ u in Icc a b, |F u|) + 2 * (L_F * K * (b - a) ^ 2) / (m : ℝ) by ring]

/-- Uniform convergence stability of `riemannStieltjesIntegral`: if $F$ is $L_F$-Lipschitz on
$[a, b]$ and $G_\delta \to G$ uniformly on $[a, b]$ along a filter $l$ with eventually uniform
Lipschitz constant $K$ on $[a, b]$, then
$\int_a^b F\, dG_\delta \to \int_a^b F\, dG$ along $l$. -/
theorem tendsto_riemannStieltjesIntegral_of_tendsto_uniform {ι : Type*} {l : Filter ι}
    {F G : ℝ → ℝ} {G_seq : ι → ℝ → ℝ} {L_F K a b : ℝ}
    (hF : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F x - F y| ≤ L_F * |x - y|)
    (hG_seq : ∀ᶠ i in l, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |G_seq i x - G_seq i y| ≤ K * |x - y|)
    (hG_unif : TendstoUniformlyOn G_seq G l (Icc a b)) :
    Tendsto (fun i ↦ riemannStieltjesIntegral F (G_seq i) a b) l
      (𝓝 (riemannStieltjesIntegral F G a b)) := by
  rcases le_or_gt b a with hba | hab
  · simp_rw [riemannStieltjesIntegral_of_le _ _ hba]; exact tendsto_const_nhds
  rcases eq_or_neBot l with rfl | hl
  · exact tendsto_bot
  have hLF : 0 ≤ L_F := nonneg_of_lipschitzOn_Icc hab hF
  have hG : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |G x - G y| ≤ K * |x - y| :=
    fun x hx y hy ↦ le_of_tendsto ((continuous_abs.tendsto _).comp
      ((hG_unif.tendsto_at hx).sub (hG_unif.tendsto_at hy)))
      (hG_seq.mono fun _ hi ↦ hi x hx y hy)
  have hK : 0 ≤ K := nonneg_of_lipschitzOn_Icc hab hG
  let M := |F a| + L_F * (b - a)
  have hM : ∀ t ∈ Icc a b, |F t| ≤ M := fun t ht ↦ by
    have h_dist : |t - a| ≤ b - a := by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]
    linarith [(hF t ht a ⟨le_rfl, hab.le⟩).trans (mul_le_mul_of_nonneg_left h_dist hLF),
      abs_sub_abs_le_abs_sub (F t) (F a)]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm_pos, hm_lt⟩ := exists_pos_nat_div_lt (C := L_F * K * (b - a) ^ 2)
    (by positivity) (by linarith : 0 < ε / 3)
  have hm_r : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let δ := ε / (6 * (M + 1) * (m : ℝ))
  have h_ev_unif : ∀ᶠ i in l, ∀ t ∈ Icc a b, |G t - G_seq i t| < δ := by
    simpa [Real.dist_eq] using Metric.tendstoUniformlyOn_iff.mp hG_unif δ (by positivity)
  let t := uniformGridPt a b m
  have hG_approx := abs_rs_sub_leftSum_le hab.le hm_pos hF hG
  filter_upwards [hG_seq, h_ev_unif] with i hi_lip hi_unif
  have hi_approx := abs_rs_sub_leftSum_le hab.le hm_pos hF hi_lip
  set I_i := riemannStieltjesIntegral F (G_seq i) a b
  set I := riemannStieltjesIntegral F G a b
  set S_i := ∑ j ∈ Finset.range m, F (t j) * (G_seq i (t (j + 1)) - G_seq i (t j))
  set S := ∑ j ∈ Finset.range m, F (t j) * (G (t (j + 1)) - G (t j))
  have h_S_diff : |S_i - S| ≤ (m : ℝ) * (M * (2 * δ)) := by
    rw [show S_i - S = ∑ j ∈ Finset.range m, F (t j) *
        ((G_seq i (t (j + 1)) - G (t (j + 1))) - (G_seq i (t j) - G (t j))) by
      simp only [S_i, S, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ M * (2 * δ)) fun j hj ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
    have hjm : j < m := Finset.mem_range.mp hj
    have h1 := hi_unif _ (uniformGridPt_mem_Icc hab.le hm_pos (Nat.succ_le_of_lt hjm))
    have h2 := hi_unif _ (uniformGridPt_mem_Icc hab.le hm_pos hjm.le)
    rw [abs_sub_comm] at h1 h2
    rw [abs_mul]
    exact mul_le_mul (hM _ (uniformGridPt_mem_Icc hab.le hm_pos hjm.le))
      (by linarith [abs_sub (G_seq i (t (j + 1)) - G (t (j + 1))) (G_seq i (t j) - G (t j))])
      (abs_nonneg _) (by positivity)
  have h_S_lt : (m : ℝ) * (M * (2 * δ)) < ε / 3 := by
    have h_eq : (m : ℝ) * (M * (2 * δ)) = (M / (M + 1)) * (ε / 3) := by
      dsimp [δ]; field_simp [ne_of_gt hm_r, ne_of_gt (show 0 < M + 1 by positivity)]; ring
    nlinarith [(div_lt_one (by positivity : 0 < M + 1)).mpr (by linarith : M < M + 1)]
  rw [Real.dist_eq, show I_i - I = ((I_i - S_i) + (S_i - S)) - (I - S) by ring]
  linarith [abs_sub ((I_i - S_i) + (S_i - S)) (I - S), abs_add_le (I_i - S_i) (S_i - S)]

end PaperLib.MeasureTheory

end
